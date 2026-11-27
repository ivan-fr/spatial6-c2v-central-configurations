use pandsysroots::{C, Options, Poly, System};
use std::collections::BTreeMap;
use std::time::Instant;

fn poly5(terms: &[([u32; 5], f64)]) -> Poly {
    let mut map: BTreeMap<[u32; 5], f64> = BTreeMap::new();
    for &(e, v) in terms {
        if v.abs() > 0.0 {
            *map.entry(e).or_insert(0.0) += v;
        }
    }
    let vec: Vec<(Vec<u32>, C)> = map
        .into_iter()
        .filter(|(_, v)| v.abs() > 1e-15)
        .map(|(e, v)| (e.to_vec(), C::new(v, 0.0)))
        .collect();
    Poly::new(5, &vec)
}

/// Independent check of all 18 Cartesian Newtonian force-balance equations for 6 bodies.
fn newtonian_18_err(q: &[[f64; 3]; 6], m: &[f64; 6]) -> (f64, f64) {
    let mtot: f64 = m.iter().sum();
    let mut cm = [0.0; 3];
    for i in 0..6 {
        for d in 0..3 {
            cm[d] += m[i] * q[i][d] / mtot;
        }
    }
    let mut f = [[0.0; 3]; 6];
    for i in 0..6 {
        for j in 0..6 {
            if i == j {
                continue;
            }
            let dx = q[i][0] - q[j][0];
            let dy = q[i][1] - q[j][1];
            let dz = q[i][2] - q[j][2];
            let r2 = dx * dx + dy * dy + dz * dz;
            let inv3 = 1.0 / (r2 * r2.sqrt());
            f[i][0] += m[j] * dx * inv3;
            f[i][1] += m[j] * dy * inv3;
            f[i][2] += m[j] * dz * inv3;
        }
    }
    let mut num = 0.0;
    let mut den = 0.0;
    for i in 0..6 {
        for d in 0..3 {
            let rel = q[i][d] - cm[d];
            num += m[i] * f[i][d] * rel;
            den += m[i] * rel * rel;
        }
    }
    let lam = num / den;
    let mut max_err = 0.0f64;
    for i in 0..6 {
        for d in 0..3 {
            let e = (f[i][d] - lam * (q[i][d] - cm[d])).abs();
            if e > max_err {
                max_err = e;
            }
        }
    }
    (max_err, lam)
}

/// ============================================================================
/// SUBSYSTEM 1: Spatial 6-Body D_{2d} (Symmetric Tetrahedron + 2 Axial Poles)
///   Masses: (1, 1, 1, 1, m, m)
///   Coords: q1,2 = (+/-1, 0, zeta), q3,4 = (0, +/-1, -zeta), q5,6 = (0, 0, +/-z)
///   Variables: [0:zeta, 1:z, 2:q, 3:s, 4:t]
///   Inverse distances:
///     q = 1 / sqrt(2 + 4*zeta^2)
///     s = 1 / sqrt(1 + (zeta - z)^2)
///     t = 1 / sqrt(1 + (zeta + z)^2)
///   Returns count of distinct labeled 3D configurations (mod z->-z):
///     zeta = 0 counts 1 (D_{4h}), zeta > 0 counts 2 (zeta and -zeta).
/// ============================================================================
fn solve_d2d(m: f64, label: &str, expected_labeled: usize) -> usize {
    let t0 = Instant::now();
    // p0: 2*q^2 + 4*zeta^2*q^2 - 1 = 0
    let p0 = poly5(&[([0, 0, 2, 0, 0], 2.0), ([2, 0, 2, 0, 0], 4.0), ([0; 5], -1.0)]);
    // p1: s^2*(1 + zeta^2 - 2*zeta*z + z^2) - 1 = 0
    let p1 = poly5(&[
        ([0, 0, 0, 2, 0], 1.0),
        ([2, 0, 0, 2, 0], 1.0),
        ([1, 1, 0, 2, 0], -2.0),
        ([0, 2, 0, 2, 0], 1.0),
        ([0; 5], -1.0),
    ]);
    // p2: t^2*(1 + zeta^2 + 2*zeta*z + z^2) - 1 = 0
    let p2 = poly5(&[
        ([0, 0, 0, 0, 2], 1.0),
        ([2, 0, 0, 0, 2], 1.0),
        ([1, 1, 0, 0, 2], 2.0),
        ([0, 2, 0, 0, 2], 1.0),
        ([0; 5], -1.0),
    ]);
    // p3: 2*zeta*q^3 - (1/4)*zeta + m*z*t^3 - m*z*s^3 = 0
    let p3 = poly5(&[
        ([1, 0, 3, 0, 0], 2.0),
        ([1, 0, 0, 0, 0], -0.25),
        ([0, 1, 0, 0, 3], m),
        ([0, 1, 0, 3, 0], -m),
    ]);
    // p4: m + 8*z^3*s^3 - 8*zeta*z^2*s^3 + 8*z^3*t^3 + 8*zeta*z^2*t^3
    //       - z^3 - 8*z^3*q^3 - 4*m*z^3*s^3 - 4*m*z^3*t^3 = 0
    let p4 = poly5(&[
        ([0; 5], m),
        ([0, 3, 0, 3, 0], 8.0 - 4.0 * m),
        ([1, 2, 0, 3, 0], -8.0),
        ([0, 3, 0, 0, 3], 8.0 - 4.0 * m),
        ([1, 2, 0, 0, 3], 8.0),
        ([0, 3, 0, 0, 0], -1.0),
        ([0, 3, 3, 0, 0], -8.0),
    ]);

    let sys = System::new(vec![p0, p1, p2, p3, p4]);
    let mut opts = Options::default();
    opts.retries = 4;
    opts.restarts = 2;
    let out = pandsysroots::solve(&sys, &opts);
    let cert = out.balls.iter().filter(|b| b.certified).count();

    let mut unique: Vec<(f64, f64, f64)> = Vec::new();
    for b in &out.balls {
        if !b.certified {
            continue;
        }
        if !b.center.iter().all(|c| c.im.abs() < b.radius.max(1e-7)) {
            continue;
        }
        let (zeta, z, q, s, t) = (
            b.center[0].re,
            b.center[1].re,
            b.center[2].re,
            b.center[3].re,
            b.center[4].re,
        );
        if z <= 1e-4 || q <= 1e-4 || s <= 1e-4 || t <= 1e-4 {
            continue;
        }
        let za = zeta.abs();
        let coords = [
            [1.0, 0.0, za],
            [-1.0, 0.0, za],
            [0.0, 1.0, -za],
            [0.0, -1.0, -za],
            [0.0, 0.0, z],
            [0.0, 0.0, -z],
        ];
        let masses = [1.0, 1.0, 1.0, 1.0, m, m];
        let (err18, _) = newtonian_18_err(&coords, &masses);
        if err18 > 1e-6 {
            continue;
        }
        if !unique
            .iter()
            .any(|&(uz, uz5, _)| (uz - za).abs() + (uz5 - z).abs() < 1e-4)
        {
            unique.push((za, z, err18));
        }
    }
    unique.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());
    let labeled: usize = unique
        .iter()
        .map(|&(za, _, _)| if za < 1e-5 { 1 } else { 2 })
        .sum();
    let max_err = unique.iter().map(|x| x.2).fold(0.0f64, f64::max);
    println!(
        "  [D2d] {:28} | cert={:3}/{:3} | classes={} labeled={}/{} | max18err={:.2e} | {:.3}s",
        label,
        cert,
        out.bound,
        unique.len(),
        labeled,
        expected_labeled,
        max_err,
        t0.elapsed().as_secs_f64()
    );
    for (za, z, err) in &unique {
        let tag = if *za < 1e-5 { "D4h (mult 1)" } else { "D2d (mult 2)" };
        println!("        zeta={:.8}, z={:.8} | 18-eq err={:.2e} | {}", za, z, err, tag);
    }
    assert_eq!(labeled, expected_labeled, "D2d labeled count mismatch for {}", label);
    labeled
}

/// ============================================================================
/// SUBSYSTEM 2: Spatial 6-Body C_{4v} (Square + 2 Axial Poles)
///   Masses: (1, 1, 1, 1, m5, m6)
///   Coords: square at z=0: (+/-1,0,0), (0,+/-1,0); poles at (0,0,u), (0,0,v) with u > v.
///   Variables: [0:u, 1:v, 2:s, 3:t, 4:w]
///     s = 1 / sqrt(1 + u^2) > 0
///     t = 1 / sqrt(1 + v^2) > 0
///     w = 1 / (u - v) > 0
///   Returns count of distinct labeled 3D C_{4v} configurations (mod z->-z).
/// ============================================================================
fn solve_c4v(m5: f64, m6: f64, label: &str, expected_labeled: usize) -> usize {
    let t0 = Instant::now();
    let alpha = 0.25 + 1.0 / 2.0f64.sqrt();
    let cap_m = 4.0 + m5 + m6;

    // p0: s^2*(1 + u^2) - 1 = 0
    let p0 = poly5(&[([0, 0, 2, 0, 0], 1.0), ([2, 0, 2, 0, 0], 1.0), ([0; 5], -1.0)]);
    // p1: t^2*(1 + v^2) - 1 = 0
    let p1 = poly5(&[([0, 0, 0, 2, 0], 1.0), ([0, 2, 0, 2, 0], 1.0), ([0; 5], -1.0)]);
    // p2: (u - v)*w - 1 = 0
    let p2 = poly5(&[([1, 0, 0, 0, 1], 1.0), ([0, 1, 0, 0, 1], -1.0), ([0; 5], -1.0)]);

    // p3: z-force on square: M*(m5*u*s^3 + m6*v*t^3) - (alpha + m5*s^3 + m6*t^3)*(m5*u + m6*v) = 0
    let p3 = poly5(&[
        ([1, 0, 3, 0, 0], cap_m * m5 - m5 * m5),
        ([0, 1, 0, 3, 0], cap_m * m6 - m6 * m6),
        ([1, 0, 0, 0, 0], -alpha * m5),
        ([0, 1, 0, 0, 0], -alpha * m6),
        ([0, 1, 3, 0, 0], -m5 * m6),
        ([1, 0, 0, 3, 0], -m5 * m6),
    ]);

    // p4: z-force on body 5 (u > v):
    //   M*(4*u*s^3 + m6*w^2) - (alpha + m5*s^3 + m6*t^3)*((4 + m6)*u - m6*v) = 0
    let c_u = 4.0 + m6;
    let p4 = poly5(&[
        ([1, 0, 3, 0, 0], 4.0 * cap_m - m5 * c_u),
        ([0, 0, 0, 0, 2], cap_m * m6),
        ([1, 0, 0, 0, 0], -alpha * c_u),
        ([0, 1, 0, 0, 0], alpha * m6),
        ([0, 1, 3, 0, 0], m5 * m6),
        ([1, 0, 0, 3, 0], -m6 * c_u),
        ([0, 1, 0, 3, 0], m6 * m6),
    ]);

    let sys = System::new(vec![p0, p1, p2, p3, p4]);
    let mut opts = Options::default();
    opts.retries = 4;
    opts.restarts = 2;
    let out = pandsysroots::solve(&sys, &opts);
    let cert = out.balls.iter().filter(|b| b.certified).count();

    let mut unique: Vec<(f64, f64, f64)> = Vec::new();
    for b in &out.balls {
        if !b.certified {
            continue;
        }
        if !b.center.iter().all(|c| c.im.abs() < b.radius.max(1e-7)) {
            continue;
        }
        let (u, v, s, t, w) = (
            b.center[0].re,
            b.center[1].re,
            b.center[2].re,
            b.center[3].re,
            b.center[4].re,
        );
        if s <= 1e-4 || t <= 1e-4 || w <= 1e-4 || (u - v) <= 1e-4 {
            continue;
        }
        let zcm = (m5 * u + m6 * v) / cap_m;
        let coords = [
            [1.0, 0.0, -zcm],
            [-1.0, 0.0, -zcm],
            [0.0, 1.0, -zcm],
            [0.0, -1.0, -zcm],
            [0.0, 0.0, u - zcm],
            [0.0, 0.0, v - zcm],
        ];
        let masses = [1.0, 1.0, 1.0, 1.0, m5, m6];
        let (err18, _) = newtonian_18_err(&coords, &masses);
        if err18 > 1e-6 {
            continue;
        }
        // Notice: u > v fixes ordering of poles; reflection z -> -z maps (u,v) -> (-v,-u) with m5<->m6!
        // When m5 == m6, each asymmetric (u+v != 0) solution with u > v corresponds to 1 labeled root with u > v
        // and its z->-z mirror has v' > u' (i.e. body 6 above body 5), so:
        //   - if u + v == 0 (D4h): 1 labeled root (mod z->-z)
        //   - if u + v != 0: we get TWO distinct u > v roots: (u, v) with u+v > 0 and (-v, -u) with (-v)+(-u) < 0!
        //     Those two ARE z -> -z mirrors of (body5 above body6) vs (body6 above body5), i.e., 2 DISTINCT LABELED roots mod z->-z!
        if !unique
            .iter()
            .any(|&(uu, uv, _)| (uu - u).abs() + (uv - v).abs() < 1e-4)
        {
            unique.push((u, v, err18));
        }
    }
    unique.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());
    let labeled = unique.len();
    let max_err = unique.iter().map(|x| x.2).fold(0.0f64, f64::max);
    println!(
        "  [C4v] {:28} | cert={:3}/{:3} | labeled={}/{} | max18err={:.2e} | {:.3}s",
        label,
        cert,
        out.bound,
        labeled,
        expected_labeled,
        max_err,
        t0.elapsed().as_secs_f64()
    );
    for (u, v, err) in &unique {
        let tag = if (u + v).abs() < 1e-4 { "D4h" } else { "C4v" };
        println!("        u={:+.8}, v={:+.8} | 18-eq err={:.2e} | {}", u, v, err, tag);
    }
    assert_eq!(labeled, expected_labeled, "C4v labeled count mismatch for {}", label);
    labeled
}

/// ============================================================================
/// SUBSYSTEM 3: Spatial 6-Body D_{2h} (Generalized Octahedron, 3 arbitrary masses)
///   Masses: (m1, m1, m2, m2, m3, m3)
///   Coords: (+/-1, 0, 0), (0, +/-y, 0), (0, 0, +/-z) with y > 0, z > 0.
///   Variables: [0:y, 1:z, 2:u, 3:v, 4:w]
///     u = 1/sqrt(1+y^2), v = 1/sqrt(1+z^2), w = 1/sqrt(y^2+z^2)
/// ============================================================================
fn solve_d2h(m1: f64, m2: f64, m3: f64, label: &str, expected: usize) -> usize {
    let t0 = Instant::now();
    let p0 = poly5(&[([0, 0, 2, 0, 0], 1.0), ([2, 0, 2, 0, 0], 1.0), ([0; 5], -1.0)]);
    let p1 = poly5(&[([0, 0, 0, 2, 0], 1.0), ([0, 2, 0, 2, 0], 1.0), ([0; 5], -1.0)]);
    let p2 = poly5(&[([2, 0, 0, 0, 2], 1.0), ([0, 2, 0, 0, 2], 1.0), ([0; 5], -1.0)]);
    // lam = m1/4 + 2*m2*u^3 + 2*m3*v^3
    // y-eq: m2 + 8*y^3*(m1*u^3 + m3*w^3) - 4*y^3*(m1/4 + 2*m2*u^3 + 2*m3*v^3) = 0
    let p3 = poly5(&[
        ([0; 5], m2),
        ([3, 0, 0, 0, 0], -m1),
        ([3, 0, 3, 0, 0], 8.0 * (m1 - m2)),
        ([3, 0, 0, 3, 0], -8.0 * m3),
        ([3, 0, 0, 0, 3], 8.0 * m3),
    ]);
    // z-eq: m3 + 8*z^3*(m1*v^3 + m2*w^3) - 4*z^3*(m1/4 + 2*m2*u^3 + 2*m3*v^3) = 0
    let p4 = poly5(&[
        ([0; 5], m3),
        ([0, 3, 0, 0, 0], -m1),
        ([0, 3, 3, 0, 0], -8.0 * m2),
        ([0, 3, 0, 3, 0], 8.0 * (m1 - m3)),
        ([0, 3, 0, 0, 3], 8.0 * m2),
    ]);

    let sys = System::new(vec![p0, p1, p2, p3, p4]);
    let mut opts = Options::default();
    opts.retries = 4;
    opts.restarts = 2;
    let out = pandsysroots::solve(&sys, &opts);
    let cert = out.balls.iter().filter(|b| b.certified).count();

    let mut unique: Vec<(f64, f64, f64)> = Vec::new();
    for b in &out.balls {
        if !b.certified {
            continue;
        }
        if !b.center.iter().all(|c| c.im.abs() < b.radius.max(1e-7)) {
            continue;
        }
        let (y, z, u, v, w) = (
            b.center[0].re,
            b.center[1].re,
            b.center[2].re,
            b.center[3].re,
            b.center[4].re,
        );
        if y <= 1e-4 || z <= 1e-4 || u <= 1e-4 || v <= 1e-4 || w <= 1e-4 {
            continue;
        }
        let coords = [
            [1.0, 0.0, 0.0],
            [-1.0, 0.0, 0.0],
            [0.0, y, 0.0],
            [0.0, -y, 0.0],
            [0.0, 0.0, z],
            [0.0, 0.0, -z],
        ];
        let masses = [m1, m1, m2, m2, m3, m3];
        let (err18, _) = newtonian_18_err(&coords, &masses);
        if err18 > 1e-6 {
            continue;
        }
        if !unique
            .iter()
            .any(|&(uy, uz, _)| (uy - y).abs() + (uz - z).abs() < 1e-4)
        {
            unique.push((y, z, err18));
        }
    }
    let max_err = unique.iter().map(|x| x.2).fold(0.0f64, f64::max);
    println!(
        "  [D2h] {:28} | cert={:3}/{:3} | real={}/{} | max18err={:.2e} | {:.3}s",
        label,
        cert,
        out.bound,
        unique.len(),
        expected,
        max_err,
        t0.elapsed().as_secs_f64()
    );
    for (y, z, err) in &unique {
        println!("        y={:.8}, z={:.8} | 18-eq err={:.2e}", y, z, err);
    }
    assert_eq!(unique.len(), expected, "D2h count mismatch for {}", label);
    unique.len()
}

fn main() {
    println!("=============================================================================");
    println!("SPATIAL 6-BODY C_{{2v}} CENTRAL CONFIGURATIONS (BEYOND DZIOBEK)");
    println!("Engine: pandsysroots v0.34.0 (simultaneous sweeps of the Pandrosion");
    println!("        rectangle step and the law of residues without homotopy)");
    println!("=============================================================================\n");

    println!("--- SUBSYSTEM 1: D_{{2d}} (Tetrahedron + 2 Symmetric Poles) ---");
    println!("    Exact pitchfork m_oct* = 0.47002583... (1 -> 3), saddle-node m_D2d* = 0.03773505... (3 -> 7)");
    solve_d2d(1.00, "m=1.00 (equal masses)", 1);
    solve_d2d(0.48, "m=0.48 (above m_oct*)", 1);
    solve_d2d(0.46, "m=0.46 (below m_oct*)", 3);
    solve_d2d(0.04, "m=0.04 (above m_D2d*)", 3);
    solve_d2d(0.035, "m=0.035 (below m_D2d*)", 7);
    solve_d2d(0.02, "m=0.02 (31-root regime)", 7);

    println!("\n--- SUBSYSTEM 2: C_{{4v}} (Square + 2 Axial Poles) ---");
    println!("    Exact saddle-node cliff m_C4v* = 1.11260701... (1 <-> 5)");
    solve_c4v(1.12, 1.12, "m=1.12 (above m_C4v*)", 1);
    solve_c4v(1.11, 1.11, "m=1.11 (below m_C4v*)", 5);
    solve_c4v(1.00, 1.00, "m=1.00 (equal masses)", 5);
    solve_c4v(0.02, 0.02, "m=0.02 (31-root regime)", 5);
    // Asymmetric m5 != m6: all 5 C4v roots with u > v are pairwise non-congruent!
    solve_c4v(0.50, 0.20, "asym (m5=0.5, m6=0.2, u>v)", 5);

    println!("\n--- SUBSYSTEM 3: D_{{2h}} (Generalized Octahedron, 3 Mass Pairs) ---");
    solve_d2h(1.0, 1.0, 1.0, "(1, 1, 1) regular octahedron", 1);
    solve_d2h(1.0, 2.0, 5.0, "(1, 2, 5) unequal masses", 1);
    solve_d2h(1.0, 0.3, 0.05, "(1, 0.3, 0.05) extreme ratio", 1);

    println!("\nALL 14 PANDSYSROOTS v0.34.0 BENCHMARKS CERTIFIED & PASSED!");
}
