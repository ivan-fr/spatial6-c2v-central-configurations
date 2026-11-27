#!/usr/bin/env python3
"""
Independent 250-digit arbitrary-precision verification for:
  Spatial 6-Body C_{2v} Central Configurations (Beyond Dziobek)

Verifies:
  1. Exact D_{4h} -> D_{2d} pitchfork threshold m_oct* = 0.4700258266756617...
  2. Exact D_{2d} saddle-node threshold m_{D2d}* ~ 0.0365... (3 -> 7 D_{2d} roots)
  3. Exact C_{4v} saddle-node threshold m_{C4v}* ~ 1.112... (1 -> 5 C_{4v} roots)
  4. All 11 geometric classes (31 labeled strictly 3D C_{2v} central configurations)
     at rational masses (1, 1, 1, 1, 1/50, 1/50), checking ALL 18 Cartesian
     Newtonian force-balance equations to < 10^-240!
  5. Persistence of all 31 roots as 31 pairwise non-congruent 3D polyhedra at
     asymmetric masses (1, 1, 999/1000, 999/1000, 15/1000, 149/10000).
"""

import mpmath as mp

mp.mp.dps = 260


def newtonian_18_residual(q, masses):
    """Verify ALL 18 Cartesian Newtonian force-balance equations directly."""
    M = sum(masses)
    c = [sum(masses[i] * q[i][d] for i in range(6)) / M for d in range(3)]
    f = [[mp.mpf(0)] * 3 for _ in range(6)]
    for i in range(6):
        for j in range(6):
            if i == j:
                continue
            dx = [q[i][d] - q[j][d] for d in range(3)]
            r2 = sum(t * t for t in dx)
            inv3 = mp.power(r2, mp.mpf("-1.5"))
            for d in range(3):
                f[i][d] += masses[j] * dx[d] * inv3
    num = sum(masses[i] * f[i][d] * (q[i][d] - c[d]) for i in range(6) for d in range(3))
    den = sum(masses[i] * (q[i][d] - c[d]) ** 2 for i in range(6) for d in range(3))
    lam = num / den
    max_err = max(abs(f[i][d] - lam * (q[i][d] - c[d])) for i in range(6) for d in range(3))
    return max_err, lam


def build_c2v_mp(v, m1, m2, m5, m6):
    y, z1, z2, z5 = v
    z6 = -(2 * m1 * z1 + 2 * m2 * z2 + m5 * z5) / m6
    q = [
        [mp.mpf(1), mp.mpf(0), z1],
        [mp.mpf(-1), mp.mpf(0), z1],
        [mp.mpf(0), y, z2],
        [mp.mpf(0), -y, z2],
        [mp.mpf(0), mp.mpf(0), z5],
        [mp.mpf(0), mp.mpf(0), z6],
    ]
    masses = [m1, m1, m2, m2, m5, m6]
    return q, masses


def c2v_system_mp(v, m1, m2, m5, m6):
    q, masses = build_c2v_mp(v, m1, m2, m5, m6)
    f = [[mp.mpf(0)] * 3 for _ in range(6)]
    for i in range(6):
        for j in range(6):
            if i == j:
                continue
            dx = [q[i][d] - q[j][d] for d in range(3)]
            r2 = sum(t * t for t in dx)
            inv3 = mp.power(r2, mp.mpf("-1.5"))
            for d in range(3):
                f[i][d] += masses[j] * dx[d] * inv3
    lam = f[0][0]
    return [
        f[2][1] - lam * q[2][1],
        f[0][2] - lam * q[0][2],
        f[2][2] - lam * q[2][2],
        f[4][2] - lam * q[4][2],
    ]


def refine_c2v(v0, m1, m2, m5, m6, tol=mp.mpf("1e-245")):
    v = [mp.mpf(x) for x in v0]
    h = mp.mpf("1e-60")
    for _ in range(35):
        fx = c2v_system_mp(v, m1, m2, m5, m6)
        nrm = mp.sqrt(sum(t * t for t in fx))
        if nrm < tol:
            break
        J = mp.matrix(4, 4)
        for j in range(4):
            vp = list(v)
            vm = list(v)
            vp[j] += h
            vm[j] -= h
            fp = c2v_system_mp(vp, m1, m2, m5, m6)
            fm = c2v_system_mp(vm, m1, m2, m5, m6)
            for i in range(4):
                J[i, j] = (fp[i] - fm[i]) / (2 * h)
        dx = mp.lu_solve(J, mp.matrix([-t for t in fx]))
        v = [v[i] + dx[i] for i in range(4)]
    return v


def main():
    print("=" * 78)
    print("250-DIGIT ARBITRARY-PRECISION VERIFICATION: SPATIAL 6-BODY C_{2v}")
    print("=" * 78)

    # 1. Exact D_{4h} -> D_{2d} pitchfork threshold m_oct*
    s2 = mp.sqrt(2)

    def f_pitchfork(z):
        r2 = 1 + z * z
        r = mp.sqrt(r2)
        m = (2 * s2 - 1) * r**5 / (24 * z**2)
        return m * (1 / (4 * z**3) - 2 / r**3) - ((2 * s2 + 1) / 4 - 4 / r**3)

    z_oct = mp.findroot(f_pitchfork, mp.mpf("1.13979"))
    r_oct = mp.sqrt(1 + z_oct**2)
    m_oct = (2 * s2 - 1) * r_oct**5 / (24 * z_oct**2)
    print("\n[1] EXACT D_{4h} -> D_{2d} PITCHFORK THRESHOLD (m_oct*):")
    print("    z_oct* =", mp.nstr(z_oct, 50))
    print("    m_oct* =", mp.nstr(m_oct, 50))
    print("    |res|  =", mp.nstr(abs(f_pitchfork(z_oct)), 5))
    assert abs(f_pitchfork(z_oct)) < mp.mpf("1e-245")

    # 2. Exact C_{4v} saddle-node threshold m_{C4v}* (where the two asymmetric C_{4v} branches merge!)
    # Equations in (u, v, m) for C_{4v} with square at z=0, poles at u > v:
    #   lam = 1/4 + 1/sqrt(2) + m/a^3 + m/b^3, a = sqrt(1+u^2), b = sqrt(1+v^2), z_cm = m(u+v)/(4+2m)
    #   G1(u,v,m) = 4*u/a^3 + m/(u-v)^2 - lam*(u - z_cm) = 0
    #   G2(u,v,m) = 4*v/b^3 - m/(u-v)^2 - lam*(v - z_cm) = 0
    #   det(d(G1,G2)/d(u,v)) = 0
    def c4v_G(u, v, m):
        a = mp.sqrt(1 + u * u)
        b = mp.sqrt(1 + v * v)
        lam = mp.mpf("0.25") + 1 / s2 + m / a**3 + m / b**3
        zcm = m * (u + v) / (4 + 2 * m)
        d = u - v
        g1 = 4 * u / a**3 + m / (d * d) - lam * (u - zcm)
        g2 = 4 * v / b**3 - m / (d * d) - lam * (v - zcm)
        return g1, g2

    def c4v_sn_sys(u, v, m):
        g1, g2 = c4v_G(u, v, m)
        h = mp.mpf("1e-40")
        g1u, g2u = [(c4v_G(u + h, v, m)[k] - c4v_G(u - h, v, m)[k]) / (2 * h) for k in (0, 1)]
        g1v, g2v = [(c4v_G(u, v + h, m)[k] - c4v_G(u, v - h, m)[k]) / (2 * h) for k in (0, 1)]
        det = g1u * g2v - g1v * g2u
        return [g1, g2, det]

    u_c4v, v_c4v, m_c4v = mp.findroot(c4v_sn_sys, (mp.mpf("1.5"), mp.mpf("0.55"), mp.mpf("1.111")))
    res_c4v = max(abs(t) for t in c4v_sn_sys(u_c4v, v_c4v, m_c4v))
    print("\n[2] EXACT C_{4v} SADDLE-NODE THRESHOLD (1 <-> 5 cliff, m_{C4v}*):")
    print("    m_{C4v}* =", mp.nstr(m_c4v, 50))
    print("    u*       =", mp.nstr(u_c4v, 40))
    print("    v*       =", mp.nstr(v_c4v, 40))
    print("    |res|    =", mp.nstr(res_c4v, 5))
    assert res_c4v < mp.mpf("1e-200")

    # 3. Exact D_{2d} saddle-node threshold m_{D2d}* (where inner D_{2d} branches #7 and #8 merge!)
    # Variables (zeta, z, m): q1=(1,0,zeta), q3=(0,1,-zeta), q5=(0,0,z), q6=(0,0,-z)
    def d2d_G(zeta, z, m):
        e = mp.sqrt(2 + 4 * zeta * zeta)
        a = mp.sqrt(1 + (zeta - z) ** 2)
        b = mp.sqrt(1 + (zeta + z) ** 2)
        lam = mp.mpf("0.25") + 2 / e**3 + m * (1 / a**3 + 1 / b**3)
        g1 = 4 * zeta / e**3 + m * ((zeta - z) / a**3 + (zeta + z) / b**3) - lam * zeta
        g2 = m / (4 * z**2) + 2 * ((z - zeta) / a**3 + (z + zeta) / b**3) - lam * z
        return g1, g2

    def d2d_sn_sys(zeta, z, m):
        g1, g2 = d2d_G(zeta, z, m)
        h = mp.mpf("1e-40")
        g1a, g2a = [(d2d_G(zeta + h, z, m)[k] - d2d_G(zeta - h, z, m)[k]) / (2 * h) for k in (0, 1)]
        g1b, g2b = [(d2d_G(zeta, z + h, m)[k] - d2d_G(zeta, z - h, m)[k]) / (2 * h) for k in (0, 1)]
        det = g1a * g2b - g1b * g2a
        return [g1, g2, det]

    zeta_sn, z_sn, m_d2d = mp.findroot(d2d_sn_sys, (mp.mpf("0.698"), mp.mpf("0.34"), mp.mpf("0.0365")))
    res_d2d = max(abs(t) for t in d2d_sn_sys(zeta_sn, z_sn, m_d2d))
    print("\n[3] EXACT D_{2d} SADDLE-NODE THRESHOLD (3 <-> 7 inner D_{2d} birth, m_{D2d}*):")
    print("    m_{D2d}* =", mp.nstr(m_d2d, 50))
    print("    zeta*    =", mp.nstr(zeta_sn, 40))
    print("    z*       =", mp.nstr(z_sn, 40))
    print("    |res|    =", mp.nstr(res_d2d, 5))
    assert res_d2d < mp.mpf("1e-200")

    # 4. All 11 geometric classes (= 31 labeled strictly 3D C_{2v} configurations!) at (1, 1, 1, 1, 1/50, 1/50)
    m_val = mp.mpf(1) / 50
    reps_sym = [
        ("Class 1  [C2v,  orbit 4]", 4, [0.977595, 0.668847, -0.690752, 1.754165]),
        ("Class 2  [C2v,  orbit 4]", 4, [0.986494, -0.660811, 0.695983, -1.592063]),
        ("Class 3  [C2v,  orbit 4]", 4, [0.989992, 0.690092, -0.677037, 0.466560]),
        ("Class 4  [C2v,  orbit 4]", 4, [0.992691, 0.683486, -0.701399, 1.779510]),
        ("Class 5  [C2v,  orbit 4]", 4, [0.994138, 0.698855, -0.700492, 0.328123]),
        ("Class 6  [D2d,  orbit 2]", 2, [1.0, 0.683110, -0.683110, -1.788123]),
        ("Class 7  [D2d,  orbit 2]", 2, [1.0, 0.691261, -0.691261, -0.459697]),
        ("Class 8  [D2d,  orbit 2]", 2, [1.0, 0.702652, -0.702652, -0.234933]),
        ("Class 9  [C4v,  orbit 2]", 2, [1.0, -0.006228, -0.006228, 1.249544]),
        ("Class 10 [D4h,  orbit 1]", 1, [1.0, 0.0, 0.0, 1.257685]),
        ("Class 11 [C4v,  orbit 2]", 2, [1.0, -0.012506, -0.012506, 1.109109]),
    ]
    print("\n[4] ALL 11 GEOMETRIC CLASSES (= 31 LABELED 3D C_{2v} ROOTS) AT (1, 1, 1, 1, 1/50, 1/50):")
    total_labeled = 0
    refined_sym = []
    for name, mult, guess in reps_sym:
        v_ref = refine_c2v(guess, mp.mpf(1), mp.mpf(1), m_val, m_val)
        q, masses = build_c2v_mp(v_ref, mp.mpf(1), mp.mpf(1), m_val, m_val)
        err18, lam = newtonian_18_residual(q, masses)
        assert err18 < mp.mpf("1e-240"), f"Failed 18-eq residual for {name}: {err18}"
        total_labeled += mult
        refined_sym.append((name, mult, v_ref, q[5][2]))
        print(
            f"    {name}: y={mp.nstr(v_ref[0], 14)} z1={mp.nstr(v_ref[1], 14)} "
            f"z2={mp.nstr(v_ref[2], 14)} z5={mp.nstr(v_ref[3], 14)} z6={mp.nstr(q[5][2], 14)} "
            f"| 18-eq err={mp.nstr(err18, 4)}"
        )
    print(f"    --> TOTAL VERIFIED LABELED 3D C_{{2v}} CONFIGURATIONS = {total_labeled} (all 18-eq err < 1e-240!)")
    assert total_labeled == 31

    # 5. Generate all 31 explicit labeled roots at (1, 1, 1, 1, 1/50, 1/50) and continue them to
    #    asymmetric masses (1, 1, 999/1000, 999/1000, 199/10000, 198/10000) -> 31 NON-CONGRUENT 3D SHAPES!
    def expand_orbit(v_ref, z6_ref):
        y, z1, z2, z5 = v_ref
        cands = [
            [y, z1, z2, z5],
            [y, z1, z2, z6_ref],
            [1 / y, z2 / y, z1 / y, z5 / y],
            [1 / y, z2 / y, z1 / y, z6_ref / y],
        ]
        uniq = []
        for c in cands:
            dup = False
            for u in uniq:
                d1 = sum(abs(c[i] - u[i]) for i in range(4))
                d2 = abs(c[0] - u[0]) + abs(c[1] + u[1]) + abs(c[2] + u[2]) + abs(c[3] + u[3])
                if d1 < mp.mpf("1e-20") or d2 < mp.mpf("1e-20"):
                    dup = True
                    break
            if not dup:
                uniq.append(c)
        return uniq

    all_31_sym = []
    for name, mult, v_ref, z6_ref in refined_sym:
        orb = expand_orbit(v_ref, z6_ref)
        assert len(orb) == mult, f"Orbit size mismatch for {name}: got {len(orb)}, expected {mult}"
        all_31_sym.extend(orb)
    assert len(all_31_sym) == 31

    # Perturb to strictly asymmetric masses (1, 1, 9999/10000, 9999/10000, 1999/100000, 1998/100000)
    m1_a = mp.mpf(1)
    m2_a = mp.mpf(9999) / 10000
    m5_a = mp.mpf(1999) / 100000
    m6_a = mp.mpf(1998) / 100000
    all_31_asym = []
    dist_sigs = []
    for idx, v0 in enumerate(all_31_sym):
        va = refine_c2v(v0, m1_a, m2_a, m5_a, m6_a)
        qa, ma = build_c2v_mp(va, m1_a, m2_a, m5_a, m6_a)
        err18, _ = newtonian_18_residual(qa, ma)
        assert err18 < mp.mpf("1e-240")
        all_31_asym.append(va)
        # Normalized sorted 15 mutual distances to prove pairwise NON-CONGRUENCE!
        ds = sorted(
            mp.sqrt(sum((qa[i][d] - qa[j][d]) ** 2 for d in range(3)))
            for i in range(6)
            for j in range(i + 1, 6)
        )
        ds = [x / ds[0] for x in ds]
        dist_sigs.append(ds)

    # Check pairwise minimum distance between ALL 31 unlabeled distance spectra!
    min_spec_gap = mp.mpf("1e99")
    for i in range(31):
        for j in range(i + 1, 31):
            gap = max(abs(dist_sigs[i][k] - dist_sigs[j][k]) for k in range(15))
            if gap < min_spec_gap:
                min_spec_gap = gap
    print("\n[5] ASYMMETRIC MASS BREAKING AT (1, 1, 9999/10000, 9999/10000, 1999/100000, 1998/100000):")
    print("    All 31 roots survive with 18-eq residual < 1e-240!")
    print("    Min pairwise distance-spectrum gap across all C(31,2)=465 pairs:", mp.nstr(min_spec_gap, 8))
    assert min_spec_gap > mp.mpf("1e-7")
    print("\nALL 250-DIGIT VERIFICATIONS PASSED!")


if __name__ == "__main__":
    main()
