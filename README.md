# Beyond Dziobek: Spatial 6-Body $C_{2v}$ Central Configurations

**Thirty-one certified strictly 3D $C_{2v}$ 6-body central configurations, the complete seven-regime bifurcation cascade ($1 \to 5 \to 13 \to 15 \to 23 \to 27 \to 31$), and the exact $D_{4h} \to D_{2d}$ octahedral pitchfork bifurcation ($m_{\mathrm{oct}}^* = 0.4700258266756617\dots$)** — machine-verified in **Lean 4.36.0**, certified without homotopy by **`pandsysroots v0.34.0`**, and independently validated to **250 digits** against all 18 Cartesian Newtonian equations.

---

## Highlights

- **Beyond Dziobek ($N = 6$ in $\mathbb{R}^3$):** At $N = 6$, 15 mutual distances obey 3 independent Cayley–Menger constraints against 12 shape degrees of freedom; generic finiteness (Smale's 6th problem in 3D) remains open.
- **Exact $D_{4h}$ Uniqueness & $D_{4h} \to D_{2d}$ Octahedral Pitchfork:**
  - Unique $D_{4h}$ square bipyramid for every $m > 0$ on $(1, 1, 1, 1, m, m)$, passing through the regular octahedron at $m = 1, z = 1$.
  - Unique global pitchfork threshold across all $m \in (0, \infty)$:
    - $z_{\mathrm{oct}}^* = 1.13979097617105981423\dots$ (formally enclosed in $(1.13979, 1.13980)$ in Lean 4)
    - $m_{\mathrm{oct}}^* = 0.47002582667566173409\dots$ (formally enclosed in $(0.46999, 0.47004)$ in Lean 4)
- **Complete Seven-Regime Cascade on $(1, 1, 1, 1, m, m)$ (modulo $z \mapsto -z$):**
  - $m > m_{C_{4v}}^* \approx 1.112607$: **1** labeled (**1** unlabeled: $D_{4h}$)
  - $1.092 \lesssim m < m_{C_{4v}}^*$: **5** labeled (**3** unlabeled: $D_{4h}$ + 2 $C_{4v}$)
  - $m_{\mathrm{oct}}^* < m \lesssim 1.092$: **13** labeled (**5** unlabeled) — includes equal masses $m = 1$
  - $0.070 \lesssim m < m_{\mathrm{oct}}^*$: **15** labeled (**6** unlabeled: +1 outer $D_{2d}$)
  - $m_{D_{2d}}^* \approx 0.037735 < m \lesssim 0.070$: **23** labeled (**8** unlabeled)
  - $0.022 \lesssim m < m_{D_{2d}}^*$: **27** labeled (**10** unlabeled: +2 inner $D_{2d}$)
  - $0 < m \lesssim 0.022$: **31** labeled (**11** unlabeled: 5 pure $C_{2v}$ of orbit 4, 3 $D_{2d}$ of orbit 2, 2 $C_{4v}$ of orbit 2, 1 $D_{4h}$ of orbit 1)
- **31 Pairwise Non-Congruent 3D Polyhedra:** Breaking mass equality to $(1, 1, \frac{9999}{10000}, \frac{9999}{10000}, \frac{1999}{100000}, \frac{1998}{100000})$ splits all 31 roots into 31 pairwise non-congruent 3D polyhedra (minimum pairwise normalized 15-distance spectrum gap $2.69 \times 10^{-6}$, all 18 Cartesian Newtonian residuals $< 10^{-240}$).

---

## Repository Structure

| Path | Description |
| :--- | :--- |
| `paper/Spatial6_C2v_Central_Configurations.tex` | Pure 7-bit ASCII AMS LaTeX preprint |
| `paper/Spatial6_C2v_Central_Configurations.pdf` | Compiled preprint PDF |
| `lean/Spatial6C2v/NewtonianModel.lean` | Exact 18-equation Cartesian Newtonian reconstruction, symmetries (`swapPoles`, `swapPairs`), and $D_{4h}/D_{2d}/C_{4v}$ embeddings |
| `lean/Spatial6C2v/OctahedronPitchfork.lean` | Global $D_{4h}$ uniqueness and exact global $D_{4h} \to D_{2d}$ pitchfork theorem + enclosure |
| `lean/Spatial6C2v/BanachEngine.lean` | Reusable $d$-dimensional Banach–Krawczyk contraction theorem (determinant-free) and $r^{-3/2}$ bounds |
| `lean/Spatial6C2v/IntervalCert.lean` | Sound rational interval arithmetic (`QIvl`), exact 4D analytical Jacobian, and `certify_c2v50_root` |
| `lean/Spatial6C2v/ThirtyOneRootsCertified.lean` | Machine-checked certification of all 31 strictly 3D $C_{2v}$ configurations at $m = 1/50$ and all $\binom{31}{2} = 465$ distinctness pairs |
| `lean/Spatial6C2v/Audit.lean` | `#print axioms` audit verifying strictly `[propext, Classical.choice, Quot.sound]` |
| `src/main.rs` | 14-benchmark homotopy-free polynomial certification via `pandsysroots v0.34.0` (simultaneous sweeps of the Pandrosion rectangle step and the law of residues without homotopy) |
| `verify_250digits.py` | Independent 250-digit `mpmath` verification of all 3 thresholds, all 31 symmetric roots, and all 31 asymmetric non-congruent polyhedra |

---

## Reproducing All Three Verification Tiers

### 1. Lean 4.36.0 Formal Proofs & Axiom Audit

```bash
cd lean
lake exe cache get
lake build Spatial6C2v
lake env lean Spatial6C2v/Audit.lean
```

### 2. Rust `pandsysroots v0.34.0` Certification (14 Benchmarks)

```bash
cargo run --release
```

### 3. Independent 250-Digit `mpmath` Verification

```bash
python3 verify_250digits.py
```

### 4. Compile Preprint PDF

```bash
tectonic paper/Spatial6_C2v_Central_Configurations.tex
```

---

## License

Dual-licensed: **MIT License** for all code, Lean 4 formalization, Rust benchmarks, and verification scripts; **CC BY 4.0** for the preprint manuscript (`paper/`). See [`LICENSE`](LICENSE).
