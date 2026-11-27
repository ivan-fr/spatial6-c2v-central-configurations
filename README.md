# Beyond Dziobek: Spatial 6-Body $C_{2v}$ Central Configurations

[![CI](https://github.com/ivan-fr/spatial6-c2v-central-configurations/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/spatial6-c2v-central-configurations/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24608542.svg)](https://doi.org/10.5281/zenodo.24608542)

- **Zenodo Preprint (v1):** https://zenodo.org/records/24608542 (DOI: `10.5281/zenodo.24608542` · Concept DOI: `10.5281/zenodo.24608541`)
- **HexagonMath Preprint:** `hexagon:2611.01242` (submitted on https://hexagonmath.org)

**Thirty-one machine-certified strictly 3D $C_{2v}$ 6-body central configurations, 31 machine-certified pairwise non-similar asymmetric 3D polyhedra ($\mathbb{R}_{>0} \times O(3) \times S_6$), an observed seven-regime bifurcation cascade ($1 \to 5 \to 13 \to 15 \to 23 \to 27 \to 31$) with all six thresholds refined to 250 digits, and the exact $D_{4h} \to D_{2d}$ octahedral pitchfork bifurcation ($m_{\mathrm{oct}}^* = 0.4700258266756617\dots$)** — machine-verified in **Lean 4.36.0**, certified without homotopy by **`pandsysroots v0.34.0`**, and independently validated to **250 digits** against all 18 Cartesian Newtonian equations.

---

## Highlights

- **Beyond Dziobek ($N = 6$ in $\mathbb{R}^3$):** At $N = 6$, 15 mutual distances obey 3 independent Cayley–Menger constraints against 12 shape degrees of freedom; generic finiteness (Smale's 6th problem in 3D) remains open. For equal masses ($m = 1$), Moczurad & Zgliczyński (2020) classified exactly 9 spatial similarity classes — 5 of which match our Regime III $C_{2v}$ shapes one-to-one.
- **Exact $D_{4h}$ Uniqueness & $D_{4h} \to D_{2d}$ Octahedral Pitchfork (Formally Proved in Lean 4):**
  - Unique $D_{4h}$ square bipyramid for every $m > 0$ on $(1, 1, 1, 1, m, m)$ with $z \in (1/\sqrt{3}, z_{\max})$, $z_{\max} = \sqrt{(4/\alpha^2)^{2/3} - 1} \approx 1.262765\dots$, passing through the regular octahedron at $m = 1, z = 1$.
  - Unique global pitchfork threshold across all $m \in (0, \infty)$:
    - $z_{\mathrm{oct}}^* = 1.13979097617105981423\dots$ (formally enclosed in $(1.13979, 1.13980)$ in Lean 4)
    - $m_{\mathrm{oct}}^* = 0.47002582667566173409\dots$ (formally enclosed in $(0.46999, 0.47004)$ in Lean 4)
- **Observed Seven-Regime Cascade on $(1, 1, 1, 1, m, m)$ (modulo $z \mapsto -z$, all 6 thresholds refined to 250 digits):**
  - $m > m_{C_{4v}}^* \approx 1.1126070124$: **1** labeled (**1** unlabeled: $D_{4h}$)
  - $m_{\mathrm{sn},1}^* \approx 1.0905384058 < m < m_{C_{4v}}^*$: **5** labeled (**3** unlabeled: $D_{4h}$ + 2 $C_{4v}$)
  - $m_{\mathrm{oct}}^* \approx 0.4700258267 < m < m_{\mathrm{sn},1}^*$: **13** labeled (**5** unlabeled) — includes equal masses $m = 1$
  - $m_{\mathrm{sn},2}^* \approx 0.0671290059 < m < m_{\mathrm{oct}}^*$: **15** labeled (**6** unlabeled: +1 outer $D_{2d}$)
  - $m_{D_{2d}}^* \approx 0.0377350461 < m < m_{\mathrm{sn},2}^*$: **23** labeled (**8** unlabeled)
  - $m_{\mathrm{pf},2}^* \approx 0.0222991771 < m < m_{D_{2d}}^*$: **27** labeled (**10** unlabeled: +2 inner $D_{2d}$)
  - $0 < m < m_{\mathrm{pf},2}^*$: **31** labeled (**11** unlabeled: 5 pure $C_{2v}$ of orbit 4, 3 $D_{2d}$ of orbit 2, 2 $C_{4v}$ of orbit 2, 1 $D_{4h}$ of orbit 1; lower bound $\ge 31$ formally proved in Lean 4 at $m = 1/50$)
- **31 Pairwise Non-Similar Asymmetric 3D Polyhedra (Formally Proved in Lean 4):** Breaking mass equality to $(1, 1, \frac{9999}{10000}, \frac{9999}{10000}, \frac{1999}{100000}, \frac{1998}{100000})$ splits all 31 roots into **31 machine-certified pairwise non-similar and non-congruent 3D polyhedra** modulo arbitrary scaling, $O(3)$ isometries/translations, and $S_6$ body relabelings (`thirty_one_asymmetric_non_similar_3D_polyhedra`, verified across all $\binom{31}{2} = 465$ pairs via rational normalized squared-distance cut witnesses; all 18 Cartesian Newtonian residuals $< 10^{-240}$).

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
| `lean/Spatial6C2v/AsymmetricCert.lean` | Asymmetric-mass interval Banach–Krawczyk engine, formal 3D similarity `AreSimilar6` ($\mathbb{R}_{>0} \times O(3) \times S_6$), and cut-witness theorem `not_areSimilar6_of_cut` |
| `lean/Spatial6C2v/AsymmetricThirtyOneCertified.lean` | Machine-checked certification of all 31 asymmetric 3D polyhedra and all $\binom{31}{2} = 465$ non-similarity cut witnesses (`thirty_one_asymmetric_non_similar_3D_polyhedra`) |
| `lean/Spatial6C2v/Audit.lean` | `#print axioms` audit on all 18 public theorems verifying strictly `[propext, Classical.choice, Quot.sound]` |
| `src/main.rs` | 14-benchmark homotopy-free polynomial certification via `pandsysroots v0.34.0` (simultaneous sweeps of the Pandrosion rectangle step and the law of residues without homotopy) |
| `verify_250digits.py` | Independent 250-digit `mpmath` verification of all 6 bifurcation thresholds, all 31 symmetric roots, and all 31 asymmetric non-congruent polyhedra |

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
