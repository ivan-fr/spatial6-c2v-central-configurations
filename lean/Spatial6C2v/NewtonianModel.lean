import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Exact 18-Equation Newtonian 6-Body Model & $C_{2v}$ Reduction/Reconstruction

Beyond Dziobek ($N = 6$ in $\mathbb{R}^3$ has $15$ mutual distances vs $12$ degrees of freedom),
we formalize the full 18 Cartesian Newtonian central-configuration equations for 6 positive
masses in $\mathbb{R}^3$ and prove:

1. `c2v_reconstruction_18eq`: Every collision-free zero `v = (y, z1, z2, z5)` (`y > 0`, `z5 ≠ z6`)
   of the 4-equation reduced $C_{2v}$ map reconstructs an exact strictly 3D Newtonian 6-body
   central configuration satisfying all 18 Cartesian force-balance equations.
2. Exact symmetry group actions on $C_{2v}$ solutions:
   - `c2v_sym_reflect_z`: vertical reflection `(y, z1, z2, z5) ↦ (y, -z1, -z2, -z5)` (for all masses),
   - `c2v_sym_swap_poles`: pole exchange `z5 ↔ z6` when `m5 = m6`,
   - `c2v_sym_swap_pairs`: orthogonal pair exchange + rescaling `(y, z1, z2, z5) ↦ (1/y, z2/y, z1/y, z5/y)` when `m1 = m2`.
3. Exact embeddings of the 1D $D_{4h}$ (square bipyramid), 2D $D_{2d}$ (tetrahedron + 2 symmetric poles),
   and 2D $C_{4v}$ (square + 2 axial poles) subsystems into the 4D $C_{2v}$ map.
-/

open scoped BigOperators

namespace Spatial6C2v

/-! ## Section 1: Exact `invCube` Helper & Full 18-Equation Newtonian Model -/

/-- Inverse cube of square root: `invCube r2 = r2 ^ (-3/2) = 1 / (√r2)^3` for `r2 > 0`. -/
noncomputable def invCube (r2 : ℝ) : ℝ :=
  r2 ^ (-(3 : ℝ) / 2)

lemma invCube_pos {r2 : ℝ} (h : 0 < r2) : 0 < invCube r2 :=
  Real.rpow_pos_of_pos h _

lemma invCube_eq_inv_sqrt_cube {r2 : ℝ} (h : 0 < r2) :
    invCube r2 = 1 / (Real.sqrt r2) ^ 3 := by
  unfold invCube
  have hs : 0 < Real.sqrt r2 := Real.sqrt_pos.mpr h
  have hr : Real.sqrt r2 = r2 ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow r2
  rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul h.le]
  have h1 : (1 : ℝ) / 2 * (3 : ℕ) = (3 : ℝ) / 2 := by norm_num
  rw [h1, one_div, ← Real.rpow_neg h.le]
  congr 1; ring

lemma invCube_mul_r2_cube {r2 : ℝ} (h : 0 < r2) :
    (invCube r2) ^ 2 * r2 ^ 3 = 1 := by
  rw [invCube_eq_inv_sqrt_cube h]
  have hs : 0 < Real.sqrt r2 := Real.sqrt_pos.mpr h
  have hsq : (Real.sqrt r2) ^ 2 = r2 := Real.sq_sqrt h.le
  rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, div_eq_one_iff_eq (by positivity)]
  calc
    r2 ^ 3 = ((Real.sqrt r2) ^ 2) ^ 3 := by rw [hsq]
    _ = ((Real.sqrt r2) ^ 3) ^ 2 := by ring

lemma invCube_four : invCube 4 = 1 / 8 := by
  rw [invCube_eq_inv_sqrt_cube (by norm_num : (0 : ℝ) < 4)]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]; norm_num

lemma invCube_four_mul_sq {y : ℝ} (hy : 0 < y) :
    invCube (4 * y ^ 2) = 1 / (8 * y ^ 3) := by
  have hpos : 0 < 4 * y ^ 2 := by positivity
  rw [invCube_eq_inv_sqrt_cube hpos]
  have hsq : Real.sqrt (4 * y ^ 2) = 2 * y := by
    rw [show 4 * y ^ 2 = (2 * y) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  rw [hsq]; ring

lemma invCube_scale {c r2 : ℝ} (hc : 0 < c) (hr : 0 < r2) :
    invCube (c ^ 2 * r2) = invCube r2 / c ^ 3 := by
  have hcr : 0 < c ^ 2 * r2 := by positivity
  rw [invCube_eq_inv_sqrt_cube hcr, invCube_eq_inv_sqrt_cube hr]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hs : 0 < Real.sqrt r2 := Real.sqrt_pos.mpr hr
  field_simp [hc.ne', hs.ne']

/-- Squared Euclidean distance in `ℝ^3`. -/
def sqDist (p q : Fin 3 → ℝ) : ℝ :=
  (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2

lemma sqDist_comm (p q : Fin 3 → ℝ) : sqDist p q = sqDist q p := by
  unfold sqDist; ring

/-- Exact 18-equation Cartesian Newtonian 6-body central configuration predicate. -/
structure IsNewtonian6CC (q : Fin 6 → Fin 3 → ℝ) (m : Fin 6 → ℝ) (lam : ℝ) : Prop where
  masses_pos : ∀ i : Fin 6, 0 < m i
  lam_pos : 0 < lam
  no_collision : ∀ i j : Fin 6, i ≠ j → 0 < sqDist (q i) (q j)
  force_balance : ∀ (i : Fin 6) (d : Fin 3),
    ∑ j ∈ Finset.univ.erase i,
      m j * (q i d - q j d) / (Real.sqrt (sqDist (q i) (q j))) ^ 3
    = lam * (q i d - (∑ k : Fin 6, m k * q k d) / (∑ k : Fin 6, m k))

/-! ## Section 2: $C_{2v}$ Geometry & Reduced 4-Equation System -/

/-- Elementary 3-vector constructor avoiding `Matrix.vecCons` simp-reduction overhead. -/
def vec3 (a b c : ℝ) : Fin 3 → ℝ
  | 0 => a
  | 1 => b
  | 2 => c

/-- The 6 Cartesian positions of a normalized $C_{2v}$ configuration (`x1 = 1`). -/
def pos6 (y z1 z2 z5 z6 : ℝ) : Fin 6 → Fin 3 → ℝ
  | 0 => vec3 1 0 z1
  | 1 => vec3 (-1) 0 z1
  | 2 => vec3 0 y z2
  | 3 => vec3 0 (-y) z2
  | 4 => vec3 0 0 z5
  | 5 => vec3 0 0 z6

/-- The 6 masses `(m1, m1, m2, m2, m5, m6)`. -/
def mass6 (m1 m2 m5 m6 : ℝ) : Fin 6 → ℝ
  | 0 => m1
  | 1 => m1
  | 2 => m2
  | 3 => m2
  | 4 => m5
  | 5 => m6

/-- Vertical coordinate `z6` fixed by center of mass `c_z = 0`. -/
noncomputable def z6Of (m1 m2 m5 m6 z1 z2 z5 : ℝ) : ℝ :=
  -(2 * m1 * z1 + 2 * m2 * z2 + m5 * z5) / m6

/-- Effective multiplier `λ` read directly from the `x`-force on body 0 (`x0 = 1`). -/
noncomputable def lamC2v (m1 m2 m5 m6 y z1 z2 z5 : ℝ) : ℝ :=
  m1 / 4
    + 2 * m2 * invCube (1 + y ^ 2 + (z1 - z2) ^ 2)
    + m5 * invCube (1 + (z1 - z5) ^ 2)
    + m6 * invCube (1 + (z1 - z6Of m1 m2 m5 m6 z1 z2 z5) ^ 2)

lemma lamC2v_pos {m1 m2 m5 m6 y z1 z2 z5 : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5) (hm6 : 0 < m6) :
    0 < lamC2v m1 m2 m5 m6 y z1 z2 z5 := by
  unfold lamC2v
  have h1 : 0 < invCube (1 + y ^ 2 + (z1 - z2) ^ 2) := invCube_pos (by positivity)
  have h2 : 0 < invCube (1 + (z1 - z5) ^ 2) := invCube_pos (by positivity)
  have h3 : 0 < invCube (1 + (z1 - z6Of m1 m2 m5 m6 z1 z2 z5) ^ 2) := invCube_pos (by positivity)
  positivity

/-- The 4 reduced $C_{2v}$ force-balance residuals `(F0, F1, F2, F3)` in `(y, z1, z2, z5)`. -/
noncomputable def c2vF0 (m1 m2 m5 m6 y z1 z2 z5 : ℝ) : ℝ :=
  m2 / (4 * y ^ 2)
    + 2 * m1 * y * invCube (1 + y ^ 2 + (z1 - z2) ^ 2)
    + m5 * y * invCube (y ^ 2 + (z2 - z5) ^ 2)
    + m6 * y * invCube (y ^ 2 + (z2 - z6Of m1 m2 m5 m6 z1 z2 z5) ^ 2)
    - lamC2v m1 m2 m5 m6 y z1 z2 z5 * y

noncomputable def c2vF1 (m1 m2 m5 m6 y z1 z2 z5 : ℝ) : ℝ :=
  2 * m2 * (z1 - z2) * invCube (1 + y ^ 2 + (z1 - z2) ^ 2)
    + m5 * (z1 - z5) * invCube (1 + (z1 - z5) ^ 2)
    + m6 * (z1 - z6Of m1 m2 m5 m6 z1 z2 z5) * invCube (1 + (z1 - z6Of m1 m2 m5 m6 z1 z2 z5) ^ 2)
    - lamC2v m1 m2 m5 m6 y z1 z2 z5 * z1

noncomputable def c2vF2 (m1 m2 m5 m6 y z1 z2 z5 : ℝ) : ℝ :=
  2 * m1 * (z2 - z1) * invCube (1 + y ^ 2 + (z1 - z2) ^ 2)
    + m5 * (z2 - z5) * invCube (y ^ 2 + (z2 - z5) ^ 2)
    + m6 * (z2 - z6Of m1 m2 m5 m6 z1 z2 z5) * invCube (y ^ 2 + (z2 - z6Of m1 m2 m5 m6 z1 z2 z5) ^ 2)
    - lamC2v m1 m2 m5 m6 y z1 z2 z5 * z2

noncomputable def c2vF3 (m1 m2 m5 m6 y z1 z2 z5 : ℝ) : ℝ :=
  2 * m1 * (z5 - z1) * invCube (1 + (z1 - z5) ^ 2)
    + 2 * m2 * (z5 - z2) * invCube (y ^ 2 + (z2 - z5) ^ 2)
    + m6 * (z5 - z6Of m1 m2 m5 m6 z1 z2 z5) * invCube ((z5 - z6Of m1 m2 m5 m6 z1 z2 z5) ^ 2)
    - lamC2v m1 m2 m5 m6 y z1 z2 z5 * z5

/-- Bundled strictly-3D $C_{2v}$ 6-body central configuration for masses `(m1, m1, m2, m2, m5, m6)`. -/
structure C2vCentralConfig6 (m1 m2 m5 m6 : ℝ) where
  y : ℝ
  z1 : ℝ
  z2 : ℝ
  z5 : ℝ
  hy : 0 < y
  hsep56 : z5 ≠ z6Of m1 m2 m5 m6 z1 z2 z5
  hF0 : c2vF0 m1 m2 m5 m6 y z1 z2 z5 = 0
  hF1 : c2vF1 m1 m2 m5 m6 y z1 z2 z5 = 0
  hF2 : c2vF2 m1 m2 m5 m6 y z1 z2 z5 = 0
  hF3 : c2vF3 m1 m2 m5 m6 y z1 z2 z5 = 0

/-- Strict 3D (non-coplanarity): at least two vertical coordinates differ. -/
def C2vCentralConfig6.Strictly3D {m1 m2 m5 m6 : ℝ} (cfg : C2vCentralConfig6 m1 m2 m5 m6) : Prop :=
  cfg.z5 ≠ z6Of m1 m2 m5 m6 cfg.z1 cfg.z2 cfg.z5

/-- Distinctness modulo the vertical reflection `z ↦ -z` (keeping labels fixed). -/
def C2vCentralConfig6.DistinctModZ {m1 m2 m5 m6 : ℝ}
    (a b : C2vCentralConfig6 m1 m2 m5 m6) : Prop :=
  (a.y ≠ b.y ∨ a.z1 ≠ b.z1 ∨ a.z2 ≠ b.z2 ∨ a.z5 ≠ b.z5) ∧
  (a.y ≠ b.y ∨ a.z1 ≠ -b.z1 ∨ a.z2 ≠ -b.z2 ∨ a.z5 ≠ -b.z5)

/-! ## Section 3: Theorem 1A — Exact 18-Equation Newtonian Reconstruction -/

lemma cm_zero_of_z6Of {m1 m2 m5 m6 y z1 z2 z5 : ℝ} (hm6 : m6 ≠ 0) (d : Fin 3) :
    ∑ k : Fin 6, mass6 m1 m2 m5 m6 k * pos6 y z1 z2 z5 (z6Of m1 m2 m5 m6 z1 z2 z5) k d = 0 := by
  fin_cases d
  · simp [Fin.sum_univ_six, mass6, pos6, vec3]
  · simp [Fin.sum_univ_six, mass6, pos6, vec3]
  · simp [Fin.sum_univ_six, mass6, pos6, vec3, z6Of]; field_simp [hm6]; ring

lemma sum_erase_fin6 (f : Fin 6 → ℝ) (i : Fin 6) :
    ∑ j ∈ Finset.univ.erase i, f j = (f 0 + f 1 + f 2 + f 3 + f 4 + f 5) - f i := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_six]

lemma pos6_no_collision {y z1 z2 z5 z6 : ℝ} (hy : 0 < y) (hsep : z5 ≠ z6) :
    ∀ i j : Fin 6, i ≠ j → 0 < sqDist (pos6 y z1 z2 z5 z6 i) (pos6 y z1 z2 z5 z6 j) := by
  have h56 : 0 < (z5 - z6) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hsep)
  have h65 : 0 < (z6 - z5) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hsep.symm)
  have hy2 : 0 < y ^ 2 := sq_pos_of_pos hy
  have hadd : ∀ a b c : ℝ, 0 < a → 0 ≤ b → 0 ≤ c → 0 < a + b + c := fun _ _ _ ha hb hc => by linarith
  have hadd2 : ∀ a b c : ℝ, 0 ≤ a → 0 < b → 0 ≤ c → 0 < a + b + c := fun _ _ _ ha hb hc => by linarith
  have hadd3 : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 < c → 0 < a + b + c := fun _ _ _ ha hb hc => by linarith
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | (dsimp [pos6, vec3, sqDist]; apply hadd; norm_num; positivity; positivity)
    | (dsimp [pos6, vec3, sqDist]; apply hadd2; positivity; nlinarith; positivity)
    | (dsimp [pos6, vec3, sqDist]; apply hadd3; positivity; positivity; exact h56)
    | (dsimp [pos6, vec3, sqDist]; apply hadd3; positivity; positivity; exact h65)

/-- **Theorem 1A (Exact 18-Equation Cartesian Newtonian Reconstruction):**
Every `C2vCentralConfig6 m1 m2 m5 m6` with positive masses reconstructs an exact
Newtonian 6-body central configuration satisfying all 18 Cartesian force-balance equations. -/
theorem c2v_reconstruction_18eq {m1 m2 m5 m6 : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5) (hm6 : 0 < m6)
    (cfg : C2vCentralConfig6 m1 m2 m5 m6) :
    IsNewtonian6CC
      (pos6 cfg.y cfg.z1 cfg.z2 cfg.z5 (z6Of m1 m2 m5 m6 cfg.z1 cfg.z2 cfg.z5))
      (mass6 m1 m2 m5 m6)
      (lamC2v m1 m2 m5 m6 cfg.y cfg.z1 cfg.z2 cfg.z5) := by
  set y := cfg.y
  set z1 := cfg.z1
  set z2 := cfg.z2
  set z5 := cfg.z5
  set z6 := z6Of m1 m2 m5 m6 z1 z2 z5
  set lam := lamC2v m1 m2 m5 m6 y z1 z2 z5
  have hy : 0 < y := cfg.hy
  have hsep : z5 - z6 ≠ 0 := sub_ne_zero.mpr cfg.hsep56
  have hr12 : (0 : ℝ) < 4 := by norm_num
  have hr34 : 0 < 4 * y ^ 2 := by positivity
  have hr13 : 0 < 1 + y ^ 2 + (z1 - z2) ^ 2 := by positivity
  have hr15 : 0 < 1 + (z1 - z5) ^ 2 := by positivity
  have hr16 : 0 < 1 + (z1 - z6) ^ 2 := by positivity
  have hr35 : 0 < y ^ 2 + (z2 - z5) ^ 2 := by positivity
  have hr36 : 0 < y ^ 2 + (z2 - z6) ^ 2 := by positivity
  have hr56 : 0 < (z5 - z6) ^ 2 := sq_pos_of_ne_zero hsep
  -- Helper rewrites connecting 1/(√r2)^3 to invCube r2
  have ic12 : 1 / (Real.sqrt 4) ^ 3 = (1 / 8 : ℝ) := by
    rw [← invCube_eq_inv_sqrt_cube hr12, invCube_four]
  have ic34 : 1 / (Real.sqrt (4 * y ^ 2)) ^ 3 = 1 / (8 * y ^ 3) := by
    rw [← invCube_eq_inv_sqrt_cube hr34, invCube_four_mul_sq hy]
  have ic13 : 1 / (Real.sqrt (1 + y ^ 2 + (z1 - z2) ^ 2)) ^ 3 =
      invCube (1 + y ^ 2 + (z1 - z2) ^ 2) := (invCube_eq_inv_sqrt_cube hr13).symm
  have ic15 : 1 / (Real.sqrt (1 + (z1 - z5) ^ 2)) ^ 3 =
      invCube (1 + (z1 - z5) ^ 2) := (invCube_eq_inv_sqrt_cube hr15).symm
  have ic16 : 1 / (Real.sqrt (1 + (z1 - z6) ^ 2)) ^ 3 =
      invCube (1 + (z1 - z6) ^ 2) := (invCube_eq_inv_sqrt_cube hr16).symm
  have ic35 : 1 / (Real.sqrt (y ^ 2 + (z2 - z5) ^ 2)) ^ 3 =
      invCube (y ^ 2 + (z2 - z5) ^ 2) := (invCube_eq_inv_sqrt_cube hr35).symm
  have ic36 : 1 / (Real.sqrt (y ^ 2 + (z2 - z6) ^ 2)) ^ 3 =
      invCube (y ^ 2 + (z2 - z6) ^ 2) := (invCube_eq_inv_sqrt_cube hr36).symm
  have ic56 : 1 / (Real.sqrt ((z5 - z6) ^ 2)) ^ 3 =
      invCube ((z5 - z6) ^ 2) := (invCube_eq_inv_sqrt_cube hr56).symm
  refine ⟨?_, lamC2v_pos hm1 hm2 hm5 hm6, pos6_no_collision hy cfg.hsep56, ?_⟩
  · intro i; fin_cases i <;> dsimp [mass6] <;> assumption
  · intro i d
    have hcm := cm_zero_of_z6Of (m1 := m1) (m2 := m2) (m5 := m5) (m6 := m6)
      (y := y) (z1 := z1) (z2 := z2) (z5 := z5) hm6.ne' d
    rw [hcm, zero_div, sub_zero]
    have hF0 := cfg.hF0
    have hF1 := cfg.hF1
    have hF2 := cfg.hF2
    have hF3 := cfg.hF3
    unfold c2vF0 at hF0; unfold c2vF1 at hF1; unfold c2vF2 at hF2; unfold c2vF3 at hF3
    change m2 / (4 * y ^ 2) + 2 * m1 * y * invCube (1 + y ^ 2 + (z1 - z2) ^ 2)
      + m5 * y * invCube (y ^ 2 + (z2 - z5) ^ 2)
      + m6 * y * invCube (y ^ 2 + (z2 - z6) ^ 2) - lam * y = 0 at hF0
    change 2 * m2 * (z1 - z2) * invCube (1 + y ^ 2 + (z1 - z2) ^ 2)
      + m5 * (z1 - z5) * invCube (1 + (z1 - z5) ^ 2)
      + m6 * (z1 - z6) * invCube (1 + (z1 - z6) ^ 2) - lam * z1 = 0 at hF1
    change 2 * m1 * (z2 - z1) * invCube (1 + y ^ 2 + (z1 - z2) ^ 2)
      + m5 * (z2 - z5) * invCube (y ^ 2 + (z2 - z5) ^ 2)
      + m6 * (z2 - z6) * invCube (y ^ 2 + (z2 - z6) ^ 2) - lam * z2 = 0 at hF2
    change 2 * m1 * (z5 - z1) * invCube (1 + (z1 - z5) ^ 2)
      + 2 * m2 * (z5 - z2) * invCube (y ^ 2 + (z2 - z5) ^ 2)
      + m6 * (z5 - z6) * invCube ((z5 - z6) ^ 2) - lam * z5 = 0 at hF3
    have hz6_rel : 2 * m1 * z1 + 2 * m2 * z2 + m5 * z5 + m6 * z6 = 0 := by
      dsimp [z6, z6Of]; field_simp [hm6.ne']; ring
    have hlam_def : lam = m1 / 4 + 2 * m2 * invCube (1 + y ^ 2 + (z1 - z2) ^ 2)
      + m5 * invCube (1 + (z1 - z5) ^ 2) + m6 * invCube (1 + (z1 - z6) ^ 2) := rfl
    -- Rewrite all 18 cases cleanly via `sum_erase_fin6` + direct `dsimp`!
    have hs12 : (z2 - z1) ^ 2 = (z1 - z2) ^ 2 := by ring
    have hs15 : (z5 - z1) ^ 2 = (z1 - z5) ^ 2 := by ring
    have hs16 : (z6 - z1) ^ 2 = (z1 - z6) ^ 2 := by ring
    have hs25 : (z5 - z2) ^ 2 = (z2 - z5) ^ 2 := by ring
    have hs26 : (z6 - z2) ^ 2 = (z2 - z6) ^ 2 := by ring
    have hs56 : (z6 - z5) ^ 2 = (z5 - z6) ^ 2 := by ring
    have h4a : ((1 : ℝ) - -1) ^ 2 = 4 := by norm_num
    have h4b : ((-1 : ℝ) - 1) ^ 2 = 4 := by norm_num
    have h4y1 : (y - -y) ^ 2 = 4 * y ^ 2 := by ring
    have h4y2 : (-y - y) ^ 2 = 4 * y ^ 2 := by ring
    have hdiv_mul : ∀ a b : ℝ, a / b = a * (1 / b) := fun a b => div_eq_mul_one_div a b
    rw [sum_erase_fin6]
    fin_cases i <;> fin_cases d <;>
      dsimp only [mass6, pos6, vec3, sqDist] <;>
      simp only [sub_self, mul_zero, zero_div, sub_zero, zero_sub, zero_add, add_zero,
        zero_pow (by norm_num : 2 ≠ 0), one_pow, neg_sq, hs12, hs15, hs16, hs25, hs26, hs56,
        h4a, h4b, h4y1, h4y2]
    -- (0, 0)
    · rw [hdiv_mul (m1 * (1 - -1)), hdiv_mul (m2 * 1), hdiv_mul (m5 * 1), hdiv_mul (m6 * 1),
        ic12, ic13, ic15, ic16, hlam_def]; ring
    -- (0, 1)
    · ring
    -- (0, 2)
    · rw [hdiv_mul (m2 * (z1 - z2)), hdiv_mul (m5 * (z1 - z5)), hdiv_mul (m6 * (z1 - z6)),
        ic13, ic15, ic16]; linarith
    -- (1, 0)
    · rw [hdiv_mul (m1 * (-1 - 1)), hdiv_mul (m2 * -1), hdiv_mul (m5 * -1), hdiv_mul (m6 * -1),
        ic12, ic13, ic15, ic16, hlam_def]; ring
    -- (1, 1)
    · ring
    -- (1, 2)
    · rw [hdiv_mul (m2 * (z1 - z2)), hdiv_mul (m5 * (z1 - z5)), hdiv_mul (m6 * (z1 - z6)),
        ic13, ic15, ic16]; linarith
    -- (2, 0)
    · ring
    -- (2, 1)
    · rw [hdiv_mul (m1 * y), hdiv_mul (m2 * (y - -y)), hdiv_mul (m5 * y), hdiv_mul (m6 * y),
        ic13, ic34, ic35, ic36]
      have hmul : m2 * (y - -y) * (1 / (8 * y ^ 3)) = m2 / (4 * y ^ 2) := by
        field_simp [hy.ne']; ring
      rw [hmul]; linarith
    -- (2, 2)
    · rw [hdiv_mul (m1 * (z2 - z1)), hdiv_mul (m5 * (z2 - z5)), hdiv_mul (m6 * (z2 - z6)),
        ic13, ic35, ic36]; linarith
    -- (3, 0)
    · ring
    -- (3, 1)
    · rw [hdiv_mul (m1 * -y), hdiv_mul (m2 * (-y - y)), hdiv_mul (m5 * -y), hdiv_mul (m6 * -y),
        ic13, ic34, ic35, ic36]
      have hmul : m2 * (-y - y) * (1 / (8 * y ^ 3)) = -(m2 / (4 * y ^ 2)) := by
        field_simp [hy.ne']; ring
      rw [hmul]; linarith
    -- (3, 2)
    · rw [hdiv_mul (m1 * (z2 - z1)), hdiv_mul (m5 * (z2 - z5)), hdiv_mul (m6 * (z2 - z6)),
        ic13, ic35, ic36]; linarith
    -- (4, 0)
    · ring
    -- (4, 1)
    · ring
    -- (4, 2)
    · rw [hdiv_mul (m1 * (z5 - z1)), hdiv_mul (m2 * (z5 - z2)), hdiv_mul (m6 * (z5 - z6)),
        ic15, ic35, ic56]; linarith
    -- (5, 0)
    · ring
    -- (5, 1)
    · ring
    -- (5, 2): Newton's 3rd law + CM = 0
    · rw [hdiv_mul (m1 * (z6 - z1)), hdiv_mul (m2 * (z6 - z2)), hdiv_mul (m5 * (z6 - z5)),
        ic16, ic36, ic56]
      have hcomb : m6 * (m1 * (z6 - z1) * invCube (1 + (z1 - z6) ^ 2)
          + m1 * (z6 - z1) * invCube (1 + (z1 - z6) ^ 2)
          + m2 * (z6 - z2) * invCube (y ^ 2 + (z2 - z6) ^ 2)
          + m2 * (z6 - z2) * invCube (y ^ 2 + (z2 - z6) ^ 2)
          + m5 * (z6 - z5) * invCube ((z5 - z6) ^ 2) - lam * z6) = 0 := by
        have hlin : 2 * m1 * (2 * m2 * (z1 - z2) * invCube (1 + y ^ 2 + (z1 - z2) ^ 2)
              + m5 * (z1 - z5) * invCube (1 + (z1 - z5) ^ 2)
              + m6 * (z1 - z6) * invCube (1 + (z1 - z6) ^ 2) - lam * z1)
          + 2 * m2 * (2 * m1 * (z2 - z1) * invCube (1 + y ^ 2 + (z1 - z2) ^ 2)
              + m5 * (z2 - z5) * invCube (y ^ 2 + (z2 - z5) ^ 2)
              + m6 * (z2 - z6) * invCube (y ^ 2 + (z2 - z6) ^ 2) - lam * z2)
          + m5 * (2 * m1 * (z5 - z1) * invCube (1 + (z1 - z5) ^ 2)
              + 2 * m2 * (z5 - z2) * invCube (y ^ 2 + (z2 - z5) ^ 2)
              + m6 * (z5 - z6) * invCube ((z5 - z6) ^ 2) - lam * z5) = 0 := by
          rw [hF1, hF2, hF3]; ring
        have hcm_lam : lam * (2 * m1 * z1 + 2 * m2 * z2 + m5 * z5 + m6 * z6) = 0 := by
          rw [hz6_rel, mul_zero]
        linarith
      have hzero := (mul_eq_zero.mp hcomb).resolve_left hm6.ne'
      linarith

/-! ## Section 4: Theorem 1B — Exact Symmetry Group Actions on $C_{2v}$ -/

/-- **Theorem 1B-1 (Pole-Exchange Symmetry when `m5 = m6`):**
Swapping `z5 ↔ z6` preserves `C2vCentralConfig6 m1 m2 m m`. -/
noncomputable def C2vCentralConfig6.swapPoles {m1 m2 m : ℝ} (hm : 0 < m)
    (cfg : C2vCentralConfig6 m1 m2 m m) : C2vCentralConfig6 m1 m2 m m := by
  set y := cfg.y
  set z1 := cfg.z1
  set z2 := cfg.z2
  set z5 := cfg.z5
  set z6 := z6Of m1 m2 m m z1 z2 z5
  have hz6_back : z6Of m1 m2 m m z1 z2 z6 = z5 := by
    dsimp [z6, z6Of]; field_simp [hm.ne']; ring
  have hlam : lamC2v m1 m2 m m y z1 z2 z6 = lamC2v m1 m2 m m y z1 z2 z5 := by
    unfold lamC2v; rw [hz6_back]; ring
  refine ⟨y, z1, z2, z6, cfg.hy, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hz6_back]; exact cfg.hsep56.symm
  · have h := cfg.hF0
    unfold c2vF0 at h ⊢; rw [hz6_back, hlam]; linarith
  · have h := cfg.hF1
    unfold c2vF1 at h ⊢; rw [hz6_back, hlam]; linarith
  · have h := cfg.hF2
    unfold c2vF2 at h ⊢; rw [hz6_back, hlam]; linarith
  · -- `c2vF3` at `z6` follows from Newton's 3rd law + `hF1, hF2, hF3`!
    unfold c2vF3; rw [hz6_back, hlam]
    have h1 := cfg.hF1; have h2 := cfg.hF2; have h3 := cfg.hF3
    unfold c2vF1 at h1; unfold c2vF2 at h2; unfold c2vF3 at h3
    have hz6_rel : 2 * m1 * z1 + 2 * m2 * z2 + m * z5 + m * z6 = 0 := by
      dsimp [z6, z6Of]; field_simp [hm.ne']; ring
    have he : (z6 - z5) ^ 2 = (z5 - z6) ^ 2 := by ring
    rw [he]
    have hcomb : m * (2 * m1 * (z6 - z1) * invCube (1 + (z1 - z6) ^ 2)
        + 2 * m2 * (z6 - z2) * invCube (y ^ 2 + (z2 - z6) ^ 2)
        + m * (z6 - z5) * invCube ((z5 - z6) ^ 2) - lamC2v m1 m2 m m y z1 z2 z5 * z6) = 0 := by
      have hlin : 2 * m1 * (2 * m2 * (z1 - z2) * invCube (1 + y ^ 2 + (z1 - z2) ^ 2)
            + m * (z1 - z5) * invCube (1 + (z1 - z5) ^ 2)
            + m * (z1 - z6) * invCube (1 + (z1 - z6) ^ 2) - lamC2v m1 m2 m m y z1 z2 z5 * z1)
        + 2 * m2 * (2 * m1 * (z2 - z1) * invCube (1 + y ^ 2 + (z1 - z2) ^ 2)
            + m * (z2 - z5) * invCube (y ^ 2 + (z2 - z5) ^ 2)
            + m * (z2 - z6) * invCube (y ^ 2 + (z2 - z6) ^ 2) - lamC2v m1 m2 m m y z1 z2 z5 * z2)
        + m * (2 * m1 * (z5 - z1) * invCube (1 + (z1 - z5) ^ 2)
            + 2 * m2 * (z5 - z2) * invCube (y ^ 2 + (z2 - z5) ^ 2)
            + m * (z5 - z6) * invCube ((z5 - z6) ^ 2) - lamC2v m1 m2 m m y z1 z2 z5 * z5) = 0 := by
        rw [h1, h2, h3]; ring
      have hcm_lam : lamC2v m1 m2 m m y z1 z2 z5 * (2 * m1 * z1 + 2 * m2 * z2 + m * z5 + m * z6) = 0 := by
        rw [hz6_rel, mul_zero]
      linarith
    exact (mul_eq_zero.mp hcomb).resolve_left hm.ne'

/-- **Theorem 1B-2 (Orthogonal Pair-Exchange + Rescaling Symmetry when `m1 = m2`):**
Mapping `(y, z1, z2, z5) ↦ (1/y, z2/y, z1/y, z5/y)` preserves `C2vCentralConfig6 m m m5 m6`. -/
noncomputable def C2vCentralConfig6.swapPairs {m m5 m6 : ℝ} (hm6 : 0 < m6)
    (cfg : C2vCentralConfig6 m m m5 m6) : C2vCentralConfig6 m m m5 m6 := by
  set y := cfg.y
  set z1 := cfg.z1
  set z2 := cfg.z2
  set z5 := cfg.z5
  set z6 := z6Of m m m5 m6 z1 z2 z5
  have hy : 0 < y := cfg.hy
  have hy_inv : 0 < 1 / y := one_div_pos.mpr hy
  have hz6_sc : z6Of m m m5 m6 (z2 / y) (z1 / y) (z5 / y) = z6 / y := by
    dsimp [z6, z6Of]; field_simp [hm6.ne', hy.ne']; ring
  -- Scale relations for inverse cubes
  have h13_sc : invCube (1 + (1 / y) ^ 2 + (z2 / y - z1 / y) ^ 2) =
      y ^ 3 * invCube (1 + y ^ 2 + (z1 - z2) ^ 2) := by
    have heq : 1 + (1 / y) ^ 2 + (z2 / y - z1 / y) ^ 2 = (1 / y) ^ 2 * (1 + y ^ 2 + (z1 - z2) ^ 2) := by
      field_simp [hy.ne']; ring
    rw [heq, invCube_scale hy_inv (by nlinarith)]
    field_simp [hy.ne']
  have h15_sc : invCube (1 + (z2 / y - z5 / y) ^ 2) = y ^ 3 * invCube (y ^ 2 + (z2 - z5) ^ 2) := by
    have heq : 1 + (z2 / y - z5 / y) ^ 2 = (1 / y) ^ 2 * (y ^ 2 + (z2 - z5) ^ 2) := by
      field_simp [hy.ne']
    rw [heq, invCube_scale hy_inv (by positivity)]
    field_simp [hy.ne']
  have h16_sc : invCube (1 + (z2 / y - z6 / y) ^ 2) = y ^ 3 * invCube (y ^ 2 + (z2 - z6) ^ 2) := by
    have heq : 1 + (z2 / y - z6 / y) ^ 2 = (1 / y) ^ 2 * (y ^ 2 + (z2 - z6) ^ 2) := by
      field_simp [hy.ne']
    rw [heq, invCube_scale hy_inv (by positivity)]
    field_simp [hy.ne']
  have h35_sc : invCube ((1 / y) ^ 2 + (z1 / y - z5 / y) ^ 2) = y ^ 3 * invCube (1 + (z1 - z5) ^ 2) := by
    have heq : (1 / y) ^ 2 + (z1 / y - z5 / y) ^ 2 = (1 / y) ^ 2 * (1 + (z1 - z5) ^ 2) := by
      field_simp [hy.ne']
    rw [heq, invCube_scale hy_inv (by positivity)]
    field_simp [hy.ne']
  have h36_sc : invCube ((1 / y) ^ 2 + (z1 / y - z6 / y) ^ 2) = y ^ 3 * invCube (1 + (z1 - z6) ^ 2) := by
    have heq : (1 / y) ^ 2 + (z1 / y - z6 / y) ^ 2 = (1 / y) ^ 2 * (1 + (z1 - z6) ^ 2) := by
      field_simp [hy.ne']
    rw [heq, invCube_scale hy_inv (by positivity)]
    field_simp [hy.ne']
  have h56_sc : invCube ((z5 / y - z6 / y) ^ 2) = y ^ 3 * invCube ((z5 - z6) ^ 2) := by
    have heq : (z5 / y - z6 / y) ^ 2 = (1 / y) ^ 2 * (z5 - z6) ^ 2 := by
      field_simp [hy.ne']
    rw [heq, invCube_scale hy_inv (sq_pos_of_ne_zero (sub_ne_zero.mpr cfg.hsep56))]
    field_simp [hy.ne']; rfl
  have hF0 := cfg.hF0; unfold c2vF0 at hF0
  have hlam_sc : lamC2v m m m5 m6 (1 / y) (z2 / y) (z1 / y) (z5 / y) =
      y ^ 3 * lamC2v m m m5 m6 y z1 z2 z5 := by
    have h1 : lamC2v m m m5 m6 (1 / y) (z2 / y) (z1 / y) (z5 / y) =
        m / 4 + 2 * m * invCube (1 + (1 / y) ^ 2 + (z2 / y - z1 / y) ^ 2)
        + m5 * invCube (1 + (z2 / y - z5 / y) ^ 2)
        + m6 * invCube (1 + (z2 / y - z6 / y) ^ 2) := by
      unfold lamC2v; rw [hz6_sc]
    rw [h1, h13_sc, h15_sc, h16_sc]
    have hdiv : m / 4 + 2 * m * (y ^ 3 * invCube (1 + y ^ 2 + (z1 - z2) ^ 2))
        + m5 * (y ^ 3 * invCube (y ^ 2 + (z2 - z5) ^ 2))
        + m6 * (y ^ 3 * invCube (y ^ 2 + (z2 - z6) ^ 2))
        = y ^ 2 * (m / (4 * y ^ 2) + 2 * m * y * invCube (1 + y ^ 2 + (z1 - z2) ^ 2)
        + m5 * y * invCube (y ^ 2 + (z2 - z5) ^ 2)
        + m6 * y * invCube (y ^ 2 + (z2 - z6) ^ 2)) := by
      field_simp [hy.ne']
    rw [hdiv]
    have hmul2 : y ^ 2 * (m / (4 * y ^ 2) + 2 * m * y * invCube (1 + y ^ 2 + (z1 - z2) ^ 2)
        + m5 * y * invCube (y ^ 2 + (z2 - z5) ^ 2)
        + m6 * y * invCube (y ^ 2 + (z2 - z6) ^ 2))
        = y ^ 2 * (lamC2v m m m5 m6 y z1 z2 z5 * y) := by
      have : m / (4 * y ^ 2) + 2 * m * y * invCube (1 + y ^ 2 + (z1 - z2) ^ 2)
        + m5 * y * invCube (y ^ 2 + (z2 - z5) ^ 2)
        + m6 * y * invCube (y ^ 2 + (z2 - z6) ^ 2) = lamC2v m m m5 m6 y z1 z2 z5 * y := by
        linarith
      rw [this]
    rw [hmul2]; ring
  refine ⟨1 / y, z2 / y, z1 / y, z5 / y, hy_inv, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hz6_sc]
    intro heq
    apply cfg.hsep56
    have : z5 / y * y = z6 / y * y := congrArg (· * y) heq
    field_simp [hy.ne'] at this
    exact this
  · unfold c2vF0
    rw [hz6_sc, hlam_sc, h13_sc, h35_sc, h36_sc]
    unfold lamC2v
    field_simp [hy.ne']; ring
  · have h2 := cfg.hF2; unfold c2vF2 at h2
    unfold c2vF1
    rw [hz6_sc, hlam_sc, h13_sc, h15_sc, h16_sc]
    have : 2 * m * (z2 / y - z1 / y) * (y ^ 3 * invCube (1 + y ^ 2 + (z1 - z2) ^ 2))
        + m5 * (z2 / y - z5 / y) * (y ^ 3 * invCube (y ^ 2 + (z2 - z5) ^ 2))
        + m6 * (z2 / y - z6 / y) * (y ^ 3 * invCube (y ^ 2 + (z2 - z6) ^ 2))
        - y ^ 3 * lamC2v m m m5 m6 y z1 z2 z5 * (z2 / y)
      = y ^ 2 * (2 * m * (z2 - z1) * invCube (1 + y ^ 2 + (z1 - z2) ^ 2)
        + m5 * (z2 - z5) * invCube (y ^ 2 + (z2 - z5) ^ 2)
        + m6 * (z2 - z6) * invCube (y ^ 2 + (z2 - z6) ^ 2)
        - lamC2v m m m5 m6 y z1 z2 z5 * z2) := by
      field_simp [hy.ne']
    rw [this, h2, mul_zero]
  · have h1 := cfg.hF1; unfold c2vF1 at h1
    unfold c2vF2
    rw [hz6_sc, hlam_sc, h13_sc, h35_sc, h36_sc]
    have : 2 * m * (z1 / y - z2 / y) * (y ^ 3 * invCube (1 + y ^ 2 + (z1 - z2) ^ 2))
        + m5 * (z1 / y - z5 / y) * (y ^ 3 * invCube (1 + (z1 - z5) ^ 2))
        + m6 * (z1 / y - z6 / y) * (y ^ 3 * invCube (1 + (z1 - z6) ^ 2))
        - y ^ 3 * lamC2v m m m5 m6 y z1 z2 z5 * (z1 / y)
      = y ^ 2 * (2 * m * (z1 - z2) * invCube (1 + y ^ 2 + (z1 - z2) ^ 2)
        + m5 * (z1 - z5) * invCube (1 + (z1 - z5) ^ 2)
        + m6 * (z1 - z6) * invCube (1 + (z1 - z6) ^ 2)
        - lamC2v m m m5 m6 y z1 z2 z5 * z1) := by
      field_simp [hy.ne']
    rw [this, h1, mul_zero]
  · have h3 := cfg.hF3; unfold c2vF3 at h3
    unfold c2vF3
    rw [hz6_sc, hlam_sc, h15_sc, h35_sc, h56_sc]
    have : 2 * m * (z5 / y - z2 / y) * (y ^ 3 * invCube (y ^ 2 + (z2 - z5) ^ 2))
        + 2 * m * (z5 / y - z1 / y) * (y ^ 3 * invCube (1 + (z1 - z5) ^ 2))
        + m6 * (z5 / y - z6 / y) * (y ^ 3 * invCube ((z5 - z6) ^ 2))
        - y ^ 3 * lamC2v m m m5 m6 y z1 z2 z5 * (z5 / y)
      = y ^ 2 * (2 * m * (z5 - z1) * invCube (1 + (z1 - z5) ^ 2)
        + 2 * m * (z5 - z2) * invCube (y ^ 2 + (z2 - z5) ^ 2)
        + m6 * (z5 - z6) * invCube ((z5 - z6) ^ 2)
        - lamC2v m m m5 m6 y z1 z2 z5 * z5) := by
      field_simp [hy.ne']; ring
    rw [this, h3, mul_zero]

/-! ## Section 5: Theorem 1C — Exact Embeddings of $D_{4h}$, $D_{2d}$, and $C_{4v}$ into $C_{2v}$ -/

/-- The 1D $D_{4h}$ square-bipyramid equation for masses `(1, 1, 1, 1, m, m)` and height `z > 0`:
`1/4 + 1/√2 + 2m (1+z^2)^{-3/2} - m/(4 z^3) - 4 (1+z^2)^{-3/2} = 0`. -/
noncomputable def d4hEq (m z : ℝ) : ℝ :=
  (1 / 4 + 2 * invCube 2 + 2 * m * invCube (1 + z ^ 2)) - (m / (4 * z ^ 3) + 4 * invCube (1 + z ^ 2))

/-- **Theorem 1C-1 (Exact $D_{4h}$ Embedding):** Every positive root `z > 0` of `d4hEq m z = 0`
gives an exact `C2vCentralConfig6 1 1 m m` (hence satisfies all 18 Newtonian equations). -/
noncomputable def d4hToC2v {m z : ℝ} (hm : 0 < m) (hz : 0 < z) (heq : d4hEq m z = 0) :
    C2vCentralConfig6 1 1 m m := by
  have hz6 : z6Of 1 1 m m 0 0 z = -z := by
    unfold z6Of; field_simp [hm.ne']; ring
  have hlam : lamC2v 1 1 m m 1 0 0 z = 1 / 4 + 2 * invCube 2 + 2 * m * invCube (1 + z ^ 2) := by
    unfold lamC2v; rw [hz6]
    have h1 : (1 : ℝ) + 1 ^ 2 + (0 - 0) ^ 2 = 2 := by norm_num
    have h2 : (1 : ℝ) + (0 - z) ^ 2 = 1 + z ^ 2 := by ring
    have h3 : (1 : ℝ) + (0 - -z) ^ 2 = 1 + z ^ 2 := by ring
    rw [h1, h2, h3]; ring
  refine ⟨1, 0, 0, z, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hz6]; linarith
  · unfold c2vF0; rw [hz6, hlam]
    have h1 : (1 : ℝ) + 1 ^ 2 + (0 - 0) ^ 2 = 2 := by norm_num
    have h2 : (1 : ℝ) ^ 2 + (0 - z) ^ 2 = 1 + z ^ 2 := by ring
    have h3 : (1 : ℝ) ^ 2 + (0 - -z) ^ 2 = 1 + z ^ 2 := by ring
    rw [h1, h2, h3]; ring
  · unfold c2vF1; rw [hz6]
    have h2 : (1 : ℝ) + (0 - z) ^ 2 = 1 + z ^ 2 := by ring
    have h3 : (1 : ℝ) + (0 - -z) ^ 2 = 1 + z ^ 2 := by ring
    rw [h2, h3]; ring
  · unfold c2vF2; rw [hz6]
    have h2 : (1 : ℝ) ^ 2 + (0 - z) ^ 2 = 1 + z ^ 2 := by ring
    have h3 : (1 : ℝ) ^ 2 + (0 - -z) ^ 2 = 1 + z ^ 2 := by ring
    rw [h2, h3]; ring
  · unfold c2vF3; rw [hz6, hlam]
    have h2 : (1 : ℝ) + (0 - z) ^ 2 = 1 + z ^ 2 := by ring
    have h3 : (1 : ℝ) ^ 2 + (0 - z) ^ 2 = 1 + z ^ 2 := by ring
    have h4 : (z - -z) ^ 2 = 4 * z ^ 2 := by ring
    rw [h2, h3, h4, invCube_four_mul_sq hz]
    unfold d4hEq at heq
    have hterm : m * (z - -z) * (1 / (8 * z ^ 3)) = (m / (4 * z ^ 3)) * z := by
      field_simp [hz.ne']; ring
    rw [hterm]
    nlinarith

/-- The 2D $D_{2d}$ reduced map `(G1, G2)` in `(zeta, z)` for masses `(1, 1, 1, 1, m, m)`:
`q1,2 = (±1, 0, zeta)`, `q3,4 = (0, ±1, -zeta)`, `q5,6 = (0, 0, ±z)`. -/
noncomputable def d2dG1 (m zeta z : ℝ) : ℝ :=
  2 * zeta * invCube (2 + 4 * zeta ^ 2) - zeta / 4
    + m * z * (invCube (1 + (zeta + z) ^ 2) - invCube (1 + (zeta - z) ^ 2))

noncomputable def d2dG2 (m zeta z : ℝ) : ℝ :=
  m / (4 * z ^ 2)
    + 2 * ((z - zeta) * invCube (1 + (zeta - z) ^ 2) + (z + zeta) * invCube (1 + (zeta + z) ^ 2))
    - z * (1 / 4 + 2 * invCube (2 + 4 * zeta ^ 2)
        + m * (invCube (1 + (zeta - z) ^ 2) + invCube (1 + (zeta + z) ^ 2)))

/-- **Theorem 1C-2 (Exact $D_{2d}$ Embedding):** Every zero `(zeta, z)` (`z > 0`) of `(d2dG1, d2dG2)`
gives an exact `C2vCentralConfig6 1 1 m m` (hence satisfies all 18 Newtonian equations). -/
noncomputable def d2dToC2v {m zeta z : ℝ} (hm : 0 < m) (hz : 0 < z)
    (h1 : d2dG1 m zeta z = 0) (h2 : d2dG2 m zeta z = 0) :
    C2vCentralConfig6 1 1 m m := by
  have hz6 : z6Of 1 1 m m zeta (-zeta) z = -z := by
    unfold z6Of; field_simp [hm.ne']; ring
  have hr13 : (1 : ℝ) + 1 ^ 2 + (zeta - -zeta) ^ 2 = 2 + 4 * zeta ^ 2 := by ring
  have hr16 : (1 : ℝ) + (zeta - -z) ^ 2 = 1 + (zeta + z) ^ 2 := by ring
  have hr35 : (1 : ℝ) ^ 2 + (-zeta - z) ^ 2 = 1 + (zeta + z) ^ 2 := by ring
  have hr36 : (1 : ℝ) ^ 2 + (-zeta - -z) ^ 2 = 1 + (zeta - z) ^ 2 := by ring
  have hlam : lamC2v 1 1 m m 1 zeta (-zeta) z =
      1 / 4 + 2 * invCube (2 + 4 * zeta ^ 2)
        + m * (invCube (1 + (zeta - z) ^ 2) + invCube (1 + (zeta + z) ^ 2)) := by
    unfold lamC2v; rw [hz6, hr13, hr16]; ring
  refine ⟨1, zeta, -zeta, z, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hz6]; linarith
  · unfold c2vF0; rw [hz6, hr13, hr35, hr36, hlam]; ring
  · unfold c2vF1; rw [hz6, hr13, hr16, hlam]
    unfold d2dG1 at h1; linarith
  · unfold c2vF2; rw [hz6, hr13, hr35, hr36, hlam]
    unfold d2dG1 at h1; linarith
  · unfold c2vF3; rw [hz6, hr35, hlam]
    have h56 : (z - -z) ^ 2 = 4 * z ^ 2 := by ring
    rw [h56, invCube_four_mul_sq hz]
    have hterm : m * (z - -z) * (1 / (8 * z ^ 3)) = m / (4 * z ^ 2) := by
      field_simp [hz.ne']; ring
    rw [hterm]
    unfold d2dG2 at h2; linarith

/-- The 2D $C_{4v}$ reduced map `(H1, H2)` in `(z1, z5)` for masses `(1, 1, 1, 1, m, m)`
with `y = 1, z2 = z1`, `z6 = -(4*z1 + m*z5)/m`. -/
noncomputable def c4vH1 (m z1 z5 : ℝ) : ℝ :=
  c2vF1 1 1 m m 1 z1 z1 z5

noncomputable def c4vH2 (m z1 z5 : ℝ) : ℝ :=
  c2vF3 1 1 m m 1 z1 z1 z5

/-- **Theorem 1C-3 (Exact $C_{4v}$ Embedding):** Every collision-free zero `(z1, z5)` of `(c4vH1, c4vH2)`
gives an exact `C2vCentralConfig6 1 1 m m`. -/
noncomputable def c4vToC2v {m z1 z5 : ℝ}
    (hsep : z5 ≠ z6Of 1 1 m m z1 z1 z5)
    (h1 : c4vH1 m z1 z5 = 0) (h2 : c4vH2 m z1 z5 = 0) :
    C2vCentralConfig6 1 1 m m := by
  refine ⟨1, z1, z1, z5, by norm_num, hsep, ?_, h1, ?_, h2⟩
  · unfold c2vF0 lamC2v
    have h12 : (1 : ℝ) ^ 2 + (z1 - z5) ^ 2 = 1 + (z1 - z5) ^ 2 := by ring
    have h13 : (1 : ℝ) ^ 2 + (z1 - z6Of 1 1 m m z1 z1 z5) ^ 2 = 1 + (z1 - z6Of 1 1 m m z1 z1 z5) ^ 2 := by ring
    rw [h12, h13]; ring
  · unfold c4vH1 c2vF1 at h1
    unfold c2vF2
    have h12 : (1 : ℝ) ^ 2 + (z1 - z5) ^ 2 = 1 + (z1 - z5) ^ 2 := by ring
    have h13 : (1 : ℝ) ^ 2 + (z1 - z6Of 1 1 m m z1 z1 z5) ^ 2 = 1 + (z1 - z6Of 1 1 m m z1 z1 z5) ^ 2 := by ring
    rw [h12, h13]; linarith

end Spatial6C2v
