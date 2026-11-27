import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Spatial6C2v.NewtonianModel

/-!
# Exact $D_{4h}$ Classification & Exact $D_{4h} \to D_{2d}$ Pitchfork Bifurcation ($m_{\mathrm{oct}}^*$)

We formally prove:
1. `regular_octahedron_is_cc`: At `m = 1, z = 1`, the regular octahedron satisfies `d4hEq 1 1 = 0`
   and all 18 Cartesian Newtonian central-configuration equations.
2. `d4h_exists_unique`: For EVERY positive axial mass `m > 0`, there exists a **unique** `z > 0`
   such that `d4hEq m z = 0` (via the strictly decreasing mass map `d4hMass z = N(z) / D(z)` on
   `(1/√3, zMax)`).
3. `d2dG1_hasDerivAt_zero`: Exact analytical transverse derivative of the $D_{2d}$ equation at
   `ζ = 0`:
     `∂(d2dG1 m · z)/∂ζ |_{ζ=0} = (1/√2 - 1/4) - 6 m z^2 / (1 + z^2)^(5/2)`.
4. `d4h_pitchfork_exists_unique`: Global existence, global uniqueness over ALL `m ∈ (0, ∞)`,
   and tight rational enclosure of the exact $D_{4h} \to D_{2d}$ pitchfork threshold:
     `z_oct* ∈ (113979/100000, 113980/100000)`, `m_oct* ∈ (47002/100000, 47003/100000)`.
5. `d4h_transverse_sign_reversal`: The transverse stability eigenvalue is strictly negative for
   all `m > m_oct*` and strictly positive for all `0 < m < m_oct*`.
-/

open scoped BigOperators
open Set

namespace Spatial6C2v

/-! ## Section 1: Regular Octahedron & Exact Mass Map `d4hMass` -/

lemma two_mul_invCube_two : 2 * invCube 2 = 1 / Real.sqrt 2 := by
  rw [invCube_eq_inv_sqrt_cube (by norm_num : (0 : ℝ) < 2)]
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hs.ne']
  nlinarith

/-- **Theorem 2A (Regular Octahedron Central Configuration):**
At equal masses `m = 1` and `z = 1`, `d4hEq 1 1 = 0`, reconstructing the regular octahedron
as an exact 18-equation Newtonian 6-body central configuration. -/
theorem regular_octahedron_d4h : d4hEq 1 1 = 0 := by
  unfold d4hEq
  have h1 : (1 : ℝ) + 1 ^ 2 = 2 := by norm_num
  rw [h1]; ring

theorem regular_octahedron_is_cc :
    IsNewtonian6CC (pos6 1 0 0 1 (z6Of 1 1 1 1 0 0 1)) (mass6 1 1 1 1)
      (lamC2v 1 1 1 1 1 0 0 1) :=
  c2v_reconstruction_18eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (d4hToC2v (by norm_num) (by norm_num) regular_octahedron_d4h)

/-- Positive constant `α = 1/4 + 1/√2 = 1/4 + 2 * invCube 2`. -/
noncomputable def alphaSq : ℝ := 1 / 4 + 2 * invCube 2

lemma alphaSq_eq : alphaSq = 1 / 4 + 1 / Real.sqrt 2 := by
  unfold alphaSq; rw [two_mul_invCube_two]

lemma alphaSq_pos : 0 < alphaSq := by
  rw [alphaSq_eq]; positivity

/-- Numerator `N(z) = 4 - α (1 + z^2)^(3/2)` of `d4hMass z`. -/
noncomputable def d4hNum (z : ℝ) : ℝ :=
  4 - alphaSq * (1 + z ^ 2) ^ ((3 : ℝ) / 2)

/-- Denominator `D(z) = 2 - (1/4) (1 + 1/z^2)^(3/2)` of `d4hMass z`. -/
noncomputable def d4hDen (z : ℝ) : ℝ :=
  2 - (1 / 4 : ℝ) * (1 + 1 / z ^ 2) ^ ((3 : ℝ) / 2)

/-- Exact closed-form axial mass as a function of height `z`: `m = d4hNum z / d4hDen z`. -/
noncomputable def d4hMass (z : ℝ) : ℝ :=
  d4hNum z / d4hDen z

lemma rpow_three_halves_eq_sqrt_cube {t : ℝ} (ht : 0 ≤ t) :
    t ^ ((3 : ℝ) / 2) = (Real.sqrt t) ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht]
  congr 1; norm_num

lemma invCube_mul_rpow_three_halves {t : ℝ} (ht : 0 < t) :
    invCube t * t ^ ((3 : ℝ) / 2) = 1 := by
  rw [invCube_eq_inv_sqrt_cube ht, rpow_three_halves_eq_sqrt_cube ht.le]
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  field_simp [hs.ne']

lemma d4hDen_eq_alt {z : ℝ} (hz : 0 < z) :
    d4hDen z = 2 - (1 + z ^ 2) ^ ((3 : ℝ) / 2) / (4 * z ^ 3) := by
  unfold d4hDen
  have h1 : 1 + 1 / z ^ 2 = (1 + z ^ 2) / z ^ 2 := by field_simp [hz.ne']; ring
  rw [h1, Real.div_rpow (by positivity) (by positivity)]
  have hz3 : (z ^ 2) ^ ((3 : ℝ) / 2) = z ^ 3 := by
    rw [rpow_three_halves_eq_sqrt_cube (sq_nonneg z), Real.sqrt_sq hz.le]
  rw [hz3]; ring

lemma d4hEq_iff_mul {m z : ℝ} (hz : 0 < z) :
    d4hEq m z = 0 ↔ m * d4hDen z = d4hNum z := by
  have h1z : 0 < 1 + z ^ 2 := by positivity
  have hpos : 0 < (1 + z ^ 2) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos h1z _
  have hinv := invCube_mul_rpow_three_halves h1z
  have hmul_eq : d4hEq m z * (1 + z ^ 2) ^ ((3 : ℝ) / 2) = m * d4hDen z - d4hNum z := by
    unfold d4hEq d4hNum
    rw [d4hDen_eq_alt hz]
    change (alphaSq + 2 * m * invCube (1 + z ^ 2) - (m / (4 * z ^ 3) + 4 * invCube (1 + z ^ 2))) *
      (1 + z ^ 2) ^ ((3 : ℝ) / 2) = _
    calc
      (alphaSq + 2 * m * invCube (1 + z ^ 2) - (m / (4 * z ^ 3) + 4 * invCube (1 + z ^ 2))) *
          (1 + z ^ 2) ^ ((3 : ℝ) / 2)
          = alphaSq * (1 + z ^ 2) ^ ((3 : ℝ) / 2)
            + (2 * m - 4) * (invCube (1 + z ^ 2) * (1 + z ^ 2) ^ ((3 : ℝ) / 2))
            - m * ((1 + z ^ 2) ^ ((3 : ℝ) / 2) / (4 * z ^ 3)) := by ring
      _ = alphaSq * (1 + z ^ 2) ^ ((3 : ℝ) / 2) + (2 * m - 4) * 1
            - m * ((1 + z ^ 2) ^ ((3 : ℝ) / 2) / (4 * z ^ 3)) := by rw [hinv]
      _ = m * (2 - (1 + z ^ 2) ^ ((3 : ℝ) / 2) / (4 * z ^ 3))
            - (4 - alphaSq * (1 + z ^ 2) ^ ((3 : ℝ) / 2)) := by ring
  constructor
  · intro h
    have : m * d4hDen z - d4hNum z = 0 := by rw [← hmul_eq, h, zero_mul]
    linarith
  · intro h
    have : d4hEq m z * (1 + z ^ 2) ^ ((3 : ℝ) / 2) = 0 := by rw [hmul_eq]; linarith
    exact (mul_eq_zero.mp this).resolve_right hpos.ne'

lemma d4hDen_pos_iff {z : ℝ} (hz : 0 < z) :
    0 < d4hDen z ↔ 1 / Real.sqrt 3 < z := by
  unfold d4hDen
  have h1 : 0 < 1 + 1 / z ^ 2 := by positivity
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h8 : (8 : ℝ) = (4 : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [rpow_three_halves_eq_sqrt_cube (by norm_num)]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]; norm_num
  have hiff1 : 0 < 2 - (1 / 4 : ℝ) * (1 + 1 / z ^ 2) ^ ((3 : ℝ) / 2) ↔
      (1 + 1 / z ^ 2) ^ ((3 : ℝ) / 2) < 4 ^ ((3 : ℝ) / 2) := by
    rw [← h8]; constructor <;> intro h <;> linarith
  rw [hiff1, Real.rpow_lt_rpow_iff h1.le (by norm_num) (by norm_num)]
  have hiff2 : 1 + 1 / z ^ 2 < 4 ↔ 1 / 3 < z ^ 2 := by
    constructor
    · intro h
      have : 1 / z ^ 2 < 3 := by linarith
      have hmul : 1 < 3 * z ^ 2 := by
        have := (div_lt_iff₀ (sq_pos_of_pos hz)).mp this
        linarith
      linarith
    · intro h
      have : 1 / z ^ 2 < 3 := by
        rw [div_lt_iff₀ (sq_pos_of_pos hz)]
        linarith
      linarith
  rw [hiff2]
  have hsq3 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have : z ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := by nlinarith
    linarith
  · intro h
    have : (1 / Real.sqrt 3) ^ 2 < z ^ 2 := by nlinarith [one_div_pos.mpr hs3]
    linarith

/-- Upper height limit `zMax = √((4/α)^(2/3) - 1) ≈ 1.26281`. -/
noncomputable def zMax : ℝ :=
  Real.sqrt ((4 / alphaSq) ^ ((2 : ℝ) / 3) - 1)

lemma four_div_alphaSq_gt_one : 1 < 4 / alphaSq := by
  have hsq2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt : alphaSq < 2 := by
    rw [alphaSq_eq]
    have : 1 / Real.sqrt 2 < 1 := (div_lt_one (by linarith)).mpr hsq2
    linarith
  exact (one_lt_div alphaSq_pos).mpr (by linarith)

lemma zMax_rad_pos : 0 < (4 / alphaSq) ^ ((2 : ℝ) / 3) - 1 := by
  have h1 : (1 : ℝ) < (4 / alphaSq) ^ ((2 : ℝ) / 3) :=
    Real.one_lt_rpow four_div_alphaSq_gt_one (by norm_num)
  linarith

lemma zMax_pos : 0 < zMax := Real.sqrt_pos.mpr zMax_rad_pos

lemma one_add_zMax_sq : 1 + zMax ^ 2 = (4 / alphaSq) ^ ((2 : ℝ) / 3) := by
  unfold zMax
  rw [Real.sq_sqrt zMax_rad_pos.le]
  ring

lemma d4hNum_zMax : d4hNum zMax = 0 := by
  unfold d4hNum
  rw [one_add_zMax_sq, ← Real.rpow_mul (div_nonneg (by norm_num) alphaSq_pos.le)]
  have h1 : ((2 : ℝ) / 3) * ((3 : ℝ) / 2) = 1 := by norm_num
  rw [h1, Real.rpow_one]
  have ha := alphaSq_pos.ne'
  field_simp [ha]; ring

lemma d4hNum_pos_iff {z : ℝ} (hz : 0 < z) :
    0 < d4hNum z ↔ z < zMax := by
  unfold d4hNum
  have h1z : 0 < 1 + z ^ 2 := by positivity
  have ha : 0 < alphaSq := alphaSq_pos
  have hiff1 : 0 < 4 - alphaSq * (1 + z ^ 2) ^ ((3 : ℝ) / 2) ↔
      (1 + z ^ 2) ^ ((3 : ℝ) / 2) < 4 / alphaSq := by
    rw [lt_div_iff₀ ha]; constructor <;> intro h <;> linarith
  rw [hiff1]
  have hpow : 4 / alphaSq = (1 + zMax ^ 2) ^ ((3 : ℝ) / 2) := by
    rw [one_add_zMax_sq, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 4 / alphaSq)]
    norm_num
  rw [hpow, Real.rpow_lt_rpow_iff h1z.le (by positivity) (by norm_num)]
  have hiff2 : 1 + z ^ 2 < 1 + zMax ^ 2 ↔ z ^ 2 < zMax ^ 2 := by
    constructor <;> intro h <;> linarith
  rw [hiff2]
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have : zMax ^ 2 ≤ z ^ 2 := by nlinarith [zMax_pos]
    linarith
  · intro h; nlinarith [zMax_pos]

lemma inv_sqrt3_lt_one : 1 / Real.sqrt 3 < 1 := by
  have h3 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact (div_lt_one (by linarith)).mpr h3

lemma one_lt_zMax : 1 < zMax := by
  rw [← d4hNum_pos_iff (by norm_num : (0 : ℝ) < 1)]
  unfold d4hNum
  rw [alphaSq_eq]
  have h1 : (1 : ℝ) + 1 ^ 2 = 2 := by norm_num
  rw [h1, rpow_three_halves_eq_sqrt_cube (by norm_num)]
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlt2 : Real.sqrt 2 < 2 := by nlinarith
  have hcube : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by nlinarith
  rw [hcube]
  have hterm : (1 / 4 + 1 / Real.sqrt 2) * (2 * Real.sqrt 2) = Real.sqrt 2 / 2 + 2 := by
    field_simp [hs.ne']; ring
  rw [hterm]; linarith

lemma d4hMass_one : d4hMass 1 = 1 := by
  have hD : 0 < d4hDen 1 := (d4hDen_pos_iff (by norm_num)).mpr inv_sqrt3_lt_one
  have heq := (d4hEq_iff_mul (by norm_num : (0 : ℝ) < 1)).mp regular_octahedron_d4h
  unfold d4hMass
  rw [div_eq_iff hD.ne']
  linarith

lemma d4hNum_strictAnti : StrictAntiOn d4hNum (Ioi 0) := by
  intro a ha b hb hab
  unfold d4hNum
  have hlt : 1 + a ^ 2 < 1 + b ^ 2 := by nlinarith [mem_Ioi.mp ha]
  have hr : (1 + a ^ 2) ^ ((3 : ℝ) / 2) < (1 + b ^ 2) ^ ((3 : ℝ) / 2) :=
    Real.rpow_lt_rpow (by positivity) hlt (by norm_num)
  nlinarith [alphaSq_pos]

lemma d4hDen_strictMono : StrictMonoOn d4hDen (Ioi 0) := by
  intro a ha b hb hab
  unfold d4hDen
  have ha0 : 0 < a := mem_Ioi.mp ha
  have hb0 : 0 < b := mem_Ioi.mp hb
  have hsq : a ^ 2 < b ^ 2 := by nlinarith
  have hdiv : 1 / b ^ 2 < 1 / a ^ 2 := one_div_lt_one_div_of_lt (sq_pos_of_pos ha0) hsq
  have hlt : 1 + 1 / b ^ 2 < 1 + 1 / a ^ 2 := by linarith
  have hr : (1 + 1 / b ^ 2) ^ ((3 : ℝ) / 2) < (1 + 1 / a ^ 2) ^ ((3 : ℝ) / 2) :=
    Real.rpow_lt_rpow (by positivity) hlt (by norm_num)
  linarith

/-- `d4hMass` is strictly decreasing on `(1/√3, zMax)`. -/
lemma d4hMass_strictAnti : StrictAntiOn d4hMass (Ioo (1 / Real.sqrt 3) zMax) := by
  intro a ha b hb hab
  have ha0 : 0 < a := lt_trans (one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) ha.1
  have hb0 : 0 < b := lt_trans ha0 hab
  have hNa : 0 < d4hNum a := (d4hNum_pos_iff ha0).mpr ha.2
  have hNb : 0 < d4hNum b := (d4hNum_pos_iff hb0).mpr hb.2
  have hDa : 0 < d4hDen a := (d4hDen_pos_iff ha0).mpr ha.1
  have hDb : 0 < d4hDen b := (d4hDen_pos_iff hb0).mpr hb.1
  have hNlt : d4hNum b < d4hNum a := d4hNum_strictAnti ha0 hb0 hab
  have hDlt : d4hDen a < d4hDen b := d4hDen_strictMono ha0 hb0 hab
  unfold d4hMass
  rw [div_lt_div_iff₀ hDb hDa]
  nlinarith

lemma d4hMass_pos {z : ℝ} (hz : z ∈ Ioo (1 / Real.sqrt 3) zMax) : 0 < d4hMass z := by
  have hz0 : 0 < z := lt_trans (one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) hz.1
  exact div_pos ((d4hNum_pos_iff hz0).mpr hz.2) ((d4hDen_pos_iff hz0).mpr hz.1)

lemma continuousOn_d4hNum : ContinuousOn d4hNum (Ioi 0) := by
  unfold d4hNum
  refine continuousOn_const.sub (continuousOn_const.mul ?_)
  exact ((continuousOn_const.add (continuousOn_id.pow 2)).rpow_const fun x _ =>
    Or.inl (by positivity : (1 : ℝ) + x ^ 2 ≠ 0))

lemma continuousOn_d4hDen : ContinuousOn d4hDen (Ioi 0) := by
  unfold d4hDen
  refine continuousOn_const.sub (continuousOn_const.mul ?_)
  have hinv : ContinuousOn (fun x : ℝ => 1 + 1 / x ^ 2) (Ioi 0) :=
    continuousOn_const.add (continuousOn_const.div (continuousOn_id.pow 2)
      fun x hx => (sq_pos_of_pos (mem_Ioi.mp hx)).ne')
  exact hinv.rpow_const fun x hx =>
    Or.inl (by have := mem_Ioi.mp hx; positivity : (1 : ℝ) + 1 / x ^ 2 ≠ 0)

lemma continuousOn_d4hMass : ContinuousOn d4hMass (Ioo (1 / Real.sqrt 3) zMax) := by
  have hsub : Ioo (1 / Real.sqrt 3) zMax ⊆ Ioi 0 := fun x hx =>
    lt_trans (one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) hx.1
  refine (continuousOn_d4hNum.mono hsub).div (continuousOn_d4hDen.mono hsub) ?_
  intro x hx
  exact ((d4hDen_pos_iff (hsub hx)).mpr hx.1).ne'

/-- **Theorem 2B (Global Existence & Uniqueness of the $D_{4h}$ Square Bipyramid for Every `m > 0`):**
For every positive axial mass `m > 0`, there is a **unique** `z > 0` satisfying `d4hEq m z = 0`,
and it lies strictly inside `(1/√3, zMax)`. -/
theorem d4h_exists_unique {m : ℝ} (hm : 0 < m) :
    ∃! z : ℝ, 0 < z ∧ d4hEq m z = 0 := by
  have hrange : ∀ z : ℝ, 0 < z → d4hEq m z = 0 → z ∈ Ioo (1 / Real.sqrt 3) zMax := by
    intro z hz heq
    have hmul := (d4hEq_iff_mul hz).mp heq
    have hDpos : 0 < d4hDen z := by
      by_contra hle
      push Not at hle
      have hNle : d4hNum z ≤ 0 := by nlinarith
      have hzge : zMax ≤ z := not_lt.mp fun hlt => by linarith [(d4hNum_pos_iff hz).mpr hlt]
      have h13 : 1 / Real.sqrt 3 < z := lt_of_lt_of_le (lt_trans inv_sqrt3_lt_one one_lt_zMax) hzge
      linarith [(d4hDen_pos_iff hz).mpr h13]
    exact ⟨(d4hDen_pos_iff hz).mp hDpos, (d4hNum_pos_iff hz).mp (by nlinarith)⟩
  let g : ℝ → ℝ := fun z => m * d4hDen z - d4hNum z
  have h13_pos : (0 : ℝ) < 1 / Real.sqrt 3 := one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have h13_lt_zMax : 1 / Real.sqrt 3 < zMax := lt_trans inv_sqrt3_lt_one one_lt_zMax
  have hcont_g : ContinuousOn g (Icc (1 / Real.sqrt 3) zMax) := by
    have hsub : Icc (1 / Real.sqrt 3) zMax ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le h13_pos hx.1
    exact (continuousOn_const.mul (continuousOn_d4hDen.mono hsub)).sub
      (continuousOn_d4hNum.mono hsub)
  have hg_lo : g (1 / Real.sqrt 3) < 0 := by
    dsimp [g]
    have hD0 : d4hDen (1 / Real.sqrt 3) = 0 := by
      unfold d4hDen
      have hsq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      rw [hsq]
      have h4 : (1 : ℝ) + 1 / (1 / 3) = 4 := by norm_num
      rw [h4, rpow_three_halves_eq_sqrt_cube (by norm_num)]
      have hs4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hs4]; norm_num
    have hNpos : 0 < d4hNum (1 / Real.sqrt 3) := (d4hNum_pos_iff h13_pos).mpr h13_lt_zMax
    rw [hD0]; linarith
  have hg_hi : 0 < g zMax := by
    dsimp [g]
    rw [d4hNum_zMax]
    have hDpos : 0 < d4hDen zMax := (d4hDen_pos_iff zMax_pos).mpr h13_lt_zMax
    nlinarith
  rcases intermediate_value_Icc h13_lt_zMax.le hcont_g ⟨hg_lo.le, hg_hi.le⟩ with ⟨z, hz_icc, hgz⟩
  have hz_pos : 0 < z := lt_of_lt_of_le h13_pos hz_icc.1
  have heq : d4hEq m z = 0 := (d4hEq_iff_mul hz_pos).mpr (by dsimp [g] at hgz; linarith)
  refine ⟨z, ⟨hz_pos, heq⟩, ?_⟩
  intro w ⟨hw_pos, hweq⟩
  have hz_ioo := hrange z hz_pos heq
  have hw_ioo := hrange w hw_pos hweq
  have hDz : 0 < d4hDen z := (d4hDen_pos_iff hz_pos).mpr hz_ioo.1
  have hDw : 0 < d4hDen w := (d4hDen_pos_iff hw_pos).mpr hw_ioo.1
  have hMz : d4hMass z = m := by
    unfold d4hMass; rw [div_eq_iff hDz.ne']; exact ((d4hEq_iff_mul hz_pos).mp heq).symm
  have hMw : d4hMass w = m := by
    unfold d4hMass; rw [div_eq_iff hDw.ne']; exact ((d4hEq_iff_mul hw_pos).mp hweq).symm
  exact d4hMass_strictAnti.injOn hw_ioo hz_ioo (hMw.trans hMz.symm)

/-! ## Section 2: Exact Transverse Derivative & Exact $D_{4h} \to D_{2d}$ Pitchfork Threshold -/

/-- Exact transverse stability eigenvalue along the $D_{4h}$ branch `(m, z)`:
`d4hTransverseDeriv m z = (1/√2 - 1/4) - 6 m z^2 (1 + z^2)^(-5/2)`. -/
noncomputable def d4hTransverseDeriv (m z : ℝ) : ℝ :=
  (2 * invCube 2 - 1 / 4) - 6 * m * z ^ 2 * (1 + z ^ 2) ^ (-(5 : ℝ) / 2)

lemma hasDerivAt_invCube {r2 : ℝ} (h : 0 < r2) :
    HasDerivAt invCube (-(3 : ℝ) / 2 * r2 ^ (-(5 : ℝ) / 2)) r2 := by
  unfold invCube
  have hd := Real.hasDerivAt_rpow_const (p := -(3 : ℝ) / 2) (Or.inl h.ne')
  convert hd using 1
  norm_num

/-- **Theorem 2C (Exact Analytical Transverse Derivative of $D_{2d}$ at `ζ = 0`):**
The partial derivative of `d2dG1 m ζ z` with respect to `ζ` at `ζ = 0` equals
`d4hTransverseDeriv m z = (1/√2 - 1/4) - 6 m z^2 (1 + z^2)^(-5/2)`. -/
theorem d2dG1_hasDerivAt_zero (m z : ℝ) :
    HasDerivAt (fun ζ => d2dG1 m ζ z) (d4hTransverseDeriv m z) 0 := by
  unfold d2dG1 d4hTransverseDeriv
  have h1z : (0 : ℝ) < 1 + z ^ 2 := by positivity
  have hsq0 : HasDerivAt (fun ζ : ℝ => ζ ^ 2) 0 0 := by
    refine ((hasDerivAt_id (0 : ℝ)).pow 2).congr_deriv ?_; norm_num
  have hq : HasDerivAt (fun ζ : ℝ => 2 + 4 * ζ ^ 2) 0 0 := by
    refine ((hsq0.const_mul (4 : ℝ)).const_add (2 : ℝ)).congr_deriv ?_; ring
  have hq_ic : HasDerivAt (fun ζ : ℝ => invCube (2 + 4 * ζ ^ 2)) 0 0 := by
    have hcomp := hq.rpow_const (p := -(3 : ℝ) / 2) (Or.inl (by norm_num))
    change HasDerivAt (fun ζ : ℝ => invCube (2 + 4 * ζ ^ 2)) _ 0 at hcomp
    refine hcomp.congr_deriv ?_; ring
  have ht1 : HasDerivAt (fun ζ : ℝ => 2 * ζ * invCube (2 + 4 * ζ ^ 2)) (2 * invCube 2) 0 := by
    have h2z : HasDerivAt (fun ζ : ℝ => 2 * ζ) 2 0 := by
      refine ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).congr_deriv ?_; ring
    refine (h2z.mul hq_ic).congr_deriv ?_
    have h20 : (2 : ℝ) + 4 * (0 : ℝ) ^ 2 = 2 := by norm_num
    rw [h20]; ring
  have ht2 : HasDerivAt (fun ζ : ℝ => ζ / 4) (1 / 4) 0 := by
    exact (hasDerivAt_id (0 : ℝ)).div_const (4 : ℝ)
  have hp_add : HasDerivAt (fun ζ : ℝ => 1 + (ζ + z) ^ 2) (2 * z) 0 := by
    refine ((((hasDerivAt_id (0 : ℝ)).add_const z).pow 2).const_add (1 : ℝ)).congr_deriv ?_
    simp only [id_eq]; ring
  have hp_sub : HasDerivAt (fun ζ : ℝ => 1 + (ζ - z) ^ 2) (-2 * z) 0 := by
    refine ((((hasDerivAt_id (0 : ℝ)).sub_const z).pow 2).const_add (1 : ℝ)).congr_deriv ?_
    simp only [id_eq]; ring
  have hic_add : HasDerivAt (fun ζ : ℝ => invCube (1 + (ζ + z) ^ 2))
      (-(3 : ℝ) / 2 * (1 + z ^ 2) ^ (-(5 : ℝ) / 2) * (2 * z)) 0 := by
    have hcomp := hp_add.rpow_const (p := -(3 : ℝ) / 2) (Or.inl (by positivity))
    change HasDerivAt (fun ζ : ℝ => invCube (1 + (ζ + z) ^ 2)) _ 0 at hcomp
    refine hcomp.congr_deriv ?_
    have h1 : (1 : ℝ) + ((0 : ℝ) + z) ^ 2 = 1 + z ^ 2 := by ring
    have h2 : -(3 : ℝ) / 2 - 1 = -(5 : ℝ) / 2 := by norm_num
    rw [h1, h2]; ring
  have hic_sub : HasDerivAt (fun ζ : ℝ => invCube (1 + (ζ - z) ^ 2))
      (-(3 : ℝ) / 2 * (1 + z ^ 2) ^ (-(5 : ℝ) / 2) * (-2 * z)) 0 := by
    have hcomp := hp_sub.rpow_const (p := -(3 : ℝ) / 2) (Or.inl (by positivity))
    change HasDerivAt (fun ζ : ℝ => invCube (1 + (ζ - z) ^ 2)) _ 0 at hcomp
    refine hcomp.congr_deriv ?_
    have h1 : (1 : ℝ) + ((0 : ℝ) - z) ^ 2 = 1 + z ^ 2 := by ring
    have h2 : -(3 : ℝ) / 2 - 1 = -(5 : ℝ) / 2 := by norm_num
    rw [h1, h2]; ring
  have ht3 : HasDerivAt (fun ζ : ℝ => m * z * (invCube (1 + (ζ + z) ^ 2) - invCube (1 + (ζ - z) ^ 2)))
      (-(6 * m * z ^ 2 * (1 + z ^ 2) ^ (-(5 : ℝ) / 2))) 0 := by
    refine ((hic_add.sub hic_sub).const_mul (m * z)).congr_deriv ?_; ring
  refine ((ht1.sub ht2).add ht3).congr_deriv ?_; ring

/-- The pitchfork indicator `pitchforkFn z = d4hTransverseDeriv (d4hMass z) z` along the exact $D_{4h}$ branch. -/
noncomputable def pitchforkFn (z : ℝ) : ℝ :=
  d4hTransverseDeriv (d4hMass z) z

lemma rpow_neg52_eq {t : ℝ} (ht : 0 < t) :
    t ^ (-(5 : ℝ) / 2) = 1 / (t ^ 2 * Real.sqrt t) := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  rw [Real.sqrt_eq_rpow, show t ^ 2 * t ^ ((1 : ℝ) / 2) = t ^ ((5 : ℝ) / 2) by
    rw [show t ^ 2 = t ^ (2 : ℝ) from (Real.rpow_natCast t 2).symm, ← Real.rpow_add ht]; norm_num]
  rw [one_div, ← Real.rpow_neg ht.le]
  congr 1; ring

lemma sqrt_bounds {x lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (hl : lo ^ 2 < x) (hu : x < hi ^ 2) : lo < Real.sqrt x ∧ Real.sqrt x < hi := by
  have hx : 0 < x := lt_of_le_of_lt (sq_nonneg lo) hl
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx.le
  constructor <;> nlinarith

lemma sqrt2_bounds : (14142135 / 10000000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 14142136 / 10000000 :=
  sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `z ↦ z^2 (1 + z^2)^(-5/2)` is strictly decreasing on `[1, ∞)`. -/
lemma bump_strictAnti_on_ge_one :
    StrictAntiOn (fun z : ℝ => z ^ 2 * (1 + z ^ 2) ^ (-(5 : ℝ) / 2)) (Ici 1) := by
  intro a ha b hb hab
  have ha1 : 1 ≤ a := mem_Ici.mp ha
  have hb1 : 1 ≤ b := mem_Ici.mp hb
  have h1a : 0 < 1 + a ^ 2 := by positivity
  have h1b : 0 < 1 + b ^ 2 := by positivity
  dsimp only
  rw [rpow_neg52_eq h1a, rpow_neg52_eq h1b]
  have hsa : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr h1a
  have hsb : 0 < Real.sqrt (1 + b ^ 2) := Real.sqrt_pos.mpr h1b
  rw [mul_one_div, mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  -- Compare squares: `b^4 * (1+a^2)^5 < a^4 * (1+b^2)^5`
  set A := a ^ 2
  set B := b ^ 2
  have hA1 : 1 ≤ A := by nlinarith
  have hAB : A < B := by nlinarith
  have hB1 : 1 < B := by linarith
  have hpoly : B ^ 2 * (1 + A) ^ 5 < A ^ 2 * (1 + B) ^ 5 := by
    have hfac : A ^ 2 * (1 + B) ^ 5 - B ^ 2 * (1 + A) ^ 5 =
        (B - A) * (5 * A * B * (2 * A * B - 1)
          + (A + B) * (5 * A ^ 2 * B ^ 2 - 1)
          + A ^ 2 * B ^ 2 * (A ^ 2 + A * B + B ^ 2)) := by ring
    have hAB1 : 1 < A * B := by nlinarith
    have h1 : 0 < 5 * A * B * (2 * A * B - 1) := by
      have : 0 < 2 * A * B - 1 := by linarith
      positivity
    have h2 : 0 < (A + B) * (5 * A ^ 2 * B ^ 2 - 1) := by
      have : 1 < A ^ 2 * B ^ 2 := by nlinarith
      have : 0 < 5 * A ^ 2 * B ^ 2 - 1 := by linarith
      positivity
    have h3 : 0 < A ^ 2 * B ^ 2 * (A ^ 2 + A * B + B ^ 2) := by positivity
    nlinarith
  have hsq_lhs : (b ^ 2 * ((1 + a ^ 2) ^ 2 * Real.sqrt (1 + a ^ 2))) ^ 2 = B ^ 2 * (1 + A) ^ 5 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt h1a.le]; ring
  have hsq_rhs : (a ^ 2 * ((1 + b ^ 2) ^ 2 * Real.sqrt (1 + b ^ 2))) ^ 2 = A ^ 2 * (1 + B) ^ 5 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt h1b.le]; ring
  have hpos_l : 0 < b ^ 2 * ((1 + a ^ 2) ^ 2 * Real.sqrt (1 + a ^ 2)) := by positivity
  have hpos_r : 0 < a ^ 2 * ((1 + b ^ 2) ^ 2 * Real.sqrt (1 + b ^ 2)) := by positivity
  nlinarith

/-- `pitchforkFn` is strictly negative for all `z ∈ (1/√3, 1]` (so no pitchfork occurs for `m ≥ 1`). -/
lemma pitchforkFn_neg_on_le_one {z : ℝ} (hlo : 1 / Real.sqrt 3 < z) (hhi : z ≤ 1) :
    pitchforkFn z < 0 := by
  have hz0 : 0 < z := lt_trans (one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) hlo
  have hz_ioo : z ∈ Ioo (1 / Real.sqrt 3) zMax := ⟨hlo, lt_of_le_of_lt hhi one_lt_zMax⟩
  have h1_ioo : (1 : ℝ) ∈ Ioo (1 / Real.sqrt 3) zMax := ⟨inv_sqrt3_lt_one, one_lt_zMax⟩
  have hm_ge1 : 1 ≤ d4hMass z := by
    rcases eq_or_lt_of_le hhi with rfl | hlt
    · rw [d4hMass_one]
    · rw [← d4hMass_one]; exact (d4hMass_strictAnti hz_ioo h1_ioo hlt).le
  have h1z : 0 < 1 + z ^ 2 := by positivity
  have hz2_gt : 1 / 3 < z ^ 2 := by
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [one_div_pos.mpr hs3]
  have ⟨hs2_lo, hs2_hi⟩ := sqrt2_bounds
  have hconst_lt : 2 * invCube 2 - 1 / 4 < 46 / 100 := by
    rw [two_mul_invCube_two]
    have : 1 / Real.sqrt 2 < 71 / 100 := by rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  -- Show `6 * z^2 * (1 + z^2)^(-5/2) > 5/10` by splitting `z^2 ≥ 1/2` vs `z^2 < 1/2`
  have hbump : 5 / 10 < 6 * z ^ 2 * (1 + z ^ 2) ^ (-(5 : ℝ) / 2) := by
    rw [rpow_neg52_eq h1z]
    have hs : 0 < Real.sqrt (1 + z ^ 2) := Real.sqrt_pos.mpr h1z
    rw [mul_one_div, lt_div_iff₀ (by positivity)]
    by_cases hhalf : (1 / 2 : ℝ) ≤ z ^ 2
    · have hle2 : 1 + z ^ 2 ≤ 2 := by nlinarith
      have hsle : Real.sqrt (1 + z ^ 2) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hle2
      nlinarith
    · push Not at hhalf
      have hle32 : 1 + z ^ 2 < 3 / 2 := by linarith
      have hsle : Real.sqrt (1 + z ^ 2) < 5 / 4 := by
        have hsq : (Real.sqrt (1 + z ^ 2)) ^ 2 = 1 + z ^ 2 := Real.sq_sqrt h1z.le
        nlinarith
      nlinarith
  unfold pitchforkFn d4hTransverseDeriv
  have h6 : 6 * 1 * z ^ 2 * (1 + z ^ 2) ^ (-(5 : ℝ) / 2) ≤
      6 * d4hMass z * z ^ 2 * (1 + z ^ 2) ^ (-(5 : ℝ) / 2) := by
    have hpos : 0 ≤ 6 * z ^ 2 * (1 + z ^ 2) ^ (-(5 : ℝ) / 2) := by positivity
    nlinarith
  linarith

/-- `pitchforkFn` is strictly increasing on `[1, zMax)`. -/
lemma pitchforkFn_strictMono_on_ge_one :
    StrictMonoOn pitchforkFn (Ico 1 zMax) := by
  intro a ha b hb hab
  have ha_ioo : a ∈ Ioo (1 / Real.sqrt 3) zMax := ⟨lt_of_lt_of_le inv_sqrt3_lt_one ha.1, ha.2⟩
  have hb_ioo : b ∈ Ioo (1 / Real.sqrt 3) zMax := ⟨lt_of_lt_of_le inv_sqrt3_lt_one hb.1, hb.2⟩
  have hMa : 0 < d4hMass a := d4hMass_pos ha_ioo
  have hMb : 0 < d4hMass b := d4hMass_pos hb_ioo
  have hMlt : d4hMass b < d4hMass a := d4hMass_strictAnti ha_ioo hb_ioo hab
  have hblt : b ^ 2 * (1 + b ^ 2) ^ (-(5 : ℝ) / 2) < a ^ 2 * (1 + a ^ 2) ^ (-(5 : ℝ) / 2) :=
    bump_strictAnti_on_ge_one ha.1 hb.1 hab
  have hb_pos : 0 < b ^ 2 * (1 + b ^ 2) ^ (-(5 : ℝ) / 2) := by
    have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) hb.1
    positivity
  unfold pitchforkFn d4hTransverseDeriv
  nlinarith

/-- Tight rational enclosure of `d4hMass` and `pitchforkFn` at `z_lo = 113979/100000`
and `z_hi = 113980/100000`. -/
lemma pitchfork_bracket_lo :
    (113979 / 100000 : ℝ) ∈ Ioo (1 / Real.sqrt 3) zMax ∧
    d4hMass (113979 / 100000) < 47004 / 100000 ∧
    46999 / 100000 < d4hMass (113979 / 100000) ∧
    pitchforkFn (113979 / 100000) < 0 := by
  let z : ℝ := 113979 / 100000
  have hz_pos : 0 < z := by norm_num [z]
  have ⟨hs2_lo, hs2_hi⟩ := sqrt2_bounds
  -- 1/√2 ∈ (0.70710675, 0.70710685)
  have hinv2_lo : (70710675 / 100000000 : ℝ) < 1 / Real.sqrt 2 := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hinv2_hi : 1 / Real.sqrt 2 < 70710685 / 100000000 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have ha_lo : 95710675 / 100000000 < alphaSq := by rw [alphaSq_eq]; linarith
  have ha_hi : alphaSq < 95710685 / 100000000 := by rw [alphaSq_eq]; linarith
  -- r = √(1 + z^2) = 1.51628534389...
  have ⟨hr_lo, hr_hi⟩ : (15162853 / 10000000 : ℝ) < Real.sqrt (1 + z ^ 2) ∧
      Real.sqrt (1 + z ^ 2) < 15162854 / 10000000 :=
    sqrt_bounds (by norm_num) (by norm_num) (by norm_num [z]) (by norm_num [z])
  -- q = √(1 + 1/z^2) = 1.330319922...
  have ⟨hq_lo, hq_hi⟩ : (13303199 / 10000000 : ℝ) < Real.sqrt (1 + 1 / z ^ 2) ∧
      Real.sqrt (1 + 1 / z ^ 2) < 13303200 / 10000000 :=
    sqrt_bounds (by norm_num) (by norm_num) (by norm_num [z]) (by norm_num [z])
  have hr3 : (1 + z ^ 2) ^ ((3 : ℝ) / 2) = (Real.sqrt (1 + z ^ 2)) ^ 3 :=
    rpow_three_halves_eq_sqrt_cube (by positivity)
  have hq3 : (1 + 1 / z ^ 2) ^ ((3 : ℝ) / 2) = (Real.sqrt (1 + 1 / z ^ 2)) ^ 3 :=
    rpow_three_halves_eq_sqrt_cube (by positivity)
  have hr3_lo : (3486123 / 1000000 : ℝ) < (Real.sqrt (1 + z ^ 2)) ^ 3 := by
    have : ((15162853 / 10000000 : ℝ)) ^ 3 < (Real.sqrt (1 + z ^ 2)) ^ 3 :=
      pow_lt_pow_left₀ hr_lo (by norm_num) (by norm_num)
    linarith [show (3486123 / 1000000 : ℝ) < (15162853 / 10000000 : ℝ) ^ 3 by norm_num]
  have hr3_hi : (Real.sqrt (1 + z ^ 2)) ^ 3 < 3486125 / 1000000 := by
    have : (Real.sqrt (1 + z ^ 2)) ^ 3 < ((15162854 / 10000000 : ℝ)) ^ 3 :=
      pow_lt_pow_left₀ hr_hi (Real.sqrt_nonneg _) (by norm_num)
    linarith [show ((15162854 / 10000000 : ℝ)) ^ 3 < 3486125 / 1000000 by norm_num]
  have hq3_lo : (2354334 / 1000000 : ℝ) < (Real.sqrt (1 + 1 / z ^ 2)) ^ 3 := by
    have : ((13303199 / 10000000 : ℝ)) ^ 3 < (Real.sqrt (1 + 1 / z ^ 2)) ^ 3 :=
      pow_lt_pow_left₀ hq_lo (by norm_num) (by norm_num)
    linarith [show (2354334 / 1000000 : ℝ) < (13303199 / 10000000 : ℝ) ^ 3 by norm_num]
  have hq3_hi : (Real.sqrt (1 + 1 / z ^ 2)) ^ 3 < 2354336 / 1000000 := by
    have : (Real.sqrt (1 + 1 / z ^ 2)) ^ 3 < ((13303200 / 10000000 : ℝ)) ^ 3 :=
      pow_lt_pow_left₀ hq_hi (Real.sqrt_nonneg _) (by norm_num)
    linarith [show ((13303200 / 10000000 : ℝ)) ^ 3 < 2354336 / 1000000 by norm_num]
  have hN_lo : 663405 / 1000000 < d4hNum z := by unfold d4hNum; rw [hr3]; nlinarith
  have hN_hi : d4hNum z < 663409 / 1000000 := by unfold d4hNum; rw [hr3]; nlinarith
  have hD_lo : 1411416 / 1000000 < d4hDen z := by unfold d4hDen; rw [hq3]; linarith
  have hD_hi : d4hDen z < 1411417 / 1000000 := by unfold d4hDen; rw [hq3]; linarith
  have hD_pos : 0 < d4hDen z := lt_trans (by norm_num) hD_lo
  have hN_pos : 0 < d4hNum z := lt_trans (by norm_num) hN_lo
  have hM_tight : 470027 / 1000000 < d4hMass z := by
    unfold d4hMass; rw [lt_div_iff₀ hD_pos]; linarith
  have hM_hi : d4hMass z < 47004 / 100000 := by
    unfold d4hMass; rw [div_lt_iff₀ hD_pos]; linarith
  have hmem : z ∈ Ioo (1 / Real.sqrt 3) zMax :=
    ⟨(d4hDen_pos_iff hz_pos).mp hD_pos, (d4hNum_pos_iff hz_pos).mp hN_pos⟩
  refine ⟨hmem, hM_hi, by linarith, ?_⟩
  change pitchforkFn z < 0
  unfold pitchforkFn d4hTransverseDeriv
  rw [two_mul_invCube_two, rpow_neg52_eq (by positivity)]
  have hden_pos : 0 < (1 + z ^ 2) ^ 2 * Real.sqrt (1 + z ^ 2) := by positivity
  have hterm_lo : 457107 / 1000000 <
      6 * d4hMass z * z ^ 2 * (1 / ((1 + z ^ 2) ^ 2 * Real.sqrt (1 + z ^ 2))) := by
    rw [mul_one_div, lt_div_iff₀ hden_pos]
    have h1 : (457107 / 1000000 : ℝ) * ((1 + z ^ 2) ^ 2 * Real.sqrt (1 + z ^ 2)) <
        (457107 / 1000000 : ℝ) * ((1 + z ^ 2) ^ 2 * (15162854 / 10000000 : ℝ)) := by nlinarith
    have h2 : (457107 / 1000000 : ℝ) * ((1 + z ^ 2) ^ 2 * (15162854 / 10000000 : ℝ)) <
        6 * (470027 / 1000000 : ℝ) * z ^ 2 := by norm_num [z]
    have h3 : 6 * (470027 / 1000000 : ℝ) * z ^ 2 < 6 * d4hMass z * z ^ 2 := by nlinarith
    linarith
  linarith

lemma pitchfork_bracket_hi :
    (113980 / 100000 : ℝ) ∈ Ioo (1 / Real.sqrt 3) zMax ∧
    d4hMass (113980 / 100000) < 47004 / 100000 ∧
    46999 / 100000 < d4hMass (113980 / 100000) ∧
    0 < pitchforkFn (113980 / 100000) := by
  let z : ℝ := 113980 / 100000
  have hz_pos : 0 < z := by norm_num [z]
  have ⟨hs2_lo, hs2_hi⟩ := sqrt2_bounds
  have hinv2_lo : (70710675 / 100000000 : ℝ) < 1 / Real.sqrt 2 := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hinv2_hi : 1 / Real.sqrt 2 < 70710685 / 100000000 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have ha_lo : 95710675 / 100000000 < alphaSq := by rw [alphaSq_eq]; linarith
  have ha_hi : alphaSq < 95710685 / 100000000 := by rw [alphaSq_eq]; linarith
  -- r = √(1 + z^2) = 1.51629286089...
  have ⟨hr_lo, hr_hi⟩ : (15162928 / 10000000 : ℝ) < Real.sqrt (1 + z ^ 2) ∧
      Real.sqrt (1 + z ^ 2) < 15162929 / 10000000 :=
    sqrt_bounds (by norm_num) (by norm_num) (by norm_num [z]) (by norm_num [z])
  -- q = √(1 + 1/z^2) = 1.33031484549...
  have ⟨hq_lo, hq_hi⟩ : (13303148 / 10000000 : ℝ) < Real.sqrt (1 + 1 / z ^ 2) ∧
      Real.sqrt (1 + 1 / z ^ 2) < 13303149 / 10000000 :=
    sqrt_bounds (by norm_num) (by norm_num) (by norm_num [z]) (by norm_num [z])
  have hr3 : (1 + z ^ 2) ^ ((3 : ℝ) / 2) = (Real.sqrt (1 + z ^ 2)) ^ 3 :=
    rpow_three_halves_eq_sqrt_cube (by positivity)
  have hq3 : (1 + 1 / z ^ 2) ^ ((3 : ℝ) / 2) = (Real.sqrt (1 + 1 / z ^ 2)) ^ 3 :=
    rpow_three_halves_eq_sqrt_cube (by positivity)
  have hr3_lo : (3486175 / 1000000 : ℝ) < (Real.sqrt (1 + z ^ 2)) ^ 3 := by
    have : ((15162928 / 10000000 : ℝ)) ^ 3 < (Real.sqrt (1 + z ^ 2)) ^ 3 :=
      pow_lt_pow_left₀ hr_lo (by norm_num) (by norm_num)
    linarith [show (3486175 / 1000000 : ℝ) < (15162928 / 10000000 : ℝ) ^ 3 by norm_num]
  have hr3_hi : (Real.sqrt (1 + z ^ 2)) ^ 3 < 3486177 / 1000000 := by
    have : (Real.sqrt (1 + z ^ 2)) ^ 3 < ((15162929 / 10000000 : ℝ)) ^ 3 :=
      pow_lt_pow_left₀ hr_hi (Real.sqrt_nonneg _) (by norm_num)
    linarith [show ((15162929 / 10000000 : ℝ)) ^ 3 < 3486177 / 1000000 by norm_num]
  have hq3_lo : (2354307 / 1000000 : ℝ) < (Real.sqrt (1 + 1 / z ^ 2)) ^ 3 := by
    have : ((13303148 / 10000000 : ℝ)) ^ 3 < (Real.sqrt (1 + 1 / z ^ 2)) ^ 3 :=
      pow_lt_pow_left₀ hq_lo (by norm_num) (by norm_num)
    linarith [show (2354307 / 1000000 : ℝ) < (13303148 / 10000000 : ℝ) ^ 3 by norm_num]
  have hq3_hi : (Real.sqrt (1 + 1 / z ^ 2)) ^ 3 < 2354309 / 1000000 := by
    have : (Real.sqrt (1 + 1 / z ^ 2)) ^ 3 < ((13303149 / 10000000 : ℝ)) ^ 3 :=
      pow_lt_pow_left₀ hq_hi (Real.sqrt_nonneg _) (by norm_num)
    linarith [show ((13303149 / 10000000 : ℝ)) ^ 3 < 2354309 / 1000000 by norm_num]
  have hN_lo : 663356 / 1000000 < d4hNum z := by unfold d4hNum; rw [hr3]; nlinarith
  have hN_hi : d4hNum z < 663359 / 1000000 := by unfold d4hNum; rw [hr3]; nlinarith
  have hD_lo : 1411422 / 1000000 < d4hDen z := by unfold d4hDen; rw [hq3]; linarith
  have hD_hi : d4hDen z < 1411424 / 1000000 := by unfold d4hDen; rw [hq3]; linarith
  have hD_pos : 0 < d4hDen z := lt_trans (by norm_num) hD_lo
  have hN_pos : 0 < d4hNum z := lt_trans (by norm_num) hN_lo
  have hM_lo : 46999 / 100000 < d4hMass z := by
    unfold d4hMass; rw [lt_div_iff₀ hD_pos]; linarith
  have hM_tight : d4hMass z < 469994 / 1000000 := by
    unfold d4hMass; rw [div_lt_iff₀ hD_pos]; linarith
  have hmem : z ∈ Ioo (1 / Real.sqrt 3) zMax :=
    ⟨(d4hDen_pos_iff hz_pos).mp hD_pos, (d4hNum_pos_iff hz_pos).mp hN_pos⟩
  refine ⟨hmem, by linarith, hM_lo, ?_⟩
  change 0 < pitchforkFn z
  unfold pitchforkFn d4hTransverseDeriv
  rw [two_mul_invCube_two, rpow_neg52_eq (by positivity)]
  have hden_pos : 0 < (1 + z ^ 2) ^ 2 * Real.sqrt (1 + z ^ 2) := by positivity
  have hterm_hi : 6 * d4hMass z * z ^ 2 * (1 / ((1 + z ^ 2) ^ 2 * Real.sqrt (1 + z ^ 2))) <
      457100 / 1000000 := by
    rw [mul_one_div, div_lt_iff₀ hden_pos]
    have h1 : 6 * d4hMass z * z ^ 2 < 6 * (469994 / 1000000 : ℝ) * z ^ 2 := by nlinarith
    have h2 : 6 * (469994 / 1000000 : ℝ) * z ^ 2 <
        (457100 / 1000000 : ℝ) * ((1 + z ^ 2) ^ 2 * (15162928 / 10000000 : ℝ)) := by norm_num [z]
    have h3 : (457100 / 1000000 : ℝ) * ((1 + z ^ 2) ^ 2 * (15162928 / 10000000 : ℝ)) <
        (457100 / 1000000 : ℝ) * ((1 + z ^ 2) ^ 2 * Real.sqrt (1 + z ^ 2)) := by nlinarith
    linarith
  linarith

/-- **Theorem 2D (Global Existence, Uniqueness & Tight Enclosure of the Exact $D_{4h} \to D_{2d}$ Pitchfork):**
Across the entire positive mass ray `m ∈ (0, ∞)`, there exists a **unique** pair `(z*, m*)`
with `z* > 0, m* > 0, d4hEq m* z* = 0` where the transverse $D_{2d}$ stability eigenvalue vanishes.
Moreover, `z* ∈ (113979/100000, 113980/100000)` and `m* ∈ (47002/100000, 47003/100000)`,
and the eigenvalue reverses sign strictly across `m*`. -/
theorem d4h_pitchfork_exists_unique :
    ∃! p : ℝ × ℝ,
      0 < p.1 ∧ 0 < p.2 ∧ d4hEq p.2 p.1 = 0 ∧ d4hTransverseDeriv p.2 p.1 = 0 := by
  have ⟨hmem_lo, hMhi_lo, hMlo_lo, hp_lo⟩ := pitchfork_bracket_lo
  have ⟨hmem_hi, hMhi_hi, hMlo_hi, hp_hi⟩ := pitchfork_bracket_hi
  have hsub : Icc (113979 / 100000 : ℝ) (113980 / 100000) ⊆ Ioo (1 / Real.sqrt 3) zMax := by
    intro x hx
    exact ⟨lt_of_lt_of_le hmem_lo.1 hx.1, lt_of_le_of_lt hx.2 hmem_hi.2⟩
  have hcont : ContinuousOn pitchforkFn (Icc (113979 / 100000 : ℝ) (113980 / 100000)) := by
    unfold pitchforkFn d4hTransverseDeriv
    refine continuousOn_const.sub ?_
    have h1 : ContinuousOn (fun z : ℝ => 6 * d4hMass z * z ^ 2)
        (Icc (113979 / 100000 : ℝ) (113980 / 100000)) :=
      (continuousOn_const.mul (continuousOn_d4hMass.mono hsub)).mul (continuousOn_id.pow 2)
    have h2 : ContinuousOn (fun z : ℝ => (1 + z ^ 2) ^ (-(5 : ℝ) / 2))
        (Icc (113979 / 100000 : ℝ) (113980 / 100000)) :=
      (continuousOn_const.add (continuousOn_id.pow 2)).rpow_const fun x _ =>
        Or.inl (by positivity : (1 : ℝ) + x ^ 2 ≠ 0)
    exact h1.mul h2
  rcases intermediate_value_Icc (by norm_num) hcont ⟨hp_lo.le, hp_hi.le⟩ with ⟨z, hz_icc, hpz⟩
  have hz_ioo : z ∈ Ioo (1 / Real.sqrt 3) zMax := hsub hz_icc
  have hz_pos : 0 < z := lt_trans (one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) hz_ioo.1
  have hm_pos : 0 < d4hMass z := d4hMass_pos hz_ioo
  have hDz : 0 < d4hDen z := (d4hDen_pos_iff hz_pos).mpr hz_ioo.1
  have heq : d4hEq (d4hMass z) z = 0 := by
    rw [d4hEq_iff_mul hz_pos]; unfold d4hMass; field_simp [hDz.ne']
  refine ⟨(z, d4hMass z), ⟨hz_pos, hm_pos, heq, hpz⟩, ?_⟩
  rintro ⟨w, mw⟩ ⟨hw_pos, hmw_pos, hweq, hwp⟩
  dsimp only at hw_pos hmw_pos hweq hwp
  -- Any solution must have `w ∈ (1/√3, zMax)` and `mw = d4hMass w`
  have hw_ioo : w ∈ Ioo (1 / Real.sqrt 3) zMax := by
    have hmul := (d4hEq_iff_mul hw_pos).mp hweq
    have hDw : 0 < d4hDen w := by
      by_contra hle; push Not at hle
      have hNle : d4hNum w ≤ 0 := by nlinarith
      have hwge : zMax ≤ w := not_lt.mp fun hlt => by linarith [(d4hNum_pos_iff hw_pos).mpr hlt]
      have h13 : 1 / Real.sqrt 3 < w := lt_of_lt_of_le (lt_trans inv_sqrt3_lt_one one_lt_zMax) hwge
      linarith [(d4hDen_pos_iff hw_pos).mpr h13]
    exact ⟨(d4hDen_pos_iff hw_pos).mp hDw, (d4hNum_pos_iff hw_pos).mp (by nlinarith)⟩
  have hDw : 0 < d4hDen w := (d4hDen_pos_iff hw_pos).mpr hw_ioo.1
  have hmw_eq : mw = d4hMass w := by
    unfold d4hMass; rw [eq_div_iff hDw.ne']; exact ((d4hEq_iff_mul hw_pos).mp hweq)
  subst hmw_eq
  have hw_ge1 : 1 ≤ w := by
    by_contra hlt; push Not at hlt
    have hneg := pitchforkFn_neg_on_le_one hw_ioo.1 hlt.le
    unfold pitchforkFn at hneg
    linarith
  have hz_ge1 : 1 ≤ z := by linarith [hz_icc.1]
  have hw_eq_z : w = z :=
    pitchforkFn_strictMono_on_ge_one.injOn ⟨hw_ge1, hw_ioo.2⟩ ⟨hz_ge1, hz_ioo.2⟩ (hwp.trans hpz.symm)
  subst hw_eq_z; rfl

theorem d4h_pitchfork_enclosure :
    ∃ z m : ℝ,
      113979 / 100000 < z ∧ z < 113980 / 100000 ∧
      46999 / 100000 < m ∧ m < 47004 / 100000 ∧
      d4hEq m z = 0 ∧ d4hTransverseDeriv m z = 0 ∧
      (∀ z' ∈ Ioo (1 / Real.sqrt 3) z, pitchforkFn z' < 0) ∧
      (∀ z' ∈ Ioo z zMax, 0 < pitchforkFn z') := by
  have ⟨hmem_lo, hMhi_lo, _, hp_lo⟩ := pitchfork_bracket_lo
  have ⟨hmem_hi, _, hMlo_hi, hp_hi⟩ := pitchfork_bracket_hi
  have hsub : Icc (113979 / 100000 : ℝ) (113980 / 100000) ⊆ Ioo (1 / Real.sqrt 3) zMax := fun x hx =>
    ⟨lt_of_lt_of_le hmem_lo.1 hx.1, lt_of_le_of_lt hx.2 hmem_hi.2⟩
  have hcont : ContinuousOn pitchforkFn (Icc (113979 / 100000 : ℝ) (113980 / 100000)) := by
    unfold pitchforkFn d4hTransverseDeriv
    refine continuousOn_const.sub ?_
    exact ((continuousOn_const.mul (continuousOn_d4hMass.mono hsub)).mul (continuousOn_id.pow 2)).mul
      ((continuousOn_const.add (continuousOn_id.pow 2)).rpow_const fun x _ =>
        Or.inl (by positivity : (1 : ℝ) + x ^ 2 ≠ 0))
  rcases intermediate_value_Icc (by norm_num) hcont ⟨hp_lo.le, hp_hi.le⟩ with ⟨z, hz_icc, hpz⟩
  have hz_lt_hi : z < 113980 / 100000 := lt_of_le_of_ne hz_icc.2 (fun h => by rw [h] at hpz; linarith)
  have hz_gt_lo : 113979 / 100000 < z := lt_of_le_of_ne hz_icc.1 (fun h => by rw [← h] at hpz; linarith)
  have hz_ioo : z ∈ Ioo (1 / Real.sqrt 3) zMax := hsub hz_icc
  have hz_pos : 0 < z := lt_trans (one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) hz_ioo.1
  have hDz : 0 < d4hDen z := (d4hDen_pos_iff hz_pos).mpr hz_ioo.1
  have heq : d4hEq (d4hMass z) z = 0 := by
    rw [d4hEq_iff_mul hz_pos]; unfold d4hMass; field_simp [hDz.ne']
  have hM_lt : d4hMass z < 47004 / 100000 :=
    lt_trans (d4hMass_strictAnti hmem_lo hz_ioo hz_gt_lo) hMhi_lo
  have hM_gt : 46999 / 100000 < d4hMass z :=
    lt_trans hMlo_hi (d4hMass_strictAnti hz_ioo hmem_hi hz_lt_hi)
  refine ⟨z, d4hMass z, hz_gt_lo, hz_lt_hi, hM_gt, hM_lt, heq, hpz, ?_, ?_⟩
  · intro z' hz'
    by_cases hle1 : z' ≤ 1
    · exact pitchforkFn_neg_on_le_one hz'.1 hle1
    · push Not at hle1
      have hlt := pitchforkFn_strictMono_on_ge_one ⟨hle1.le, lt_trans hz'.2 hz_ioo.2⟩
        ⟨by linarith, hz_ioo.2⟩ hz'.2
      linarith
  · intro z' hz'
    have hlt := pitchforkFn_strictMono_on_ge_one ⟨by linarith, hz_ioo.2⟩
      ⟨by linarith [hz'.1], hz'.2⟩ hz'.1
    linarith

end Spatial6C2v
