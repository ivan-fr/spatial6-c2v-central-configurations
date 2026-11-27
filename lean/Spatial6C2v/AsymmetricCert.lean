import Spatial6C2v.IntervalCert

/-!
# Asymmetric Mass Interval Certification & Formal $O(3) \times \mathbb{R}_{>0} \times S_6$ Non-Similarity

Provides:
1. Exact analytical 4×4 Jacobian and sound rational interval certification engine `certify_c2vAsym_root`
   for the symmetry-breaking rational mass vector
   `(m1, m1, m2, m2, m5, m6) = (1, 1, 9999/10000, 9999/10000, 1999/100000, 1998/100000)`.
2. Formal definition `AreSimilar6` of 3D similarity modulo arbitrary uniform scaling `s > 0`,
   arbitrary orthogonal isometries `O(3)` / translations, and arbitrary body relabelings `σ ∈ S_6`.
3. Exact rational cut-witness theorem `not_areSimilar6_of_cut`, proving `¬ AreSimilar6 pA pB`
   from rational normalized squared-distance interval enclosures.
-/

open scoped BigOperators
open Set

namespace Spatial6C2v

/-! ## Section 1: Symmetry-Breaking Rational Masses -/

abbrev m1aQ : ℚ := 1
abbrev m2aQ : ℚ := 9999 / 10000
abbrev m5aQ : ℚ := 1999 / 100000
abbrev m6aQ : ℚ := 1998 / 100000

abbrev c1aQ : ℚ := 100000 / 999
abbrev c2aQ : ℚ := 11110 / 111
abbrev c5aQ : ℚ := 1999 / 1998

noncomputable abbrev m1aR : ℝ := (m1aQ : ℝ)
noncomputable abbrev m2aR : ℝ := (m2aQ : ℝ)
noncomputable abbrev m5aR : ℝ := (m5aQ : ℝ)
noncomputable abbrev m6aR : ℝ := (m6aQ : ℝ)
noncomputable abbrev c1aR : ℝ := (c1aQ : ℝ)
noncomputable abbrev c2aR : ℝ := (c2aQ : ℝ)
noncomputable abbrev c5aR : ℝ := (c5aQ : ℝ)

lemma z6Of_asym (z1 z2 z5 : ℝ) :
    z6Of m1aR m2aR m5aR m6aR z1 z2 z5 = -c1aR * z1 - c2aR * z2 - c5aR * z5 := by
  unfold z6Of m1aR m2aR m5aR m6aR c1aR c2aR c5aR m1aQ m2aQ m5aQ m6aQ c1aQ c2aQ c5aQ
  push_cast; ring

/-- The 4D $C_{2v}$ residual vector at the asymmetric masses. -/
noncomputable def c2vAsymF (v : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => c2vF0 m1aR m2aR m5aR m6aR (v 0) (v 1) (v 2) (v 3)
  | 1 => c2vF1 m1aR m2aR m5aR m6aR (v 0) (v 1) (v 2) (v 3)
  | 2 => c2vF2 m1aR m2aR m5aR m6aR (v 0) (v 1) (v 2) (v 3)
  | 3 => c2vF3 m1aR m2aR m5aR m6aR (v 0) (v 1) (v 2) (v 3)

/-! ## Section 2: Exact Analytical 4×4 Jacobian & Directional Derivative -/

def c2vAsymDz16Q : Fin 4 → ℚ | 0 => 0 | 1 => 1 + c1aQ | 2 => c2aQ | 3 => c5aQ
def c2vAsymDz26Q : Fin 4 → ℚ | 0 => 0 | 1 => c1aQ | 2 => 1 + c2aQ | 3 => c5aQ
def c2vAsymDz56Q : Fin 4 → ℚ | 0 => 0 | 1 => c1aQ | 2 => c2aQ | 3 => 1 + c5aQ

noncomputable def c2vAsymJacCore
    (y z1 z2 z5 z6 i13 i15 i16 i35 i36 i56 d13 d15 d16 d35 d36 d56 lam : ℝ)
    (i j : Fin 4) : ℝ :=
  let dr13 : ℝ := match j with | 0 => 2 * y | 1 => 2 * (z1 - z2) | 2 => -2 * (z1 - z2) | 3 => 0
  let dr15 : ℝ := match j with | 0 => 0 | 1 => 2 * (z1 - z5) | 2 => 0 | 3 => -2 * (z1 - z5)
  let dz16 : ℝ := (c2vAsymDz16Q j : ℝ)
  let dr16 : ℝ := 2 * (z1 - z6) * dz16
  let dr35 : ℝ := match j with | 0 => 2 * y | 1 => 0 | 2 => 2 * (z2 - z5) | 3 => -2 * (z2 - z5)
  let dz26 : ℝ := (c2vAsymDz26Q j : ℝ)
  let dr36 : ℝ := (if j = 0 then 2 * y else 0) + 2 * (z2 - z6) * dz26
  let dz56 : ℝ := (c2vAsymDz56Q j : ℝ)
  let dr56 : ℝ := 2 * (z5 - z6) * dz56
  let dlam : ℝ := 2 * m2aR * d13 * dr13 + m5aR * d15 * dr15 + m6aR * d16 * dr16
  match i with
  | 0 =>
    (if j = 0 then m2aR * (-(1 / (2 * y ^ 3))) + 2 * m1aR * i13 + m5aR * i35 + m6aR * i36 - lam else 0)
      + y * (2 * m1aR * d13 * dr13 + m5aR * d35 * dr35 + m6aR * d36 * dr36 - dlam)
  | 1 =>
    2 * m2aR * (c2vDz12Q j : ℝ) * i13 + 2 * m2aR * (z1 - z2) * d13 * dr13
      + m5aR * (c2vDz15Q j : ℝ) * i15 + m5aR * (z1 - z5) * d15 * dr15
      + m6aR * dz16 * i16 + m6aR * (z1 - z6) * d16 * dr16
      - dlam * z1 - (if j = 1 then lam else 0)
  | 2 =>
    2 * m1aR * (c2vDz21Q j : ℝ) * i13 + 2 * m1aR * (z2 - z1) * d13 * dr13
      + m5aR * (c2vDz25Q j : ℝ) * i35 + m5aR * (z2 - z5) * d35 * dr35
      + m6aR * dz26 * i36 + m6aR * (z2 - z6) * d36 * dr36
      - dlam * z2 - (if j = 2 then lam else 0)
  | 3 =>
    2 * m1aR * (c2vDz51Q j : ℝ) * i15 + 2 * m1aR * (z5 - z1) * d15 * dr15
      + 2 * m2aR * (c2vDz52Q j : ℝ) * i35 + 2 * m2aR * (z5 - z2) * d35 * dr35
      + m6aR * dz56 * i56 + m6aR * (z5 - z6) * d56 * dr56
      - dlam * z5 - (if j = 3 then lam else 0)

noncomputable def c2vAsymJac (v : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  let y := v 0; let z1 := v 1; let z2 := v 2; let z5 := v 3
  let z6 := -c1aR * z1 - c2aR * z2 - c5aR * z5
  let r13 := 1 + y ^ 2 + (z1 - z2) ^ 2
  let r15 := 1 + (z1 - z5) ^ 2
  let r16 := 1 + (z1 - z6) ^ 2
  let r35 := y ^ 2 + (z2 - z5) ^ 2
  let r36 := y ^ 2 + (z2 - z6) ^ 2
  let r56 := (z5 - z6) ^ 2
  c2vAsymJacCore y z1 z2 z5 z6
    (invCube r13) (invCube r15) (invCube r16) (invCube r35) (invCube r36) (invCube r56)
    (dInvCube r13) (dInvCube r15) (dInvCube r16) (dInvCube r35) (dInvCube r36) (dInvCube r56)
    (m1aR / 4 + 2 * m2aR * invCube r13 + m5aR * invCube r15 + m6aR * invCube r16) i j

lemma c2vAsymJacCore_sum0 (y z1 z2 z5 z6 i13 i15 i16 i35 i36 i56 d13 d15 d16 d35 d36 d56 lam : ℝ)
    (d : Fin 4 → ℝ) :
    m2aR * (-(1 / (2 * y ^ 3)) * d 0)
      + (2 * m1aR * d 0 * i13 + 2 * m1aR * y * (d13 * (2 * y * d 0 + 2 * (z1 - z2) * (d 1 - d 2))))
      + (m5aR * d 0 * i35 + m5aR * y * (d35 * (2 * y * d 0 + 2 * (z2 - z5) * (d 2 - d 3))))
      + (m6aR * d 0 * i36 + m6aR * y * (d36 * (2 * y * d 0 + 2 * (z2 - z6) * (c1aR * d 1 + (1 + c2aR) * d 2 + c5aR * d 3))))
      - ((2 * m2aR * (d13 * (2 * y * d 0 + 2 * (z1 - z2) * (d 1 - d 2)))
          + m5aR * (d15 * (2 * (z1 - z5) * (d 1 - d 3)))
          + m6aR * (d16 * (2 * (z1 - z6) * ((1 + c1aR) * d 1 + c2aR * d 2 + c5aR * d 3)))) * y + lam * d 0)
    = ∑ j : Fin 4, c2vAsymJacCore y z1 z2 z5 z6 i13 i15 i16 i35 i36 i56 d13 d15 d16 d35 d36 d56 lam 0 j * d j := by
  rw [Fin.sum_univ_four]
  dsimp only [c2vAsymJacCore, c2vAsymDz16Q, c2vAsymDz26Q, c2vAsymDz56Q]
  simp only [Fin.reduceEq, ↓reduceIte, Rat.cast_zero, Rat.cast_add, Rat.cast_one]
  ring

lemma c2vAsymJacCore_sum1 (y z1 z2 z5 z6 i13 i15 i16 i35 i36 i56 d13 d15 d16 d35 d36 d56 lam : ℝ)
    (d : Fin 4 → ℝ) :
    (2 * m2aR * (d 1 - d 2) * i13 + 2 * m2aR * (z1 - z2) * (d13 * (2 * y * d 0 + 2 * (z1 - z2) * (d 1 - d 2))))
      + (m5aR * (d 1 - d 3) * i15 + m5aR * (z1 - z5) * (d15 * (2 * (z1 - z5) * (d 1 - d 3))))
      + (m6aR * ((1 + c1aR) * d 1 + c2aR * d 2 + c5aR * d 3) * i16
          + m6aR * (z1 - z6) * (d16 * (2 * (z1 - z6) * ((1 + c1aR) * d 1 + c2aR * d 2 + c5aR * d 3))))
      - ((2 * m2aR * (d13 * (2 * y * d 0 + 2 * (z1 - z2) * (d 1 - d 2)))
          + m5aR * (d15 * (2 * (z1 - z5) * (d 1 - d 3)))
          + m6aR * (d16 * (2 * (z1 - z6) * ((1 + c1aR) * d 1 + c2aR * d 2 + c5aR * d 3)))) * z1 + lam * d 1)
    = ∑ j : Fin 4, c2vAsymJacCore y z1 z2 z5 z6 i13 i15 i16 i35 i36 i56 d13 d15 d16 d35 d36 d56 lam 1 j * d j := by
  rw [Fin.sum_univ_four]
  dsimp only [c2vAsymJacCore, c2vAsymDz16Q, c2vAsymDz26Q, c2vAsymDz56Q, c2vDz12Q, c2vDz15Q]
  simp only [Fin.reduceEq, ↓reduceIte, Rat.cast_zero, Rat.cast_add, Rat.cast_one, Rat.cast_neg]
  ring

lemma c2vAsymJacCore_sum2 (y z1 z2 z5 z6 i13 i15 i16 i35 i36 i56 d13 d15 d16 d35 d36 d56 lam : ℝ)
    (d : Fin 4 → ℝ) :
    (2 * m1aR * (d 2 - d 1) * i13 + 2 * m1aR * (z2 - z1) * (d13 * (2 * y * d 0 + 2 * (z1 - z2) * (d 1 - d 2))))
      + (m5aR * (d 2 - d 3) * i35 + m5aR * (z2 - z5) * (d35 * (2 * y * d 0 + 2 * (z2 - z5) * (d 2 - d 3))))
      + (m6aR * (c1aR * d 1 + (1 + c2aR) * d 2 + c5aR * d 3) * i36
          + m6aR * (z2 - z6) * (d36 * (2 * y * d 0 + 2 * (z2 - z6) * (c1aR * d 1 + (1 + c2aR) * d 2 + c5aR * d 3))))
      - ((2 * m2aR * (d13 * (2 * y * d 0 + 2 * (z1 - z2) * (d 1 - d 2)))
          + m5aR * (d15 * (2 * (z1 - z5) * (d 1 - d 3)))
          + m6aR * (d16 * (2 * (z1 - z6) * ((1 + c1aR) * d 1 + c2aR * d 2 + c5aR * d 3)))) * z2 + lam * d 2)
    = ∑ j : Fin 4, c2vAsymJacCore y z1 z2 z5 z6 i13 i15 i16 i35 i36 i56 d13 d15 d16 d35 d36 d56 lam 2 j * d j := by
  rw [Fin.sum_univ_four]
  dsimp only [c2vAsymJacCore, c2vAsymDz16Q, c2vAsymDz26Q, c2vAsymDz56Q, c2vDz21Q, c2vDz25Q]
  simp only [Fin.reduceEq, ↓reduceIte, Rat.cast_zero, Rat.cast_add, Rat.cast_one, Rat.cast_neg]
  ring

lemma c2vAsymJacCore_sum3 (y z1 z2 z5 z6 i13 i15 i16 i35 i36 i56 d13 d15 d16 d35 d36 d56 lam : ℝ)
    (d : Fin 4 → ℝ) :
    (2 * m1aR * (d 3 - d 1) * i15 + 2 * m1aR * (z5 - z1) * (d15 * (2 * (z1 - z5) * (d 1 - d 3))))
      + (2 * m2aR * (d 3 - d 2) * i35 + 2 * m2aR * (z5 - z2) * (d35 * (2 * y * d 0 + 2 * (z2 - z5) * (d 2 - d 3))))
      + (m6aR * (c1aR * d 1 + c2aR * d 2 + (1 + c5aR) * d 3) * i56
          + m6aR * (z5 - z6) * (d56 * (2 * (z5 - z6) * (c1aR * d 1 + c2aR * d 2 + (1 + c5aR) * d 3))))
      - ((2 * m2aR * (d13 * (2 * y * d 0 + 2 * (z1 - z2) * (d 1 - d 2)))
          + m5aR * (d15 * (2 * (z1 - z5) * (d 1 - d 3)))
          + m6aR * (d16 * (2 * (z1 - z6) * ((1 + c1aR) * d 1 + c2aR * d 2 + c5aR * d 3)))) * z5 + lam * d 3)
    = ∑ j : Fin 4, c2vAsymJacCore y z1 z2 z5 z6 i13 i15 i16 i35 i36 i56 d13 d15 d16 d35 d36 d56 lam 3 j * d j := by
  rw [Fin.sum_univ_four]
  dsimp only [c2vAsymJacCore, c2vAsymDz16Q, c2vAsymDz26Q, c2vAsymDz56Q, c2vDz51Q, c2vDz52Q]
  simp only [Fin.reduceEq, ↓reduceIte, Rat.cast_zero, Rat.cast_add, Rat.cast_one, Rat.cast_neg]
  ring

theorem c2vAsym_hasDerivAt_seg (x y : Fin 4 → ℝ) (t : ℝ)
    (hy_pos : 0 < (x 0 + t * (y 0 - x 0)))
    (h56_ne : (x 3 + t * (y 3 - x 3)) -
      (-c1aR * (x 1 + t * (y 1 - x 1)) - c2aR * (x 2 + t * (y 2 - x 2)) - c5aR * (x 3 + t * (y 3 - x 3))) ≠ 0)
    (i : Fin 4) :
    HasDerivAt (fun s => c2vAsymF (fun j => x j + s * (y j - x j)) i)
      (∑ j : Fin 4, c2vAsymJac (fun j => x j + t * (y j - x j)) i j * (y j - x j)) t := by
  let p : Fin 4 → ℝ → ℝ := fun j s => x j + s * (y j - x j)
  let d : Fin 4 → ℝ := fun j => y j - x j
  have hp : ∀ j : Fin 4, HasDerivAt (p j) (d j) t := fun j => by
    simpa [p, d] using ((hasDerivAt_id t).mul_const (y j - x j)).const_add (x j)
  let p6 : ℝ → ℝ := fun s => -c1aR * p 1 s - c2aR * p 2 s - c5aR * p 3 s
  have hp6 : HasDerivAt p6 (-c1aR * d 1 - c2aR * d 2 - c5aR * d 3) t := by
    have h1 := ((hp 1).const_mul (-c1aR)).sub ((hp 2).const_mul c2aR)
    have h2 := h1.sub ((hp 3).const_mul c5aR)
    refine h2.congr_deriv ?_; ring
  let r13 : ℝ → ℝ := fun s => 1 + (p 0 s) ^ 2 + (p 1 s - p 2 s) ^ 2
  let r15 : ℝ → ℝ := fun s => 1 + (p 1 s - p 3 s) ^ 2
  let r16 : ℝ → ℝ := fun s => 1 + (p 1 s - p6 s) ^ 2
  let r35 : ℝ → ℝ := fun s => (p 0 s) ^ 2 + (p 2 s - p 3 s) ^ 2
  let r36 : ℝ → ℝ := fun s => (p 0 s) ^ 2 + (p 2 s - p6 s) ^ 2
  let r56 : ℝ → ℝ := fun s => (p 3 s - p6 s) ^ 2
  have hr13 : HasDerivAt r13 (2 * p 0 t * d 0 + 2 * (p 1 t - p 2 t) * (d 1 - d 2)) t := by
    refine ((((hp 0).pow 2).const_add (1 : ℝ)).add (((hp 1).sub (hp 2)).pow 2)).congr_deriv ?_
    simp only [Pi.sub_apply]; ring
  have hr15 : HasDerivAt r15 (2 * (p 1 t - p 3 t) * (d 1 - d 3)) t := by
    refine ((((hp 1).sub (hp 3)).pow 2).const_add (1 : ℝ)).congr_deriv ?_
    simp only [Pi.sub_apply]; ring
  have h16_lin : HasDerivAt (fun s => p 1 s - p6 s) ((1 + c1aR) * d 1 + c2aR * d 2 + c5aR * d 3) t := by
    refine ((hp 1).sub hp6).congr_deriv ?_; ring
  have hr16 : HasDerivAt r16 (2 * (p 1 t - p6 t) * ((1 + c1aR) * d 1 + c2aR * d 2 + c5aR * d 3)) t := by
    refine ((h16_lin.pow 2).const_add (1 : ℝ)).congr_deriv ?_; ring
  have hr35 : HasDerivAt r35 (2 * p 0 t * d 0 + 2 * (p 2 t - p 3 t) * (d 2 - d 3)) t := by
    refine (((hp 0).pow 2).add (((hp 2).sub (hp 3)).pow 2)).congr_deriv ?_
    simp only [Pi.sub_apply]; ring
  have h26_lin : HasDerivAt (fun s => p 2 s - p6 s) (c1aR * d 1 + (1 + c2aR) * d 2 + c5aR * d 3) t := by
    refine ((hp 2).sub hp6).congr_deriv ?_; ring
  have hr36 : HasDerivAt r36 (2 * p 0 t * d 0 + 2 * (p 2 t - p6 t) * (c1aR * d 1 + (1 + c2aR) * d 2 + c5aR * d 3)) t := by
    refine (((hp 0).pow 2).add (h26_lin.pow 2)).congr_deriv ?_; ring
  have h56_lin : HasDerivAt (fun s => p 3 s - p6 s) (c1aR * d 1 + c2aR * d 2 + (1 + c5aR) * d 3) t := by
    refine ((hp 3).sub hp6).congr_deriv ?_; ring
  have hr56 : HasDerivAt r56 (2 * (p 3 t - p6 t) * (c1aR * d 1 + c2aR * d 2 + (1 + c5aR) * d 3)) t := by
    refine (h56_lin.pow 2).congr_deriv ?_; ring
  have hi13 := (hasDerivAt_invCube_alt (r2 := r13 t) (by dsimp [r13]; positivity)).comp t hr13
  have hi15 := (hasDerivAt_invCube_alt (r2 := r15 t) (by dsimp [r15]; positivity)).comp t hr15
  have hi16 := (hasDerivAt_invCube_alt (r2 := r16 t) (by dsimp [r16]; positivity)).comp t hr16
  have hi35 := (hasDerivAt_invCube_alt (r2 := r35 t) (by dsimp [r35]; positivity)).comp t hr35
  have hi36 := (hasDerivAt_invCube_alt (r2 := r36 t) (by dsimp [r36]; positivity)).comp t hr36
  have hi56 := (hasDerivAt_invCube_alt (r2 := r56 t) (sq_pos_of_ne_zero h56_ne)).comp t hr56
  let lamS : ℝ → ℝ := fun s => m1aR / 4 + 2 * m2aR * invCube (r13 s) + m5aR * invCube (r15 s) + m6aR * invCube (r16 s)
  have hlam : HasDerivAt lamS
      (2 * m2aR * (dInvCube (r13 t) * (2 * p 0 t * d 0 + 2 * (p 1 t - p 2 t) * (d 1 - d 2)))
        + m5aR * (dInvCube (r15 t) * (2 * (p 1 t - p 3 t) * (d 1 - d 3)))
        + m6aR * (dInvCube (r16 t) * (2 * (p 1 t - p6 t) * ((1 + c1aR) * d 1 + c2aR * d 2 + c5aR * d 3)))) t :=
    (((hi13.const_mul (2 * m2aR)).const_add (m1aR / 4)).add (hi15.const_mul m5aR)).add (hi16.const_mul m6aR)
  fin_cases i
  · have hinv_y2 : HasDerivAt (fun s => m2aR * (1 / (4 * (p 0 s) ^ 2)))
        (m2aR * (-(1 / (2 * (p 0 t) ^ 3)) * d 0)) t := by
      have hden : HasDerivAt (fun s => 4 * (p 0 s) ^ 2) (8 * p 0 t * d 0) t := by
        refine (((hp 0).pow 2).const_mul (4 : ℝ)).congr_deriv ?_; ring
      have hdiv := (hasDerivAt_const t (1 : ℝ)).div hden (by positivity)
      refine (hdiv.const_mul m2aR).congr_deriv ?_
      have hy0 : p 0 t ≠ 0 := hy_pos.ne'
      field_simp [hy0]; ring
    have htot := (((hinv_y2.add (((hp 0).const_mul (2 * m1aR)).mul hi13)).add
      (((hp 0).const_mul m5aR).mul hi35)).add (((hp 0).const_mul m6aR).mul hi36)).sub (hlam.mul (hp 0))
    have hfun : (fun s => c2vAsymF (fun j => x j + s * (y j - x j)) 0) =
        fun s => m2aR * (1 / (4 * (p 0 s) ^ 2)) + 2 * m1aR * p 0 s * invCube (r13 s)
          + m5aR * p 0 s * invCube (r35 s) + m6aR * p 0 s * invCube (r36 s) - lamS s * p 0 s := by
      ext s; simp only [c2vAsymF, c2vF0, lamC2v, z6Of_asym, p, p6, r13, r15, r16, r35, r36, lamS]; ring
    change HasDerivAt (fun s => c2vAsymF (fun j => x j + s * (y j - x j)) 0) _ t
    rw [hfun]
    refine htot.congr_deriv ?_
    exact c2vAsymJacCore_sum0 (p 0 t) (p 1 t) (p 2 t) (p 3 t) (p6 t)
      (invCube (r13 t)) (invCube (r15 t)) (invCube (r16 t))
      (invCube (r35 t)) (invCube (r36 t)) (invCube (r56 t))
      (dInvCube (r13 t)) (dInvCube (r15 t)) (dInvCube (r16 t))
      (dInvCube (r35 t)) (dInvCube (r36 t)) (dInvCube (r56 t)) (lamS t) d
  · have htot := (((((hp 1).sub (hp 2)).const_mul (2 * m2aR)).mul hi13).add
      ((((hp 1).sub (hp 3)).const_mul m5aR).mul hi15)).add
      ((h16_lin.const_mul m6aR).mul hi16) |>.sub (hlam.mul (hp 1))
    have hfun : (fun s => c2vAsymF (fun j => x j + s * (y j - x j)) 1) =
        fun s => 2 * m2aR * (p 1 s - p 2 s) * invCube (r13 s) + m5aR * (p 1 s - p 3 s) * invCube (r15 s)
          + m6aR * (p 1 s - p6 s) * invCube (r16 s) - lamS s * p 1 s := by
      ext s; simp only [c2vAsymF, c2vF1, lamC2v, z6Of_asym, p, p6, r13, r15, r16, lamS]
    change HasDerivAt (fun s => c2vAsymF (fun j => x j + s * (y j - x j)) 1) _ t
    rw [hfun]
    refine htot.congr_deriv ?_
    exact c2vAsymJacCore_sum1 (p 0 t) (p 1 t) (p 2 t) (p 3 t) (p6 t)
      (invCube (r13 t)) (invCube (r15 t)) (invCube (r16 t))
      (invCube (r35 t)) (invCube (r36 t)) (invCube (r56 t))
      (dInvCube (r13 t)) (dInvCube (r15 t)) (dInvCube (r16 t))
      (dInvCube (r35 t)) (dInvCube (r36 t)) (dInvCube (r56 t)) (lamS t) d
  · have htot := (((((hp 2).sub (hp 1)).const_mul (2 * m1aR)).mul hi13).add
      ((((hp 2).sub (hp 3)).const_mul m5aR).mul hi35)).add
      ((h26_lin.const_mul m6aR).mul hi36) |>.sub (hlam.mul (hp 2))
    have hfun : (fun s => c2vAsymF (fun j => x j + s * (y j - x j)) 2) =
        fun s => 2 * m1aR * (p 2 s - p 1 s) * invCube (r13 s) + m5aR * (p 2 s - p 3 s) * invCube (r35 s)
          + m6aR * (p 2 s - p6 s) * invCube (r36 s) - lamS s * p 2 s := by
      ext s; simp only [c2vAsymF, c2vF2, lamC2v, z6Of_asym, p, p6, r13, r15, r16, r35, r36, lamS]
    change HasDerivAt (fun s => c2vAsymF (fun j => x j + s * (y j - x j)) 2) _ t
    rw [hfun]
    refine htot.congr_deriv ?_
    exact c2vAsymJacCore_sum2 (p 0 t) (p 1 t) (p 2 t) (p 3 t) (p6 t)
      (invCube (r13 t)) (invCube (r15 t)) (invCube (r16 t))
      (invCube (r35 t)) (invCube (r36 t)) (invCube (r56 t))
      (dInvCube (r13 t)) (dInvCube (r15 t)) (dInvCube (r16 t))
      (dInvCube (r35 t)) (dInvCube (r36 t)) (dInvCube (r56 t)) (lamS t) d
  · have htot := (((((hp 3).sub (hp 1)).const_mul (2 * m1aR)).mul hi15).add
      ((((hp 3).sub (hp 2)).const_mul (2 * m2aR)).mul hi35)).add
      ((h56_lin.const_mul m6aR).mul hi56) |>.sub (hlam.mul (hp 3))
    have hfun : (fun s => c2vAsymF (fun j => x j + s * (y j - x j)) 3) =
        fun s => 2 * m1aR * (p 3 s - p 1 s) * invCube (r15 s) + 2 * m2aR * (p 3 s - p 2 s) * invCube (r35 s)
          + m6aR * (p 3 s - p6 s) * invCube (r56 s) - lamS s * p 3 s := by
      ext s; simp only [c2vAsymF, c2vF3, lamC2v, z6Of_asym, p, p6, r13, r15, r16, r35, r56, lamS]
    change HasDerivAt (fun s => c2vAsymF (fun j => x j + s * (y j - x j)) 3) _ t
    rw [hfun]
    refine htot.congr_deriv ?_
    exact c2vAsymJacCore_sum3 (p 0 t) (p 1 t) (p 2 t) (p 3 t) (p6 t)
      (invCube (r13 t)) (invCube (r15 t)) (invCube (r16 t))
      (invCube (r35 t)) (invCube (r36 t)) (invCube (r56 t))
      (dInvCube (r13 t)) (dInvCube (r15 t)) (dInvCube (r16 t))
      (dInvCube (r35 t)) (dInvCube (r36 t)) (dInvCube (r56 t)) (lamS t) d

/-! ## Section 3: Computable Rational Interval Evaluators for Asymmetric Masses -/

def c2vAsymZ6Ivl (z1I z2I z5I : QIvl) : QIvl :=
  (z1I.scale (-c1aQ)).sub ((z2I.scale c2aQ).add (z5I.scale c5aQ))

def c2vAsymDistIvls (yI z1I z2I z5I : QIvl) : Fin 6 → QIvl :=
  let z6I := c2vAsymZ6Ivl z1I z2I z5I
  ![ ((QIvl.const 1).add yI.sq).add (z1I.sub z2I).sq,
     (QIvl.const 1).add (z1I.sub z5I).sq,
     (QIvl.const 1).add (z1I.sub z6I).sq,
     yI.sq.add (z2I.sub z5I).sq,
     yI.sq.add (z2I.sub z6I).sq,
     (z5I.sub z6I).sq ]

def c2vAsymFIvl (yI z1I z2I z5I : QIvl) (ic : Fin 6 → QIvl) (i : Fin 4) : QIvl :=
  let z6I := c2vAsymZ6Ivl z1I z2I z5I
  let lamI := (((QIvl.const (m1aQ / 4)).add ((ic 0).scale (2 * m2aQ))).add ((ic 1).scale m5aQ)).add ((ic 2).scale m6aQ)
  match i with
  | 0 => (((yI.quarterInvSq.scale m2aQ).add ((yI.mul (ic 0)).scale (2 * m1aQ))).add
            (((yI.mul (ic 3)).scale m5aQ).add ((yI.mul (ic 4)).scale m6aQ))).sub (lamI.mul yI)
  | 1 => ((((z1I.sub z2I).mul (ic 0)).scale (2 * m2aQ)).add
            ((((z1I.sub z5I).mul (ic 1)).scale m5aQ).add (((z1I.sub z6I).mul (ic 2)).scale m6aQ))).sub (lamI.mul z1I)
  | 2 => ((((z2I.sub z1I).mul (ic 0)).scale (2 * m1aQ)).add
            ((((z2I.sub z5I).mul (ic 3)).scale m5aQ).add (((z2I.sub z6I).mul (ic 4)).scale m6aQ))).sub (lamI.mul z2I)
  | 3 => ((((z5I.sub z1I).mul (ic 1)).scale (2 * m1aQ)).add
            ((((z5I.sub z2I).mul (ic 3)).scale (2 * m2aQ)).add (((z5I.sub z6I).mul (ic 5)).scale m6aQ))).sub (lamI.mul z5I)

def c2vAsymJacIvlCore
    (yI z1I z2I z5I z6I i13 i15 i16 i35 i36 i56 d13 d15 d16 d35 d36 d56 lamI : QIvl)
    (i j : Fin 4) : QIvl :=
  let dr13 := c2vDr13Ivl yI z1I z2I j
  let dr15 := c2vDr15Ivl z1I z5I j
  let dr16 := (z1I.sub z6I).scale (2 * c2vAsymDz16Q j)
  let dr35 := c2vDr35Ivl yI z2I z5I j
  let dr36 := (if j = 0 then yI.scale 2 else QIvl.const 0).add ((z2I.sub z6I).scale (2 * c2vAsymDz26Q j))
  let dr56 := (z5I.sub z6I).scale (2 * c2vAsymDz56Q j)
  let dlamI := ((d13.scale (2 * m2aQ)).mul dr13).add (((d15.scale m5aQ).mul dr15).add ((d16.scale m6aQ).mul dr16))
  match i with
  | 0 =>
    let t0 := if j = 0 then (((yI.negHalfInvCube.scale m2aQ).add (i13.scale (2 * m1aQ))).add
                ((i35.scale m5aQ).add (i36.scale m6aQ))).sub lamI
              else QIvl.const 0
    t0.add (yI.mul ((((d13.scale (2 * m1aQ)).mul dr13).add (((d35.scale m5aQ).mul dr35).add ((d36.scale m6aQ).mul dr36))).sub dlamI))
  | 1 =>
    let t1 := (i13.scale (2 * m2aQ * c2vDz12Q j)).add ((((z1I.sub z2I).scale (2 * m2aQ)).mul d13).mul dr13)
    let t2 := (i15.scale (m5aQ * c2vDz15Q j)).add ((((z1I.sub z5I).scale m5aQ).mul d15).mul dr15)
    let t3 := (i16.scale (m6aQ * c2vAsymDz16Q j)).add ((((z1I.sub z6I).scale m6aQ).mul d16).mul dr16)
    (((t1.add t2).add t3).sub (dlamI.mul z1I)).sub (if j = 1 then lamI else QIvl.const 0)
  | 2 =>
    let t1 := (i13.scale (2 * m1aQ * c2vDz21Q j)).add ((((z2I.sub z1I).scale (2 * m1aQ)).mul d13).mul dr13)
    let t2 := (i35.scale (m5aQ * c2vDz25Q j)).add ((((z2I.sub z5I).scale m5aQ).mul d35).mul dr35)
    let t3 := (i36.scale (m6aQ * c2vAsymDz26Q j)).add ((((z2I.sub z6I).scale m6aQ).mul d36).mul dr36)
    (((t1.add t2).add t3).sub (dlamI.mul z2I)).sub (if j = 2 then lamI else QIvl.const 0)
  | 3 =>
    let t1 := (i15.scale (2 * m1aQ * c2vDz51Q j)).add ((((z5I.sub z1I).scale (2 * m1aQ)).mul d15).mul dr15)
    let t2 := (i35.scale (2 * m2aQ * c2vDz52Q j)).add ((((z5I.sub z2I).scale (2 * m2aQ)).mul d35).mul dr35)
    let t3 := (i56.scale (m6aQ * c2vAsymDz56Q j)).add ((((z5I.sub z6I).scale m6aQ).mul d56).mul dr56)
    (((t1.add t2).add t3).sub (dlamI.mul z5I)).sub (if j = 3 then lamI else QIvl.const 0)

def c2vAsymJacIvl (yI z1I z2I z5I : QIvl) (ic : Fin 6 → QIvl) (i j : Fin 4) : QIvl :=
  let rI := c2vAsymDistIvls yI z1I z2I z5I
  let z6I := c2vAsymZ6Ivl z1I z2I z5I
  let lamI := (((QIvl.const (m1aQ / 4)).add ((ic 0).scale (2 * m2aQ))).add ((ic 1).scale m5aQ)).add ((ic 2).scale m6aQ)
  c2vAsymJacIvlCore yI z1I z2I z5I z6I
    (ic 0) (ic 1) (ic 2) (ic 3) (ic 4) (ic 5)
    (QIvl.dInvCubeOf (rI 0) (ic 0)) (QIvl.dInvCubeOf (rI 1) (ic 1))
    (QIvl.dInvCubeOf (rI 2) (ic 2)) (QIvl.dInvCubeOf (rI 3) (ic 3))
    (QIvl.dInvCubeOf (rI 4) (ic 4)) (QIvl.dInvCubeOf (rI 5) (ic 5))
    lamI i j

lemma c2vAsymZ6Ivl_sound {z1 z2 z5 : ℝ} {z1I z2I z5I : QIvl}
    (hz1 : z1I.Mem z1) (hz2 : z2I.Mem z2) (hz5 : z5I.Mem z5) :
    (c2vAsymZ6Ivl z1I z2I z5I).Mem (-c1aR * z1 - c2aR * z2 - c5aR * z5) :=
  ((hz1.mem_scale (-c1aQ)).mem_sub ((hz2.mem_scale c2aQ).mem_add (hz5.mem_scale c5aQ))).congr
    (by push_cast; ring)

lemma c2vAsymDistIvls_sound {v : Fin 4 → ℝ} {yI z1I z2I z5I : QIvl}
    (hy : yI.Mem (v 0)) (hz1 : z1I.Mem (v 1)) (hz2 : z2I.Mem (v 2)) (hz5 : z5I.Mem (v 3)) :
    let rI := c2vAsymDistIvls yI z1I z2I z5I
    let z6 := -c1aR * v 1 - c2aR * v 2 - c5aR * v 3
    (rI 0).Mem (1 + (v 0) ^ 2 + (v 1 - v 2) ^ 2) ∧
    (rI 1).Mem (1 + (v 1 - v 3) ^ 2) ∧
    (rI 2).Mem (1 + (v 1 - z6) ^ 2) ∧
    (rI 3).Mem ((v 0) ^ 2 + (v 2 - v 3) ^ 2) ∧
    (rI 4).Mem ((v 0) ^ 2 + (v 2 - z6) ^ 2) ∧
    (rI 5).Mem ((v 3 - z6) ^ 2) := by
  have hz6 := c2vAsymZ6Ivl_sound hz1 hz2 hz5
  have h1 : (QIvl.const 1).Mem (1 : ℝ) := by simpa using QIvl.mem_const 1
  exact ⟨(h1.mem_add hy.mem_sq).mem_add (hz1.mem_sub hz2).mem_sq,
         h1.mem_add (hz1.mem_sub hz5).mem_sq,
         h1.mem_add (hz1.mem_sub hz6).mem_sq,
         hy.mem_sq.mem_add (hz2.mem_sub hz5).mem_sq,
         hy.mem_sq.mem_add (hz2.mem_sub hz6).mem_sq,
         (hz5.mem_sub hz6).mem_sq⟩

lemma c2vAsymFIvl_sound {v : Fin 4 → ℝ} {yI z1I z2I z5I : QIvl} {ic : Fin 6 → QIvl}
    (hy_pos : 0 < yI.lo)
    (hy : yI.Mem (v 0)) (hz1 : z1I.Mem (v 1)) (hz2 : z2I.Mem (v 2)) (hz5 : z5I.Mem (v 3))
    (hic0 : (ic 0).Mem (invCube (1 + (v 0) ^ 2 + (v 1 - v 2) ^ 2)))
    (hic1 : (ic 1).Mem (invCube (1 + (v 1 - v 3) ^ 2)))
    (hic2 : (ic 2).Mem (invCube (1 + (v 1 - (-c1aR * v 1 - c2aR * v 2 - c5aR * v 3)) ^ 2)))
    (hic3 : (ic 3).Mem (invCube ((v 0) ^ 2 + (v 2 - v 3) ^ 2)))
    (hic4 : (ic 4).Mem (invCube ((v 0) ^ 2 + (v 2 - (-c1aR * v 1 - c2aR * v 2 - c5aR * v 3)) ^ 2)))
    (hic5 : (ic 5).Mem (invCube ((v 3 - (-c1aR * v 1 - c2aR * v 2 - c5aR * v 3)) ^ 2)))
    (i : Fin 4) :
    (c2vAsymFIvl yI z1I z2I z5I ic i).Mem (c2vAsymF v i) := by
  have hz6 := c2vAsymZ6Ivl_sound hz1 hz2 hz5
  have hlam : ((((QIvl.const (m1aQ / 4)).add ((ic 0).scale (2 * m2aQ))).add ((ic 1).scale m5aQ)).add
      ((ic 2).scale m6aQ)).Mem (lamC2v m1aR m2aR m5aR m6aR (v 0) (v 1) (v 2) (v 3)) :=
    ((((QIvl.mem_const (m1aQ / 4)).mem_add (hic0.mem_scale (2 * m2aQ))).mem_add
      (hic1.mem_scale m5aQ)).mem_add (hic2.mem_scale m6aQ)).congr
      (by unfold lamC2v; rw [z6Of_asym]; push_cast; ring)
  fin_cases i
  · have h := ((((hy.mem_quarterInvSq hy_pos).mem_scale m2aQ).mem_add ((hy.mem_mul hic0).mem_scale (2 * m1aQ))).mem_add
      (((hy.mem_mul hic3).mem_scale m5aQ).mem_add ((hy.mem_mul hic4).mem_scale m6aQ))).mem_sub (hlam.mem_mul hy)
    exact h.congr (by dsimp only [c2vAsymF]; unfold c2vF0; rw [z6Of_asym]; push_cast; ring)
  · have h := ((((hz1.mem_sub hz2).mem_mul hic0).mem_scale (2 * m2aQ)).mem_add
      ((((hz1.mem_sub hz5).mem_mul hic1).mem_scale m5aQ).mem_add
        (((hz1.mem_sub hz6).mem_mul hic2).mem_scale m6aQ))).mem_sub (hlam.mem_mul hz1)
    exact h.congr (by dsimp only [c2vAsymF]; unfold c2vF1; rw [z6Of_asym]; push_cast; ring)
  · have h := ((((hz2.mem_sub hz1).mem_mul hic0).mem_scale (2 * m1aQ)).mem_add
      ((((hz2.mem_sub hz5).mem_mul hic3).mem_scale m5aQ).mem_add
        (((hz2.mem_sub hz6).mem_mul hic4).mem_scale m6aQ))).mem_sub (hlam.mem_mul hz2)
    exact h.congr (by dsimp only [c2vAsymF]; unfold c2vF2; rw [z6Of_asym]; push_cast; ring)
  · have h := ((((hz5.mem_sub hz1).mem_mul hic1).mem_scale (2 * m1aQ)).mem_add
      ((((hz5.mem_sub hz2).mem_mul hic3).mem_scale (2 * m2aQ)).mem_add
        (((hz5.mem_sub hz6).mem_mul hic5).mem_scale m6aQ))).mem_sub (hlam.mem_mul hz5)
    exact h.congr (by dsimp only [c2vAsymF]; unfold c2vF3; rw [z6Of_asym]; push_cast; ring)

/-- Compact uniform soundness lemma for all 16 entries of `c2vAsymJacIvlCore`. -/
lemma c2vAsymJacIvlCore_sound
    {y z1 z2 z5 z6 i13 i15 i16 i35 i36 i56 d13 d15 d16 d35 d36 d56 lam : ℝ}
    {yI z1I z2I z5I z6I i13I i15I i16I i35I i36I i56I d13I d15I d16I d35I d36I d56I lamI : QIvl}
    (hy_pos : 0 < yI.lo)
    (hy : yI.Mem y) (hz1 : z1I.Mem z1) (hz2 : z2I.Mem z2) (hz5 : z5I.Mem z5) (hz6 : z6I.Mem z6)
    (hi13 : i13I.Mem i13) (hi15 : i15I.Mem i15) (hi16 : i16I.Mem i16)
    (hi35 : i35I.Mem i35) (hi36 : i36I.Mem i36) (hi56 : i56I.Mem i56)
    (hd13 : d13I.Mem d13) (hd15 : d15I.Mem d15) (hd16 : d16I.Mem d16)
    (hd35 : d35I.Mem d35) (hd36 : d36I.Mem d36) (hd56 : d56I.Mem d56)
    (hlam : lamI.Mem lam) (i j : Fin 4) :
    (c2vAsymJacIvlCore yI z1I z2I z5I z6I i13I i15I i16I i35I i36I i56I
        d13I d15I d16I d35I d36I d56I lamI i j).Mem
      (c2vAsymJacCore y z1 z2 z5 z6 i13 i15 i16 i35 i36 i56
        d13 d15 d16 d35 d36 d56 lam i j) := by
  have hdr13 : (c2vDr13Ivl yI z1I z2I j).Mem
      (match j with | 0 => 2 * y | 1 => 2 * (z1 - z2) | 2 => -2 * (z1 - z2) | 3 => 0) := by
    match j with
    | 0 => exact (hy.mem_scale 2).congr (by push_cast; ring)
    | 1 => exact ((hz1.mem_sub hz2).mem_scale 2).congr (by push_cast; ring)
    | 2 => exact ((hz1.mem_sub hz2).mem_scale (-2)).congr (by push_cast; ring)
    | 3 => exact (QIvl.mem_const 0).congr (by push_cast; rfl)
  have hdr15 : (c2vDr15Ivl z1I z5I j).Mem
      (match j with | 0 => 0 | 1 => 2 * (z1 - z5) | 2 => 0 | 3 => -2 * (z1 - z5)) := by
    match j with
    | 0 => exact (QIvl.mem_const 0).congr (by push_cast; rfl)
    | 1 => exact ((hz1.mem_sub hz5).mem_scale 2).congr (by push_cast; ring)
    | 2 => exact (QIvl.mem_const 0).congr (by push_cast; rfl)
    | 3 => exact ((hz1.mem_sub hz5).mem_scale (-2)).congr (by push_cast; ring)
  have hdr16 : ((z1I.sub z6I).scale (2 * c2vAsymDz16Q j)).Mem
      (2 * (z1 - z6) * (c2vAsymDz16Q j : ℝ)) :=
    ((hz1.mem_sub hz6).mem_scale (2 * c2vAsymDz16Q j)).congr (by push_cast; ring)
  have hdr35 : (c2vDr35Ivl yI z2I z5I j).Mem
      (match j with | 0 => 2 * y | 1 => 0 | 2 => 2 * (z2 - z5) | 3 => -2 * (z2 - z5)) := by
    match j with
    | 0 => exact (hy.mem_scale 2).congr (by push_cast; ring)
    | 1 => exact (QIvl.mem_const 0).congr (by push_cast; rfl)
    | 2 => exact ((hz2.mem_sub hz5).mem_scale 2).congr (by push_cast; ring)
    | 3 => exact ((hz2.mem_sub hz5).mem_scale (-2)).congr (by push_cast; ring)
  have hdr36 : ((if j = 0 then yI.scale 2 else QIvl.const 0).add
      ((z2I.sub z6I).scale (2 * c2vAsymDz26Q j))).Mem
      ((if j = 0 then 2 * y else 0) + 2 * (z2 - z6) * (c2vAsymDz26Q j : ℝ)) := by
    have h0 : (if j = 0 then yI.scale 2 else QIvl.const 0).Mem (if j = 0 then 2 * y else 0) := by
      split_ifs
      · exact (hy.mem_scale 2).congr (by push_cast; ring)
      · exact (QIvl.mem_const 0).congr (by push_cast; rfl)
    exact h0.mem_add (((hz2.mem_sub hz6).mem_scale (2 * c2vAsymDz26Q j)).congr (by push_cast; ring))
  have hdr56 : ((z5I.sub z6I).scale (2 * c2vAsymDz56Q j)).Mem
      (2 * (z5 - z6) * (c2vAsymDz56Q j : ℝ)) :=
    ((hz5.mem_sub hz6).mem_scale (2 * c2vAsymDz56Q j)).congr (by push_cast; ring)
  have hdlam := ((hd13.mem_scale (2 * m2aQ)).mem_mul hdr13).mem_add
    (((hd15.mem_scale m5aQ).mem_mul hdr15).mem_add ((hd16.mem_scale m6aQ).mem_mul hdr16))
  match i with
  | 0 =>
    dsimp only [c2vAsymJacIvlCore, c2vAsymJacCore]
    have ht0 : (if j = 0 then (((yI.negHalfInvCube.scale m2aQ).add (i13I.scale (2 * m1aQ))).add
        ((i35I.scale m5aQ).add (i36I.scale m6aQ))).sub lamI else QIvl.const 0).Mem
        (if j = 0 then m2aR * (-(1 / (2 * y ^ 3))) + 2 * m1aR * i13 + m5aR * i35 + m6aR * i36 - lam else 0) := by
      split_ifs
      · exact ((((hy.mem_negHalfInvCube hy_pos).mem_scale m2aQ).mem_add (hi13.mem_scale (2 * m1aQ))).mem_add
          ((hi35.mem_scale m5aQ).mem_add (hi36.mem_scale m6aQ))).mem_sub hlam |>.congr (by push_cast; ring)
      · exact (QIvl.mem_const 0).congr (by push_cast; rfl)
    have ht1 := hy.mem_mul ((((hd13.mem_scale (2 * m1aQ)).mem_mul hdr13).mem_add
      (((hd35.mem_scale m5aQ).mem_mul hdr35).mem_add ((hd36.mem_scale m6aQ).mem_mul hdr36))).mem_sub hdlam)
    exact (ht0.mem_add ht1).congr (by fin_cases j <;> (dsimp only [m1aR, m2aR, m5aR, m6aR]; split_ifs <;> push_cast <;> ring))
  | 1 =>
    dsimp only [c2vAsymJacIvlCore, c2vAsymJacCore]
    have ht1 := (hi13.mem_scale (2 * m2aQ * c2vDz12Q j)).mem_add
      ((((hz1.mem_sub hz2).mem_scale (2 * m2aQ)).mem_mul hd13).mem_mul hdr13)
    have ht2 := (hi15.mem_scale (m5aQ * c2vDz15Q j)).mem_add
      ((((hz1.mem_sub hz5).mem_scale m5aQ).mem_mul hd15).mem_mul hdr15)
    have ht3 := (hi16.mem_scale (m6aQ * c2vAsymDz16Q j)).mem_add
      ((((hz1.mem_sub hz6).mem_scale m6aQ).mem_mul hd16).mem_mul hdr16)
    have hlj : (if j = 1 then lamI else QIvl.const 0).Mem (if j = 1 then lam else 0) := by
      split_ifs; exact hlam; exact (QIvl.mem_const 0).congr (by push_cast; rfl)
    exact (((ht1.mem_add ht2).mem_add ht3).mem_sub (hdlam.mem_mul hz1)).mem_sub hlj |>.congr
      (by fin_cases j <;> (dsimp only [m1aR, m2aR, m5aR, m6aR]; split_ifs <;> push_cast <;> ring))
  | 2 =>
    dsimp only [c2vAsymJacIvlCore, c2vAsymJacCore]
    have ht1 := (hi13.mem_scale (2 * m1aQ * c2vDz21Q j)).mem_add
      ((((hz2.mem_sub hz1).mem_scale (2 * m1aQ)).mem_mul hd13).mem_mul hdr13)
    have ht2 := (hi35.mem_scale (m5aQ * c2vDz25Q j)).mem_add
      ((((hz2.mem_sub hz5).mem_scale m5aQ).mem_mul hd35).mem_mul hdr35)
    have ht3 := (hi36.mem_scale (m6aQ * c2vAsymDz26Q j)).mem_add
      ((((hz2.mem_sub hz6).mem_scale m6aQ).mem_mul hd36).mem_mul hdr36)
    have hlj : (if j = 2 then lamI else QIvl.const 0).Mem (if j = 2 then lam else 0) := by
      split_ifs; exact hlam; exact (QIvl.mem_const 0).congr (by push_cast; rfl)
    exact (((ht1.mem_add ht2).mem_add ht3).mem_sub (hdlam.mem_mul hz2)).mem_sub hlj |>.congr
      (by fin_cases j <;> (dsimp only [m1aR, m2aR, m5aR, m6aR]; split_ifs <;> push_cast <;> ring))
  | 3 =>
    dsimp only [c2vAsymJacIvlCore, c2vAsymJacCore]
    have ht1 := (hi15.mem_scale (2 * m1aQ * c2vDz51Q j)).mem_add
      ((((hz5.mem_sub hz1).mem_scale (2 * m1aQ)).mem_mul hd15).mem_mul hdr15)
    have ht2 := (hi35.mem_scale (2 * m2aQ * c2vDz52Q j)).mem_add
      ((((hz5.mem_sub hz2).mem_scale (2 * m2aQ)).mem_mul hd35).mem_mul hdr35)
    have ht3 := (hi56.mem_scale (m6aQ * c2vAsymDz56Q j)).mem_add
      ((((hz5.mem_sub hz6).mem_scale m6aQ).mem_mul hd56).mem_mul hdr56)
    have hlj : (if j = 3 then lamI else QIvl.const 0).Mem (if j = 3 then lam else 0) := by
      split_ifs; exact hlam; exact (QIvl.mem_const 0).congr (by push_cast; rfl)
    exact (((ht1.mem_add ht2).mem_add ht3).mem_sub (hdlam.mem_mul hz5)).mem_sub hlj |>.congr
      (by fin_cases j <;> (dsimp only [m1aR, m2aR, m5aR, m6aR]; split_ifs <;> push_cast <;> ring))

lemma c2vAsymJacIvl_sound {v : Fin 4 → ℝ} {yI z1I z2I z5I : QIvl} {ic : Fin 6 → QIvl}
    (hy_pos : 0 < yI.lo)
    (hy : yI.Mem (v 0)) (hz1 : z1I.Mem (v 1)) (hz2 : z2I.Mem (v 2)) (hz5 : z5I.Mem (v 3))
    (hr_pos : ∀ k : Fin 6, 0 < (c2vAsymDistIvls yI z1I z2I z5I k).lo)
    (hic_pos : ∀ k : Fin 6, 0 < (ic k).lo)
    (hic0 : (ic 0).Mem (invCube (1 + (v 0) ^ 2 + (v 1 - v 2) ^ 2)))
    (hic1 : (ic 1).Mem (invCube (1 + (v 1 - v 3) ^ 2)))
    (hic2 : (ic 2).Mem (invCube (1 + (v 1 - (-c1aR * v 1 - c2aR * v 2 - c5aR * v 3)) ^ 2)))
    (hic3 : (ic 3).Mem (invCube ((v 0) ^ 2 + (v 2 - v 3) ^ 2)))
    (hic4 : (ic 4).Mem (invCube ((v 0) ^ 2 + (v 2 - (-c1aR * v 1 - c2aR * v 2 - c5aR * v 3)) ^ 2)))
    (hic5 : (ic 5).Mem (invCube ((v 3 - (-c1aR * v 1 - c2aR * v 2 - c5aR * v 3)) ^ 2)))
    (i j : Fin 4) :
    (c2vAsymJacIvl yI z1I z2I z5I ic i j).Mem (c2vAsymJac v i j) := by
  have ⟨hr0, hr1, hr2, hr3, hr4, hr5⟩ := c2vAsymDistIvls_sound hy hz1 hz2 hz5
  have hz6 := c2vAsymZ6Ivl_sound hz1 hz2 hz5
  have hlam : ((((QIvl.const (m1aQ / 4)).add ((ic 0).scale (2 * m2aQ))).add ((ic 1).scale m5aQ)).add
      ((ic 2).scale m6aQ)).Mem
      (m1aR / 4 + 2 * m2aR * invCube (1 + (v 0) ^ 2 + (v 1 - v 2) ^ 2)
        + m5aR * invCube (1 + (v 1 - v 3) ^ 2)
        + m6aR * invCube (1 + (v 1 - (-c1aR * v 1 - c2aR * v 2 - c5aR * v 3)) ^ 2)) :=
    ((((QIvl.mem_const (m1aQ / 4)).mem_add (hic0.mem_scale (2 * m2aQ))).mem_add
      (hic1.mem_scale m5aQ)).mem_add (hic2.mem_scale m6aQ)).congr (by push_cast; ring)
  exact c2vAsymJacIvlCore_sound hy_pos hy hz1 hz2 hz5 hz6 hic0 hic1 hic2 hic3 hic4 hic5
    (QIvl.mem_dInvCube hr0 hic0 (hr_pos 0) (hic_pos 0))
    (QIvl.mem_dInvCube hr1 hic1 (hr_pos 1) (hic_pos 1))
    (QIvl.mem_dInvCube hr2 hic2 (hr_pos 2) (hic_pos 2))
    (QIvl.mem_dInvCube hr3 hic3 (hr_pos 3) (hic_pos 3))
    (QIvl.mem_dInvCube hr4 hic4 (hr_pos 4) (hic_pos 4))
    (QIvl.mem_dInvCube hr5 hic5 (hr_pos 5) (hic_pos 5))
    hlam i j

/-! ## Section 4: Master Certification Theorem `certify_c2vAsym_root` -/

def C2v50Cert.r0A (C : C2v50Cert) : Fin 6 → QIvl := c2vAsymDistIvls (C.x0I 0) (C.x0I 1) (C.x0I 2) (C.x0I 3)
def C2v50Cert.rBA (C : C2v50Cert) : Fin 6 → QIvl := c2vAsymDistIvls (C.bI 0) (C.bI 1) (C.bI 2) (C.bI 3)
def C2v50Cert.FI0A (C : C2v50Cert) (k : Fin 4) : QIvl := c2vAsymFIvl (C.x0I 0) (C.x0I 1) (C.x0I 2) (C.x0I 3) C.ic0 k
def C2v50Cert.JBA (C : C2v50Cert) (i j : Fin 4) : QIvl := c2vAsymJacIvl (C.bI 0) (C.bI 1) (C.bI 2) (C.bI 3) C.icB i j

def C2v50Cert.validAsym (C : C2v50Cert) : Prop :=
  0 < C.δ ∧
  0 < (C.bI 0).lo ∧
  (∀ k : Fin 6, 0 < (C.r0A k).lo ∧ 0 < (C.ic0 k).lo ∧ 0 < (C.ic0 k).hi ∧
      (C.ic0 k).lo ^ 2 * (C.r0A k).hi ^ 3 ≤ 1 ∧ 1 ≤ (C.ic0 k).hi ^ 2 * (C.r0A k).lo ^ 3) ∧
  (∀ k : Fin 6, 0 < (C.rBA k).lo ∧ 0 < (C.icB k).lo ∧ 0 < (C.icB k).hi ∧
      (C.icB k).lo ^ 2 * (C.rBA k).hi ^ 3 ≤ 1 ∧ 1 ≤ (C.icB k).hi ^ 2 * (C.rBA k).lo ^ 3) ∧
  (∀ i : Fin 4,
      ((((C.FI0A 0).scale (C.A i 0)).add ((C.FI0A 1).scale (C.A i 1))).add
        (((C.FI0A 2).scale (C.A i 2)).add ((C.FI0A 3).scale (C.A i 3)))).absMax ≤ C.δ / 2) ∧
  (∀ i : Fin 4,
      (∑ j : Fin 4,
        ((QIvl.const (if i = j then (1 : ℚ) else 0)).sub
          ((((C.JBA 0 j).scale (C.A i 0)).add ((C.JBA 1 j).scale (C.A i 1))).add
            (((C.JBA 2 j).scale (C.A i 2)).add ((C.JBA 3 j).scale (C.A i 3))))).absMax) ≤ 1 / 2) ∧
  (∀ i : Fin 4,
      (∑ j : Fin 4,
        |(if i = j then (1 : ℚ) else 0) - ∑ k : Fin 4, C.B0 i k * C.A k j|) ≤ 1 / 2)

instance (C : C2v50Cert) : Decidable C.validAsym := by
  unfold C2v50Cert.validAsym; infer_instance

lemma certAsym_cent_ok (C : C2v50Cert)
    (hδ : 0 < C.δ) (hyB_pos : 0 < (C.bI 0).lo)
    (hr0_all : ∀ k : Fin 6, 0 < (C.r0A k).lo ∧ 0 < (C.ic0 k).lo ∧ 0 < (C.ic0 k).hi ∧
      (C.ic0 k).lo ^ 2 * (C.r0A k).hi ^ 3 ≤ 1 ∧ 1 ≤ (C.ic0 k).hi ^ 2 * (C.r0A k).lo ^ 3)
    (hcent : ∀ i : Fin 4,
      ((((C.FI0A 0).scale (C.A i 0)).add ((C.FI0A 1).scale (C.A i 1))).add
        (((C.FI0A 2).scale (C.A i 2)).add ((C.FI0A 3).scale (C.A i 3)))).absMax ≤ C.δ / 2)
    {x0 : Fin 4 → ℝ} (hx0 : ∀ k : Fin 4, (C.x0I k).Mem (x0 k)) (i : Fin 4) :
    |∑ k : Fin 4, (C.A i k : ℝ) * c2vAsymF x0 k| ≤ (C.δ : ℝ) / 2 := by
  have ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ :=
    c2vAsymDistIvls_sound (v := x0) (hx0 0) (hx0 1) (hx0 2) (hx0 3)
  have hic0 := QIvl.mem_invCube hd0 (hr0_all 0).1 (hr0_all 0).2.1 (hr0_all 0).2.2.1 (hr0_all 0).2.2.2.1 (hr0_all 0).2.2.2.2
  have hic1 := QIvl.mem_invCube hd1 (hr0_all 1).1 (hr0_all 1).2.1 (hr0_all 1).2.2.1 (hr0_all 1).2.2.2.1 (hr0_all 1).2.2.2.2
  have hic2 := QIvl.mem_invCube hd2 (hr0_all 2).1 (hr0_all 2).2.1 (hr0_all 2).2.2.1 (hr0_all 2).2.2.2.1 (hr0_all 2).2.2.2.2
  have hic3 := QIvl.mem_invCube hd3 (hr0_all 3).1 (hr0_all 3).2.1 (hr0_all 3).2.2.1 (hr0_all 3).2.2.2.1 (hr0_all 3).2.2.2.2
  have hic4 := QIvl.mem_invCube hd4 (hr0_all 4).1 (hr0_all 4).2.1 (hr0_all 4).2.2.1 (hr0_all 4).2.2.2.1 (hr0_all 4).2.2.2.2
  have hic5 := QIvl.mem_invCube hd5 (hr0_all 5).1 (hr0_all 5).2.1 (hr0_all 5).2.2.1 (hr0_all 5).2.2.2.1 (hr0_all 5).2.2.2.2
  have hy0_pos : 0 < (C.x0I 0).lo := lt_trans hyB_pos (sub_lt_self (C.x0 0) hδ)
  have hF : ∀ k : Fin 4, (C.FI0A k).Mem (c2vAsymF x0 k) :=
    fun k => c2vAsymFIvl_sound (v := x0) hy0_pos (hx0 0) (hx0 1) (hx0 2) (hx0 3) hic0 hic1 hic2 hic3 hic4 hic5 k
  have hsum_mem := (((hF 0).mem_scale (C.A i 0)).mem_add ((hF 1).mem_scale (C.A i 1))).mem_add
    (((hF 2).mem_scale (C.A i 2)).mem_add ((hF 3).mem_scale (C.A i 3)))
  have hsum_eq : ∑ k : Fin 4, (C.A i k : ℝ) * c2vAsymF x0 k =
      ((C.A i 0 : ℝ) * c2vAsymF x0 0 + (C.A i 1 : ℝ) * c2vAsymF x0 1) +
      ((C.A i 2 : ℝ) * c2vAsymF x0 2 + (C.A i 3 : ℝ) * c2vAsymF x0 3) := by
    rw [Fin.sum_univ_four, add_assoc]
  rw [hsum_eq]
  have habs := QIvl.abs_le_absMax hsum_mem
  have h2 := Rat.cast_le (K := ℝ).mpr (hcent i)
  rw [Rat.cast_div, Rat.cast_ofNat] at h2
  exact le_trans habs h2

lemma certAsym_contr_ok (C : C2v50Cert)
    (hyB_pos : 0 < (C.bI 0).lo)
    (hrB_all : ∀ k : Fin 6, 0 < (C.rBA k).lo ∧ 0 < (C.icB k).lo ∧ 0 < (C.icB k).hi ∧
      (C.icB k).lo ^ 2 * (C.rBA k).hi ^ 3 ≤ 1 ∧ 1 ≤ (C.icB k).hi ^ 2 * (C.rBA k).lo ^ 3)
    (hcontr_q : ∀ i : Fin 4,
      (∑ j : Fin 4,
        ((QIvl.const (if i = j then (1 : ℚ) else 0)).sub
          ((((C.JBA 0 j).scale (C.A i 0)).add ((C.JBA 1 j).scale (C.A i 1))).add
            (((C.JBA 2 j).scale (C.A i 2)).add ((C.JBA 3 j).scale (C.A i 3))))).absMax) ≤ 1 / 2)
    {x : Fin 4 → ℝ} (hb : ∀ k : Fin 4, (C.bI k).Mem (x k)) (i : Fin 4) :
    ∑ j : Fin 4, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 4, (C.A i k : ℝ) * c2vAsymJac x k j| ≤ 1 / 2 := by
  have ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := c2vAsymDistIvls_sound (hb 0) (hb 1) (hb 2) (hb 3)
  have hic0 := QIvl.mem_invCube hd0 (hrB_all 0).1 (hrB_all 0).2.1 (hrB_all 0).2.2.1 (hrB_all 0).2.2.2.1 (hrB_all 0).2.2.2.2
  have hic1 := QIvl.mem_invCube hd1 (hrB_all 1).1 (hrB_all 1).2.1 (hrB_all 1).2.2.1 (hrB_all 1).2.2.2.1 (hrB_all 1).2.2.2.2
  have hic2 := QIvl.mem_invCube hd2 (hrB_all 2).1 (hrB_all 2).2.1 (hrB_all 2).2.2.1 (hrB_all 2).2.2.2.1 (hrB_all 2).2.2.2.2
  have hic3 := QIvl.mem_invCube hd3 (hrB_all 3).1 (hrB_all 3).2.1 (hrB_all 3).2.2.1 (hrB_all 3).2.2.2.1 (hrB_all 3).2.2.2.2
  have hic4 := QIvl.mem_invCube hd4 (hrB_all 4).1 (hrB_all 4).2.1 (hrB_all 4).2.2.1 (hrB_all 4).2.2.2.1 (hrB_all 4).2.2.2.2
  have hic5 := QIvl.mem_invCube hd5 (hrB_all 5).1 (hrB_all 5).2.1 (hrB_all 5).2.2.1 (hrB_all 5).2.2.2.1 (hrB_all 5).2.2.2.2
  have hJ : ∀ r c : Fin 4, (C.JBA r c).Mem (c2vAsymJac x r c) :=
    fun r c => c2vAsymJacIvl_sound hyB_pos (hb 0) (hb 1) (hb 2) (hb 3)
      (fun k => (hrB_all k).1) (fun k => (hrB_all k).2.1) hic0 hic1 hic2 hic3 hic4 hic5 r c
  have hterm : ∀ j : Fin 4,
      |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 4, (C.A i k : ℝ) * c2vAsymJac x k j| ≤
      ((((QIvl.const (if i = j then (1 : ℚ) else 0)).sub
        ((((C.JBA 0 j).scale (C.A i 0)).add ((C.JBA 1 j).scale (C.A i 1))).add
          (((C.JBA 2 j).scale (C.A i 2)).add ((C.JBA 3 j).scale (C.A i 3))))).absMax : ℚ) : ℝ) := by
    intro j
    have hsum := (((hJ 0 j).mem_scale (C.A i 0)).mem_add ((hJ 1 j).mem_scale (C.A i 1))).mem_add
      (((hJ 2 j).mem_scale (C.A i 2)).mem_add ((hJ 3 j).mem_scale (C.A i 3)))
    have hdel : (QIvl.const (if i = j then (1 : ℚ) else 0)).Mem (if i = j then (1 : ℝ) else 0) := by
      split_ifs
      · exact (QIvl.mem_const 1).congr (by push_cast; rfl)
      · exact (QIvl.mem_const 0).congr (by push_cast; rfl)
    have hdiff := hdel.mem_sub hsum
    have heq : (if i = j then (1 : ℝ) else 0) - ∑ k : Fin 4, (C.A i k : ℝ) * c2vAsymJac x k j =
        (if i = j then (1 : ℝ) else 0) -
        (((C.A i 0 : ℝ) * c2vAsymJac x 0 j + (C.A i 1 : ℝ) * c2vAsymJac x 1 j) +
         ((C.A i 2 : ℝ) * c2vAsymJac x 2 j + (C.A i 3 : ℝ) * c2vAsymJac x 3 j)) := by
      rw [Fin.sum_univ_four]; ring
    rw [heq]
    exact QIvl.abs_le_absMax hdiff
  have hqR := Rat.cast_le (K := ℝ).mpr (hcontr_q i)
  rw [Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hqR
  exact le_trans (Finset.sum_le_sum fun j _ => hterm j) hqR

theorem certify_c2vAsym_root (C : C2v50Cert) (h : C.validAsym) :
    ∃ cfg : C2vCentralConfig6 m1aR m2aR m5aR m6aR,
      |cfg.y - (C.x0 0 : ℝ)| ≤ (C.δ : ℝ) ∧
      |cfg.z1 - (C.x0 1 : ℝ)| ≤ (C.δ : ℝ) ∧
      |cfg.z2 - (C.x0 2 : ℝ)| ≤ (C.δ : ℝ) ∧
      |cfg.z5 - (C.x0 3 : ℝ)| ≤ (C.δ : ℝ) := by
  rcases h with ⟨hδ, hyB_pos, hr0_all, hrB_all, hcent, hcontr_q, hinv_q⟩
  let x0R : Fin 4 → ℝ := fun k => (C.x0 k : ℝ)
  let δR : ℝ := (C.δ : ℝ)
  have hδR : 0 < δR := Rat.cast_pos.mpr hδ
  have hbox_mem : ∀ x ∈ closedBox x0R δR, ∀ k : Fin 4, (C.bI k).Mem (x k) := by
    intro x hx k
    have hk := abs_le.mp (hx k)
    simp only [C2v50Cert.bI, QIvl.Mem, Rat.cast_sub, Rat.cast_add]
    exact ⟨by linarith only [hk.1], by linarith only [hk.2]⟩
  have hbox_y_pos : ∀ x ∈ closedBox x0R δR, 0 < x 0 := by
    intro x hx
    exact lt_of_lt_of_le (Rat.cast_pos.mpr hyB_pos) (hbox_mem x hx 0).1
  have hbox_56_ne : ∀ x ∈ closedBox x0R δR,
      x 3 - (-c1aR * x 1 - c2aR * x 2 - c5aR * x 3) ≠ 0 := by
    intro x hx
    have ⟨_, _, _, _, _, hr5⟩ := c2vAsymDistIvls_sound
      (hbox_mem x hx 0) (hbox_mem x hx 1) (hbox_mem x hx 2) (hbox_mem x hx 3)
    have hsq_pos : 0 < (x 3 - (-c1aR * x 1 - c2aR * x 2 - c5aR * x 3)) ^ 2 :=
      lt_of_lt_of_le (Rat.cast_pos.mpr (hrB_all 5).1) hr5.1
    intro heq
    rw [heq, zero_pow (by decide : 2 ≠ 0)] at hsq_pos
    exact lt_irrefl 0 hsq_pos
  have hres := banach_krawczyk_fin c2vAsymF c2vAsymJac x0R δR hδR
    (fun i j => (C.A i j : ℝ)) (fun i j => (C.B0 i j : ℝ))
    (fun x hx y hy i t ht =>
      let seg : Fin 4 → ℝ := fun j => x j + t * (y j - x j)
      let hpt : seg ∈ closedBox x0R δR := closedBox_convex_seg hx hy ht.1 ht.2
      c2vAsym_hasDerivAt_seg x y t (hbox_y_pos seg hpt) (hbox_56_ne seg hpt) i)
    (fun i => certAsym_cent_ok C hδ hyB_pos hr0_all hcent (fun k => QIvl.mem_const (C.x0 k)) i)
    (fun x hx i => certAsym_contr_ok C hyB_pos hrB_all hcontr_q (hbox_mem x hx) i)
    (fun i => cert_inv_ok C hinv_q i)
  rcases hres with ⟨xstar, hxstar_box, hxstar_zero⟩
  have hsep : xstar 3 ≠ z6Of m1aR m2aR m5aR m6aR (xstar 1) (xstar 2) (xstar 3) := by
    rw [z6Of_asym]; exact sub_ne_zero.mp (hbox_56_ne xstar hxstar_box)
  exact ⟨⟨xstar 0, xstar 1, xstar 2, xstar 3, hbox_y_pos xstar hxstar_box, hsep,
      congrFun hxstar_zero 0, congrFun hxstar_zero 1, congrFun hxstar_zero 2, congrFun hxstar_zero 3⟩,
    hxstar_box 0, hxstar_box 1, hxstar_box 2, hxstar_box 3⟩

/-! ## Section 5: Formal 3D Similarity (`AreSimilar6`) & Rational Cut-Witness Non-Similarity -/

/-- Squared Euclidean distance in `ℝ^3`. -/
def distSq (a b : Fin 3 → ℝ) : ℝ :=
  ∑ d : Fin 3, (a d - b d) ^ 2

/-- Two 6-body 3D configurations are similar modulo uniform scaling `s > 0`, arbitrary
orthogonal isometries `O(3)` / translations, and arbitrary body relabelings `σ ∈ S_6`
if their pairwise squared distances match up to `s` and `σ`. -/
def AreSimilar6 (p q : Fin 6 → Fin 3 → ℝ) : Prop :=
  ∃ (s : ℝ) (σ : Equiv.Perm (Fin 6)), 0 < s ∧
    ∀ i j : Fin 6, distSq (p (σ i)) (p (σ j)) = s * distSq (q i) (q j)

/-- Sum of all 36 ordered pairwise squared distances (`= 2 × sum of 15 unordered squared distances`). -/
noncomputable def totalDistSq6 (p : Fin 6 → Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6, distSq (p i) (p j)

lemma totalDistSq6_eq_of_similar {p q : Fin 6 → Fin 3 → ℝ} {s : ℝ} {σ : Equiv.Perm (Fin 6)}
    (h : ∀ i j : Fin 6, distSq (p (σ i)) (p (σ j)) = s * distSq (q i) (q j)) :
    totalDistSq6 p = s * totalDistSq6 q := by
  unfold totalDistSq6
  rw [Finset.mul_sum]
  trans (∑ i : Fin 6, ∑ j : Fin 6, distSq (p (σ i)) (p (σ j)))
  · rw [← Equiv.sum_comp σ (fun a => ∑ j : Fin 6, distSq (p a) (p j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Equiv.sum_comp σ (fun b => distSq (p (σ i)) (p b))).symm
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => h i j

/-- Cardinality of ordered pairs with `2 * distSq / totalDistSq6 < t` is strictly invariant
under `AreSimilar6` (arbitrary scaling, `O(3)` isometries, translations, and `S_6` relabelings). -/
lemma areSimilar6_card_lt_eq {p q : Fin 6 → Fin 3 → ℝ} (hsim : AreSimilar6 p q)
    (hq_pos : 0 < totalDistSq6 q) (t : ℝ) :
    ((Finset.univ : Finset (Fin 6 × Fin 6)).filter
        fun ij => 2 * distSq (p ij.1) (p ij.2) / totalDistSq6 p < t).card =
    ((Finset.univ : Finset (Fin 6 × Fin 6)).filter
        fun ij => 2 * distSq (q ij.1) (q ij.2) / totalDistSq6 q < t).card := by
  classical
  rcases hsim with ⟨s, σ, hs_pos, hdist⟩
  have htot : totalDistSq6 p = s * totalDistSq6 q := totalDistSq6_eq_of_similar hdist
  symm
  refine Finset.card_bij (fun ij _ => (σ ij.1, σ ij.2)) ?_ ?_ ?_
  · intro ij hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
    rw [hdist ij.1 ij.2, htot]
    have heq : 2 * (s * distSq (q ij.1) (q ij.2)) / (s * totalDistSq6 q) =
        2 * distSq (q ij.1) (q ij.2) / totalDistSq6 q := by
      have hs0 : s ≠ 0 := hs_pos.ne'
      have hq0 : totalDistSq6 q ≠ 0 := hq_pos.ne'
      field_simp [hs0, hq0]
    rwa [heq]
  · intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext (σ.injective hab.1) (σ.injective hab.2)
  · intro ab hab
    refine ⟨(σ.symm ab.1, σ.symm ab.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
    have hd := hdist (σ.symm ab.1) (σ.symm ab.2)
    simp only [Equiv.apply_symm_apply] at hd
    rw [hd, htot] at hab
    have heq : 2 * (s * distSq (q (σ.symm ab.1)) (q (σ.symm ab.2))) / (s * totalDistSq6 q) =
        2 * distSq (q (σ.symm ab.1)) (q (σ.symm ab.2)) / totalDistSq6 q := by
      have hs0 : s ≠ 0 := hs_pos.ne'
      have hq0 : totalDistSq6 q ≠ 0 := hq_pos.ne'
      field_simp [hs0, hq0]
    rwa [heq] at hab

/-- The 3D positions of an asymmetric $C_{2v}$ configuration. -/
noncomputable def asymPos6 (c : C2vCentralConfig6 m1aR m2aR m5aR m6aR) : Fin 6 → Fin 3 → ℝ :=
  pos6 c.y c.z1 c.z2 c.z5 (z6Of m1aR m2aR m5aR m6aR c.z1 c.z2 c.z5)

/-- Multiplicities of the 8 distinct squared-distance classes among the 15 unordered pairs. -/
def mult8 : Fin 8 → ℕ := ![1, 1, 4, 2, 2, 2, 2, 1]

/-- Normalized squared-distance intervals `d_k / S` (where `S = totalDistSq6 / 2`) for a box. -/
def normDistIvlsAsym (yI z1I z2I z5I : QIvl) : Fin 8 → QIvl :=
  let rI := c2vAsymDistIvls yI z1I z2I z5I
  let d : Fin 8 → QIvl := ![QIvl.const 4, yI.sq.scale 4, rI 0, rI 1, rI 2, rI 3, rI 4, rI 5]
  let S : QIvl :=
    (((d 0).add (d 1)).add ((d 2).scale 4)).add
      ((((d 3).scale 2).add ((d 4).scale 2)).add (((d 5).scale 2).add (((d 6).scale 2).add (d 7))))
  fun k => ⟨(d k).lo / S.hi, (d k).hi / S.lo⟩

def countMinLt (nd : Fin 8 → QIvl) (t : ℚ) : ℕ :=
  ∑ k : Fin 8, if (nd k).hi < t then mult8 k else 0

def countMaxLt (nd : Fin 8 → QIvl) (t : ℚ) : ℕ :=
  ∑ k : Fin 8, if (nd k).lo < t then mult8 k else 0

def pairSeparated (ndA ndB : Fin 8 → QIvl) (t : ℚ) : Bool :=
  decide (0 < t) &&
    (decide (countMaxLt ndB t < countMinLt ndA t) || decide (countMaxLt ndA t < countMinLt ndB t))

/-- Exact class index `0..7` of every off-diagonal pair `(i, j)` in `pos6`. -/
def pairClass : Fin 6 → Fin 6 → Option (Fin 8)
  | 0, 1 | 1, 0 => some 0
  | 2, 3 | 3, 2 => some 1
  | 0, 2 | 2, 0 | 0, 3 | 3, 0 | 1, 2 | 2, 1 | 1, 3 | 3, 1 => some 2
  | 0, 4 | 4, 0 | 1, 4 | 4, 1 => some 3
  | 0, 5 | 5, 0 | 1, 5 | 5, 1 => some 4
  | 2, 4 | 4, 2 | 3, 4 | 4, 3 => some 5
  | 2, 5 | 5, 2 | 3, 5 | 5, 3 => some 6
  | 4, 5 | 5, 4 => some 7
  | _, _ => none

private lemma pairClass_card_none :
    ((Finset.univ : Finset (Fin 6 × Fin 6)).filter fun ij => pairClass ij.1 ij.2 = none).card = 6 := by
  decide

private lemma pairClass_card_some (k : Fin 8) :
    ((Finset.univ : Finset (Fin 6 × Fin 6)).filter fun ij => pairClass ij.1 ij.2 = some k).card =
      2 * mult8 k := by
  fin_cases k <;> decide

private lemma distSq_pos6_eq (y z1 z2 z5 z6 : ℝ) (i j : Fin 6) :
    match pairClass i j with
    | none => distSq (pos6 y z1 z2 z5 z6 i) (pos6 y z1 z2 z5 z6 j) = 0
    | some 0 => distSq (pos6 y z1 z2 z5 z6 i) (pos6 y z1 z2 z5 z6 j) = 4
    | some 1 => distSq (pos6 y z1 z2 z5 z6 i) (pos6 y z1 z2 z5 z6 j) = 4 * y ^ 2
    | some 2 => distSq (pos6 y z1 z2 z5 z6 i) (pos6 y z1 z2 z5 z6 j) = 1 + y ^ 2 + (z1 - z2) ^ 2
    | some 3 => distSq (pos6 y z1 z2 z5 z6 i) (pos6 y z1 z2 z5 z6 j) = 1 + (z1 - z5) ^ 2
    | some 4 => distSq (pos6 y z1 z2 z5 z6 i) (pos6 y z1 z2 z5 z6 j) = 1 + (z1 - z6) ^ 2
    | some 5 => distSq (pos6 y z1 z2 z5 z6 i) (pos6 y z1 z2 z5 z6 j) = y ^ 2 + (z2 - z5) ^ 2
    | some 6 => distSq (pos6 y z1 z2 z5 z6 i) (pos6 y z1 z2 z5 z6 j) = y ^ 2 + (z2 - z6) ^ 2
    | some 7 => distSq (pos6 y z1 z2 z5 z6 i) (pos6 y z1 z2 z5 z6 j) = (z5 - z6) ^ 2 := by
  fin_cases i <;> fin_cases j <;> simp [pairClass, distSq, pos6, vec3, Fin.sum_univ_three] <;> ring

private lemma totalDistSq6_pos6 (y z1 z2 z5 z6 : ℝ) :
    totalDistSq6 (pos6 y z1 z2 z5 z6) =
      2 * (4 + 4 * y ^ 2 + 4 * (1 + y ^ 2 + (z1 - z2) ^ 2)
        + 2 * (1 + (z1 - z5) ^ 2) + 2 * (1 + (z1 - z6) ^ 2)
        + 2 * (y ^ 2 + (z2 - z5) ^ 2) + 2 * (y ^ 2 + (z2 - z6) ^ 2)
        + (z5 - z6) ^ 2) := by
  unfold totalDistSq6
  simp only [Fin.sum_univ_six, distSq, pos6, vec3, Fin.sum_univ_three]
  ring

private lemma pos6_total_pos (y z1 z2 z5 z6 : ℝ) :
    0 < totalDistSq6 (pos6 y z1 z2 z5 z6) := by
  rw [totalDistSq6_pos6]; positivity

lemma normDistIvlsAsym_card_bounds {c : C2vCentralConfig6 m1aR m2aR m5aR m6aR}
    {yI z1I z2I z5I : QIvl}
    (hy : yI.Mem c.y) (hz1 : z1I.Mem c.z1) (hz2 : z2I.Mem c.z2) (hz5 : z5I.Mem c.z5)
    {t : ℚ} (ht : 0 < t) :
    6 + 2 * countMinLt (normDistIvlsAsym yI z1I z2I z5I) t ≤
      ((Finset.univ : Finset (Fin 6 × Fin 6)).filter
        fun ij => 2 * distSq (asymPos6 c ij.1) (asymPos6 c ij.2) / totalDistSq6 (asymPos6 c) < (t : ℝ)).card ∧
    ((Finset.univ : Finset (Fin 6 × Fin 6)).filter
        fun ij => 2 * distSq (asymPos6 c ij.1) (asymPos6 c ij.2) / totalDistSq6 (asymPos6 c) < (t : ℝ)).card ≤
      6 + 2 * countMaxLt (normDistIvlsAsym yI z1I z2I z5I) t := by
  classical
  let z6 := -c1aR * c.z1 - c2aR * c.z2 - c5aR * c.z5
  have hz6_eq : z6Of m1aR m2aR m5aR m6aR c.z1 c.z2 c.z5 = z6 := z6Of_asym c.z1 c.z2 c.z5
  let dR : Fin 8 → ℝ :=
    ![4, 4 * c.y ^ 2, 1 + c.y ^ 2 + (c.z1 - c.z2) ^ 2, 1 + (c.z1 - c.z5) ^ 2,
      1 + (c.z1 - z6) ^ 2, c.y ^ 2 + (c.z2 - c.z5) ^ 2, c.y ^ 2 + (c.z2 - z6) ^ 2, (c.z5 - z6) ^ 2]
  let SR : ℝ :=
    4 + 4 * c.y ^ 2 + 4 * (1 + c.y ^ 2 + (c.z1 - c.z2) ^ 2)
      + 2 * (1 + (c.z1 - c.z5) ^ 2) + 2 * (1 + (c.z1 - z6) ^ 2)
      + 2 * (c.y ^ 2 + (c.z2 - c.z5) ^ 2) + 2 * (c.y ^ 2 + (c.z2 - z6) ^ 2)
      + (c.z5 - z6) ^ 2
  have hSR_pos : 0 < SR := by dsimp only [SR]; positivity
  have htot : totalDistSq6 (asymPos6 c) = 2 * SR := by
    unfold asymPos6; rw [hz6_eq]; exact totalDistSq6_pos6 c.y c.z1 c.z2 c.z5 z6
  have ⟨hr0, hr1, hr2, hr3, hr4, hr5⟩ :=
    c2vAsymDistIvls_sound (v := ![c.y, c.z1, c.z2, c.z5]) hy hz1 hz2 hz5
  have hd_mem : ∀ k : Fin 8,
      (![QIvl.const 4, yI.sq.scale 4, c2vAsymDistIvls yI z1I z2I z5I 0,
         c2vAsymDistIvls yI z1I z2I z5I 1, c2vAsymDistIvls yI z1I z2I z5I 2,
         c2vAsymDistIvls yI z1I z2I z5I 3, c2vAsymDistIvls yI z1I z2I z5I 4,
         c2vAsymDistIvls yI z1I z2I z5I 5] k).Mem (dR k) := by
    intro k; fin_cases k
    · exact (QIvl.mem_const 4).congr (by dsimp [dR]; push_cast; rfl)
    · exact (hy.mem_sq.mem_scale 4).congr (by dsimp [dR]; push_cast; ring)
    · exact hr0
    · exact hr1
    · exact hr2
    · exact hr3
    · exact hr4
    · exact hr5
  have hd_nonneg : ∀ k : Fin 8, 0 ≤ dR k := by
    intro k; fin_cases k <;> dsimp [dR] <;> positivity
  let dI : Fin 8 → QIvl :=
    ![QIvl.const 4, yI.sq.scale 4, c2vAsymDistIvls yI z1I z2I z5I 0,
      c2vAsymDistIvls yI z1I z2I z5I 1, c2vAsymDistIvls yI z1I z2I z5I 2,
      c2vAsymDistIvls yI z1I z2I z5I 3, c2vAsymDistIvls yI z1I z2I z5I 4,
      c2vAsymDistIvls yI z1I z2I z5I 5]
  let SI : QIvl :=
    (((dI 0).add (dI 1)).add ((dI 2).scale 4)).add
      ((((dI 3).scale 2).add ((dI 4).scale 2)).add (((dI 5).scale 2).add (((dI 6).scale 2).add (dI 7))))
  have hS_mem : SI.Mem SR := by
    have h := ((((hd_mem 0).mem_add (hd_mem 1)).mem_add ((hd_mem 2).mem_scale 4)).mem_add
      ((((hd_mem 3).mem_scale 2).mem_add ((hd_mem 4).mem_scale 2)).mem_add
        (((hd_mem 5).mem_scale 2).mem_add (((hd_mem 6).mem_scale 2).mem_add (hd_mem 7)))))
    exact h.congr (by dsimp [dR, SR]; push_cast; ring)
  have hSI_lo_pos : (0 : ℝ) < (SI.lo : ℝ) := by
    have h4 : (4 : ℝ) ≤ ((dI 0).lo : ℝ) := by simp [dI, QIvl.const]
    have hnonneg_lo : ∀ k : Fin 8, (0 : ℝ) ≤ ((dI k).lo : ℝ) := by
      intro k
      have hsq : ∀ I : QIvl, (0 : ℝ) ≤ (I.sq.lo : ℝ) := by
        intro I; unfold QIvl.sq; split_ifs with h1 h2
        · have : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast h1
          simp only [Rat.cast_mul]; positivity
        · have : (I.hi : ℝ) ≤ 0 := by exact_mod_cast h2
          simp only [Rat.cast_mul]; nlinarith
        · simp
      fin_cases k
      · simp [dI, QIvl.const]
      · dsimp [dI, QIvl.scale]
        simp only [Rat.cast_mul, Rat.cast_ofNat]
        exact mul_nonneg (by norm_num) (hsq yI)
      · dsimp [dI, c2vAsymDistIvls, QIvl.add, QIvl.const]
        simp only [Rat.cast_add, Rat.cast_one]
        linarith [hsq yI, hsq (z1I.sub z2I)]
      · dsimp [dI, c2vAsymDistIvls, QIvl.add, QIvl.const]
        simp only [Rat.cast_add, Rat.cast_one]
        linarith [hsq (z1I.sub z5I)]
      · dsimp [dI, c2vAsymDistIvls, QIvl.add, QIvl.const]
        simp only [Rat.cast_add, Rat.cast_one]
        linarith [hsq (z1I.sub (c2vAsymZ6Ivl z1I z2I z5I))]
      · dsimp [dI, c2vAsymDistIvls, QIvl.add]
        simp only [Rat.cast_add]
        linarith [hsq yI, hsq (z2I.sub z5I)]
      · dsimp [dI, c2vAsymDistIvls, QIvl.add]
        simp only [Rat.cast_add]
        linarith [hsq yI, hsq (z2I.sub (c2vAsymZ6Ivl z1I z2I z5I))]
      · dsimp [dI, c2vAsymDistIvls]
        exact hsq (z5I.sub (c2vAsymZ6Ivl z1I z2I z5I))
    dsimp [SI, QIvl.add, QIvl.scale]
    simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
    linarith [h4, hnonneg_lo 1, hnonneg_lo 2, hnonneg_lo 3, hnonneg_lo 4, hnonneg_lo 5, hnonneg_lo 6, hnonneg_lo 7]
  have hSI_hi_pos : (0 : ℝ) < (SI.hi : ℝ) := lt_of_lt_of_le hSR_pos hS_mem.2
  have hnd_mem : ∀ k : Fin 8, (normDistIvlsAsym yI z1I z2I z5I k).Mem (dR k / SR) := by
    intro k
    have hdk := hd_mem k
    have hlo_nonneg : (0 : ℝ) ≤ ((dI k).lo : ℝ) ∨ ((dI k).lo : ℝ) ≤ 0 := le_total _ _
    dsimp only [normDistIvlsAsym, QIvl.Mem]
    simp only [Rat.cast_div]
    constructor
    · rw [div_le_div_iff₀ hSI_hi_pos hSR_pos]
      have h1 : ((dI k).lo : ℝ) * SR ≤ dR k * SR := mul_le_mul_of_nonneg_right hdk.1 hSR_pos.le
      have h2 : dR k * SR ≤ dR k * (SI.hi : ℝ) := mul_le_mul_of_nonneg_left hS_mem.2 (hd_nonneg k)
      exact le_trans h1 h2
    · rw [div_le_div_iff₀ hSR_pos hSI_lo_pos]
      have h1 : dR k * (SI.lo : ℝ) ≤ dR k * SR := mul_le_mul_of_nonneg_left hS_mem.1 (hd_nonneg k)
      have h2 : dR k * SR ≤ ((dI k).hi : ℝ) * SR := mul_le_mul_of_nonneg_right hdk.2 hSR_pos.le
      exact le_trans h1 h2
  -- Partition `Finset.univ` on `Fin 6 × Fin 6` by `pairClass`
  let P : Fin 6 × Fin 6 → Prop := fun ij =>
    2 * distSq (asymPos6 c ij.1) (asymPos6 c ij.2) / totalDistSq6 (asymPos6 c) < (t : ℝ)
  have hpart : (Finset.univ.filter P).card =
      ((Finset.univ.filter fun ij : Fin 6 × Fin 6 => pairClass ij.1 ij.2 = none).filter P).card +
      ∑ k : Fin 8, ((Finset.univ.filter fun ij : Fin 6 × Fin 6 => pairClass ij.1 ij.2 = some k).filter P).card := by
    have h1 : (Finset.univ.filter P).card =
        ∑ o : Option (Fin 8), ((Finset.univ.filter P).filter fun ij => pairClass ij.1 ij.2 = o).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ij; simp
      · intro o1 _ o2 _ hne; exact Finset.disjoint_left.mpr fun ij h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [h1, Fintype.sum_option]
    congr 1
    · congr 1; ext ij; simp [and_comm]
    · refine Finset.sum_congr rfl fun k _ => ?_; congr 1; ext ij; simp [and_comm]
  have hnone : ((Finset.univ.filter fun ij : Fin 6 × Fin 6 => pairClass ij.1 ij.2 = none).filter P).card = 6 := by
    rw [Finset.filter_true_of_mem, pairClass_card_none]
    intro ij hij
    have hcls := (Finset.mem_filter.mp hij).2
    have hds := distSq_pos6_eq c.y c.z1 c.z2 c.z5 z6 ij.1 ij.2
    rw [hcls] at hds
    dsimp only [P, asymPos6]
    rw [hz6_eq, hds]
    have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    simpa using htR
  have hsome_val : ∀ (k : Fin 8) (ij : Fin 6 × Fin 6), pairClass ij.1 ij.2 = some k →
      2 * distSq (asymPos6 c ij.1) (asymPos6 c ij.2) / totalDistSq6 (asymPos6 c) = dR k / SR := by
    intro k ij hcls
    have hds := distSq_pos6_eq c.y c.z1 c.z2 c.z5 z6 ij.1 ij.2
    rw [hcls] at hds
    rw [htot]
    have hnum : distSq (asymPos6 c ij.1) (asymPos6 c ij.2) = dR k := by
      unfold asymPos6; rw [hz6_eq]
      fin_cases k <;> exact hds
    rw [hnum]
    have hS0 : SR ≠ 0 := hSR_pos.ne'
    field_simp [hS0]
  rw [hpart, hnone]
  constructor
  · have hle : 2 * countMinLt (normDistIvlsAsym yI z1I z2I z5I) t ≤
        ∑ k : Fin 8, ((Finset.univ.filter fun ij : Fin 6 × Fin 6 => pairClass ij.1 ij.2 = some k).filter P).card := by
      unfold countMinLt
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      split_ifs with hlt
      · have hltR : ((normDistIvlsAsym yI z1I z2I z5I k).hi : ℝ) < (t : ℝ) := by exact_mod_cast hlt
        have htrue : dR k / SR < (t : ℝ) := lt_of_le_of_lt (hnd_mem k).2 hltR
        rw [Finset.filter_true_of_mem, pairClass_card_some]
        intro ij hij; dsimp only [P]; rw [hsome_val k ij (Finset.mem_filter.mp hij).2]; exact htrue
      · simp
    omega
  · have hge : ∑ k : Fin 8, ((Finset.univ.filter fun ij : Fin 6 × Fin 6 => pairClass ij.1 ij.2 = some k).filter P).card ≤
        2 * countMaxLt (normDistIvlsAsym yI z1I z2I z5I) t := by
      unfold countMaxLt
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      split_ifs with hlt
      · calc ((Finset.univ.filter fun ij : Fin 6 × Fin 6 => pairClass ij.1 ij.2 = some k).filter P).card
            ≤ (Finset.univ.filter fun ij : Fin 6 × Fin 6 => pairClass ij.1 ij.2 = some k).card :=
              Finset.card_filter_le _ _
          _ = 2 * mult8 k := pairClass_card_some k
      · have hgeR : (t : ℝ) ≤ ((normDistIvlsAsym yI z1I z2I z5I k).lo : ℝ) := by
          have : t ≤ (normDistIvlsAsym yI z1I z2I z5I k).lo := le_of_not_gt hlt
          exact_mod_cast this
        have hfalse : ¬ (dR k / SR < (t : ℝ)) := not_lt.mpr (le_trans hgeR (hnd_mem k).1)
        rw [Finset.filter_false_of_mem]
        · simp
        · intro ij hij; dsimp only [P]; rw [hsome_val k ij (Finset.mem_filter.mp hij).2]; exact hfalse
    omega

/-- **Master Non-Similarity Theorem:** Any rational cut witness `t` accepted by `pairSeparated`
formally proves `¬ AreSimilar6 (asymPos6 cA) (asymPos6 cB)` (non-congruence and non-similarity
modulo ALL uniform scalings, `O(3)` rotations/reflections, translations, and `S_6` relabelings!). -/
theorem not_areSimilar6_of_cut
    {cA cB : C2vCentralConfig6 m1aR m2aR m5aR m6aR}
    {yIA z1IA z2IA z5IA yIB z1IB z2IB z5IB : QIvl}
    (hyA : yIA.Mem cA.y) (hz1A : z1IA.Mem cA.z1) (hz2A : z2IA.Mem cA.z2) (hz5A : z5IA.Mem cA.z5)
    (hyB : yIB.Mem cB.y) (hz1B : z1IB.Mem cB.z1) (hz2B : z2IB.Mem cB.z2) (hz5B : z5IB.Mem cB.z5)
    {t : ℚ}
    (hsep : pairSeparated (normDistIvlsAsym yIA z1IA z2IA z5IA)
              (normDistIvlsAsym yIB z1IB z2IB z5IB) t = true) :
    ¬ AreSimilar6 (asymPos6 cA) (asymPos6 cB) := by
  unfold pairSeparated at hsep
  rcases Bool.and_eq_true_iff.mp hsep with ⟨ht_b, hcmp_b⟩
  have ht : 0 < t := of_decide_eq_true ht_b
  have ⟨hA_lo, hA_hi⟩ := normDistIvlsAsym_card_bounds hyA hz1A hz2A hz5A ht
  have ⟨hB_lo, hB_hi⟩ := normDistIvlsAsym_card_bounds hyB hz1B hz2B hz5B ht
  intro hsim
  have hB_pos : 0 < totalDistSq6 (asymPos6 cB) := pos6_total_pos _ _ _ _ _
  have heq := areSimilar6_card_lt_eq hsim hB_pos (t : ℝ)
  rcases Bool.or_eq_true_iff.mp hcmp_b with h1 | h2
  · have hlt := of_decide_eq_true h1; omega
  · have hlt := of_decide_eq_true h2; omega

end Spatial6C2v
