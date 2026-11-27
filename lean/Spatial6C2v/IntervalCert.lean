import Spatial6C2v.BanachEngine

/-!
# Sound Rational Interval Arithmetic (`QIvl`) & 4D $C_{2v}$ Jacobian Certification Engine

Provides:
1. `QIvl`: rational intervals `[lo, hi]` with sound operations (`const`, `add`, `sub`, `neg`,
   `mul`, `sq`, `invSq_pos`, `invCube`, `dInvCube`, `absLe`) requiring zero `native_decide`.
2. Exact analytical 4×4 Jacobian `c2v50Jac` for `(m1, m2, m5, m6) = (1, 1, 1/50, 1/50)` and
   its 1D directional derivative theorem `c2v50_hasDerivAt_seg`.
3. `certify_c2v50_root`: single reusable theorem turning a finite rational certificate
   (`checkC2v50Cert`) into an exact `C2vCentralConfig6 1 1 (1/50) (1/50)` inside `closedBox x0 δ`.
-/

open scoped BigOperators
open Set

namespace Spatial6C2v

/-! ## Section 1: Sound Rational Interval Arithmetic (`QIvl`) -/

/-- A closed rational interval `[lo, hi]`. -/
structure QIvl where
  lo : ℚ
  hi : ℚ

/-- Membership of a real number `x : ℝ` in a rational interval `I : QIvl`. -/
def QIvl.Mem (x : ℝ) (I : QIvl) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

def QIvl.const (q : ℚ) : QIvl := ⟨q, q⟩
def QIvl.add (a b : QIvl) : QIvl := ⟨a.lo + b.lo, a.hi + b.hi⟩
def QIvl.sub (a b : QIvl) : QIvl := ⟨a.lo - b.hi, a.hi - b.lo⟩
def QIvl.neg (a : QIvl) : QIvl := ⟨-a.hi, -a.lo⟩

def QIvl.mul (a b : QIvl) : QIvl :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4)⟩

def QIvl.scale (c : ℚ) (a : QIvl) : QIvl :=
  if 0 ≤ c then ⟨c * a.lo, c * a.hi⟩ else ⟨c * a.hi, c * a.lo⟩

def QIvl.sq (a : QIvl) : QIvl :=
  let lo' := if 0 ≤ a.lo then a.lo * a.lo else if a.hi ≤ 0 then a.hi * a.hi else 0
  ⟨lo', max (a.lo * a.lo) (a.hi * a.hi)⟩

/-- Sound enclosure for `1 / (4 * y^2)` when `0 < a.lo`. -/
def QIvl.quarterInvSq (a : QIvl) : QIvl :=
  ⟨1 / (4 * a.hi * a.hi), 1 / (4 * a.lo * a.lo)⟩

/-- Sound enclosure for `-1 / (2 * y^3)` when `0 < a.lo`. -/
def QIvl.negHalfInvCube (a : QIvl) : QIvl :=
  ⟨-1 / (2 * a.lo * a.lo * a.lo), -1 / (2 * a.hi * a.hi * a.hi)⟩

/-- Sound enclosure for `dInvCube r2 = -(3/2) * invCube r2 / r2` from `rI` and `icI`. -/
def QIvl.dInvCubeOf (rI icI : QIvl) : QIvl :=
  ⟨-(3 / 2) * icI.hi / rI.lo, -(3 / 2) * icI.lo / rI.hi⟩

/-- Upper bound on `|x|` for `x ∈ I`. -/
def QIvl.absMax (I : QIvl) : ℚ :=
  max (-I.lo) I.hi

lemma QIvl.mem_const (q : ℚ) : QIvl.Mem (q : ℝ) (QIvl.const q) :=
  ⟨le_rfl, le_rfl⟩

lemma QIvl.Mem.congr {x y : ℝ} {I : QIvl} (hx : I.Mem x) (heq : x = y) : I.Mem y :=
  heq ▸ hx

lemma QIvl.Mem.mem_add {x y : ℝ} {a b : QIvl} (hx : a.Mem x) (hy : b.Mem y) :
    (a.add b).Mem (x + y) := by
  simp only [QIvl.Mem, QIvl.add, Rat.cast_add]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma QIvl.Mem.mem_sub {x y : ℝ} {a b : QIvl} (hx : a.Mem x) (hy : b.Mem y) :
    (a.sub b).Mem (x - y) := by
  simp only [QIvl.Mem, QIvl.sub, Rat.cast_sub]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma QIvl.Mem.mem_neg {x : ℝ} {a : QIvl} (hx : a.Mem x) :
    a.neg.Mem (-x) := by
  simp only [QIvl.Mem, QIvl.neg, Rat.cast_neg]; constructor <;> linarith [hx.1, hx.2]

lemma QIvl.Mem.mem_scale {x : ℝ} {a : QIvl} (hx : a.Mem x) (c : ℚ) :
    (a.scale c).Mem ((c : ℝ) * x) := by
  unfold QIvl.scale QIvl.Mem
  split_ifs with hc
  · have hcR : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    simp only [Rat.cast_mul]; constructor <;> nlinarith [hx.1, hx.2]
  · have hcR : (c : ℝ) ≤ 0 := by
      have : c ≤ 0 := le_of_not_ge hc
      exact_mod_cast this
    simp only [Rat.cast_mul]; constructor <;> nlinarith [hx.1, hx.2]

lemma QIvl.Mem.mem_mul {x y : ℝ} {a b : QIvl} (hx : a.Mem x) (hy : b.Mem y) :
    (a.mul b).Mem (x * y) := by
  unfold QIvl.mul QIvl.Mem
  simp only [Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  have hx1 := hx.1; have hx2 := hx.2; have hy1 := hy.1; have hy2 := hy.2
  -- `x * y` is a convex combination of the 4 corner products!
  have h1 : 0 ≤ (x - (a.lo : ℝ)) * (y - (b.lo : ℝ)) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (x - (a.lo : ℝ)) * ((b.hi : ℝ) - y) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ ((a.hi : ℝ) - x) * (y - (b.lo : ℝ)) := mul_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ ((a.hi : ℝ) - x) * ((b.hi : ℝ) - y) := mul_nonneg (by linarith) (by linarith)
  constructor
  · by_cases hy0 : 0 ≤ y
    · have hlo : (a.lo : ℝ) * y ≤ x * y := mul_le_mul_of_nonneg_right hx1 hy0
      by_cases ha0 : 0 ≤ (a.lo : ℝ)
      · have hll : (a.lo : ℝ) * (b.lo : ℝ) ≤ (a.lo : ℝ) * y := mul_le_mul_of_nonneg_left hy1 ha0
        exact le_trans (min_le_of_left_le (min_le_left _ _)) (le_trans hll hlo)
      · have hlh : (a.lo : ℝ) * (b.hi : ℝ) ≤ (a.lo : ℝ) * y := mul_le_mul_of_nonpos_left hy2 (le_of_not_ge ha0)
        exact le_trans (min_le_of_left_le (min_le_right _ _)) (le_trans hlh hlo)
    · have hlo : (a.hi : ℝ) * y ≤ x * y := mul_le_mul_of_nonpos_right hx2 (le_of_not_ge hy0)
      by_cases ha0 : 0 ≤ (a.hi : ℝ)
      · have hhl : (a.hi : ℝ) * (b.lo : ℝ) ≤ (a.hi : ℝ) * y := mul_le_mul_of_nonneg_left hy1 ha0
        exact le_trans (min_le_of_right_le (min_le_left _ _)) (le_trans hhl hlo)
      · have hhh : (a.hi : ℝ) * (b.hi : ℝ) ≤ (a.hi : ℝ) * y := mul_le_mul_of_nonpos_left hy2 (le_of_not_ge ha0)
        exact le_trans (min_le_of_right_le (min_le_right _ _)) (le_trans hhh hlo)
  · by_cases hy0 : 0 ≤ y
    · have hhi : x * y ≤ (a.hi : ℝ) * y := mul_le_mul_of_nonneg_right hx2 hy0
      by_cases ha0 : 0 ≤ (a.hi : ℝ)
      · have hhh : (a.hi : ℝ) * y ≤ (a.hi : ℝ) * (b.hi : ℝ) := mul_le_mul_of_nonneg_left hy2 ha0
        exact le_trans (le_trans hhi hhh) (le_max_of_le_right (le_max_right _ _))
      · have hhl : (a.hi : ℝ) * y ≤ (a.hi : ℝ) * (b.lo : ℝ) := mul_le_mul_of_nonpos_left hy1 (le_of_not_ge ha0)
        exact le_trans (le_trans hhi hhl) (le_max_of_le_right (le_max_left _ _))
    · have hhi : x * y ≤ (a.lo : ℝ) * y := mul_le_mul_of_nonpos_right hx1 (le_of_not_ge hy0)
      by_cases ha0 : 0 ≤ (a.lo : ℝ)
      · have hlh : (a.lo : ℝ) * y ≤ (a.lo : ℝ) * (b.hi : ℝ) := mul_le_mul_of_nonneg_left hy2 ha0
        exact le_trans (le_trans hhi hlh) (le_max_of_le_left (le_max_right _ _))
      · have hll : (a.lo : ℝ) * y ≤ (a.lo : ℝ) * (b.lo : ℝ) := mul_le_mul_of_nonpos_left hy1 (le_of_not_ge ha0)
        exact le_trans (le_trans hhi hll) (le_max_of_le_left (le_max_left _ _))

lemma QIvl.Mem.mem_sq {x : ℝ} {a : QIvl} (hx : a.Mem x) :
    a.sq.Mem (x ^ 2) := by
  unfold QIvl.sq QIvl.Mem
  have hx1 := hx.1; have hx2 := hx.2
  constructor
  · split_ifs with h1 h2
    · have h1R : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast h1
      simp only [Rat.cast_mul]; nlinarith
    · have h2R : (a.hi : ℝ) ≤ 0 := by exact_mod_cast h2
      simp only [Rat.cast_mul]; nlinarith
    · simp only [Rat.cast_zero]; exact sq_nonneg x
  · simp only [Rat.cast_max, Rat.cast_mul]
    by_cases hx0 : 0 ≤ x
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)

lemma QIvl.Mem.mem_quarterInvSq {y : ℝ} {a : QIvl} (hy : a.Mem y) (hpos : 0 < a.lo) :
    a.quarterInvSq.Mem (1 / (4 * y ^ 2)) := by
  have hloR : (0 : ℝ) < (a.lo : ℝ) := by exact_mod_cast hpos
  have hy_pos : 0 < y := lt_of_lt_of_le hloR hy.1
  have hhi_pos : (0 : ℝ) < (a.hi : ℝ) := lt_of_lt_of_le hy_pos hy.2
  unfold QIvl.quarterInvSq QIvl.Mem
  simp only [Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hy.2]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hy.1]

lemma QIvl.Mem.mem_negHalfInvCube {y : ℝ} {a : QIvl} (hy : a.Mem y) (hpos : 0 < a.lo) :
    a.negHalfInvCube.Mem (-(1 / (2 * y ^ 3))) := by
  have hloR : (0 : ℝ) < (a.lo : ℝ) := by exact_mod_cast hpos
  have hy_pos : 0 < y := lt_of_lt_of_le hloR hy.1
  have hhi_pos : (0 : ℝ) < (a.hi : ℝ) := lt_of_lt_of_le hy_pos hy.2
  unfold QIvl.negHalfInvCube QIvl.Mem
  simp only [Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat]
  have h1 : (a.lo : ℝ) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hloR.le hy.1 3
  have h2 : y ^ 3 ≤ (a.hi : ℝ) ^ 3 := pow_le_pow_left₀ hy_pos.le hy.2 3
  constructor
  · rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    have hcub : (a.lo : ℝ) * (a.lo : ℝ) * (a.lo : ℝ) = (a.lo : ℝ) ^ 3 := by ring
    linarith
  · rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    have hcub : (a.hi : ℝ) * (a.hi : ℝ) * (a.hi : ℝ) = (a.hi : ℝ) ^ 3 := by ring
    linarith

lemma QIvl.mem_invCube {r2 : ℝ} {rI icI : QIvl} (hr : rI.Mem r2)
    (hr_pos : 0 < rI.lo) (hic_pos : 0 < icI.lo) (hic_hi_pos : 0 < icI.hi)
    (hlo : icI.lo ^ 2 * rI.hi ^ 3 ≤ 1) (hhi : 1 ≤ icI.hi ^ 2 * rI.lo ^ 3) :
    icI.Mem (invCube r2) := by
  have hr_loR : (0 : ℝ) < (rI.lo : ℝ) := by exact_mod_cast hr_pos
  have hr2_pos : 0 < r2 := lt_of_lt_of_le hr_loR hr.1
  have hic_loR : (0 : ℝ) < (icI.lo : ℝ) := by exact_mod_cast hic_pos
  have hic_hiR : (0 : ℝ) < (icI.hi : ℝ) := by exact_mod_cast hic_hi_pos
  have hloR : (icI.lo : ℝ) ^ 2 * (rI.hi : ℝ) ^ 3 ≤ 1 := by exact_mod_cast hlo
  have hhiR : 1 ≤ (icI.hi : ℝ) ^ 2 * (rI.lo : ℝ) ^ 3 := by exact_mod_cast hhi
  exact ⟨invCube_lower hr2_pos hr.2 hic_loR hloR, invCube_upper hr_loR hr.1 hic_hiR hhiR⟩

lemma QIvl.mem_dInvCube {r2 : ℝ} {rI icI : QIvl} (hr : rI.Mem r2) (hic : icI.Mem (invCube r2))
    (hr_pos : 0 < rI.lo) (hic_pos : 0 < icI.lo) :
    (QIvl.dInvCubeOf rI icI).Mem (dInvCube r2) := by
  have hr_loR : (0 : ℝ) < (rI.lo : ℝ) := by exact_mod_cast hr_pos
  have hic_loR : (0 : ℝ) < (icI.lo : ℝ) := by exact_mod_cast hic_pos
  have hb := dInvCube_bounds hr_loR hr.1 hr.2 hic_loR hic.1 hic.2
  unfold QIvl.dInvCubeOf QIvl.Mem
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_neg, Rat.cast_ofNat]
  simpa [neg_div] using hb

lemma QIvl.abs_le_absMax {x : ℝ} {I : QIvl} (hx : I.Mem x) :
    |x| ≤ (I.absMax : ℝ) := by
  unfold QIvl.absMax
  simp only [Rat.cast_max, Rat.cast_neg]
  rw [abs_le]
  constructor
  · have : -((I.lo : ℝ)) ≤ max (-(I.lo : ℝ)) (I.hi : ℝ) := le_max_left _ _
    linarith [hx.1]
  · exact le_trans hx.2 (le_max_right _ _)

/-! ## Section 2: 4D Map & Exact Analytical Jacobian at `(m1, m2, m5, m6) = (1, 1, 1/50, 1/50)` -/

/-- Mass parameter `m = 1/50` for the 31-root regime. -/
abbrev m50Q : ℚ := 1 / 50
noncomputable abbrev m50R : ℝ := (1 / 50 : ℝ)

/-- The 4D $C_{2v}$ residual vector `c2v50F : (Fin 4 → ℝ) → (Fin 4 → ℝ)` at `(1, 1, 1/50, 1/50)`. -/
noncomputable def c2v50F (v : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => c2vF0 1 1 m50R m50R (v 0) (v 1) (v 2) (v 3)
  | 1 => c2vF1 1 1 m50R m50R (v 0) (v 1) (v 2) (v 3)
  | 2 => c2vF2 1 1 m50R m50R (v 0) (v 1) (v 2) (v 3)
  | 3 => c2vF3 1 1 m50R m50R (v 0) (v 1) (v 2) (v 3)

lemma z6Of_50 (z1 z2 z5 : ℝ) :
    z6Of 1 1 m50R m50R z1 z2 z5 = -100 * z1 - 100 * z2 - z5 := by
  unfold z6Of m50R; ring

/-- Core 4×4 analytical Jacobian on atomic scalar inputs (avoids zeta-expansion blowup). -/
noncomputable def c2v50JacCore
    (y z1 z2 z5 z6 i13 i15 i16 i35 i36 i56 d13 d15 d16 d35 d36 d56 lam : ℝ)
    (i j : Fin 4) : ℝ :=
  let dr13 : ℝ := match j with | 0 => 2 * y | 1 => 2 * (z1 - z2) | 2 => -2 * (z1 - z2) | 3 => 0
  let dr15 : ℝ := match j with | 0 => 0 | 1 => 2 * (z1 - z5) | 2 => 0 | 3 => -2 * (z1 - z5)
  let dz16 : ℝ := match j with | 0 => 0 | 1 => 101 | 2 => 100 | 3 => 1
  let dr16 : ℝ := 2 * (z1 - z6) * dz16
  let dr35 : ℝ := match j with | 0 => 2 * y | 1 => 0 | 2 => 2 * (z2 - z5) | 3 => -2 * (z2 - z5)
  let dz26 : ℝ := match j with | 0 => 0 | 1 => 100 | 2 => 101 | 3 => 1
  let dr36 : ℝ := (if j = 0 then 2 * y else 0) + 2 * (z2 - z6) * dz26
  let dz56 : ℝ := match j with | 0 => 0 | 1 => 100 | 2 => 100 | 3 => 2
  let dr56 : ℝ := 2 * (z5 - z6) * dz56
  let dlam : ℝ := 2 * d13 * dr13 + m50R * d15 * dr15 + m50R * d16 * dr16
  match i with
  | 0 =>
    (if j = 0 then -(1 / (2 * y ^ 3)) + 2 * i13 + m50R * i35 + m50R * i36 - lam else 0)
      + y * (2 * d13 * dr13 + m50R * d35 * dr35 + m50R * d36 * dr36 - dlam)
  | 1 =>
    let dz12 : ℝ := match j with | 1 => 1 | 2 => -1 | _ => 0
    let dz15 : ℝ := match j with | 1 => 1 | 3 => -1 | _ => 0
    2 * dz12 * i13 + 2 * (z1 - z2) * d13 * dr13
      + m50R * dz15 * i15 + m50R * (z1 - z5) * d15 * dr15
      + m50R * dz16 * i16 + m50R * (z1 - z6) * d16 * dr16
      - dlam * z1 - (if j = 1 then lam else 0)
  | 2 =>
    let dz21 : ℝ := match j with | 1 => -1 | 2 => 1 | _ => 0
    let dz25 : ℝ := match j with | 2 => 1 | 3 => -1 | _ => 0
    2 * dz21 * i13 + 2 * (z2 - z1) * d13 * dr13
      + m50R * dz25 * i35 + m50R * (z2 - z5) * d35 * dr35
      + m50R * dz26 * i36 + m50R * (z2 - z6) * d36 * dr36
      - dlam * z2 - (if j = 2 then lam else 0)
  | 3 =>
    let dz51 : ℝ := match j with | 1 => -1 | 3 => 1 | _ => 0
    let dz52 : ℝ := match j with | 2 => -1 | 3 => 1 | _ => 0
    2 * dz51 * i15 + 2 * (z5 - z1) * d15 * dr15
      + 2 * dz52 * i35 + 2 * (z5 - z2) * d35 * dr35
      + m50R * dz56 * i56 + m50R * (z5 - z6) * d56 * dr56
      - dlam * z5 - (if j = 3 then lam else 0)

/-- Exact 4×4 analytical Jacobian `c2v50Jac v i j = ∂(c2v50F v i)/∂(v j)` at `(1, 1, 1/50, 1/50)`. -/
noncomputable def c2v50Jac (v : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  let y := v 0; let z1 := v 1; let z2 := v 2; let z5 := v 3
  let z6 := -100 * z1 - 100 * z2 - z5
  let r13 := 1 + y ^ 2 + (z1 - z2) ^ 2
  let r15 := 1 + (z1 - z5) ^ 2
  let r16 := 1 + (z1 - z6) ^ 2
  let r35 := y ^ 2 + (z2 - z5) ^ 2
  let r36 := y ^ 2 + (z2 - z6) ^ 2
  let r56 := (z5 - z6) ^ 2
  c2v50JacCore y z1 z2 z5 z6
    (invCube r13) (invCube r15) (invCube r16) (invCube r35) (invCube r36) (invCube r56)
    (dInvCube r13) (dInvCube r15) (dInvCube r16) (dInvCube r35) (dInvCube r36) (dInvCube r56)
    (1 / 4 + 2 * invCube r13 + m50R * invCube r15 + m50R * invCube r16) i j

lemma c2v50JacCore_sum0 (y z1 z2 z5 z6 i13 i15 i16 i35 i36 i56 d13 d15 d16 d35 d36 d56 lam : ℝ)
    (d : Fin 4 → ℝ) :
    -(1 / (2 * y ^ 3)) * d 0
      + (2 * d 0 * i13 + 2 * y * (d13 * (2 * y * d 0 + 2 * (z1 - z2) * (d 1 - d 2))))
      + (m50R * d 0 * i35 + m50R * y * (d35 * (2 * y * d 0 + 2 * (z2 - z5) * (d 2 - d 3))))
      + (m50R * d 0 * i36 + m50R * y * (d36 * (2 * y * d 0 + 2 * (z2 - z6) * (100 * d 1 + 101 * d 2 + d 3))))
      - ((2 * (d13 * (2 * y * d 0 + 2 * (z1 - z2) * (d 1 - d 2)))
          + m50R * (d15 * (2 * (z1 - z5) * (d 1 - d 3)))
          + m50R * (d16 * (2 * (z1 - z6) * (101 * d 1 + 100 * d 2 + d 3)))) * y + lam * d 0)
    = ∑ j : Fin 4, c2v50JacCore y z1 z2 z5 z6 i13 i15 i16 i35 i36 i56 d13 d15 d16 d35 d36 d56 lam 0 j * d j := by
  rw [Fin.sum_univ_four]; dsimp only [c2v50JacCore]; simp only [Fin.reduceEq, ↓reduceIte]; ring

lemma c2v50JacCore_sum1 (y z1 z2 z5 z6 i13 i15 i16 i35 i36 i56 d13 d15 d16 d35 d36 d56 lam : ℝ)
    (d : Fin 4 → ℝ) :
    (2 * (d 1 - d 2) * i13 + 2 * (z1 - z2) * (d13 * (2 * y * d 0 + 2 * (z1 - z2) * (d 1 - d 2))))
      + (m50R * (d 1 - d 3) * i15 + m50R * (z1 - z5) * (d15 * (2 * (z1 - z5) * (d 1 - d 3))))
      + (m50R * (101 * d 1 + 100 * d 2 + d 3) * i16 + m50R * (z1 - z6) * (d16 * (2 * (z1 - z6) * (101 * d 1 + 100 * d 2 + d 3))))
      - ((2 * (d13 * (2 * y * d 0 + 2 * (z1 - z2) * (d 1 - d 2)))
          + m50R * (d15 * (2 * (z1 - z5) * (d 1 - d 3)))
          + m50R * (d16 * (2 * (z1 - z6) * (101 * d 1 + 100 * d 2 + d 3)))) * z1 + lam * d 1)
    = ∑ j : Fin 4, c2v50JacCore y z1 z2 z5 z6 i13 i15 i16 i35 i36 i56 d13 d15 d16 d35 d36 d56 lam 1 j * d j := by
  rw [Fin.sum_univ_four]; dsimp only [c2v50JacCore]; simp only [Fin.reduceEq, ↓reduceIte]; ring

lemma c2v50JacCore_sum2 (y z1 z2 z5 z6 i13 i15 i16 i35 i36 i56 d13 d15 d16 d35 d36 d56 lam : ℝ)
    (d : Fin 4 → ℝ) :
    (2 * (d 2 - d 1) * i13 + 2 * (z2 - z1) * (d13 * (2 * y * d 0 + 2 * (z1 - z2) * (d 1 - d 2))))
      + (m50R * (d 2 - d 3) * i35 + m50R * (z2 - z5) * (d35 * (2 * y * d 0 + 2 * (z2 - z5) * (d 2 - d 3))))
      + (m50R * (100 * d 1 + 101 * d 2 + d 3) * i36 + m50R * (z2 - z6) * (d36 * (2 * y * d 0 + 2 * (z2 - z6) * (100 * d 1 + 101 * d 2 + d 3))))
      - ((2 * (d13 * (2 * y * d 0 + 2 * (z1 - z2) * (d 1 - d 2)))
          + m50R * (d15 * (2 * (z1 - z5) * (d 1 - d 3)))
          + m50R * (d16 * (2 * (z1 - z6) * (101 * d 1 + 100 * d 2 + d 3)))) * z2 + lam * d 2)
    = ∑ j : Fin 4, c2v50JacCore y z1 z2 z5 z6 i13 i15 i16 i35 i36 i56 d13 d15 d16 d35 d36 d56 lam 2 j * d j := by
  rw [Fin.sum_univ_four]; dsimp only [c2v50JacCore]; simp only [Fin.reduceEq, ↓reduceIte]; ring

lemma c2v50JacCore_sum3 (y z1 z2 z5 z6 i13 i15 i16 i35 i36 i56 d13 d15 d16 d35 d36 d56 lam : ℝ)
    (d : Fin 4 → ℝ) :
    (2 * (d 3 - d 1) * i15 + 2 * (z5 - z1) * (d15 * (2 * (z1 - z5) * (d 1 - d 3))))
      + (2 * (d 3 - d 2) * i35 + 2 * (z5 - z2) * (d35 * (2 * y * d 0 + 2 * (z2 - z5) * (d 2 - d 3))))
      + (m50R * (100 * d 1 + 100 * d 2 + 2 * d 3) * i56 + m50R * (z5 - z6) * (d56 * (2 * (z5 - z6) * (100 * d 1 + 100 * d 2 + 2 * d 3))))
      - ((2 * (d13 * (2 * y * d 0 + 2 * (z1 - z2) * (d 1 - d 2)))
          + m50R * (d15 * (2 * (z1 - z5) * (d 1 - d 3)))
          + m50R * (d16 * (2 * (z1 - z6) * (101 * d 1 + 100 * d 2 + d 3)))) * z5 + lam * d 3)
    = ∑ j : Fin 4, c2v50JacCore y z1 z2 z5 z6 i13 i15 i16 i35 i36 i56 d13 d15 d16 d35 d36 d56 lam 3 j * d j := by
  rw [Fin.sum_univ_four]; dsimp only [c2v50JacCore]; simp only [Fin.reduceEq, ↓reduceIte]; ring

/-- Exact directional derivative of `c2v50F` along any collision-free segment in `ℝ^4`. -/
theorem c2v50_hasDerivAt_seg (x y : Fin 4 → ℝ) (t : ℝ)
    (hy_pos : 0 < (x 0 + t * (y 0 - x 0)))
    (h56_ne : (x 3 + t * (y 3 - x 3)) -
      (-100 * (x 1 + t * (y 1 - x 1)) - 100 * (x 2 + t * (y 2 - x 2)) - (x 3 + t * (y 3 - x 3))) ≠ 0)
    (i : Fin 4) :
    HasDerivAt (fun s => c2v50F (fun j => x j + s * (y j - x j)) i)
      (∑ j : Fin 4, c2v50Jac (fun j => x j + t * (y j - x j)) i j * (y j - x j)) t := by
  let p : Fin 4 → ℝ → ℝ := fun j s => x j + s * (y j - x j)
  let d : Fin 4 → ℝ := fun j => y j - x j
  have hp : ∀ j : Fin 4, HasDerivAt (p j) (d j) t := fun j => by
    simpa [p, d] using ((hasDerivAt_id t).mul_const (y j - x j)).const_add (x j)
  -- Linear combinations along the path
  let p6 : ℝ → ℝ := fun s => -100 * p 1 s - 100 * p 2 s - p 3 s
  have hp6 : HasDerivAt p6 (-100 * d 1 - 100 * d 2 - d 3) t := by
    have h1 := ((hp 1).const_mul (-100 : ℝ)).sub ((hp 2).const_mul (100 : ℝ))
    have h2 := h1.sub (hp 3)
    refine h2.congr_deriv ?_; ring
  -- Squared distances along the path and their derivatives
  let r13 : ℝ → ℝ := fun s => 1 + (p 0 s) ^ 2 + (p 1 s - p 2 s) ^ 2
  let r15 : ℝ → ℝ := fun s => 1 + (p 1 s - p 3 s) ^ 2
  let r16 : ℝ → ℝ := fun s => 1 + (p 1 s - p6 s) ^ 2
  let r35 : ℝ → ℝ := fun s => (p 0 s) ^ 2 + (p 2 s - p 3 s) ^ 2
  let r36 : ℝ → ℝ := fun s => (p 0 s) ^ 2 + (p 2 s - p6 s) ^ 2
  let r56 : ℝ → ℝ := fun s => (p 3 s - p6 s) ^ 2
  have hr13 : HasDerivAt r13 (2 * p 0 t * d 0 + 2 * (p 1 t - p 2 t) * (d 1 - d 2)) t := by
    have h1 := ((hp 0).pow 2).const_add (1 : ℝ)
    have h2 := ((hp 1).sub (hp 2)).pow 2
    refine (h1.add h2).congr_deriv ?_; simp only [Pi.sub_apply]; ring
  have hr15 : HasDerivAt r15 (2 * (p 1 t - p 3 t) * (d 1 - d 3)) t := by
    have h1 := (((hp 1).sub (hp 3)).pow 2).const_add (1 : ℝ)
    refine h1.congr_deriv ?_; simp only [Pi.sub_apply]; ring
  have h16_lin : HasDerivAt (fun s => p 1 s - p6 s) (101 * d 1 + 100 * d 2 + d 3) t := by
    refine ((hp 1).sub hp6).congr_deriv ?_; ring
  have hr16 : HasDerivAt r16 (2 * (p 1 t - p6 t) * (101 * d 1 + 100 * d 2 + d 3)) t := by
    refine ((h16_lin.pow 2).const_add (1 : ℝ)).congr_deriv ?_; ring
  have hr35 : HasDerivAt r35 (2 * p 0 t * d 0 + 2 * (p 2 t - p 3 t) * (d 2 - d 3)) t := by
    refine (((hp 0).pow 2).add (((hp 2).sub (hp 3)).pow 2)).congr_deriv ?_; simp only [Pi.sub_apply]; ring
  have h26_lin : HasDerivAt (fun s => p 2 s - p6 s) (100 * d 1 + 101 * d 2 + d 3) t := by
    refine ((hp 2).sub hp6).congr_deriv ?_; ring
  have hr36 : HasDerivAt r36 (2 * p 0 t * d 0 + 2 * (p 2 t - p6 t) * (100 * d 1 + 101 * d 2 + d 3)) t := by
    refine (((hp 0).pow 2).add (h26_lin.pow 2)).congr_deriv ?_; ring
  have h56_lin : HasDerivAt (fun s => p 3 s - p6 s) (100 * d 1 + 100 * d 2 + 2 * d 3) t := by
    refine ((hp 3).sub hp6).congr_deriv ?_; ring
  have hr56 : HasDerivAt r56 (2 * (p 3 t - p6 t) * (100 * d 1 + 100 * d 2 + 2 * d 3)) t := by
    refine (h56_lin.pow 2).congr_deriv ?_; ring
  -- Chain rule on `invCube ∘ r_ab`
  have hi13 := (hasDerivAt_invCube_alt (r2 := r13 t) (by dsimp [r13]; positivity)).comp t hr13
  have hi15 := (hasDerivAt_invCube_alt (r2 := r15 t) (by dsimp [r15]; positivity)).comp t hr15
  have hi16 := (hasDerivAt_invCube_alt (r2 := r16 t) (by dsimp [r16]; positivity)).comp t hr16
  have hi35 := (hasDerivAt_invCube_alt (r2 := r35 t) (by dsimp [r35]; positivity)).comp t hr35
  have hi36 := (hasDerivAt_invCube_alt (r2 := r36 t) (by dsimp [r36]; positivity)).comp t hr36
  have hi56 := (hasDerivAt_invCube_alt (r2 := r56 t) (sq_pos_of_ne_zero h56_ne)).comp t hr56
  -- Derivative of `λ(s)`
  let lamS : ℝ → ℝ := fun s => 1 / 4 + 2 * invCube (r13 s) + m50R * invCube (r15 s) + m50R * invCube (r16 s)
  have hlam : HasDerivAt lamS
      (2 * (dInvCube (r13 t) * (2 * p 0 t * d 0 + 2 * (p 1 t - p 2 t) * (d 1 - d 2)))
        + m50R * (dInvCube (r15 t) * (2 * (p 1 t - p 3 t) * (d 1 - d 3)))
        + m50R * (dInvCube (r16 t) * (2 * (p 1 t - p6 t) * (101 * d 1 + 100 * d 2 + d 3)))) t := by
    have h1 := ((hi13.const_mul (2 : ℝ)).const_add (1 / 4 : ℝ))
    have h2 := h1.add (hi15.const_mul m50R)
    exact h2.add (hi16.const_mul m50R)
  -- Now dispatch all 4 components `i = 0, 1, 2, 3`!
  fin_cases i
  · -- Component 0
    have hinv_y2 : HasDerivAt (fun s => 1 / (4 * (p 0 s) ^ 2)) (-(1 / (2 * (p 0 t) ^ 3)) * d 0) t := by
      have hden : HasDerivAt (fun s => 4 * (p 0 s) ^ 2) (8 * p 0 t * d 0) t := by
        refine (((hp 0).pow 2).const_mul (4 : ℝ)).congr_deriv ?_; ring
      have hdiv := (hasDerivAt_const t (1 : ℝ)).div hden (by positivity)
      refine hdiv.congr_deriv ?_
      have hy0 : p 0 t ≠ 0 := hy_pos.ne'
      field_simp [hy0]; ring
    have ht1 := ((hp 0).const_mul (2 : ℝ)).mul hi13
    have ht2 := ((hp 0).const_mul m50R).mul hi35
    have ht3 := ((hp 0).const_mul m50R).mul hi36
    have ht4 := hlam.mul (hp 0)
    have htot := (((hinv_y2.add ht1).add ht2).add ht3).sub ht4
    have hfun : (fun s => c2v50F (fun j => x j + s * (y j - x j)) 0) =
        fun s => 1 / (4 * (p 0 s) ^ 2) + 2 * p 0 s * invCube (r13 s) + m50R * p 0 s * invCube (r35 s)
          + m50R * p 0 s * invCube (r36 s) - lamS s * p 0 s := by
      ext s; simp only [c2v50F, c2vF0, lamC2v, z6Of_50, p, p6, r13, r15, r16, r35, r36, lamS]; ring
    change HasDerivAt (fun s => c2v50F (fun j => x j + s * (y j - x j)) 0) _ t
    rw [hfun]
    refine htot.congr_deriv ?_
    exact c2v50JacCore_sum0 (p 0 t) (p 1 t) (p 2 t) (p 3 t) (p6 t)
      (invCube (r13 t)) (invCube (r15 t)) (invCube (r16 t))
      (invCube (r35 t)) (invCube (r36 t)) (invCube (r56 t))
      (dInvCube (r13 t)) (dInvCube (r15 t)) (dInvCube (r16 t))
      (dInvCube (r35 t)) (dInvCube (r36 t)) (dInvCube (r56 t)) (lamS t) d
  · -- Component 1
    have ht1 := (((hp 1).sub (hp 2)).const_mul (2 : ℝ)).mul hi13
    have ht2 := (((hp 1).sub (hp 3)).const_mul m50R).mul hi15
    have ht3 := (h16_lin.const_mul m50R).mul hi16
    have ht4 := hlam.mul (hp 1)
    have htot := ((ht1.add ht2).add ht3).sub ht4
    have hfun : (fun s => c2v50F (fun j => x j + s * (y j - x j)) 1) =
        fun s => 2 * (p 1 s - p 2 s) * invCube (r13 s) + m50R * (p 1 s - p 3 s) * invCube (r15 s)
          + m50R * (p 1 s - p6 s) * invCube (r16 s) - lamS s * p 1 s := by
      ext s; simp only [c2v50F, c2vF1, lamC2v, z6Of_50, p, p6, r13, r15, r16, lamS]; ring
    change HasDerivAt (fun s => c2v50F (fun j => x j + s * (y j - x j)) 1) _ t
    rw [hfun]
    refine htot.congr_deriv ?_
    exact c2v50JacCore_sum1 (p 0 t) (p 1 t) (p 2 t) (p 3 t) (p6 t)
      (invCube (r13 t)) (invCube (r15 t)) (invCube (r16 t))
      (invCube (r35 t)) (invCube (r36 t)) (invCube (r56 t))
      (dInvCube (r13 t)) (dInvCube (r15 t)) (dInvCube (r16 t))
      (dInvCube (r35 t)) (dInvCube (r36 t)) (dInvCube (r56 t)) (lamS t) d
  · -- Component 2
    have ht1 := (((hp 2).sub (hp 1)).const_mul (2 : ℝ)).mul hi13
    have ht2 := (((hp 2).sub (hp 3)).const_mul m50R).mul hi35
    have ht3 := (h26_lin.const_mul m50R).mul hi36
    have ht4 := hlam.mul (hp 2)
    have htot := ((ht1.add ht2).add ht3).sub ht4
    have hfun : (fun s => c2v50F (fun j => x j + s * (y j - x j)) 2) =
        fun s => 2 * (p 2 s - p 1 s) * invCube (r13 s) + m50R * (p 2 s - p 3 s) * invCube (r35 s)
          + m50R * (p 2 s - p6 s) * invCube (r36 s) - lamS s * p 2 s := by
      ext s; simp only [c2v50F, c2vF2, lamC2v, z6Of_50, p, p6, r13, r15, r16, r35, r36, lamS]; ring
    change HasDerivAt (fun s => c2v50F (fun j => x j + s * (y j - x j)) 2) _ t
    rw [hfun]
    refine htot.congr_deriv ?_
    exact c2v50JacCore_sum2 (p 0 t) (p 1 t) (p 2 t) (p 3 t) (p6 t)
      (invCube (r13 t)) (invCube (r15 t)) (invCube (r16 t))
      (invCube (r35 t)) (invCube (r36 t)) (invCube (r56 t))
      (dInvCube (r13 t)) (dInvCube (r15 t)) (dInvCube (r16 t))
      (dInvCube (r35 t)) (dInvCube (r36 t)) (dInvCube (r56 t)) (lamS t) d
  · -- Component 3
    have ht1 := (((hp 3).sub (hp 1)).const_mul (2 : ℝ)).mul hi15
    have ht2 := (((hp 3).sub (hp 2)).const_mul (2 : ℝ)).mul hi35
    have ht3 := (h56_lin.const_mul m50R).mul hi56
    have ht4 := hlam.mul (hp 3)
    have htot := ((ht1.add ht2).add ht3).sub ht4
    have hfun : (fun s => c2v50F (fun j => x j + s * (y j - x j)) 3) =
        fun s => 2 * (p 3 s - p 1 s) * invCube (r15 s) + 2 * (p 3 s - p 2 s) * invCube (r35 s)
          + m50R * (p 3 s - p6 s) * invCube (r56 s) - lamS s * p 3 s := by
      ext s; simp only [c2v50F, c2vF3, lamC2v, z6Of_50, p, p6, r13, r15, r16, r35, r56, lamS]; ring
    change HasDerivAt (fun s => c2v50F (fun j => x j + s * (y j - x j)) 3) _ t
    rw [hfun]
    refine htot.congr_deriv ?_
    exact c2v50JacCore_sum3 (p 0 t) (p 1 t) (p 2 t) (p 3 t) (p6 t)
      (invCube (r13 t)) (invCube (r15 t)) (invCube (r16 t))
      (invCube (r35 t)) (invCube (r36 t)) (invCube (r56 t))
      (dInvCube (r13 t)) (dInvCube (r15 t)) (dInvCube (r16 t))
      (dInvCube (r35 t)) (dInvCube (r36 t)) (dInvCube (r56 t)) (lamS t) d

/-! ## Section 3: Computable Rational Interval Evaluators for `c2v50F` and `c2v50Jac` -/

/-- Squared-distance intervals `(r13, r15, r16, r35, r36, r56)` from 4 coordinate intervals. -/
def c2v50DistIvls (yI z1I z2I z5I : QIvl) : Fin 6 → QIvl :=
  let z6I := (z1I.scale (-100)).sub ((z2I.scale 100).add z5I)
  ![ (QIvl.const 1).add (yI.sq.add (z1I.sub z2I).sq),
     (QIvl.const 1).add (z1I.sub z5I).sq,
     (QIvl.const 1).add (z1I.sub z6I).sq,
     yI.sq.add (z2I.sub z5I).sq,
     yI.sq.add (z2I.sub z6I).sq,
     (z5I.sub z6I).sq ]

/-- Sound rational interval enclosure for `c2v50F v i`. -/
def c2v50FIvl (yI z1I z2I z5I : QIvl) (ic : Fin 6 → QIvl) (i : Fin 4) : QIvl :=
  let z6I := (z1I.scale (-100)).sub ((z2I.scale 100).add z5I)
  let lamI := (((QIvl.const (1 / 4)).add ((ic 0).scale 2)).add ((ic 1).scale m50Q)).add ((ic 2).scale m50Q)
  match i with
  | 0 => (((yI.quarterInvSq.add ((yI.scale 2).mul (ic 0))).add ((yI.scale m50Q).mul (ic 3))).add
            ((yI.scale m50Q).mul (ic 4))).sub (lamI.mul yI)
  | 1 => ((((z1I.sub z2I).scale 2).mul (ic 0)).add
            ((((z1I.sub z5I).scale m50Q).mul (ic 1)).add (((z1I.sub z6I).scale m50Q).mul (ic 2)))).sub (lamI.mul z1I)
  | 2 => ((((z2I.sub z1I).scale 2).mul (ic 0)).add
            ((((z2I.sub z5I).scale m50Q).mul (ic 3)).add (((z2I.sub z6I).scale m50Q).mul (ic 4)))).sub (lamI.mul z2I)
  | 3 => ((((z5I.sub z1I).scale 2).mul (ic 1)).add
            ((((z5I.sub z2I).scale 2).mul (ic 3)).add (((z5I.sub z6I).scale m50Q).mul (ic 5)))).sub (lamI.mul z5I)

/-- Shared `Fin 4` coefficient tables and `dr` interval helpers (eliminates duplicate `match` terms). -/
def c2vDz16Q : Fin 4 → ℚ | 0 => 0 | 1 => 101 | 2 => 100 | 3 => 1
def c2vDz26Q : Fin 4 → ℚ | 0 => 0 | 1 => 100 | 2 => 101 | 3 => 1
def c2vDz56Q : Fin 4 → ℚ | 0 => 0 | 1 => 100 | 2 => 100 | 3 => 2
def c2vDz12Q : Fin 4 → ℚ | 1 => 1 | 2 => -1 | _ => 0
def c2vDz15Q : Fin 4 → ℚ | 1 => 1 | 3 => -1 | _ => 0
def c2vDz21Q : Fin 4 → ℚ | 1 => -1 | 2 => 1 | _ => 0
def c2vDz25Q : Fin 4 → ℚ | 2 => 1 | 3 => -1 | _ => 0
def c2vDz51Q : Fin 4 → ℚ | 1 => -1 | 3 => 1 | _ => 0
def c2vDz52Q : Fin 4 → ℚ | 2 => -1 | 3 => 1 | _ => 0

def c2vDr13Ivl (yI z1I z2I : QIvl) : Fin 4 → QIvl
  | 0 => yI.scale 2 | 1 => (z1I.sub z2I).scale 2 | 2 => (z1I.sub z2I).scale (-2) | 3 => QIvl.const 0

def c2vDr15Ivl (z1I z5I : QIvl) : Fin 4 → QIvl
  | 0 => QIvl.const 0 | 1 => (z1I.sub z5I).scale 2 | 2 => QIvl.const 0 | 3 => (z1I.sub z5I).scale (-2)

def c2vDr35Ivl (yI z2I z5I : QIvl) : Fin 4 → QIvl
  | 0 => yI.scale 2 | 1 => QIvl.const 0 | 2 => (z2I.sub z5I).scale 2 | 3 => (z2I.sub z5I).scale (-2)

/-- Core sound rational interval Jacobian on atomic `QIvl` inputs (zero zeta blowup). -/
def c2v50JacIvlCore
    (yI z1I z2I z5I z6I i13 i15 i16 i35 i36 i56 d13 d15 d16 d35 d36 d56 lamI : QIvl)
    (i j : Fin 4) : QIvl :=
  let dr13 := c2vDr13Ivl yI z1I z2I j
  let dr15 := c2vDr15Ivl z1I z5I j
  let dr16 := (z1I.sub z6I).scale (2 * c2vDz16Q j)
  let dr35 := c2vDr35Ivl yI z2I z5I j
  let dr36 := (if j = 0 then yI.scale 2 else QIvl.const 0).add ((z2I.sub z6I).scale (2 * c2vDz26Q j))
  let dr56 := (z5I.sub z6I).scale (2 * c2vDz56Q j)
  let dlamI := (((d13.scale 2).mul dr13).add ((d15.scale m50Q).mul dr15)).add ((d16.scale m50Q).mul dr16)
  match i with
  | 0 =>
    let t0 := if j = 0 then (((yI.negHalfInvCube.add (i13.scale 2)).add (i35.scale m50Q)).add (i36.scale m50Q)).sub lamI
              else QIvl.const 0
    t0.add (yI.mul (((((d13.scale 2).mul dr13).add ((d35.scale m50Q).mul dr35)).add ((d36.scale m50Q).mul dr36)).sub dlamI))
  | 1 =>
    let t1 := (i13.scale (2 * c2vDz12Q j)).add ((((z1I.sub z2I).scale 2).mul d13).mul dr13)
    let t2 := (i15.scale (m50Q * c2vDz15Q j)).add ((((z1I.sub z5I).scale m50Q).mul d15).mul dr15)
    let t3 := (i16.scale (m50Q * c2vDz16Q j)).add ((((z1I.sub z6I).scale m50Q).mul d16).mul dr16)
    (((t1.add t2).add t3).sub (dlamI.mul z1I)).sub (if j = 1 then lamI else QIvl.const 0)
  | 2 =>
    let t1 := (i13.scale (2 * c2vDz21Q j)).add ((((z2I.sub z1I).scale 2).mul d13).mul dr13)
    let t2 := (i35.scale (m50Q * c2vDz25Q j)).add ((((z2I.sub z5I).scale m50Q).mul d35).mul dr35)
    let t3 := (i36.scale (m50Q * c2vDz26Q j)).add ((((z2I.sub z6I).scale m50Q).mul d36).mul dr36)
    (((t1.add t2).add t3).sub (dlamI.mul z2I)).sub (if j = 2 then lamI else QIvl.const 0)
  | 3 =>
    let t1 := (i15.scale (2 * c2vDz51Q j)).add ((((z5I.sub z1I).scale 2).mul d15).mul dr15)
    let t2 := (i35.scale (2 * c2vDz52Q j)).add ((((z5I.sub z2I).scale 2).mul d35).mul dr35)
    let t3 := (i56.scale (m50Q * c2vDz56Q j)).add ((((z5I.sub z6I).scale m50Q).mul d56).mul dr56)
    (((t1.add t2).add t3).sub (dlamI.mul z5I)).sub (if j = 3 then lamI else QIvl.const 0)

/-- Sound rational interval enclosure for `c2v50Jac v i j`. -/
def c2v50JacIvl (yI z1I z2I z5I : QIvl) (ic : Fin 6 → QIvl) (i j : Fin 4) : QIvl :=
  let rI := c2v50DistIvls yI z1I z2I z5I
  let z6I := (z1I.scale (-100)).sub ((z2I.scale 100).add z5I)
  let lamI := (((QIvl.const (1 / 4)).add ((ic 0).scale 2)).add ((ic 1).scale m50Q)).add ((ic 2).scale m50Q)
  c2v50JacIvlCore yI z1I z2I z5I z6I
    (ic 0) (ic 1) (ic 2) (ic 3) (ic 4) (ic 5)
    (QIvl.dInvCubeOf (rI 0) (ic 0)) (QIvl.dInvCubeOf (rI 1) (ic 1))
    (QIvl.dInvCubeOf (rI 2) (ic 2)) (QIvl.dInvCubeOf (rI 3) (ic 3))
    (QIvl.dInvCubeOf (rI 4) (ic 4)) (QIvl.dInvCubeOf (rI 5) (ic 5))
    lamI i j

/-- Soundness of `c2v50DistIvls`. -/
lemma c2v50DistIvls_sound {v : Fin 4 → ℝ} {yI z1I z2I z5I : QIvl}
    (hy : yI.Mem (v 0)) (hz1 : z1I.Mem (v 1)) (hz2 : z2I.Mem (v 2)) (hz5 : z5I.Mem (v 3)) :
    let rI := c2v50DistIvls yI z1I z2I z5I
    let z6 := -100 * v 1 - 100 * v 2 - v 3
    (rI 0).Mem (1 + (v 0) ^ 2 + (v 1 - v 2) ^ 2) ∧
    (rI 1).Mem (1 + (v 1 - v 3) ^ 2) ∧
    (rI 2).Mem (1 + (v 1 - z6) ^ 2) ∧
    (rI 3).Mem ((v 0) ^ 2 + (v 2 - v 3) ^ 2) ∧
    (rI 4).Mem ((v 0) ^ 2 + (v 2 - z6) ^ 2) ∧
    (rI 5).Mem ((v 3 - z6) ^ 2) := by
  have hz6 : ((z1I.scale (-100)).sub ((z2I.scale 100).add z5I)).Mem (-100 * v 1 - 100 * v 2 - v 3) := by
    have h := (hz1.mem_scale (-100)).mem_sub ((hz2.mem_scale 100).mem_add hz5)
    simpa [sub_sub] using h
  have h1 : (QIvl.const 1).Mem (1 : ℝ) := by simpa using QIvl.mem_const 1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := h1.mem_add (hy.mem_sq.mem_add (hz1.mem_sub hz2).mem_sq)
    simpa [c2v50DistIvls, add_assoc] using h
  · exact h1.mem_add (hz1.mem_sub hz5).mem_sq
  · exact h1.mem_add (hz1.mem_sub hz6).mem_sq
  · exact hy.mem_sq.mem_add (hz2.mem_sub hz5).mem_sq
  · exact hy.mem_sq.mem_add (hz2.mem_sub hz6).mem_sq
  · exact (hz5.mem_sub hz6).mem_sq

/-- Soundness of `c2v50FIvl`. -/
lemma c2v50FIvl_sound {v : Fin 4 → ℝ} {yI z1I z2I z5I : QIvl} {ic : Fin 6 → QIvl}
    (hy_pos : 0 < yI.lo)
    (hy : yI.Mem (v 0)) (hz1 : z1I.Mem (v 1)) (hz2 : z2I.Mem (v 2)) (hz5 : z5I.Mem (v 3))
    (hic0 : (ic 0).Mem (invCube (1 + (v 0) ^ 2 + (v 1 - v 2) ^ 2)))
    (hic1 : (ic 1).Mem (invCube (1 + (v 1 - v 3) ^ 2)))
    (hic2 : (ic 2).Mem (invCube (1 + (v 1 - (-100 * v 1 - 100 * v 2 - v 3)) ^ 2)))
    (hic3 : (ic 3).Mem (invCube ((v 0) ^ 2 + (v 2 - v 3) ^ 2)))
    (hic4 : (ic 4).Mem (invCube ((v 0) ^ 2 + (v 2 - (-100 * v 1 - 100 * v 2 - v 3)) ^ 2)))
    (hic5 : (ic 5).Mem (invCube ((v 3 - (-100 * v 1 - 100 * v 2 - v 3)) ^ 2)))
    (i : Fin 4) :
    (c2v50FIvl yI z1I z2I z5I ic i).Mem (c2v50F v i) := by
  have hz6 : ((z1I.scale (-100)).sub ((z2I.scale 100).add z5I)).Mem (-100 * v 1 - 100 * v 2 - v 3) :=
    ((hz1.mem_scale (-100)).mem_sub ((hz2.mem_scale 100).mem_add hz5)).congr (by push_cast; ring)
  have hlam : ((((QIvl.const (1 / 4)).add ((ic 0).scale 2)).add ((ic 1).scale m50Q)).add ((ic 2).scale m50Q)).Mem
      (lamC2v 1 1 m50R m50R (v 0) (v 1) (v 2) (v 3)) := by
    have h := (((QIvl.mem_const (1 / 4)).mem_add (hic0.mem_scale 2)).mem_add (hic1.mem_scale m50Q)).mem_add
      (hic2.mem_scale m50Q)
    exact h.congr (by unfold lamC2v; rw [z6Of_50]; unfold m50Q m50R; push_cast; ring)
  fin_cases i
  · have h := (((hy.mem_quarterInvSq hy_pos).mem_add ((hy.mem_scale 2).mem_mul hic0)).mem_add
      ((hy.mem_scale m50Q).mem_mul hic3)).mem_add ((hy.mem_scale m50Q).mem_mul hic4)
    have h2 := h.mem_sub (hlam.mem_mul hy)
    exact h2.congr (by dsimp only [c2v50F]; unfold c2vF0; rw [z6Of_50]; unfold m50Q m50R; push_cast; ring)
  · have h := ((((hz1.mem_sub hz2).mem_scale 2).mem_mul hic0).mem_add
      ((((hz1.mem_sub hz5).mem_scale m50Q).mem_mul hic1).mem_add
        (((hz1.mem_sub hz6).mem_scale m50Q).mem_mul hic2))).mem_sub (hlam.mem_mul hz1)
    exact h.congr (by dsimp only [c2v50F]; unfold c2vF1; rw [z6Of_50]; unfold m50Q m50R; push_cast; ring)
  · have h := ((((hz2.mem_sub hz1).mem_scale 2).mem_mul hic0).mem_add
      ((((hz2.mem_sub hz5).mem_scale m50Q).mem_mul hic3).mem_add
        (((hz2.mem_sub hz6).mem_scale m50Q).mem_mul hic4))).mem_sub (hlam.mem_mul hz2)
    exact h.congr (by dsimp only [c2v50F]; unfold c2vF2; rw [z6Of_50]; unfold m50Q m50R; push_cast; ring)
  · have h := ((((hz5.mem_sub hz1).mem_scale 2).mem_mul hic1).mem_add
      ((((hz5.mem_sub hz2).mem_scale 2).mem_mul hic3).mem_add
        (((hz5.mem_sub hz6).mem_scale m50Q).mem_mul hic5))).mem_sub (hlam.mem_mul hz5)
    exact h.congr (by dsimp only [c2v50F]; unfold c2vF3; rw [z6Of_50]; unfold m50Q m50R; push_cast; ring)

/-- Row-by-row soundness of `c2v50JacIvlCore` (split into 4 tiny lemmas; `fin_cases j` eliminates all `match j`). -/
lemma c2v50JacIvlCore_sound0
    {y z1 z2 z5 z6 i13 i15 i16 i35 i36 i56 d13 d15 d16 d35 d36 d56 lam : ℝ}
    {yI z1I z2I z5I z6I i13I i15I i16I i35I i36I i56I d13I d15I d16I d35I d36I d56I lamI : QIvl}
    (hy_pos : 0 < yI.lo)
    (hy : yI.Mem y) (hz1 : z1I.Mem z1) (hz2 : z2I.Mem z2) (hz5 : z5I.Mem z5) (hz6 : z6I.Mem z6)
    (hi13 : i13I.Mem i13) (hi35 : i35I.Mem i35) (hi36 : i36I.Mem i36)
    (hd13 : d13I.Mem d13) (hd15 : d15I.Mem d15) (hd16 : d16I.Mem d16)
    (hd35 : d35I.Mem d35) (hd36 : d36I.Mem d36)
    (hlam : lamI.Mem lam) (j : Fin 4) :
    (c2v50JacIvlCore yI z1I z2I z5I z6I i13I i15I i16I i35I i36I i56I
        d13I d15I d16I d35I d36I d56I lamI 0 j).Mem
      (c2v50JacCore y z1 z2 z5 z6 i13 i15 i16 i35 i36 i56
        d13 d15 d16 d35 d36 d56 lam 0 j) := by
  match j with
  | 0 =>
    dsimp only [c2v50JacIvlCore, c2v50JacCore, c2vDr13Ivl, c2vDr15Ivl, c2vDr35Ivl,
      c2vDz16Q, c2vDz26Q, c2vDz56Q]
    simp only [Fin.reduceEq, ↓reduceIte]
    have hdr13 := hy.mem_scale 2
    have hdr15 := QIvl.mem_const 0
    have hdr16 := (hz1.mem_sub hz6).mem_scale (2 * 0)
    have hdr35 := hy.mem_scale 2
    have hdr36 := (hy.mem_scale 2).mem_add ((hz2.mem_sub hz6).mem_scale (2 * 0))
    have hdlam := (((hd13.mem_scale 2).mem_mul hdr13).mem_add ((hd15.mem_scale m50Q).mem_mul hdr15)).mem_add
      ((hd16.mem_scale m50Q).mem_mul hdr16)
    have ht0 := ((((hy.mem_negHalfInvCube hy_pos).mem_add (hi13.mem_scale 2)).mem_add (hi35.mem_scale m50Q)).mem_add
      (hi36.mem_scale m50Q)).mem_sub hlam
    have ht1 := hy.mem_mul (((((hd13.mem_scale 2).mem_mul hdr13).mem_add ((hd35.mem_scale m50Q).mem_mul hdr35)).mem_add
      ((hd36.mem_scale m50Q).mem_mul hdr36)).mem_sub hdlam)
    exact (ht0.mem_add ht1).congr (by unfold m50Q m50R; push_cast; ring)
  | 1 =>
    dsimp only [c2v50JacIvlCore, c2v50JacCore, c2vDr13Ivl, c2vDr15Ivl, c2vDr35Ivl,
      c2vDz16Q, c2vDz26Q, c2vDz56Q]
    simp only [Fin.reduceEq, ↓reduceIte]
    have hdr13 := (hz1.mem_sub hz2).mem_scale 2
    have hdr15 := (hz1.mem_sub hz5).mem_scale 2
    have hdr16 := (hz1.mem_sub hz6).mem_scale (2 * 101)
    have hdr35 := QIvl.mem_const 0
    have hdr36 := (QIvl.mem_const 0).mem_add ((hz2.mem_sub hz6).mem_scale (2 * 100))
    have hdlam := (((hd13.mem_scale 2).mem_mul hdr13).mem_add ((hd15.mem_scale m50Q).mem_mul hdr15)).mem_add
      ((hd16.mem_scale m50Q).mem_mul hdr16)
    have ht1 := hy.mem_mul (((((hd13.mem_scale 2).mem_mul hdr13).mem_add ((hd35.mem_scale m50Q).mem_mul hdr35)).mem_add
      ((hd36.mem_scale m50Q).mem_mul hdr36)).mem_sub hdlam)
    exact ((QIvl.mem_const 0).mem_add ht1).congr (by unfold m50Q m50R; push_cast; ring)
  | 2 =>
    dsimp only [c2v50JacIvlCore, c2v50JacCore, c2vDr13Ivl, c2vDr15Ivl, c2vDr35Ivl,
      c2vDz16Q, c2vDz26Q, c2vDz56Q]
    simp only [Fin.reduceEq, ↓reduceIte]
    have hdr13 := (hz1.mem_sub hz2).mem_scale (-2)
    have hdr15 := QIvl.mem_const 0
    have hdr16 := (hz1.mem_sub hz6).mem_scale (2 * 100)
    have hdr35 := (hz2.mem_sub hz5).mem_scale 2
    have hdr36 := (QIvl.mem_const 0).mem_add ((hz2.mem_sub hz6).mem_scale (2 * 101))
    have hdlam := (((hd13.mem_scale 2).mem_mul hdr13).mem_add ((hd15.mem_scale m50Q).mem_mul hdr15)).mem_add
      ((hd16.mem_scale m50Q).mem_mul hdr16)
    have ht1 := hy.mem_mul (((((hd13.mem_scale 2).mem_mul hdr13).mem_add ((hd35.mem_scale m50Q).mem_mul hdr35)).mem_add
      ((hd36.mem_scale m50Q).mem_mul hdr36)).mem_sub hdlam)
    exact ((QIvl.mem_const 0).mem_add ht1).congr (by unfold m50Q m50R; push_cast; ring)
  | 3 =>
    dsimp only [c2v50JacIvlCore, c2v50JacCore, c2vDr13Ivl, c2vDr15Ivl, c2vDr35Ivl,
      c2vDz16Q, c2vDz26Q, c2vDz56Q]
    simp only [Fin.reduceEq, ↓reduceIte]
    have hdr13 := QIvl.mem_const 0
    have hdr15 := (hz1.mem_sub hz5).mem_scale (-2)
    have hdr16 := (hz1.mem_sub hz6).mem_scale (2 * 1)
    have hdr35 := (hz2.mem_sub hz5).mem_scale (-2)
    have hdr36 := (QIvl.mem_const 0).mem_add ((hz2.mem_sub hz6).mem_scale (2 * 1))
    have hdlam := (((hd13.mem_scale 2).mem_mul hdr13).mem_add ((hd15.mem_scale m50Q).mem_mul hdr15)).mem_add
      ((hd16.mem_scale m50Q).mem_mul hdr16)
    have ht1 := hy.mem_mul (((((hd13.mem_scale 2).mem_mul hdr13).mem_add ((hd35.mem_scale m50Q).mem_mul hdr35)).mem_add
      ((hd36.mem_scale m50Q).mem_mul hdr36)).mem_sub hdlam)
    exact ((QIvl.mem_const 0).mem_add ht1).congr (by unfold m50Q m50R; push_cast; ring)

lemma c2v50JacIvlCore_sound1
    {y z1 z2 z5 z6 i13 i15 i16 i35 i36 i56 d13 d15 d16 d35 d36 d56 lam : ℝ}
    {yI z1I z2I z5I z6I i13I i15I i16I i35I i36I i56I d13I d15I d16I d35I d36I d56I lamI : QIvl}
    (hy : yI.Mem y) (hz1 : z1I.Mem z1) (hz2 : z2I.Mem z2) (hz5 : z5I.Mem z5) (hz6 : z6I.Mem z6)
    (hi13 : i13I.Mem i13) (hi15 : i15I.Mem i15) (hi16 : i16I.Mem i16)
    (hd13 : d13I.Mem d13) (hd15 : d15I.Mem d15) (hd16 : d16I.Mem d16)
    (hlam : lamI.Mem lam) (j : Fin 4) :
    (c2v50JacIvlCore yI z1I z2I z5I z6I i13I i15I i16I i35I i36I i56I
        d13I d15I d16I d35I d36I d56I lamI 1 j).Mem
      (c2v50JacCore y z1 z2 z5 z6 i13 i15 i16 i35 i36 i56
        d13 d15 d16 d35 d36 d56 lam 1 j) := by
  match j with
  | 0 =>
    dsimp only [c2v50JacIvlCore, c2v50JacCore, c2vDr13Ivl, c2vDr15Ivl, c2vDz16Q, c2vDz12Q, c2vDz15Q]
    simp only [Fin.reduceEq, ↓reduceIte]
    have hdr13 := hy.mem_scale 2
    have hdr15 := QIvl.mem_const 0
    have hdr16 := (hz1.mem_sub hz6).mem_scale (2 * 0)
    have hdlam := (((hd13.mem_scale 2).mem_mul hdr13).mem_add ((hd15.mem_scale m50Q).mem_mul hdr15)).mem_add
      ((hd16.mem_scale m50Q).mem_mul hdr16)
    have h := ((((((hi13.mem_scale (2 * 0)).mem_add ((((hz1.mem_sub hz2).mem_scale 2).mem_mul hd13).mem_mul hdr13)).mem_add
      ((hi15.mem_scale (m50Q * 0)).mem_add ((((hz1.mem_sub hz5).mem_scale m50Q).mem_mul hd15).mem_mul hdr15))).mem_add
      ((hi16.mem_scale (m50Q * 0)).mem_add ((((hz1.mem_sub hz6).mem_scale m50Q).mem_mul hd16).mem_mul hdr16))).mem_sub
      (hdlam.mem_mul hz1)).mem_sub (QIvl.mem_const 0))
    exact h.congr (by unfold m50Q m50R; push_cast; ring)
  | 1 =>
    dsimp only [c2v50JacIvlCore, c2v50JacCore, c2vDr13Ivl, c2vDr15Ivl, c2vDz16Q, c2vDz12Q, c2vDz15Q]
    simp only [Fin.reduceEq, ↓reduceIte]
    have hdr13 := (hz1.mem_sub hz2).mem_scale 2
    have hdr15 := (hz1.mem_sub hz5).mem_scale 2
    have hdr16 := (hz1.mem_sub hz6).mem_scale (2 * 101)
    have hdlam := (((hd13.mem_scale 2).mem_mul hdr13).mem_add ((hd15.mem_scale m50Q).mem_mul hdr15)).mem_add
      ((hd16.mem_scale m50Q).mem_mul hdr16)
    have h := ((((((hi13.mem_scale (2 * 1)).mem_add ((((hz1.mem_sub hz2).mem_scale 2).mem_mul hd13).mem_mul hdr13)).mem_add
      ((hi15.mem_scale (m50Q * 1)).mem_add ((((hz1.mem_sub hz5).mem_scale m50Q).mem_mul hd15).mem_mul hdr15))).mem_add
      ((hi16.mem_scale (m50Q * 101)).mem_add ((((hz1.mem_sub hz6).mem_scale m50Q).mem_mul hd16).mem_mul hdr16))).mem_sub
      (hdlam.mem_mul hz1)).mem_sub hlam)
    exact h.congr (by unfold m50Q m50R; push_cast; ring)
  | 2 =>
    dsimp only [c2v50JacIvlCore, c2v50JacCore, c2vDr13Ivl, c2vDr15Ivl, c2vDz16Q, c2vDz12Q, c2vDz15Q]
    simp only [Fin.reduceEq, ↓reduceIte]
    have hdr13 := (hz1.mem_sub hz2).mem_scale (-2)
    have hdr15 := QIvl.mem_const 0
    have hdr16 := (hz1.mem_sub hz6).mem_scale (2 * 100)
    have hdlam := (((hd13.mem_scale 2).mem_mul hdr13).mem_add ((hd15.mem_scale m50Q).mem_mul hdr15)).mem_add
      ((hd16.mem_scale m50Q).mem_mul hdr16)
    have h := ((((((hi13.mem_scale (2 * -1)).mem_add ((((hz1.mem_sub hz2).mem_scale 2).mem_mul hd13).mem_mul hdr13)).mem_add
      ((hi15.mem_scale (m50Q * 0)).mem_add ((((hz1.mem_sub hz5).mem_scale m50Q).mem_mul hd15).mem_mul hdr15))).mem_add
      ((hi16.mem_scale (m50Q * 100)).mem_add ((((hz1.mem_sub hz6).mem_scale m50Q).mem_mul hd16).mem_mul hdr16))).mem_sub
      (hdlam.mem_mul hz1)).mem_sub (QIvl.mem_const 0))
    exact h.congr (by unfold m50Q m50R; push_cast; ring)
  | 3 =>
    dsimp only [c2v50JacIvlCore, c2v50JacCore, c2vDr13Ivl, c2vDr15Ivl, c2vDz16Q, c2vDz12Q, c2vDz15Q]
    simp only [Fin.reduceEq, ↓reduceIte]
    have hdr13 := QIvl.mem_const 0
    have hdr15 := (hz1.mem_sub hz5).mem_scale (-2)
    have hdr16 := (hz1.mem_sub hz6).mem_scale (2 * 1)
    have hdlam := (((hd13.mem_scale 2).mem_mul hdr13).mem_add ((hd15.mem_scale m50Q).mem_mul hdr15)).mem_add
      ((hd16.mem_scale m50Q).mem_mul hdr16)
    have h := ((((((hi13.mem_scale (2 * 0)).mem_add ((((hz1.mem_sub hz2).mem_scale 2).mem_mul hd13).mem_mul hdr13)).mem_add
      ((hi15.mem_scale (m50Q * -1)).mem_add ((((hz1.mem_sub hz5).mem_scale m50Q).mem_mul hd15).mem_mul hdr15))).mem_add
      ((hi16.mem_scale (m50Q * 1)).mem_add ((((hz1.mem_sub hz6).mem_scale m50Q).mem_mul hd16).mem_mul hdr16))).mem_sub
      (hdlam.mem_mul hz1)).mem_sub (QIvl.mem_const 0))
    exact h.congr (by unfold m50Q m50R; push_cast; ring)

lemma c2v50JacIvlCore_sound2
    {y z1 z2 z5 z6 i13 i15 i16 i35 i36 i56 d13 d15 d16 d35 d36 d56 lam : ℝ}
    {yI z1I z2I z5I z6I i13I i15I i16I i35I i36I i56I d13I d15I d16I d35I d36I d56I lamI : QIvl}
    (hy : yI.Mem y) (hz1 : z1I.Mem z1) (hz2 : z2I.Mem z2) (hz5 : z5I.Mem z5) (hz6 : z6I.Mem z6)
    (hi13 : i13I.Mem i13) (hi35 : i35I.Mem i35) (hi36 : i36I.Mem i36)
    (hd13 : d13I.Mem d13) (hd15 : d15I.Mem d15) (hd16 : d16I.Mem d16)
    (hd35 : d35I.Mem d35) (hd36 : d36I.Mem d36)
    (hlam : lamI.Mem lam) (j : Fin 4) :
    (c2v50JacIvlCore yI z1I z2I z5I z6I i13I i15I i16I i35I i36I i56I
        d13I d15I d16I d35I d36I d56I lamI 2 j).Mem
      (c2v50JacCore y z1 z2 z5 z6 i13 i15 i16 i35 i36 i56
        d13 d15 d16 d35 d36 d56 lam 2 j) := by
  match j with
  | 0 =>
    dsimp only [c2v50JacIvlCore, c2v50JacCore, c2vDr13Ivl, c2vDr15Ivl, c2vDr35Ivl, c2vDz16Q, c2vDz26Q, c2vDz21Q, c2vDz25Q]
    simp only [Fin.reduceEq, ↓reduceIte]
    have hdr13 := hy.mem_scale 2
    have hdr15 := QIvl.mem_const 0
    have hdr16 := (hz1.mem_sub hz6).mem_scale (2 * 0)
    have hdr35 := hy.mem_scale 2
    have hdr36 := (hy.mem_scale 2).mem_add ((hz2.mem_sub hz6).mem_scale (2 * 0))
    have hdlam := (((hd13.mem_scale 2).mem_mul hdr13).mem_add ((hd15.mem_scale m50Q).mem_mul hdr15)).mem_add
      ((hd16.mem_scale m50Q).mem_mul hdr16)
    have h := ((((((hi13.mem_scale (2 * 0)).mem_add ((((hz2.mem_sub hz1).mem_scale 2).mem_mul hd13).mem_mul hdr13)).mem_add
      ((hi35.mem_scale (m50Q * 0)).mem_add ((((hz2.mem_sub hz5).mem_scale m50Q).mem_mul hd35).mem_mul hdr35))).mem_add
      ((hi36.mem_scale (m50Q * 0)).mem_add ((((hz2.mem_sub hz6).mem_scale m50Q).mem_mul hd36).mem_mul hdr36))).mem_sub
      (hdlam.mem_mul hz2)).mem_sub (QIvl.mem_const 0))
    exact h.congr (by unfold m50Q m50R; push_cast; ring)
  | 1 =>
    dsimp only [c2v50JacIvlCore, c2v50JacCore, c2vDr13Ivl, c2vDr15Ivl, c2vDr35Ivl, c2vDz16Q, c2vDz26Q, c2vDz21Q, c2vDz25Q]
    simp only [Fin.reduceEq, ↓reduceIte]
    have hdr13 := (hz1.mem_sub hz2).mem_scale 2
    have hdr15 := (hz1.mem_sub hz5).mem_scale 2
    have hdr16 := (hz1.mem_sub hz6).mem_scale (2 * 101)
    have hdr35 := QIvl.mem_const 0
    have hdr36 := (QIvl.mem_const 0).mem_add ((hz2.mem_sub hz6).mem_scale (2 * 100))
    have hdlam := (((hd13.mem_scale 2).mem_mul hdr13).mem_add ((hd15.mem_scale m50Q).mem_mul hdr15)).mem_add
      ((hd16.mem_scale m50Q).mem_mul hdr16)
    have h := ((((((hi13.mem_scale (2 * -1)).mem_add ((((hz2.mem_sub hz1).mem_scale 2).mem_mul hd13).mem_mul hdr13)).mem_add
      ((hi35.mem_scale (m50Q * 0)).mem_add ((((hz2.mem_sub hz5).mem_scale m50Q).mem_mul hd35).mem_mul hdr35))).mem_add
      ((hi36.mem_scale (m50Q * 100)).mem_add ((((hz2.mem_sub hz6).mem_scale m50Q).mem_mul hd36).mem_mul hdr36))).mem_sub
      (hdlam.mem_mul hz2)).mem_sub (QIvl.mem_const 0))
    exact h.congr (by unfold m50Q m50R; push_cast; ring)
  | 2 =>
    dsimp only [c2v50JacIvlCore, c2v50JacCore, c2vDr13Ivl, c2vDr15Ivl, c2vDr35Ivl, c2vDz16Q, c2vDz26Q, c2vDz21Q, c2vDz25Q]
    simp only [Fin.reduceEq, ↓reduceIte]
    have hdr13 := (hz1.mem_sub hz2).mem_scale (-2)
    have hdr15 := QIvl.mem_const 0
    have hdr16 := (hz1.mem_sub hz6).mem_scale (2 * 100)
    have hdr35 := (hz2.mem_sub hz5).mem_scale 2
    have hdr36 := (QIvl.mem_const 0).mem_add ((hz2.mem_sub hz6).mem_scale (2 * 101))
    have hdlam := (((hd13.mem_scale 2).mem_mul hdr13).mem_add ((hd15.mem_scale m50Q).mem_mul hdr15)).mem_add
      ((hd16.mem_scale m50Q).mem_mul hdr16)
    have h := ((((((hi13.mem_scale (2 * 1)).mem_add ((((hz2.mem_sub hz1).mem_scale 2).mem_mul hd13).mem_mul hdr13)).mem_add
      ((hi35.mem_scale (m50Q * 1)).mem_add ((((hz2.mem_sub hz5).mem_scale m50Q).mem_mul hd35).mem_mul hdr35))).mem_add
      ((hi36.mem_scale (m50Q * 101)).mem_add ((((hz2.mem_sub hz6).mem_scale m50Q).mem_mul hd36).mem_mul hdr36))).mem_sub
      (hdlam.mem_mul hz2)).mem_sub hlam)
    exact h.congr (by unfold m50Q m50R; push_cast; ring)
  | 3 =>
    dsimp only [c2v50JacIvlCore, c2v50JacCore, c2vDr13Ivl, c2vDr15Ivl, c2vDr35Ivl, c2vDz16Q, c2vDz26Q, c2vDz21Q, c2vDz25Q]
    simp only [Fin.reduceEq, ↓reduceIte]
    have hdr13 := QIvl.mem_const 0
    have hdr15 := (hz1.mem_sub hz5).mem_scale (-2)
    have hdr16 := (hz1.mem_sub hz6).mem_scale (2 * 1)
    have hdr35 := (hz2.mem_sub hz5).mem_scale (-2)
    have hdr36 := (QIvl.mem_const 0).mem_add ((hz2.mem_sub hz6).mem_scale (2 * 1))
    have hdlam := (((hd13.mem_scale 2).mem_mul hdr13).mem_add ((hd15.mem_scale m50Q).mem_mul hdr15)).mem_add
      ((hd16.mem_scale m50Q).mem_mul hdr16)
    have h := ((((((hi13.mem_scale (2 * 0)).mem_add ((((hz2.mem_sub hz1).mem_scale 2).mem_mul hd13).mem_mul hdr13)).mem_add
      ((hi35.mem_scale (m50Q * -1)).mem_add ((((hz2.mem_sub hz5).mem_scale m50Q).mem_mul hd35).mem_mul hdr35))).mem_add
      ((hi36.mem_scale (m50Q * 1)).mem_add ((((hz2.mem_sub hz6).mem_scale m50Q).mem_mul hd36).mem_mul hdr36))).mem_sub
      (hdlam.mem_mul hz2)).mem_sub (QIvl.mem_const 0))
    exact h.congr (by unfold m50Q m50R; push_cast; ring)

lemma c2v50JacIvlCore_sound3
    {y z1 z2 z5 z6 i13 i15 i16 i35 i36 i56 d13 d15 d16 d35 d36 d56 lam : ℝ}
    {yI z1I z2I z5I z6I i13I i15I i16I i35I i36I i56I d13I d15I d16I d35I d36I d56I lamI : QIvl}
    (hy : yI.Mem y) (hz1 : z1I.Mem z1) (hz2 : z2I.Mem z2) (hz5 : z5I.Mem z5) (hz6 : z6I.Mem z6)
    (hi15 : i15I.Mem i15) (hi35 : i35I.Mem i35) (hi56 : i56I.Mem i56)
    (hd13 : d13I.Mem d13) (hd15 : d15I.Mem d15) (hd16 : d16I.Mem d16)
    (hd35 : d35I.Mem d35) (hd56 : d56I.Mem d56)
    (hlam : lamI.Mem lam) (j : Fin 4) :
    (c2v50JacIvlCore yI z1I z2I z5I z6I i13I i15I i16I i35I i36I i56I
        d13I d15I d16I d35I d36I d56I lamI 3 j).Mem
      (c2v50JacCore y z1 z2 z5 z6 i13 i15 i16 i35 i36 i56
        d13 d15 d16 d35 d36 d56 lam 3 j) := by
  match j with
  | 0 =>
    dsimp only [c2v50JacIvlCore, c2v50JacCore, c2vDr13Ivl, c2vDr15Ivl, c2vDr35Ivl, c2vDz16Q, c2vDz56Q, c2vDz51Q, c2vDz52Q]
    simp only [Fin.reduceEq, ↓reduceIte]
    have hdr13 := hy.mem_scale 2
    have hdr15 := QIvl.mem_const 0
    have hdr16 := (hz1.mem_sub hz6).mem_scale (2 * 0)
    have hdr35 := hy.mem_scale 2
    have hdr56 := (hz5.mem_sub hz6).mem_scale (2 * 0)
    have hdlam := (((hd13.mem_scale 2).mem_mul hdr13).mem_add ((hd15.mem_scale m50Q).mem_mul hdr15)).mem_add
      ((hd16.mem_scale m50Q).mem_mul hdr16)
    have h := ((((((hi15.mem_scale (2 * 0)).mem_add ((((hz5.mem_sub hz1).mem_scale 2).mem_mul hd15).mem_mul hdr15)).mem_add
      ((hi35.mem_scale (2 * 0)).mem_add ((((hz5.mem_sub hz2).mem_scale 2).mem_mul hd35).mem_mul hdr35))).mem_add
      ((hi56.mem_scale (m50Q * 0)).mem_add ((((hz5.mem_sub hz6).mem_scale m50Q).mem_mul hd56).mem_mul hdr56))).mem_sub
      (hdlam.mem_mul hz5)).mem_sub (QIvl.mem_const 0))
    exact h.congr (by unfold m50Q m50R; push_cast; ring)
  | 1 =>
    dsimp only [c2v50JacIvlCore, c2v50JacCore, c2vDr13Ivl, c2vDr15Ivl, c2vDr35Ivl, c2vDz16Q, c2vDz56Q, c2vDz51Q, c2vDz52Q]
    simp only [Fin.reduceEq, ↓reduceIte]
    have hdr13 := (hz1.mem_sub hz2).mem_scale 2
    have hdr15 := (hz1.mem_sub hz5).mem_scale 2
    have hdr16 := (hz1.mem_sub hz6).mem_scale (2 * 101)
    have hdr35 := QIvl.mem_const 0
    have hdr56 := (hz5.mem_sub hz6).mem_scale (2 * 100)
    have hdlam := (((hd13.mem_scale 2).mem_mul hdr13).mem_add ((hd15.mem_scale m50Q).mem_mul hdr15)).mem_add
      ((hd16.mem_scale m50Q).mem_mul hdr16)
    have h := ((((((hi15.mem_scale (2 * -1)).mem_add ((((hz5.mem_sub hz1).mem_scale 2).mem_mul hd15).mem_mul hdr15)).mem_add
      ((hi35.mem_scale (2 * 0)).mem_add ((((hz5.mem_sub hz2).mem_scale 2).mem_mul hd35).mem_mul hdr35))).mem_add
      ((hi56.mem_scale (m50Q * 100)).mem_add ((((hz5.mem_sub hz6).mem_scale m50Q).mem_mul hd56).mem_mul hdr56))).mem_sub
      (hdlam.mem_mul hz5)).mem_sub (QIvl.mem_const 0))
    exact h.congr (by unfold m50Q m50R; push_cast; ring)
  | 2 =>
    dsimp only [c2v50JacIvlCore, c2v50JacCore, c2vDr13Ivl, c2vDr15Ivl, c2vDr35Ivl, c2vDz16Q, c2vDz56Q, c2vDz51Q, c2vDz52Q]
    simp only [Fin.reduceEq, ↓reduceIte]
    have hdr13 := (hz1.mem_sub hz2).mem_scale (-2)
    have hdr15 := QIvl.mem_const 0
    have hdr16 := (hz1.mem_sub hz6).mem_scale (2 * 100)
    have hdr35 := (hz2.mem_sub hz5).mem_scale 2
    have hdr56 := (hz5.mem_sub hz6).mem_scale (2 * 100)
    have hdlam := (((hd13.mem_scale 2).mem_mul hdr13).mem_add ((hd15.mem_scale m50Q).mem_mul hdr15)).mem_add
      ((hd16.mem_scale m50Q).mem_mul hdr16)
    have h := ((((((hi15.mem_scale (2 * 0)).mem_add ((((hz5.mem_sub hz1).mem_scale 2).mem_mul hd15).mem_mul hdr15)).mem_add
      ((hi35.mem_scale (2 * -1)).mem_add ((((hz5.mem_sub hz2).mem_scale 2).mem_mul hd35).mem_mul hdr35))).mem_add
      ((hi56.mem_scale (m50Q * 100)).mem_add ((((hz5.mem_sub hz6).mem_scale m50Q).mem_mul hd56).mem_mul hdr56))).mem_sub
      (hdlam.mem_mul hz5)).mem_sub (QIvl.mem_const 0))
    exact h.congr (by unfold m50Q m50R; push_cast; ring)
  | 3 =>
    dsimp only [c2v50JacIvlCore, c2v50JacCore, c2vDr13Ivl, c2vDr15Ivl, c2vDr35Ivl, c2vDz16Q, c2vDz56Q, c2vDz51Q, c2vDz52Q]
    simp only [Fin.reduceEq, ↓reduceIte]
    have hdr13 := QIvl.mem_const 0
    have hdr15 := (hz1.mem_sub hz5).mem_scale (-2)
    have hdr16 := (hz1.mem_sub hz6).mem_scale (2 * 1)
    have hdr35 := (hz2.mem_sub hz5).mem_scale (-2)
    have hdr56 := (hz5.mem_sub hz6).mem_scale (2 * 2)
    have hdlam := (((hd13.mem_scale 2).mem_mul hdr13).mem_add ((hd15.mem_scale m50Q).mem_mul hdr15)).mem_add
      ((hd16.mem_scale m50Q).mem_mul hdr16)
    have h := ((((((hi15.mem_scale (2 * 1)).mem_add ((((hz5.mem_sub hz1).mem_scale 2).mem_mul hd15).mem_mul hdr15)).mem_add
      ((hi35.mem_scale (2 * 1)).mem_add ((((hz5.mem_sub hz2).mem_scale 2).mem_mul hd35).mem_mul hdr35))).mem_add
      ((hi56.mem_scale (m50Q * 2)).mem_add ((((hz5.mem_sub hz6).mem_scale m50Q).mem_mul hd56).mem_mul hdr56))).mem_sub
      (hdlam.mem_mul hz5)).mem_sub hlam)
    exact h.congr (by unfold m50Q m50R; push_cast; ring)

lemma c2v50JacIvlCore_sound
    {y z1 z2 z5 z6 i13 i15 i16 i35 i36 i56 d13 d15 d16 d35 d36 d56 lam : ℝ}
    {yI z1I z2I z5I z6I i13I i15I i16I i35I i36I i56I d13I d15I d16I d35I d36I d56I lamI : QIvl}
    (hy_pos : 0 < yI.lo)
    (hy : yI.Mem y) (hz1 : z1I.Mem z1) (hz2 : z2I.Mem z2) (hz5 : z5I.Mem z5) (hz6 : z6I.Mem z6)
    (hi13 : i13I.Mem i13) (hi15 : i15I.Mem i15) (hi16 : i16I.Mem i16)
    (hi35 : i35I.Mem i35) (hi36 : i36I.Mem i36) (hi56 : i56I.Mem i56)
    (hd13 : d13I.Mem d13) (hd15 : d15I.Mem d15) (hd16 : d16I.Mem d16)
    (hd35 : d35I.Mem d35) (hd36 : d36I.Mem d36) (hd56 : d56I.Mem d56)
    (hlam : lamI.Mem lam) (i j : Fin 4) :
    (c2v50JacIvlCore yI z1I z2I z5I z6I i13I i15I i16I i35I i36I i56I
        d13I d15I d16I d35I d36I d56I lamI i j).Mem
      (c2v50JacCore y z1 z2 z5 z6 i13 i15 i16 i35 i36 i56
        d13 d15 d16 d35 d36 d56 lam i j) := by
  fin_cases i
  · exact c2v50JacIvlCore_sound0 hy_pos hy hz1 hz2 hz5 hz6 hi13 hi35 hi36 hd13 hd15 hd16 hd35 hd36 hlam j
  · exact c2v50JacIvlCore_sound1 hy hz1 hz2 hz5 hz6 hi13 hi15 hi16 hd13 hd15 hd16 hlam j
  · exact c2v50JacIvlCore_sound2 hy hz1 hz2 hz5 hz6 hi13 hi35 hi36 hd13 hd15 hd16 hd35 hd36 hlam j
  · exact c2v50JacIvlCore_sound3 hy hz1 hz2 hz5 hz6 hi15 hi35 hi56 hd13 hd15 hd16 hd35 hd56 hlam j

/-- Soundness of `c2v50JacIvl`. -/
lemma c2v50JacIvl_sound {v : Fin 4 → ℝ} {yI z1I z2I z5I : QIvl} {ic : Fin 6 → QIvl}
    (hy_pos : 0 < yI.lo)
    (hy : yI.Mem (v 0)) (hz1 : z1I.Mem (v 1)) (hz2 : z2I.Mem (v 2)) (hz5 : z5I.Mem (v 3))
    (hr_pos : ∀ k : Fin 6, 0 < (c2v50DistIvls yI z1I z2I z5I k).lo)
    (hic_pos : ∀ k : Fin 6, 0 < (ic k).lo)
    (hic0 : (ic 0).Mem (invCube (1 + (v 0) ^ 2 + (v 1 - v 2) ^ 2)))
    (hic1 : (ic 1).Mem (invCube (1 + (v 1 - v 3) ^ 2)))
    (hic2 : (ic 2).Mem (invCube (1 + (v 1 - (-100 * v 1 - 100 * v 2 - v 3)) ^ 2)))
    (hic3 : (ic 3).Mem (invCube ((v 0) ^ 2 + (v 2 - v 3) ^ 2)))
    (hic4 : (ic 4).Mem (invCube ((v 0) ^ 2 + (v 2 - (-100 * v 1 - 100 * v 2 - v 3)) ^ 2)))
    (hic5 : (ic 5).Mem (invCube ((v 3 - (-100 * v 1 - 100 * v 2 - v 3)) ^ 2)))
    (i j : Fin 4) :
    (c2v50JacIvl yI z1I z2I z5I ic i j).Mem (c2v50Jac v i j) := by
  have ⟨hr0, hr1, hr2, hr3, hr4, hr5⟩ := c2v50DistIvls_sound hy hz1 hz2 hz5
  have hz6 : ((z1I.scale (-100)).sub ((z2I.scale 100).add z5I)).Mem (-100 * v 1 - 100 * v 2 - v 3) :=
    ((hz1.mem_scale (-100)).mem_sub ((hz2.mem_scale 100).mem_add hz5)).congr (by push_cast; ring)
  have hlam : ((((QIvl.const (1 / 4)).add ((ic 0).scale 2)).add ((ic 1).scale m50Q)).add ((ic 2).scale m50Q)).Mem
      (1 / 4 + 2 * invCube (1 + (v 0) ^ 2 + (v 1 - v 2) ^ 2)
        + m50R * invCube (1 + (v 1 - v 3) ^ 2)
        + m50R * invCube (1 + (v 1 - (-100 * v 1 - 100 * v 2 - v 3)) ^ 2)) :=
    ((((QIvl.mem_const (1 / 4)).mem_add (hic0.mem_scale 2)).mem_add (hic1.mem_scale m50Q)).mem_add
      (hic2.mem_scale m50Q)).congr (by unfold m50Q m50R; push_cast; ring)
  exact c2v50JacIvlCore_sound hy_pos hy hz1 hz2 hz5 hz6 hic0 hic1 hic2 hic3 hic4 hic5
    (QIvl.mem_dInvCube hr0 hic0 (hr_pos 0) (hic_pos 0))
    (QIvl.mem_dInvCube hr1 hic1 (hr_pos 1) (hic_pos 1))
    (QIvl.mem_dInvCube hr2 hic2 (hr_pos 2) (hic_pos 2))
    (QIvl.mem_dInvCube hr3 hic3 (hr_pos 3) (hic_pos 3))
    (QIvl.mem_dInvCube hr4 hic4 (hr_pos 4) (hic_pos 4))
    (QIvl.mem_dInvCube hr5 hic5 (hr_pos 5) (hic_pos 5))
    hlam i j

/-! ## Section 4: Master Single-Call Certification Theorem `certify_c2v50_root` -/

/-- Purely rational certificate bundling a center `x0`, radius `δ`, approximate inverse `A`,
approximate Jacobian `B0`, and `invCube` enclosures at `x0` (`ic0`) and on the box (`icB`). -/
structure C2v50Cert where
  x0 : Fin 4 → ℚ
  δ : ℚ
  A : Fin 4 → Fin 4 → ℚ
  B0 : Fin 4 → Fin 4 → ℚ
  ic0 : Fin 6 → QIvl
  icB : Fin 6 → QIvl

/-- Named helpers on `C2v50Cert` so `valid` and `certify_c2v50_root` unify in O(1). -/
def C2v50Cert.x0I (C : C2v50Cert) (k : Fin 4) : QIvl := QIvl.const (C.x0 k)
def C2v50Cert.bI (C : C2v50Cert) (k : Fin 4) : QIvl := ⟨C.x0 k - C.δ, C.x0 k + C.δ⟩
def C2v50Cert.r0 (C : C2v50Cert) : Fin 6 → QIvl := c2v50DistIvls (C.x0I 0) (C.x0I 1) (C.x0I 2) (C.x0I 3)
def C2v50Cert.rB (C : C2v50Cert) : Fin 6 → QIvl := c2v50DistIvls (C.bI 0) (C.bI 1) (C.bI 2) (C.bI 3)
def C2v50Cert.FI0 (C : C2v50Cert) (k : Fin 4) : QIvl := c2v50FIvl (C.x0I 0) (C.x0I 1) (C.x0I 2) (C.x0I 3) C.ic0 k
def C2v50Cert.JB (C : C2v50Cert) (i j : Fin 4) : QIvl := c2v50JacIvl (C.bI 0) (C.bI 1) (C.bI 2) (C.bI 3) C.icB i j

/-- Purely rational decidable checkable predicate for `C2v50Cert` (zero `native_decide`!). -/
def C2v50Cert.valid (C : C2v50Cert) : Prop :=
  0 < C.δ ∧
  0 < (C.bI 0).lo ∧
  (∀ k : Fin 6, 0 < (C.r0 k).lo ∧ 0 < (C.ic0 k).lo ∧ 0 < (C.ic0 k).hi ∧
      (C.ic0 k).lo ^ 2 * (C.r0 k).hi ^ 3 ≤ 1 ∧ 1 ≤ (C.ic0 k).hi ^ 2 * (C.r0 k).lo ^ 3) ∧
  (∀ k : Fin 6, 0 < (C.rB k).lo ∧ 0 < (C.icB k).lo ∧ 0 < (C.icB k).hi ∧
      (C.icB k).lo ^ 2 * (C.rB k).hi ^ 3 ≤ 1 ∧ 1 ≤ (C.icB k).hi ^ 2 * (C.rB k).lo ^ 3) ∧
  (∀ i : Fin 4,
      ((((C.FI0 0).scale (C.A i 0)).add ((C.FI0 1).scale (C.A i 1))).add
        (((C.FI0 2).scale (C.A i 2)).add ((C.FI0 3).scale (C.A i 3)))).absMax ≤ C.δ / 2) ∧
  (∀ i : Fin 4,
      (∑ j : Fin 4,
        ((QIvl.const (if i = j then (1 : ℚ) else 0)).sub
          ((((C.JB 0 j).scale (C.A i 0)).add ((C.JB 1 j).scale (C.A i 1))).add
            (((C.JB 2 j).scale (C.A i 2)).add ((C.JB 3 j).scale (C.A i 3))))).absMax) ≤ 1 / 2) ∧
  (∀ i : Fin 4,
      (∑ j : Fin 4,
        |(if i = j then (1 : ℚ) else 0) - ∑ k : Fin 4, C.B0 i k * C.A k j|) ≤ 1 / 2)

instance (C : C2v50Cert) : Decidable C.valid := by
  unfold C2v50Cert.valid; infer_instance

lemma cert_cent_ok (C : C2v50Cert)
    (hδ : 0 < C.δ) (hyB_pos : 0 < (C.bI 0).lo)
    (hr0_all : ∀ k : Fin 6, 0 < (C.r0 k).lo ∧ 0 < (C.ic0 k).lo ∧ 0 < (C.ic0 k).hi ∧
      (C.ic0 k).lo ^ 2 * (C.r0 k).hi ^ 3 ≤ 1 ∧ 1 ≤ (C.ic0 k).hi ^ 2 * (C.r0 k).lo ^ 3)
    (hcent : ∀ i : Fin 4,
      ((((C.FI0 0).scale (C.A i 0)).add ((C.FI0 1).scale (C.A i 1))).add
        (((C.FI0 2).scale (C.A i 2)).add ((C.FI0 3).scale (C.A i 3)))).absMax ≤ C.δ / 2)
    {x0 : Fin 4 → ℝ} (hx0 : ∀ k : Fin 4, (C.x0I k).Mem (x0 k)) (i : Fin 4) :
    |∑ k : Fin 4, (C.A i k : ℝ) * c2v50F x0 k| ≤ (C.δ : ℝ) / 2 := by
  have ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ :=
    c2v50DistIvls_sound (v := x0) (hx0 0) (hx0 1) (hx0 2) (hx0 3)
  have hic0 := QIvl.mem_invCube hd0 (hr0_all 0).1 (hr0_all 0).2.1 (hr0_all 0).2.2.1 (hr0_all 0).2.2.2.1 (hr0_all 0).2.2.2.2
  have hic1 := QIvl.mem_invCube hd1 (hr0_all 1).1 (hr0_all 1).2.1 (hr0_all 1).2.2.1 (hr0_all 1).2.2.2.1 (hr0_all 1).2.2.2.2
  have hic2 := QIvl.mem_invCube hd2 (hr0_all 2).1 (hr0_all 2).2.1 (hr0_all 2).2.2.1 (hr0_all 2).2.2.2.1 (hr0_all 2).2.2.2.2
  have hic3 := QIvl.mem_invCube hd3 (hr0_all 3).1 (hr0_all 3).2.1 (hr0_all 3).2.2.1 (hr0_all 3).2.2.2.1 (hr0_all 3).2.2.2.2
  have hic4 := QIvl.mem_invCube hd4 (hr0_all 4).1 (hr0_all 4).2.1 (hr0_all 4).2.2.1 (hr0_all 4).2.2.2.1 (hr0_all 4).2.2.2.2
  have hic5 := QIvl.mem_invCube hd5 (hr0_all 5).1 (hr0_all 5).2.1 (hr0_all 5).2.2.1 (hr0_all 5).2.2.2.1 (hr0_all 5).2.2.2.2
  have hy0_pos : 0 < (C.x0I 0).lo :=
    lt_trans hyB_pos (sub_lt_self (C.x0 0) hδ)
  have hF : ∀ k : Fin 4, (C.FI0 k).Mem (c2v50F x0 k) :=
    fun k => c2v50FIvl_sound (v := x0) hy0_pos (hx0 0) (hx0 1) (hx0 2) (hx0 3) hic0 hic1 hic2 hic3 hic4 hic5 k
  have hsum_mem := (((hF 0).mem_scale (C.A i 0)).mem_add ((hF 1).mem_scale (C.A i 1))).mem_add
    (((hF 2).mem_scale (C.A i 2)).mem_add ((hF 3).mem_scale (C.A i 3)))
  have hsum_eq : ∑ k : Fin 4, (C.A i k : ℝ) * c2v50F x0 k =
      ((C.A i 0 : ℝ) * c2v50F x0 0 + (C.A i 1 : ℝ) * c2v50F x0 1) +
      ((C.A i 2 : ℝ) * c2v50F x0 2 + (C.A i 3 : ℝ) * c2v50F x0 3) := by
    rw [Fin.sum_univ_four, add_assoc]
  rw [hsum_eq]
  have habs := QIvl.abs_le_absMax hsum_mem
  have h2 := Rat.cast_le (K := ℝ).mpr (hcent i)
  rw [Rat.cast_div, Rat.cast_ofNat] at h2
  exact le_trans habs h2

lemma cert_contr_ok (C : C2v50Cert)
    (hyB_pos : 0 < (C.bI 0).lo)
    (hrB_all : ∀ k : Fin 6, 0 < (C.rB k).lo ∧ 0 < (C.icB k).lo ∧ 0 < (C.icB k).hi ∧
      (C.icB k).lo ^ 2 * (C.rB k).hi ^ 3 ≤ 1 ∧ 1 ≤ (C.icB k).hi ^ 2 * (C.rB k).lo ^ 3)
    (hcontr_q : ∀ i : Fin 4,
      (∑ j : Fin 4,
        ((QIvl.const (if i = j then (1 : ℚ) else 0)).sub
          ((((C.JB 0 j).scale (C.A i 0)).add ((C.JB 1 j).scale (C.A i 1))).add
            (((C.JB 2 j).scale (C.A i 2)).add ((C.JB 3 j).scale (C.A i 3))))).absMax) ≤ 1 / 2)
    {x : Fin 4 → ℝ} (hb : ∀ k : Fin 4, (C.bI k).Mem (x k)) (i : Fin 4) :
    ∑ j : Fin 4, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 4, (C.A i k : ℝ) * c2v50Jac x k j| ≤ 1 / 2 := by
  have ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := c2v50DistIvls_sound (hb 0) (hb 1) (hb 2) (hb 3)
  have hic0 := QIvl.mem_invCube hd0 (hrB_all 0).1 (hrB_all 0).2.1 (hrB_all 0).2.2.1 (hrB_all 0).2.2.2.1 (hrB_all 0).2.2.2.2
  have hic1 := QIvl.mem_invCube hd1 (hrB_all 1).1 (hrB_all 1).2.1 (hrB_all 1).2.2.1 (hrB_all 1).2.2.2.1 (hrB_all 1).2.2.2.2
  have hic2 := QIvl.mem_invCube hd2 (hrB_all 2).1 (hrB_all 2).2.1 (hrB_all 2).2.2.1 (hrB_all 2).2.2.2.1 (hrB_all 2).2.2.2.2
  have hic3 := QIvl.mem_invCube hd3 (hrB_all 3).1 (hrB_all 3).2.1 (hrB_all 3).2.2.1 (hrB_all 3).2.2.2.1 (hrB_all 3).2.2.2.2
  have hic4 := QIvl.mem_invCube hd4 (hrB_all 4).1 (hrB_all 4).2.1 (hrB_all 4).2.2.1 (hrB_all 4).2.2.2.1 (hrB_all 4).2.2.2.2
  have hic5 := QIvl.mem_invCube hd5 (hrB_all 5).1 (hrB_all 5).2.1 (hrB_all 5).2.2.1 (hrB_all 5).2.2.2.1 (hrB_all 5).2.2.2.2
  have hJ : ∀ r c : Fin 4, (C.JB r c).Mem (c2v50Jac x r c) :=
    fun r c => c2v50JacIvl_sound hyB_pos (hb 0) (hb 1) (hb 2) (hb 3)
      (fun k => (hrB_all k).1) (fun k => (hrB_all k).2.1) hic0 hic1 hic2 hic3 hic4 hic5 r c
  have hterm : ∀ j : Fin 4,
      |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 4, (C.A i k : ℝ) * c2v50Jac x k j| ≤
      ((((QIvl.const (if i = j then (1 : ℚ) else 0)).sub
        ((((C.JB 0 j).scale (C.A i 0)).add ((C.JB 1 j).scale (C.A i 1))).add
          (((C.JB 2 j).scale (C.A i 2)).add ((C.JB 3 j).scale (C.A i 3))))).absMax : ℚ) : ℝ) := by
    intro j
    have hsum := (((hJ 0 j).mem_scale (C.A i 0)).mem_add ((hJ 1 j).mem_scale (C.A i 1))).mem_add
      (((hJ 2 j).mem_scale (C.A i 2)).mem_add ((hJ 3 j).mem_scale (C.A i 3)))
    have hdel : (QIvl.const (if i = j then (1 : ℚ) else 0)).Mem (if i = j then (1 : ℝ) else 0) := by
      split_ifs
      · exact (QIvl.mem_const 1).congr (by push_cast; rfl)
      · exact (QIvl.mem_const 0).congr (by push_cast; rfl)
    have hdiff := hdel.mem_sub hsum
    have heq : (if i = j then (1 : ℝ) else 0) - ∑ k : Fin 4, (C.A i k : ℝ) * c2v50Jac x k j =
        (if i = j then (1 : ℝ) else 0) -
        (((C.A i 0 : ℝ) * c2v50Jac x 0 j + (C.A i 1 : ℝ) * c2v50Jac x 1 j) +
         ((C.A i 2 : ℝ) * c2v50Jac x 2 j + (C.A i 3 : ℝ) * c2v50Jac x 3 j)) := by
      rw [Fin.sum_univ_four]; ring
    rw [heq]
    exact QIvl.abs_le_absMax hdiff
  have hqR := Rat.cast_le (K := ℝ).mpr (hcontr_q i)
  rw [Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hqR
  exact le_trans (Finset.sum_le_sum fun j _ => hterm j) hqR

lemma cert_inv_ok (C : C2v50Cert)
    (hinv_q : ∀ i : Fin 4,
      (∑ j : Fin 4, |(if i = j then (1 : ℚ) else 0) - ∑ k : Fin 4, C.B0 i k * C.A k j|) ≤ 1 / 2)
    (i : Fin 4) :
    ∑ j : Fin 4, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 4, (C.B0 i k : ℝ) * (C.A k j : ℝ)| ≤ 1 / 2 := by
  have h1 := Rat.cast_le (K := ℝ).mpr (hinv_q i)
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h1
  have h2 : ∑ j : Fin 4, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 4, (C.B0 i k : ℝ) * (C.A k j : ℝ)| =
      ((∑ j : Fin 4, |(if i = j then (1 : ℚ) else 0) - ∑ k : Fin 4, C.B0 i k * C.A k j| : ℚ) : ℝ) := by
    simp only [Rat.cast_sum, Rat.cast_abs, Rat.cast_sub, Rat.cast_mul]
    apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
  rw [h2]; exact h1

/-- **Master 4D Certification Theorem (`certify_c2v50_root`):**
Any valid rational certificate `C : C2v50Cert` produces an exact `C2vCentralConfig6 1 1 (1/50) (1/50)`
whose coordinates lie strictly inside `closedBox (fun k => (C.x0 k : ℝ)) (C.δ : ℝ)`. -/
theorem certify_c2v50_root (C : C2v50Cert) (h : C.valid) :
    ∃ cfg : C2vCentralConfig6 1 1 m50R m50R,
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
    have hlo : (0 : ℝ) < ((C.bI 0).lo : ℝ) := Rat.cast_pos.mpr hyB_pos
    exact lt_of_lt_of_le hlo (hbox_mem x hx 0).1
  have hbox_56_ne : ∀ x ∈ closedBox x0R δR,
      x 3 - (-100 * x 1 - 100 * x 2 - x 3) ≠ 0 := by
    intro x hx
    have ⟨_, _, _, _, _, hr5⟩ := c2v50DistIvls_sound
      (hbox_mem x hx 0) (hbox_mem x hx 1) (hbox_mem x hx 2) (hbox_mem x hx 3)
    have hpos5 : (0 : ℝ) < ((C.rB 5).lo : ℝ) := Rat.cast_pos.mpr (hrB_all 5).1
    have hsq_pos : 0 < (x 3 - (-100 * x 1 - 100 * x 2 - x 3)) ^ 2 := lt_of_lt_of_le hpos5 hr5.1
    intro heq
    rw [heq, zero_pow (by decide : 2 ≠ 0)] at hsq_pos
    exact lt_irrefl 0 hsq_pos
  have hres := banach_krawczyk_fin c2v50F c2v50Jac x0R δR hδR
    (fun i j => (C.A i j : ℝ)) (fun i j => (C.B0 i j : ℝ))
    (fun x hx y hy i t ht =>
      let seg : Fin 4 → ℝ := fun j => x j + t * (y j - x j)
      let hpt : seg ∈ closedBox x0R δR := closedBox_convex_seg hx hy ht.1 ht.2
      c2v50_hasDerivAt_seg x y t (hbox_y_pos seg hpt) (hbox_56_ne seg hpt) i)
    (fun i => cert_cent_ok C hδ hyB_pos hr0_all hcent (fun k => QIvl.mem_const (C.x0 k)) i)
    (fun x hx i => cert_contr_ok C hyB_pos hrB_all hcontr_q (hbox_mem x hx) i)
    (fun i => cert_inv_ok C hinv_q i)
  rcases hres with ⟨xstar, hxstar_box, hxstar_zero⟩
  have hsep : xstar 3 ≠ z6Of 1 1 m50R m50R (xstar 1) (xstar 2) (xstar 3) := by
    rw [z6Of_50]; exact sub_ne_zero.mp (hbox_56_ne xstar hxstar_box)
  have hF0 : c2vF0 1 1 m50R m50R (xstar 0) (xstar 1) (xstar 2) (xstar 3) = 0 := congrFun hxstar_zero 0
  have hF1 : c2vF1 1 1 m50R m50R (xstar 0) (xstar 1) (xstar 2) (xstar 3) = 0 := congrFun hxstar_zero 1
  have hF2 : c2vF2 1 1 m50R m50R (xstar 0) (xstar 1) (xstar 2) (xstar 3) = 0 := congrFun hxstar_zero 2
  have hF3 : c2vF3 1 1 m50R m50R (xstar 0) (xstar 1) (xstar 2) (xstar 3) = 0 := congrFun hxstar_zero 3
  exact ⟨⟨xstar 0, xstar 1, xstar 2, xstar 3, hbox_y_pos xstar hxstar_box, hsep, hF0, hF1, hF2, hF3⟩,
    hxstar_box 0, hxstar_box 1, hxstar_box 2, hxstar_box 3⟩

end Spatial6C2v
