import Spatial6C2v.IntervalCert
import Spatial6C2v.OctahedronPitchfork

/-!
# Machine-Certified 31 Strictly 3D $C_{2v}$ 6-Body Central Configurations at `m = 1/50`

Certifies all 11 geometric classes at `(m1, m2, m5, m6) = (1, 1, 1/50, 1/50)`:
- Class 10 ($D_{4h}$, orbit size 1) via `d4h_exists_unique` + 1D IVT bracket;
- Classes 1–5 (pure $C_{2v}$, orbit size 4 each = 20 roots), Classes 6–8 ($D_{2d}$, orbit size 2 each = 6 roots),
  and Classes 9 & 11 ($C_{4v}$, orbit size 2 each = 4 roots) via `certify_c2v50_root` + exact symmetry actions
  `swapPoles` and `swapPairs`.
- Proves all 31 configurations are strictly 3D, pairwise distinct modulo `z ↦ -z` across all
  `C(31, 2) = 465` pairs, and simultaneously satisfy all 18 Cartesian Newtonian equations.
Zero `sorry`, zero `admit`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace Spatial6C2v

/-! ## Section 1: Sound 4D Box Enclosures & Pairwise `DistinctModZ` Checker -/

structure Box4 where
  yI : QIvl
  z1I : QIvl
  z2I : QIvl
  z5I : QIvl

def Box4.Enc (c : C2vCentralConfig6 1 1 m50R m50R) (b : Box4) : Prop :=
  b.yI.Mem c.y ∧ b.z1I.Mem c.z1 ∧ b.z2I.Mem c.z2 ∧ b.z5I.Mem c.z5

def Box4.ofCert (C : C2v50Cert) : Box4 :=
  ⟨⟨C.x0 0 - C.δ, C.x0 0 + C.δ⟩, ⟨C.x0 1 - C.δ, C.x0 1 + C.δ⟩,
   ⟨C.x0 2 - C.δ, C.x0 2 + C.δ⟩, ⟨C.x0 3 - C.δ, C.x0 3 + C.δ⟩⟩

def Box4.swapPoles (b : Box4) : Box4 :=
  ⟨b.yI, b.z1I, b.z2I, (b.z1I.scale (-100)).sub ((b.z2I.scale 100).add b.z5I)⟩

def Box4.swapPairs (b : Box4) : Box4 :=
  let invY : QIvl := ⟨1 / b.yI.hi, 1 / b.yI.lo⟩
  ⟨invY, b.z2I.mul invY, b.z1I.mul invY, b.z5I.mul invY⟩

lemma Box4.enc_of_cert {C : C2v50Cert} {c : C2vCentralConfig6 1 1 m50R m50R}
    (h0 : |c.y - (C.x0 0 : ℝ)| ≤ (C.δ : ℝ))
    (h1 : |c.z1 - (C.x0 1 : ℝ)| ≤ (C.δ : ℝ))
    (h2 : |c.z2 - (C.x0 2 : ℝ)| ≤ (C.δ : ℝ))
    (h3 : |c.z5 - (C.x0 3 : ℝ)| ≤ (C.δ : ℝ)) : (Box4.ofCert C).Enc c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Box4.ofCert, QIvl.Mem, Rat.cast_sub, Rat.cast_add]
    have hab := abs_le.mp h0; constructor <;> linarith [hab.1, hab.2]
  · simp only [Box4.ofCert, QIvl.Mem, Rat.cast_sub, Rat.cast_add]
    have hab := abs_le.mp h1; constructor <;> linarith [hab.1, hab.2]
  · simp only [Box4.ofCert, QIvl.Mem, Rat.cast_sub, Rat.cast_add]
    have hab := abs_le.mp h2; constructor <;> linarith [hab.1, hab.2]
  · simp only [Box4.ofCert, QIvl.Mem, Rat.cast_sub, Rat.cast_add]
    have hab := abs_le.mp h3; constructor <;> linarith [hab.1, hab.2]

lemma Box4.enc_swapPoles {c : C2vCentralConfig6 1 1 m50R m50R} {b : Box4}
    (h : b.Enc c) : b.swapPoles.Enc (c.swapPoles (by norm_num)) := by
  rcases h with ⟨hy, hz1, hz2, hz5⟩
  refine ⟨hy, hz1, hz2, ?_⟩
  have hz6 := (hz1.mem_scale (-100)).mem_sub ((hz2.mem_scale 100).mem_add hz5)
  change ((b.z1I.scale (-100)).sub ((b.z2I.scale 100).add b.z5I)).Mem (z6Of 1 1 m50R m50R c.z1 c.z2 c.z5)
  rw [z6Of_50]; simpa [sub_sub] using hz6

lemma Box4.enc_swapPairs {c : C2vCentralConfig6 1 1 m50R m50R} {b : Box4}
    (hy_pos : 0 < b.yI.lo) (h : b.Enc c) : b.swapPairs.Enc (c.swapPairs (by norm_num)) := by
  rcases h with ⟨hy, hz1, hz2, hz5⟩
  have hloR : (0 : ℝ) < (b.yI.lo : ℝ) := by exact_mod_cast hy_pos
  have hcy : 0 < c.y := lt_of_lt_of_le hloR hy.1
  have hinvY : (⟨1 / b.yI.hi, 1 / b.yI.lo⟩ : QIvl).Mem (1 / c.y) := by
    simp only [QIvl.Mem, Rat.cast_div, Rat.cast_one]
    constructor
    · exact one_div_le_one_div_of_le hcy hy.2
    · exact one_div_le_one_div_of_le hloR hy.1
  refine ⟨hinvY, ?_, ?_, ?_⟩
  · exact (hz2.mem_mul hinvY).congr (mul_one_div c.z2 c.y)
  · exact (hz1.mem_mul hinvY).congr (mul_one_div c.z1 c.y)
  · exact (hz5.mem_mul hinvY).congr (mul_one_div c.z5 c.y)

def QIvl.disj (a b : QIvl) : Bool :=
  decide (a.hi < b.lo) || decide (b.hi < a.lo)

lemma QIvl.ne_of_disj {x y : ℝ} {a b : QIvl}
    (hx : a.Mem x) (hy : b.Mem y) (hd : a.disj b = true) : x ≠ y := by
  unfold QIvl.disj at hd
  rcases Bool.or_eq_true_iff.mp hd with h1 | h2
  · have hq : (a.hi : ℝ) < (b.lo : ℝ) := by exact_mod_cast of_decide_eq_true h1
    linarith [hx.2, hy.1]
  · have hq : (b.hi : ℝ) < (a.lo : ℝ) := by exact_mod_cast of_decide_eq_true h2
    linarith [hx.1, hy.2]

def Box4.disjointModZ (a b : Box4) : Bool :=
  (a.yI.disj b.yI || a.z1I.disj b.z1I || a.z2I.disj b.z2I || a.z5I.disj b.z5I) &&
  (a.yI.disj b.yI || a.z1I.disj b.z1I.neg || a.z2I.disj b.z2I.neg || a.z5I.disj b.z5I.neg)

lemma Box4.distinctModZ_of_disjoint {c1 c2 : C2vCentralConfig6 1 1 m50R m50R} {b1 b2 : Box4}
    (h1 : b1.Enc c1) (h2 : b2.Enc c2) (hd : b1.disjointModZ b2 = true) : c1.DistinctModZ c2 := by
  rcases h1 with ⟨hy1, hz11, hz21, hz51⟩
  rcases h2 with ⟨hy2, hz12, hz22, hz52⟩
  unfold Box4.disjointModZ at hd
  rcases Bool.and_eq_true_iff.mp hd with ⟨hdir, hneg⟩
  constructor
  · rcases Bool.or_eq_true_iff.mp hdir with h123 | h5
    · rcases Bool.or_eq_true_iff.mp h123 with h12 | h2'
      · rcases Bool.or_eq_true_iff.mp h12 with hy | hz1
        · exact Or.inl (QIvl.ne_of_disj hy1 hy2 hy)
        · exact Or.inr (Or.inl (QIvl.ne_of_disj hz11 hz12 hz1))
      · exact Or.inr (Or.inr (Or.inl (QIvl.ne_of_disj hz21 hz22 h2')))
    · exact Or.inr (Or.inr (Or.inr (QIvl.ne_of_disj hz51 hz52 h5)))
  · rcases Bool.or_eq_true_iff.mp hneg with h123 | h5
    · rcases Bool.or_eq_true_iff.mp h123 with h12 | h2'
      · rcases Bool.or_eq_true_iff.mp h12 with hy | hz1
        · exact Or.inl (QIvl.ne_of_disj hy1 hy2 hy)
        · exact Or.inr (Or.inl (QIvl.ne_of_disj hz11 hz12.mem_neg hz1))
      · exact Or.inr (Or.inr (Or.inl (QIvl.ne_of_disj hz21 hz22.mem_neg h2')))
    · exact Or.inr (Or.inr (Or.inr (QIvl.ne_of_disj hz51 hz52.mem_neg h5)))

/-! ## Section 2: Class 10 ($D_{4h}$ Square Bipyramid at `m = 1/50`) -/

def box_C10 : Box4 :=
  ⟨QIvl.const 1, QIvl.const 0, QIvl.const 0, ⟨125768 / 100000, 125769 / 100000⟩⟩

lemma exists_root_C10 : ∃ c : C2vCentralConfig6 1 1 m50R m50R, box_C10.Enc c := by
  have hlo_pos : (0 : ℝ) < 125768 / 100000 := by norm_num
  have hcont : ContinuousOn (d4hEq m50R) (Set.Icc (125768 / 100000) (125769 / 100000)) := by
    unfold d4hEq invCube
    have hsq : ContinuousOn (fun z : ℝ => 1 + z ^ 2) (Set.Icc (125768 / 100000) (125769 / 100000)) :=
      continuousOn_const.add (continuousOn_id.pow 2)
    have hsq_ne : ∀ z ∈ Set.Icc (125768 / 100000 : ℝ) (125769 / 100000), (1 : ℝ) + z ^ 2 ≠ 0 :=
      fun z _ => ne_of_gt (by positivity)
    have hpow : ContinuousOn (fun z : ℝ => (1 + z ^ 2) ^ (-(3 : ℝ) / 2))
        (Set.Icc (125768 / 100000) (125769 / 100000)) :=
      hsq.rpow_const fun z hz => Or.inl (hsq_ne z hz)
    apply ContinuousOn.sub
    · exact continuousOn_const.add (continuousOn_const.mul hpow)
    · apply ContinuousOn.add
      · refine continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 3)) fun z hz => ?_
        have hz0 : (0 : ℝ) < z := lt_of_lt_of_le hlo_pos hz.1
        have h4 : (4 : ℝ) ≠ 0 := by norm_num
        exact mul_ne_zero h4 (pow_ne_zero 3 hz0.ne')
      · exact continuousOn_const.mul hpow
  have hic2_lo : (3535533 / 10000000 : ℝ) ≤ invCube 2 :=
    invCube_lower (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hic2_hi : invCube 2 ≤ (3535534 / 10000000 : ℝ) :=
    invCube_upper (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hf_lo : d4hEq m50R (125768 / 100000) < 0 := by
    unfold d4hEq m50R
    have hic_lo : (2410607 / 10000000 : ℝ) ≤ invCube (1 + (125768 / 100000 : ℝ) ^ 2) :=
      invCube_lower (by positivity) le_rfl (by norm_num) (by norm_num)
    have hic_hi : invCube (1 + (125768 / 100000 : ℝ) ^ 2) ≤ (2410608 / 10000000 : ℝ) :=
      invCube_upper (by positivity) le_rfl (by norm_num) (by norm_num)
    linarith
  have hf_hi : 0 < d4hEq m50R (125769 / 100000) := by
    unfold d4hEq m50R
    have hic_lo : (2410572 / 10000000 : ℝ) ≤ invCube (1 + (125769 / 100000 : ℝ) ^ 2) :=
      invCube_lower (by positivity) le_rfl (by norm_num) (by norm_num)
    have hic_hi : invCube (1 + (125769 / 100000 : ℝ) ^ 2) ≤ (2410573 / 10000000 : ℝ) :=
      invCube_upper (by positivity) le_rfl (by norm_num) (by norm_num)
    linarith
  have h0 : (0 : ℝ) ∈ Set.Icc (d4hEq m50R (125768 / 100000)) (d4hEq m50R (125769 / 100000)) :=
    ⟨hf_lo.le, hf_hi.le⟩
  obtain ⟨z, hz, hzeq⟩ := intermediate_value_Icc (by norm_num : (125768 / 100000 : ℝ) ≤ 125769 / 100000) hcont h0
  have hz_pos : 0 < z := lt_of_lt_of_le hlo_pos hz.1
  refine ⟨d4hToC2v (by norm_num) hz_pos hzeq, ?_⟩
  refine ⟨QIvl.mem_const 1, QIvl.mem_const 0, QIvl.mem_const 0, ?_⟩
  simp only [box_C10, QIvl.Mem]; norm_num at hz ⊢; exact hz

/-! ## Section 3: Rational Certificates for Classes 1–9 and 11 (`C2v50Cert`) -/

def cert_C1 : C2v50Cert where
  x0 := ![(1955190943 / 2000000000), (1672117343 / 2500000000), (-3453757619 / 5000000000), (43854123 / 25000000)]
  δ := (1 / 1000000)
  A := ![![(-12273 / 10000), (40377 / 10000), (38673 / 10000), (309 / 10000)], ![(4751 / 10000), (26647 / 5000), (3049 / 400), (559 / 10000)], ![(-4747 / 10000), (-9619 / 2500), (-31167 / 5000), (-323 / 10000)], ![(503 / 2000), (1393 / 200), (23711 / 2500), (-209 / 250)]]
  B0 := ![![(-811 / 1000), (20929 / 10000), (21001 / 10000), (289 / 10000)], ![(-287 / 2000), (19211 / 10000), (11559 / 5000), (339 / 10000)], ![(1491 / 10000), (-13519 / 10000), (-17477 / 10000), (-87 / 5000)], ![(157 / 625), (519 / 400), (649 / 10000), (-5513 / 5000)]]
  ic0 := ![⟨(53909441 / 400000000), (673868013 / 5000000000)⟩, ⟨(2489021 / 8000000), (3111276251 / 10000000000)⟩, ⟨(231009073 / 250000000), (9240362921 / 10000000000)⟩, ⟨(34234907 / 625000000), (547758513 / 10000000000)⟩, ⟨(376395597 / 1250000000), (3011164777 / 10000000000)⟩, ⟨(4368990677 / 10000000000), (2184495339 / 5000000000)⟩]
  icB := ![⟨(134773 / 1000000), (67387 / 500000)⟩, ⟨(155563 / 500000), (311129 / 1000000)⟩, ⟨(115489 / 125000), (2888 / 3125)⟩, ⟨(2191 / 40000), (6847 / 125000)⟩, ⟨(301023 / 1000000), (30121 / 100000)⟩, ⟨(218349 / 500000), (437101 / 1000000)⟩]

def cert_C2 : C2v50Cert where
  x0 := ![(493247009247 / 500000000000), (-132162143919 / 200000000000), (695983316131 / 1000000000000), (-79603162959 / 50000000000)]
  δ := (1 / 10000000)
  A := ![![(-64323 / 50000), (-92243 / 100000), (-91347 / 100000), (93 / 50000)], ![(-9257 / 20000), (-19337 / 50000), (218777 / 100000), (-159 / 100000)], ![(46703 / 100000), (-1159 / 2000), (-321231 / 100000), (91 / 50000)], ![(-21053 / 100000), (3308397 / 100000), (1794223 / 50000), (-1609 / 5000)]]
  B0 := ![![(-39109 / 50000), (30793 / 50000), (59511 / 100000), (-419 / 100000)], ![(29 / 200), (-134571 / 100000), (-46663 / 50000), (219 / 100000)], ![(-13999 / 100000), (6767 / 25000), (-11861 / 100000), (-141 / 50000)], ![(-4767 / 25000), (-10856953 / 100000), (-10956271 / 100000), (-159677 / 50000)]]
  ic0 := ![⟨(26850268221 / 200000000000), (67125670553 / 500000000000)⟩, ⟨(391924871389 / 1000000000000), (39192487139 / 100000000000)⟩, ⟨(119355660563 / 500000000000), (238711321127 / 1000000000000)⟩, ⟨(12929093 / 200000000), (64645465001 / 1000000000000)⟩, ⟨(4552124093 / 100000000000), (45521240931 / 1000000000000)⟩, ⟨(27048706630811 / 1000000000000), (6762176657703 / 250000000000)⟩]
  icB := ![⟨(1342513 / 10000000), (671257 / 5000000)⟩, ⟨(3919247 / 10000000), (15677 / 40000)⟩, ⟨(1193521 / 5000000), (149199 / 625000)⟩, ⟨(323227 / 5000000), (129291 / 2000000)⟩, ⟨(455203 / 10000000), (227611 / 5000000)⟩, ⟨(67609467 / 2500000), (270536277 / 10000000)⟩]

def cert_C3 : C2v50Cert where
  x0 := ![(9899921 / 10000000), (69009229 / 100000000), (-33851859 / 50000000), (4665601 / 10000000)]
  δ := (1 / 100000)
  A := ![![(-1267 / 1000), (1057 / 1000), (453 / 500), (-13 / 500)], ![(61 / 125), (-239 / 100), (-1 / 250), (-9 / 125)], ![(-19 / 40), (1517 / 1000), (-453 / 500), (49 / 1000)], ![(-37 / 200), (-664 / 125), (209 / 200), (337 / 250)]]
  B0 := ![![(-789 / 1000), (-161 / 200), (-409 / 500), (-29 / 1000)], ![(-69 / 500), (-66 / 125), (-33 / 200), (-1 / 40)], ![(7 / 50), (-559 / 1000), (-953 / 1000), (7 / 1000)], ![(-763 / 1000), (-44 / 25), (-23 / 1000), (317 / 500)]]
  ic0 := ![⟨(13242091 / 100000000), (3310523 / 25000000)⟩, ⟨(92947293 / 100000000), (46473647 / 50000000)⟩, ⟨(5328261 / 100000000), (2664131 / 50000000)⟩, ⟨(28896463 / 100000000), (1806029 / 6250000)⟩, ⟨(31085599 / 100000000), (38857 / 125000)⟩, ⟨(8913583 / 100000000), (557099 / 6250000)⟩]
  icB := ![⟨(13241 / 100000), (13243 / 100000)⟩, ⟨(46473 / 50000), (92949 / 100000)⟩, ⟨(5317 / 100000), (267 / 5000)⟩, ⟨(5779 / 20000), (14449 / 50000)⟩, ⟨(3099 / 10000), (31181 / 100000)⟩, ⟨(8889 / 100000), (4469 / 50000)⟩]

def cert_C4 : C2v50Cert where
  x0 := ![(198538219 / 200000000), (6834862277 / 10000000000), (-3506993019 / 5000000000), (17795095403 / 10000000000)]
  δ := (1 / 1000000)
  A := ![![(-583 / 400), (-96437 / 10000), (-96263 / 10000), (-213 / 2000)], ![(3851 / 10000), (-61891 / 10000), (-89 / 25), (-591 / 10000)], ![(-2159 / 5000), (98 / 25), (6331 / 5000), (91 / 2000)], ![(37 / 1250), (-132199 / 10000), (-51083 / 5000), (-10653 / 10000)]]
  B0 := ![![(-493 / 625), (15703 / 5000), (6301 / 2000), (393 / 10000)], ![(-347 / 2500), (7029 / 10000), (10969 / 10000), (109 / 5000)], ![(1519 / 10000), (-758 / 625), (-3989 / 2500), (-161 / 10000)], ![(609 / 2500), (14981 / 5000), (8889 / 5000), (-10533 / 10000)]]
  ic0 := ![⟨(1296716863 / 10000000000), (20261201 / 156250000)⟩, ⟨(765474793 / 2500000000), (3061899173 / 10000000000)⟩, ⟨(714977893 / 1250000000), (1143964629 / 2000000000)⟩, ⟨(262054481 / 5000000000), (524108963 / 10000000000)⟩, ⟨(684526937 / 1250000000), (5476215497 / 10000000000)⟩, ⟨(905074381 / 5000000000), (1810148763 / 10000000000)⟩]
  icB := ![⟨(129671 / 1000000), (129673 / 1000000)⟩, ⟨(306189 / 1000000), (306191 / 1000000)⟩, ⟨(571821 / 1000000), (572143 / 1000000)⟩, ⟨(5241 / 100000), (13103 / 250000)⟩, ⟨(273731 / 500000), (273891 / 500000)⟩, ⟨(22619 / 125000), (181077 / 1000000)⟩]

def cert_C5 : C2v50Cert where
  x0 := ![(1553340306441 / 1562500000000), (34942756272017 / 50000000000000), (-70049228114003 / 100000000000000), (32812317660511 / 100000000000000)]
  δ := (1 / 100000000)
  A := ![![(-189741 / 500000), (24049769 / 1000000), (22855813 / 1000000), (-240453 / 1000000)], ![(1267281 / 1000000), (21550233 / 1000000), (11673043 / 500000), (-9131 / 62500)], ![(-1016869 / 1000000), (-907169 / 62500), (-3330319 / 200000), (39307 / 500000)], ![(-8940263 / 500000), (-66578643 / 125000), (-513450161 / 1000000), (3084167 / 1000000)]]
  B0 := ![![(-402753 / 500000), (3048193 / 1000000), (95219 / 31250), (157 / 40000)], ![(-33761 / 250000), (109459 / 500000), (295409 / 500000), (-7609 / 500000)], ![(162367 / 1000000), (-21501 / 40000), (-915827 / 1000000), (527 / 50000)], ![(-960969 / 1000000), (-34008119 / 1000000), (-16384077 / 500000), (-131599 / 250000)]]
  ic0 := ![⟨(12755122247269 / 100000000000000), (1275512224727 / 10000000000000)⟩, ⟨(82433930420111 / 100000000000000), (5152120651257 / 6250000000000)⟩, ⟨(21686715520071 / 50000000000000), (43373431040143 / 100000000000000)⟩, ⟨(8540180335789 / 25000000000000), (34160721343157 / 100000000000000)⟩, ⟨(69403094276853 / 100000000000000), (34701547138427 / 50000000000000)⟩, ⟨(836950672305527 / 100000000000000), (104618834038191 / 12500000000000)⟩]
  icB := ![⟨(12755121 / 100000000), (12755123 / 100000000)⟩, ⟨(10304241 / 12500000), (82433933 / 100000000)⟩, ⟨(43373301 / 100000000), (21686781 / 50000000)⟩, ⟨(34160719 / 100000000), (34160723 / 100000000)⟩, ⟨(13880583 / 20000000), (69403273 / 100000000)⟩, ⟨(418470187 / 50000000), (836960971 / 100000000)⟩]

def cert_C6 : C2v50Cert where
  x0 := ![1, (8538879 / 12500000), (-8538879 / 12500000), (-44703081 / 25000000)]
  δ := (1 / 100000)
  A := ![![(-166 / 125), (979 / 1000), (979 / 1000), 0], ![(481 / 1000), (-313 / 1000), (47 / 20), (23 / 1000)], ![(-471 / 1000), (-617 / 1000), (-3279 / 1000), (-23 / 1000)], ![(-299 / 250), (-631 / 500), (-4291 / 1000), (-967 / 1000)]]
  B0 := ![![(-759 / 1000), (-4 / 5), (-4 / 5), 0], ![(-139 / 1000), (-1467 / 1000), (-1081 / 1000), (-9 / 1000)], ![(33 / 250), (191 / 500), (-1 / 250), (9 / 1000)], ![(537 / 1000), (1207 / 1000), (302 / 125), (-1063 / 1000)]]
  ic0 := ![⟨(13152643 / 100000000), (3288161 / 25000000)⟩, ⟨(5278019 / 100000000), (263901 / 5000000)⟩, ⟨(15105373 / 50000000), (30210747 / 100000000)⟩, ⟨(15105373 / 50000000), (30210747 / 100000000)⟩, ⟨(5278019 / 100000000), (263901 / 5000000)⟩, ⟨(2186339 / 100000000), (109317 / 5000000)⟩]
  icB := ![⟨(411 / 3125), (6577 / 50000)⟩, ⟨(5277 / 100000), (5279 / 100000)⟩, ⟨(30119 / 100000), (15151 / 50000)⟩, ⟨(30209 / 100000), (30213 / 100000)⟩, ⟨(2633 / 50000), (529 / 10000)⟩, ⟨(1091 / 50000), (2191 / 100000)⟩]

def cert_C7 : C2v50Cert where
  x0 := ![1, (432038177 / 625000000), (-432038177 / 625000000), (-1149241911 / 2500000000)]
  δ := (1 / 1000000)
  A := ![![(-11413 / 10000), (18369 / 5000), (18369 / 5000), 0], ![(4301 / 10000), (28171 / 5000), (79037 / 10000), (957 / 10000)], ![(-3937 / 10000), (-42023 / 10000), (-32359 / 5000), (-957 / 10000)], ![(-9303 / 2500), (10279 / 1000), (741 / 250), (15813 / 10000)]]
  B0 := ![![(-8099 / 10000), (1039 / 500), (1039 / 500), 0], ![(-1371 / 10000), (493 / 250), (1463 / 625), (223 / 10000)], ![(1577 / 10000), (-2653 / 2000), (-2119 / 1250), (-223 / 10000)], ![(-2621 / 2000), (-54427 / 10000), (-17871 / 2500), (1323 / 2500)]]
  ic0 := ![⟨(40397741 / 312500000), (1292727713 / 10000000000)⟩, ⟨(1410647551 / 5000000000), (2821295103 / 10000000000)⟩, ⟨(1849280241 / 2000000000), (4623200603 / 5000000000)⟩, ⟨(1849280241 / 2000000000), (4623200603 / 5000000000)⟩, ⟨(1410647551 / 5000000000), (2821295103 / 10000000000)⟩, ⟨(12867544301 / 10000000000), (6433772151 / 5000000000)⟩]
  icB := ![⟨(16159 / 125000), (64637 / 500000)⟩, ⟨(17633 / 62500), (282131 / 1000000)⟩, ⟨(231129 / 250000), (231191 / 250000)⟩, ⟨(231159 / 250000), (231161 / 250000)⟩, ⟨(70511 / 250000), (56443 / 200000)⟩, ⟨(642953 / 500000), (1287603 / 1000000)⟩]

def cert_C8 : C2v50Cert where
  x0 := ![1, (4391572449789 / 6250000000000), (-4391572449789 / 6250000000000), (-5873331691439 / 25000000000000)]
  δ := (1 / 100000000)
  A := ![![(-526481 / 125000), (-82307471 / 1000000), (-82307471 / 1000000), 0], ![(-914883 / 1000000), (-21859863 / 500000), (-163753 / 4000), (-20831 / 500000)], ![(49979 / 500000), (21061441 / 1000000), (3655993 / 200000), (20831 / 500000)], ![(42025361 / 1000000), (67828567 / 62500), (5439321 / 5000), (-28011 / 25000)]]
  B0 := ![![(-399493 / 500000), (72559 / 25000), (72559 / 25000), 0], ![(-133839 / 1000000), (1451717 / 1000000), (912111 / 500000), (13851 / 1000000)], ![(6503 / 40000), (-1600237 / 1000000), (-1972741 / 1000000), (-13851 / 1000000)], ![(-1756103 / 1000000), (-3871837 / 100000), (-19792571 / 500000), (-14449 / 15625)]]
  ic0 := ![⟨(1577336907389 / 12500000000000), (12618695259113 / 100000000000000)⟩, ⟨(38822827931803 / 100000000000000), (9705706982951 / 25000000000000)⟩, ⟨(18580717917553 / 25000000000000), (74322871670213 / 100000000000000)⟩, ⟨(18580717917553 / 25000000000000), (74322871670213 / 100000000000000)⟩, ⟨(38822827931803 / 100000000000000), (9705706982951 / 25000000000000)⟩, ⟨(963998715407907 / 100000000000000), (240999678851977 / 25000000000000)⟩]
  icB := ![⟨(6309347 / 50000000), (1577337 / 12500000)⟩, ⟨(19411413 / 50000000), (3882283 / 10000000)⟩, ⟨(37161349 / 50000000), (14864609 / 20000000)⟩, ⟨(18580717 / 25000000), (18580719 / 25000000)⟩, ⟨(38822709 / 100000000), (19411473 / 50000000)⟩, ⟨(481993141 / 50000000), (964011149 / 100000000)⟩]

def cert_C9 : C2v50Cert where
  x0 := ![1, (-622753 / 100000000), (-622753 / 100000000), (24990873 / 20000000)]
  δ := (1 / 100000)
  A := ![![(-613 / 500), (-1 / 50), (1 / 50), 0], ![(-1 / 125), (1283 / 1000), (-237 / 250), (1 / 250)], ![(3 / 250), (-237 / 250), (641 / 500), (1 / 250)], ![(-21 / 50), (-63 / 200), (-29 / 100), (-557 / 1000)]]
  B0 := ![![(-102 / 125), (-7 / 1000), (7 / 1000), 0], ![(-7 / 1000), (1741 / 1000), (1293 / 1000), (3 / 125)], ![(1 / 1000), (1293 / 1000), (1741 / 1000), (3 / 125)], ![(619 / 1000), (-413 / 250), (-1643 / 1000), (-911 / 500)]]
  ic0 := ![⟨(35355339 / 100000000), (1767767 / 5000000)⟩, ⟨(24173423 / 100000000), (1510839 / 6250000)⟩, ⟨(1249991 / 1250000), (99999281 / 100000000)⟩, ⟨(24173423 / 100000000), (1510839 / 6250000)⟩, ⟨(1249991 / 1250000), (99999281 / 100000000)⟩, ⟨(50762439 / 100000000), (1269061 / 2500000)⟩]
  icB := ![⟨(17677 / 50000), (8839 / 25000)⟩, ⟨(6043 / 25000), (967 / 4000)⟩, ⟨(99997 / 100000), 1⟩, ⟨(6043 / 25000), (967 / 4000)⟩, ⟨(49997 / 50000), (100003 / 100000)⟩, ⟨(50517 / 100000), (51009 / 100000)⟩]

def cert_C11 : C2v50Cert where
  x0 := ![1, (-12505738601 / 1000000000000), (-12505738601 / 1000000000000), (1109108674109 / 1000000000000)]
  δ := (1 / 10000000)
  A := ![![(-131193 / 100000), (-4273 / 100000), (4273 / 100000), 0], ![(-419 / 25000), (84947 / 100000), (-71253 / 50000), (-1 / 100000)], ![(2597 / 100000), (-35613 / 25000), (84893 / 100000), (-1 / 100000)], ![(-38209 / 100000), (1922827 / 100000), (963783 / 50000), (-18877 / 100000)]]
  B0 := ![![(-76177 / 100000), (-1431 / 100000), (1431 / 100000), 0], ![(-663 / 50000), (-12943 / 20000), (-54341 / 50000), (1 / 20000)], ![(21 / 20000), (-13583 / 12500), (-64733 / 100000), (1 / 20000)], ![(14901 / 50000), (-17684599 / 100000), (-4420753 / 25000), (-16522 / 3125)]]
  ic0 := ![⟨(353553390593 / 1000000000000), (176776695297 / 500000000000)⟩, ⟨(294719345171 / 1000000000000), (73679836293 / 250000000000)⟩, ⟨(48775675433 / 250000000000), (195102701733 / 1000000000000)⟩, ⟨(294719345171 / 1000000000000), (73679836293 / 250000000000)⟩, ⟨(48775675433 / 250000000000), (195102701733 / 1000000000000)⟩, ⟨(44153108886653 / 1000000000000), (22076554443327 / 500000000000)⟩]
  icB := ![⟨(3535533 / 10000000), (707107 / 2000000)⟩, ⟨(368399 / 1250000), (589439 / 2000000)⟩, ⟨(1950971 / 10000000), (1951083 / 10000000)⟩, ⟨(368399 / 1250000), (589439 / 2000000)⟩, ⟨(195097 / 1000000), (487771 / 2500000)⟩, ⟨(110359133 / 2500000), (441625673 / 10000000)⟩]

lemma cert_C1_valid : cert_C1.valid := by decide +kernel
lemma exists_root_C1 : ∃ c : C2vCentralConfig6 1 1 m50R m50R, (Box4.ofCert cert_C1).Enc c := by
  obtain ⟨c, h0, h1, h2, h3⟩ := certify_c2v50_root cert_C1 cert_C1_valid
  exact ⟨c, Box4.enc_of_cert h0 h1 h2 h3⟩

lemma cert_C2_valid : cert_C2.valid := by decide +kernel
lemma exists_root_C2 : ∃ c : C2vCentralConfig6 1 1 m50R m50R, (Box4.ofCert cert_C2).Enc c := by
  obtain ⟨c, h0, h1, h2, h3⟩ := certify_c2v50_root cert_C2 cert_C2_valid
  exact ⟨c, Box4.enc_of_cert h0 h1 h2 h3⟩

lemma cert_C3_valid : cert_C3.valid := by decide +kernel
lemma exists_root_C3 : ∃ c : C2vCentralConfig6 1 1 m50R m50R, (Box4.ofCert cert_C3).Enc c := by
  obtain ⟨c, h0, h1, h2, h3⟩ := certify_c2v50_root cert_C3 cert_C3_valid
  exact ⟨c, Box4.enc_of_cert h0 h1 h2 h3⟩

lemma cert_C4_valid : cert_C4.valid := by decide +kernel
lemma exists_root_C4 : ∃ c : C2vCentralConfig6 1 1 m50R m50R, (Box4.ofCert cert_C4).Enc c := by
  obtain ⟨c, h0, h1, h2, h3⟩ := certify_c2v50_root cert_C4 cert_C4_valid
  exact ⟨c, Box4.enc_of_cert h0 h1 h2 h3⟩

lemma cert_C5_valid : cert_C5.valid := by decide +kernel
lemma exists_root_C5 : ∃ c : C2vCentralConfig6 1 1 m50R m50R, (Box4.ofCert cert_C5).Enc c := by
  obtain ⟨c, h0, h1, h2, h3⟩ := certify_c2v50_root cert_C5 cert_C5_valid
  exact ⟨c, Box4.enc_of_cert h0 h1 h2 h3⟩

lemma cert_C6_valid : cert_C6.valid := by decide +kernel
lemma exists_root_C6 : ∃ c : C2vCentralConfig6 1 1 m50R m50R, (Box4.ofCert cert_C6).Enc c := by
  obtain ⟨c, h0, h1, h2, h3⟩ := certify_c2v50_root cert_C6 cert_C6_valid
  exact ⟨c, Box4.enc_of_cert h0 h1 h2 h3⟩

lemma cert_C7_valid : cert_C7.valid := by decide +kernel
lemma exists_root_C7 : ∃ c : C2vCentralConfig6 1 1 m50R m50R, (Box4.ofCert cert_C7).Enc c := by
  obtain ⟨c, h0, h1, h2, h3⟩ := certify_c2v50_root cert_C7 cert_C7_valid
  exact ⟨c, Box4.enc_of_cert h0 h1 h2 h3⟩

lemma cert_C8_valid : cert_C8.valid := by decide +kernel
lemma exists_root_C8 : ∃ c : C2vCentralConfig6 1 1 m50R m50R, (Box4.ofCert cert_C8).Enc c := by
  obtain ⟨c, h0, h1, h2, h3⟩ := certify_c2v50_root cert_C8 cert_C8_valid
  exact ⟨c, Box4.enc_of_cert h0 h1 h2 h3⟩

lemma cert_C9_valid : cert_C9.valid := by decide +kernel
lemma exists_root_C9 : ∃ c : C2vCentralConfig6 1 1 m50R m50R, (Box4.ofCert cert_C9).Enc c := by
  obtain ⟨c, h0, h1, h2, h3⟩ := certify_c2v50_root cert_C9 cert_C9_valid
  exact ⟨c, Box4.enc_of_cert h0 h1 h2 h3⟩

lemma cert_C11_valid : cert_C11.valid := by decide +kernel
lemma exists_root_C11 : ∃ c : C2vCentralConfig6 1 1 m50R m50R, (Box4.ofCert cert_C11).Enc c := by
  obtain ⟨c, h0, h1, h2, h3⟩ := certify_c2v50_root cert_C11 cert_C11_valid
  exact ⟨c, Box4.enc_of_cert h0 h1 h2 h3⟩

/-! ## Section 4: Complete 31-Root Orbit Assembly & Pairwise Distinctness -/

def boxes31 : Fin 31 → Box4 :=
  ![ Box4.ofCert cert_C1,
     (Box4.ofCert cert_C1).swapPoles,
     (Box4.ofCert cert_C1).swapPairs,
     (Box4.ofCert cert_C1).swapPairs.swapPoles,
     Box4.ofCert cert_C2,
     (Box4.ofCert cert_C2).swapPoles,
     (Box4.ofCert cert_C2).swapPairs,
     (Box4.ofCert cert_C2).swapPairs.swapPoles,
     Box4.ofCert cert_C3,
     (Box4.ofCert cert_C3).swapPoles,
     (Box4.ofCert cert_C3).swapPairs,
     (Box4.ofCert cert_C3).swapPairs.swapPoles,
     Box4.ofCert cert_C4,
     (Box4.ofCert cert_C4).swapPoles,
     (Box4.ofCert cert_C4).swapPairs,
     (Box4.ofCert cert_C4).swapPairs.swapPoles,
     Box4.ofCert cert_C5,
     (Box4.ofCert cert_C5).swapPoles,
     (Box4.ofCert cert_C5).swapPairs,
     (Box4.ofCert cert_C5).swapPairs.swapPoles,
     Box4.ofCert cert_C6,
     (Box4.ofCert cert_C6).swapPoles,
     Box4.ofCert cert_C7,
     (Box4.ofCert cert_C7).swapPoles,
     Box4.ofCert cert_C8,
     (Box4.ofCert cert_C8).swapPoles,
     Box4.ofCert cert_C9,
     (Box4.ofCert cert_C9).swapPoles,
     Box4.ofCert cert_C11,
     (Box4.ofCert cert_C11).swapPoles,
     box_C10 ]

lemma boxes31_pairwise_disjoint : ∀ i j : Fin 31, i ≠ j → (boxes31 i).disjointModZ (boxes31 j) = true := by
  decide +kernel

/-- **Main Theorem (31 Strictly 3D $C_{2v}$ 6-Body Central Configurations at `m = 1/50`):**
There exist at least **31** pairwise distinct (modulo `z ↦ -z`) strictly 3D $C_{2v}$ 6-body
central configurations for the rational mass vector `(1, 1, 1, 1, 1/50, 1/50)`. -/
theorem thirty_one_distinct_3D_C2v_6body_central_configurations :
    ∃ cfgs : Fin 31 → C2vCentralConfig6 1 1 m50R m50R,
      (∀ i : Fin 31, (cfgs i).Strictly3D) ∧
      (∀ i j : Fin 31, i ≠ j → (cfgs i).DistinctModZ (cfgs j)) := by
  obtain ⟨rC1, hC1⟩ := exists_root_C1
  obtain ⟨rC2, hC2⟩ := exists_root_C2
  obtain ⟨rC3, hC3⟩ := exists_root_C3
  obtain ⟨rC4, hC4⟩ := exists_root_C4
  obtain ⟨rC5, hC5⟩ := exists_root_C5
  obtain ⟨rC6, hC6⟩ := exists_root_C6
  obtain ⟨rC7, hC7⟩ := exists_root_C7
  obtain ⟨rC8, hC8⟩ := exists_root_C8
  obtain ⟨rC9, hC9⟩ := exists_root_C9
  obtain ⟨rC11, hC11⟩ := exists_root_C11
  obtain ⟨rC10, hC10⟩ := exists_root_C10
  have hm : (0 : ℝ) < m50R := by norm_num
  let cfgs : Fin 31 → C2vCentralConfig6 1 1 m50R m50R :=
    ![ rC1,
       rC1.swapPoles hm,
       rC1.swapPairs hm,
       (rC1.swapPairs hm).swapPoles hm,
       rC2,
       rC2.swapPoles hm,
       rC2.swapPairs hm,
       (rC2.swapPairs hm).swapPoles hm,
       rC3,
       rC3.swapPoles hm,
       rC3.swapPairs hm,
       (rC3.swapPairs hm).swapPoles hm,
       rC4,
       rC4.swapPoles hm,
       rC4.swapPairs hm,
       (rC4.swapPairs hm).swapPoles hm,
       rC5,
       rC5.swapPoles hm,
       rC5.swapPairs hm,
       (rC5.swapPairs hm).swapPoles hm,
       rC6,
       rC6.swapPoles hm,
       rC7,
       rC7.swapPoles hm,
       rC8,
       rC8.swapPoles hm,
       rC9,
       rC9.swapPoles hm,
       rC11,
       rC11.swapPoles hm,
       rC10 ]
  have henc : ∀ i : Fin 31, (boxes31 i).Enc (cfgs i) := by
    intro i; fin_cases i
    · exact hC1
    · exact Box4.enc_swapPoles hC1
    · exact Box4.enc_swapPairs (by decide +kernel) hC1
    · exact Box4.enc_swapPoles (Box4.enc_swapPairs (by decide +kernel) hC1)
    · exact hC2
    · exact Box4.enc_swapPoles hC2
    · exact Box4.enc_swapPairs (by decide +kernel) hC2
    · exact Box4.enc_swapPoles (Box4.enc_swapPairs (by decide +kernel) hC2)
    · exact hC3
    · exact Box4.enc_swapPoles hC3
    · exact Box4.enc_swapPairs (by decide +kernel) hC3
    · exact Box4.enc_swapPoles (Box4.enc_swapPairs (by decide +kernel) hC3)
    · exact hC4
    · exact Box4.enc_swapPoles hC4
    · exact Box4.enc_swapPairs (by decide +kernel) hC4
    · exact Box4.enc_swapPoles (Box4.enc_swapPairs (by decide +kernel) hC4)
    · exact hC5
    · exact Box4.enc_swapPoles hC5
    · exact Box4.enc_swapPairs (by decide +kernel) hC5
    · exact Box4.enc_swapPoles (Box4.enc_swapPairs (by decide +kernel) hC5)
    · exact hC6
    · exact Box4.enc_swapPoles hC6
    · exact hC7
    · exact Box4.enc_swapPoles hC7
    · exact hC8
    · exact Box4.enc_swapPoles hC8
    · exact hC9
    · exact Box4.enc_swapPoles hC9
    · exact hC11
    · exact Box4.enc_swapPoles hC11
    · exact hC10
  refine ⟨cfgs, ?_, ?_⟩
  · intro i; exact (cfgs i).hsep56
  · intro i j hij
    exact Box4.distinctModZ_of_disjoint (henc i) (henc j) (boxes31_pairwise_disjoint i j hij)

/-- **Corollary (All 31 Configurations Satisfy All 18 Cartesian Newtonian Equations):** -/
theorem thirty_one_newtonian_18eq :
    ∃ cfgs : Fin 31 → C2vCentralConfig6 1 1 m50R m50R,
      (∀ i : Fin 31, (cfgs i).Strictly3D) ∧
      (∀ i j : Fin 31, i ≠ j → (cfgs i).DistinctModZ (cfgs j)) ∧
      (∀ i : Fin 31,
        IsNewtonian6CC
          (pos6 (cfgs i).y (cfgs i).z1 (cfgs i).z2 (cfgs i).z5
            (z6Of 1 1 m50R m50R (cfgs i).z1 (cfgs i).z2 (cfgs i).z5))
          (mass6 1 1 m50R m50R)
          (lamC2v 1 1 m50R m50R (cfgs i).y (cfgs i).z1 (cfgs i).z2 (cfgs i).z5)) := by
  obtain ⟨cfgs, h3d, hdist⟩ := thirty_one_distinct_3D_C2v_6body_central_configurations
  refine ⟨cfgs, h3d, hdist, fun i => c2v_reconstruction_18eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (cfgs i)⟩

end Spatial6C2v
