/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.IntermediateGrowthPcBelowOneAIMGeometricGroupTheoryProblem107.Heat
public import MathlibExt.Probability.Distributions.GaussianDensity
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.PSeries

/-! # From the Dirichlet field to local switches -/

noncomputable section

open Finset MeasureTheory ProbabilityTheory SimpleGraph Filter Matrix
open scoped RealInnerProductSpace

namespace MathlibExt.Probability.CayleyBonds

variable {G ι : Type} [Group G] [Finite ι] (P : Group.Generators G ι) (Λ : Finset G)

private def product (φ : G → ℝ) : Sym2 G → ℝ :=
  Sym2.lift ⟨fun x y => φ x * φ y, fun _ _ => mul_comm _ _⟩

private def signLaw (φ : G → ℝ) (e : Sym2 G) : ℝ :=
  1 - Real.exp (-(max (product φ e) 0) / degree P)

open Classical in
private def field (m : ℝ) (v : EuclideanSpace ℝ Λ) (x : G) : ℝ :=
  if hx : x ∈ Λ then v ⟨x, hx⟩ else m

private lemma sign_bounds [Infinite G] (φ : G → ℝ) (e : Sym2 G) :
    signLaw P φ e ∈ Set.Icc (0 : ℝ) 1 := by
  have hk := degree_pos P
  refine ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr ?_), sub_le_self _ (Real.exp_pos _).le⟩
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right _ _)) hk.le

omit [Group G] in
private lemma field_meas (m : ℝ) (x : G) :
    Measurable fun v : EuclideanSpace ℝ Λ => field Λ m v x := by
  by_cases h : x ∈ Λ <;> simp only [field, h, ↓reduceDIte] <;> fun_prop

private lemma sign_meas {X : Type} [MeasurableSpace X] (φ : X → G → ℝ)
    (hφ : ∀ x, Measurable fun v => φ v x) (e : Sym2 G) :
    Measurable fun v => signLaw P (φ v) e := by
  induction e using Sym2.inductionOn with
  | _ x y => simp only [signLaw, product, Sym2.lift_mk]; fun_prop

private def positive (φ : G → ℝ) (e : Sym2 G) : Prop := ∀ x ∈ e, 0 < φ x

-- Bonds between two negative sites play no role on a path from a positive root.
private lemma keep_positive [Infinite G] (φ : G → ℝ) (hr : 0 < φ 1) :
    chance (edges P Λ) (signLaw P φ) (exits Λ) ≤
      chance (edges P Λ) (signLaw P (fun x => max (φ x) 0)) (exits Λ) := by
  classical
  let T := positive φ
  have he : signLaw P (fun x => max (φ x) 0) = fun e => if T e then signLaw P φ e else 0 := by
    funext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      have ht : T s(x, y) ↔ 0 < φ x ∧ 0 < φ y := by
        simp [T, positive, Sym2.mem_iff, or_imp, forall_and]
      simp only [signLaw, product, Sym2.lift_mk, ht]
      rcases le_or_gt (φ x) 0 with hx | hx
      · simp [max_eq_right hx, not_lt.mpr hx]
      rcases le_or_gt (φ y) 0 with hy | hy
      · simp [max_eq_right hy, not_lt.mpr hy]
      simp [hx, hy, max_eq_left hx.le, max_eq_left hy.le]
  rw [he, thin, chance_sum, chance_sum]
  refine sum_le_sum fun A hA => ?_
  have hw := weight_nonneg (W := edges P Λ) (fun e _ => sign_bounds P φ e) A
  by_cases hzero : (∏ e ∈ edges P Λ,
    if e ∈ A then signLaw P φ e else 1 - signLaw P φ e) = 0
  · simp [hzero]
  have hp {x y} (ha : s(x, y) ∈ A) (hx : 0 < φ x) : 0 < φ y := by
    by_contra! hy
    apply hzero
    apply prod_eq_zero ((mem_powerset.mp hA) ha)
    simp [ha, signLaw, product, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hx.le hy)]
  let B := fromEdgeSet (↑(A.filter T) : Set (Sym2 G))
  have aux {x y} (w : (fromEdgeSet (A : Set (Sym2 G))).Walk x y) (hx : 0 < φ x) :
      B.Reachable x y := by
    induction w with
    | nil => exact .rfl
    | @cons x y z h w ih =>
      obtain ⟨ha, hn⟩ := (fromEdgeSet_adj _).mp h
      have hy := hp ha hx
      have ht : T s(x, y) := by
        intro u hu
        rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption
      have hb : B.Adj x y := (fromEdgeSet_adj _).mpr ⟨mem_filter.mpr ⟨ha, ht⟩, hn⟩
      exact hb.reachable.trans (ih hy)
  apply mul_le_mul_of_nonneg_left _ hw
  split
  · rename_i hh
    obtain ⟨y, hy, ⟨w⟩⟩ := hh
    rw [ite_eq_left (show exits Λ (A.filter T) from ⟨y, hy, aux w hr⟩)]
  · split <;> simp

private def flip (C : Set G) : EuclideanSpace ℝ Λ ≃ₗᵢ[ℝ] EuclideanSpace ℝ Λ := by
  classical
  let g := fun v : EuclideanSpace ℝ Λ => WithLp.toLp 2 (fun x : Λ =>
    if x.val ∈ C then -v x else v x)
  have hg (v) : g (g v) = v := by
    ext x; change (if x.val ∈ C then -g v x else g v x) = _
    by_cases hx : x.val ∈ C <;> simp [hx, g]
  exact {
    toFun := g
    invFun := g
    left_inv := hg
    right_inv := hg
    map_add' := by
      intro u v; ext x; by_cases hx : x.val ∈ C <;> simp [g, hx, add_comm]
    map_smul' := by
      intro r v; ext x; by_cases hx : x.val ∈ C <;> simp [g, hx]
    norm_map' := by
      intro v
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      change ‖g v‖ ^ 2 = ‖v‖ ^ 2
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact sum_congr rfl fun x _ => by by_cases hx : x.val ∈ C <;> simp [g, hx] }

open Classical in
omit [Group G] in
private lemma flip_field (C : Set G) (hc : C ⊆ Λ) (m : ℝ) (v : EuclideanSpace ℝ Λ) (x : G) :
    field Λ m (flip Λ C v) x = if x ∈ C then -field Λ m v x else field Λ m v x := by
  by_cases hx : x ∈ C
  · have h : x ∈ Λ := hc hx
    simp [field, flip, hx, h]
  · by_cases h : x ∈ Λ <;> simp [field, flip, hx, h]

open Classical in
private def bondDensity (φ : G → ℝ) (A : Finset (Sym2 G)) (e : Sym2 G) : ℝ :=
  Real.exp (-energyTerm φ e / (4 * degree P)) *
    (if e ∈ A then signLaw P φ e else 1 - signLaw P φ e)

open Classical in
private lemma flip_bond (A : Finset (Sym2 G)) (C : Set G)
    (hc : ∀ x y, s(x, y) ∈ A → (x ∈ C ↔ y ∈ C)) (φ : G → ℝ) (e : Sym2 G) :
    bondDensity P (fun x => if x ∈ C then -φ x else φ x) A e = bondDensity P φ A e := by
  have cross (x y : ℝ) : Real.exp (-(-x-y)^2 / (4 * degree P)) *
      Real.exp (-max (-x*y) 0 / degree P) =
      Real.exp (-(x-y)^2 / (4 * degree P)) * Real.exp (-max (x*y) 0 / degree P) := by
    rw [← Real.exp_add, ← Real.exp_add, neg_mul]
    congr 1
    rcases le_total (x*y) 0 with h | h
    · rw [max_eq_left (neg_nonneg.mpr h), max_eq_right h]; ring
    · rw [max_eq_right (neg_nonpos.mpr h), max_eq_left h]; ring
  induction e using Sym2.inductionOn with
  | _ x y =>
    by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
    · simp only [bondDensity, energyTerm, signLaw, product, hx, hy, Sym2.lift_mk, ite_true,
        neg_mul_neg, show (-φ x - -φ y)^2 = (φ x - φ y)^2 by ring]
    · have he : s(x, y) ∉ A := fun h => hy ((hc _ _ h).mp hx)
      simpa [bondDensity, energyTerm, signLaw, product, hx, hy, he] using cross (φ x) (φ y)
    · have he : s(x, y) ∉ A := fun h => hx ((hc _ _ h).mpr hy)
      simp only [bondDensity, energyTerm, signLaw, product, hx, hy, he, Sym2.lift_mk,
        ite_true, ite_false, sub_sub_cancel, show (φ x - -φ y)^2 = (-φ x - φ y)^2 by ring,
        show φ x * -φ y = -φ x * φ y by ring]
      exact cross _ _
    · simp [bondDensity, energyTerm, signLaw, product, hx, hy]

private abbrev center (m : ℝ) : EuclideanSpace ℝ Λ := WithLp.toLp 2 (fun _ => m)

open Classical in
private def density (m : ℝ) (v : EuclideanSpace ℝ Λ) :=
  MetaMathlibExt.multivariateGaussianPDFReal (center Λ m) (green P Λ) v

open Classical in
private lemma density_eq [Infinite G] (m : ℝ) (v : EuclideanSpace ℝ Λ) :
    density P Λ m v = ((√(2 * Real.pi)) ^ Fintype.card Λ)⁻¹ * (√(green P Λ).det)⁻¹ *
      Real.exp (∑ e ∈ edges P Λ, -energyTerm (field Λ m v) e / (4 * degree P)) := by
  let g := fun x => field Λ m v x - m
  have hz (x) (hx : x ∉ Λ) : g x = 0 := by simp [g, field, hx]
  have he : (v - center Λ m).ofLp = fun x : Λ => g x.val := by
    ext x; simp [center, g, field]
  have hd : energyTerm g = energyTerm (field Λ m v) := by
    funext e
    induction e using Sym2.inductionOn with
    | _ x y => simp [energyTerm, g]
  unfold density MetaMathlibExt.multivariateGaussianPDFReal
  rw [green_inv, he, killed_energy P Λ g hz, hd, ← sum_div, sum_neg_distrib]
  congr 2
  ring

open Classical in
private lemma density_integral [Infinite G] (m : ℝ) (hg : (green P Λ).PosDef)
    (F : EuclideanSpace ℝ Λ → ℝ) :
    (∫ v, F v ∂multivariateGaussian (center Λ m) (green P Λ)) =
      ∫ v, density P Λ m v * F v := by
  have hm : Measurable (density P Λ m) := by
    simp_rw [funext (density_eq P Λ m)]
    refine Measurable.mul measurable_const (Measurable.exp ?_)
    apply Finset.measurable_sum
    intro e _
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [energyTerm, Sym2.lift_mk]
      exact (((field_meas Λ m x).sub (field_meas Λ m y)).pow_const _).neg.div_const _
  have hn (x) : 0 ≤ density P Λ m x := by rw [density_eq]; positivity
  rw [MetaMathlibExt.multivariateGaussian_eq_withDensity _ hg]
  change (∫ v, F v ∂volume.withDensity (fun v => ENNReal.ofReal (density P Λ m v))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul]

open Classical in
private lemma reflect [Infinite G] (m : ℝ) (hg : (green P Λ).PosDef)
    (A : Finset (Sym2 G)) (hA : ¬ exits Λ A) :
    let μ := multivariateGaussian (center Λ m) (green P Λ)
    let w := fun v => ∏ e ∈ edges P Λ,
      if e ∈ A then signLaw P (field Λ m v) e else 1 - signLaw P (field Λ m v) e
    (∫ v, if 0 < field Λ m v 1 then w v else 0 ∂μ) =
      ∫ v, if field Λ m v 1 < 0 then w v else 0 ∂μ := by
  let B := fromEdgeSet (A : Set (Sym2 G))
  let C := {x | B.Reachable 1 x}
  have hc : C ⊆ Λ := fun x hx => by_contra fun hn => hA ⟨x, hn, hx⟩
  have hc1 : (1 : G) ∈ C := Reachable.rfl
  have hadj (x y) (he : s(x, y) ∈ A) : x ∈ C ↔ y ∈ C := by
    by_cases h : x = y
    · rw [h]
    have hb : B.Adj x y := (fromEdgeSet_adj _).mpr ⟨he, h⟩
    exact ⟨fun h => Reachable.trans h hb.reachable, fun h => Reachable.trans h hb.symm.reachable⟩
  let w := fun v => ∏ e ∈ edges P Λ,
      if e ∈ A then signLaw P (field Λ m v) e else 1 - signLaw P (field Λ m v) e
  have hd (v) : density P Λ m (flip Λ C v) * w (flip Λ C v) = density P Λ m v * w v := by
    unfold w
    rw [density_eq, density_eq, Real.exp_sum, Real.exp_sum]
    conv_lhs => rw [mul_assoc, ← prod_mul_distrib]
    conv_rhs => rw [mul_assoc, ← prod_mul_distrib]
    congr 1
    apply prod_congr rfl
    intro e _
    rw [funext (flip_field Λ C hc m v)]
    have h := flip_bond P A C hadj (field Λ m v) e
    by_cases he : e ∈ A <;> simpa only [bondDensity, he, ↓reduceIte] using h
  dsimp only
  rw [density_integral P Λ m hg, density_integral P Λ m hg,
    ← (flip Λ C).measurePreserving.integral_comp (flip Λ C).toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  refine Eventually.of_forall fun v => ?_
  change density P Λ m (flip Λ C v) * (if 0 < field Λ m (flip Λ C v) 1 then w (flip Λ C v)
    else 0) = density P Λ m v * (if field Λ m v 1 < 0 then w v else 0)
  rw [flip_field Λ C hc, ite_eq_left hc1]
  simp only [neg_pos, mul_ite, hd, mul_zero]

open Classical in
private lemma sign_flip [Infinite G] (m : ℝ)
    (hg : (green P Λ).PosDef) :
    let μ := multivariateGaussian (WithLp.toLp 2 (fun _ : Λ => m)) (green P Λ)
    1 - 2 * μ.real {v | field Λ m v 1 ≤ 0} ≤
      ∫ v, chance (edges P Λ) (signLaw P (fun x => max (field Λ m v x) 0)) (exits Λ) ∂μ := by
  let μ := multivariateGaussian (center Λ m) (green P Λ)
  let W := edges P Λ
  let p := fun v => signLaw P (field Λ m v)
  let q := fun v => signLaw P (fun x => max (field Λ m v x) 0)
  let S := W.powerset.filter fun A => ¬ exits Λ A
  let w := fun (A : Finset (Sym2 G)) v => ∏ e ∈ W, if e ∈ A then p v e else 1 - p v e
  let pos := {v | 0 < field Λ m v 1}
  let neg := {v | field Λ m v 1 < 0}
  let bad := {v | field Λ m v 1 ≤ 0}
  have hpos : MeasurableSet pos := measurableSet_lt measurable_const (field_meas Λ m 1)
  have hneg : MeasurableSet neg := measurableSet_lt (field_meas Λ m 1) measurable_const
  have hbad : MeasurableSet bad := measurableSet_le (field_meas Λ m 1) measurable_const
  have hw (A) (ha : A ∈ S) : Integrable (w A) μ := by
    have hmeas : Measurable (w A) := measurable_weight W p
      (fun e _ => sign_meas P (field Λ m) (field_meas Λ m) e) A
    apply (integrable_const (1:ℝ)).mono' hmeas.aestronglyMeasurable
    apply Eventually.of_forall
    intro v
    have hn (B) : 0 ≤ w B v := weight_nonneg (fun e _ => sign_bounds P _ e) B
    rw [Real.norm_eq_abs, abs_of_nonneg (hn A)]
    exact (single_le_sum (fun B _ => hn B) (mem_filter.mp ha).1).trans_eq (total_weight W (p v))
  let loss := fun v => chance W (p v) (fun A => ¬ exits Λ A)
  have hl (v) : loss v = ∑ A ∈ S, w A v := by
    unfold loss S w
    rw [chance_sum, sum_filter]
    exact sum_congr rfl fun A _ => by by_cases h : exits Λ A <;> simp [h]
  have hi : Integrable loss μ := integrable_chance μ W p
    (fun e _ => sign_meas P (field Λ m) (field_meas Λ m) e)
    (fun v e _ => sign_bounds P _ e) _
  have hind (D : Set (EuclideanSpace ℝ Λ)) (hD : MeasurableSet D) :
      (∫ v, D.indicator loss v ∂μ) = ∑ A ∈ S, ∫ v, D.indicator (w A) v ∂μ := by
    rw [← integral_finsetSum _ (fun A ha => (hw A ha).indicator hD)]
    apply integral_congr_ae
    exact Eventually.of_forall fun v => by by_cases hv : v ∈ D <;> simp [hv, hl]
  have hreflect : (∫ v, pos.indicator loss v ∂μ) = ∫ v, neg.indicator loss v ∂μ := by
    rw [hind pos hpos, hind neg hneg]
    refine sum_congr rfl fun A hA => ?_
    simpa only [Set.indicator, pos, neg, Set.mem_ofPred_eq] using
      reflect P Λ m hg A (mem_filter.mp hA).2
  have hb : Integrable (bad.indicator (1 : EuclideanSpace ℝ Λ → ℝ)) μ :=
    (integrable_const _).indicator hbad
  have hsmall : (∫ v, pos.indicator loss v ∂μ) ≤ μ.real bad := by
    rw [hreflect, ← integral_indicator_one hbad]
    apply integral_mono (hi.indicator hneg) hb
    intro v
    have hle : loss v ≤ 1 := (chance_bounds (fun e _ => sign_bounds P _ e) _).2
    by_cases hn : v ∈ neg
    · have hm : v ∈ bad := (show field Λ m v 1 < 0 from hn).le
      simpa only [Set.indicator_of_mem hn, Set.indicator_of_mem hm, Pi.one_apply] using hle
    · rw [Set.indicator_of_notMem hn]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hq : Integrable (fun v => chance W (q v) (exits Λ)) μ := integrable_chance μ W q
    (fun e _ => sign_meas P _ (fun x => (field_meas Λ m x).max measurable_const) e)
    (fun v e _ => sign_bounds P _ e) _
  have hall : (∫ _ : EuclideanSpace ℝ Λ, (1:ℝ) ∂μ) ≤
      ∫ v, chance W (q v) (exits Λ) + pos.indicator loss v + bad.indicator 1 v ∂μ := by
    apply integral_mono (integrable_const _) ((hq.add (hi.indicator hpos)).add hb)
    intro v
    simp only [Pi.add_apply]
    by_cases hp : 0 < field Λ m v 1
    · rw [Set.indicator_of_mem (show v ∈ pos from hp),
        Set.indicator_of_notMem (show v ∉ bad from not_le.mpr hp), add_zero]
      exact (chance_compl W (p v) (exits Λ)).symm.trans_le
        (add_le_add (keep_positive P Λ _ hp) le_rfl)
    · rw [Set.indicator_of_notMem (show v ∉ pos from hp),
        Set.indicator_of_mem (show v ∈ bad from le_of_not_gt hp), Pi.one_apply, add_zero]
      exact le_add_of_nonneg_left (chance_bounds (fun e _ => sign_bounds P _ e) _).1
  rw [integral_const, probReal_univ, one_smul,
    integral_add (f := fun v => chance W (q v) (exits Λ) + pos.indicator loss v)
      (hq.add (hi.indicator hpos)) hb, integral_add hq (hi.indicator hpos),
    integral_indicator_one hbad] at hall
  change 1 - 2 * μ.real bad ≤ ∫ v, chance W (q v) (exits Λ) ∂μ
  linarith

public abbrev Noise (N : ℕ) := EuclideanSpace ℝ (Fin (N + 1) × Λ)

@[expose] public def threshold (A : ℝ) (j : ℕ) : ℝ := A / (j + 1 : ℝ) ^ 2

open Classical in
@[expose] public def switched {N : ℕ} (w : Fin N × Λ → Noise Λ N) (A : ℝ)
    (T : Finset (Fin N × Λ)) (p : Sym2 G → ℝ) (z : Noise Λ N) (e : Sym2 G) : ℝ :=
  if ∃ a ∈ T, a.2.val ∈ e ∧ threshold A a.1.val < ⟪w a, z⟫ then 1 else p e

@[expose] public def localField {N : ℕ} (w : Fin N × Λ → Noise Λ N) (C : ℝ) : Prop :=
  (∀ a, ‖w a‖ ^ 2 ≤ C / (a.1.val + 1 : ℝ) ^ 8) ∧ (∀ a b, 0 ≤ ⟪w a, w b⟫) ∧
    ∀ a b, 2 * a.1.val + 1 < P.wordLength (a.2.val⁻¹ * b.2.val) → ⟪w a, w b⟫ = 0

open scoped MatrixOrder in
private lemma gram_map {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (w : I → EuclideanSpace ℝ J) (S : Matrix I I ℝ) (h : S.PosSemidef)
    (hw : ∀ i j, ⟪w i, w j⟫ = S i j) (a : EuclideanSpace ℝ I) :
    MeasurePreserving (fun z => a + WithLp.toLp 2 (fun i => ⟪w i, z⟫))
      (stdGaussian _) (multivariateGaussian a S) := by
  let L := fun z : EuclideanSpace ℝ J => WithLp.toLp 2 (fun i => ⟪w i, z⟫)
  have hm : Measurable L := by
    unfold L
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    exact Measurable.of_eval fun _ => by fun_prop
  refine ⟨measurable_const.add hm, ?_⟩
  change (stdGaussian _).map ((fun x => a + x) ∘ L) = _
  rw [← Measure.map_map (measurable_const_add a) hm]
  apply Measure.ext_of_charFun
  funext t
  let v := ∑ i, t i • w i
  have he (z) : ⟪L z, t⟫ = ⟪z, v⟫ := by
    rw [show ⟪L z, t⟫ = _ from PiLp.inner_apply _ _, inner_sum]
    apply sum_congr rfl
    intro i _
    change ⟪⟪w i, z⟫, t i⟫ = ⟪z, t i • w i⟫
    rw [Real.inner_apply, real_inner_smul_right, real_inner_comm (w i), mul_comm]
  have hv : ‖v‖^2 = t.ofLp ⬝ᵥ (S *ᵥ t.ofLp) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [v, sum_inner, real_inner_smul_left, inner_sum, real_inner_smul_right, hw,
      mulVec, dotProduct, mul_comm (t.ofLp _) (S _ _)]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [h.isHermitian.isSymm.apply i j]
  have hc : charFun ((stdGaussian _).map L) t = charFun (stdGaussian _) v := by
    rw [charFun_apply, charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
    simp only [he]
  rw [charFun_map_const_add, hc, charFun_stdGaussian, charFun_multivariateGaussian h,
    ← Complex.exp_add, ← Complex.ofReal_pow, hv, real_inner_comm a]
  congr 1
  ring

open scoped MatrixOrder in
private lemma gram_rows {I : Type} [Fintype I] {N : ℕ} (S : Fin (N + 1) → Matrix I I ℝ)
    (hS : ∀ i, (S i).PosSemidef) :
    ∃ w : Fin (N + 1) → I → EuclideanSpace ℝ (Fin (N + 1) × I),
      ∀ i j x y, ⟪w i x, w j y⟫ = if i = j then S i x y else 0 := by
  classical
  let B := fun i => CFC.sqrt (S i)
  let w := fun (i : Fin (N + 1)) (x : I) => WithLp.toLp 2
    (fun z : Fin (N + 1) × I => if i = z.1 then B i x z.2 else 0)
  refine ⟨w, ?_⟩
  intro i j x y
  rw [PiLp.inner_apply, Fintype.sum_prod_type_right]
  by_cases hij : i = j
  · subst j
    have hb : (B i).IsSymm :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (S i))).isHermitian.isSymm
    have he : S i x y = ∑ z, B i x z * B i y z := by
      have hsqrt : B i * B i = S i := CFC.sqrt_mul_sqrt_self _ (hS i).nonneg
      exact (congrArg (fun C : Matrix I I ℝ => C x y) hsqrt.symm).trans (by
        simp only [Matrix.mul_apply, hb.apply y])
    rw [ite_eq_left rfl, he]
    exact sum_congr rfl fun z _ => by simp [w, mul_comm]
  · simp [w, hij, Ne.symm hij]

open Classical in
private theorem realize_blocks {N : ℕ} (R : Matrix Λ Λ ℝ) (hR : R.PosSemidef)
    (hb : ∀ j < N, (block P Λ j).PosSemidef) (hg : (green P Λ).PosSemidef)
    (hs : (∑ j ∈ range N, block P Λ j) + R = green P Λ) :
    ∃ (w : Fin N × Λ → Noise Λ N) (v : Λ → Noise Λ N),
      (∀ a b, ⟪w a, w b⟫ = if a.1 = b.1 then block P Λ a.1.val a.2 b.2 else 0) ∧
      (∀ x, ‖v x‖ ^ 2 = R x x) ∧ ∀ m : ℝ,
        MeasurePreserving (fun z : Noise Λ N => WithLp.toLp 2 (fun x : Λ =>
          m + ⟪v x, z⟫ + ∑ j : Fin N, ⟪w (j, x), z⟫)) (stdGaussian _)
          (multivariateGaussian (WithLp.toLp 2 (fun _ : Λ => m)) (green P Λ)) := by
  let B := fun i : Fin (N + 1) => if i.val < N then block P Λ i.val else R
  have he (i : Fin N) : B i.castSucc = block P Λ i.val := ite_eq_left i.isLt
  have hr : B (Fin.last N) = R := ite_eq_right (lt_irrefl _)
  have hp (i : Fin (N + 1)) : (B i).PosSemidef := by
    unfold B; split
    · exact hb _ (by assumption)
    · exact hR
  obtain ⟨W, hw⟩ := gram_rows B hp
  let w := fun a : Fin N × Λ => W a.1.castSucc a.2
  let v := W (Fin.last N)
  refine ⟨w, v, ?_, ?_, ?_⟩
  · intro a b; simp [w, hw, he]
  · intro x; rw [← real_inner_self_eq_norm_sq, hw, hr, ite_eq_left rfl]
  intro m
  let Y := fun x => ∑ j, W j x
  have hv (x) : Y x = v x + ∑ j : Fin N, w (j, x) := by
    unfold Y
    rw [Fin.sum_univ_castSucc]
    exact add_comm _ _
  have hy (x y) : ⟪Y x, Y y⟫ = green P Λ x y := by
    simp only [Y, sum_inner, inner_sum, hw, sum_ite_eq', mem_univ, ite_true]
    rw [Fin.sum_univ_castSucc, hr, ← hs, Matrix.add_apply, Matrix.sum_apply]
    simp only [he, Fin.sum_univ_eq_sum_range (fun j => block P Λ j x y)]
  have hid : (fun z : Noise Λ N => WithLp.toLp 2 (fun x : Λ =>
        m + ⟪v x, z⟫ + ∑ j : Fin N, ⟪w (j, x), z⟫)) =
      fun z => center Λ m + WithLp.toLp 2 (fun x => ⟪Y x, z⟫) := by
    funext z; ext x; simp [center, hv, inner_add_left, sum_inner, add_assoc]
  rw [hid]
  exact gram_map Y _ hg hy _

omit [Group G] in
private lemma remainder_small {N : ℕ} (v : Λ → Noise Λ N)
    (hv : ∀ x, ‖v x‖ ^ 2 ≤ 1 / (8 * (Λ.card + 1 : ℝ))) :
    (stdGaussian _).real {z | ∃ x, 1 < ⟪v x, z⟫} ≤ 1 / 8 := by
  let μ := stdGaussian (Noise Λ N)
  let E := fun x => {z | 1 < ⟪v x, z⟫}
  have hb (x : Λ) : μ.real (E x) ≤ 1 / (8 * (Λ.card + 1 : ℝ)) := by
    let L := innerSL ℝ (v x)
    have hm : MemLp (fun z => L z) 2 μ :=
      MemLp.continuousLinearMap_comp (IsGaussian.memLp_two_id (μ := μ)) L
    have hh := meas_ge_le_variance_div_sq hm (by norm_num : (0 : ℝ) < 1)
    rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, one_pow, div_one] at hh
    have hsub : E x ⊆ {z | 1 ≤ |L z - 0|} := by
      intro z hz
      rw [Set.mem_ofPred_eq, sub_zero]
      exact (show 1 < L z from hz).le.trans (le_abs_self _)
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hh)
    rw [ENNReal.toReal_ofReal (sq_nonneg _)] at h
    apply h.trans
    simpa [L] using hv x
  rw [Set.ofPred_exists]
  apply (measureReal_iUnion_fintype_le E).trans
  apply (sum_le_card_nsmul _ _ _ (fun x _ => hb x)).trans
  rw [card_univ, Fintype.card_coe, nsmul_eq_mul]
  field_simp
  linarith

open Classical in
private lemma root_small {m M : ℝ} (hm : 0 < m) (hM : 8 * M ≤ m ^ 2) (hΛ : 1 ∈ Λ)
    (hg : (green P Λ).PosDef) (hmx : ∀ x, green P Λ x x ≤ M) :
    (multivariateGaussian (center Λ m) (green P Λ)).real {v | field Λ m v 1 ≤ 0} ≤ 1 / 8 := by
  let x : Λ := ⟨1, hΛ⟩
  let μ := multivariateGaussian (center Λ m) (green P Λ)
  let L := EuclideanSpace.proj x (𝕜 := ℝ)
  have hx : MemLp (fun v => L v) 2 μ :=
    MemLp.continuousLinearMap_comp (IsGaussian.memLp_two_id (μ := μ)) L
  have h := meas_ge_le_variance_div_sq hx hm
  rw [L.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian] at h
  have hv : ProbabilityTheory.variance (fun v => L v) μ = green P Λ x x :=
    variance_eval_multivariateGaussian hg.posSemidef x
  rw [hv] at h
  have hs : {v | field Λ m v 1 ≤ 0} ⊆ {v | m ≤ |L v - L (center Λ m)|} := by
    intro v h'
    have h'' : v x ≤ 0 := by simpa only [field, hΛ, ↓reduceDIte, Set.mem_ofPred_eq] using h'
    change m ≤ |v x - m|
    exact (show m ≤ -(v x - m) by linarith).trans (neg_le_abs _)
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hs).trans h)
  rw [ENNReal.toReal_ofReal (div_nonneg hg.posSemidef.diag_nonneg (sq_nonneg _))] at hh
  exact hh.trans ((div_le_iff₀ (by positivity)).mpr (by linarith [hmx x]))

omit [Group G] in
public lemma switched_meas {N : ℕ} (w : Fin N × Λ → Noise Λ N) (A : ℝ)
    (T : Finset (Fin N × Λ)) (p : Sym2 G → ℝ) (e : Sym2 G) :
    Measurable (fun z => switched Λ w A T p z e) := by
  apply Measurable.ite _ measurable_const measurable_const
  simp only [Set.ofPred_exists, Set.ofPred_and]
  refine MeasurableSet.iUnion fun a => MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact MeasurableSet.const _
  · exact MeasurableSet.const _
  · exact measurableSet_lt measurable_const (by fun_prop)

omit [Group G] in
public lemma switched_bounds {N : ℕ} (w : Fin N × Λ → Noise Λ N) (A : ℝ)
    (T : Finset (Fin N × Λ)) {p : Sym2 G → ℝ} (z : Noise Λ N) {e : Sym2 G}
    (hp : p e ∈ Set.Icc (0 : ℝ) 1) : switched Λ w A T p z e ∈ Set.Icc (0 : ℝ) 1 := by
  unfold switched
  split
  · exact ⟨zero_le_one, le_rfl⟩
  · exact hp

omit [Group G] in
private lemma thresholds {A : ℝ} (ha : 0 < A) :
    0 ≤ ∑' j, threshold A j ∧ ∀ n, ∑ j : Fin n, threshold A j.val ≤ ∑' j, threshold A j := by
  have hs : Summable (threshold A) := by
    have ht := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    unfold threshold
    simpa only [Nat.cast_add, Nat.cast_one, ← mul_div_assoc, mul_one] using ht.mul_left A
  have nn (j) : 0 ≤ threshold A j := by unfold threshold; positivity
  refine ⟨tsum_nonneg nn, fun n => ?_⟩
  rw [Fin.sum_univ_eq_sum_range (threshold A)]
  exact hs.sum_le_tsum _ (fun _ _ => nn _)

private lemma dominate [Infinite G] {N : ℕ} (w : Fin N × Λ → Noise Λ N) (v : Λ → Noise Λ N)
    {A m : ℝ} (ha : 0 < A) (hm : 0 < m) (z : Noise Λ N) (hz : ∀ x, ⟪v x, z⟫ ≤ 1) :
    let H := m + 1 + ∑' j, threshold A j
    let p := 1 - Real.exp (-(H^2) / degree P)
    let X := WithLp.toLp 2 (fun x : Λ => m + ⟪v x, z⟫ + ∑ j : Fin N, ⟪w (j,x), z⟫)
    ∀ e, signLaw P (fun x => max (field Λ m X x) 0) e ≤
      switched Λ w A univ (fun _ => p) z e := by
  intro H p X e
  unfold switched
  split
  · exact (sign_bounds P _ e).2
  rename_i h
  have hH : m ≤ H := by unfold H; linarith [(thresholds ha).1]
  have hb (x) (hx : x ∈ e) : max (field Λ m X x) 0 ≤ H := by
    refine max_le ?_ (hm.le.trans hH)
    by_cases hu : x ∈ Λ
    · let y : Λ := ⟨x, hu⟩
      have hb (j : Fin N) : ⟪w (j,y), z⟫ ≤ threshold A j.val :=
        le_of_not_gt fun hj => h ⟨(j,y), mem_univ _, hx, hj⟩
      rw [field, dite_eq_left hu]
      exact add_le_add (add_le_add le_rfl (hz y))
        ((sum_le_sum (fun j _ => hb j)).trans ((thresholds ha).2 N))
    · rw [field, dite_eq_right hu]; exact hH
  apply sub_le_sub_left
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (degree_pos P).le
  apply neg_le_neg
  apply max_le _ (sq_nonneg _)
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [sq]
    exact mul_le_mul (hb x (by simp)) (hb y (by simp)) (le_max_right _ _) (hm.le.trans hH)

public theorem gaussian_switches [Infinite G] (h : ¬ sparse P) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 0 < A → ∃ p : ℝ, 0 ≤ p ∧ p < 1 ∧
      ∀ D : Finset G, 1 ∈ D → ∃ N : ℕ, ∃ w : Fin N × D → Noise D N, localField P D w C ∧
        1 / 2 ≤ ∫ z, chance (edges P D) (switched D w A univ (fun _ => p) z) (exits D)
          ∂stdGaussian _ := by
  classical
  obtain ⟨C, M, hc, hm, hb⟩ := green_bounds P h
  refine ⟨C, hc, ?_⟩
  intro A ha
  let m := 8*M + 1
  have hm' : 0 < m := by unfold m; positivity
  let H := m + 1 + ∑' j, threshold A j
  let p := 1 - Real.exp (-(H^2) / degree P)
  have hp : 0 ≤ p := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (degree_pos P).le))
  have hp' : p < 1 := sub_lt_self _ (Real.exp_pos _)
  refine ⟨p, hp, hp', ?_⟩
  intro D hD
  obtain ⟨hg, hmx, hblocks, hrem⟩ := hb D
  obtain ⟨N, R, hR, hr, hs⟩ := hrem (1 / (8 * (D.card + 1 : ℝ))) (by positivity)
  obtain ⟨w, v, hw, hv, hmap⟩ := realize_blocks P D R hR
    (fun j _ => (hblocks j).1) hg.posSemidef hs
  refine ⟨N, w, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a; rw [← real_inner_self_eq_norm_sq, hw, ite_eq_left rfl]; exact (hblocks _).2.2.2 _
  · intro a b; rw [hw]; split
    · exact (hblocks _).2.1 _ _
    · exact le_rfl
  · intro a b hd; rw [hw]; split
    · exact (hblocks _).2.2.1 _ _ hd
    · exact rfl
  let μ := stdGaussian (Noise D N)
  let Z := multivariateGaussian (center D m) (green P D)
  let X := fun z : Noise D N => WithLp.toLp 2 (fun x : D =>
    m + ⟪v x, z⟫ + ∑ j : Fin N, ⟪w (j, x), z⟫)
  let q := fun u e => signLaw P (fun x => max (field D m u x) 0) e
  let W := edges P D
  let F := fun u => chance W (q u) (exits D)
  let Y := fun z => switched D w A univ (fun _ => p) z
  let U := fun z => chance W (Y z) (exits D)
  let bad := {z | ∃ x, 1 < ⟪v x, z⟫}
  have hbad : MeasurableSet bad := by
    unfold bad; rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun x => measurableSet_lt measurable_const (by fun_prop)
  have hz : μ.real bad ≤ 1 / 8 := remainder_small D v (fun x => (hv x).trans_le (hr x))
  have hi : Z.real {u | field D m u 1 ≤ 0} ≤ 1 / 8 :=
    root_small P D hm' (by unfold m; nlinarith) hD hg hmx
  have hmean : 3 / 4 ≤ ∫ u, F u ∂Z :=
    le_trans (by linarith : (3:ℝ)/4 ≤ 1 - 2 * Z.real {u | field D m u 1 ≤ 0})
      (sign_flip P D m hg)
  have hX : MeasurePreserving X μ Z := hmap m
  have hq (e) : Measurable (fun u => q u e) :=
    sign_meas P _ (fun x => (field_meas D m x).max measurable_const) e
  have hfm : Measurable F := measurable_chance W q (fun e _ => hq e) _
  rw [← hX.map_eq, integral_map hX.measurable.aemeasurable hfm.aestronglyMeasurable] at hmean
  have hU (z e) : Y z e ∈ Set.Icc (0 : ℝ) 1 := switched_bounds D _ _ _ z ⟨hp, hp'.le⟩
  have hu : Integrable U μ := integrable_chance μ W Y
    (fun e _ => switched_meas D _ _ _ _ e) (fun z e _ => hU z e) _
  have he : Integrable (bad.indicator (1 : Noise D N → ℝ)) μ := (integrable_const _).indicator hbad
  have hle : (∫ z, F (X z) ∂μ) ≤ ∫ z, U z + bad.indicator 1 z ∂μ := by
    apply integral_mono _ (hu.add he)
    · intro z
      simp only [Pi.add_apply]
      have hq' : F (X z) ∈ Set.Icc (0 : ℝ) 1 := chance_bounds (fun e _ => sign_bounds P _ e) _
      by_cases hzb : z ∈ bad
      · rw [Set.indicator_of_mem hzb, Pi.one_apply]
        exact hq'.2.trans (le_add_of_nonneg_left (chance_bounds (fun e _ => hU z e) _).1)
      rw [Set.indicator_of_notMem hzb, add_zero]
      have hmz : ∀ x, ⟪v x, z⟫ ≤ 1 := fun x => le_of_not_gt fun hh => hzb ⟨x, hh⟩
      refine chance_mono W (exits D) ?_ (fun e _ => (sign_bounds P _ _).1)
        (fun e _ => dominate P D w v ha hm' z hmz e) (fun e _ => (hU z e).2)
      rintro B B' hB ⟨y, hy, hw'⟩
      exact ⟨y, hy, hw'.mono (fromEdgeSet_mono hB)⟩
    · exact integrable_chance μ W (fun z => q (X z))
        (fun e _ => (hq e).comp hX.measurable) (fun z e _ => sign_bounds P _ _) _
  rw [integral_add hu he, integral_indicator_one hbad] at hle
  change 1 / 2 ≤ ∫ z, U z ∂μ
  linarith

end MathlibExt.Probability.CayleyBonds
