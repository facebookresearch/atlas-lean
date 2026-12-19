/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import MathlibExt.Probability.BrownianQuadraticVariationMoments
import MathlibExt.Probability.BrownianMotionExistence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.Floor
import MathlibExt.MeasureTheory.Integral.IntervalIntegral.NatFloor
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Occupation time of a Brownian bridge

On a regular grid, cyclically rerooting the bridge permutes the increments. Counting the
vertices higher than the root therefore selects a uniformly distributed rank. The grid
fractions approximate the time spent strictly above zero because the zero set has zero length.
-/

noncomputable section

namespace ProbabilityTheory.BridgeOccupation

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal ProbabilityTheory BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private abbrev bridge (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) := B t ω - (t : ℝ) * B 1 ω
private abbrev mesh (n i : ℕ) : ℝ≥0 := i / (n : ℝ≥0)
private abbrev D (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) (i : Fin n) :=
  B (mesh n (i.val + 1)) ω - B (mesh n i.val) ω

private lemma rowLaw (hB : IsPreBrownianReal B P) (n : ℕ) : HasLaw (D B n)
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 (1 / (n : ℝ≥0))) P := by
  apply iIndepFun.hasLaw_pi
  · intro i; simpa only [D, mesh, one_mul, Nat.cast_add_one] using
      hB.hasLaw_increment_uniformMesh 1 n i.val
  · simpa only [D, mesh, one_mul, Nat.cast_add_one] using
      (hB.iIndepFun_increment_uniformMesh 1 n).precomp (g := Fin.val) Fin.val_injective

variable {n : ℕ} [NeZero n]

-- Centered partial sums, extended periodically beyond one lap of the grid.
private def H (v : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, (v (Fin.ofNat n j) - (∑ i, v i) / n)

private lemma hstep (v : Fin n → ℝ) (k : ℕ) :
    H v (k + 1) = H v k + (v (Fin.ofNat n k) - (∑ i, v i) / n) := Finset.sum_range_succ ..

private lemma periodic (v : Fin n → ℝ) : ∀ k : ℕ, H v (k + n) = H v k := by
  intro k; induction k with
  | zero =>
    have he (i : Fin n) : Fin.ofNat n i.val = i := by
      ext; exact Nat.mod_eq_of_lt i.isLt
    simp only [Nat.zero_add, H, Finset.range_zero, Finset.sum_empty, Finset.sum_sub_distrib,
      ← Fin.sum_univ_eq_sum_range, he, Finset.sum_const, Finset.card_range, Finset.card_empty,
      Nat.cast_zero, nsmul_eq_mul]
    field_simp [NeZero.ne n]; ring
  | succ k ih =>
    have he : Fin.ofNat n (k + n) = Fin.ofNat n k := by ext; simp [Fin.ofNat]
    rw [Nat.succ_add, hstep, ih, hstep, he]

private def rot (r : Fin n) (v : Fin n → ℝ) (i : Fin n) := v (i + r)

private lemma shift (r i : Fin n) (v : Fin n → ℝ) :
    H (rot r v) i.val = H v (i + r).val - H v r.val := by
  have hS : ∑ j, rot r v j = ∑ j, v j := Equiv.sum_comp (Equiv.addRight r) v
  have aux (k : ℕ) : H (rot r v) k = H v (k + r.val) - H v r.val := by
    induction k with
    | zero => simp [H]
    | succ k ih =>
      have he : Fin.ofNat n (k + r.val) = Fin.ofNat n k + r := by
        ext; simp [Fin.ofNat, Fin.val_add, Nat.add_mod]
      rw [hstep, Nat.succ_add, hstep, ih, hS, he]; dsimp [rot]; ring
  rw [aux, Fin.val_add, Nat.add_mod_eq_ite, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt r.isLt]
  split_ifs with h
  · rw [← periodic v (i.val + r.val - n)]; congr 2; omega
  · rfl

private def rank (v : Fin n → ℝ) (r : Fin n) :=
  (Finset.univ.filter fun i : Fin n ↦ H v r.val < H v i.val).card

private lemma rank_zero (v : Fin n → ℝ) (r : Fin n) : rank (rot r v) 0 = rank v r := by
  have he (i : Fin n) : H (rot r v) 0 < H (rot r v) i.val ↔ H v r.val < H v (i + r).val := by
    rw [shift]; simp [H]
  simp only [rank, Fin.val_zero, Finset.card_filter, he]; exact Equiv.sum_comp (Equiv.addRight r)
    (fun j ↦ if H v r.val < H v j.val then (1 : ℕ) else 0)

private lemma ranks (v : Fin n → ℝ) (hinj : Function.Injective (fun i : Fin n ↦ H v i.val)) :
    ∃ e : Fin n ≃ Fin n, ∀ r, (e r).val = rank v r := by
  let h (i : Fin n) := H v i.val
  let e := Tuple.sortDesc h
  have hs : StrictAnti (h ∘ e) := (Tuple.antitone_sortDesc h).strictAnti_of_injective
    (hinj.comp e.injective)
  refine ⟨e.symm, fun r ↦ ?_⟩
  obtain ⟨j, rfl⟩ := e.surjective r
  rw [Equiv.symm_apply_apply]
  change j.val = (Finset.univ.filter fun i : Fin n ↦ h (e j) < h i).card
  rw [← Finset.map_univ_equiv e, Finset.filter_map, Finset.card_map]
  have iff (i k : Fin n) : h (e i) < h (e k) ↔ k < i := hs.lt_iff_gt
  simpa [Function.comp_def, iff] using
    (Fin.card_filter_val_lt (n := n) (m := j.val)).trans (min_eq_right j.isLt.le) |>.symm

private lemma mH (k : ℕ) : Measurable fun v : Fin n → ℝ ↦ H v k := by unfold H; fun_prop

private lemma mrank (r : Fin n) : Measurable fun v : Fin n → ℝ ↦ rank v r := by
  simp only [rank, Finset.card_filter]; exact Finset.measurable_sum _ fun i _ ↦
    Measurable.ite (measurableSet_lt (mH _) (mH _)) measurable_const measurable_const

omit [MeasurableSpace Ω] in
private lemma path_height (n : ℕ) [NeZero n] (ω : Ω) (h0 : B 0 ω = 0) {k : ℕ} (hk : k ≤ n) :
    H (D B n ω) k = bridge B (mesh n k) ω := by
  have telescope (j : ℕ) (hj : j ≤ n) :
      ∑ i ∈ Finset.range j, D B n ω (Fin.ofNat n i) = B (mesh n j) ω := by
    have he (i : ℕ) (hi : i ∈ Finset.range j) : D B n ω (Fin.ofNat n i) =
        B (mesh n (i + 1)) ω - B (mesh n i) ω := by
      simp [D, Fin.ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.1 hi) hj)]
    rw [Finset.sum_congr rfl he, Finset.sum_range_sub (fun i ↦ B (mesh n i) ω)]; simp [mesh, h0]
  have hs : (∑ i, D B n ω i) = B 1 ω := by
    have h := telescope n le_rfl
    rw [← Fin.sum_univ_eq_sum_range] at h
    simpa [mesh, NeZero.ne n] using h
  rw [H, Finset.sum_sub_distrib, telescope k hk, hs]; simp [mesh, bridge]; ring

private lemma nonzero (hB : IsPreBrownianReal B P) {t : ℝ≥0} (ht : 0 < t) (ht' : t < 1) :
    ∀ᵐ ω ∂P, bridge B t ω ≠ 0 := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 1).isProbabilityMeasure
  let L := ContinuousLinearMap.fst ℝ ℝ ℝ - (t : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hG : HasGaussianLaw (bridge B t) P :=
    (hB.isGaussianProcess.hasGaussianLaw_prodMk (s := t) (t := 1)).map_fun L
  have h2 (s) := (hB.hasLaw_eval s).hasGaussianLaw.memLp_two
  have hv (s) : Var[B s; P] = s :=
    (hB.hasLaw_eval s).variance_eq.trans (variance_id_gaussianReal ..)
  have hV : Var[bridge B t; P] = (t : ℝ) * (1 - t) := by
    unfold bridge; rw [variance_fun_sub (h2 t) ((h2 1).const_mul _), covariance_const_mul_right,
      variance_const_mul, hv, hv, hB.covariance_eval]; simp [min_eq_left ht'.le]; ring
  have hp : 0 < (t : ℝ) * (1 - t) :=
    mul_pos (show 0 < t.val from ht) (sub_pos.2 (show t.val < 1 from ht'))
  have : NullSingletonClass (gaussianReal P[bridge B t] Var[bridge B t; P].toNNReal) :=
    nullSingletonClass_gaussianReal (by rw [hV]; exact (Real.toNNReal_pos.2 hp).ne')
  apply ae_of_ae_map (p := (· ≠ 0)) hG.aemeasurable
  rw [hG.map_eq_gaussianReal]; exact Measure.ae_ne _ _

private abbrev law (n : ℕ) := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 (1 / (n : ℝ≥0)))

private lemma rot_mp (r : Fin n) : MeasurePreserving (rot r) (law n) (law n) := by
  convert measurePreserving_piCongrLeft (α := fun _ : Fin n ↦ ℝ)
    (fun _ ↦ gaussianReal 0 (1 / (n : ℝ≥0)))
    (Equiv.addRight r).symm using 1
  funext v i; simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, rot]

-- Rotate a potential tie back to a zero at a strictly interior time.
private lemma distinct (hB : IsPreBrownianReal B P) (n : ℕ) [NeZero n] :
    ∀ᵐ v ∂law n, Function.Injective (fun i : Fin n ↦ H v i.val) := by
  have hn : 0 < n := NeZero.pos _
  have hn' : (0 : ℝ≥0) < n := by exact_mod_cast hn
  have hh (i : Fin n) (hi : i ≠ 0) : ∀ᵐ v ∂law n, H v i.val ≠ 0 := by
    apply ((rowLaw hB n).ae_iff
      (measurableSet_setOfPred.1 (measurableSet_eq_fun (mH _) measurable_const).compl)).1
    have hi' : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)
    have ha : 0 < mesh n i.val := div_pos (by exact_mod_cast hi') hn'
    have hb : mesh n i.val < 1 := (div_lt_one hn').2 (by exact_mod_cast i.isLt)
    filter_upwards [nonzero hB ha hb, hB.eval_zero_ae_eq_zero] with ω h h0
    rwa [path_height n ω h0 i.isLt.le]
  have hp (r i : Fin n) (hi : i ≠ r) : ∀ᵐ v ∂law n, H v i.val ≠ H v r.val := by
    have hj : i - r ≠ 0 := sub_ne_zero.mpr hi
    have hg := ((rot_mp r).hasLaw.ae_iff (p := fun v ↦ H v (i - r).val ≠ 0)
      (measurableSet_setOfPred.1 (measurableSet_eq_fun (mH _) measurable_const).compl)).2 (hh _ hj)
    filter_upwards [hg] with v hv
    simpa only [shift, sub_add_cancel, ne_eq, sub_eq_zero] using hv
  have hall := ae_all_iff.2 fun r : Fin n ↦ ae_all_iff.2 fun i : Fin n ↦
    (show ∀ᵐ v ∂law n, i ≠ r → H v i.val ≠ H v r.val from by
      by_cases hi : i = r
      · exact ae_of_all _ fun _ h ↦ False.elim (h hi)
      · exact (hp r i hi).mono fun v h _ ↦ h)
  filter_upwards [hall] with v hv; intro i r h; by_contra he; exact hv r i he h

private lemma grid_mean (hB : IsPreBrownianReal B P) (n : ℕ) [NeZero n] (f : ℕ → ℝ) :
    (∫ ω, f (rank (D B n ω) 0) ∂P) = (∑ i : Fin n, f i.val) / n := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 1).isProbabilityMeasure
  let g (r : Fin n) (v : Fin n → ℝ) := f (rank v r)
  have gm (r) : Measurable (g r) := (measurable_of_countable f).comp (mrank r)
  have gi (r) : Integrable (g r) (law n) := by
    let M := ∑ j ∈ Finset.range (n + 1), |f j|
    apply (integrable_const M).mono' (gm r).aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
    have hb : rank v r ≤ n := (Finset.card_filter_le _ _).trans_eq (by simp)
    exact Finset.single_le_sum (f := fun j ↦ |f j|) (fun j _ ↦ abs_nonneg _)
      (Finset.mem_range.2 (by omega : rank v r < n + 1))
  have same (r) : (∫ v, g r v ∂law n) = ∫ v, g 0 v ∂law n := by
    convert (rot_mp r).hasLaw.integral_comp (f := g 0) (gm 0).aestronglyMeasurable using 1
    congr 1; ext v; exact congrArg f (rank_zero v r).symm
  -- Every rank occurs once per orbit, and the Gaussian row law is rotation invariant.
  have he : (∫ v, ∑ r, g r v ∂law n) = ∑ i : Fin n, f i.val := by
    trans ∫ _ : Fin n → ℝ, ∑ i : Fin n, f i.val ∂law n
    swap; · simp
    apply integral_congr_ae; filter_upwards [distinct hB n] with v hv
    obtain ⟨e, he⟩ := ranks v hv
    simpa only [g, ← he] using Equiv.sum_comp e (fun i ↦ f i.val)
  rw [integral_finsetSum _ (fun i _ ↦ gi i)] at he
  simp_rw [same] at he
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  change (∫ ω, (g 0 ∘ D B n) ω ∂P) = _; rw [(rowLaw hB n).integral_comp (gm 0).aestronglyMeasurable]
  exact (eq_div_iff (by exact_mod_cast NeZero.ne n : (n : ℝ) ≠ 0)).2 (by linarith)

private abbrev U : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)

private instance : IsProbabilityMeasure U := ⟨by simp [U, Real.volume_Ico]⟩

private def idx (n : ℕ) (t : ℝ) := ⌊t * n⌋₊

private lemma mesh_sum (n : ℕ) [NeZero n] (g : ℕ → ℝ) :
    (∫ t, g (idx n t) ∂U) = (∑ i : Fin n, g i.val) / n := by
  change (∫ t in Ico (0 : ℝ) 1, g ⌊t * n⌋₊) = _
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_right (fun x : ℝ ↦ g ⌊x⌋₊) (by exact_mod_cast NeZero.ne n),
    zero_mul, one_mul, intervalIntegral.integral_comp_natFloor_eq_sum, ← Fin.sum_univ_eq_sum_range]
  simp [div_eq_inv_mul]

private def signBit (x : ℝ) : ℝ := if 0 < x then 1 else 0

private lemma mBit : Measurable signBit :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

private def occ (B : ℝ≥0 → Ω → ℝ) (ω : Ω) := ∫ t, signBit (bridge B t.toNNReal ω) ∂U

private def count (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  (Finset.univ.filter fun i : Fin n ↦ 0 < bridge B (mesh n i.val) ω).card

omit [MeasurableSpace Ω] in
private lemma count_rank (n : ℕ) [NeZero n] (ω : Ω) (h0 : B 0 ω = 0) :
    count B n ω = rank (D B n ω) 0 := by
  unfold count rank; congr 1; apply Finset.filter_congr; intro i _
  rw [path_height n ω h0 i.isLt.le]; simp [H]

private lemma count_mean (hB : IsPreBrownianReal B P) (n : ℕ) [NeZero n] (g : ℕ → ℝ) :
    (∫ ω, g (count B n ω) ∂P) = (∑ i : Fin n, g i.val) / n := by
  apply Eq.trans (integral_congr_ae ?_) (grid_mean hB n g)
  filter_upwards [hB.eval_zero_ae_eq_zero] with ω h; rw [count_rank n ω h]

private lemma regularLaw (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) : HasLaw (occ B) U P := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 1).isProbabilityMeasure
  have hc' (ω : Ω) : Continuous (fun t : ℝ ↦ bridge B t.toNNReal ω) :=
    ((hc ω).comp continuous_real_toNNReal).sub
      ((NNReal.continuous_coe.comp continuous_real_toNNReal).mul continuous_const)
  have hm' (t : ℝ) : Measurable (bridge B t.toNNReal) := (hm _).sub ((hm _).const_mul _)
  have joint := measurable_uncurry_of_continuous_of_measurable hc' hm'
  have hocc : Measurable (occ B) :=
    ((mBit.comp joint).stronglyMeasurable.integral_prod_left' (μ := U)).measurable
  have hz : ∀ᵐ ω ∂P, ∀ᵐ t ∂U, bridge B t.toNNReal ω ≠ 0 := by
    apply (MeasureTheory.Measure.ae_ae_comm (μ := U) (ν := P)
      (p := fun (t : ℝ) ω ↦ bridge B t.toNNReal ω ≠ 0)
      (measurableSet_eq_fun joint measurable_const).compl).1
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ico,
      ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with t ht h0
    exact nonzero hB.toIsPreBrownianReal (Real.toNNReal_pos.2 (lt_of_le_of_ne ht.1 h0.symm))
      (by exact_mod_cast (show (t.toNNReal : ℝ) < 1 by rw [Real.coe_toNNReal _ ht.1]; exact ht.2))
  let approx (m : ℕ) (ω : Ω) := (count B (m + 1) ω : ℝ) / (m + 1)
  let point (m : ℕ) (t : ℝ) := ((idx (m + 1) t : ℕ) : ℝ) / (m + 1)
  have mpt (m : ℕ) : Measurable (point m) :=
    ((measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp
      ((measurable_id.mul_const ((m + 1 : ℕ) : ℝ)).nat_floor)).div_const _
  have hpt {t : ℝ} (ht : 0 ≤ t) : Tendsto (point · t) atTop (𝓝 t) := by
    have h := (tendsto_nat_floor_mul_div_atTop ht).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
    simpa only [Function.comp_def, Nat.cast_add_one, point, idx] using h
  -- Off the path's zero set, the signs at the left grid points eventually agree.
  have halim : ∀ᵐ ω ∂P, Tendsto (approx · ω) atTop (𝓝 (occ B ω)) := by
    filter_upwards [hz] with ω hω
    let val (t : ℝ) := signBit (bridge B t.toNNReal ω)
    have hma : Measurable val := mBit.comp (hc' ω).measurable
    have hlim : Tendsto (fun m ↦ ∫ t, val (point m t) ∂U) atTop (𝓝 (occ B ω)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      · intro m; apply Measurable.aestronglyMeasurable; exact hma.comp (mpt m)
      · exact integrable_const _
      · intro m; exact ae_of_all _ fun t ↦ by dsimp [val, signBit]; split <;> norm_num
      · filter_upwards [hω, ae_restrict_mem (μ := volume) measurableSet_Ico] with t hne ht
        have h := (hc' ω).continuousAt.tendsto.comp (hpt ht.1)
        rcases lt_or_gt_of_ne hne with hn | hp
        · apply tendsto_const_nhds.congr'; filter_upwards [h.eventually_lt_const hn] with m hm'
          change (if 0 < bridge B t.toNNReal ω then (1 : ℝ) else 0) = _
          change bridge B (point m t).toNNReal ω < 0 at hm'
          change _ = (if 0 < bridge B (point m t).toNNReal ω then 1 else 0)
          rw [ite_eq_right hn.not_gt, ite_eq_right hm'.not_gt]
        · apply tendsto_const_nhds.congr'; filter_upwards [h.eventually_const_lt hp] with m hm'
          change (if 0 < bridge B t.toNNReal ω then (1 : ℝ) else 0) = _
          change 0 < bridge B (point m t).toNNReal ω at hm'
          change _ = (if 0 < bridge B (point m t).toNNReal ω then 1 else 0)
          rw [ite_eq_left hp, ite_eq_left hm']
    apply hlim.congr; intro m
    let g (k : ℕ) := val ((k : ℝ) / (m + 1))
    change (∫ t, g (idx (m + 1) t) ∂U) = _; rw [mesh_sum]; simp only [Nat.cast_add_one]
    congr 1
    have eqt (k : ℕ) : ((k : ℝ) / (m + 1)).toNNReal = mesh (m + 1) k := by
      ext; simp [mesh, Real.coe_toNNReal _ (by positivity : 0 ≤ (k : ℝ) / (m + 1))]
    simp only [g, val, signBit, eqt, Finset.sum_boole, count]
  have ham (m) : Measurable (approx m) := by
    unfold approx count; simp only [Finset.card_filter]
    apply Measurable.div_const; apply (measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp
    apply Finset.measurable_sum; intro i _; apply Measurable.ite _ measurable_const measurable_const
    exact measurableSet_lt measurable_const ((hm _).sub ((hm _).const_mul _))
  refine ⟨hocc.aemeasurable, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_⟩
  rw [integral_map hocc.aemeasurable f.continuous.aestronglyMeasurable]
  have left := tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ ‖f‖)
    (fun m ↦ (f.continuous.measurable.comp (ham m)).aestronglyMeasurable) (integrable_const _)
    (fun m ↦ ae_of_all _ fun ω ↦ f.norm_coe_le_norm (approx m ω))
    (halim.mono fun ω h ↦ f.continuous.continuousAt.tendsto.comp h)
  have right : Tendsto (fun m ↦ ∫ t, f (point m t) ∂U) atTop (𝓝 (∫ t, f t ∂U)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    · intro m; apply Measurable.aestronglyMeasurable; exact f.continuous.measurable.comp (mpt m)
    · exact integrable_const _
    · intro m; exact ae_of_all _ fun t ↦ f.norm_coe_le_norm _
    · exact (ae_restrict_mem measurableSet_Ico).mono fun t ht ↦
        f.continuous.continuousAt.tendsto.comp (hpt ht.1)
  apply tendsto_nhds_unique left (right.congr fun m ↦ ?_)
  let g (k : ℕ) := f ((k : ℝ) / (m + 1))
  exact (mesh_sum (m + 1) g).trans (count_mean hB.toIsPreBrownianReal (m + 1) g).symm

/-- **The positive grid count of a Brownian bridge is discrete uniform.** Suppose $B$ has standard
Brownian finite-dimensional laws. For $n\ge1$, the number of grid points $i/n$, $0\le i<n$,
at which $B_{i/n}-(i/n)B_1$ is positive is uniform
on $\{0,\ldots,n-1\}$.

Source: Z. Kabluchko, V. Vysotsky and D. Zaporozhets, *A multidimensional analogue of the
arcsine law for the number of positive terms in a random walk*,
[§1.3, (17), p. 7](https://arxiv.org/pdf/1610.02861#page=7), reporting Sparre Andersen's
discrete uniform law for one-dimensional exchangeable bridges in general position, here
specialized to the centered Brownian grid. -/
public theorem _root_.ProbabilityTheory.IsPreBrownianReal.bridge_positive_grid_count
    (hB : IsPreBrownianReal B P) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    let N (ω : Ω) := (Finset.univ.filter fun i : Fin n ↦
      0 < B ((i.val : ℝ≥0) / n) ω - ((i.val : ℝ) / n) * B 1 ω).card
    P.real {ω | N ω = k} = if k < n then 1 / (n : ℝ) else 0 := by
  intro N
  have : NeZero n := ⟨hn.ne'⟩
  have he : N = count B n := by funext ω; simp [N, count, bridge, mesh]
  rw [he]
  let S := {ω | count B n ω = k}
  let f (j : ℕ) : ℝ := if j = k then 1 else 0
  have ham : AEMeasurable (count B n) P :=
    ((mrank 0).comp_aemeasurable (rowLaw hB n).aemeasurable).congr
    (hB.eval_zero_ae_eq_zero.mono fun ω h ↦ (count_rank n ω h).symm)
  have hs : NullMeasurableSet S P := ham.nullMeasurable (measurableSet_singleton k)
  have hint : (∫ ω, f (count B n ω) ∂P) = P.real S := by
    have heq : (fun ω ↦ f (count B n ω)) = S.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp [S, f, Set.indicator_apply]
    rw [heq]
    rw [integral_indicator₀ hs, setIntegral_const]; simp
  rw [← hint, count_mean hB]
  by_cases hk : k < n
  · let i : Fin n := ⟨k, hk⟩
    have hf (j : Fin n) : f j.val = if j = i then 1 else 0 := by simp [f, i, Fin.ext_iff]
    simp [hf, hk]
  · have hf (j : Fin n) : f j.val = 0 := by simp [f, show j.val ≠ k by have := j.isLt; omega]
    simp [hf, hk]

/-- **Uniform occupation time of a Brownian bridge.** Let $B$ be standard real Brownian motion.
The length of time in $[0,1]$ for which $B_t-tB_1$ is strictly positive is uniform on $[0,1]$.

Sources:
- P. Lévy, *Sur certains processus stochastiques homogènes*,
  [§8, (47), p. 323](https://www.numdam.org/item/CM_1940__7__283_0.pdf#page=42), for the
  Brownian bridge with both endpoints zero.
- F. Aurzada, L. Döring and H. H. Pitters, *Occupation times and areas derived from random
  sampling*, [Theorem 4, p. 6](https://arxiv.org/pdf/2406.09886#page=6), for the extension to
  $X_t-tX_1$ when $X$ is a Lévy process and $X_1$ has no atoms. -/
public theorem _root_.ProbabilityTheory.IsBrownianReal.bridge_positive_occupation
    (hB : IsBrownianReal B P) :
    HasLaw (fun ω ↦ volume.real {t : ℝ | t ∈ Ico 0 1 ∧ 0 < B t.toNNReal ω - t * B 1 ω})
      (volume.restrict (Ico (0 : ℝ) 1)) P := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 1).isProbabilityMeasure
  have hC := hB.toIsPreBrownianReal.congr (fun t ↦ (hB.aemeasurable t).ae_eq_mk)
  obtain ⟨W, hm, hc, hW, hBM⟩ := hC.exists_isBrownianReal_modification
    (fun t ↦ (hB.aemeasurable t).measurable_mk)
  have he (t) : W t =ᵐ[P] B t := (hW t).trans (hB.aemeasurable t).ae_eq_mk.symm
  let d := TopologicalSpace.denseSeq ℝ≥0
  apply (regularLaw hBM hm hc).congr
  filter_upwards [hB.cont, ae_all_iff.2 (fun n : ℕ ↦ he (d n))] with ω hBc hd
  have hall (t) : W t ω = B t ω := (TopologicalSpace.denseRange_denseSeq ℝ≥0).induction_on
    (p := fun s ↦ W s ω = B s ω) t (isClosed_eq (hc ω) hBc) hd
  let S := {t : ℝ | 0 < bridge W t.toNNReal ω}
  have hs : MeasurableSet S := measurableSet_lt measurable_const
    (((hc ω).comp continuous_real_toNNReal).measurable.sub
      ((NNReal.continuous_coe.comp continuous_real_toNNReal).measurable.mul_const _))
  have hset : {t : ℝ | t ∈ Ico 0 1 ∧ 0 < B t.toNNReal ω - t * B 1 ω} = S ∩ Ico 0 1 := by
    ext t; change (_ ∧ _) ↔ (_ ∧ _); by_cases ht : t ∈ Ico (0 : ℝ) 1
    · simp only [ht, true_and, and_true, S, mem_ofPred_eq, bridge, hall, Real.coe_toNNReal _ ht.1]
    · simp [ht]
  rw [hset, ← measureReal_restrict_apply hs]
  exact (integral_indicator_one (μ := U) hs).symm

end ProbabilityTheory.BridgeOccupation
