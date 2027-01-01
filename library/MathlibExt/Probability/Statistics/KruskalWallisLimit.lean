/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.KruskalWallisRankSumMoments
import MathlibExt.Probability.Statistics.KruskalWallisFourthMoments
public import MathlibExt.Probability.Distributions.ChiSquare
import MathlibExt.Probability.Statistics.GlivenkoCantelli
import MathlibExt.Probability.Statistics.Nonparametric.RankFreeness
import MathlibExt.Probability.Statistics.Slutsky
import MathlibExt.Probability.Distributions.CochranTheorem
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The permutation-null chi-square limit for Kruskal–Wallis -/

open MeasureTheory ProbabilityTheory Filter Topology Set Finset
open scoped NNReal ENNReal BigOperators BoundedContinuousFunction
open MathlibExt.Probability.Statistics
open MathlibExt.Probability.Statistics.Measurement (sampleRank)
namespace WantedExt.Probability.Statistics.KruskalWallisWanted
noncomputable section

private abbrev Stream := ℕ → unitInterval

private abbrev μ : Measure Stream := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)

private abbrev rowLaw (N : ℕ) := Measure.pi fun _ : Fin N ↦ (volume : Measure unitInterval)

private def u (k : ℕ) (w : Stream) : ℝ := w k

private def row (N : ℕ) (w : Stream) (i : Fin N) := w i.val

private def uscore (x : ℝ) := Real.sqrt 12 * (x - 1 / 2)

private def score (k : ℕ) (w : Stream) := uscore (u k w)

private def sumScore (n : ℕ) (w : Stream) := (Real.sqrt n)⁻¹ * ∑ k ∈ range n, score k w

private lemma prefixLaw {F : Type*} [Fintype F] (idx : F → ℕ) (hi : Function.Injective idx) :
    HasLaw (fun w : Stream ↦ fun k ↦ w (idx k)) (Measure.pi fun _ : F ↦ (volume :
      Measure unitInterval)) μ := by
  have eval (k : F) : HasLaw (fun w : Stream ↦ w (idx k)) volume μ :=
    ⟨(measurable_pi_apply _).aemeasurable, Measure.infinitePi_map_eval ..⟩
  apply iIndepFun.hasLaw_pi eval
  exact (iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)).precomp hi

private lemma row_law (N : ℕ) : HasLaw (row N) (rowLaw N) μ := prefixLaw Fin.val Fin.val_injective

private lemma u_law (k : ℕ) : HasLaw (u k) (volume.restrict (Icc (0 : ℝ) 1)) μ :=
  unitInterval.measurePreserving_coe.hasLaw.comp ⟨(measurable_pi_apply k).aemeasurable,
    Measure.infinitePi_map_eval ..⟩

private lemma u_ind : iIndepFun u μ := iIndepFun_infinitePi (fun _ ↦ measurable_subtype_coe)

private lemma score_mean : ∫ w, score 0 w ∂μ = 0 := by
  change ∫ w, (uscore ∘ u 0) w ∂μ = 0
  rw [(u_law 0).integral_comp (by unfold uscore; fun_prop), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  unfold uscore
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (f := fun x : ℝ ↦
    x) (g := fun _ ↦ (1 / 2 : ℝ)) (continuous_id.intervalIntegrable ..) intervalIntegrable_const]
  norm_num

private lemma score_var : ∫ w, (score 0 ^ 2) w ∂μ = 1 := by
  change ∫ w, ((fun z ↦ uscore z ^ 2) ∘ u 0) w ∂μ = 1
  rw [(u_law 0).integral_comp (by unfold uscore; fun_prop), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have eq (x : ℝ) : uscore x ^ 2 = 12 * x ^ 2 - 12 * x + 3 := by
    unfold uscore
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  simp_rw [eq]
  rw [intervalIntegral.integral_add
    (by apply Continuous.intervalIntegrable; fun_prop) intervalIntegrable_const,
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  norm_num

private lemma score_m (k : ℕ) : Measurable (score k) := by
  unfold score uscore u
  fun_prop

private lemma score_sum_m (n : ℕ) : Measurable (sumScore n) := measurable_const.mul
    (Finset.measurable_sum _ (fun k _ ↦ score_m k))

private lemma scalar_clt : TendstoInDistribution sumScore atTop id (fun _ ↦
    μ) (gaussianReal 0 1) := by
  apply tendstoInDistribution_inv_sqrt_mul_sum ⟨measurable_id.aemeasurable,
    Measure.map_id⟩ score_mean score_var
  · exact u_ind.comp (fun _ ↦ uscore) (fun _ ↦ by unfold uscore; fun_prop)
  · intro i
    exact ((u_law i).identDistrib (u_law 0)).comp (by unfold uscore; fun_prop)

private abbrev sized {C N : ℕ} (g : Fin N → Fin C) (i : Fin C) := univ.filter fun j ↦ g j = i

private def groupSum {C N : ℕ} (g : Fin N → Fin C) (w : Stream) (i : Fin C) :=
  (Real.sqrt (sampleSize g i))⁻¹ * ∑ k ∈ sized g i, score k.val w

private lemma size_sum {C N : ℕ} (g : Fin N → Fin C) : ∑ i, (sampleSize g i : ℝ) = N := by
  simpa [sampleSize] using (sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := g) (fun _ _ ↦
    mem_univ _) (fun _ ↦ (1 : ℝ)))

private lemma group_meas {C N : ℕ} (g : Fin N → Fin C) : Measurable (groupSum g) :=
  measurable_pi_iff.mpr fun i ↦ measurable_const.mul (Finset.measurable_sum (sized g i) (fun k _ ↦
    score_m k.val))

-- Sample a fresh stream for each group. Reading exactly its first n_i entries has the
-- pooled product law under any deterministic assignment of the N positions to the groups.

private abbrev GSpace (C : ℕ) := Fin C → Stream

private abbrev GMeasure (C : ℕ) := Measure.pi (fun _ : Fin C ↦ μ)

private def enumerate {C N : ℕ} (g : Fin N → Fin C) (i : Fin C) := (sized g i).orderIsoOfFin
    (show (sized g i).card = sampleSize g i from rfl)

private def slot {C N : ℕ} (g : Fin N → Fin C) (k : Fin N) := ((enumerate g (g k)).symm ⟨k,
    by simp [sized]⟩).val

private def grouped {C N : ℕ} (g : Fin N → Fin C) (w : GSpace C) (k : Fin N) := w (g k) (slot g k)

private lemma grouped_law {C N : ℕ} (g : Fin N → Fin C) :
    HasLaw (grouped g) (rowLaw N) (GMeasure C) := by
  classical
  have hm : Measurable (grouped g) := measurable_pi_iff.mpr fun k ↦
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  refine ⟨hm.aemeasurable, (Measure.pi_eq (fun S hS ↦ ?_)).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hS)]
  let part (i : Fin C) : Set Stream :=
    {w | ∀ j : Fin (sampleSize g i), w j.val ∈ S (enumerate g i j).val}
  have eq : grouped g ⁻¹' (Set.univ : Set (Fin N)).pi S = Set.univ.pi part := by
    ext w
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, part, mem_ofPred_eq,
      grouped]
    constructor
    · intro h i j
      have v := h (enumerate g i j).val
      have e : g (enumerate g i j).val = i := (mem_filter.mp (enumerate g i j).property).2
      have aux (i : Fin C) (k : Fin N) (hi : g k = i) :
          slot g k = ((enumerate g i).symm ⟨k, by simp [sized, hi]⟩).val := by
        subst i
        rfl
      have es : slot g (enumerate g i j).val = j.val := by rw [aux i _ e]; simp
      simpa only [e, es] using v
    · intro h k; let k' : sized g (g k) := ⟨k, by simp [sized]⟩
      simpa only [slot, k', OrderIso.apply_symm_apply] using h (g k) ((enumerate g (g k)).symm k')
  rw [eq, Measure.pi_pi]; symm
  rw [← prod_fiberwise_of_maps_to (g := g) (t := univ) (fun _ _ ↦ mem_univ _)]
  apply prod_congr rfl; intro i _
  have e : μ (part i) = ∏ j : Fin (sampleSize g i), volume (S (enumerate g i j).val) := by
    have law := prefixLaw (fun j : Fin (sampleSize g i) ↦ j.val) Fin.val_injective
    have set_eq : part i =
        (fun w : Stream ↦ fun j : Fin (sampleSize g i) ↦ w j.val) ⁻¹'
          (Set.univ.pi (fun j ↦ S (enumerate g i j).val)) := by
      ext w
      simp [part, Set.mem_pi]
    rw [set_eq]
    let B := Set.univ.pi (fun j : Fin (sampleSize g i) ↦ S (enumerate g i j).val)
    have mb : MeasurableSet B := MeasurableSet.univ_pi (fun j ↦ hS _)
    change μ ((row (sampleSize g i)) ⁻¹' B) = _
    calc _ = (rowLaw (sampleSize g i)) B := by
           rw [← (row_law _).map_eq, Measure.map_apply_of_aemeasurable (row_law _).aemeasurable mb]
         _ = _ := Measure.pi_pi ..
  rw [e]; symm
  exact ((enumerate g i).toEquiv.prod_comp (fun j : sized g i ↦
    volume (S j.val))).trans (prod_coe_sort (sized g i) (fun j ↦ volume (S j)))

private def groupFn {C N : ℕ} (g : Fin N → Fin C) (v : Fin N → unitInterval) (i : Fin C) :=
  (Real.sqrt (sampleSize g i))⁻¹ * ∑ k ∈ sized g i, uscore (v k)

private lemma groupFn_m {C N : ℕ} (g : Fin N → Fin C) : Measurable (groupFn g) := by
  apply measurable_pi_iff.mpr; intro i
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro k _
  unfold uscore
  fun_prop

private lemma slot_enum {C N : ℕ} (g : Fin N → Fin C) (i : Fin C) (j : Fin (sampleSize g i)) :
    slot g (enumerate g i j).val = j.val := by
  have aux (k : Fin N) (i : Fin C) (hi : g k = i) :
          slot g k = ((enumerate g i).symm ⟨k, by simp [sized, hi]⟩).val := by
    subst i
    rfl
  rw [aux _ i (mem_filter.mp (enumerate g i j).property).2]; simp

private lemma grouped_sum {C N : ℕ} (g : Fin N → Fin C) (w : GSpace C) (i : Fin C) :
    groupFn g (grouped g w) i = sumScore (sampleSize g i) (w i) := by
  unfold groupFn sumScore; congr 1
  rw [← sum_coe_sort (sized g i), ← (enumerate g i).toEquiv.sum_comp (fun j : sized g i ↦
    uscore (grouped g w j.val)), ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  change uscore (w (g (enumerate g i j).val) (slot g (enumerate g i j).val) : ℝ) = _
  rw [slot_enum, (mem_filter.mp (enumerate g i j).property).2]
  rfl

private abbrev normal : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩

private abbrev normals (C : ℕ) := Measure.pi (fun _ : Fin C ↦ gaussianReal 0 1)

private def scoreLaw (n : ℕ) : ProbabilityMeasure ℝ := ⟨μ.map (sumScore n),
    ⟨by rw [Measure.map_apply (score_sum_m n) MeasurableSet.univ]; simp⟩⟩

private lemma group_clt {C : ℕ} {N : ℕ → ℕ} (g : (m : ℕ) → Fin (N m) → Fin C)
    (hsize : ∀ i, Tendsto (fun m ↦ sampleSize (g m) i) atTop atTop) :
    TendstoInDistribution (fun m ↦ groupSum (g m)) atTop id (fun _ ↦ μ) (normals C) := by
  have sc : Tendsto scoreLaw atTop (𝓝 normal) := by
    have h := scalar_clt.tendsto
    change Tendsto (fun n ↦ scoreLaw n) _ _
    simpa only [Measure.map_id, scoreLaw, normal] using h
  have hlim := ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr (fun i : Fin C ↦ sc.comp (hsize i)))
  have block (m : ℕ) : μ.map (groupSum (g m)) = (ProbabilityMeasure.pi (fun i ↦
    scoreLaw (sampleSize (g m) i)) : Measure (Fin C → ℝ)) := by
    change μ.map (groupFn (g m) ∘ row _) = Measure.pi _
    have rowm : Measurable (row (N m)) := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.val
    have gm : Measurable (grouped (g m)) := measurable_pi_iff.mpr fun k ↦
      (measurable_pi_apply _).comp (measurable_pi_apply _)
    rw [← Measure.map_map (groupFn_m _) rowm, (row_law _).map_eq, ←(grouped_law (g m)).map_eq,
      Measure.map_map (groupFn_m _) gm]
    have eq : groupFn (g m) ∘ grouped (g m) = fun w i ↦ sumScore (sampleSize (g m) i) (w i) :=
      funext fun w ↦ funext (grouped_sum (g m) w)
    rw [eq]; exact Measure.pi_map_pi (fun i ↦ (score_sum_m _).aemeasurable)
  refine ⟨fun m ↦ (group_meas _).aemeasurable, measurable_id.aemeasurable, ?_⟩
  simp only [Measure.map_id]
  exact hlim.congr (fun m ↦ ProbabilityMeasure.toMeasure_injective (block m).symm)

-- At an observation the empirical CDF is its (tie-free) rank divided by N. The errors
-- relative to the uniform scores are exchangeable, not independent.

private def ec {N : ℕ} (v : Fin N → unitInterval) (i : Fin N) : ℝ :=
  (∑ j, if v j ≤ v i then (1 : ℝ) else 0) / N

private def err {N : ℕ} (i : Fin N) (v : Fin N → unitInterval) : ℝ := ec v i - v i

private def D {N : ℕ} (i : Fin N) (w : Stream) := err i (row N w)

private lemma error_m {N : ℕ} (i : Fin N) : Measurable (err i) := by
  unfold err ec
  apply Measurable.sub _ (measurable_subtype_coe.comp (measurable_pi_apply _))
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro j _
  exact Measurable.ite (measurableSet_le (measurable_pi_apply _)
    (measurable_pi_apply _)) measurable_const measurable_const

private lemma d_m {N : ℕ} (i : Fin N) : Measurable (D i) := (error_m i).comp
    (measurable_pi_iff.mpr fun k : Fin N ↦ measurable_pi_apply k.val)

private lemma d_bound {N : ℕ} (i : Fin N) (w : Stream) : |D i w| ≤ 1 := by
  let v := row N w
  have hn : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_le _ |>.trans_lt i.isLt)
  have a : 0 ≤ ec v i := div_nonneg (sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) hn.le
  have b : ec v i ≤ 1 := (div_le_one hn).mpr (by simpa using (sum_le_sum (s := univ) (f := fun j ↦
    if v j ≤ v i then (1 : ℝ) else 0) (g := fun _ ↦ 1) (fun j _ ↦ by split_ifs <;> norm_num)))
  change |ec v i - (v i : ℝ)| ≤ 1
  rw [abs_le]
  constructor <;> linarith [(v i).2.1, (v i).2.2]

private lemma d_prod_int {N : ℕ} (i j : Fin N) : Integrable (fun w ↦ D i w * D j w) μ :=
  Integrable.of_bound ((d_m i).mul (d_m j)).aestronglyMeasurable 1 (ae_of_all _ fun w ↦
    by rw [Real.norm_eq_abs, abs_mul]; simpa using
    mul_le_mul (d_bound i w) (d_bound j w) (abs_nonneg _) zero_le_one)

private def gram {N : ℕ} (i j : Fin N) := ∫ w, D i w * D j w ∂μ

private lemma perm_gram {N : ℕ} (π : Equiv.Perm (Fin N)) (i j : Fin N) : gram (π i) (π j) =
    gram i j := by
  let F (v : Fin N → unitInterval) := err i v * err j v
  have perm (k : Fin N) (v : Fin N → unitInterval) : err k (v ∘ π) = err (π k) v := by
    unfold err ec
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp π (fun l ↦ if v l ≤ v (π k) then (1 : ℝ) else 0)]
  have h := prefixLaw (fun k ↦ (π k).val) (Fin.val_injective.comp π.injective)
  have m : Measurable F := (error_m i).mul (error_m j)
  calc
    _ = ∫ w, F ((row N w) ∘ π) ∂μ := by
      apply integral_congr_ae
      apply ae_of_all
      intro w
      dsimp only [F]
      rw [perm, perm]
      rfl
    _ = ∫ v, F v ∂rowLaw N := h.integral_comp m.aestronglyMeasurable
    _ = _ := ((row_law N).integral_comp m.aestronglyMeasurable).symm

private def diag (N : ℕ) : ℝ := if h : 0 < N then gram (⟨0, h⟩ : Fin N) ⟨0, h⟩ else 0

private lemma diag_eq {N : ℕ} (i : Fin N) : gram i i = diag N := by
  have h : 0 < N := (Nat.zero_le _).trans_lt i.isLt
  rw [diag, dite_eq_left h]; let z : Fin N := ⟨0, h⟩
  simpa [z] using perm_gram (Equiv.swap z i) z z

private lemma diag_lim : Tendsto diag atTop (𝓝 0) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  let i (n : ℕ) : Fin (n + 1) := 0
  have gc := GlivenkoCantelliWanted.glivenko_cantelli u (fun k ↦ measurable_subtype_coe.comp
    (measurable_pi_apply _)) u_ind (fun k ↦ (u_law k).identDistrib (u_law 0))
  have eq (n : ℕ) (w : Stream) : ec (row (n + 1) w) (i n) =
    (GlivenkoCantelliWanted.empiricalCount u n w (u 0 w) : ℝ) / (n + 1 : ℕ) := by
    unfold ec GlivenkoCantelliWanted.empiricalCount
    rw [card_filter]
    push_cast
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  have cdf (w : Stream) : (μ (u 0 ⁻¹' Set.Iic (u 0 w))).toReal = u 0 w := by
    have eq : u 0 ⁻¹' Set.Iic (u 0 w) = (fun x : Stream ↦ x 0) ⁻¹' Set.Iic (w 0) := rfl
    rw [eq, ← Measure.map_apply (measurable_pi_apply _) measurableSet_Iic,
      Measure.infinitePi_map_eval, unitInterval.volume_Iic, ENNReal.toReal_ofReal (w 0).2.1]
    rfl
  have lim : ∀ᵐ w ∂μ, Tendsto (fun n ↦ D (i n) w) atTop (𝓝 0) := by
    filter_upwards [gc] with w h
    rw [Metric.tendsto_atTop]
    intro ε he
    obtain ⟨n, hn⟩ := h ε he
    refine ⟨n, fun k hk ↦ ?_⟩
    simp only [Real.dist_eq, sub_zero, D, err, eq]
    change |_ / (_ : ℝ) - u 0 w| < ε
    simpa only [cdf w] using hn k hk (u 0 w)
  have cl := tendsto_integral_of_dominated_convergence (μ := μ) (F := fun n w ↦
    D (i n) w * D (i n) w) (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))
    (fun n ↦ (d_prod_int (i n) (i n)).aestronglyMeasurable) (integrable_const _) (fun n ↦
      ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        simpa using mul_le_mul (d_bound (i n) w) (d_bound (i n) w) (abs_nonneg _) zero_le_one)
      (lim.mono fun w hw ↦ by simpa using hw.mul hw)
  simpa only [← diag_eq (i _), gram, integral_zero] using cl

-- The off-diagonal second moments agree. A zero-sum contrast cancels the common term,
-- so no rate in Glivenko–Cantelli is needed, only convergence of one diagonal entry.

private lemma gram_bound {N : ℕ} (hN : 2 ≤ N) (a : Fin N → ℝ) (h₀ : ∑ i, a i = 0) :
    ∫ w, (∑ i, a i * D i w) ^ 2 ∂μ ≤ (2 * diag N) * (∑ i, a i ^ 2) := by
  let z : Fin N := ⟨0, by omega⟩; let l : Fin N := ⟨1, by omega⟩; let b := gram z l
  have zl : z ≠ l := by
    intro e
    have := congrArg Fin.val e
    dsimp [z, l] at this
    omega
  have off {i j : Fin N} (h : i ≠ j) : gram i j = b := by
    obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (fun t ↦ cond t l z) (fun t ↦
      cond t j i) (Bool.injective_iff.mpr zl) (Bool.injective_iff.mpr h)
    have hz : π z = i := hπ false
    have hl : π l = j := hπ true
    rw [← hz, ← hl]
    exact perm_gram π z l
  have bil (i j : Fin N) : Integrable (fun w ↦ (a i * a j) * (D i w * D j w)) μ :=
    (d_prod_int i j).const_mul _
  have sq_eq (w : Stream) : (∑ i, a i * D i w) ^ 2 = ∑ i, ∑ j, (a i * a j) * (D i w * D j w) := by
    rw [sq, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [sq_eq]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ bil i j))]
  simp_rw [integral_finsetSum _ (fun _ _ ↦ bil _ _), integral_const_mul]
  have entry (i j : Fin N) : gram i j = (if i = j then diag N - b else 0) + b := by by_cases e :
    i = j <;> simp_all [diag_eq]
  change (∑ i, ∑ j, a i * a j * gram i j) ≤ _
  simp_rw [entry, mul_add, sum_add_distrib]
  have cross : (∑ i, ∑ j, a i * a j * b) = 0 := by simp only [← sum_mul, ← mul_sum, h₀, mul_zero,
    zero_mul, sum_const_zero]
  have neg : -diag N ≤ b := by
    have q := integral_mono (f := fun w ↦ -(2 * (D z w * D l w))) (g := fun w ↦
      D z w * D z w + D l w * D l w) (((d_prod_int z l).const_mul 2).neg) ((d_prod_int z z).add
      (d_prod_int l l)) (fun w ↦ by nlinarith [sq_nonneg (D z w + D l w)])
    rw [integral_neg, integral_const_mul, integral_add (d_prod_int z z) (d_prod_int l l)] at q
    change -(2 * b) ≤ gram z z + gram l l at q; rw [diag_eq, diag_eq] at q; linarith
  rw [cross, add_zero]
  simp only [mul_ite, mul_zero, sum_ite_eq, Finset.mem_univ, ite_true, ← sq]
  rw [← sum_mul, mul_comm]
  gcongr
  linarith

private def p {N C : ℕ} (g : Fin N → Fin C) (i : Fin C) : ℝ := sampleSize g i / N

private def wt {N C : ℕ} (g : Fin N → Fin C) (i : Fin C) (k : Fin N) := (if g k = i then (1 :
    ℝ) else 0) - p g i

private lemma wt0 {N C : ℕ} (g : Fin N → Fin C) (i : Fin C) (hn : 0 < N) : ∑ k, wt g i k = 0 := by
  have nn : (N : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [wt, sum_sub_distrib, ← sum_filter, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, p, sampleSize]
  field_simp
  ring

private lemma wt_sq {N C : ℕ} (g : Fin N → Fin C) (i : Fin C) (hn : 0 < N) : ∑ k,
    (wt g i k) ^ 2 ≤ N := by
  have x : p g i ∈ Set.Icc 0 1 := ⟨by unfold p; positivity, (div_le_one (by exact_mod_cast hn)).mpr
    (by exact_mod_cast ((Finset.card_le_card (filter_subset _ _)).trans_eq (show (univ : Finset
    (Fin N)).card = N by simp) : sampleSize g i ≤ N))⟩
  calc _ ≤ ∑ _ : Fin N, (1 : ℝ) := sum_le_sum (fun k _ ↦
    by unfold wt; split_ifs <;> nlinarith [x.1, x.2, mul_nonneg x.1 (sub_nonneg.mpr x.2)])
       _ = _ := by simp

private def contrast {N C : ℕ} (g : Fin N → Fin C) (v : Fin N → ℝ) (i : Fin C) : ℝ :=
  Real.sqrt 12 / Real.sqrt N * ∑ k, wt g i k * v k

private def ranked {N C : ℕ} (g : Fin N → Fin C) (w : Stream) := contrast g (ec (row N w))

private def raw {N C : ℕ} (g : Fin N → Fin C) (w : Stream) := contrast g (fun k ↦ u k.val w)

private lemma rank_m {N C : ℕ} (g : Fin N → Fin C) : Measurable (ranked g) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro k _
  apply measurable_const.mul
  unfold ec
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro j _
  exact Measurable.ite (measurableSet_le (measurable_pi_apply j.val)
    (measurable_pi_apply k.val)) measurable_const measurable_const

private lemma residual {N C : ℕ} (g : Fin N → Fin C) (i : Fin C) (w : Stream) :
    ranked g w i - raw g w i = Real.sqrt 12 / Real.sqrt N * ∑ k, wt g i k * D k w := by
  unfold ranked raw contrast D err u row
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  ring

private lemma gram_nonneg {N : ℕ} (hn : 0 < N) : 0 ≤ diag N := by
  rw [diag, dite_eq_left hn]
  exact integral_nonneg fun w ↦ mul_self_nonneg _

private lemma res_bound {N C : ℕ} (g : Fin N → Fin C) (i : Fin C) (hn : 2 ≤ N) :
    ∫ w, (ranked g w i - raw g w i) ^ 2 ∂μ ≤ 24 * diag N := by
  have nn : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  simp_rw [residual, mul_pow]
  rw [integral_const_mul, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt nn.le]
  apply (mul_le_mul_of_nonneg_left (gram_bound hn (wt g i) (wt0 g i (by omega)))
    (by positivity)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (wt_sq g i (by omega))
    (by linarith [gram_nonneg (N := N) (by omega)])) (by positivity)).trans_eq
  field_simp; ring

private lemma rank_close {C : ℕ} {N : ℕ → ℕ} (g :
    (m : ℕ) → Fin (N m) → Fin C) (hn : Tendsto N atTop atTop) :
    TendstoInMeasure μ (fun m w ↦ ranked (g m) w - raw (g m) w) atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε he
  let A (m : ℕ) (i : Fin C) := {w : Stream | ε ≤ |ranked (g m) w i - raw (g m) w i|}
  have comp (i : Fin C) : Tendsto (fun m ↦ μ.real (A m i)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) _ (show Tendsto (fun m ↦
      24 * diag (N m) / ε ^ 2) atTop (𝓝 0) by simpa using
      ((diag_lim.comp hn).const_mul 24).div_const (ε ^ 2))
    filter_upwards [hn.eventually_ge_atTop 2] with m hm
    let v (w : Stream) := ranked (g m) w i - raw (g m) w i
    have M : Measurable v := by
      apply ((measurable_pi_apply i).comp (rank_m _)).sub
      apply measurable_const.mul
      apply Finset.measurable_sum
      intro k _
      exact measurable_const.mul (measurable_subtype_coe.comp (measurable_pi_apply _))
    have B (w : Stream) : |v w| ≤ |Real.sqrt 12 / Real.sqrt (N m)| * ∑ k, |wt (g m) i k| := by
      dsimp only [v]
      rw [residual, abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply (Finset.abs_sum_le_sum_abs ..).trans
      apply sum_le_sum
      intro k _
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (d_bound k w)
    have iv : Integrable (fun w ↦ v w ^ 2) μ :=
      Integrable.of_bound (M.pow_const 2).aestronglyMeasurable _ (ae_of_all _ fun w ↦
      by rw [Real.norm_of_nonneg (sq_nonneg _),
      ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (B w) 2)
    have mark := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun w ↦ sq_nonneg (v w)) iv (ε ^ 2)
    have incl : A m i ⊆ {w | ε ^ 2 ≤ v w ^ 2} := fun w hw ↦ by
      change ε ^ 2 ≤ v w ^ 2
      rw [← sq_abs (v w)]
      exact pow_le_pow_left₀ he.le hw 2
    apply (le_div_iff₀ (sq_pos_of_pos he)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono incl) (sq_nonneg _)).trans
      (mark.trans (res_bound (g m) i hm))
  apply squeeze_zero (fun _ ↦ measureReal_nonneg) (g := fun m ↦ ∑ i,
    μ.real (A m i)) _ (by simpa using tendsto_finsetSum univ (fun i _ ↦ comp i))
  intro m
  apply (measureReal_mono (s₂ := ⋃ i, A m i) ?_).trans (measureReal_iUnion_fintype_le _)
  intro w hw; by_contra notin
  have hh : ‖ranked (g m) w - raw (g m) w‖ < ε := (pi_norm_lt_iff he).mpr (fun i ↦
    lt_of_not_ge fun h ↦ notin (mem_iUnion.mpr ⟨i, h⟩))
  exact (not_le.mpr hh) (by simpa only [Pi.zero_apply, sub_zero, Set.mem_ofPred_eq] using hw)

private def proj {C : ℕ} (q z : Fin C → ℝ) (i : Fin C) :=
  Real.sqrt (q i) * z i - q i * ∑ j, Real.sqrt (q j) * z j

private lemma proj_cont {C : ℕ} : Continuous (fun v :
    (Fin C → ℝ) × (Fin C → ℝ) ↦ proj v.2 v.1) := by
  apply continuous_pi; intro i; unfold proj; fun_prop

private lemma weighted {C N : ℕ} (g : Fin N → Fin C) (i : Fin C) (v : Fin N → ℝ) :
    ∑ k, wt g i k * v k = ∑ k ∈ sized g i, v k - p g i*∑ k, v k := by
  simp only [wt, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, ← mul_sum, ← sum_filter,
    sized]

private lemma raw_proj_aux {C N : ℕ} (g : Fin N → Fin C) (i : Fin C) (v : Fin N → ℝ) (hn : 0 < N) :
    (Real.sqrt N)⁻¹ * ∑ k ∈ sized g i, uscore (v k) - p g i * ((Real.sqrt N)⁻¹ * ∑ k,
      uscore (v k)) = contrast g v i := by
  rw [show (Real.sqrt N)⁻¹ * ∑ k ∈ sized g i, uscore (v k) - p g i * ((Real.sqrt N)⁻¹ * ∑ k,
    uscore (v k)) = (Real.sqrt N)⁻¹ * ((∑ k ∈ sized g i, uscore (v k)) - p g i*∑ k,
    uscore (v k)) by ring, ← weighted]
  unfold contrast uscore
  simp_rw [show ∀ k, wt g i k * (Real.sqrt 12 * (v k - 1 / 2)) =
    Real.sqrt 12 * (wt g i k * v k) - (Real.sqrt 12 / 2) * wt g i k from fun k ↦ by ring]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, wt0 g i hn, mul_zero, sub_zero]
  ring

private lemma raw_proj {C N : ℕ} (g : Fin N → Fin C) (hN : 0 < N) (w : Stream) :
    raw g w = proj (p g) (groupSum g w) := by
  funext i
  have eq (i : Fin C) : Real.sqrt (p g i) * groupSum g w i = (Real.sqrt N)⁻¹*∑ k ∈ sized g i,
    score k.val w := by
    unfold p groupSum; rw [Real.sqrt_div (Nat.cast_nonneg _)]
    by_cases h : sampleSize g i = 0
    · have hs : sized g i=∅ := card_eq_zero.mp h; simp [hs, h]
    · have nz : Real.sqrt (sampleSize g i : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))).ne'
      field_simp
  unfold proj; simp_rw [eq]; rw [← mul_sum]; simp only [sized, Finset.sum_fiberwise]
  exact (raw_proj_aux g i (fun k ↦ u k.val w) hN).symm

private def weights {C : ℕ} (p : Fin C → ℝ) (r : ℝ) (i : Fin C) := r / p i

private def quadratic {C : ℕ} (a z : Fin C → ℝ) := ∑ i, a i * z i ^ 2

private lemma quad_cont {C : ℕ} :
    Continuous (fun v : (Fin C → ℝ) × (Fin C → ℝ) ↦ quadratic v.2 v.1) := by
  unfold quadratic
  fun_prop

private lemma proj_law {C : ℕ} (hC : 2 ≤ C) {ν : Fin C → ℝ} (hν : ∀ i, 0 < ν i) (total : ∑ i,
    ν i = 1) :
    HasLaw (fun z ↦ quadratic (weights ν 1) (proj ν z)) (chiSquareMeasure (C - 1)) (normals C) := by
  let q : EuclideanSpace ℝ (Fin C) := WithLp.toLp 2 (fun i ↦ Real.sqrt (ν i))
  let K := (Submodule.span ℝ {q})ᗮ
  have norm : ‖q‖^2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [q, WithLp.ofLp_toLp, Real.sq_sqrt (hν _).le] using total
  have ne : q ≠ 0 := by intro e; rw [e, norm_zero] at norm; norm_num at norm
  have dim : Module.finrank ℝ K = C - 1 := by
    have h := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {q})
    rw [finrank_span_singleton ne, finrank_euclideanSpace_fin] at h
    change Module.finrank ℝ (Submodule.span ℝ {q})ᗮ = C - 1
    omega
  have eq (z : Fin C → ℝ) : quadratic (weights ν 1) (proj ν z) =
    ‖K.starProjection (WithLp.toLp 2 z)‖^2 := by
    dsimp only [K]
    rw [Submodule.starProjection_orthogonal]
    simp only [sub_apply, ContinuousLinearMap.id_apply, Submodule.starProjection_singleton, norm,
      RCLike.ofReal_real_eq_id, id_eq, div_one]
    rw [EuclideanSpace.real_norm_sq_eq]
    unfold quadratic
    apply sum_congr rfl
    intro i _
    have inn : inner ℝ q (WithLp.toLp 2 z) = ∑ j,
      Real.sqrt (ν j) * z j := by simp [PiLp.inner_apply, q, mul_comm]
    change _ = (z i - inner ℝ q (WithLp.toLp 2 z) * Real.sqrt (ν i)) ^ 2
    rw [inn]
    unfold weights proj
    let t := ∑ j, Real.sqrt (ν j) * z j
    change 1 / ν i * (Real.sqrt (ν i) * z i - ν i * t) ^ 2 = (z i - t * Real.sqrt (ν i)) ^ 2
    have h := Real.sq_sqrt (hν i).le
    rw [show Real.sqrt (ν i) * z i - ν i * t =
      Real.sqrt (ν i) * (z i - t * Real.sqrt (ν i)) by nlinarith only [congrArg (·*t) h]]
    rw [mul_pow, h]; field_simp [(hν i).ne']
  have W : HasLaw (WithLp.toLp 2) (stdGaussian (EuclideanSpace ℝ (Fin C))) (normals C) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have Z : HasLaw (fun z ↦ ‖K.starProjection z‖^2) (chiSquareMeasure (C - 1)) (stdGaussian
    (EuclideanSpace ℝ (Fin C))) := ⟨by fun_prop,
    by rw [← dim]; exact stdGaussian_map_norm_sq_starProjection K (by omega)⟩
  exact (Z.comp W).congr (ae_of_all _ eq)

-- Converting the centered rank contrasts back to the statistic retains the finite-N
-- correction N/(N+1). Its limit is one.

private def factor (N : ℕ) : ℝ := N / ((N : ℝ) + 1)

private def fromRanks {C N : ℕ} (g : Fin N → Fin C) (r : Fin N → ℕ) :=
    quadratic (weights (p g) (factor N)) (contrast g (fun k ↦ (r k : ℝ) / N))

private lemma perm_stat {N C : ℕ} (g : Fin N → Fin C) (hN : 0 < N) (hs : ∀ i,
    0 < sampleSize g i) (π : Equiv.Perm (Fin N)) : fromRanks g (permVec π) = kruskalWallis g π := by
  have nn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have tot : ∑ k, (permVec π k : ℝ) = N * ((N : ℝ) + 1) / 2 := by
    have h := KruskalWallis.sum_centered_rank_zero π
    rw [sum_sub_distrib] at h
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    unfold permVec
    push_cast
    linarith
  rw [kruskalWallis_eq_sum_sq g hN hs, Finset.mul_sum]
  unfold fromRanks quadratic
  apply sum_congr rfl
  intro i _
  have hi : (sampleSize g i : ℝ) ≠ 0 := by exact_mod_cast (hs i).ne'
  have sr : ∑ k ∈ sized g i, (permVec π k : ℝ) = rankSum g π i := by
    unfold rankSum permVec sized
    push_cast
    rfl
  unfold contrast weights
  rw [weighted, ← sum_div, ← sum_div, sr, tot]
  unfold p factor
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp

private lemma rank_ec {N : ℕ} (v : Fin N → unitInterval) (hinj : Function.Injective v) (i : Fin N) :
    ec v i = (sampleRank (fun j ↦ (v j : ℝ)) i : ℝ) / N := by
  unfold ec sampleRank; congr 1
  have eq (j : Fin N) : (if v j ≤ v i then (1 : ℝ) else 0) = (if j = i then 1 else 0) + (if (v j :
    ℝ) < v i then 1 else 0) := by
    rcases lt_trichotomy (v j) (v i) with h | h | h
    · simp [h.le, h, show j ≠ i from fun e ↦ h.ne (congrArg v e)]
    · have := hinj h; subst j; simp
    · simp [not_le.mpr h, not_lt.mpr h.le, show j ≠ i from fun e ↦ h.ne (congrArg v e).symm]
  simp_rw [eq]; rw [sum_add_distrib, card_filter]; push_cast; simp

private abbrev uniform := volume.restrict (Set.Icc (0 : ℝ) 1)

private instance isProbabilityMeasure_uniform : IsProbabilityMeasure uniform :=
  ⟨by simp [uniform, Real.volume_Icc]⟩

private def ranks (N : ℕ) (w : Stream) := sampleRank (fun i : Fin N ↦ u i.val w)

private lemma ranklaw (N : ℕ) : HasLaw (ranks N) (rankLaw N) μ :=
  sampleRank_uniform_of_nonatomic (u_ind.precomp Fin.val_injective) uniform (fun k ↦ u_law k.val)
    (fun _ ↦ measure_singleton _)

private lemma distinct_row (N : ℕ) : ∀ᵐ w ∂μ, Function.Injective (row N w) := by
  filter_upwards [ae_injective_of_nonatomic (u_ind.precomp (Fin.val_injective (n := N))) uniform
    (fun k ↦ u_law k.val) (fun _ ↦ measure_singleton _)] with w h
  exact fun i j e ↦ h (congrArg Subtype.val e)

private abbrev Perm (N : ℕ) := Equiv.Perm (Fin N)

local instance instMeasurableSpacePerm (N : ℕ) : MeasurableSpace (Perm N) := ⊤

local instance instDiscreteMeasurableSpacePerm (N : ℕ) : DiscreteMeasurableSpace (Perm N) :=
  ⟨fun _ ↦ trivial⟩

private abbrev permLaw (N : ℕ) : Measure (Perm N) := Measure.uniformOfFinset univ

private lemma pmass (N : ℕ) (π : Perm N) : permLaw N {π} = (N.factorial : ℝ≥0∞)⁻¹ := by
  rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ π)]
  simp [Fintype.card_perm]

private instance isProbabilityMeasure_permLaw (N : ℕ) : IsProbabilityMeasure (permLaw N) := ⟨by
  simpa only [permLaw, Measure.uniformOfFinset_apply, Set.mem_univ, Finset.filter_true,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using
    ENNReal.div_self (by exact_mod_cast N.factorial_ne_zero : (N.factorial : ℝ≥0∞) ≠ 0)
      (ENNReal.natCast_ne_top _)⟩

private lemma rank_map (N : ℕ) : (permLaw N).map (permVec (n := N)) = rankLaw N := by
  apply Measure.ext_of_singleton
  intro r
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  by_cases h : r ∈ Set.range (@permVec N)
  · obtain ⟨π, rfl⟩ := h
    have inj : Function.Injective (@permVec N) := by
      intro f g eq
      ext i
      exact Nat.add_right_cancel (congrFun eq i)
    have eq : permVec ⁻¹' {permVec π} = {π} := by ext f; exact inj.eq_iff
    rw [eq, pmass, rankLaw_singleton_permVec]
  · rw [rankLaw_singleton_of_notMem h,
      Set.preimage_eq_empty_iff.mpr (by simpa [Set.disjoint_singleton_right] using h),
      measure_empty]

private lemma perm_integral {N : ℕ} (f : Perm N → ℝ) : ∫ π,
    f π ∂permLaw N = KruskalWallis.permAverage f := by
  rw [integral_fintype Integrable.of_finite]
  unfold KruskalWallis.permAverage
  simp only [measureReal_def, pmass, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    ← mul_sum, div_eq_inv_mul]

private lemma average_eq {C N : ℕ} (g : Fin N → Fin C) (hN : 0 < N) (hs : ∀ i,
    0 < sampleSize g i) (f : ℝ →ᵇ ℝ) :
    KruskalWallis.permAverage (fun π ↦ f (kruskalWallis g π)) = ∫ w,
      f (quadratic (weights (p g) (factor N)) (ranked g w)) ∂μ := by
  let F (r : Fin N → ℕ) := f (fromRanks g r)
  have fm : Measurable F := measurable_of_countable _
  calc
    _ = ∫ π, F (permVec π) ∂permLaw N := by
      rw [perm_integral]
      congr 1
      funext π
      dsimp only [F]
      rw [perm_stat g hN hs]
    _ = ∫ r, F r ∂rankLaw N := by
      rw [← rank_map N, integral_map Measurable.of_discrete.aemeasurable fm.aestronglyMeasurable]
    _ = ∫ w, F (ranks N w) ∂μ := ((ranklaw N).integral_comp fm.aestronglyMeasurable).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [distinct_row N] with w hw
      dsimp only [F, fromRanks, ranked]
      congr 2
      congr 1
      exact funext fun i ↦ (rank_ec (row N w) hw i).symm

private lemma limit_law {C : ℕ} (hC : 2 ≤ C) (N : ℕ → ℕ) (g : (m : ℕ) → Fin (N m) → Fin C)
    (ν : Fin C → ℝ) (hn : Tendsto N atTop atTop) (hp : ∀ i,
      Tendsto (fun m ↦ p (g m) i) atTop (𝓝 (ν i))) (hv : ∀ i, 0 < ν i) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun m ↦ KruskalWallis.permAverage (fun π ↦ f (kruskalWallis (g m) π))) atTop (𝓝 (∫ x,
      f x ∂chiSquareMeasure (C - 1))) := by
  have hR : Tendsto (fun m ↦ (N m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have size (i : Fin C) : Tendsto (fun m ↦ sampleSize (g m) i) atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    apply ((hp i).pos_mul_atTop (hv i) hR).congr'
    filter_upwards [hn.eventually_gt_atTop 0] with m hm
    unfold p
    exact div_mul_cancel₀ _ (by exact_mod_cast hm.ne')
  have pos : ∀ᶠ m in atTop, ∀ i, 0 < sampleSize (g m) i := eventually_all.mpr fun i ↦
    (size i).eventually_gt_atTop 0
  have total : ∑ i, ν i = 1 := by
    apply tendsto_nhds_unique (tendsto_finsetSum univ fun i _ ↦ hp i) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hn.eventually_gt_atTop 0] with m hm
    unfold p
    rw [← sum_div, size_sum, div_self (by exact_mod_cast hm.ne' : (N m : ℝ) ≠ 0)]
  have pp : Tendsto (fun m ↦ p (g m)) atTop (𝓝 ν) := tendsto_pi_nhds.mpr hp
  have pr := (group_clt g size).continuous_comp_prodMk_of_tendstoInMeasure_const (proj_cont (C :=
    C)) (tendstoInMeasure_const_of_tendsto (μ := μ) pp) (fun _ ↦ aemeasurable_const)
  have rwlaw : TendstoInDistribution (fun m ↦ raw (g m)) atTop (proj ν) (fun _ ↦ μ) (normals C) :=
    by
    apply pr.congr_eventually (fun m ↦
      (measurable_pi_iff.mpr fun i ↦ measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul (measurable_subtype_coe.comp (measurable_pi_apply _)))).aemeasurable)
    filter_upwards [hn.eventually_gt_atTop 0] with m hm
    exact ae_of_all _ fun w ↦ (raw_proj (g m) hm w).symm
  have ranklaw := tendstoInDistribution_of_tendstoInMeasure_sub (fun m ↦
    ranked (g m)) (proj ν) rwlaw (rank_close g hn) (fun m ↦ (rank_m _).aemeasurable)
  have fac : Tendsto (fun m ↦ factor (N m)) atTop (𝓝 1) := by
    have h := (tendsto_atTop_add_const_right atTop 1 hR).inv_tendsto_atTop
    have l : Tendsto (fun m ↦ (1 : ℝ) - ((N m : ℝ) + 1)⁻¹) atTop (𝓝 1) := by simpa using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h)
    apply l.congr'
    exact Eventually.of_forall fun m ↦ by
      unfold factor
      field_simp
      ring
  have weights_lim : Tendsto (fun m ↦ weights (p (g m)) (factor (N m))) atTop (𝓝 (weights ν 1)) :=
    tendsto_pi_nhds.mpr fun i ↦ fac.div (hp i) (hv i).ne'
  have H := ranklaw.continuous_comp_prodMk_of_tendstoInMeasure_const (quad_cont (C :=
    C)) (tendstoInMeasure_const_of_tendsto (μ := μ) weights_lim) (fun _ ↦ aemeasurable_const)
  have E := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ H.forall_aemeasurable
    H.aemeasurable_limit).mp H f
  have hlaw := proj_law hC hv total
  have end_eq := hlaw.integral_comp f.continuous.aestronglyMeasurable
  change (∫ z, f (quadratic (weights ν 1) (proj ν z)) ∂normals C) = _ at end_eq
  change Tendsto _ atTop (𝓝 (∫ z, f (quadratic (weights ν 1) (proj ν z)) ∂normals C)) at E
  rw [end_eq] at E; apply E.congr'
  filter_upwards [hn.eventually_gt_atTop 0, pos] with m hm hm'
  exact (average_eq (g m) hm hm' f).symm

variable {C : ℕ}

/- Notes on the proof; the docstring below stays as in the wanted declaration.

The pooled unit-uniform observations give the exact permutation rank law. Replacing the
normalized ranks by the uniforms changes every centered group contrast by a term tending
to zero in probability. The limiting quadratic form is the squared length of a standard
Gaussian projected off the vector of square roots of the limiting group proportions. -/
/-- **The chi-square limit.** Let `C ≥ 2`, and for each `m` let `g m` be
an assignment of `N_m` positions to `C` samples of sizes `n_i(m)`, with `N_m → ∞` and
`n_i(m) / N_m → ν_i > 0` for every `i`. Then under the uniform law on rankings, the Kruskal–Wallis
statistic converges in distribution to the chi-square law with `C - 1` degrees of freedom: for
every bounded continuous `f : ℝ → ℝ`, the null mean of `f(H)` tends to `∫ f dχ²_{C-1}`.

Sources: W. H. Kruskal, "A nonparametric test for the several sample problem", Ann. Math. Statist.
23 (1952) 525–540, pp. 527–528, Section 4 (via the Wald–Wolfowitz permutation central limit
theorem). -/
public theorem tendsto_kruskalWallis_chiSquare (hC : 2 ≤ C) (Nm : ℕ → ℕ)
    (g : (m : ℕ) → Fin (Nm m) → Fin C) (ν : Fin C → ℝ) (hν : ∀ i, 0 < ν i)
    (hNm : Tendsto Nm atTop atTop)
    (hfrac : ∀ i, Tendsto (fun m => (sampleSize (g m) i : ℝ) / Nm m) atTop (𝓝 (ν i)))
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun m => KruskalWallis.permAverage (fun σ => f (kruskalWallis (g m) σ))) atTop
      (𝓝 (∫ x, f x ∂(chiSquareMeasure (C - 1)))) :=
  limit_law hC Nm g ν hNm hfrac hν f

end
end WantedExt.Probability.Statistics.KruskalWallisWanted
