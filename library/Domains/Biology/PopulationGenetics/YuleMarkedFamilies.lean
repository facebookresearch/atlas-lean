/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.YuleImmigration
public import Mathlib.Probability.ProductMeasure
import MathlibExt.Probability.ExponentialClockWindowKernel
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Marking Yule immigration times by family histories

An immigration time is accompanied by the sequence of its family's independent holding times.
Even when the original driving variables are only almost everywhere measurable, the immigration
sequence is independent of these histories, and their joint law is a product of copies of the
single-family law.
-/

open MeasureTheory ProbabilityTheory PoissonProcess Set
open scoped NNReal ENNReal

namespace Domains.Biology.PopulationGenetics.YuleImmigration

/-- The law of the successive holding times of a single Yule family: the infinite product of
exponential laws with rates `1, 2, …`, starting when the immigrant arrives.

Sources: da Silva, Jamshidpey and Tavaré, *Another view of sequential sampling in the birth
process with immigration*, arXiv:2210.07307v2, §2. -/
@[expose] public noncomputable def familyHoldingLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun j : ℕ ↦ expMeasure ((j : ℝ) + 1)

private instance exp_rate_prob (j : ℕ) : IsProbabilityMeasure (expMeasure ((j:ℝ) + 1)) :=
  isProbabilityMeasure_expMeasure (by positivity)

/-- The product of the exponentially distributed Yule holding times is a probability law.

Sources: da Silva, Jamshidpey and Tavaré, arXiv:2210.07307v2, §2 (the Yule model). -/
public instance instIsProbabilityMeasureFamilyHoldingLaw :
    IsProbabilityMeasure familyHoldingLaw := by
  unfold familyHoldingLaw
  infer_instance

/-- In the Yule immigration model, the array of all family histories has the infinite product
law of independent rows, each with law `familyHoldingLaw`.

Sources: da Silva, Jamshidpey and Tavaré, *Another view of sequential sampling in the birth
process with immigration*, arXiv:2210.07307v2, §2 (independent immigrant families). -/
public theorem IsYuleImmigration.hasLaw_familyRows {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ : ℝ≥0} {T : ℕ → Ω → ℝ} {E : ℕ → ℕ → Ω → ℝ} (h : IsYuleImmigration θ T E P) :
    HasLaw (fun ω k j ↦ E k j ω) (Measure.infinitePi fun _ : ℕ ↦ familyHoldingLaw) P := by
  let F (ω : Ω) (p : ℕ × ℕ) := E p.1 p.2 ω
  have hF : HasLaw F (Measure.infinitePi fun p : ℕ × ℕ ↦ expMeasure ((p.2:ℝ) + 1)) P := by
    refine ⟨aemeasurable_pi_iff.2 (fun p ↦ (h.hasLaw_holding p.1 p.2).aemeasurable), ?_⟩
    have hE : iIndepFun (Function.uncurry E) P :=
      h.indep.precomp (g := Sum.inr) Sum.inr_injective
    rw [show P.map F = _ from hE.map_fun_eq_infinitePi_map₀'
      (fun p ↦ (h.hasLaw_holding p.1 p.2).aemeasurable)]
    congr 1
    funext p
    exact (h.hasLaw_holding p.1 p.2).map_eq
  have hc : HasLaw (MeasurableEquiv.curry ℕ ℕ ℝ) (Measure.infinitePi fun _ : ℕ ↦ familyHoldingLaw)
      (Measure.infinitePi fun p : ℕ × ℕ ↦ expMeasure ((p.2:ℝ) + 1)) :=
    ⟨(MeasurableEquiv.curry ℕ ℕ ℝ).measurable.aemeasurable,
      Measure.infinitePi_map_curry (fun (_ : ℕ) (j : ℕ) ↦ expMeasure ((j:ℝ)+1))⟩
  exact hc.comp hF

/-- The full immigration interarrival sequence and the full array of family holding times are
independent as random elements of their respective product spaces.

Sources: da Silva, Jamshidpey and Tavaré, *Another view of sequential sampling in the birth
process with immigration*, arXiv:2210.07307v2, §2. -/
public theorem IsYuleImmigration.indepFun_arrivals_familyRows {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {θ : ℝ≥0} {T : ℕ → Ω → ℝ} {E : ℕ → ℕ → Ω → ℝ} (h : IsYuleImmigration θ T E P) :
    IndepFun (fun ω i ↦ T i ω) (fun ω k j ↦ E k j ω) P := by
  let X := Sum.elim T (Function.uncurry E)
  have hx (i) : AEMeasurable (X i) P := by
    rcases i with i | ⟨k,j⟩
    · exact (h.hasLaw_interarrival i).aemeasurable
    · exact (h.hasLaw_holding k j).aemeasurable
  let Y (i) := (hx i).mk (X i)
  have hm (i) : Measurable (Y i) := (hx i).measurable_mk
  have he (i) : X i =ᵐ[P] Y i := (hx i).ae_eq_mk
  have heq := ae_all_iff.mpr he
  have hind := (h.indep.congr he).indepFun_set (Set.range Sum.inl) (Set.range Sum.inr)
    Set.isCompl_range_inl_range_inr.disjoint hm
  have hY : IndepFun (fun ω i ↦ Y (Sum.inl i) ω) (fun ω k j ↦ Y (Sum.inr (k,j)) ω) P :=
    hind.comp (φ := fun f i ↦ f ⟨Sum.inl i, Set.mem_range_self i⟩)
      (ψ := fun f k j ↦ f ⟨Sum.inr (k,j), Set.mem_range_self (k,j)⟩)
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  apply hY.congr
  · filter_upwards [heq] with ω hω
    exact funext fun i ↦ (hω (.inl i)).symm
  · filter_upwards [heq] with ω hω
    exact funext fun k ↦ funext fun j ↦ (hω (.inr (k,j))).symm

/-- On the event that the first `n` immigrants have arrived by `t` but not the next, integrate a
nonnegative measurable weight over their actual arrival times and family histories. If the mean
weight of an immigrant arriving at `x` is `g(x) ≥ 0` (locally integrable), the result is
`exp (-θ t) θ^n (∫₀ᵗ g(x) dx)^n / n!`. The integral includes the empty product for `n = 0`.

Sources: derived from the independent marking used in da Silva, Jamshidpey and Tavaré,
*Another view of sequential sampling in the birth process with immigration*, arXiv:2210.07307v2,
§3 (proofs of Lemmas 1–2). -/
public theorem IsYuleImmigration.lintegral_marked_arrivals {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {θ : ℝ≥0} {T : ℕ → Ω → ℝ} {E : ℕ → ℕ → Ω → ℝ}
    (h : IsYuleImmigration θ T E P) (hθ : 0 < θ) {v : ℝ → (ℕ → ℝ) → ℝ≥0∞}
    (hv : Measurable (Function.uncurry v)) {g : ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hgi : ∀ x y, IntervalIntegrable g volume x y)
    (havg : ∀ x, ∫⁻ w, v x w ∂familyHoldingLaw = ENNReal.ofReal (g x))
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (∫⁻ ω, if arrivalTime T n ω ≤ t ∧ t < arrivalTime T (n+1) ω then
      ∏ k ∈ Finset.range n, v (arrivalTime T (k+1) ω) (fun j ↦ E k j ω) else 0 ∂P) =
      ENNReal.ofReal (Real.exp (-(θ*t)) * (θ:ℝ)^n * (∫ x in (0:ℝ)..t, g x)^n / n.factorial) := by
  have := h.isProbabilityMeasure hθ
  let X (ω : Ω) (i : ℕ) := T i ω
  let Y (ω : Ω) (k j : ℕ) := E k j ω
  let μ := P.map X
  let ν := Measure.infinitePi fun _ : ℕ ↦ familyHoldingLaw
  have hX : AEMeasurable X P :=
    aemeasurable_pi_iff.mpr fun i ↦ (h.hasLaw_interarrival i).aemeasurable
  have hpair := h.indepFun_arrivals_familyRows.hasLaw_prod (hasLaw_map hX) h.hasLaw_familyRows
  let s (j : ℕ) (x : ℕ → ℝ) := ∑ i ∈ Finset.range j, x i
  have hs (j : ℕ) : Measurable (s j) := Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  let gap (x : ℕ → ℝ) := s n x ≤ t ∧ t < s (n+1) x
  have hgap : MeasurableSet {x | gap x} :=
    (measurableSet_le (hs n) measurable_const).inter (measurableSet_lt measurable_const (hs (n+1)))
  let F (p : (ℕ → ℝ) × (ℕ → ℕ → ℝ)) := if gap p.1 then
    ∏ k ∈ Finset.range n, v (s (k+1) p.1) (p.2 k) else 0
  have hF : Measurable F := by
    refine Measurable.ite (hgap.preimage measurable_fst) (Finset.measurable_prod _ ?_)
      measurable_const
    intro k _
    exact hv.comp (((hs (k+1)).comp measurable_fst).prodMk
      ((measurable_pi_apply k).comp measurable_snd))
  let G (x : ℕ → ℝ) := if gap x then ∏ k ∈ Finset.range n, ENNReal.ofReal (g (s (k+1) x)) else 0
  have hG : Measurable G := Measurable.ite hgap (Finset.measurable_prod _ fun k _ ↦
    ENNReal.measurable_ofReal.comp (hg.comp (hs (k+1)))) measurable_const
  have hmean (x : ℕ → ℝ) : ∫⁻ y, F (x,y) ∂ν = G x := by
    by_cases hnx : gap x
    · simp only [F, G, hnx, ↓reduceIte]
      let f (k : ℕ) := v (s (k+1) x)
      have hf (k) : Measurable (f k) := hv.comp (measurable_const.prodMk measurable_id)
      have hind : iIndepFun (fun k (y : ℕ → ℕ → ℝ) ↦ f k (y k)) ν :=
        iIndepFun_infinitePi hf
      rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range n) _ hind
        (fun k ↦ (hf k).comp (measurable_pi_apply k))]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      exact ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ familyHoldingLaw) k).lintegral_comp
        (hf k)).trans (havg _)
    · simp [F, G, hnx]
  have hlin := ExponentialClock.lintegral_weighted_birth_gap (r := (θ : ℝ)) (δ := 0)
    (NNReal.coe_pos.mpr hθ)
    le_rfl (fun i ↦ by simpa using h.hasLaw_interarrival i) h.iIndepFun_interarrival hg hg0 hgi
    n 0 t ht
  change (∫⁻ ω, F (X ω,Y ω) ∂P) = _
  rw [hpair.lintegral_comp hF.aemeasurable, lintegral_prod _ hF.aemeasurable]
  change (∫⁻ x, ∫⁻ y, F (x,y) ∂ν ∂μ) = _
  simp_rw [hmean]
  rw [← (hasLaw_map hX).lintegral_comp hG.aemeasurable]
  simpa [G, gap, s, X, arrivalTime, div_mul_eq_mul_div, mul_comm, mul_left_comm, mul_assoc]
    using hlin

private lemma count_gap {Ω : Type*} {T : ℕ → Ω → ℝ} (t : ℝ≥0) {ω : Ω}
    (hp : ∀ i, 0 < T i ω) (hm : Monotone (fun u ↦ count T u ω)) (n : ℕ) :
    (arrivalTime T n ω ≤ t ∧ (t : ℝ) < arrivalTime T (n+1) ω) ↔ count T t ω = n := by
  constructor
  · exact count_of_gap T t ω (fun i ↦ (hp i).le) n
  · rintro rfl
    have hlo := (isLeast_count_arrivalTime hp (count T t ω)).2
      (show count T t ω ≤ count T t ω from le_rfl)
    refine ⟨hlo, ?_⟩
    by_contra! hle
    have hh := (isLeast_count_arrivalTime hp (count T t ω + 1)).1
    have ht0 : 0 ≤ arrivalTime T (count T t ω + 1) ω := Finset.sum_nonneg fun j _ ↦ (hp j).le
    have hu := hm (show (⟨_, ht0⟩ : ℝ≥0) ≤ t from hle)
    change count T t ω + 1 ≤ count T ⟨_, ht0⟩ ω at hh
    change count T ⟨_, ht0⟩ ω ≤ count T t ω at hu
    exact Nat.not_succ_le_self _ (hh.trans hu)

/-- For a Yule process with immigration rate `θ > 0`, let `v(x,w)` be a nonnegative, jointly
measurable weight of the arrival time `x` and family history `w`. Suppose its single-family mean
`g(x) = ∫ v(x,w) d familyHoldingLaw(w)` is finite, nonnegative, measurable, and integrable on
every bounded interval. The expected product of these weights over all families founded by
time `t` is `exp (θ (∫₀ᵗ g(x) dx - t))`, with the empty product equal to `1`.

Sources: derived here from the independent marking used in da Silva, Jamshidpey and Tavaré,
*Another view of sequential sampling in the birth process with immigration*, arXiv:2210.07307v2,
§3. -/
public theorem IsYuleImmigration.lintegral_prod_marked_arrivals {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {θ : ℝ≥0} {T : ℕ → Ω → ℝ} {E : ℕ → ℕ → Ω → ℝ}
    (h : IsYuleImmigration θ T E P) (hθ : 0 < θ) {v : ℝ → (ℕ → ℝ) → ℝ≥0∞}
    (hv : Measurable (Function.uncurry v)) {g : ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hgi : ∀ x y, IntervalIntegrable g volume x y)
    (havg : ∀ x, ∫⁻ w, v x w ∂familyHoldingLaw = ENNReal.ofReal (g x)) (t : ℝ≥0) :
    (∫⁻ ω, ∏ k ∈ Finset.range (count T t ω), v (arrivalTime T (k+1) ω) (fun j ↦ E k j ω) ∂P) =
      ENNReal.ofReal (Real.exp (θ * ((∫ x in (0:ℝ)..t, g x) - t))) := by
  have ht := h.isPoissonProcess_count hθ
  have hS (n : ℕ) : AEMeasurable (arrivalTime T n) P := by
    change AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range n, T i ω) P
    simpa only [← Finset.sum_apply] using Finset.aemeasurable_sum (Finset.range n)
      (fun i _ ↦ (h.hasLaw_interarrival i).aemeasurable)
  let Z (n : ℕ) (ω : Ω) := ∏ k ∈ Finset.range n, v (arrivalTime T (k+1) ω) (fun j ↦ E k j ω)
  let F (n : ℕ) (ω : Ω) := if arrivalTime T n ω ≤ t ∧ (t:ℝ) < arrivalTime T (n+1) ω then
    Z n ω else 0
  have hF (n : ℕ) : AEMeasurable (F n) P := by
    have hgap : NullMeasurableSet {ω | arrivalTime T n ω ≤ t ∧ (t:ℝ) < arrivalTime T (n+1) ω} P :=
      (nullMeasurableSet_le (hS n) aemeasurable_const).inter
        (nullMeasurableSet_lt aemeasurable_const (hS (n+1)))
    have hz : AEMeasurable (Z n) P := Finset.aemeasurable_fun_prod _ fun k _ ↦
      hv.comp_aemeasurable ((hS (k+1)).prodMk (aemeasurable_pi_iff.mpr
        (fun j ↦ (h.hasLaw_holding k j).aemeasurable)))
    convert hz.indicator₀ hgap using 1
    funext ω
    by_cases hg' : arrivalTime T n ω ≤ t ∧ (t:ℝ) < arrivalTime T (n+1) ω <;>
      simp [F, hg']
  have heq : (fun ω ↦ Z (count T t ω) ω) =ᵐ[P] fun ω ↦ ∑' n, F n ω := by
    filter_upwards [ae_interarrival_pos hθ h.hasLaw_interarrival, ht.ae_monotone] with ω hp hm
    rw [tsum_eq_single (count T t ω)]
    · simp [F, (count_gap t hp hm _).2 rfl]
    · intro n hn
      simp [F, (count_gap t hp hm n).not.mpr hn.symm]
  let I : ℝ := ∫ x in (0:ℝ)..t, g x
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg t.coe_nonneg (fun x _ ↦ hg0 x)
  have hser := (NormedSpace.expSeries_div_hasSum_exp ((θ:ℝ) * I)).mul_left
    (Real.exp (-(θ*t)))
  have hser' : HasSum (fun n : ℕ ↦ Real.exp (-(θ*t)) * (θ:ℝ)^n * I^n / n.factorial)
      (Real.exp (θ*(I-t))) := by
    convert hser using 1
    · funext n; rw [mul_pow]; ring
    · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]; congr 1; ring
  change (∫⁻ ω, Z (count T t ω) ω ∂P) = _
  rw [lintegral_congr_ae heq, lintegral_tsum hF]
  have hm (n : ℕ) := h.lintegral_marked_arrivals hθ hv hg hg0 hgi havg t.coe_nonneg n
  calc
    _ = ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(θ*t)) * (θ:ℝ)^n * I^n / n.factorial) :=
      tsum_congr hm
    _ = _ := by rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hser'.summable,
      hser'.tsum_eq]

end Domains.Biology.PopulationGenetics.YuleImmigration
