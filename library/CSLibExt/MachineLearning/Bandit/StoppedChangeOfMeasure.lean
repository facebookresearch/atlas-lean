/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.Trajectory
public import MathlibExt.InformationTheory.BinaryRelativeEntropy
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import MathlibExt.InformationTheory.ConditionalKLDivergence
import MathlibExt.InformationTheory.DonskerVaradhanFormula

/-!
# Information in a stopped bandit experiment

Source: E. Kaufmann, O. Cappé and A. Garivier, *On the Complexity of Best-Arm Identification in
Multi-Armed Bandit Models*, JMLR 17 (2016), 1–42, Lemma 1, p. 7,
[publisher PDF](https://www.jmlr.org/papers/volume17/kaufman16a/kaufman16a.pdf).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Finset
open scoped ENNReal

namespace Cslib.MachineLearning.Bandit

variable {k : ℕ} [NeZero k]

private def pad (n : ℕ) (h : History k n) (j : ℕ) : Fin k × ℝ :=
  if hj : j < n then h ⟨j, hj⟩ else (0, 0)

private lemma prefix_pad {n} (h : History k n) : Trajectory.prefix n (pad n h) = h := by
  funext i; simp [Trajectory.prefix, pad, i.isLt]

private lemma measurable_pad (n : ℕ) : Measurable (pad (k := k) n) := by
  apply measurable_pi_iff.2; intro j
  by_cases hj : j < n
  · simpa [pad, hj] using (measurable_pi_apply (⟨j, hj⟩ : Fin n) :
      Measurable (fun h : History k n ↦ h ⟨j, hj⟩))
  · simp [pad, hj]

private lemma mem_pad_iff {n : ℕ} {s : Set (Trajectory k)}
    (hs : MeasurableSet[observationFiltration k n] s) (ω : Trajectory k) :
    pad n (Trajectory.prefix n ω) ∈ s ↔ ω ∈ s := by
  obtain ⟨u, _, rfl⟩ := hs
  simp only [Set.mem_preimage, prefix_pad]

private abbrev appendRound {n : ℕ} (p : (History k n × Fin k) × ℝ) : History k (n+1) :=
  Fin.snoc p.1.1 (p.1.2, p.2)

private noncomputable def extend {n : ℕ} (μ : Measure (History k n)) (π : Policy k)
    (R : Kernel (History k n × Fin k) ℝ) := ((μ ⊗ₘ π.kernel n) ⊗ₘ R).map appendRound

omit [NeZero k] in
private lemma map_init_extend {n : ℕ} (μ : Measure (History k n)) [SFinite μ] (π : Policy k)
    (R : Kernel (History k n × Fin k) ℝ) [IsMarkovKernel R] :
    (extend μ π R).map Fin.init = μ := by
  have hi : Measurable (Fin.init : History k (n+1) → History k n) :=
    measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
  rw [extend, Measure.map_map hi (History.measurable_snoc n)]
  have eq : (Fin.init ∘ appendRound (k := k) (n := n)) = Prod.fst ∘ Prod.fst := by
    funext p; simp [appendRound]
  rw [eq, ← Measure.map_map measurable_fst measurable_fst]
  change ((μ ⊗ₘ π.kernel n ⊗ₘ R).fst).fst = μ
  rw [Measure.fst_compProd, Measure.fst_compProd]

/-- **Restricting a composition product to a set of first coordinates.** Let $\mu$ be an s-finite
measure on a measurable space $\alpha$, $\kappa$ an s-finite kernel from $\alpha$ to a measurable
space $\beta$, and $s$ a measurable subset of $\alpha$. The restriction of the composition product
$\mu \otimes \kappa$ to the pairs whose first coordinate lies in $s$ is the composition product of
the restriction of $\mu$ to $s$ with $\kappa$.

Source: derived here. -/
lemma restrict_fst_joint {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsSFiniteKernel κ]
    {s : Set α} (hs : MeasurableSet s) :
    (μ ⊗ₘ κ).restrict (Prod.fst ⁻¹' s) = (μ.restrict s) ⊗ₘ κ := by
  classical
  ext u hu
  rw [Measure.restrict_apply hu, Measure.compProd_apply (hu.inter (measurable_fst hs)),
    Measure.compProd_apply hu, ← lintegral_indicator hs]
  apply lintegral_congr; intro a
  by_cases ha : a ∈ s
  · have e : Prod.mk a ⁻¹' (Prod.fst ⁻¹' s : Set (α × β)) = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ ha
    simp [Set.preimage_inter, e, Set.indicator, ha]
  · have e : Prod.mk a ⁻¹' (Prod.fst ⁻¹' s : Set (α × β)) = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun _ ↦ ha
    simp [Set.preimage_inter, e, Set.indicator, ha]

omit [NeZero k] in
private lemma restrict_extend {n : ℕ} (μ : Measure (History k n)) [SFinite μ] (π : Policy k)
    (R : Kernel (History k n × Fin k) ℝ) [IsMarkovKernel R]
    {s : Set (History k n)} (hs : MeasurableSet s) :
    (extend μ π R).restrict (Fin.init ⁻¹' s) = extend (μ.restrict s) π R := by
  have hi : Measurable (Fin.init : History k (n+1) → History k n) :=
    measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
  unfold extend
  rw [Measure.restrict_map (History.measurable_snoc n) (hi hs)]
  have h : appendRound (k := k) (n := n) ⁻¹' (Fin.init ⁻¹' s) =
      Prod.fst ⁻¹' (Prod.fst ⁻¹' s) := by ext p; simp [appendRound]
  rw [h, restrict_fst_joint _ _ (measurable_fst hs), restrict_fst_joint _ _ hs]

variable (ν ν' : StochasticBandit k) (π : Policy k) {τ : Trajectory k → WithTop ℕ}

private def active (τ : Trajectory k → WithTop ℕ) (n : ℕ) : Set (History k n) :=
  {h | (n : WithTop ℕ) < τ (pad n h)}

private lemma activeMeas (hτ : IsStoppingTime (observationFiltration k) τ) (n : ℕ) :
    MeasurableSet (active τ n) :=
  measurable_pad n ((observationFiltration k).le n _ (hτ.measurableSet_gt n))

private lemma active_prefix (hτ : IsStoppingTime (observationFiltration k) τ) (n : ℕ)
    (ω : Trajectory k) : Trajectory.prefix n ω ∈ active τ n ↔ (n : WithTop ℕ) < τ ω :=
  mem_pad_iff (hτ.measurableSet_gt n) ω

private noncomputable def rewardSwitch (hτ : IsStoppingTime (observationFiltration k) τ)
    (n : ℕ) : Kernel (History k n × Fin k) ℝ := by
  classical
  exact Kernel.piecewise (measurable_fst (activeMeas hτ n)) (ν.rewardKernel n) (ν'.rewardKernel n)

private instance rewardSwitchMarkov (hτ : IsStoppingTime (observationFiltration k) τ) (n : ℕ) :
    IsMarkovKernel (rewardSwitch ν ν' hτ n) := by unfold rewardSwitch; infer_instance

private noncomputable def switched (hτ : IsStoppingTime (observationFiltration k) τ) :
    (n : ℕ) → Measure (History k n)
  | 0 => canonicalLaw ν π 0
  | n + 1 => extend (switched hτ n) π (rewardSwitch ν ν' hτ n)

private instance switchedProb (hτ : IsStoppingTime (observationFiltration k) τ) (n : ℕ) :
    IsProbabilityMeasure (switched ν ν' π hτ n) := by
  induction n with
  | zero => unfold switched; infer_instance
  | succ n ih =>
    change IsProbabilityMeasure (( (_ ⊗ₘ π.kernel n) ⊗ₘ rewardSwitch ν ν' hτ n).map appendRound)
    exact (Measure.isProbabilityMeasure_map_iff (History.measurable_snoc n).aemeasurable).2
      inferInstance

private lemma switch_on_active (hτ : IsStoppingTime (observationFiltration k) τ) (n : ℕ)
    (μ : Measure (History k n)) [SFinite μ] :
    extend (μ.restrict (active τ n)) π (rewardSwitch ν ν' hτ n) =
      extend (μ.restrict (active τ n)) π (ν.rewardKernel n) := by
  unfold extend
  congr 1
  apply Measure.compProd_congr
  rw [← restrict_fst_joint μ (π.kernel n) (activeMeas hτ n)]
  filter_upwards [ae_restrict_mem (measurable_fst (activeMeas hτ n))] with p hp
  classical
  simp [rewardSwitch, Kernel.piecewise_apply, hp]

private lemma active_succ_subset (hτ : IsStoppingTime (observationFiltration k) τ) (n : ℕ) :
    active τ (n+1) ⊆ Fin.init ⁻¹' active τ n := by
  intro h hh
  have eq : Fin.init h = Trajectory.prefix n (pad (n+1) h) := by
    funext i; simp [Trajectory.prefix, pad, Fin.init, Nat.lt_succ_of_lt i.isLt]; rfl
  rw [Set.mem_preimage, eq, active_prefix hτ]
  exact lt_trans (by exact_mod_cast n.lt_succ_self) hh

private lemma restrict_active (hτ : IsStoppingTime (observationFiltration k) τ) (n : ℕ) :
    (switched ν ν' π hτ n).restrict (active τ n) = (canonicalLaw ν π n).restrict (active τ n) ∧
      (switched ν ν' π hτ (n+1)).restrict (Fin.init ⁻¹' active τ n) =
        (canonicalLaw ν π (n+1)).restrict (Fin.init ⁻¹' active τ n) := by
  induction n with
  | zero =>
    refine ⟨rfl, ?_⟩
    change (extend _ _ _).restrict _ = (extend _ _ _).restrict _
    rw [restrict_extend _ _ _ (activeMeas hτ 0), restrict_extend _ _ _ (activeMeas hτ 0)]
    exact switch_on_active ν ν' π hτ 0 _
  | succ n ih =>
    have ha := congrArg (fun μ : Measure (History k (n+1)) ↦ μ.restrict (active τ (n+1))) ih.2
    simp only [Measure.restrict_restrict (activeMeas hτ _),
      Set.inter_eq_left.mpr (active_succ_subset hτ n)] at ha
    refine ⟨ha, ?_⟩
    change (extend _ _ _).restrict _ = (extend _ _ _).restrict _
    rw [restrict_extend _ _ _ (activeMeas hτ _), restrict_extend _ _ _ (activeMeas hτ _), ha,
      switch_on_active ν ν' π hτ]

private def decided (τ : Trajectory k → WithTop ℕ) (E : Set (Trajectory k)) (n : ℕ) :=
  pad n ⁻¹' (E ∩ {ω | τ ω ≤ n})

private lemma decidedMeas (hτ : IsStoppingTime (observationFiltration k) τ)
    {E : Set (Trajectory k)} (hE : MeasurableSet[hτ.measurableSpace] E) (n : ℕ) :
    MeasurableSet (decided τ E n) := measurable_pad n ((observationFiltration k).le n _ (hE.2 n))

private lemma decided_prefix (hτ : IsStoppingTime (observationFiltration k) τ)
    {E : Set (Trajectory k)} (hE : MeasurableSet[hτ.measurableSpace] E) (n : ℕ) (ω : Trajectory k) :
    Trajectory.prefix n ω ∈ decided τ E n ↔ ω ∈ E ∧ τ ω ≤ n := mem_pad_iff (hE.2 n) ω

private lemma switched_decided (hτ : IsStoppingTime (observationFiltration k) τ)
    {E : Set (Trajectory k)} (hE : MeasurableSet[hτ.measurableSpace] E) (n : ℕ) :
    switched ν ν' π hτ n (decided τ E n) = canonicalLaw ν π n (decided τ E n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let D := decided τ E (n+1)
    let U : Set (History k (n+1)) := Fin.init ⁻¹' decided τ E n
    let V : Set (History k (n+1)) := Fin.init ⁻¹' active τ n
    have hi : Measurable (Fin.init : History k (n+1) → History k n) :=
      measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
    have hD : MeasurableSet D := decidedMeas hτ hE (n+1)
    have hV := hi (activeMeas hτ n)
    have prev (h : History k (n+1)) : Fin.init h = Trajectory.prefix n (pad (n+1) h) := by
      funext i; simp [Trajectory.prefix, pad, Fin.init, Nat.lt_succ_of_lt i.isLt]; rfl
    have eq : D = U ∪ (D ∩ V) := by
      ext h
      change (_ ∧ _) ↔ Fin.init h ∈ decided τ E n ∨ ((_ ∧ _) ∧ Fin.init h ∈ active τ n)
      rw [prev, decided_prefix hτ hE, active_prefix hτ]
      have hn : (n : WithTop ℕ) ≤ ↑(n+1) := by exact_mod_cast n.le_succ
      by_cases hle : τ (pad (n+1) h) ≤ n
      · simp only [Set.mem_ofPred_eq, hle, hle.trans hn, not_lt.mpr hle, and_false,
          and_true, or_false]
      · simp [hle, lt_of_not_ge hle]
    have dis : Disjoint U (D ∩ V) := by
      refine Set.disjoint_left.2 fun h hu hv ↦ ?_
      have hu' : τ (pad n (Fin.init h)) ≤ ↑n := hu.2
      exact (not_lt.mpr hu') hv.2
    change switched ν ν' π hτ (n+1) D = canonicalLaw ν π (n+1) D
    rw [eq, measure_union dis (hD.inter hV), measure_union dis (hD.inter hV)]
    congr 1
    · change switched ν ν' π hτ (n+1) (Fin.init ⁻¹' _) = canonicalLaw ν π (n+1) (Fin.init ⁻¹' _)
      rw [← Measure.map_apply hi (decidedMeas hτ hE n),
        ← Measure.map_apply (μ := canonicalLaw ν π (n+1)) hi (decidedMeas hτ hE n)]
      change (extend _ _ _).map Fin.init _ = (extend _ _ _).map Fin.init _
      simpa only [map_init_extend] using ih
    · have he := congrArg (fun μ : Measure (History k (n+1)) ↦ μ D)
        (restrict_active ν ν' π hτ n).2
      simpa only [Measure.restrict_apply hD] using he

private abbrev pullEvent (τ : Trajectory k → WithTop ℕ) (j : ℕ) (a : Fin k) :=
  {ω : Trajectory k | (j : WithTop ℕ) < τ ω ∧ (ω j).1 = a}

omit [NeZero k] in
private lemma measurable_pullEvent (hτ : IsStoppingTime (observationFiltration k) τ)
    (j : ℕ) (a : Fin k) : MeasurableSet (pullEvent τ j a) :=
  ((observationFiltration k).le j _ (hτ.measurableSet_gt j)).inter
    ((measurable_pi_apply j).fst (measurableSet_singleton a))

private lemma joint_active (hτ : IsStoppingTime (observationFiltration k) τ) (n : ℕ) :
    ((switched ν ν' π hτ n ⊗ₘ π.kernel n).restrict (Prod.fst ⁻¹' active τ n)) =
    (((trajectoryLaw ν π).map (fun ω ↦ (Trajectory.prefix n ω, (ω n).1))).restrict
      (Prod.fst ⁻¹' active τ n)) := by
  have h : (trajectoryLaw ν π).map (fun ω ↦ (Trajectory.prefix n ω, (ω n).1)) =
      canonicalLaw ν π n ⊗ₘ π.kernel n := by
    let t := Fin.last n
    change _ = canonicalLaw ν π t ⊗ₘ π.kernel t
    rw [← map_take_action_canonicalLaw ν π t, ← map_prefix_trajectoryLaw ν π (n+1),
      Measure.map_map (History.measurable_take_action t) (Trajectory.measurable_prefix _)]
    rfl
  rw [h, restrict_fst_joint _ _ (activeMeas hτ _), restrict_fst_joint _ _ (activeMeas hτ _),
    (restrict_active ν ν' π hτ n).1]

private lemma switched_kl (hτ : IsStoppingTime (observationFiltration k) τ) (n : ℕ) :
    klDiv (switched ν ν' π hτ n) (canonicalLaw ν' π n) ≤
      ∑ j ∈ range n, ∑ a, trajectoryLaw ν π (pullEvent τ j a) * klDiv (ν.law a) (ν'.law a) := by
  classical
  induction n with
  | zero => simp [switched]
  | succ n ih =>
    rw [sum_range_succ]
    refine (klDiv_map_le _ _ (History.measurable_snoc n)).trans ?_
    rw [klDiv_compProd_eq_add _ _ (rewardSwitch ν ν' hτ n) (ν'.rewardKernel n),
      klDiv_compProd_left, klDiv_compProd_eq_lintegral]
    refine add_le_add ih (le_of_eq ?_)
    let cost (p : History k n × Fin k) := klDiv (ν.law p.2) (ν'.law p.2)
    have eq : (fun p ↦ klDiv (rewardSwitch ν ν' hτ n p) (ν'.rewardKernel n p)) =
        (Prod.fst ⁻¹' active τ n).indicator cost := by
      funext p; by_cases h : p.1 ∈ active τ n <;>
        simp [rewardSwitch, Kernel.piecewise_apply, Set.indicator, h, cost]
    rw [eq, lintegral_indicator (measurable_fst (activeMeas hτ n)), joint_active ν ν' π hτ n]
    let f (ω : Trajectory k) := (Trajectory.prefix n ω, (ω n).1)
    have hf : Measurable f := (Trajectory.measurable_prefix n).prodMk (measurable_pi_apply n).fst
    have hcost : Measurable (fun a ↦ klDiv (ν.law a) (ν'.law a)) := measurable_of_countable _
    change ∫⁻ p, cost p ∂((trajectoryLaw ν π).map f).restrict _ = _
    rw [Measure.restrict_map hf (measurable_fst (activeMeas hτ n)),
      lintegral_map (show Measurable cost from hcost.comp measurable_snd) hf]
    change ∫⁻ ω : Trajectory k, klDiv (ν.law (ω n).1) (ν'.law (ω n).1) ∂_ = _
    rw [← lintegral_map hcost (measurable_pi_apply n).fst, lintegral_fintype]
    apply sum_congr rfl; intro a _
    rw [mul_comm, Measure.map_apply (measurable_pi_apply n).fst (measurableSet_singleton a),
      Measure.restrict_apply ((measurable_pi_apply n).fst (measurableSet_singleton a))]
    congr 2
    ext ω
    change ((ω n).1 ∈ ({a} : Set (Fin k)) ∧ Trajectory.prefix n ω ∈ active τ n) ↔ _
    rw [active_prefix hτ]
    exact and_comm

/-- **Pull count at a stopping time.** For arm $a$ and stopping rule $\tau$, count the rounds
in which $a$ is selected before the experiment ends, including its last draw. For a nonterminating
path this count is allowed to be infinite. Coordinate $j$ is round $j+1$. This represents the
source’s stopped number of draws, extended to include nonterminating paths.

Source: E. Kaufmann, O. Cappé and A. Garivier, *On the Complexity of Best-Arm Identification in
Multi-Armed Bandit Models*, JMLR 17 (2016), 1–42, Lemma 1, p. 7,
[publisher PDF](https://www.jmlr.org/papers/volume17/kaufman16a/kaufman16a.pdf). -/
noncomputable def stoppedPullCount (τ : Trajectory k → WithTop ℕ) (a : Fin k) (ω : Trajectory k) :
    ℝ≥0∞ := ∑' j : ℕ, {w : Trajectory k | (j : WithTop ℕ) < τ w ∧ (w j).1 = a}.indicator 1 ω

omit [NeZero k] in
/-- **Stopped counts on a finite path prefix.** If a stopping rule has value $n$ on a path,
the stopped count of arm $a$ is its number of appearances in the first $n$ arm–reward pairs.
No stopping-time or distributional assumption is required for this pathwise identity.

Source: E. Kaufmann, O. Cappé and A. Garivier, *On the Complexity of Best-Arm Identification in
Multi-Armed Bandit Models*, JMLR 17 (2016), 1–42, Lemma 1, p. 7,
[publisher PDF](https://www.jmlr.org/papers/volume17/kaufman16a/kaufman16a.pdf). -/
lemma stoppedPullCount_of_eq {n : ℕ} {ω : Trajectory k} (h : τ ω = n) (a : Fin k) :
    stoppedPullCount τ a ω = (pullCount a (Trajectory.prefix n ω) : ℝ≥0∞) := by
  classical
  rw [stoppedPullCount, tsum_eq_sum (s := range n) (fun j hj ↦ ?_),
    ← Fin.sum_univ_eq_sum_range, pullCount_eq_sum]
  · push_cast
    apply sum_congr rfl; intro i _
    have hi : (i.val : WithTop ℕ) < ↑n := by exact_mod_cast i.isLt
    by_cases ha : (ω i).1 = a <;> simp [Set.indicator, h, hi, Trajectory.prefix, ha]
  · have hj' : ¬ (j : WithTop ℕ) < ↑n := by exact_mod_cast (show ¬ j < n by simpa using hj)
    simp [Set.indicator, h, hj']

private lemma switched_cost_le (hτ : IsStoppingTime (observationFiltration k) τ) (n : ℕ) :
    klDiv (switched ν ν' π hτ n) (canonicalLaw ν' π n) ≤
      ∑ a, (∫⁻ ω, stoppedPullCount τ a ω ∂trajectoryLaw ν π) * klDiv (ν.law a) (ν'.law a) := by
  refine (switched_kl ν ν' π hτ n).trans ?_
  rw [sum_comm]
  apply sum_le_sum; intro a _
  rw [← sum_mul]
  unfold stoppedPullCount
  rw [lintegral_tsum]
  · apply mul_le_mul_left
    simp_rw [lintegral_indicator_one (measurable_pullEvent hτ _ _)]
    exact sum_le_tsum _
  · exact fun j ↦ (measurable_one.indicator (measurable_pullEvent hτ j a)).aemeasurable

private lemma eventKlLe {α : Type*} [MeasurableSpace α] (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {S : Set α} (hS : MeasurableSet S) :
    MathlibExt.InformationTheory.binaryRelativeEntropy ⟨P.real S, by simp⟩ ⟨Q.real S, by simp⟩ ≤
      klDiv P Q := by
  let : Zero Bool := ⟨false⟩
  change klDiv (bernoulliMeasure true (0 : Bool) _) (bernoulliMeasure true (0 : Bool) _) ≤ _
  rw [← (hasLaw_indicator_bernoulliMeasure true (P := P) hS.nullMeasurableSet).map_eq,
    ← (hasLaw_indicator_bernoulliMeasure true (P := Q) hS.nullMeasurableSet).map_eq]
  exact klDiv_map_le _ _ (measurable_const.indicator hS)

private lemma truncated_bound (hτ : IsStoppingTime (observationFiltration k) τ)
    {E : Set (Trajectory k)} (hE : MeasurableSet[hτ.measurableSpace] E) (n : ℕ) :
    MathlibExt.InformationTheory.binaryRelativeEntropy
      ⟨(trajectoryLaw ν π).real (E ∩ {ω | τ ω ≤ n}), by simp⟩
      ⟨(trajectoryLaw ν' π).real (E ∩ {ω | τ ω ≤ n}), by simp⟩ ≤
      ∑ a, (∫⁻ ω, stoppedPullCount τ a ω ∂trajectoryLaw ν π) * klDiv (ν.law a) (ν'.law a) := by
  have he (v : StochasticBandit k) :
      canonicalLaw v π n (decided τ E n) = trajectoryLaw v π (E ∩ {ω | τ ω ≤ n}) := by
    rw [← map_prefix_trajectoryLaw v π, Measure.map_apply (Trajectory.measurable_prefix _)
      (decidedMeas hτ hE n)]
    congr 1; ext ω; exact decided_prefix hτ hE n ω
  have h := (eventKlLe (switched ν ν' π hτ n) (canonicalLaw ν' π n) (decidedMeas hτ hE n)).trans
    (switched_cost_le ν ν' π hτ n)
  simpa only [Measure.real_def, switched_decided ν ν' π hτ hE, he] using h

/-- **Information bound for a bounded stopped bandit experiment.** Fix a randomized sampling
policy and two stochastic bandits $\nu=(\nu_a)$ and $\nu'=(\nu'_a)$ on the same $k>0$ arms,
and let $\mathbb P_\nu$ and $\mathbb P_{\nu'}$ be the laws of the infinite arm–reward sequence
under that policy. Let $\tau$ be a stopping time for the arm–reward observation filtration with
$\tau\le n$ on every path, for a natural number $n$, and let $N_a(\tau)$ be the number of pulls
of arm $a$ in the first $\tau$ rounds. Then every event $E$ observable at $\tau$ satisfies
$d(\mathbb P_\nu(E),\mathbb P_{\nu'}(E))\le\sum_a\mathbb E_\nu[N_a(\tau)]\,D(\nu_a\Vert\nu'_a)$.
Here $d(x,y)$ is the relative entropy of the Bernoulli law of mean $x$ to that of mean $y$, and
$D$ is relative entropy; both are in nats, may be $+\infty$, and $0\cdot\infty=0$.

Source: E. Kaufmann, O. Cappé and A. Garivier, *On the Complexity of Best-Arm Identification in
Multi-Armed Bandit Models*, JMLR 17 (2016), 1–42, Lemma 1, p. 7,
[publisher PDF](https://www.jmlr.org/papers/volume17/kaufman16a/kaufman16a.pdf).
The source assumes
mutually absolutely continuous arm laws and permits almost surely finite stopping times.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
Exercise 15.7 (authors' online edition, p. 205) states the measurable-output form in a
finite-horizon experiment.
DOI: 10.1017/9781108571401; [author PDF](https://tor-lattimore.com/downloads/book/book.pdf). -/
theorem binaryRelativeEntropy_le_stoppedPullCount_of_bounded
    (hτ : IsStoppingTime (observationFiltration k) τ) {n : ℕ} (hcap : ∀ ω, τ ω ≤ n)
    {E : Set (Trajectory k)} (hE : MeasurableSet[hτ.measurableSpace] E) :
    MathlibExt.InformationTheory.binaryRelativeEntropy
      ⟨(trajectoryLaw ν π).real E, by simp⟩ ⟨(trajectoryLaw ν' π).real E, by simp⟩ ≤
      ∑ a, (∫⁻ ω, stoppedPullCount τ a ω ∂trajectoryLaw ν π) * klDiv (ν.law a) (ν'.law a) := by
  simpa [hcap] using truncated_bound ν ν' π hτ hE n

private lemma binary_limit {p q : unitInterval} {p' q' : ℕ → unitInterval} {c : ℝ≥0∞}
    (hp : Filter.Tendsto (fun n ↦ (p' n : ℝ)) Filter.atTop (nhds (p : ℝ)))
    (hq : Filter.Tendsto (fun n ↦ (q' n : ℝ)) Filter.atTop (nhds (q : ℝ)))
    (h : ∀ n, MathlibExt.InformationTheory.binaryRelativeEntropy (p' n) (q' n) ≤ c) :
    MathlibExt.InformationTheory.binaryRelativeEntropy p q ≤ c := by
  rw [MathlibExt.InformationTheory.binaryRelativeEntropy,
    MathlibExt.InformationTheory.DonskerVaradhan.klDiv_eq_iSup]
  refine iSup₂_le fun f ⟨hf, C, hC⟩ ↦ ?_
  let av (r : ℝ) (g : Bool → ℝ) := r * g true + (1-r) * g false
  let g := Real.exp ∘ f
  have ha (u : Bool → ℝ) : Continuous (fun r ↦ av r u) := by unfold av; fun_prop
  have hg : 0 < av q g := by
    have h1 := q.2.1; have h2 := q.2.2
    by_cases hq0 : (q : ℝ) = 0
    · simp [av, hq0, g, Real.exp_pos]
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne h1 (Ne.symm hq0)) (Real.exp_pos _))
        (mul_nonneg (sub_nonneg.mpr h2) (Real.exp_pos _).le)
  have lim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (((ha f).continuousAt.tendsto.comp hp).sub (((ha g).continuousAt.tendsto.comp hq).log hg.ne'))
  simp only [integral_bernoulliMeasure, smul_eq_mul]
  apply le_of_tendsto lim
  apply Filter.Eventually.of_forall; intro n
  refine le_trans ?_ (h n)
  have b :=
    MathlibExt.InformationTheory.DonskerVaradhan.ofReal_integral_sub_log_integral_exp_le_klDiv
    (μ := bernoulliMeasure true false (p' n)) (ν := bernoulliMeasure true false (q' n)) hf hC
  simpa only [MathlibExt.InformationTheory.binaryRelativeEntropy, av, g, Function.comp_apply,
    integral_bernoulliMeasure, smul_eq_mul] using b

/-- **Change of measure at a bandit stopping time.** Fix a randomized sampling
policy and two stochastic bandits $\nu=(\nu_a)$ and $\nu'=(\nu'_a)$ on the same $k>0$ arms,
and let $\mathbb P_\nu$ and $\mathbb P_{\nu'}$ be the laws of the infinite arm–reward sequence
under that policy. Let $\tau$ be a stopping time for the arm–reward observation filtration,
finite almost surely under both $\mathbb P_\nu$ and $\mathbb P_{\nu'}$, and let $N_a(\tau)$ be the
number of pulls of arm $a$ in the first $\tau$ rounds. Then every event $E$ observable at $\tau$
satisfies
$d(\mathbb P_\nu(E),\mathbb P_{\nu'}(E))\le\sum_a\mathbb E_\nu[N_a(\tau)]\,D(\nu_a\Vert\nu'_a)$.
Here $d(x,y)$ is the relative entropy of the Bernoulli law of mean $x$ to that of mean $y$, and
$D$ is relative entropy; both are in nats, may be $+\infty$, and $0\cdot\infty=0$.

Source: E. Kaufmann, O. Cappé and A. Garivier, *On the Complexity of Best-Arm Identification in
Multi-Armed Bandit Models*, JMLR 17 (2016), 1–42, Lemma 1, p. 7,
[publisher PDF](https://www.jmlr.org/papers/volume17/kaufman16a/kaufman16a.pdf).
The source assumes
mutually absolutely continuous arm laws and permits almost surely finite stopping times. -/
theorem binaryRelativeEntropy_le_stoppedPullCount (hτ : IsStoppingTime (observationFiltration k) τ)
    (hν : ∀ᵐ ω ∂trajectoryLaw ν π, τ ω ≠ ⊤) (hν' : ∀ᵐ ω ∂trajectoryLaw ν' π, τ ω ≠ ⊤)
    {E : Set (Trajectory k)} (hE : MeasurableSet[hτ.measurableSpace] E) :
    MathlibExt.InformationTheory.binaryRelativeEntropy
      ⟨(trajectoryLaw ν π).real E, by simp⟩ ⟨(trajectoryLaw ν' π).real E, by simp⟩ ≤
      ∑ a, (∫⁻ ω, stoppedPullCount τ a ω ∂trajectoryLaw ν π) * klDiv (ν.law a) (ν'.law a) := by
  let S (n : ℕ) := E ∩ {ω | τ ω ≤ n}
  have mono : Monotone S := fun i j hij ω hw ↦
    ⟨hw.1, hw.2.trans (show (i : WithTop ℕ) ≤ ↑j by exact_mod_cast hij)⟩
  have limit (P : Measure (Trajectory k)) [IsProbabilityMeasure P] (hP : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
      Filter.Tendsto (fun n ↦ P.real (S n)) Filter.atTop (nhds (P.real E)) := by
    have hu : (⋃ n, S n) =ᵐ[P] E := by
      filter_upwards [hP] with ω hω
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hω
      simp [S, ← ht, show ∃ j : ℕ, t ≤ j from ⟨t, le_rfl⟩]
    have hm := tendsto_measure_iUnion_atTop (μ := P) mono
    rw [measure_congr hu] at hm
    exact (ENNReal.tendsto_toReal (measure_ne_top P E)).comp hm
  exact binary_limit (p' := fun n ↦ ⟨(trajectoryLaw ν π).real (S n), by simp⟩)
    (q' := fun n ↦ ⟨(trajectoryLaw ν' π).real (S n), by simp⟩)
    (limit _ hν) (limit _ hν') (truncated_bound ν ν' π hτ hE)

end Cslib.MachineLearning.Bandit
