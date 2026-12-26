/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SequenceCenterLabelLaw
public import Domains.Biology.ComputationalBiology.SequenceCenterCountTransition
import Mathlib.Probability.Kernel.WithDensity

/-!
# Birth, death and conditional refresh

Each proposed count has its own law on intermediate states. A birth appends a new center and a
death drops the last center. Provisional parameters are replaced by a conditional posterior draw
once the move has been accepted or rejected.
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.SequenceCenterGaussianMixtureWanted.Sampler

open MeasureTheory ProbabilityTheory Set
open Domains.Biology.ComputationalBiology.SequenceCenterGaussianMixture
open scoped ENNReal NNReal

open Matrix

variable {X : Type*} {N : ℕ} {L U c : ℝ} {π : Fin N → ℝ}

/-- For `N > 0`, use the state's count index if it belongs to `Fin N`, and zero otherwise. -/
def index (hN : 0 < N) (s : SamplerState N) : Fin N :=
  if h : s.1 < N then ⟨s.1, h⟩ else ⟨0, hN⟩

lemma index_value (hN : 0 < N) {s : SamplerState N} (hs : Valid L U (parameters s)) :
    (index hN s).val = s.1 := by
  have h : s.1 < N := valid_lt hs
  simp [index, h]

lemma index_measurable (hN : 0 < N) : Measurable (index hN) := by
  apply measurable_slices
  intro n
  exact measurable_const (a := if h : n < N then (⟨n, h⟩ : Fin N) else ⟨0, hN⟩)

private def provisional (L : ℝ) {n : ℕ} (z : Fin (n + 1) → Fin N) : SamplerState N :=
  ⟨n, ((fun _ => ((n : ℝ) + 1)⁻¹), (fun _ => L), z), fun _ => 0⟩

private lemma provisional_valid {n : ℕ} {z : Fin (n + 1) → Fin N}
    (hz : Function.Injective z) (hLU : L < U) : Valid L U (parameters (provisional L z)) := by
  refine ⟨fun j => ?_, ?_, fun _ => ⟨le_rfl, hLU.le⟩, hz⟩
  · change 0 < ((n : ℝ) + 1)⁻¹
    positivity
  · change ∑ _ : Fin (n + 1), ((n : ℝ) + 1)⁻¹ = 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, mul_inv_cancel₀ (by positivity)]

private def grow (L : ℝ) (s : SamplerState N) (i : Fin N) : SamplerState N :=
  provisional L (Fin.snoc s.2.1.2.2 i)

private def shrink (L : ℝ) : SamplerState N → SamplerState N
  | ⟨0, p⟩ => ⟨0, p⟩
  | ⟨_ + 1, p⟩ => provisional L (fun j => p.1.2.2 j.castSucc)

private lemma grow_spec {s : SamplerState N} (hs : Valid L U (parameters s)) (hLU : L < U)
    {i : Fin N} (hi : i ∉ range s.2.1.2.2) :
    Valid L U (parameters (grow L s i)) ∧ ∀ j, IsBirthAt s j (grow L s i) ↔ j = i := by
  refine ⟨provisional_valid (Fin.snoc_injective_iff.mpr ⟨hs.2.2.2, hi⟩) hLU, fun j => ?_⟩
  constructor
  · rintro ⟨_, hj, he⟩
    exact (insert_inj hj).mp (he.symm.trans (Fin.range_snoc _ _))
  · rintro rfl
    exact ⟨rfl, hi, Fin.range_snoc _ _⟩

private lemma shrink_spec {s : SamplerState N} (hs : Valid L U (parameters s)) (hLU : L < U)
    (hn : 0 < s.1) : Valid L U (parameters (shrink L s)) ∧ ∃ i, IsBirthAt (shrink L s) i s := by
  obtain ⟨_ | n, p⟩ := s
  · exact (Nat.lt_irrefl 0 hn).elim
  let z := p.1.2.2
  have h : Function.Injective (Fin.snoc (Fin.init z) (z (Fin.last (n + 1)))) := by
    rw [Fin.snoc_init_self]
    exact hs.2.2.2
  obtain ⟨hz, hi⟩ := Fin.snoc_injective_iff.mp h
  refine ⟨provisional_valid hz hLU, z (Fin.last (n + 1)), rfl, hi, ?_⟩
  exact (congrArg range (Fin.snoc_init_self z)).symm.trans (Fin.range_snoc _ _)

variable (D : X → X → ℝ) (x : Fin N → X)

/-- Give each current center index score zero. At any other observation `i : Fin N`, use
`1 / (c + max 0 (assignedDensity D x s i))`. For `c > 0` the scores of unused indices are
positive and nonincreasing in the assigned density. -/
def score (c : ℝ) (s : SamplerState N) (i : Fin N) : ℝ := by
  classical
  exact if i ∈ range s.2.1.2.2 then 0 else (c + max 0 (assignedDensity D x s i))⁻¹

local instance samplerSingletons : MeasurableSingletonClass (SamplerState N) where
  measurableSet_singleton s := MeasurableSpace.measurableSet_iInf.mpr fun n =>
    ((countable_singleton s).preimage (sigma_mk_injective (i := n)
      (β := fun m => Param N m × (Fin N → Fin (m + 1))))).measurableSet

private lemma score_pos (hc : 0 < c) {s : SamplerState N} {i : Fin N}
    (hi : i ∉ range s.2.1.2.2) : 0 < score D x c s i := by
  rw [score, ite_eq_right hi]
  exact inv_pos.mpr (add_pos_of_pos_of_nonneg hc (le_max_left _ _))

private def birth (L c : ℝ) (s : SamplerState N) : Measure (SamplerState N) :=
  mix (fun i => score D x c s i / ∑ j, score D x c s j) (fun i => Measure.dirac (grow L s i))

private lemma birth_spec (hc : 0 < c) (hLU : L < U) {s : SamplerState N}
    (hs : Valid L U (parameters s)) (hn : s.1 + 1 < N) :
    IsProbabilityMeasure (birth D x L c s) ∧
    (∀ᵐ t ∂birth D x L c s, Valid L U (parameters t) ∧ ∃ i, IsBirthAt s i t) ∧
    ∀ i, birth D x L c s {t | IsBirthAt s i t} =
      ENNReal.ofReal (score D x c s i / ∑ j, score D x c s j) := by
  have he : ∃ i, i ∉ range s.2.1.2.2 := by
    by_contra! h
    have hs' : Function.Surjective s.2.1.2.2 := h
    have : N ≤ s.1 + 1 := by simpa using Fintype.card_le_of_surjective _ hs'
    omega
  have hnn (i : Fin N) : 0 ≤ score D x c s i := by
    unfold score
    split
    · exact le_rfl
    · exact (inv_pos.mpr (add_pos_of_pos_of_nonneg hc (le_max_left _ _))).le
  have hp : 0 < ∑ i, score D x c s i := by
    obtain ⟨i, hi⟩ := he
    exact Finset.sum_pos' (fun j _ => hnn j) ⟨i, Finset.mem_univ _, score_pos D x hc hi⟩
  refine ⟨mix_prob (fun i => div_nonneg (hnn i) hp.le) ?_ (fun _ => inferInstance), ?_, ?_⟩
  · rw [← Finset.sum_div, div_self hp.ne']
  · apply Measure.ae_sum_iff.mpr
    intro i
    by_cases hi : i ∈ range s.2.1.2.2
    · simp [score, hi]
    apply Measure.ae_smul_measure
    rw [ae_dirac_eq]
    exact Filter.eventually_pure.mpr ⟨(grow_spec hs hLU hi).1, i,
      ((grow_spec hs hLU hi).2 i).mpr rfl⟩
  · intro i
    rw [birth, mix_apply, Finset.sum_eq_single i]
    · by_cases hi : i ∈ range s.2.1.2.2
      · simp [score, hi]
      rw [Measure.dirac_apply_of_mem (show IsBirthAt s i (grow L s i) from
        ((grow_spec hs hLU hi).2 i).mpr rfl), mul_one]
    · intro j _ hji
      by_cases hj : j ∈ range s.2.1.2.2
      · simp [score, hj]
      rw [Measure.dirac_apply, indicator_of_notMem
        (show ¬ IsBirthAt s i (grow L s j) from fun e =>
          hji (((grow_spec hs hLU hj).2 i).mp e).symm), mul_zero]
    · simp

private def branch (L c : ℝ) (s : SamplerState N) (j : Fin N) : Measure (SamplerState N) :=
  if j.val = s.1 + 1 then birth D x L c s
  else if s.1 = j.val + 1 then Measure.dirac (shrink L s) else Measure.dirac s

private lemma branch_measurable (L c : ℝ) (j : Fin N) :
    Measurable (fun s => branch D x L c s j) := by
  classical
  have hg (i : Fin N) : Measurable (fun s : SamplerState N => grow L s i) := by
    refine measurable_slices fun n => ?_
    exact (measurable_of_countable (fun z : Fin (n + 1) → Fin N =>
      provisional L (Fin.snoc z i))).comp measurable_fst.snd.snd
  have hd : Measurable (shrink (N := N) L) := by
    apply measurable_slices
    rintro (_ | n)
    · exact fun _ hA => MeasurableSpace.measurableSet_iInf.mp hA 0
    · exact (measurable_of_countable (fun z : Fin (n + 2) → Fin N =>
        provisional L (fun j => z j.castSucc))).comp measurable_fst.snd.snd
  have hm (i : Fin N) : Measurable (fun s => score D x c s i) := by
    refine measurable_slices fun n => measurable_from_prod_countable_left fun z => ?_
    unfold score
    refine Measurable.ite ?_ measurable_const (Measurable.inv (measurable_const.add
      (measurable_const.max ?_)))
    · exact measurable_snd.snd (Set.toFinite {f : Fin (n + 1) → Fin N | i ∈ range f}).measurableSet
    · exact (measurable_kernel D x i).comp
        (show Measurable (fun θ : Param N n => (θ.2.1 (z i), θ.2.2 (z i))) by fun_prop)
  have hb : Measurable (birth D x L c) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [birth, mix_apply]
    exact Finset.measurable_sum _ fun i _ =>
      ((hm i).div (Finset.measurable_sum _ fun k _ => hm k)).ennreal_ofReal.mul
        ((Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp (hg i)))
  have hf : Measurable (fun s : SamplerState N => s.1) :=
    measurable_slices fun _ => measurable_const
  unfold branch
  exact Measurable.ite (measurableSet_eq_fun measurable_const (hf.add_const 1)) hb
    (Measurable.ite (measurableSet_eq_fun hf measurable_const) (Measure.measurable_dirac.comp hd)
      Measure.measurable_dirac)

private lemma branch_spec (hc : 0 < c) (hLU : L < U) {s : SamplerState N}
    (hs : Valid L U (parameters s)) (j : Fin N) :
    IsProbabilityMeasure (branch D x L c s j) ∧
    (∀ᵐ t ∂branch D x L c s j, Valid L U (parameters t) ∧
      (t.1 = s.1 ∨ (∃ i, IsBirthAt s i t) ∨ ∃ i, IsBirthAt t i s)) ∧
    ((j.val = s.1 ∨ j.val = s.1 + 1 ∨ s.1 = j.val + 1) →
      ∀ᵐ t ∂branch D x L c s j, t.1 = j.val) := by
  unfold branch
  split_ifs with hb hd
  · obtain ⟨hm, hv, _⟩ := birth_spec D x hc hLU hs (by omega)
    refine ⟨hm, hv.mono fun t ht => ⟨ht.1, .inr (.inl ht.2)⟩, fun _ => ?_⟩
    exact hv.mono fun t ht => by obtain ⟨i, hi⟩ := ht.2; exact hi.1.trans hb.symm
  · obtain ⟨hv, i, hi⟩ := shrink_spec hs hLU (by omega)
    rw [ae_dirac_eq]
    exact ⟨inferInstance, Filter.eventually_pure.mpr ⟨hv, .inr (.inr ⟨i, hi⟩)⟩,
      fun _ => Filter.eventually_pure.mpr (Nat.add_right_cancel (hi.1.symm.trans hd))⟩
  · rw [ae_dirac_eq]
    exact ⟨inferInstance, Filter.eventually_pure.mpr ⟨hs, .inl rfl⟩,
      fun h => Filter.eventually_pure.mpr (by omega)⟩

/-- For `N > 0`, propose counts using `walk N` on states valid for `L, U`. At a birth, use
`ENNReal.ofReal` of each score from `D`, `x` and `c` divided by the sum of the scores. For
`c > 0` this normalizes the weights over unused indices. A death drops the last center.
Outside the valid set, return the starting state. -/
@[no_expose] def proposal (hN : 0 < N) (L U c : ℝ) : Kernel (SamplerState N) (SamplerState N) := by
  classical
  refine ⟨fun s => if Valid L U (parameters s) then
    mix (walk N (index hN s)) (branch D x L c s) else Measure.dirac s, ?_⟩
  refine Measurable.ite (measurable_valid.comp measurable_parameters).setOf ?_
    Measure.measurable_dirac
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp only [mix_apply]
  exact Finset.measurable_sum _ fun j _ =>
    (((measurable_of_countable (fun i => walk N i j)).comp (index_measurable hN)).ennreal_ofReal.mul
      ((Measure.measurable_coe hA).comp (branch_measurable D x L c j)))

lemma proposal_markov (hN : 0 < N) (hc : 0 < c) (hLU : L < U) :
    IsMarkovKernel (proposal D x hN L U c) := by
  refine ⟨fun s => ?_⟩
  rw [proposal, Kernel.coe_mk]
  split
  · rename_i hs
    exact mix_prob (fun j => nonneg_of_mem_rowStochastic (walk_stochastic N))
      (sum_row_of_mem_rowStochastic (walk_stochastic N) _) fun j => (branch_spec D x hc hLU hs j).1
  · infer_instance

lemma proposal_support (hN : 0 < N) (hc : 0 < c) (hLU : L < U) {s : SamplerState N}
    (hs : Valid L U (parameters s)) : ∀ᵐ t ∂proposal D x hN L U c s,
    Valid L U (parameters t) ∧ (t.1 = s.1 ∨ (∃ i, IsBirthAt s i t) ∨ ∃ i, IsBirthAt t i s) := by
  rw [proposal, Kernel.coe_mk, ite_eq_left hs]
  exact Measure.ae_sum_iff.mpr fun j => Measure.ae_smul_measure (branch_spec D x hc hLU hs j).2.1 _

lemma proposal_birth (hN : 0 < N) (hc : 0 < c) (hLU : L < U) {s : SamplerState N}
    (hs : Valid L U (parameters s)) {i : Fin N} (hi : i ∉ range s.2.1.2.2) :
    0 < proposal D x hN L U c s {t | IsBirthAt s i t} ∧
      ∀ j, j ∉ range s.2.1.2.2 → assignedDensity D x s j ≤ assignedDensity D x s i →
        proposal D x hN L U c s {t | IsBirthAt s i t} ≤
          proposal D x hN L U c s {t | IsBirthAt s j t} := by
  have hn : s.1 + 1 < N := by
    simpa using Fintype.card_lt_of_injective_of_notMem s.2.1.2.2 hs.2.2.2 hi
  let k := (⟨s.1 + 1, hn⟩ : Fin N)
  have he (j : Fin N) : proposal D x hN L U c s {t | IsBirthAt s j t} =
      ENNReal.ofReal (walk N (index hN s) k) *
        ENNReal.ofReal (score D x c s j / ∑ l, score D x c s l) := by
    rw [proposal, Kernel.coe_mk, ite_eq_left hs, mix_apply, Finset.sum_eq_single k]
    · rw [branch, ite_eq_left (show k.val = s.1 + 1 from rfl), (birth_spec D x hc hLU hs hn).2.2]
    · intro m _ hmk
      rw [branch, ite_eq_right (show m.val ≠ s.1 + 1 from fun h => hmk (Fin.ext h))]
      split
      · rename_i hd
        obtain ⟨l, hl⟩ := (shrink_spec hs hLU (by omega)).2
        have hb : ¬IsBirthAt s j (shrink L s) := fun h => by have := hl.1; have := h.1; omega
        simp [Measure.dirac_apply, hb]
      · have hb : ¬IsBirthAt s j s := fun h => by have := h.1; omega
        simp [Measure.dirac_apply, hb]
    · simp
  have hw : 0 < walk N (index hN s) k := (walk_pos _ _).mpr
    (.inr (.inl (by rw [index_value hN hs])))
  have hsum : 0 < ∑ l, score D x c s l := by
    apply Finset.sum_pos' _ ⟨i, Finset.mem_univ _, score_pos D x hc hi⟩
    intro l _
    by_cases hl : l ∈ range s.2.1.2.2
    · simp [score, hl]
    exact (score_pos D x hc hl).le
  rw [he i]
  refine ⟨ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hw).ne'
    (ENNReal.ofReal_pos.mpr (div_pos (score_pos D x hc hi) hsum)).ne', ?_⟩
  intro j hj hji
  rw [he j]
  refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right ?_ hsum.le)) zero_le
  rw [score, score, ite_eq_right hi, ite_eq_right hj]
  exact inv_anti₀ (add_pos_of_pos_of_nonneg hc (le_max_left _ _))
    (add_le_add_right (max_le_max_left _ hji) _)

lemma proposal_death (hN : 0 < N) (c : ℝ) (hLU : L < U) {s : SamplerState N}
    (hs : Valid L U (parameters s)) (hn : 0 < s.1) :
    0 < proposal D x hN L U c s {t | ∃ i, IsBirthAt t i s} := by
  let k : Fin N := ⟨s.1 - 1, by have h := index_value hN hs; omega⟩
  have hk : s.1 = k.val + 1 := (Nat.sub_add_cancel hn).symm
  have hw : 0 < walk N (index hN s) k := (walk_pos _ _).mpr
    (.inr (.inr ((index_value hN hs).trans hk)))
  rw [proposal, Kernel.coe_mk, ite_eq_left hs, mix_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ k))
  rw [branch, ite_eq_right (by omega : k.val ≠ s.1 + 1), ite_eq_left hk,
    Measure.dirac_apply_of_mem (show ∃ i, IsBirthAt (shrink L s) i s from
      (shrink_spec hs hLU hn).2), mul_one]
  exact ENNReal.ofReal_pos.mpr hw

/-- For `N > 0` and weights `π : Fin N → ℝ`, apply `ENNReal.ofReal` to the Barker ratio
of the two states' count indices. -/
def acceptance (hN : 0 < N) (π : Fin N → ℝ) (s t : SamplerState N) : ℝ≥0∞ :=
  ENNReal.ofReal (accept π (index hN s) (index hN t))

lemma acceptance_measurable (hN : 0 < N) (π : Fin N → ℝ) :
    Measurable (Function.uncurry (acceptance hN π)) := by
  exact (measurable_of_countable (fun p : Fin N × Fin N => ENNReal.ofReal (accept π p.1 p.2))).comp
    (((index_measurable hN).comp measurable_fst).prodMk ((index_measurable hN).comp measurable_snd))

/-- For `N > 0` and real weights `π : Fin N → ℝ`, weight each Markov proposal `Q s` by
`acceptance hN π s`. Add a point mass at `s` of size one minus the resulting mass, truncated
at zero. When every `π i` is positive, this gives a Markov kernel with the Barker acceptance
probabilities. For arbitrary weights the total mass may exceed one. -/
def corrected (hN : 0 < N) (π : Fin N → ℝ) (Q : Kernel (SamplerState N) (SamplerState N))
    [IsMarkovKernel Q] : Kernel (SamplerState N) (SamplerState N) := by
  refine ⟨fun s => (Q s).withDensity (acceptance hN π s) +
    (1 - ∫⁻ t, acceptance hN π s t ∂Q s) • Measure.dirac s, ?_⟩
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have ha := acceptance_measurable hN π
  simp only [add_apply, withDensity_apply _ hA, smul_apply, smul_eq_mul]
  exact (ha.setLIntegral_kernel_prod_right hA).add
    ((measurable_const.sub ha.lintegral_kernel_prod_right).mul
      ((Measure.measurable_coe hA).comp Measure.measurable_dirac))

lemma corrected_markov (hN : 0 < N) (hp : ∀ i, 0 < π i)
    (Q : Kernel (SamplerState N) (SamplerState N)) [IsMarkovKernel Q] :
    IsMarkovKernel (corrected hN π Q) := by
  refine ⟨fun s => ⟨?_⟩⟩
  rw [corrected, Kernel.coe_mk, add_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_apply, smul_eq_mul, measure_univ, mul_one]
  apply add_tsub_cancel_of_le
  calc ∫⁻ t, acceptance hN π s t ∂Q s ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂Q s :=
        lintegral_mono fun t => ENNReal.ofReal_le_one.mpr (accept_bounds hp _ _).2
    _ = 1 := by simp

/-- For `N > 0`, return the measure from the family `ρ` at the state's `Fin N` index.
In the sampler this redraws all parameters and labels conditional on the selected count. -/
def refresh (hN : 0 < N) (ρ : Fin N → Measure (SamplerState N)) :
    Kernel (SamplerState N) (SamplerState N) :=
  ⟨fun s => ρ (index hN s), (measurable_of_countable ρ).comp (index_measurable hN)⟩

lemma iteration (hN : 0 < N) (hp : ∀ i, 0 < π i) (hc : 0 < c) (hLU : L < U)
    (ρ : Fin N → Measure (SamplerState N)) {s : SamplerState N} (hs : Valid L U (parameters s)) :
    letI := proposal_markov D x hN hc hLU
    (refresh hN ρ ∘ₖ corrected hN π (proposal D x hN L U c)) s =
      mix (transition π (index hN s)) ρ := by
  let i := index hN s
  have hq (j : Fin N) : 0 ≤ walk N i j := nonneg_of_mem_rowStochastic (walk_stochastic N)
  have ha (j : Fin N) : 0 ≤ walk N i j * accept π i j :=
    mul_nonneg (hq j) (accept_bounds hp i j).1.le
  have eval (g : Fin N → ℝ≥0∞) :
      ∫⁻ t, g (index hN t) ∂proposal D x hN L U c s = ∑ j, ENNReal.ofReal (walk N i j) * g j := by
    rw [proposal, Kernel.coe_mk, ite_eq_left hs, mix, lintegral_sum_measure, tsum_fintype]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_smul_measure, smul_eq_mul]
    by_cases h : walk N i j = 0
    · change ENNReal.ofReal (walk N i j) * _ = _
      rw [h, ENNReal.ofReal_zero, zero_mul, zero_mul]
    obtain ⟨hm, _, he⟩ := branch_spec D x hc hLU hs j
    have hj := (walk_pos i j).mp (lt_of_le_of_ne (hq j) (Ne.symm h))
    unfold i at hj
    rw [index_value hN hs] at hj
    congr 1
    calc ∫⁻ t, g (index hN t) ∂branch D x L c s j =
          ∫⁻ _, g j ∂branch D x L c s j := by
            refine lintegral_congr_ae ((he hj).mono fun t ht => congrArg g ?_)
            exact Fin.ext (by simp [index, ht, j.isLt])
      _ = g j := by simp
  have hrej : 1 - ∫⁻ t, acceptance hN π s t ∂proposal D x hN L U c s =
      ENNReal.ofReal (1 - ∑ j, walk N i j * accept π i j) := by
    rw [ENNReal.ofReal_sub _ (Finset.sum_nonneg fun j _ => ha j), ENNReal.ofReal_one,
      ENNReal.ofReal_sum_of_nonneg (fun j _ => ha j)]
    congr 1
    exact (eval fun j => ENNReal.ofReal (accept π i j)).trans
      (Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_mul (hq j)).symm)
  have hQ := proposal_markov D x hN hc hLU
  ext A hA
  have hma : Measurable (acceptance hN π s) :=
    (acceptance_measurable hN π).comp measurable_prodMk_left
  rw [Kernel.comp_apply' _ _ _ hA, corrected, Kernel.coe_mk, lintegral_add_measure,
    lintegral_withDensity_eq_lintegral_mul _ hma ((refresh hN ρ).measurable_coe hA),
    lintegral_smul_measure, smul_eq_mul, lintegral_dirac, hrej, mix_apply]
  change (∫⁻ t, ENNReal.ofReal (accept π i (index hN t)) * ρ (index hN t) A
    ∂proposal D x hN L U c s) + _ * ρ i A = ∑ j, ENNReal.ofReal (transition π i j) * ρ j A
  rw [eval (fun j => ENNReal.ofReal (accept π i j) * ρ j A)]
  have he (j : Fin N) : ENNReal.ofReal (transition π i j) * ρ j A =
      ENNReal.ofReal (walk N i j) * (ENNReal.ofReal (accept π i j) * ρ j A) +
      if j = i then ENNReal.ofReal (1 - ∑ k, walk N i k * accept π i k) * ρ i A else 0 := by
    by_cases hj : j = i
    · subst j
      rw [transition, Matrix.of_apply, ite_eq_left rfl, ite_eq_left rfl,
        ENNReal.ofReal_add (ha i) (sub_nonneg.mpr (accepted_le hp i)),
        ENNReal.ofReal_mul (hq i), add_mul, mul_assoc]
    · simp only [transition, Matrix.of_apply, ite_eq_right hj, add_zero,
        ENNReal.ofReal_mul (hq j), mul_assoc]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp

end WantedExt.Biology.SequenceCenterGaussianMixtureWanted.Sampler
