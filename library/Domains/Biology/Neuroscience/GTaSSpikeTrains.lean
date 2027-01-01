/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Generalized thinning-and-shift spike trains

The generalized thinning-and-shift (GTaS) model generates the spike trains of `N` neurons from
one Poisson mother process of rate `λ`: each mother event is copied to a random set `D` of
neurons, drawn with probability `p D`, and the copies are shifted by a random vector with law
`Q D`. This module defines the model's parameters, the probability `p̄ S` that an event is
copied to every neuron of `S`, and the mixture `Q i` of the shift laws seen by neuron `i`. It
proves that, before shifting, the train of each neuron `i` is a Poisson process of rate `p̄ {i} λ`
(thinning of the mother process), that the shift of an event copied to `i` has the mixture law
`Q i`, and that the single and multiple interaction processes have the marking probabilities
that give their marginal rates. That the shifted trains are again Poisson processes (the
displacement theorem) is not proved here.

## Conventions

- Neurons form a finite type `ι`; markings are elements of `Finset ι`, with Mathlib's
  measurable structure `Finset.instMeasurableSpace`.
- The mother process is a counting process `M : ℝ≥0 → Ω → ℕ` on `[0, ∞)` with
  `ProbabilityTheory.IsPoissonProcess`; the markings `D j` of its events are i.i.d., with law
  `p`, and independent of `M`. The train of neuron `i` before shifting is
  `ProbabilityTheory.PoissonProcess.thinning M` with the marks `i ∈ D j`.
- The shift laws are measures on `ι → ℝ`, and the mixture `Q i` is a measure on `ℝ`.

## References

* [J. Trousdale, Y. Hu, E. Shea-Brown and K. Josić, *A generative spike train model with
  time-structured higher order correlations*][trousdale2013generative] (not read; unverified) and
  [N. Bäuerle and R. Grübel, *Multivariate counting processes: copulas and
  beyond*][bauerle2005multivariate] (not read; unverified).
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace Domains.Biology.Neuroscience.GTaS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Parameters of the generalized thinning-and-shift model.** For a finite set $\iota$ of $N$
neurons, the parameters are a rate $\lambda > 0$ of the mother process, a probability
distribution $(p_D)_{D \subseteq \iota}$ on the markings, the subsets $D$ of neurons to which a
mother event is copied, with $p_D \ge 0$ and $\sum_D p_D = 1$, and for each marking $D$ a
probability measure $Q_D$ on $\mathbb{R}^\iota$, the law of the shift (jitter) vector of the copies.

Source: as defined on the repository page
[GTaS model and its marginal Poisson structure](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/part-02/generalized-thinning-and-shift-spike-trains/gtas-model-and-marginal-poisson-structure.md),
which credits [J. Trousdale, Y. Hu, E. Shea-Brown and K. Josić, *A generative spike train model
with time-structured higher order correlations* (Sections 2.1, 2.2.1 and 2.3 (Equations
8–10))][trousdale2013generative] (not read; unverified) and [N. Bäuerle and R. Grübel,
*Multivariate counting processes: copulas and beyond*][bauerle2005multivariate]
(not read; unverified). -/
structure Params (ι : Type*) [Fintype ι] where
  /-- The rate $\lambda$ of the mother process. -/
  rate : ℝ≥0
  /-- The rate $\lambda$ is positive. -/
  rate_pos : 0 < rate
  /-- The probability $p_D$ of the marking $D$. -/
  marking : Finset ι → ℝ≥0
  /-- The probabilities $p_D$ of the markings add up to $1$. -/
  sum_marking : ∑ D, marking D = 1
  /-- The law $Q_D$ of the shift vector of an event with marking $D$. -/
  shift : Finset ι → Measure (ι → ℝ)
  /-- Each $Q_D$ is a probability measure. -/
  isProbabilityMeasure_shift : ∀ D, IsProbabilityMeasure (shift D)

/-- **Probability that an event is copied to a set of neurons.** For GTaS parameters with
marking distribution $(p_D)_{D \subseteq \iota}$ and a set $S$ of neurons, the probability
$\bar p_S = \sum_{D \supseteq S} p_D$ that a mother event is copied to every neuron of $S$, and
possibly to others.

Source: as defined on the repository page
[GTaS model and its marginal Poisson structure](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/part-02/generalized-thinning-and-shift-spike-trains/gtas-model-and-marginal-poisson-structure.md),
which credits [J. Trousdale, Y. Hu, E. Shea-Brown and K. Josić, *A generative spike train model
with time-structured higher order correlations* (Sections 2.1, 2.2.1 and 2.3 (Equations
8–10))][trousdale2013generative] (not read; unverified). -/
def markedProb (G : Params ι) (S : Finset ι) : ℝ≥0 :=
  ∑ D ∈ univ.filter (S ⊆ ·), G.marking D

/-- **Mixture of the shift laws seen by a neuron.** For GTaS parameters with marking
distribution $(p_D)_{D \subseteq \iota}$ and shift laws $Q_D$, and a neuron $i$, the measure
$Q_i = \bigl(\sum_{D \ni i} p_D\, Q_D^{\{i\}}\bigr) / \bigl(\sum_{D \ni i} p_D\bigr)$ on
$\mathbb{R}$, where $Q_D^{\{i\}}$ is the $i$-th marginal of $Q_D$, the law of the $i$-th
coordinate of a vector with law $Q_D$; it is a probability measure when $\sum_{D \ni i} p_D > 0$.
When no marking containing $i$ has positive probability, $Q_i$ is the zero measure; this
convention is introduced here.

Source: as defined on the repository page
[GTaS model and its marginal Poisson structure](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/part-02/generalized-thinning-and-shift-spike-trains/gtas-model-and-marginal-poisson-structure.md),
which credits [J. Trousdale, Y. Hu, E. Shea-Brown and K. Josić, *A generative spike train model
with time-structured higher order correlations* (Sections 2.1, 2.2.1 and 2.3 (Equations
8–10))][trousdale2013generative] (not read; unverified). -/
noncomputable def shiftMixture (G : Params ι) (i : ι) : Measure ℝ :=
  (markedProb G {i} : ℝ≥0∞)⁻¹ •
    ∑ D ∈ univ.filter (i ∈ ·), (G.marking D : ℝ≥0∞) • (G.shift D).map (fun y ↦ y i)

/-- **Joint law of the marking and the shift of a mother event.** For GTaS parameters with
marking distribution $(p_D)_{D \subseteq \iota}$ and shift laws $Q_D$, the law
$\sum_D p_D\, \delta_D \otimes Q_D$ on pairs $(D, y)$ of a marking and a shift vector, where
$\delta_D$ is the point mass at $D$: the marking $D$ is drawn with probability $p_D$, and given
$D$ the shift vector $y$ has law $Q_D$.

Source: as defined on the repository page
[GTaS model and its marginal Poisson structure](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/part-02/generalized-thinning-and-shift-spike-trains/gtas-model-and-marginal-poisson-structure.md),
which credits [J. Trousdale, Y. Hu, E. Shea-Brown and K. Josić, *A generative spike train model
with time-structured higher order correlations* (Sections 2.1, 2.2.1 and 2.3 (Equations
8–10))][trousdale2013generative] (not read; unverified). -/
noncomputable def markShiftLaw (G : Params ι) : Measure (Finset ι × (ι → ℝ)) :=
  ∑ D, (G.marking D : ℝ≥0∞) • (Measure.dirac D).prod (G.shift D)

/-- **Train of a neuron before shifting.** Let $M$ be the counting process of mother events on
$[0, \infty)$, $M(t)$ the number of mother events in $[0, t]$, and let $D_j$ be the marking of
the $j$-th mother event, $j = 0, 1, 2, \dots$ in time order. For a neuron $i$, the train of $i$
before shifting counts, at each time $t$, the mother events in $[0, t]$ whose marking contains
$i$: the number of $j < M(t)$ with $i \in D_j$. Counting the copies at their mother times on
$[0, \infty)$, before the shifts are applied, is introduced here.

Source: as defined on the repository page
[GTaS model and its marginal Poisson structure](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/part-02/generalized-thinning-and-shift-spike-trains/gtas-model-and-marginal-poisson-structure.md),
which credits [J. Trousdale, Y. Hu, E. Shea-Brown and K. Josić, *A generative spike train model
with time-structured higher order correlations* (Sections 2.1, 2.2.1 and 2.3 (Equations
8–10))][trousdale2013generative] (not read; unverified). -/
noncomputable def unshiftedTrain {Ω : Type*} (M : ℝ≥0 → Ω → ℕ) (D : ℕ → Ω → Finset ι) (i : ι) :
    ℝ≥0 → Ω → ℕ :=
  PoissonProcess.thinning M (fun j ω ↦ decide (i ∈ D j ω))

-- The shift laws are probability measures.
instance instIsProbabilityMeasureShift (G : Params ι) (D : Finset ι) :
    IsProbabilityMeasure (G.shift D) :=
  G.isProbabilityMeasure_shift D

-- Unfolds the unexposed definition.
theorem markedProb_singleton (G : Params ι) (i : ι) :
    markedProb G {i} = ∑ D ∈ univ.filter (i ∈ ·), G.marking D := by
  simp only [markedProb, singleton_subset_iff]

-- The probability that an event is copied to a set is at most one.
theorem markedProb_le_one (G : Params ι) (S : Finset ι) : markedProb G S ≤ 1 := by
  rw [markedProb, ← G.sum_marking]
  exact sum_le_sum_of_subset (filter_subset _ _)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Marginals of the GTaS model before shifting.** Let $\iota$ be a finite set of neurons and
consider GTaS parameters with mother rate $\lambda > 0$ and marking distribution
$(p_D)_{D \subseteq \iota}$. Let $M$ be a Poisson process of rate $\lambda$ on $[0, \infty)$
under a probability measure $P$, the mother process, and let $D_0, D_1, \dots$ be the markings of
its events in time order: random subsets of $\iota$, independent and identically distributed
with $P(D_j = D) = p_D$ for every $D$, and independent of $M$. Then for every neuron $i$, the
train of $i$ before shifting, which counts the mother events in $[0, t]$ whose marking contains
$i$, is a Poisson process of rate $\bar p_{\{i\}} \lambda$, where
$\bar p_{\{i\}} = \sum_{D \ni i} p_D$.

Source: as stated on the repository page
[GTaS model and its marginal Poisson structure](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/part-02/generalized-thinning-and-shift-spike-trains/gtas-model-and-marginal-poisson-structure.md),
which credits [J. Trousdale, Y. Hu, E. Shea-Brown and K. Josić, *A generative spike train model
with time-structured higher order correlations* (Sections 2.1, 2.2.1 and 2.3 (Equations
8–10))][trousdale2013generative] (not read; unverified). -/
theorem isPoissonProcess_unshiftedTrain (G : Params ι) {M : ℝ≥0 → Ω → ℕ}
    {D : ℕ → Ω → Finset ι} (hM : IsPoissonProcess M G.rate P) (hDm : ∀ j, Measurable (D j))
    (hD : ∀ j S, P.real {ω | D j ω = S} = G.marking S) (hDind : iIndepFun D P)
    (hMD : IndepFun (fun ω t ↦ M t ω) (fun ω j ↦ D j ω) P) (i : ι) :
    IsPoissonProcess (unshiftedTrain M D i) (markedProb G {i} * G.rate) P := by
  have : IsProbabilityMeasure P := hDind.isProbabilityMeasure
  have hmem : Measurable fun S : Finset ι ↦ decide (i ∈ S) := by
    refine measurable_to_bool ?_
    convert measurableSet_mem_finset i using 1
    ext S
    simp
  refine hM.thinning (markedProb_le_one G {i}) (fun j ↦ hmem.comp (hDm j)) (fun j ↦ ?_)
    (hDind.comp (fun _ S ↦ decide (i ∈ S)) (fun _ ↦ hmem))
    (hMD.comp measurable_id (Measurable.of_eval fun j ↦ hmem.comp (measurable_pi_apply j)))
  have hset : {ω | decide (i ∈ D j ω) = true} =
      D j ⁻¹' ((univ.filter (i ∈ ·) : Finset (Finset ι)) : Set (Finset ι)) := by
    ext ω
    simp
  rw [hset, ← sum_measureReal_preimage_singleton _
    (fun S _ ↦ hDm j (measurableSet_singleton S)), markedProb_singleton, NNReal.coe_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [← hD j S]
  rfl

/-- **Shift law of an event copied to a neuron.** Let $\iota$ be a finite set of neurons and
consider GTaS parameters with marking distribution $(p_D)_{D \subseteq \iota}$ and shift laws
$Q_D$. For a mother event whose marking $D$ is drawn with probability $p_D$ and whose shift
vector $y$ has law $Q_D$ given $D$, and for every neuron $i$ and every Borel set
$A \subseteq \mathbb{R}$, the probability that the event is copied to $i$ with shift
$y_i \in A$ equals $\bar p_{\{i\}}\, Q_i(A)$, where $\bar p_{\{i\}} = \sum_{D \ni i} p_D$ and
$Q_i = \bigl(\sum_{D \ni i} p_D\, Q_D^{\{i\}}\bigr) / \bar p_{\{i\}}$ is the mixture of the
$i$-th marginals $Q_D^{\{i\}}$ of the $Q_D$ ($Q_i = 0$ when $\bar p_{\{i\}} = 0$). So the shift
of an event copied to $i$ has law $Q_i$.

Source: as stated on the repository page
[GTaS model and its marginal Poisson structure](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/part-02/generalized-thinning-and-shift-spike-trains/gtas-model-and-marginal-poisson-structure.md),
which credits [J. Trousdale, Y. Hu, E. Shea-Brown and K. Josić, *A generative spike train model
with time-structured higher order correlations* (Sections 2.1, 2.2.1 and 2.3 (Equations
8–10))][trousdale2013generative] (not read; unverified). -/
theorem markShiftLaw_copied (G : Params ι) (i : ι) {A : Set ℝ} (hA : MeasurableSet A) :
    markShiftLaw G {q | i ∈ q.1 ∧ q.2 i ∈ A} = markedProb G {i} * shiftMixture G i A := by
  have hmeas : MeasurableSet {q : Finset ι × (ι → ℝ) | i ∈ q.1 ∧ q.2 i ∈ A} :=
    (measurable_fst (measurableSet_mem_finset i)).inter
      (((measurable_pi_apply i).comp measurable_snd) hA)
  have hterm : ∀ D, ((Measure.dirac D).prod (G.shift D)) {q | i ∈ q.1 ∧ q.2 i ∈ A} =
      if i ∈ D then (G.shift D).map (fun y ↦ y i) A else 0 := by
    intro D
    rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hmeas,
      Measure.map_apply (measurable_pi_apply i) hA]
    by_cases hi : i ∈ D <;> simp [hi, Set.preimage]
  have hsum : markShiftLaw G {q | i ∈ q.1 ∧ q.2 i ∈ A} =
      ∑ D ∈ univ.filter (i ∈ ·), (G.marking D : ℝ≥0∞) * (G.shift D).map (fun y ↦ y i) A := by
    simp [markShiftLaw, hterm, sum_filter]
  rw [hsum, shiftMixture]
  simp only [smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]
  by_cases h0 : markedProb G {i} = 0
  · have hz : ∀ D ∈ univ.filter (i ∈ ·), G.marking D = 0 := by
      rw [markedProb_singleton] at h0
      exact sum_eq_zero_iff.1 h0
    rw [h0]
    simp only [ENNReal.coe_zero, zero_mul]
    exact sum_eq_zero fun D hD ↦ by simp [hz D hD]
  · rw [← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast h0) ENNReal.coe_ne_top, one_mul]

/-! ### The single and multiple interaction processes -/

/-- **Marking of the single interaction process.** For rates $\lambda_i \ge 0$, one for each
neuron $i$, and a common rate $\lambda_c \ge 0$, with $\lambda = \lambda_c + \sum_i \lambda_i$,
the marking distribution $p_D = \bigl(\lambda_c \mathbf{1}\{D = \iota\} + \sum_i \lambda_i
\mathbf{1}\{D = \{i\}\}\bigr) / \lambda$, where $\mathbf{1}\{\cdot\}$ is $1$ when the condition
holds and $0$ otherwise: the marking is the single neuron $i$ with probability
$\lambda_i / \lambda$ and all neurons with probability $\lambda_c / \lambda$. Adding the two
contributions, which coincide when there is a single neuron, is introduced here, and so is taking
the formula for all rates, with every $p_D = 0$ when $\lambda = 0$.

Source: as defined on the repository page
[GTaS model and its marginal Poisson structure](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/part-02/generalized-thinning-and-shift-spike-trains/gtas-model-and-marginal-poisson-structure.md),
which credits [J. Trousdale, Y. Hu, E. Shea-Brown and K. Josić, *A generative spike train model
with time-structured higher order correlations* (Sections 2.1, 2.2.1 and 2.3 (Equations
8–10))][trousdale2013generative] (not read; unverified). -/
noncomputable def sipMarking (lam : ι → ℝ≥0) (lamC : ℝ≥0) (D : Finset ι) : ℝ≥0 :=
  ((if D = univ then lamC else 0) + ∑ i, if D = {i} then lam i else 0) / (lamC + ∑ i, lam i)

/-- **Marking of the multiple interaction process.** For a retention probability
$\varepsilon \in [0, 1]$ and $N$ neurons, the marking distribution
$p_D = \varepsilon^{|D|} (1 - \varepsilon)^{N - |D|}$: each neuron independently keeps a copy of
the mother event with probability $\varepsilon$. Taking the formula for every
$\varepsilon \ge 0$, with $1 - \varepsilon$ read as $0$ when $\varepsilon > 1$, is introduced
here.

Source: as defined on the repository page
[GTaS model and its marginal Poisson structure](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/part-02/generalized-thinning-and-shift-spike-trains/gtas-model-and-marginal-poisson-structure.md),
which credits [J. Trousdale, Y. Hu, E. Shea-Brown and K. Josić, *A generative spike train model
with time-structured higher order correlations* (Sections 2.1, 2.2.1 and 2.3 (Equations
8–10))][trousdale2013generative] (not read; unverified). -/
noncomputable def mipMarking (ε : ℝ≥0) (D : Finset ι) : ℝ≥0 :=
  ε ^ D.card * (1 - ε) ^ (Fintype.card ι - D.card)

-- The single interaction marking is a probability distribution.
theorem sum_sipMarking (lam : ι → ℝ≥0) (lamC : ℝ≥0) (hpos : 0 < lamC + ∑ i, lam i) :
    ∑ D, sipMarking lam lamC D = 1 := by
  simp only [sipMarking, div_eq_mul_inv, ← sum_mul, sum_add_distrib]
  rw [sum_ite_eq' univ univ, Finset.sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true]
  exact mul_inv_cancel₀ hpos.ne'

-- Under the single interaction marking, neuron `i` receives a copy with probability
-- `(λ_i + λ_c) / λ`.
theorem sum_sipMarking_mem (lam : ι → ℝ≥0) (lamC : ℝ≥0) (i : ι) :
    ∑ D ∈ univ.filter (i ∈ ·), sipMarking lam lamC D = (lam i + lamC) / (lamC + ∑ j, lam j) := by
  simp only [sipMarking, div_eq_mul_inv, ← sum_mul, sum_add_distrib]
  rw [sum_ite_eq' _ univ, Finset.sum_comm]
  simp only [sum_ite_eq', mem_filter, mem_univ, true_and, mem_singleton]
  simp [add_comm]

-- Under the multiple interaction marking, each neuron receives a copy with probability `ε`.
theorem sum_mipMarking_mem {ε : ℝ≥0} (hε : ε ≤ 1) (i : ι) :
    ∑ D ∈ univ.filter (i ∈ ·), mipMarking ε D = ε := by
  have himage : univ.filter (i ∈ ·) = ((univ : Finset ι).erase i).powerset.image (insert i) := by
    ext D
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset]
    constructor
    · intro hi
      exact ⟨D.erase i, fun j hj ↦ mem_erase.2 ⟨(mem_erase.1 hj).1, mem_univ j⟩,
        insert_erase hi⟩
    · rintro ⟨E, -, rfl⟩
      exact mem_insert_self i E
  rw [himage, sum_image]
  · have hcard : ∀ E ∈ ((univ : Finset ι).erase i).powerset, (insert i E).card = E.card + 1 :=
      fun E hE ↦ card_insert_of_notMem fun h ↦ (mem_erase.1 (mem_powerset.1 hE h)).1 rfl
    have hN : Fintype.card ι = ((univ : Finset ι).erase i).card + 1 := by
      rw [card_erase_of_mem (mem_univ i), card_univ,
        Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨i⟩)]
    calc ∑ E ∈ ((univ : Finset ι).erase i).powerset, mipMarking ε (insert i E)
        = ∑ E ∈ ((univ : Finset ι).erase i).powerset,
            ε * (ε ^ E.card * (1 - ε) ^ (((univ : Finset ι).erase i).card - E.card)) := by
          refine sum_congr rfl fun E hE ↦ ?_
          rw [mipMarking, hcard E hE, hN, Nat.add_sub_add_right, pow_succ]
          ring
      _ = ε := by
          rw [← mul_sum, sum_pow_mul_eq_add_pow, add_tsub_cancel_of_le hε, one_pow, mul_one]
  · intro E hE F hF hEF
    have hiE : i ∉ E := fun h ↦ (mem_erase.1 (mem_powerset.1 hE h)).1 rfl
    have hiF : i ∉ F := fun h ↦ (mem_erase.1 (mem_powerset.1 hF h)).1 rfl
    rw [← erase_insert hiE, ← erase_insert hiF, hEF]

/-- **Parameters of the single interaction process.** For rates $\lambda_i \ge 0$, one for each
neuron $i$, and a common rate $\lambda_c \ge 0$ with $\lambda = \lambda_c + \sum_i \lambda_i > 0$,
the GTaS parameters with mother rate $\lambda$, marking distribution
$p_D = \bigl(\lambda_c \mathbf{1}\{D = \iota\} + \sum_i \lambda_i \mathbf{1}\{D = \{i\}\}\bigr) /
\lambda$, where $\mathbf{1}\{\cdot\}$ is $1$ when the condition holds and $0$ otherwise, and every
shift law equal to the point mass at $0 \in \mathbb{R}^\iota$ (no shifts).
Adding the two contributions to $p_D$, which coincide when there is a single neuron, is introduced
here.

Source: as defined on the repository page
[GTaS model and its marginal Poisson structure](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/part-02/generalized-thinning-and-shift-spike-trains/gtas-model-and-marginal-poisson-structure.md),
which credits [J. Trousdale, Y. Hu, E. Shea-Brown and K. Josić, *A generative spike train model
with time-structured higher order correlations* (Sections 2.1, 2.2.1 and 2.3 (Equations
8–10))][trousdale2013generative] (not read; unverified). -/
noncomputable def sipParams (lam : ι → ℝ≥0) (lamC : ℝ≥0) (hpos : 0 < lamC + ∑ i, lam i) :
    Params ι where
  rate := lamC + ∑ i, lam i
  rate_pos := hpos
  marking := sipMarking lam lamC
  sum_marking := sum_sipMarking lam lamC hpos
  shift _ := Measure.dirac 0
  isProbabilityMeasure_shift _ := inferInstance

/-- **Parameters of the multiple interaction process.** For a retention probability
$\varepsilon \in [0, 1]$ and a rate $\lambda > 0$, the GTaS parameters with mother rate $\lambda$,
marking distribution $p_D = \varepsilon^{|D|} (1 - \varepsilon)^{N - |D|}$ for the $N$ neurons, and
every shift law equal to the point mass at $0 \in \mathbb{R}^\iota$ (no shifts).

Source: as defined on the repository page
[GTaS model and its marginal Poisson structure](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/part-02/generalized-thinning-and-shift-spike-trains/gtas-model-and-marginal-poisson-structure.md),
which credits [J. Trousdale, Y. Hu, E. Shea-Brown and K. Josić, *A generative spike train model
with time-structured higher order correlations* (Sections 2.1, 2.2.1 and 2.3 (Equations
8–10))][trousdale2013generative] (not read; unverified). -/
noncomputable def mipParams (ε : ℝ≥0) (hε : ε ≤ 1) (lam : ℝ≥0) (hlam : 0 < lam) : Params ι where
  rate := lam
  rate_pos := hlam
  marking := mipMarking ε
  sum_marking := by
    simp only [mipMarking]
    rw [Fintype.sum_pow_mul_eq_add_pow, add_tsub_cancel_of_le hε, one_pow]
  shift _ := Measure.dirac 0
  isProbabilityMeasure_shift _ := inferInstance

omit [DecidableEq ι] in
-- Unfolds the unexposed definition, for the tests.
theorem mipParams_rate {ε : ℝ≥0} (hε : ε ≤ 1) {lam : ℝ≥0} (hlam : 0 < lam) :
    (mipParams ε hε lam hlam : Params ι).rate = lam := by
  rw [mipParams]

omit [DecidableEq ι] in
-- Unfolds the unexposed definition, for the tests.
theorem mipParams_marking {ε : ℝ≥0} (hε : ε ≤ 1) {lam : ℝ≥0} (hlam : 0 < lam) :
    (mipParams ε hε lam hlam : Params ι).marking = mipMarking ε := by
  rw [mipParams]

omit [DecidableEq ι] in
-- Unfolds the unexposed definition, for the tests.
theorem mipMarking_apply (ε : ℝ≥0) (D : Finset ι) :
    mipMarking ε D = ε ^ D.card * (1 - ε) ^ (Fintype.card ι - D.card) := by
  rw [mipMarking]

/-- **Marginal rate of the single interaction process.** For rates $\lambda_i \ge 0$, one for each
neuron $i$ of a finite set $\iota$, and a common rate $\lambda_c \ge 0$ with
$\lambda = \lambda_c + \sum_i \lambda_i > 0$, consider the GTaS parameters of the single interaction
process: mother rate $\lambda$, marking $\{i\}$ with probability $\lambda_i / \lambda$ and marking
$\iota$ with probability $\lambda_c / \lambda$, and no shifts. Then for every neuron $i$ the
probability $\bar p_{\{i\}} = \sum_{D \ni i} p_D$ that a mother event is copied to $i$ satisfies
$\bar p_{\{i\}} \lambda = \lambda_i + \lambda_c$, the rate of $Z_i + Z_c$ for independent Poisson
processes $Z_i$ and $Z_c$ of rates $\lambda_i$ and $\lambda_c$.

Source: as stated on the repository page
[GTaS model and its marginal Poisson structure](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/part-02/generalized-thinning-and-shift-spike-trains/gtas-model-and-marginal-poisson-structure.md),
which credits [J. Trousdale, Y. Hu, E. Shea-Brown and K. Josić, *A generative spike train model
with time-structured higher order correlations* (Sections 2.1, 2.2.1 and 2.3 (Equations
8–10))][trousdale2013generative] (not read; unverified). -/
theorem markedProb_sipParams_mul_rate (lam : ι → ℝ≥0) (lamC : ℝ≥0)
    (hpos : 0 < lamC + ∑ i, lam i) (i : ι) :
    markedProb (sipParams lam lamC hpos) {i} * (sipParams lam lamC hpos).rate =
      lam i + lamC := by
  rw [markedProb_singleton]
  change (∑ D ∈ univ.filter (i ∈ ·), sipMarking lam lamC D) * (lamC + ∑ j, lam j) = lam i + lamC
  rw [sum_sipMarking_mem, div_mul_cancel₀ _ hpos.ne']

/-- **Marginal probability of the multiple interaction process.** For a finite set $\iota$ of $N$
neurons, a retention probability $\varepsilon \in [0, 1]$ and a rate $\lambda > 0$, consider the
GTaS parameters of the multiple interaction process: mother rate $\lambda$, marking distribution
$p_D = \varepsilon^{|D|} (1 - \varepsilon)^{N - |D|}$ and no shifts. Then for every neuron $i$ the
probability $\bar p_{\{i\}} = \sum_{D \ni i} p_D$ that a mother event is copied to $i$ equals
$\varepsilon$, so the train of $i$ has rate $\varepsilon \lambda$.

Source: as stated on the repository page
[GTaS model and its marginal Poisson structure](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/part-02/generalized-thinning-and-shift-spike-trains/gtas-model-and-marginal-poisson-structure.md),
which credits [J. Trousdale, Y. Hu, E. Shea-Brown and K. Josić, *A generative spike train model
with time-structured higher order correlations* (Sections 2.1, 2.2.1 and 2.3 (Equations
8–10))][trousdale2013generative] (not read; unverified). -/
theorem markedProb_mipParams {ε : ℝ≥0} (hε : ε ≤ 1) {lam : ℝ≥0} (hlam : 0 < lam) (i : ι) :
    markedProb (mipParams ε hε lam hlam) {i} = ε := by
  rw [markedProb_singleton]
  exact sum_mipMarking_mem hε i

end Domains.Biology.Neuroscience.GTaS
