/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Setoid.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Basic

/-!
# Distinguishing regulatory programs by experiments

Each experiment on a signaling pathway has a set of predicted model states, and each regulatory
program predicts a response in each model state. Two programs are separated by an experiment when
they lie in different blocks of the supremum of the partitions by equal predicted response over
the experiment's predicted model states, and a list of experiments separates them when one of its
experiments does.

* `Design`: the predicted model states of the experiments and the responses of the programs.
* `Design.partition`, `Design.listPartition`: the partition $T(e)$ of the programs induced by an
  experiment and the meet $S(E)$ over a list of experiments; `Design.Distinguishes`: two programs
  lie in different blocks of $S(E)$.
* `Design.entropy`, `Design.fup`: the partition entropy and the fraction of undistinguished pairs
  of $S(E)$.
* `Design.IsGreedyRun`: the greedy selection of candidate experiments by entropy gain.
* `Design.distinguishes_robust`: two programs distinguished by a list of experiments have different
  predicted responses under every choice of predicted model states of the experiments.
-/

public section

open Finset

namespace Domains.Biology.SystemsBiology.InformativeExperiments

/-- **Experiments, predicted model states and responses.** For a set $R$ of regulatory programs, a
set of experiments and a set of model states, a design records for each experiment $e$ and model
state $m$ whether $m$ is a predicted model state of $e$, and for each program $\rho$ and model
state $m$ the response $\rho$ predicts for its target gene in $m$, a value in a set $V$ of
responses.

Describing the predicted model states and the responses abstractly, without the logical model that
produces them, is introduced here.

Source: as defined on the repository page [Greedy partition-entropy selection of informative
experiments](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/identifiability-and-inference/experiment-design-for-distinguishing-regulatory-programs/greedy-partition-entropy-selection-of-informative-experiments.md),
which credits [E. Szczurek, I. Gat-Viks, J. Tiuryn and M. Vingron, *Elucidating regulatory
mechanisms downstream of a signaling pathway using informative experiments* (Experimental design;
Distinguishing regulatory programs)][szczurek2009elucidating] (not read; unverified). -/
structure Design (R X M V : Type*) where
  /-- Whether a model state is a predicted model state of an experiment. -/
  predicted : X → M → Prop
  /-- The response a program predicts in a model state. -/
  resp : R → M → V

namespace Design

variable {R X M V : Type*} (D : Design R X M V)

/-- **Partition induced by an experiment.** For a design, the partition $T(e)$ of the programs
induced by an experiment $e$ is the supremum, in the lattice of partitions ordered by refinement,
of the partitions of the programs by equal predicted response, over the predicted model states of
$e$; it is the single-block partition if $e$ has no predicted model state.

Source: as defined on the repository page [Greedy partition-entropy selection of informative
experiments](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/identifiability-and-inference/experiment-design-for-distinguishing-regulatory-programs/greedy-partition-entropy-selection-of-informative-experiments.md),
which credits [E. Szczurek, I. Gat-Viks, J. Tiuryn and M. Vingron, *Elucidating regulatory
mechanisms downstream of a signaling pathway using informative experiments* (Distinguishing
regulatory programs)][szczurek2009elucidating] (not read; unverified). -/
noncomputable def partition (e : X) : Setoid R :=
  @ite _ (∃ m, D.predicted e m) (Classical.propDecidable _)
    (⨆ m, ⨆ (_ : D.predicted e m), Setoid.ker (D.resp · m)) ⊤

/-- **Partition induced by a list of experiments.** For a design and a list
$E = e_1, \dots, e_n$ of experiments, $S(E) = T(e_1) \wedge \dots \wedge T(e_n)$ is the meet of
the partitions the experiments induce; it is the single-block partition for the empty list.

Source: as defined on the repository page [Greedy partition-entropy selection of informative
experiments](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/identifiability-and-inference/experiment-design-for-distinguishing-regulatory-programs/greedy-partition-entropy-selection-of-informative-experiments.md),
which credits [E. Szczurek, I. Gat-Viks, J. Tiuryn and M. Vingron, *Elucidating regulatory
mechanisms downstream of a signaling pathway using informative experiments* (Distinguishing
regulatory programs)][szczurek2009elucidating] (not read; unverified). -/
def listPartition (E : List X) : Setoid R where
  r ρ ρ' := ∀ e ∈ E, D.partition e ρ ρ'
  iseqv := ⟨fun _ e _ => (D.partition e).refl' _, fun h e he => (D.partition e).symm' (h e he),
    fun h₁ h₂ e he => (D.partition e).trans' (h₁ e he) (h₂ e he)⟩

/-- **Distinguished programs.** For a design, a list $E$ of experiments distinguishes two programs
when they lie in different blocks of the partition $S(E)$ that $E$ induces.

Source: as defined on the repository page [Greedy partition-entropy selection of informative
experiments](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/identifiability-and-inference/experiment-design-for-distinguishing-regulatory-programs/greedy-partition-entropy-selection-of-informative-experiments.md),
which credits [E. Szczurek, I. Gat-Viks, J. Tiuryn and M. Vingron, *Elucidating regulatory
mechanisms downstream of a signaling pathway using informative experiments* (Distinguishing
regulatory programs)][szczurek2009elucidating] (not read; unverified). -/
def Distinguishes (E : List X) (ρ ρ' : R) : Prop :=
  ¬ D.listPartition E ρ ρ'

-- Unfolds the unexposed definition, for computations in the tests.
theorem partition_eq_iSup {e : X} (h : ∃ m, D.predicted e m) :
    D.partition e = ⨆ m, ⨆ (_ : D.predicted e m), Setoid.ker (D.resp · m) := by
  rw [Design.partition]
  simp only [h, ↓reduceIte]

-- Unfolds the unexposed definition, for computations in the tests.
theorem listPartition_apply {E : List X} {ρ ρ' : R} :
    D.listPartition E ρ ρ' ↔ ∀ e ∈ E, D.partition e ρ ρ' := by
  rw [Design.listPartition]
  rfl

-- Unfolds the unexposed definition, for computations in the tests.
theorem distinguishes_iff {E : List X} {ρ ρ' : R} :
    D.Distinguishes E ρ ρ' ↔ ¬ D.listPartition E ρ ρ' := by
  rw [Design.Distinguishes]

/-- **Robustness of distinguished programs to multiple steady states.** For a design, if a list
$E$ of experiments distinguishes two programs, then for every choice of a predicted model state
$m_e$ of each experiment $e$ of $E$, some experiment $e$ of $E$ has different predicted responses
of the two programs in $m_e$: their predicted response profiles differ under every combination of
predicted model states of the experiments.

Source: as stated on the repository page [Greedy partition-entropy selection of informative
experiments](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/identifiability-and-inference/experiment-design-for-distinguishing-regulatory-programs/greedy-partition-entropy-selection-of-informative-experiments.md),
which credits [E. Szczurek, I. Gat-Viks, J. Tiuryn and M. Vingron, *Elucidating regulatory
mechanisms downstream of a signaling pathway using informative experiments* (Supplementary
information, Propositions 1 and 2)][szczurek2009elucidating] (not read; unverified). -/
theorem distinguishes_robust {E : List X} {ρ ρ' : R} (h : D.Distinguishes E ρ ρ')
    (m : X → M) (hm : ∀ e ∈ E, D.predicted e (m e)) :
    ∃ e ∈ E, D.resp ρ (m e) ≠ D.resp ρ' (m e) := by
  classical
  by_contra hne
  push Not at hne
  apply h
  -- every experiment of the list relates the two programs
  intro e he
  have hpart := D.partition_eq_iSup ⟨m e, hm e he⟩
  have hle : Setoid.ker (D.resp · (m e)) ≤ D.partition e := by
    rw [hpart]
    exact le_iSup_of_le (m e) (le_iSup_of_le (hm e he) le_rfl)
  exact hle (Setoid.ker_def.2 (hne e he))

variable [Fintype R]

/-- The number of programs in the block of `ρ` in a partition. -/
private noncomputable def blockSize (s : Setoid R) (ρ : R) : ℕ := by
  classical
  exact (univ.filter fun ρ' => s ρ ρ').card

/-- **Partition entropy of a list of experiments.** For a design with $r$ programs and a list $E$
of experiments whose partition $S(E)$ has blocks of sizes $n_1, \dots, n_C$,

$$H(E) = -\sum_{c=1}^{C} \frac{n_c}{r}\log\frac{n_c}{r},$$

computed here as $-\frac1r\sum_\rho \log\frac{n(\rho)}{r}$, where $n(\rho)$ is the size of the
block of the program $\rho$. Taking the logarithm to be natural is introduced here.

Source: as defined on the repository page [Greedy partition-entropy selection of informative
experiments](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/identifiability-and-inference/experiment-design-for-distinguishing-regulatory-programs/greedy-partition-entropy-selection-of-informative-experiments.md),
which credits [E. Szczurek, I. Gat-Viks, J. Tiuryn and M. Vingron, *Elucidating regulatory
mechanisms downstream of a signaling pathway using informative experiments* (The MEED
algorithm)][szczurek2009elucidating] (not read; unverified). -/
noncomputable def entropy (E : List X) : ℝ :=
  -(1 / (Fintype.card R : ℝ)) *
    ∑ ρ, Real.log ((blockSize (D.listPartition E) ρ : ℝ) / Fintype.card R)

/-- **Fraction of undistinguished pairs.** For a design with $r$ programs and a list $E$ of
experiments whose partition $S(E)$ has blocks of sizes $n_1, \dots, n_C$,

$$\mathrm{FUP}(E) = \frac{\sum_{c=1}^C n_c(n_c - 1)}{r(r-1)},$$

which for $r \ge 2$ is the fraction of the pairs of programs that $E$ leaves undistinguished; it
is computed here as $\sum_\rho (n(\rho) - 1)/(r(r-1))$, where $n(\rho)$ is the size of the block
of the program $\rho$. For $r \le 1$ the quotient is read as $0$; this convention is introduced
here.

Source: as defined on the repository page [Greedy partition-entropy selection of informative
experiments](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/identifiability-and-inference/experiment-design-for-distinguishing-regulatory-programs/greedy-partition-entropy-selection-of-informative-experiments.md),
which credits [E. Szczurek, I. Gat-Viks, J. Tiuryn and M. Vingron, *Elucidating regulatory
mechanisms downstream of a signaling pathway using informative experiments* (The FUP
score)][szczurek2009elucidating] (not read; unverified). -/
noncomputable def fup (E : List X) : ℝ :=
  (∑ ρ, ((blockSize (D.listPartition E) ρ : ℝ) - 1)) /
    ((Fintype.card R : ℝ) * ((Fintype.card R : ℝ) - 1))

/-- **Greedy selection of experiments by entropy gain.** For a design with finitely many programs
and a finite set $C$ of candidate experiments, a list $e_1, \dots, e_n$ of candidates is a greedy
run when, for each $k < n$, the partition $S(e_1, \dots, e_k)$ still differs from the partition
$S(C)$ induced by all candidates and $e_{k+1}$ maximizes the entropy gain
$H(e_1, \dots, e_k, e) - H(e_1, \dots, e_k)$ over the candidates $e$, and when
$S(e_1, \dots, e_n) = S(C)$: the run stops, before adding another candidate, once the partition of
all candidates is reached.

Source: as defined on the repository page [Greedy partition-entropy selection of informative
experiments](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/identifiability-and-inference/experiment-design-for-distinguishing-regulatory-programs/greedy-partition-entropy-selection-of-informative-experiments.md),
which credits [E. Szczurek, I. Gat-Viks, J. Tiuryn and M. Vingron, *Elucidating regulatory
mechanisms downstream of a signaling pathway using informative experiments* (The MEED
algorithm)][szczurek2009elucidating] (not read; unverified). -/
def IsGreedyRun (C : Finset X) (L : List X) : Prop :=
  (∀ e ∈ L, e ∈ C) ∧ D.listPartition L = D.listPartition C.toList ∧
    ∀ k < L.length, D.listPartition (L.take k) ≠ D.listPartition C.toList ∧
      ∀ e ∈ C, D.entropy (L.take k ++ [e]) ≤ D.entropy (L.take (k + 1))

-- Unfolds the unexposed definition, for computations in the tests.
theorem isGreedyRun_iff {C : Finset X} {L : List X} :
    D.IsGreedyRun C L ↔ (∀ e ∈ L, e ∈ C) ∧ D.listPartition L = D.listPartition C.toList ∧
      ∀ k < L.length, D.listPartition (L.take k) ≠ D.listPartition C.toList ∧
        ∀ e ∈ C, D.entropy (L.take k ++ [e]) ≤ D.entropy (L.take (k + 1)) := by
  rw [Design.IsGreedyRun]

end Design

end Domains.Biology.SystemsBiology.InformativeExperiments
