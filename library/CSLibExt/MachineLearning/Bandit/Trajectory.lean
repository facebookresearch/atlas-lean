/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.CanonicalModel
public import Mathlib.Probability.Process.Stopping
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Infinite histories of a stochastic bandit

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
Theorem 3.3 (authors' online edition, p. 48) and Exercise 15.7 (authors' online edition, p. 205).
DOI: 10.1017/9781108571401; [author PDF](https://tor-lattimore.com/downloads/book/book.pdf).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal

namespace Cslib.MachineLearning.Bandit

variable {k : ℕ}

/-- **Bandit trajectory.** An infinite sequence of observed pairs of an arm and a real reward,
with arms indexed from zero and coordinate $j$ recording the observation in round $j+1$.
This space represents the sequence of arm and reward observations, not the policy’s private coins.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
Exercise 15.7 (authors' online edition, p. 205).
DOI: 10.1017/9781108571401; [author PDF](https://tor-lattimore.com/downloads/book/book.pdf). -/
abbrev Trajectory (k : ℕ) := ℕ → Fin k × ℝ

/-- The first $n$ observations of an infinite bandit trajectory, in chronological order. This
projection represents the observed $n$-round history, with empty history at $n=0$.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
Theorem 3.3 (authors' online edition, p. 48) and Exercise 15.7 (authors' online edition, p. 205).
DOI: 10.1017/9781108571401; [author PDF](https://tor-lattimore.com/downloads/book/book.pdf). -/
def Trajectory.prefix (n : ℕ) (ω : Trajectory k) : History k n := fun j ↦ ω j

/-- **Measurability of the observed prefix.** For any number of arms and rounds, the map from
infinite sequences of arm–reward pairs to their finite observed history is product-measurable.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
Theorem 3.3 (authors' online edition, p. 48) and Exercise 15.7 (authors' online edition, p. 205).
DOI: 10.1017/9781108571401; [author PDF](https://tor-lattimore.com/downloads/book/book.pdf). -/
@[fun_prop] theorem Trajectory.measurable_prefix (n : ℕ) :
    Measurable (Trajectory.prefix (k := k) n) :=
  measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _

/-- **Bandit observation filtration.** At time $n$, the observable events are the measurable
preimages under restriction to the first $n$ arm–reward pairs. Time zero precedes all pulls.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
Exercise 15.7 (authors' online edition, p. 205).
DOI: 10.1017/9781108571401; [author PDF](https://tor-lattimore.com/downloads/book/book.pdf). -/
def observationFiltration (k : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Trajectory k)) where
  seq n := MeasurableSpace.comap (Trajectory.prefix n) inferInstance
  mono' := by
    intro m n h s hs
    obtain ⟨u, hu, rfl⟩ := hs
    exact ⟨Fin.take m h ⁻¹' u, History.measurable_take m h hu, rfl⟩
  le' n := (Trajectory.measurable_prefix n).comap_le

private def blockMap (n : ℕ) (h : History k (n + 1)) (j : Finset.Iic n) : Fin k × ℝ :=
  h ⟨j, Nat.lt_succ_of_le (Finset.mem_Iic.1 j.2)⟩

private theorem measurable_blockMap (n : ℕ) : Measurable (blockMap (k := k) n) :=
  measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _

variable (ν : StochasticBandit k) (π : Policy k)

private noncomputable def blockLaw (n : ℕ) := (canonicalLaw ν π (n + 1)).map (blockMap n)

private instance blockLawProb (n : ℕ) : IsProbabilityMeasure (blockLaw ν π n) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_blockMap n).aemeasurable).2 inferInstance

private theorem projectiveBlocks :
    IsProjectiveMeasureFamily (α := fun _ : ℕ ↦ Fin k × ℝ)
      (inducedFamily (X := fun _ ↦ Fin k × ℝ) (blockLaw ν π)) := by
  apply isProjectiveMeasureFamily_inducedFamily
  intro a b hab
  unfold blockLaw
  rw [Measure.map_map (measurable_frestrictLe₂ (X := fun _ : ℕ ↦ Fin k × ℝ) hab)
      (measurable_blockMap b),
    ← map_take_canonicalLaw ν π (Nat.succ_le_succ hab),
    Measure.map_map (measurable_blockMap a) (History.measurable_take _ _)]
  rfl

/-- **Existence of the infinite observation law.** For every stochastic bandit and sampling
policy there is a measure on infinite arm–reward sequences whose restriction to the first
$n$ rounds has the canonical $n$-round law for every natural number $n$, including zero.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
Theorem 3.3 (authors' online edition, p. 48) and Exercise 15.7 (authors' online edition, p. 205).
DOI: 10.1017/9781108571401; [author PDF](https://tor-lattimore.com/downloads/book/book.pdf). -/
theorem exists_trajectoryLaw : ∃ μ : Measure (Trajectory k),
    ∀ n, μ.map (Trajectory.prefix n) = canonicalLaw ν π n := by
  let fin (i : Finset ℕ) : IsFiniteMeasure (inducedFamily (X := fun _ ↦ Fin k × ℝ)
      (blockLaw ν π) i) := by unfold inducedFamily; infer_instance
  let μ := projectiveLimit (α := fun _ : ℕ ↦ Fin k × ℝ) _ (projectiveBlocks ν π)
  refine ⟨μ, fun n ↦ ?_⟩
  let f (x : Finset.Iic n → Fin k × ℝ) : History k n :=
    fun j ↦ x ⟨j, Finset.mem_Iic.2 j.isLt.le⟩
  have hf : Measurable f := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
  have hb := isProjectiveLimit_projectiveLimit (α := fun _ : ℕ ↦ Fin k × ℝ)
    (projectiveBlocks ν π) (Finset.Iic n)
  change μ.map (frestrictLe n) = _ at hb
  rw [inducedFamily_Iic] at hb
  change μ.map (f ∘ frestrictLe n) = _
  rw [← Measure.map_map hf (measurable_frestrictLe (X := fun _ : ℕ ↦ Fin k × ℝ) n), hb, blockLaw,
    Measure.map_map hf (measurable_blockMap n)]
  exact map_take_canonicalLaw ν π n.le_succ

/-- **Infinite bandit observation law.** For a stochastic bandit with $k$ arms and a policy
that selects an arm from a probability kernel on the observed past, this is the probability
law of the infinite sequence of selected arms and rewards. Its finite marginals characterize
this law: for every natural number $n$, the first $n$ observations have the canonical $n$-round law.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
Theorem 3.3 (authors' online edition, p. 48) and Exercise 15.7 (authors' online edition, p. 205).
DOI: 10.1017/9781108571401; [author PDF](https://tor-lattimore.com/downloads/book/book.pdf). -/
noncomputable def trajectoryLaw : Measure (Trajectory k) :=
  (exists_trajectoryLaw ν π).choose

/-- **Normalization of the observation law.** For a stochastic bandit and a policy, the
infinite trajectory law gives mass one to the space of all arm–reward sequences.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
Theorem 3.3 (authors' online edition, p. 48) and Exercise 15.7 (authors' online edition, p. 205).
DOI: 10.1017/9781108571401; [author PDF](https://tor-lattimore.com/downloads/book/book.pdf). -/
instance instIsProbabilityMeasureTrajectoryLaw : IsProbabilityMeasure (trajectoryLaw ν π) := by
  apply (Measure.isProbabilityMeasure_map_iff (Trajectory.measurable_prefix 0).aemeasurable).1
  change IsProbabilityMeasure ((exists_trajectoryLaw ν π).choose.map (Trajectory.prefix 0))
  rw [(exists_trajectoryLaw ν π).choose_spec 0]; infer_instance

/-- **Finite marginals of the bandit trajectory.** For each natural number $n$, restricting the
infinite sequence to its first $n$ rounds has the canonical $n$-round law of the same bandit
and the same policy. This includes the empty observation at $n=0$.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
Theorem 3.3 (authors' online edition, p. 48) and Exercise 15.7 (authors' online edition, p. 205).
DOI: 10.1017/9781108571401; [author PDF](https://tor-lattimore.com/downloads/book/book.pdf). -/
theorem map_prefix_trajectoryLaw (n : ℕ) :
    (trajectoryLaw ν π).map (Trajectory.prefix n) = canonicalLaw ν π n := by
  exact (exists_trajectoryLaw ν π).choose_spec n

/-- **Uniqueness of the infinite observation law.** Fix a stochastic bandit and a sampling policy.
A probability measure on the infinite sequence of arm–reward pairs is their trajectory law
if its first $n$ observations have their canonical $n$-round law for every natural number $n$.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
Theorem 3.3 (authors' online edition, p. 48) constructs joint laws by kernels; it does not state
this uniqueness separately.
DOI: 10.1017/9781108571401; [author PDF](https://tor-lattimore.com/downloads/book/book.pdf). -/
theorem trajectoryLaw_unique (P : Measure (Trajectory k)) [IsProbabilityMeasure P]
    (hp : ∀ n, P.map (Trajectory.prefix n) = canonicalLaw ν π n) : P = trajectoryLaw ν π := by
  let Q := trajectoryLaw ν π
  have h (n : ℕ) : P.map (Trajectory.prefix n) = Q.map (Trajectory.prefix n) :=
    (hp n).trans (map_prefix_trajectoryLaw ν π n).symm
  let F (I : Finset ℕ) := P.map (I.restrict (π := fun _ : ℕ ↦ Fin k × ℝ))
  have hf : IsProjectiveLimit (α := fun _ : ℕ ↦ Fin k × ℝ) P F := fun _ ↦ rfl
  apply hf.unique
  intro I
  let n := I.sup id + 1
  let take (v : History k n) (i : I) := v ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2)⟩
  have mt : Measurable take := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
  change Q.map (take ∘ Trajectory.prefix n) = P.map (take ∘ Trajectory.prefix n)
  rw [← Measure.map_map mt (Trajectory.measurable_prefix n),
    ← Measure.map_map mt (Trajectory.measurable_prefix n), h]

end Cslib.MachineLearning.Bandit
