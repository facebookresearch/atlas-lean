/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.PermutationCompletion.Cycles
public import MathlibExt.Topology.Algebra.PermutationCompletion.InversePairs
import Mathlib.Tactic

/-!
# The missing successor and the failure of uniform inversion
-/

public noncomputable section
open Set Function Filter Topology UniformSpace
namespace Topology.PermutationCompletion

local notation "P" => Equiv.Perm ℕ
local notation "B" => ℕ → ℕ
attribute [local instance] PiNat.metricSpaceNatNat forward

/-- **The successor injection marks a missing point of the forward completion.**
For each $n$ let $c_n$ be the cycle $(0,1,\ldots,n)$, which sends $i$ to $i+1$ for $i<n$,
sends $n$ to $0$ and fixes every larger number. In the completion of the permutations of
$\mathbb N$ with the forward first-disagreement metric, the images of the $c_n$ converge to
the point that the isometry of the completion with the injections $\mathbb N\to\mathbb N$
(sending each permutation to its underlying function) maps to the successor map
$i\mapsto i+1$. This point is not the image of any permutation, and the permutations of
$\mathbb N$ with the forward metric do not form a complete metric space.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28′6x, 28.Wx–Xx, printed p. 155, for the map and inverse topologies on homeomorphism groups;
§27x, 27.19x, p. 150, for invariant metrization context. The result here is derived. -/
theorem successor_limit :
    Tendsto (fun n => (cycle n : Completion P)) atTop
      (𝓝 (forward_chart.symm ⟨Nat.succ,Nat.succ_injective⟩)) ∧
    (∀ p : P, forward_chart.symm ⟨Nat.succ,Nat.succ_injective⟩ ≠ (p : Completion P)) ∧
      ¬ CompleteSpace P := by
  let s : {f : B // Injective f} := ⟨Nat.succ,Nat.succ_injective⟩
  have limit : Tendsto (fun n => mark (cycle n)) atTop (𝓝 s) :=
    tendsto_subtype_rng.mpr to_succ
  have miss (p : P) : s ≠ mark p := by
    intro h; obtain ⟨i,hi⟩ := p.surjective 0
    have e := congrFun (congrArg Subtype.val h) i; change i+1 = p i at e; omega
  refine ⟨?_,?_,?_⟩
  · have h := (forward_chart.symm.continuous.tendsto s).comp limit
    simpa only [comp_def,inverse_read] using h
  · intro p e; apply miss p; rw [← chart_read]; exact forward_chart.symm_apply_eq.mp e
  · intro comp; obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete escaping_inverse.1
    have eq := tendsto_nhds_unique limit ((mark_isometry.continuous.tendsto p).comp hp)
    exact miss p eq

/-- **Inversion is continuous but not uniformly continuous for the forward permutation metric.**
In the metric that reads forward values, inversion of permutations is continuous at every
permutation. Inversion is not uniformly continuous.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28′6x, 28.Wx–Xx, printed p. 155, for the map and inverse topologies on homeomorphism groups;
§27x, 27.19x, p. 150, for invariant metrization context. The result here is derived. -/
theorem inversion_test :
    Continuous (fun p : P => p.symm) ∧ ¬ UniformContinuous (fun p : P => p.symm) :=
  ⟨inverse_cont,fun u => escaping_inverse.2.2 (u.comp_cauchySeq escaping_inverse.1)⟩

lemma two_not_forward :
    (letI := bilateral; inferInstanceAs (UniformSpace P)) ≠ (inferInstance : UniformSpace P) := by
  intro e; apply successor_limit.2.2
  exact Eq.mp (congrArg (fun u : UniformSpace P => @CompleteSpace P u) e) bilateral_complete.1

end Topology.PermutationCompletion
