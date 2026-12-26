/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Alternation on bounded tuple cochains
-/

open scoped BoundedContinuousFunction

namespace BoundedTupleCochain

/-- For a nonempty set $X$ and a real Banach space $E$, let $B^n$ be the bounded functions
$X^{n+1} \to E'$, with the supremum norm induced by the dual norm on the continuous dual $E'$.
The discrete topology on tuples imposes no continuity restriction. Nonemptiness of $X$ and
completeness of $E$ specify the setting but are not needed to define the operators.

In every degree $n \ge 0$, the coboundary $d^n$ sums the pullbacks along deletion of coordinate
$i$ with weights $(-1)^i$ for $0 \le i \le n+1$. Write $P_\sigma f(x) = f(x \circ \sigma)$ for
reindexing by a permutation of $\{0,\ldots,n\}$. The subspaces defined by
$P_\sigma f = \operatorname{sgn}(\sigma) f$ for all such permutations form a subcomplex.
The signed average $A^n = \frac{1}{(n+1)!}\sum_\sigma \operatorname{sgn}(\sigma) P_\sigma$
maps into the alternating subspace, fixes it pointwise, has operator norm at most one and
satisfies $d^n A^n = A^{n+1} d^n$.

Source: [R. Frigerio, *Bounded cohomology of discrete groups* (§1.1, p. 12 for the deletion
convention; §4.10, pp. 60–61, proof of Proposition 4.26 and the argument for Theorem 4.27
with the trivial group)][frigerio2016bounded]. -/
public theorem_wanted contractive_alternation (X : Type*) [_hX : Nonempty X]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [_hE : CompleteSpace E] :
    let B (n : ℕ) := WithDiscreteTopology (Fin (n + 1) → X) →ᵇ StrongDual ℝ E
    let pull (m n : ℕ) (u : Fin (m + 1) → Fin (n + 1)) : B m →L[ℝ] B n :=
      BoundedContinuousFunction.compContinuousCLM (StrongDual ℝ E) ℝ
        ⟨fun x ↦ WithTopology.toTopology ⊥ (x.ofTopology ∘ u), continuous_of_discreteTopology⟩
    let d (n : ℕ) : B n →L[ℝ] B (n + 1) :=
      ∑ i : Fin (n + 2), (-1 : ℝ) ^ i.val • pull n (n + 1) i.succAbove
    let sign (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) : ℝ := (Equiv.Perm.sign σ : ℤ)
    let alt (n : ℕ) : Submodule ℝ (B n) :=
      ⨅ σ : Equiv.Perm (Fin (n + 1)),
        (pull n n σ).toLinearMap.eqLocus (sign n σ • LinearMap.id)
    let A (n : ℕ) : B n →L[ℝ] B n :=
      (Nat.factorial (n + 1) : ℝ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin (n + 1)), sign n σ • pull n n σ
    ∀ n : ℕ, (∀ f ∈ alt n, d n f ∈ alt (n + 1)) ∧
      (∀ f : B n, A n f ∈ alt n) ∧ (∀ f ∈ alt n, A n f = f) ∧
      (A n).opNorm (E := B n) (F := B n) (σ₁₂ := RingHom.id ℝ) ≤ 1 ∧
      (d n).comp (A n) = (A (n + 1)).comp (d n)

end BoundedTupleCochain
