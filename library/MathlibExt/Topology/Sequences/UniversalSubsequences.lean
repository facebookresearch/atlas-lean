/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Basic
import Mathlib.Data.Rat.Denumerable
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Sequences with every point as a subsequential limit

Dense range alone does not suffice in a space with isolated points. Repeating each point
of a dense sequence arbitrarily far out gives dense tails instead. On the real line, one
may even enumerate the rationals without repetition.
-/

public section

open Set Filter Topology TopologicalSpace

namespace TopologicalSpace

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]

/-- **Dense tails and universal subsequential limits.** Let $X$ be a first-countable
topological space and $(u_n)_{n\ge0}$ a sequence in $X$. The set $\{u_k:k\ge N\}$ is dense
in $X$ for every $N\ge0$ if and only if, for each $a\in X$, there is a strictly increasing
map $i:\mathbb N\to\mathbb N$ with $u_{i(k)}\to a$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.1, Exercise 2.1.17, p. 60, https://www.jirka.org/ra/. The exercise asks for a sequence with
this subsequence property on the real line. The first-countable characterization by dense tails
is derived here. -/
theorem dense_tails_iff_all_subsequential_limits (u : ℕ → X) :
    (∀ N : ℕ, Dense (u '' Ici N)) ↔
      ∀ a : X, ∃ i : ℕ → ℕ, StrictMono i ∧ Tendsto (u ∘ i) atTop (𝓝 a) := by
  constructor
  · intro h a
    have hc : MapClusterPt a atTop u := mapClusterPt_atTop_iff_forall_mem_closure.mpr
      fun N ↦ h N a
    exact hc.tendsto_subseq
  · intro h N a
    obtain ⟨i, hi, ha⟩ := h a
    exact mapClusterPt_atTop_iff_forall_mem_closure.mp
      (MapClusterPt.of_comp hi.tendsto_atTop ha.mapClusterPt) N

/-- **Separability characterized by one sequence of universal subsequential limits.** For a
nonempty first-countable space $X$, the existence of a countable dense subset of $X$ is
equivalent to the existence of a sequence $(u_n)_{n\ge0}$ in $X$ such that, for every
$a\in X$, some subsequence with strictly increasing indices converges to $a$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.1, Exercise 2.1.17, p. 60, https://www.jirka.org/ra/. Existence for $X=\mathbb R$ is the
exercise. The equivalence for nonempty first-countable spaces is derived here. -/
theorem separableSpace_iff_exists_universal_subsequences [Nonempty X] :
    SeparableSpace X ↔ ∃ u : ℕ → X, ∀ a : X,
      ∃ i : ℕ → ℕ, StrictMono i ∧ Tendsto (u ∘ i) atTop (𝓝 a) := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := exists_dense_seq X
    let u : ℕ → X := fun n ↦ d (Nat.unpair n).1
    refine ⟨u, (dense_tails_iff_all_subsequential_limits u).mp fun N ↦ hd.mono ?_⟩
    rintro _ ⟨k, rfl⟩
    exact ⟨Nat.pair k N, Nat.right_le_pair k N, by simp [u]⟩
  · rintro ⟨u, hu⟩
    have htail := (dense_tails_iff_all_subsequential_limits u).mpr hu 0
    exact ⟨⟨range u, countable_range u, htail.mono (image_subset_range _ _)⟩⟩

/-- **An enumeration of the rationals with every real as a subsequential limit.** There
is a bijection $q:\mathbb N\to\mathbb Q$ such that for each real $a$ there is a strictly
increasing $i:\mathbb N\to\mathbb N$ for which the real sequence $q(i(k))$ tends to $a$.
Here the rational terms are viewed in $\mathbb R$ by the usual embedding.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.1, Exercise 2.1.17, p. 60, https://www.jirka.org/ra/. The exercise asks for a real sequence.
The choice of a bijective enumeration of the rationals is derived here. -/
theorem exists_rat_enumeration_universal_subsequences :
    ∃ q : ℕ → ℚ, Function.Bijective q ∧ ∀ a : ℝ, ∃ i : ℕ → ℕ, StrictMono i ∧
      Tendsto (fun k ↦ (q (i k) : ℝ)) atTop (𝓝 a) := by
  let q := (Denumerable.eqv ℚ).symm
  let u : ℕ → ℝ := fun k ↦ (q k : ℝ)
  have hd : Dense (range u) := Rat.denseRange_cast.mono (by
    rintro _ ⟨r, rfl⟩
    obtain ⟨k, hk⟩ := q.surjective r
    exact ⟨k, by simp [u, hk]⟩)
  refine ⟨q, q.bijective, (dense_tails_iff_all_subsequential_limits u).mp fun N ↦ ?_⟩
  apply (hd.sdiff_finite ((finite_Iio N).image u)).mono
  rintro _ ⟨⟨k, rfl⟩, hk⟩
  refine ⟨k, ?_, rfl⟩
  change N ≤ k
  by_contra! h
  exact hk ⟨k, h, rfl⟩

end TopologicalSpace
