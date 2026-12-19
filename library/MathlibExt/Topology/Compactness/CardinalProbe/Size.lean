/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactness.CardinalProbe.Geometry
import Mathlib.Tactic

/-!
# Character and countable observations at the added point
-/

public noncomputable section
open Set Function Filter Topology TopologicalSpace Cardinal
open scoped Cardinal
namespace Topology.CardinalProbe

universe u v w

variable {I : Type u}
attribute [local instance] tailTopology

lemma first_countable_iff (Z : Type*) [TopologicalSpace Z] :
    LocalSize (ℵ₀ : Cardinal.{0}) Z ↔ FirstCountableTopology Z := by
  constructor
  · intro h; constructor; intro z; obtain ⟨J, sm, B, b⟩ := h z
    have := mk_le_aleph0_iff.mp sm; exact b.isCountablyGenerated
  · intro h z; obtain ⟨B, hB⟩ := (𝓝 z).exists_antitone_basis
    exact ⟨ℕ, mk_nat.le, B, hB.toHasBasis⟩

/-- **The finite-tag probe has precisely the character of its infinite index set.**
Here $P_I$ is the set of finite subsets of $I$ together with one extra point $\infty$; every
finite subset is an isolated point, and the neighborhoods of $\infty$ are exactly the sets
that contain $\infty$ and, for some finite $F\subseteq I$, every finite $G\supseteq F$.
For infinite $I$ and an infinite cardinal $\kappa$ (in the universe of $I$), every point of
$P_I$ has a neighborhood basis indexed by a set of cardinality at most $\kappa$ if and only if
$|I|\le\kappa$.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, 20.18–20.19, printed p. 109, for context on closed projections with a compact factor.
The cardinal test here is derived. -/
theorem size_iff [Infinite I] (κ : Cardinal.{u}) (inf : ℵ₀ ≤ κ) :
    LocalSize κ (Option (Finset I)) ↔ #I ≤ κ := by
  classical
  constructor
  · intro h; obtain ⟨J, size, B, b⟩ := h none
    have base (j : J) : ∃ F : Finset I, tail F ⊆ B j := by
      obtain ⟨F, _, sub⟩ := at_limit.mem_iff.mp (b.mem_of_mem (i := j) trivial); exact ⟨F, sub⟩
    choose F sub using base
    have all : ⋃ j, (F j : Set I) = Set.univ := by
      apply eq_univ_of_forall; intro i; obtain ⟨j, _, sm⟩ := b.mem_iff.mp (tail_at {i})
      have hit := sm (sub j (show some (F j) ∈ tail (F j) by simp [tail]))
      exact mem_iUnion.mpr ⟨j, Finset.singleton_subset_iff.mp (hit _ rfl)⟩
    have bound := mk_iUnion_le (fun j => (F j : Set I)); rw [all, mk_univ] at bound
    refine bound.trans ((mul_le_mul' size ?_).trans_eq (Cardinal.mul_eq_self inf))
    exact ciSup_le' fun j => (finset_card_lt_aleph0 (F j)).le.trans inf
  · intro le p; obtain ⟨J, sm, B, h⟩ := local_size (I := I) p; exact ⟨J, sm.trans le, B, h⟩

lemma countable_test (X : Type*) [TopologicalSpace X] :
    IsClosedMap (Prod.snd : X × Option (Finset ℕ) → _) ↔ CountablyCompactSpace X := by
  rw [projection_iff, mk_nat, countable_level, isCountablyCompact_univ_iff]

lemma uncountable_sequence [Uncountable I] {u : ℕ → Option (Finset I)} :
    Tendsto u atTop (𝓝 none) ↔ ∀ᶠ n in atTop, u n = none := by
  classical
  constructor
  · intro h; let F (n : ℕ) := (u n).getD ∅
    have cnt := countable_iUnion fun n => (F n).countable_toSet
    obtain ⟨i, hi⟩ : ∃ i : I, i ∉ ⋃ n, (F n : Set I) := by
      by_contra! all; exact not_countable_univ ((eq_univ_of_forall all) ▸ cnt)
    filter_upwards [h (tail_at {i})] with n hn
    cases eq : u n with
    | none => rfl
    | some t => exfalso; apply hi; apply mem_iUnion.mpr; use n
                simpa [F, eq] using Finset.singleton_subset_iff.mp (hn t eq)
  · intro ev; exact tendsto_const_nhds.congr' (ev.mono fun _ e => e.symm)

end Topology.CardinalProbe
