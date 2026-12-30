/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Decidability.WellBehavedTransitionSystems

@[expose] public section

/-!
# Tests for well behaved transition systems
-/

set_option autoImplicit false

open Cslib Cslib.Decidability

namespace CSLibExtTest.Computability.Decidability.WellBehavedTransitionSystems

/-- Every well-structured transition system is well behaved. -/
example {S : Type*} [Preorder S] (A : WSTS S) : IsWBTS A.step :=
  ⟨A.compat, fun _ hs ↦ hs.finite_of_wellQuasiOrdered A.wqo⟩

/-- The integers with `x → x - 1` are well behaved, although their order is not a
well-quasi-order. -/
example : IsWBTS (fun x y : ℤ ↦ y = x - 1) ∧ ¬WellQuasiOrderedLE ℤ := by
  refine ⟨⟨fun {s t s'} hst h ↦ ⟨t - 1, .single rfl, by omega⟩,
    fun _ hs ↦ hs.subsingleton.finite⟩, fun h ↦ ?_⟩
  obtain ⟨m, n, hmn, hle⟩ := h.wqo fun n : ℕ ↦ -(n : ℤ)
  simp only [neg_le_neg_iff, Nat.cast_le] at hle
  omega

/-- An infinite antichain: subsets of `ℕ` under inclusion are not well behaved, even with no
transitions. -/
example : ¬IsWBTS (fun _ _ : Set ℕ ↦ False) := by
  intro h
  refine Set.infinite_range_of_injective (Set.singleton_injective (α := ℕ))
    (h.finite_of_isAntichain _ ?_)
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne hle
  exact hne (congrArg _ (Set.singleton_subset_singleton.mp hle))

/-- Resetting to `0` is strongly but not strictly monotone. -/
example : WSTS.StronglyCompatible (fun _ y : ℕ ↦ y = 0) ∧
    ¬WSTS.StrictlyStronglyCompatible (fun _ y : ℕ ↦ y = 0) := by
  refine ⟨fun {_ _ _} _ h ↦ ⟨0, rfl, h.le⟩, fun h ↦ ?_⟩
  obtain ⟨t', rfl, hlt⟩ := h.2 Nat.zero_lt_one rfl
  exact lt_irrefl _ hlt

/-- In a post-effective class of finitely branching systems, the machine that counts successors
never answers `0` on a valid pair. -/
example (C : OrderedTransitionSystemClass) (h : C.IsPostEffective)
    (hfin : ∀ i, WSTS.FinitelyBranching (C.step i)) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ (i c : ℕ) (x : C.states i), C.IsCode c x →
      f (Encodable.encode (i, c)) = {y | C.step i x y}.ncard + 1 := by
  obtain ⟨f, ⟨hf⟩, hpost⟩ := h.post
  refine ⟨f, MetaMathlibExt.TM2Recursive.computable_of_tm2Computable hf, fun i c x hx ↦ ?_⟩
  have := hpost i c x hx
  rw [← (hfin i x).cast_ncard_eq] at this
  cases hn : f (Encodable.encode (i, c)) with
  | zero =>
    rw [hn] at this
    exact absurd this (ENat.natCast_ne_top _)
  | succ n =>
    rw [hn] at this
    exact congrArg (· + 1) (Nat.cast_injective this).symm

/-- The number `c` codes a state of the `i`-th system exactly when `(i, c)` is a valid pair, so
some state of each system has a code. -/
example (C : OrderedTransitionSystemClass) (i : ℕ) (x : C.states i) : ∃ c, C.IsCode c x := by
  obtain ⟨⟨c, hc⟩, h⟩ : (x : C.Ambient) ∈ Set.range C.decode :=
    C.range_decode ▸ Set.mem_iUnion_of_mem i x.2
  exact ⟨c, hc, h⟩

/-- Some post-effective class of well behaved transition systems has an undecidable termination
problem. -/
example : ∃ C : OrderedTransitionSystemClass, C.IsPostEffective ∧ (∀ i, IsWBTS (C.step i)) ∧
    ¬TM2Decidable C.TerminationProblem := by
  obtain ⟨C, hC, h, hT, -⟩ := exists_isPostEffective_not_tm2Decidable_termination_boundedness
  exact ⟨C, hC, fun i ↦ (h i).1, hT⟩

end CSLibExtTest.Computability.Decidability.WellBehavedTransitionSystems
