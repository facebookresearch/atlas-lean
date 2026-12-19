/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.Propositional.CNF.SmallRestrictionSwitching

namespace Cslib.Logic.LegacyPL.ResK

open StatMech.OSSS (DecisionTree)
open StatMech.OSSS.DecisionTree

/-! ### Restriction of a DNF -/

-- `(x₀ ∧ x₁) ∨ (¬x₀ ∧ x₂)` under `x₀ ↦ 1`: the second term is falsified and deleted, and the
-- satisfied literal `x₀` is deleted from the first, leaving `x₁`.
private def ρ₀ : ℕ → Option Bool := fun x => if x = 0 then some true else none

example : DNF.restrict ρ₀ {{(0, true), (1, true)}, {(0, false), (2, true)}} = {{(1, true)}} := by
  decide

-- Under `x₀ ↦ 1, x₁ ↦ 1` the first term is satisfied, so the restriction is the constant `1`.
private def ρ₁ : ℕ → Option Bool := fun x => if x ≤ 1 then some true else none

example : DNF.restrict ρ₁ {{(0, true), (1, true)}, {(0, false), (2, true)}} = {∅} := by
  decide

-- Under `x₀ ↦ 0` both terms of `x₀ ∨ (x₀ ∧ x₁)` are falsified, so the restriction is `0`.
private def ρ₂ : ℕ → Option Bool := fun x => if x = 0 then some false else none

example : DNF.restrict ρ₂ {{(0, true)}, {(0, true), (1, true)}} = ∅ := by
  decide

/-! ### Variables and consistent terms -/

example : DNF.vars {{(0, true), (2, false)}, {(1, true)}} = {0, 1, 2} := by
  decide

example : DNF.TermsConsistent {{(0, true), (1, false)}, {(0, false)}} := by
  decide

example : ¬ DNF.TermsConsistent {{(0, true), (0, false)}} := by
  decide

/-! ### Covering number -/

-- The source's example: the 3-DNF `xyz ∨ ¬x ∨ yw` has covering number two
-- (`x, y, z, w` are the variables `0, 1, 2, 3`).
private def xyzw : DNF := {{(0, true), (1, true), (2, true)}, {(0, false)}, {(1, true), (3, true)}}

example : xyzw.coveringNumber = 2 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨{0, 1}, by decide, rfl⟩
  · refine le_csInf ⟨2, {0, 1}, by decide, rfl⟩ ?_
    rintro m ⟨S, hS, rfl⟩
    obtain ⟨l, hl, hl0⟩ := hS {(0, false)} (by decide)
    obtain ⟨l', hl', hl'S⟩ := hS {(1, true), (3, true)} (by decide)
    rw [Finset.mem_singleton] at hl
    subst hl
    have hne : l'.1 ≠ 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl'
      rcases hl' with rfl | rfl <;> decide
    calc 2 = ({0, l'.1} : Finset ℕ).card := (Finset.card_pair hne.symm).symm
      _ ≤ S.card := Finset.card_le_card (by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hl0
          · exact hl'S)

-- A DNF containing the empty term has no cover, so its covering number is `0`.
example : DNF.coveringNumber {∅, {(0, true)}} = 0 := by
  have h : {m | ∃ S : Finset ℕ, DNF.IsCover S {∅, {(0, true)}} ∧ S.card = m} = ∅ := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro S hS
    obtain ⟨l, hl, -⟩ := hS ∅ (by simp)
    simp at hl
  simp [DNF.coveringNumber, h]

/-! ### Strong representation and representation height -/

-- `x₀ ∨ x₁` is strongly represented by the tree that queries `x₀` and then `x₁`, and by no
-- tree of height at most one, so its representation height is two.
private def x0x1 : DNF := {{(0, true)}, {(1, true)}}

private def queryBoth : DecisionTree ℕ := .node 0 (.leaf true) (.node 1 (.leaf true) (.leaf false))

private theorem stronglyRepresents_queryBoth : StronglyRepresents queryBoth x0x1 := by
  constructor
  · intro π hπ t ht
    simp [queryBoth, branches] at hπ
    subst hπ
    simp only [x0x1, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> exact ⟨_, Finset.mem_singleton_self _, by simp [Function.update]⟩
  · intro π hπ
    simp [queryBoth, branches] at hπ
    rcases hπ with rfl | rfl
    all_goals
      first
      | (refine ⟨{(0, true)}, by simp [x0x1], ?_⟩; simp [Term.SatisfiedBy, Function.update]; done)
      | (refine ⟨{(1, true)}, by simp [x0x1], ?_⟩; simp [Term.SatisfiedBy, Function.update])

private theorem not_stronglyRepresents_of_depth_le_one (T : DecisionTree ℕ)
    (hT : T.depth ≤ 1) : ¬ StronglyRepresents T x0x1 := by
  rintro ⟨h0, h1⟩
  rcases T with b | ⟨e, t, f⟩
  · cases b
    · obtain ⟨l, hl, h⟩ := h0 (fun _ => none) (by simp [branches]) {(0, true)} (by simp [x0x1])
      simp at h
    · obtain ⟨t, ht, h⟩ := h1 (fun _ => none) (by simp [branches])
      simp only [x0x1, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> simp [Term.SatisfiedBy] at h
  · rcases t with a | ⟨_, _, _⟩
    · rcases f with b | ⟨_, _, _⟩
      · -- The path `e ↦ 0` sets one variable to `0`: it falsifies at most one of the two
        -- positive literals and satisfies neither.
        have hπ : Function.update (fun _ => none) e (some false) ∈
            (DecisionTree.node e (.leaf a) (.leaf b) : DecisionTree ℕ).branches b := by
          simp [branches]
        cases b
        · obtain ⟨l, hl, h⟩ := h0 _ hπ {(0, true)} (by simp [x0x1])
          obtain ⟨l', hl', h'⟩ := h0 _ hπ {(1, true)} (by simp [x0x1])
          simp only [Finset.mem_singleton] at hl hl'
          subst hl hl'
          simp only [Function.update_apply] at h h'
          split_ifs at h h'
          omega
        · obtain ⟨t, ht, h⟩ := h1 _ hπ
          simp only [x0x1, Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl <;>
            · have := h _ (Finset.mem_singleton_self _)
              simp only [Function.update_apply] at this
              split_ifs at this
              simp_all
      · simp [depth] at hT
    · simp [depth] at hT

example : x0x1.representationHeight = 2 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨queryBoth, stronglyRepresents_queryBoth, rfl⟩
  · refine le_csInf ⟨2, queryBoth, stronglyRepresents_queryBoth, rfl⟩ ?_
    rintro m ⟨T, hT, rfl⟩
    by_contra hlt
    exact not_stronglyRepresents_of_depth_le_one T (by omega) hT

-- The constants: the leaf `1` strongly represents `1 = {∅}` and the leaf `0` represents `0 = ∅`.
example : DNF.representationHeight {∅} = 0 := by
  refine Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨.leaf true, ⟨?_, ?_⟩, rfl⟩)
  · simp [branches]
  · intro π _
    exact ⟨∅, Finset.mem_singleton_self _, by simp [Term.SatisfiedBy]⟩

example : DNF.representationHeight ∅ = 0 := by
  refine Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨.leaf false, ⟨?_, ?_⟩, rfl⟩)
  · simp
  · simp [branches]

/-! ### The distribution `𝒟_p` -/

-- Under `𝒟_p` on one variable, `x₀` is unset with probability `1 - p`.
example (p : unitInterval) :
    (randomRestriction 1 p).toOuterMeasure {ρ | ρ 0 = none} = ENNReal.ofReal (1 - p) := by
  rw [randomRestriction, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_fintype]
  have hx : ∀ σ : Fin 1 → Option Bool,
      (Function.extend Fin.val σ fun _ => none) 0 = σ 0 :=
    fun σ => Fin.val_injective.extend_apply σ _ (0 : Fin 1)
  simp only [Set.preimage, Set.mem_ofPred_eq, hx, Fin.prod_univ_one]
  rw [← (Equiv.funUnique (Fin 1) (Option Bool)).symm.sum_comp]
  simp [Set.indicator, randomRestrictionWeight]

-- `𝒟_p` on `n` variables never sets the variable `n`.
example (n : ℕ) (p : unitInterval) :
    (randomRestriction n p).toOuterMeasure {ρ | ρ n ≠ none} = 0 := by
  rw [randomRestriction, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_eq_zero_iff]
  rw [Set.disjoint_left]
  intro σ _ hσ
  apply hσ
  exact Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => by have := i.isLt; omega

end Cslib.Logic.LegacyPL.ResK
