/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.SHN.RoleHierarchy

/-!
# Tests for SHN role hierarchies and the sub-role relation

Checks degenerate signatures (empty concept and role types, empty and universal transitive role sets,
a countable signature with infinitely many transitive and non-transitive roles, and a role type
without decidable equality), degenerate hierarchies (empty hierarchy, self-inclusions, roles
absent from every axiom, finset order/duplicate independence), multi-step chains, cyclic
hierarchies, monotonicity, and the Section 5 grid role hierarchy of Horrocks, Sattler and Tobies
(arXiv:cs/0005013v1, Section 5, p. 17; Figure 5, p. 18).
-/

open Cslib.Logic.Modal.SHN

namespace SHNRoleHierarchyTest

-- Degenerate signature with empty concept and role name types.
private def emptySig : Signature.{0, 0} where
  ConceptName := Empty
  Role := Empty
  transitiveRoles := ∅

example (r : emptySig.Role) : emptySig.IsTransitive r := r.elim

example (ℛ : RoleHierarchy Empty) : ℛ = ∅ :=
  Finset.eq_empty_of_forall_notMem fun a => a.lhs.elim

-- Signature with no transitive roles and with all roles transitive.
private def noTransSig : Signature.{0, 0} where
  ConceptName := Bool
  Role := Bool
  transitiveRoles := ∅

private def allTransSig : Signature.{0, 0} where
  ConceptName := Bool
  Role := Bool
  transitiveRoles := Set.univ

example (r : Bool) : ¬ noTransSig.IsTransitive r := id
example (r : Bool) : allTransSig.IsTransitive r := trivial

-- Countable signature: concept names A_n, non-transitive P_n = inl n, transitive Q_n = inr n.
private def countableSig : Signature.{0, 0} where
  ConceptName := ℕ
  Role := ℕ ⊕ ℕ
  transitiveRoles := Set.range Sum.inr

example (n : ℕ) : ¬ countableSig.IsTransitive (Sum.inl n) := by
  rintro ⟨m, hm⟩
  cases hm

example (n : ℕ) : countableSig.IsTransitive (Sum.inr n) := ⟨n, rfl⟩

-- DecidableEq on RoleInclusion when Role has DecidableEq.
example : (⟨0, 1⟩ : RoleInclusion ℕ) ≠ ⟨1, 0⟩ := by decide
example : (⟨2, 3⟩ : RoleInclusion ℕ) = ⟨2, 3⟩ := by decide

-- Order and repetition do not affect a RoleHierarchy (it is a Finset, not a List).
example :
    ({⟨0, 1⟩, ⟨1, 2⟩} : RoleHierarchy ℕ) = {⟨1, 2⟩, ⟨0, 1⟩} := by
  ext a
  simp [or_comm]

example :
    ({⟨0, 1⟩, ⟨0, 1⟩} : RoleHierarchy ℕ) = {⟨0, 1⟩} := by
  ext a
  simp

-- Empty role hierarchy: the sub-role relation is equality.
example (r : ℕ) : (∅ : RoleHierarchy ℕ).SubRole r r :=
  RoleHierarchy.SubRole.refl ∅ r

example : ¬ (∅ : RoleHierarchy ℕ).SubRole (0 : ℕ) 1 := by
  rw [RoleHierarchy.subRole_empty_iff]
  decide

-- Role type without DecidableEq: Signature, RoleHierarchy, SubRole and SuperRole need none.
private def funcSig : Signature.{0, 0} where
  ConceptName := ℕ → ℕ
  Role := ℕ → ℕ
  transitiveRoles := {f | f 0 = 0}

example (f : funcSig.Role) : (∅ : RoleHierarchy funcSig.Role).SuperRole f f :=
  RoleHierarchy.SubRole.refl ∅ f

example (f g : funcSig.Role) (h : f ≠ g) : ¬ (∅ : RoleHierarchy funcSig.Role).SubRole f g := by
  rw [RoleHierarchy.subRole_empty_iff]
  exact h

-- Self-inclusion alone introduces no relation between distinct roles.
private def selfHier : RoleHierarchy ℕ := {⟨0, 0⟩}

example : selfHier.SubRole 0 0 := RoleHierarchy.SubRole.refl selfHier 0
example : selfHier.SubRole 5 5 := RoleHierarchy.SubRole.refl selfHier 5

example : ¬ selfHier.SubRole 0 1 := by
  intro h
  rcases (RoleHierarchy.subRole_iff_eq_or_exists_chain selfHier 0 1).mp h with
    heq | ⟨k, hk, chain, h0, hlast, hsteps⟩
  · exact Nat.zero_ne_one heq
  · have hall : ∀ m : ℕ, (hm : m ≤ k) → chain ⟨m, Nat.lt_succ_of_le hm⟩ = 0 := by
      intro m
      induction m with
      | zero =>
        intro _
        exact h0
      | succ m ih =>
        intro hm
        have hstep := hsteps ⟨m, Nat.lt_of_succ_le hm⟩
        simp only [selfHier, Finset.mem_singleton, RoleInclusion.ext_iff] at hstep
        exact hstep.2
    have h1 := hall k le_rfl
    have hfin : (⟨k, Nat.lt_succ_of_le le_rfl⟩ : Fin (k + 1)) = Fin.last k := rfl
    rw [hfin, hlast] at h1
    exact Nat.one_ne_zero h1

-- Multi-step chain 0 ⊑ 1 ⊑ 2 ⊑ 3: transitive reachability, asymmetry, and chain witness.
private def chainHier : RoleHierarchy ℕ := {⟨0, 1⟩, ⟨1, 2⟩, ⟨2, 3⟩}

example : chainHier.SubRole 0 3 :=
  (RoleHierarchy.SubRole.single (r := 0) (s := 1) (by simp [chainHier])).trans
    ((RoleHierarchy.SubRole.single (r := 1) (s := 2) (by simp [chainHier])).trans
      (RoleHierarchy.SubRole.single (r := 2) (s := 3) (by simp [chainHier])))

example : chainHier.SuperRole 3 0 :=
  (RoleHierarchy.SubRole.single (r := 0) (s := 1) (by simp [chainHier])).trans
    ((RoleHierarchy.SubRole.single (r := 1) (s := 2) (by simp [chainHier])).trans
      (RoleHierarchy.SubRole.single (r := 2) (s := 3) (by simp [chainHier])))

-- Every axiom in chainHier strictly increases the natural number, so no reverse sub-role holds.
private theorem chainHier_le {a b : ℕ} (h : chainHier.SubRole a b) : a ≤ b := by
  induction h with
  | refl => exact le_rfl
  | @tail x y _ hxy ih =>
    simp only [chainHier, Finset.mem_insert, Finset.mem_singleton, RoleInclusion.ext_iff] at hxy
    omega

example : ¬ chainHier.SubRole 3 0 := fun h => by
  have := chainHier_le h
  omega

example : ¬ chainHier.SubRole 1 0 := fun h => by
  have := chainHier_le h
  omega

-- Role absent from every axiom of chainHier is still a sub-role of itself, and of nothing else.
example : chainHier.SubRole 9 9 := RoleHierarchy.SubRole.refl chainHier 9

example : ¬ chainHier.SubRole 9 0 := fun h => by
  have := chainHier_le h
  omega

example : ¬ chainHier.SubRole 0 9 := by
  intro h
  rcases (RoleHierarchy.subRole_iff_eq_or_exists_chain chainHier 0 9).mp h with
    heq | ⟨k, hk, chain, h0, hlast, hsteps⟩
  · omega
  · have hlastStep := hsteps ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
    have hsucc : (⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin k).succ = Fin.last k := by
      ext
      simp [Fin.last]
      omega
    rw [hsucc, hlast] at hlastStep
    simp [chainHier] at hlastStep

-- Cyclic role hierarchy: distinct role names can be mutual sub-roles (preorder, not partial order).
private def cycleHier : RoleHierarchy ℕ := {⟨0, 1⟩, ⟨1, 0⟩}

example : cycleHier.SubRole 0 1 ∧ cycleHier.SubRole 1 0 :=
  ⟨RoleHierarchy.SubRole.single (by simp [cycleHier]),
   RoleHierarchy.SubRole.single (by simp [cycleHier])⟩

example : ¬ cycleHier.SubRole 0 2 := by
  intro h
  have hlt : ∀ {a b : ℕ}, cycleHier.SubRole a b → a < 2 → b < 2 := by
    intro a b hab
    induction hab with
    | refl => exact id
    | @tail x y _ hxy ih =>
      intro ha
      simp only [cycleHier, Finset.mem_insert, Finset.mem_singleton, RoleInclusion.ext_iff] at hxy
      omega
  have := hlt h (by decide)
  omega

-- Concrete witness: the grid role hierarchy of Horrocks, Sattler and Tobies (arXiv:cs/0005013v1),
-- Section 5, p. 17 and Figure 5, p. 18 (four grid roles X1, X2, Y1, Y2 and four transitive
-- super-roles S11, S21, S12, S22).
private inductive GridRole where
  | x1 | x2 | y1 | y2 | s11 | s21 | s12 | s22
  deriving DecidableEq

private def gridSig : Signature.{0, 0} where
  ConceptName := Fin 4
  Role := GridRole
  transitiveRoles := {.s11, .s21, .s12, .s22}

private def gridHier : RoleHierarchy GridRole :=
  { ⟨.x1, .s11⟩, ⟨.y1, .s11⟩,
    ⟨.x2, .s21⟩, ⟨.y1, .s21⟩,
    ⟨.x1, .s12⟩, ⟨.y2, .s12⟩,
    ⟨.x2, .s22⟩, ⟨.y2, .s22⟩ }

example : gridSig.IsTransitive .s11 ∧ gridSig.IsTransitive .s21 ∧
    gridSig.IsTransitive .s12 ∧ gridSig.IsTransitive .s22 := by
  refine ⟨Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
    Or.inr (Or.inr (Or.inr rfl))⟩

example : ¬ gridSig.IsTransitive .x1 ∧ ¬ gridSig.IsTransitive .x2 ∧
    ¬ gridSig.IsTransitive .y1 ∧ ¬ gridSig.IsTransitive .y2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rintro (h | h | h | h) <;> cases h)

example : gridHier.SuperRole .s11 .x1 ∧ gridHier.SuperRole .s11 .y1 ∧
    gridHier.SuperRole .s21 .x2 ∧ gridHier.SuperRole .s21 .y1 ∧
    gridHier.SuperRole .s12 .x1 ∧ gridHier.SuperRole .s12 .y2 ∧
    gridHier.SuperRole .s22 .x2 ∧ gridHier.SuperRole .s22 .y2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact RoleHierarchy.SubRole.single (by simp [gridHier])

example : ¬ gridHier.SuperRole .s11 .x2 := by
  intro h
  rcases (RoleHierarchy.subRole_iff_eq_or_exists_chain gridHier .x2 .s11).mp h with
    heq | ⟨k, hk, chain, h0, hlast, hsteps⟩
  · exact GridRole.noConfusion heq
  · have hfirst := hsteps ⟨0, hk⟩
    have h0' : (⟨0, hk⟩ : Fin k).castSucc = 0 := rfl
    rw [h0', h0] at hfirst
    have hnext : chain (⟨0, hk⟩ : Fin k).succ = .s21 ∨ chain (⟨0, hk⟩ : Fin k).succ = .s22 := by
      simp only [gridHier, Finset.mem_insert, Finset.mem_singleton, RoleInclusion.ext_iff] at hfirst
      rcases hfirst with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · exact GridRole.noConfusion h
      · exact GridRole.noConfusion h
      · exact Or.inl h
      · exact GridRole.noConfusion h
      · exact GridRole.noConfusion h
      · exact GridRole.noConfusion h
      · exact Or.inr h
      · exact GridRole.noConfusion h
    -- Neither s21 nor s22 has any outgoing axiom in gridHier.
    have hstuck : ∀ m : ℕ, (hm : 1 ≤ m) → (hmk : m ≤ k) →
        chain ⟨m, Nat.lt_succ_of_le hmk⟩ = .s21 ∨ chain ⟨m, Nat.lt_succ_of_le hmk⟩ = .s22 := by
      intro m hm
      induction m with
      | zero => exact (Nat.not_succ_le_zero 0 hm).elim
      | succ m ih =>
        intro hmk
        cases m with
        | zero => exact hnext
        | succ m =>
          have hprev := ih (Nat.succ_le_succ (Nat.zero_le m)) (Nat.le_of_succ_le hmk)
          have hstep := hsteps ⟨m + 1, Nat.lt_of_succ_le hmk⟩
          rcases hprev with hs | hs <;> (
            change ⟨chain ⟨m + 1, _⟩, chain ⟨m + 2, _⟩⟩ ∈ gridHier at hstep
            rw [hs] at hstep
            simp [gridHier] at hstep)
    have hend := hstuck k hk le_rfl
    have hfin : (⟨k, Nat.lt_succ_of_le le_rfl⟩ : Fin (k + 1)) = Fin.last k := rfl
    rw [hfin, hlast] at hend
    rcases hend with h1 | h2 <;> exact GridRole.noConfusion (by assumption)

-- Monotonicity: extending a hierarchy preserves all existing sub-role relations.
example : (gridHier ∪ {⟨.s11, .s22⟩}).SubRole .x1 .s22 := by
  have hsub : gridHier ⊆ gridHier ∪ {⟨.s11, .s22⟩} := Finset.subset_union_left
  have h1 : gridHier.SubRole .x1 .s11 :=
    RoleHierarchy.SubRole.single (Finset.mem_insert_self _ _)
  have h2 : (gridHier ∪ {⟨.s11, .s22⟩}).SubRole .s11 .s22 :=
    RoleHierarchy.SubRole.single (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  exact (h1.mono hsub).trans h2

end SHNRoleHierarchyTest
