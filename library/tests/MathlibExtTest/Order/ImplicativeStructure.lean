/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Order
import Mathlib.Data.Set.BooleanAlgebra
import MathlibExt.Order.ImplicativeStructure

/-! Concrete clients of application in an implicative structure. -/

namespace ImplicativeStructureTest

private def sets (X : Type*) : ImplicativeStructure (Set X) where
  imp := (· ⇨ ·)
  imp_antitone _ _ _ h := himp_le_himp h le_rfl
  imp_sInf b s := (gc_inf_himp (a := b)).u_sInf_eq_sInf_image (s := s)

private theorem sets_app {X : Type*} (a b : Set X) : (sets X).app a b = a ∩ b := by
  exact ((sets X).gc_app_imp b).l_eq.mpr fun _ => le_himp_iff.symm

private theorem sets_app_mem : (0 : ℕ) ∈ (sets ℕ).app {0, 1} {0} := by
  rw [sets_app]
  exact ⟨Or.inl rfl, rfl⟩

private theorem sets_imp_mono {X : Type*} {a a' b b' : Set X} (ha : a' ⊆ a) (hb : b ⊆ b') :
    (sets X).imp a b ⊆ (sets X).imp a' b' :=
  (sets X).imp_mono ha hb

-- Both arguments can shrink a set application.
private theorem sets_app_mono {X : Type*} {a a' b b' : Set X} (ha : a ⊆ a') (hb : b ⊆ b') :
    (sets X).app a b ⊆ a' ∩ b' :=
  ((sets X).app_mono ha hb).trans (sets_app a' b').le

private theorem sets_app_iff {X : Type*} (a b c : Set X) :
    a ∩ b ⊆ c ↔ a ⊆ (sets X).imp b c := by
  rw [← sets_app a b]
  exact (sets X).app_le_iff_le_imp

-- The source's two reductions do not presume that the application comparison is an equality.
private theorem sets_beta {X : Type*} (a b : Set X) : (sets X).app ((sets X).imp a b) a ⊆ b :=
  (sets X).app_imp_le a b

private theorem sets_eta {X : Type*} (a b : Set X) : a ⊆ (sets X).imp b (a ∩ b) := by
  rw [← sets_app a b]
  exact (sets X).le_imp_app a b

private theorem sets_least {X : Type*} (a b : Set X) :
    IsLeast {c | a ≤ (sets X).imp b c} (a ∩ b) := by
  rw [← sets_app a b]
  exact (sets X).isLeast_app a b

-- Boolean implication on the two-element lattice; application gives meet.
private def boolImpOp (b c : Bool) : Bool := (!b || c)

private def boolImp : ImplicativeStructure Bool where
  imp := boolImpOp
  imp_antitone c := by
    intro a b h
    cases a <;> cases b
    · simp [boolImpOp]
    · simp [boolImpOp]
    · exact absurd h (by decide)
    · simp [boolImpOp]
  imp_sInf b s := by
    cases b with
    | false =>
      have htop : sInf (boolImpOp false '' s) = true := by
        apply eq_top_iff.mpr
        apply le_sInf
        rintro y ⟨c, hc, rfl⟩
        simp [boolImpOp]
      simp [boolImpOp, htop]
    | true =>
      have htrue : ∀ c : Bool, boolImpOp true c = c := fun c => by simp [boolImpOp]
      have himg : boolImpOp true '' s = s := by
        ext y
        simp only [Set.mem_image]
        constructor
        · rintro ⟨c, hc, rfl⟩
          rw [htrue]
          exact hc
        · intro hy
          exact ⟨y, hy, (htrue y).symm⟩
      rw [himg]
      simp [boolImpOp]

private theorem boolImp_app (a b : Bool) : boolImp.app a b = (a && b) := by
  show sInf {c : Bool | a ≤ boolImpOp b c} = (a && b)
  cases a <;> cases b
  · have hset : {c : Bool | false ≤ boolImpOp false c} = Set.univ := by
      ext c
      simp [boolImpOp]
    rw [hset, sInf_univ]
    rfl
  · have hset : {c : Bool | false ≤ boolImpOp true c} = Set.univ := by
      ext c
      simp [boolImpOp]
    rw [hset, sInf_univ]
    rfl
  · have hset : {c : Bool | true ≤ boolImpOp false c} = Set.univ := by
      ext c
      simp [boolImpOp]
    rw [hset, sInf_univ]
    rfl
  · have hset : {c : Bool | true ≤ boolImpOp true c} = {true} := by
      ext c
      cases c <;> simp [boolImpOp]
    rw [hset, sInf_singleton]
    rfl

private def rightProjection : ImplicativeStructure Prop where
  imp _ c := c
  imp_antitone _ _ _ _ := le_rfl
  imp_sInf _ s := by rw [show (fun c : Prop => c) = id from rfl, Set.image_id]

-- Application in the two-element lattice of subsets of a singleton type.
private theorem unit_sets_app_top : (sets Unit).app Set.univ Set.univ = Set.univ := by
  simp [sets_app]

private theorem unit_sets_app_bot : (sets Unit).app Set.univ ∅ = ∅ := by
  simp [sets_app]

private theorem rightProjection_app (a b : Prop) : rightProjection.app a b = a :=
  (rightProjection.gc_app_imp b).l_eq.mpr fun _ => Iff.rfl

-- This admissible implication has an application that is neither commutative nor meet.
private theorem rightProjection_app_asymm :
    rightProjection.app True False ≠ rightProjection.app False True := by
  rw [rightProjection_app, rightProjection_app]
  exact fun h => Eq.mp h True.intro

-- The empty meet rules out an everywhere-false implication.
private theorem no_const_false_imp :
    ¬ ∃ A : ImplicativeStructure Prop, ∀ a b, A.imp a b = False := by
  rintro ⟨A, hA⟩
  have h : False = True := by
    simpa [hA] using A.imp_sInf True (∅ : Set Prop)
  exact Eq.mpr h True.intro

end ImplicativeStructureTest
