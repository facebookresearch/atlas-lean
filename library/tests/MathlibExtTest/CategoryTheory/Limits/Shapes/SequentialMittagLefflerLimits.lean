/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMittagLefflerLimits
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Limits

/-! Actual projection images for empty towers, proper stable images and non-epi maps. -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Set

universe u w

namespace CategoryTheory.Limits.Types

/-- The chosen limit projection of the constant tower on `PEmpty` has image equal to the
eventual range at each index. -/
theorem range_limit_π_constPEmpty_eq_eventualRange (n : ℕ) :
    let F : ℕᵒᵖ ⥤ Type w := (Functor.const ℕᵒᵖ).obj PEmpty
    range (limit.π F (op n)) = F.eventualRange (op n) := by
  dsimp only
  apply range_limit_π_eq_eventualRange_of_isMittagLeffler
  apply Functor.isMittagLeffler_of_surjective
  intro i j f
  change Function.Surjective (id : PEmpty → PEmpty)
  exact Function.surjective_id

private abbrev headDoubleTransition (n : ℕ) : (ℤ : Type) ⟶ (ℤ : Type) :=
  if n = 0 then ↾(fun x : ℤ => 2 * x) else 𝟙 (ℤ : Type)

private abbrev headDoubleTower : ℕᵒᵖ ⥤ Type where
  obj _ := ℤ
  map f := (Functor.ofOpSequence (X := fun _ => (ℤ : Type)) headDoubleTransition).map f
  map_id j := (Functor.ofOpSequence (X := fun _ => (ℤ : Type)) headDoubleTransition).map_id j
  map_comp f g :=
    (Functor.ofOpSequence (X := fun _ => (ℤ : Type)) headDoubleTransition).map_comp f g

private theorem headDoubleTower_mittagLeffler : headDoubleTower.IsMittagLeffler := by
  apply Functor.isMittagLeffler_of_eventually_surjective_transition
  refine ⟨1, fun n hn => ?_⟩
  rw [Functor.ofOpSequence_map_homOfLE_succ]
  dsimp only [headDoubleTransition]
  rw [ite_eq_right (Nat.ne_of_gt hn)]
  exact Function.surjective_id

-- This ML tower consists of infinite sets and its first transition is not onto.
example : ¬Function.Surjective
    (headDoubleTower.map (homOfLE (Nat.le_succ 0)).op) := by
  intro h
  obtain ⟨x, hx⟩ := h 1
  change ℤ at x
  change 2 * x = (1 : ℤ) at hx
  omega

-- Its actual chosen-limit projection has a nonzero proper image.
example : (1 : ℤ) ∉ range (limit.π headDoubleTower (op 0)) := by
  intro hx
  have hx' :=
    (range_limit_π_eq_eventualRange_of_isMittagLeffler
      headDoubleTower headDoubleTower_mittagLeffler 0).le hx
  obtain ⟨y, hy⟩ := (headDoubleTower.mem_eventualRange_iff).mp hx'
    (homOfLE (Nat.le_succ 0)).op
  change ℤ at y
  change 2 * y = (1 : ℤ) at hy
  omega

example : (2 : ℤ) ∈ range (limit.π headDoubleTower (op 0)) := by
  let K : ℕᵒᵖ ⥤ Type := (Functor.const ℕᵒᵖ).obj PUnit
  let τ : K ⟶ headDoubleTower :=
    NatTrans.ofOpSequence
      (fun n => ↾(fun _ : PUnit => if n = 0 then (2 : ℤ) else 1)) (by
        intro n
        apply ConcreteCategory.hom_ext
        intro x
        change (if n = 0 then (2 : ℤ) else 1) =
          headDoubleTower.map (homOfLE (Nat.le_succ n)).op
            (if n + 1 = 0 then 2 else 1)
        rw [Functor.ofOpSequence_map_homOfLE_succ]
        dsimp only [headDoubleTransition]
        rw [ite_eq_right (Nat.succ_ne_zero n)]
        by_cases hn : n = 0
        · rw [ite_eq_left hn, ite_eq_left hn]
          rfl
        · rw [ite_eq_right hn, ite_eq_right hn]
          rfl)
  let s : headDoubleTower.sections :=
    ⟨fun j => τ.app j PUnit.unit, fun f => by
      have h := ConcreteCategory.congr_hom (τ.naturality f) PUnit.unit
      change τ.app _ PUnit.unit = headDoubleTower.map f (τ.app _ PUnit.unit) at h
      exact h.symm⟩
  refine ⟨(limitEquivSections headDoubleTower).symm s, ?_⟩
  rw [limitEquivSections_symm_apply]
  rfl

end CategoryTheory.Limits.Types

-- The concrete consequence uses successor surjectivity and the actual chosen limit.
example (G : ℕᵒᵖ ⥤ AddCommGrpCat.{w})
    (hG : ∀ n : ℕ, Epi (G.map (homOfLE (Nat.le_succ n)).op)) (n : ℕ) :
    Epi (limit.π G (op n)) := by
  apply (AddCommGrpCat.epi_iff_surjective _).mpr
  apply Concrete.surjective_limit_π_of_surjective_transition
  intro k
  exact (AddCommGrpCat.epi_iff_surjective _).mp (hG k)

namespace ModuleCat

variable {R : Type u} [Ring R]

private def zeroModuleTower (M : Type w) [AddCommGroup M] [Module R M] :
    ℕᵒᵖ ⥤ ModuleCat.{w} R :=
  Functor.ofOpSequence (X := fun _ => ModuleCat.of R M) (fun _ => 0)

private theorem zeroModuleTower_map_succ (M : Type w)
    [AddCommGroup M] [Module R M] (n : ℕ) :
    (zeroModuleTower (R := R) M).map (homOfLE (Nat.le_succ n)).op = 0 :=
  Functor.ofOpSequence_map_homOfLE_succ
    (X := fun _ => ModuleCat.of R M) (fun _ => 0) n

private theorem zeroModuleTower_mittagLeffler (M : Type w)
    [AddCommGroup M] [Module R M] :
    (zeroModuleTower (R := R) M).IsSequentialMittagLeffler := by
  apply Functor.isMittagLeffler_of_exists_finite_range
  rintro ⟨n⟩
  refine ⟨op (n + 1), (homOfLE (Nat.le_succ n)).op, ?_⟩
  change (range (fun y : M =>
    ((zeroModuleTower (R := R) M).map (homOfLE (Nat.le_succ n)).op).hom y)).Finite
  rw [zeroModuleTower_map_succ]
  change (range (fun _ : M => (0 : M))).Finite
  exact (Set.finite_singleton (0 : M)).subset (by rintro x ⟨y, rfl⟩; rfl)

-- Every stage has the correct stable image, with independent ring/carrier universes.
-- No Artinian condition is imposed on the original module M.
example (M : Type w) [AddCommGroup M] [Module R M] (n : ℕ) :
    LinearMap.range (limit.π (zeroModuleTower (R := R) M) (op n)).hom = ⊥ := by
  let A := zeroModuleTower (R := R) M
  have hπ : limit.π A (op n) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx :=
      (Concrete.range_limit_π_eq_eventualRange_of_isMittagLeffler
        A (zeroModuleTower_mittagLeffler M) n).le ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := ((A ⋙ forget (ModuleCat.{w} R)).mem_eventualRange_iff).mp hx
      (homOfLE (Nat.le_succ n)).op
    change (A.map (homOfLE (Nat.le_succ n)).op).hom y = (limit.π A (op n)).hom x at hy
    rw [zeroModuleTower_map_succ] at hy
    exact hy.symm
  rw [hπ, ModuleCat.hom_zero, LinearMap.range_zero]

-- The theorem above must not infer epi of the original transitions.
example (M : Type w) [AddCommGroup M] [Module R M] [Nontrivial M] (n : ℕ) :
    ¬Epi ((zeroModuleTower (R := R) M).map (homOfLE (Nat.le_succ n)).op) := by
  intro h
  have hsur := (ModuleCat.epi_iff_surjective _).mp h
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  obtain ⟨y, hy⟩ := hsur m
  rw [zeroModuleTower_map_succ] at hy
  change (0 : M) = m at hy
  exact hm hy.symm

end ModuleCat
