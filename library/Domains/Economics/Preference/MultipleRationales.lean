/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Set.Basic
public import MathlibExt.Order.StrictTotalOrder
import Mathlib.Order.Prod.Lex.Basic

/-! # Rationalization by multiple rationales -/

@[expose] public section

namespace Domains.Economics.Preference.MultipleRationales

open MathlibExt.Order

/-- A menu is a nonempty set of available alternatives. -/
abbrev Menu (X : Type*) := {A : Set X // A.Nonempty}

/-- A single-valued choice on a family `D` of nonempty menus assigns a member to each menu in `D`.
Source: Kalai, Rubinstein and Spiegler, *Rationalizing choice functions by multiple rationales*,
Econometrica 70(6) (2002), 2481–2488, §1 and the restricted-domain example in §3.2,
https://doi.org/10.1111/j.1468-0262.2002.00446.x. -/
abbrev ChoiceOn {X : Type*} (D : Set (Menu X)) := (A : D) → ↥A.val.val

/-- A full-domain choice function chooses one member from every nonempty menu. -/
abbrev Choice (X : Type*) := ChoiceOn (Set.univ : Set (Menu X))

/-- With `order.lt x y` read as `y` strictly preferred to `x`, the chosen alternative is greatest
if every distinct available alternative ranks strictly below it. -/
def ChoosesGreatest {X : Type*} {D : Set (Menu X)} (c : ChoiceOn D)
    (order : StrictTotalOrder X) (A : D) : Prop :=
  ∀ x ∈ A.val.val, x ≠ (c A).val → order.lt x (c A).val

/-- A family of `K` strict orders rationalizes a single-valued choice if for each admissible
menu some order makes its chosen alternative greatest. The order may vary with the menu.
The definition also applies to a restricted family of nonempty menus.
Source: Kalai, Rubinstein and Spiegler, *Rationalizing choice functions by multiple rationales*,
§1 and §3.2. -/
def Rationalizes {X : Type*} {D : Set (Menu X)} (c : ChoiceOn D) {K : ℕ}
    (orders : Fin K → StrictTotalOrder X) : Prop :=
  ∀ A : D, ∃ k, ChoosesGreatest c (orders k) A

private theorem exists_order_with_top {X : Type*} [Finite X] (top : X) :
    ∃ order : StrictTotalOrder X, ∀ x ≠ top, order.lt x top := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X
  let rank (x : X) : Bool ×ₗ Fin n := toLex (decide (x = top), e x)
  have rank_inj : Function.Injective rank := fun x y h =>
    e.injective (congrArg (fun p => (ofLex p).2) h)
  exact ⟨{ lt := fun x y => rank x < rank y
           irrefl := fun _ => lt_irrefl _
           trans := lt_trans
           total := fun h => lt_or_gt_of_ne (rank_inj.ne h) },
    fun x hx => Prod.Lex.toLex_lt_toLex.2 (.inl (by simp [hx]))⟩

/-- Every single-valued choice on a family of nonempty menus of `X` is rationalized by
`Fintype.card X` orders. Source: Kalai, Rubinstein and Spiegler, *Rationalizing choice functions
by multiple rationales*, §2, opening paragraph, for a choice function on all nonempty menus; the
claim for a restricted family of menus is derived here. -/
theorem exists_rationalizes_card {X : Type*} [Fintype X] {D : Set (Menu X)} (c : ChoiceOn D) :
    ∃ orders : Fin (Fintype.card X) → StrictTotalOrder X, Rationalizes c orders := by
  classical
  let e := Fintype.equivFin X
  let orders (k : Fin (Fintype.card X)) := (exists_order_with_top (e.symm k)).choose
  refine ⟨orders, fun A => ⟨e (c A).val, ?_⟩⟩
  intro x _ hx
  simpa only [orders, Equiv.symm_apply_apply] using
    (exists_order_with_top (c A).val).choose_spec x hx

open Classical in
/-- The rationalization number is the least size of a family that rationalizes the choice. The
choice may be defined on all nonempty menus or only on a restricted family of them. Source: Kalai,
Rubinstein and Spiegler, *Rationalizing choice functions by multiple rationales*, §1, and §3.2 for
a choice on a restricted family of menus. -/
noncomputable def rationalizationNumber {X : Type*} [Fintype X] {D : Set (Menu X)}
    (c : ChoiceOn D) : ℕ :=
  Nat.find (show ∃ K, ∃ orders : Fin K → StrictTotalOrder X, Rationalizes c orders from
    ⟨Fintype.card X, exists_rationalizes_card c⟩)

/-- Some family of size `rationalizationNumber c` rationalizes the choice, and every family that
rationalizes it has at least that size. -/
theorem rationalizationNumber_spec {X : Type*} [Fintype X] {D : Set (Menu X)} (c : ChoiceOn D) :
    (∃ orders : Fin (rationalizationNumber c) → StrictTotalOrder X, Rationalizes c orders) ∧
      ∀ {K : ℕ} (orders : Fin K → StrictTotalOrder X),
        Rationalizes c orders → rationalizationNumber c ≤ K := by
  classical
  let h : ∃ K, ∃ orders : Fin K → StrictTotalOrder X, Rationalizes c orders :=
    ⟨Fintype.card X, exists_rationalizes_card c⟩
  unfold rationalizationNumber
  exact ⟨Nat.find_spec h, fun orders ho => Nat.find_min' h ⟨orders, ho⟩⟩

/-- On a nonempty finite set the rationalization number is between `1` and the number of
alternatives. The upper bound is from Kalai, Rubinstein and Spiegler, *Rationalizing choice
functions by multiple rationales*, §2, opening paragraph. The lower bound uses nonemptiness
of the full menu domain. -/
theorem rationalizationNumber_bounds {X : Type*} [Fintype X] [Nonempty X] (c : Choice X) :
    1 ≤ rationalizationNumber c ∧ rationalizationNumber c ≤ Fintype.card X := by
  obtain ⟨⟨orders, hord⟩, hmin⟩ := rationalizationNumber_spec c
  obtain ⟨orders', hord'⟩ := exists_rationalizes_card c
  refine ⟨?_, hmin orders' hord'⟩
  let A : (Set.univ : Set (Menu X)) := ⟨⟨Set.univ, Set.univ_nonempty⟩, Set.mem_univ _⟩
  obtain ⟨k, _⟩ := hord A
  exact Nat.succ_le_of_lt (Nat.zero_le k.val |>.trans_lt k.isLt)

/-- The rationalization number is one exactly when a single strict order makes the choice
from every nonempty menu greatest. Source: Kalai, Rubinstein and Spiegler, *Rationalizing
choice functions by multiple rationales*, §1, p. 2482. -/
theorem rationalizationNumber_eq_one_iff {X : Type*} [Fintype X] [Nonempty X] (c : Choice X) :
    rationalizationNumber c = 1 ↔ ∃ order : StrictTotalOrder X, ∀ A, ChoosesGreatest c order A := by
  constructor
  · intro h
    have h₁ : ∃ orders : Fin 1 → StrictTotalOrder X, Rationalizes c orders :=
      h ▸ (rationalizationNumber_spec c).1
    obtain ⟨orders, hord⟩ := h₁
    refine ⟨orders 0, fun A => ?_⟩
    obtain ⟨k, hk⟩ := hord A
    rwa [Subsingleton.elim k (0 : Fin 1)] at hk
  · rintro ⟨order, h⟩
    let orders : Fin 1 → StrictTotalOrder X := fun _ => order
    have hord : Rationalizes c orders := fun A => ⟨0, h A⟩
    exact le_antisymm ((rationalizationNumber_spec c).2 orders hord)
      (rationalizationNumber_bounds c).1

end Domains.Economics.Preference.MultipleRationales
