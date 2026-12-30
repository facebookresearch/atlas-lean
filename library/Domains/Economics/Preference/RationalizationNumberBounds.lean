/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Preference.MultipleRationales
import MathlibExt.GameTheory.Matching.StableMechanism
import MathlibExt.GameTheory.Matching.StableMatchingDistribLattice
import MathlibExt.GameTheory.Matching.ManyToOneDemandTypes
import MathlibExt.GameTheory.SocialChoice.GibbardSatterthwaite
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Bounds on the number of rationales of a choice function

A choice function on a finite set $X$ of $N$ alternatives picks one alternative $c(A) \in A$ from
every nonempty menu $A \subseteq X$. A family of $K$ strict orders rationalizes $c$ when, for every
menu $A$, some order of the family ranks $c(A)$ above every other alternative of $A$; the
rationalization number $r(c)$ is the least such $K$ (`rationalizationNumber`, with
$1 \le r(c) \le N$ for $N\ge1$ from `rationalizationNumber_bounds`). How many orders can a choice
function need?

* `rationalizationNumber_le_card_sub_one`: for $N \ge 2$, every choice function is rationalized by
  $N - 1$ orders.
* `IsSecondBest`, `exists_isSecondBest`, `rationalizationNumber_eq_clog`: for a strict order
  $\succ$ on $X$ and $N \ge 2$, a choice function that picks the second-best alternative of every
  menu with at least two alternatives exists, and it needs exactly $\lceil \log_2 N \rceil$
  orders.

**Reading.** Choosing the second-best alternative from the menus of $1000$ alternatives needs
exactly $10$ orders, while each choice function on these menus can be rationalized by $999$ orders.
-/

@[expose] public section

namespace Domains.Economics.Preference.MultipleRationales

open MathlibExt.Order
open MathlibExt.GameTheory.Matching.StableMechanism (rankOrder)
open MathlibExt.GameTheory.Matching.StableMatchingDistribLattice (prefRank prefRank_lt)
open MathlibExt.GameTheory.SocialChoice.GibbardSatterthwaiteWanted (raiseOrder)

variable {X : Type*} [Fintype X]

omit [Fintype X] in
-- A strict order from an injective rank: a larger rank is preferred.
private def opposite (r : StrictTotalOrder X) : StrictTotalOrder X where
  lt x y := r.lt y x
  irrefl := r.irrefl
  trans h k := r.trans k h
  total h := r.total (Ne.symm h)

-- The full menu.
private def fullMenu [Nonempty X] : (Set.univ : Set (Menu X)) :=
  ⟨⟨Set.univ, Set.univ_nonempty⟩, Set.mem_univ _⟩

omit [Fintype X] in
-- An order with `a` first, `b` second and the other alternatives below them.
private theorem exists_order_first_second [Finite X] (a b : X) (hab : a ≠ b) :
    ∃ order : StrictTotalOrder X, (∀ x ≠ a, order.lt x a) ∧
      ∀ x, x ≠ a → x ≠ b → order.lt x b := by
  classical
  let _ := Fintype.ofFinite X
  let e := Fintype.equivFin X
  let o := rankOrder (fun x : X => (e x).val) (fun _ _ h => e.injective (Fin.ext h))
  refine ⟨opposite (raiseOrder (raiseOrder o {b}) {a}), fun x hxa => ?_,
    fun x hxa hxb => ?_⟩
  · exact Or.inl ⟨by simp, by simp [hxa]⟩
  · exact Or.inr ⟨Or.inr ⟨by simp [hab.symm], by simp [hxa]⟩,
      Or.inl ⟨by simp, by simp [hxb]⟩⟩

/-- **For a set of $N \ge 2$ alternatives, every choice function on its nonempty menus is
rationalized by $N - 1$ strict orders: its rationalization number is at most $N - 1$.** Here $b$ is
an alternative other than the choice from the whole set, and the order for $a \ne b$ ranks $a$ first
and $b$ second.

Source: in substance, G. Kalai, A. Rubinstein and R. Spiegler, Rationalizing choice functions by
multiple rationales, Econometrica 70 (2002). -/
theorem rationalizationNumber_le_card_sub_one (hX : 2 ≤ Fintype.card X) (c : Choice X) :
    rationalizationNumber c ≤ Fintype.card X - 1 := by
  classical
  have : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  let top := (c fullMenu).val
  obtain ⟨b, hb⟩ : ∃ b : X, b ≠ top := by
    by_contra h
    push Not at h
    have : Fintype.card X ≤ 1 := Fintype.card_le_one_iff.2 fun x y => (h x).trans (h y).symm
    omega
  let I := {a : X // a ≠ b}
  have hI : Fintype.card I = Fintype.card X - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  let e : Fin (Fintype.card X - 1) ≃ I := (Fintype.equivFinOfCardEq hI).symm
  let order (a : I) : StrictTotalOrder X := (exists_order_first_second a.val b a.2).choose
  have hord := fun a : I => (exists_order_first_second a.val b a.2).choose_spec
  refine (rationalizationNumber_spec c).2 (fun k => order (e k)) fun A => ?_
  by_cases hA : (c A).val = b
  · -- the choice is `b`: some alternative outside the menu is first in its order
    obtain ⟨x, hx⟩ : ∃ x, x ∉ A.val.val := by
      by_contra h
      push Not at h
      have hAeq : A = fullMenu := by
        apply Subtype.ext
        apply Subtype.ext
        exact Set.eq_univ_of_forall h
      apply hb
      rw [← hA, hAeq]
    have hxb : x ≠ b := fun h => hx (h ▸ hA ▸ (c A).2)
    refine ⟨e.symm ⟨x, hxb⟩, fun y hy hyc => ?_⟩
    simp only [Equiv.apply_symm_apply]
    rw [hA]
    rw [hA] at hyc
    exact (hord ⟨x, hxb⟩).2 y (fun h : y = x => hx (h ▸ hy)) hyc
  · refine ⟨e.symm ⟨(c A).val, hA⟩, fun y _ hyc => ?_⟩
    simp only [Equiv.apply_symm_apply]
    exact (hord ⟨(c A).val, hA⟩).1 y hyc

/-- **The second-best procedure.** For a strict order $\succ$ on $X$, a choice function $c$ on the
nonempty menus follows the second-best procedure when, from every menu $A$ with at least two
alternatives, it picks an alternative $c(A)$ such that exactly one alternative $t \in A$ satisfies
$t \succ c(A)$, and $c(A) \succ x$ for every $x\in A$ distinct from $t$ and $c(A)$. On a singleton
the choice is forced, with no additional condition.

Source: in substance, G. Kalai, A. Rubinstein and R. Spiegler, Rationalizing choice functions by
multiple rationales, Econometrica 70 (2002). -/
def IsSecondBest (r : StrictTotalOrder X) (c : Choice X) : Prop :=
  ∀ A, (∃ x ∈ A.val.val, x ≠ (c A).val) →
    ∃ t ∈ A.val.val, r.lt (c A).val t ∧ ∀ x ∈ A.val.val, x ≠ t → x ≠ (c A).val → r.lt x (c A).val

omit [Fintype X] in
-- Every nonempty finite set has a greatest element.
private theorem exists_greatest (r : StrictTotalOrder X) (s : Finset X) (hs : s.Nonempty) :
    ∃ t ∈ s, ∀ x ∈ s, x ≠ t → r.lt x t := by
  classical
  exact MathlibExt.GameTheory.Matching.ManyToOne.exists_greatest (opposite r) hs

omit [Fintype X] in
/-- **For every strict order on a finite set of alternatives, some choice function follows the
second-best procedure.**

Source: derived here. -/
theorem exists_isSecondBest [Finite X] (r : StrictTotalOrder X) :
    ∃ c : Choice X, IsSecondBest r c := by
  classical
  let _ := Fintype.ofFinite X
  have key : ∀ A : (Set.univ : Set (Menu X)), ∃ s ∈ A.val.val, (∃ x ∈ A.val.val, x ≠ s) →
      ∃ t ∈ A.val.val, r.lt s t ∧ ∀ x ∈ A.val.val, x ≠ t → x ≠ s → r.lt x s := by
    intro A
    let S := A.val.val.toFinset
    obtain ⟨t, ht, htmax⟩ := exists_greatest r S (by
      obtain ⟨x, hx⟩ := A.val.2
      exact ⟨x, Set.mem_toFinset.2 hx⟩)
    rw [Set.mem_toFinset] at ht
    by_cases hrest : (S.erase t).Nonempty
    · obtain ⟨s, hs, hsmax⟩ := exists_greatest r (S.erase t) hrest
      obtain ⟨hst, hsS⟩ := Finset.mem_erase.1 hs
      refine ⟨s, Set.mem_toFinset.1 hsS, fun _ => ⟨t, ht, htmax s hsS hst, fun x hx hxt hxs =>
        hsmax x (Finset.mem_erase.2 ⟨hxt, Set.mem_toFinset.2 hx⟩) hxs⟩⟩
    · refine ⟨t, ht, fun ⟨x, hx, hxt⟩ => absurd ⟨x, Finset.mem_erase.2
        ⟨hxt, Set.mem_toFinset.2 hx⟩⟩ hrest⟩
  choose s hs hspec using key
  exact ⟨fun A => ⟨s A, hs A⟩, fun A h => hspec A h⟩

-- The number of alternatives that the order prefers to `x`.
private noncomputable def rank (r : StrictTotalOrder X) (x : X) : ℕ := by
  classical
  exact prefRank (opposite r) x

-- A preferred alternative has a smaller rank.
private theorem rank_lt (r : StrictTotalOrder X) {x y : X} (h : r.lt x y) :
    rank r y < rank r x := by
  classical
  exact prefRank_lt (T := opposite r) (a := y) (b := x) h

-- Ranks are below the number of alternatives.
private theorem rank_lt_card (r : StrictTotalOrder X) (x : X) : rank r x < Fintype.card X := by
  classical
  change (Finset.univ.filter fun y => r.lt x y).card < Fintype.card X
  apply Finset.card_lt_card
  refine ⟨Finset.subset_univ _, fun hsub => ?_⟩
  have : x ∈ Finset.univ.filter fun z => r.lt x z := hsub (Finset.mem_univ x)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact r.irrefl x this

-- The order of the `j`-th bit: alternatives whose rank has bit `j` come first, then the order.
private noncomputable def bitOrder (r : StrictTotalOrder X) (j : ℕ) : StrictTotalOrder X := by
  classical
  exact opposite (raiseOrder (opposite r)
    (Finset.univ.filter fun x => (rank r x).testBit j = true))

-- A family of orders rationalizes the choice only if the number of alternatives is at most
-- two to the power of its size.
private theorem card_le_two_pow (r : StrictTotalOrder X) {c : Choice X} (hc : IsSecondBest r c)
    {K : ℕ} (orders : Fin K → StrictTotalOrder X) (ho : Rationalizes c orders) :
    Fintype.card X ≤ 2 ^ K := by
  classical
  let S (x : X) : Finset (Fin K) :=
    Finset.univ.filter fun k => ∀ y, r.lt y x → (orders k).lt y x
  have hS : Function.Injective S := by
    -- the key step: for `y` below `x`, an order in `S y` that prefers `y` to `x` is not in `S x`
    have step : ∀ x y, r.lt y x → S x ≠ S y := by
      intro x y hyx hxy
      let A : (Set.univ : Set (Menu X)) :=
        ⟨⟨{z | z = x ∨ z = y ∨ r.lt z y}, ⟨x, Or.inl rfl⟩⟩, Set.mem_univ _⟩
      have hxA : x ∈ A.val.val := Or.inl rfl
      have hyA : y ∈ A.val.val := Or.inr (Or.inl rfl)
      have hyx' : y ≠ x := fun h => r.irrefl y (h ▸ hyx)
      have hcA : (c A).val = y := by
        have hmem := (c A).2
        obtain ⟨t, ht, hct, hothers⟩ := hc A (by
          by_cases h : (c A).val = x
          · exact ⟨y, hyA, h ▸ hyx'⟩
          · exact ⟨x, hxA, Ne.symm h⟩)
        rcases hmem with h | h | h
        · exfalso
          rw [h] at hct
          rcases ht with rfl | rfl | ht
          · exact r.irrefl _ hct
          · exact r.irrefl _ (r.trans hct hyx)
          · exact r.irrefl _ (r.trans (r.trans hct ht) hyx)
        · exact h
        · exfalso
          have hcy : (c A).val ≠ y := fun h' => r.irrefl y (h' ▸ h)
          have hcx : (c A).val ≠ x := fun h' => r.irrefl x (r.trans (h' ▸ h) hyx)
          by_cases htx : x = t
          · have := hothers y hyA (fun h' => hyx' (h'.trans htx.symm)) (Ne.symm hcy)
            exact r.irrefl _ (r.trans this h)
          · have := hothers x hxA htx (Ne.symm hcx)
            exact r.irrefl _ (r.trans (r.trans this h) hyx)
      obtain ⟨k, hk⟩ := ho A
      have hky : k ∈ S y := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        intro z hz
        have hzy : z ≠ y := fun h => r.irrefl y (h ▸ hz)
        have := hk z (Or.inr (Or.inr hz)) (hcA ▸ hzy)
        rwa [hcA] at this
      have hkx : k ∉ S x := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall]
        refine ⟨y, hyx, fun h => ?_⟩
        have := hk x hxA (hcA ▸ Ne.symm hyx')
        rw [hcA] at this
        exact (orders k).irrefl _ ((orders k).trans this h)
      exact hkx (hxy ▸ hky)
    intro x y h
    by_contra hxy
    rcases r.total hxy with hlt | hlt
    · exact step y x hlt h.symm
    · exact step x y hlt h
  have := Fintype.card_le_of_injective S hS
  simpa [Fintype.card_finset, Fintype.card_fin] using this

/-- **For a set of $N \ge 2$ alternatives, a strict order $\succ$ on it and a choice function that
follows the second-best procedure for $\succ$, the rationalization number is
$\lceil \log_2 N \rceil$.** Here $\lceil \log_2 N \rceil$ is the least $n$ with $N \le 2^n$.

Source: in substance, G. Kalai, A. Rubinstein and R. Spiegler, Rationalizing choice functions by
multiple rationales, Econometrica 70 (2002); the lower bound is derived here. -/
theorem rationalizationNumber_eq_clog (hX : 2 ≤ Fintype.card X) (r : StrictTotalOrder X)
    {c : Choice X} (hc : IsSecondBest r c) :
    rationalizationNumber c = Nat.clog 2 (Fintype.card X) := by
  apply le_antisymm
  · -- the bit orders rationalize the choice
    have hpos : 0 < Nat.clog 2 (Fintype.card X) := Nat.clog_pos (by norm_num) hX
    refine (rationalizationNumber_spec c).2 (fun j : Fin (Nat.clog 2 (Fintype.card X)) =>
      bitOrder r j) fun A => ?_
    by_cases hA : ∃ x ∈ A.val.val, x ≠ (c A).val
    · obtain ⟨t, ht, hct, hothers⟩ := hc A hA
      have hrank := rank_lt r hct
      obtain ⟨j, hjs, hjt⟩ : ∃ j, (rank r (c A).val).testBit j = true ∧
          (rank r t).testBit j = false := by
        by_contra h
        push Not at h
        have := Nat.le_of_testBit (fun j hj => by
          have := h j hj
          simpa using this)
        omega
      have hjn : j < Nat.clog 2 (Fintype.card X) := by
        by_contra hj
        push Not at hj
        have hlt : rank r (c A).val < 2 ^ j := by
          calc rank r (c A).val < Fintype.card X := rank_lt_card r _
            _ ≤ 2 ^ Nat.clog 2 (Fintype.card X) := Nat.le_pow_clog (by norm_num) _
            _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
        rw [Nat.testBit_lt_two_pow hlt] at hjs
        exact absurd hjs (by simp)
      refine ⟨⟨j, hjn⟩, fun x hx hxc => ?_⟩
      by_cases hxt : x = t
      · subst x
        simp [bitOrder, opposite, raiseOrder, hjs, hjt]
      · have hxs := hothers x hx hxt hxc
        by_cases hb : (rank r x).testBit j = true
        · simpa [bitOrder, opposite, raiseOrder, hjs, hb] using hxs
        · simp [bitOrder, opposite, raiseOrder, hjs, hb]
    · push Not at hA
      exact ⟨⟨0, hpos⟩, fun x hx hxc => absurd (hA x hx) hxc⟩
  · obtain ⟨orders, ho⟩ := (rationalizationNumber_spec c).1
    exact (Nat.clog_le_iff_le_pow (by norm_num)).2 (card_le_two_pow r hc orders ho)

end Domains.Economics.Preference.MultipleRationales
