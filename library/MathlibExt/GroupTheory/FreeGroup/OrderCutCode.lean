/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Interval.Set.Defs

/-!
# Coding an increasing bijection of a dense suborder

Images of a fixed countable dense sequence determine the part of the completed graph lying
in the ambient order. A missing value is allowed: a map on the completion need not preserve the
ambient subset. Bounds from the same sequence also control the graph locally.

## References

* [W. C. Holland, A. H. Mekler and S. Shelah, *Lawless Order*
  (§2, pp. 389–390)][hollandMeklerShelah1985].
-/

open Set
namespace MathlibExt.GroupTheory.OrderCutCode

/-- **The graph determined by two dense sequences.** A pair $(x,y)$ belongs to the graph if
its comparisons, in both directions, with every corresponding pair of sequence elements agree. -/
@[expose] public def Rel {X : Type*} [LT X] (d f : ℕ → X) (x y : X) : Prop :=
  ∀ i, (d i < x ↔ f i < y) ∧ (x < d i ↔ y < f i)

private theorem unique {X : Type*} [LinearOrder X] {d f : ℕ → X}
    (hf : ∀ a b : X, a < b → ∃ n, f n ∈ Ioo a b) {x y z : X}
    (hy : Rel d f x y) (hz : Rel d f x z) : y = z := by
  rcases lt_trichotomy y z with h | h | h
  · obtain ⟨i, hi, hi'⟩ := hf _ _ h
    exact (hi.not_ge (((hy i).1.mp ((hz i).1.mpr hi')).le)).elim
  · exact h
  · obtain ⟨i, hi, hi'⟩ := hf _ _ h
    exact (hi.not_ge (((hz i).1.mp ((hy i).1.mpr hi')).le)).elim

/-- **Partial value of a cut code.** At $x$ select the point of the ambient order with the
specified comparisons, or no point if the cut is not realized there. For a dense image sequence
the selected point is unique. -/
public noncomputable def value {X : Type*} [LinearOrder X] (d f : ℕ → X) (x : X) : Option X :=
  open Classical in if h : ∃ y, Rel d f x y then some h.choose else none

/-- **Recognition of a coded value.** When the image sequence meets every open interval between
distinct endpoints, the code returns $y$ at $x$ exactly when their comparisons agree. -/
public theorem value_eq_some_iff {X : Type*} [LinearOrder X] {d f : ℕ → X}
    (hf : ∀ a b : X, a < b → ∃ n, f n ∈ Ioo a b) {x y : X} :
    value d f x = some y ↔ Rel d f x y := by
  classical
  by_cases h : ∃ y, Rel d f x y
  · rw [value, dite_eq_left h, Option.some_inj]
    exact ⟨fun he ↦ he ▸ h.choose_spec, fun hy ↦ unique hf h.choose_spec hy⟩
  · have hn : ¬Rel d f x y := fun hy ↦ h ⟨y,hy⟩
    simp [value, h, hn]

/-- **Uniqueness of the argument of a realized cut.** If both sequences meet every open interval
between distinct endpoints, two arguments that return the same point must coincide. -/
public theorem value_inj_of_eq_some {X : Type*} [LinearOrder X] {d f : ℕ → X}
    (hd : ∀ a b : X, a < b → ∃ n, d n ∈ Ioo a b) (hf : ∀ a b : X, a < b → ∃ n, f n ∈ Ioo a b)
    {x z y : X} (hx : value d f x = some y) (hz : value d f z = some y) : x = z := by
  have flip {a : X} (h : value d f a = some y) : Rel f d y a := fun i ↦
    ⟨(((value_eq_some_iff hf).mp h i).1).symm, (((value_eq_some_iff hf).mp h i).2).symm⟩
  exact unique hd (flip hx) (flip hz)

/-- **Interval control for a code.** Suppose the image sequence meets every open interval between
distinct endpoints. For any open interval around a realized value, there is an open interval
around its argument on which all realized values lie in the prescribed interval. -/
public theorem trap {X : Type*} [LinearOrder X] {d f : ℕ → X}
    (hf : ∀ a b : X, a < b → ∃ n, f n ∈ Ioo a b) {x y u v : X} (hy : Rel d f x y)
    (hu : u < y) (hv : y < v) : ∃ a b, x ∈ Ioo a b ∧
      ∀ z ∈ Ioo a b, ∀ w, Rel d f z w → w ∈ Ioo u v := by
  obtain ⟨i, hui, hiy⟩ := hf u y hu
  obtain ⟨j, hyj, hjv⟩ := hf y v hv
  exact ⟨d i, d j, ⟨(hy i).1.mpr hiy, (hy j).2.mpr hyj⟩, fun z hz w hw ↦
    ⟨hui.trans ((hw i).1.mp hz.1), ((hw j).2.mp hz.2).trans hjv⟩⟩

/-- **Countable codes for automorphisms of dense suborders.** If a suborder contains an
order-dense sequence of the ambient order, each increasing bijection of that suborder is given
on it by a code with order-dense image sequence. -/
public theorem exists_code {X : Type*} [LinearOrder X] {d : ℕ → X}
    (hd : ∀ a b : X, a < b → ∃ n, d n ∈ Ioo a b) (s : Set X) (hs : ∀ n, d n ∈ s)
    (t : s ≃o s) : ∃ f : ℕ → X, (∀ a b, a < b → ∃ n, f n ∈ Ioo a b) ∧
      ∀ x : s, value d f x.val = some (t x).val := by
  let D (n : ℕ) : s := ⟨d n, hs n⟩
  let f (n : ℕ) : X := (t (D n)).val
  have hf (a b : X) (hab : a < b) : ∃ n, f n ∈ Ioo a b := by
    obtain ⟨i, hai, hib⟩ := hd a b hab
    obtain ⟨j, hij, hjb⟩ := hd (d i) b hib
    have hpre : t.symm (D i) < t.symm (D j) := t.symm.strictMono hij
    obtain ⟨k, hik, hkj⟩ := hd _ _ (show (t.symm (D i)).val < (t.symm (D j)).val from hpre)
    have hi : D i < t (D k) := t.symm_apply_lt.mp hik
    have hj : t (D k) < D j := t.lt_symm_apply.mp hkj
    exact ⟨k, hai.trans hi, (show f k < d j from hj).trans hjb⟩
  refine ⟨f,hf,fun x ↦ (value_eq_some_iff hf).mpr fun i ↦ ?_⟩
  exact ⟨(t.lt_iff_lt (x := D i) (y := x)).symm, (t.lt_iff_lt (x := x) (y := D i)).symm⟩

end MathlibExt.GroupTheory.OrderCutCode
