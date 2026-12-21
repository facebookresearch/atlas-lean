/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Basic

/-!
# Images of multisets under maps that factor through another map

If a map `g` is constant on the fibers of a map `c`, then multisets with equal images under
`c` have equal images under `g`, and the same holds for two maps on two types that agree
where their `c`-values agree. Two maps on finite types that take each value equally often
have the same values. All four statements are corollaries of Mathlib's multiset API:
`Multiset.rel_eq`, `Multiset.rel_map` and `Multiset.Rel.mono` for the first two, and
`Multiset.mem_map_of_mem` and `Multiset.mem_map` for the last two.
-/

namespace Multiset

@[expose] public section

variable {V W : Type*} [Fintype V] [Fintype W]

/-- If `g x = g y` whenever `c x = c y`, then two multisets with the same image under `c`
have the same image under `g`. By `Multiset.rel_eq` and `Multiset.rel_map`, equal images under
`c` give a matching of `s` with `t` along equal `c`-values, and `Multiset.Rel.mono` turns it
into a matching along equal `g`-values. -/
theorem map_eq_of_map_eq_fiberwise {X : Type*} {α β : Type*}
    (c : X → α) (g : X → β) (H : ∀ x y : X, c x = c y → g x = g y)
    (s t : Multiset X) (h : Multiset.map c s = Multiset.map c t) :
    Multiset.map g s = Multiset.map g t := by
  rw [← Multiset.rel_eq, Multiset.rel_map] at h ⊢
  exact h.mono fun x _ y _ => H x y

/-- Let `s : Multiset X` and `t : Multiset Y` have the same image under `cG` and `cH`.
If `gG x = gH y` whenever `cG x = cH y`, then `s` and `t` have the same image under `gG`
and `gH`. As in `map_eq_of_map_eq_fiberwise`, `Multiset.rel_eq` and `Multiset.rel_map` turn the
equal images into a matching along equal values, and `Multiset.Rel.mono` changes the maps. -/
theorem map_eq_of_map_eq_cross {X Y : Type*} {α β : Type*}
    {cG : X → α} {cH : Y → α} {gG : X → β} {gH : Y → β}
    {s : Multiset X} {t : Multiset Y}
    (hmulti : Multiset.map cG s = Multiset.map cH t)
    (hcross : ∀ x y, cG x = cH y → gG x = gH y) :
    Multiset.map gG s = Multiset.map gH t := by
  rw [← Multiset.rel_eq, Multiset.rel_map] at hmulti ⊢
  exact hmulti.mono fun x _ y _ => hcross x y

/-- If two maps `cG : V → α` and `cH : W → α` on finite types take each value equally often,
that is, `Finset.univ.val.map cG = Finset.univ.val.map cH`, then every value of `cG` is a value
of `cH`: `cG v` lies in the image of `cG` by `Multiset.mem_map_of_mem`, hence in the image of
`cH`, and `Multiset.mem_map` gives a preimage. -/
theorem exists_eq_right_of_map_univ_eq {α : Type*} {cG : V → α} {cH : W → α}
    (hmulti : Finset.univ.val.map cG = Finset.univ.val.map cH) (v : V) :
    ∃ w : W, cH w = cG v := by
  have hmem := Multiset.mem_map_of_mem cG (Finset.mem_univ_val v)
  rw [hmulti] at hmem
  simpa using hmem

/-- If two maps `cG : V → α` and `cH : W → α` on finite types take each value equally often,
that is, `Finset.univ.val.map cG = Finset.univ.val.map cH`, then every value of `cH` is a value
of `cG`. This is `exists_eq_right_of_map_univ_eq` with the two maps exchanged. -/
theorem exists_eq_left_of_map_univ_eq {α : Type*} {cG : V → α} {cH : W → α}
    (hmulti : Finset.univ.val.map cG = Finset.univ.val.map cH) (w : W) :
    ∃ v : V, cG v = cH w :=
  exists_eq_right_of_map_univ_eq hmulti.symm w

end

end Multiset
