/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.GroupTheory.CoprodI

/-!
# The center of a free product of two groups

Let `z` be a nontrivial element of a free product, written as a reduced word. Take a nontrivial
element `x` of a factor other than the one of the last letter of `z`. Then the word `z x z⁻¹` is
reduced as it stands, so it is not the word `x`, and `z` does not commute with `x`.
-/

open Monoid

/- An element of a free product that commutes with nontrivial elements of two different factors is
trivial. -/
private theorem eq_one_of_commute {ι : Type*} {M : ι → Type*} [∀ i, Group (M i)] {i j : ι}
    (h : i ≠ j) {x : M i} {y : M j} (hx : x ≠ 1) (hy : y ≠ 1) {z : CoprodI M}
    (hxz : Commute z (.of x)) (hyz : Commute z (.of y)) : z = 1 := by
  classical
  by_contra hz
  obtain ⟨k, l, w, hw⟩ := CoprodI.NeWord.of_word (CoprodI.Word.equiv z) fun h0 =>
    hz (CoprodI.Word.equiv.injective (h0.trans (one_smul (CoprodI M) _).symm))
  have hwz : w.prod = z := by
    rw [CoprodI.NeWord.prod, hw]
    exact CoprodI.Word.equiv.symm_apply_apply z
  obtain ⟨m, hm, u, hu, hc⟩ : ∃ m, m ≠ l ∧ ∃ u : M m, u ≠ 1 ∧ Commute z (.of u) := by
    by_cases hl : l = i
    · exact ⟨j, by rw [hl]; exact h.symm, y, hy, hyz⟩
    · exact ⟨i, Ne.symm hl, x, hx, hxz⟩
  let v := (w.append hm.symm (.singleton u hu)).append hm w.inv
  have e : v.prod = (CoprodI.NeWord.singleton u hu).prod := by
    rw [CoprodI.NeWord.append_prod, CoprodI.NeWord.append_prod, CoprodI.NeWord.inv_prod,
      CoprodI.NeWord.prod_singleton, hwz, hc.eq, mul_inv_cancel_right]
  have h1 := congrArg (fun v => v.toList.length) (CoprodI.Word.equiv.symm.injective
    (a₁ := v.toWord) (a₂ := (CoprodI.NeWord.singleton u hu).toWord) e)
  have h2 := List.length_pos_iff.mpr w.toList_ne_nil
  simp only [v, CoprodI.NeWord.toWord, CoprodI.NeWord.toList, List.length_append,
    List.length_singleton] at h1
  omega

/-- **The center of a free product of two nontrivial groups is trivial.** Let $G$ and $H$ be groups
that both have an element other than the identity. Then only the identity commutes with every
element of the free product $G * H$.

See also Allen Hatcher, Algebraic Topology, Chapter 1, Cambridge University Press (2002) (not read;
unverified). This formalization makes no claim of independence or priority. -/
public theorem Monoid.Coprod.center_eq_bot {G H : Type*} [Group G] [Group H] [Nontrivial G]
    [Nontrivial H] : Subgroup.center (Monoid.Coprod G H) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun z hz => ?_
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  obtain ⟨y, hy⟩ := exists_ne (1 : H)
  -- Embed the free product in the free product of two copies of `G × H`.
  let f : Monoid.Coprod G H →* CoprodI fun _ : Bool => G × H :=
    lift ((CoprodI.of (i := true)).comp (.inl G H)) ((CoprodI.of (i := false)).comp (.inr G H))
  let k : (CoprodI fun _ : Bool => G × H) →* Monoid.Coprod G H :=
    CoprodI.lift fun b => if b then inl.comp (.fst G H) else inr.comp (.snd G H)
  have hk : k.comp f = .id _ := by ext <;> simp [f, k]
  have hf : Function.Injective f := Function.LeftInverse.injective (DFunLike.congr_fun hk)
  have hc (w : Monoid.Coprod G H) : Commute (f z) (f w) :=
    Commute.map (Subgroup.mem_center_iff.mp hz w).symm f
  refine hf ((eq_one_of_commute (i := true) (j := false) (by decide) (x := (x, 1)) (y := (1, y))
    (by simpa) (by simpa) ?_ ?_).trans (map_one f).symm)
  · simpa [f] using hc (inl x)
  · simpa [f] using hc (inr y)
