/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.RayConjugation
import Mathlib.Tactic.Group

/-!
# Propagation of inner section maps

For charts of a finite-index subgroup, conjugation in that subgroup transports inner
section maps across a level within a full subtree. When the induced automorphism acts
by right conjugation by an element, the descendants act by right conjugation by its
corresponding sections.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

open Letter

/-- Section of an inverse at the translated vertex. -/
theorem atVertex_cancel (g : Γ) (v : List Bool) :
    atVertex g⁻¹ (act g v) = (atVertex g v)⁻¹ := by
  have h := atVertex_mul g g⁻¹ v
  rw [mul_inv_cancel, atVertex_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem translated_section {g x : Γ} {v : List Bool}
    (hx : act x (act g v) = act g v) :
    atVertex (g * x * g⁻¹) v =
      atVertex g v * atVertex x (act g v) * (atVertex g v)⁻¹ := by
  rw [atVertex_mul, atVertex_mul, act_mul, hx, atVertex_cancel]

private theorem independent_motion (i : Bool) :
    ∃ g : Γ, root g false = false ∧ sec g i ≠ 1 ∧ sec g (!i) = 1 := by
  have hb := directed_ne_one (x := b) (by simp [DirectedLetter])
  cases i
  · exact ⟨gen a * gen d * gen a, by simp [pass, part, hb]⟩
  exact ⟨gen d, by simp [pass, part, hb]⟩

private lemma conjugate_section {x : Γ} (hx : root x false = false) (g : Γ) (i : Bool) :
    sec (MulAut.conj g⁻¹ x) (root g i) = MulAut.conj (sec g i)⁻¹ (sec x i) := by
  rw [MulAut.conj_apply, inv_inv, sec_mul, root_mul, root_cancel, root_fix hx,
    sec_mul, sec_cancel, root_cancel, MulAut.conj_apply, inv_inv]

namespace Chart

variable {H : Subgroup Γ} [H.FiniteIndex] {s : MulAut H} {D : Cut s} {p q : Chart D}

/-- For charts of a finite-index subgroup, if an element of the subgroup carries the first
source to the second and the first induced map is inner, so is the second. -/
theorem translate_inner (k : H) (hk : act k.val p.src = q.src) {g : Γ}
    (h : p.aut = MulAut.conj g⁻¹) : ∃ u : Γ, q.aut = MulAut.conj u⁻¹ := by
  have he := p.matched.translate k
  rw [hk] at he
  have ht := he.unique q.matched
  refine ⟨(atVertex k.val p.src)⁻¹ * g * atVertex (s k).val p.dst, ?_⟩
  ext y : 1
  obtain ⟨x, hx, hv, rfl⟩ := D.full q.src q.left y
  let a : H := ⟨x, hx⟩
  have hv' : act a.val (act k.val p.src) = act k.val p.src := by rw [hk]; exact hv
  have hu : act (s a).val (act (s k).val p.dst) = act (s k).val p.dst := by
    rw [ht]
    exact q.matched.fixes hv
  have hp : act (k * a * k⁻¹).val p.src = p.src := by
    change act (k.val * a.val * k.val⁻¹) _ = _
    rw [act_mul, act_mul, hv', undo]
  have hh := p.induced _ hp
  rw [map_mul, map_mul, map_inv, h, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
    Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, translated_section hv',
    translated_section hu, ht, hk, MulAut.conj_apply, inv_inv] at hh
  change q.aut (atVertex a.val q.src) = MulAut.conj _ (atVertex a.val q.src)
  rw [q.induced a hv, MulAut.conj_apply, inv_inv]
  calc
    _ = (atVertex (s k).val p.dst)⁻¹ *
        (atVertex (s k).val p.dst * atVertex (s a).val q.dst * (atVertex (s k).val p.dst)⁻¹) *
        atVertex (s k).val p.dst := by group
    _ = _ := by rw [← hh]; group

private theorem inner_bit {g : Γ} (h : p.aut = MulAut.conj g⁻¹) (i : Bool) :
    p.bit i = root g i := by
  by_contra hn
  have he : root g (!i) = p.bit i := by
    rw [root_not]
    cases hu : root g i <;> cases hv : p.bit i <;> simp_all
  obtain ⟨x, hx, hm, ho⟩ := independent_motion i
  have ht := p.sec_aut hx i
  rw [h, ← he, conjugate_section hx, ho, map_one] at ht
  exact hm ((p.child i).aut.injective (ht.symm.trans (map_one _).symm))

/-- For a chart of a finite-index subgroup with action `x ↦ g⁻¹ * x * g`, child `i` acts by
right conjugation by `sec g i`. -/
theorem inner_child {g : Γ} (h : p.aut = MulAut.conj g⁻¹) (i : Bool) :
    (p.child i).aut = MulAut.conj (sec g i)⁻¹ := by
  ext y : 1
  obtain ⟨x, hx, rfl⟩ := sec_surjective i y
  rw [← p.sec_aut hx, h, inner_bit h, conjugate_section hx]

/-- For a chart of a finite-index subgroup with action `x ↦ g⁻¹ * x * g`, every descendant
source obtained by appending `v` admits a chart acting by right conjugation by `atVertex g v`.
-/
theorem inner_below {g : Γ} (h : p.aut = MulAut.conj g⁻¹) (v : List Bool) :
    ∃ q : Chart D, q.src = p.src ++ v ∧ q.aut = MulAut.conj (atVertex g v)⁻¹ := by
  induction v generalizing p g with
  | nil => exact ⟨p, by simp, h⟩
  | cons i v ih =>
    obtain ⟨q, hq, he⟩ := ih (inner_child h i)
    exact ⟨q, by simpa using hq, he⟩

end Chart

end MathlibExt.GroupTheory.BinaryBranchShift
