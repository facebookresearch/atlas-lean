/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Subgroups containing the alternating group

Two points are linked by a subgroup `L` of a symmetric group if they are equal or if some 3-cycle in
`L` moves both of them. If any two points are linked by `L`, then `L` contains the alternating
group.

## Main definitions

* `tri x y z`: the 3-cycle `x ↦ y ↦ z ↦ x`.
* `Linked L x y`: the points `x` and `y` are equal, or both moved by a 3-cycle in `L`.

## Main results

* `alternatingGroup_le_of_linked`: if any two points are linked, then `L` contains the alternating
  group.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SimpleIntermediateGrowth

open Equiv

variable {Ω Ω' : Type*} [DecidableEq Ω] [DecidableEq Ω']

/-- The product of swaps `(x y)` and `(y z)`, a 3-cycle when the points are distinct. -/
def tri (x y z : Ω) : Perm Ω := swap x y * swap y z

private lemma tri_inv (x y z : Ω) : (tri x y z)⁻¹ = tri z y x := by
  simp [tri, swap_comm]

/-- Conjugating `tri x y z` by `g` applies `g` to all three points. -/
lemma conj_tri (g : Perm Ω) (x y z : Ω) : g * tri x y z * g⁻¹ = tri (g x) (g y) (g z) := by
  simp only [tri, swap_apply_apply]; group

/-- If `x` differs from both `y` and `z`, rotating the triple leaves `tri x y z` unchanged. -/
lemma tri_rot {x y z : Ω} (hxy : x ≠ y) (hxz : x ≠ z) : tri x y z = tri y z x := by
  have h : swap y z * swap z x * (swap y z)⁻¹ = swap y x := by
    rw [← swap_apply_apply, swap_apply_right, swap_apply_of_ne_of_ne hxy hxz]
  have h2 : tri y z x = swap y x * swap y z := by
    rw [← h]; simp [tri]
  rw [h2, tri, swap_comm x y]

private lemma tri_apply_left {x y z : Ω} (hxy : x ≠ y) (hxz : x ≠ z) : tri x y z x = y := by
  simp [tri, swap_apply_of_ne_of_ne hxy hxz]

private lemma tri_apply_right (x y z : Ω) : tri x y z z = x := by
  simp [tri]

/-- A point outside the triple is fixed by `tri x y z`. -/
lemma tri_apply_of_ne {x y z t : Ω} (hx : t ≠ x) (hy : t ≠ y) (hz : t ≠ z) : tri x y z t = t := by
  simp [tri, swap_apply_of_ne_of_ne, hx, hy, hz]

/-- On a finite set, `tri x y z` has sign one if `x ≠ y` and `y ≠ z`. -/
lemma sign_tri [Fintype Ω] {x y z : Ω} (hxy : x ≠ y) (hyz : y ≠ z) : Perm.sign (tri x y z) = 1 := by
  simp [tri, Perm.sign_swap hxy, Perm.sign_swap hyz]

private lemma viaEmbedding_swap (f : Ω ↪ Ω') (x y : Ω) :
    (swap x y).viaEmbedding f = swap (f x) (f y) := by
  ext t : 1
  by_cases ht : t ∈ Set.range f
  · obtain ⟨t, rfl⟩ := ht
    rw [Perm.viaEmbedding_apply]
    simp only [swap_apply_def, f.injective.eq_iff]
    split_ifs <;> rfl
  · rw [Perm.viaEmbedding_apply_of_notMem _ _ _ ht, swap_apply_of_ne_of_ne]
    · rintro rfl; exact ht ⟨_, rfl⟩
    · rintro rfl; exact ht ⟨_, rfl⟩

/-- Extending `tri x y z` along an embedding applies the embedding to all three points. -/
lemma viaEmbedding_tri (f : Ω ↪ Ω') (x y z : Ω) :
    (tri x y z).viaEmbedding f = tri (f x) (f y) (f z) := by
  rw [tri, tri, ← viaEmbedding_swap, ← viaEmbedding_swap]
  exact (Perm.viaEmbeddingHom f).map_mul _ _

variable (L : Subgroup (Perm Ω))

/-- Two points are linked by `L` if they are equal or both moved by a 3-cycle in `L`. -/
def Linked (x y : Ω) : Prop := x = y ∨ ∃ z, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ tri x y z ∈ L

variable {L}

/-- If `tri x y z` lies in the subgroup, so does `tri z y x`. -/
lemma tri_mem_inv {x y z : Ω} (h : tri x y z ∈ L) : tri z y x ∈ L := by
  rw [← tri_inv]; exact L.inv_mem h

private lemma tri_mem_conj {g : Perm Ω} (hg : g ∈ L) {x y z : Ω} (h : tri x y z ∈ L) :
    tri (g x) (g y) (g z) ∈ L := by
  rw [← conj_tri]; exact L.mul_mem (L.mul_mem hg h) (L.inv_mem hg)

/- Two 3-cycles sharing the point `y` generate the 3-cycle through `x`, `y`, `z`. -/
private lemma tri_mem_of_tri_mem {x y z p q : Ω} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hyp : y ≠ p) (hxp : x ≠ p) (hzq : z ≠ q) (hyq : y ≠ q)
    (h1 : tri x y p ∈ L) (h2 : tri y z q ∈ L) : tri x y z ∈ L := by
  rcases eq_or_ne p z with rfl | hpz
  · exact h1
  rcases eq_or_ne q x with rfl | hqx
  · rwa [tri_rot hxy hxz]
  have h3 := tri_mem_conj h2 h1
  rw [tri_apply_of_ne hxy hxz hqx.symm, tri_apply_left hyz hyq] at h3
  rcases eq_or_ne p q with rfl | hpq
  · rw [tri_apply_right] at h3
    have h4 := tri_mem_inv h3
    rwa [tri_rot hxy hxz]
  · rw [tri_apply_of_ne hyp.symm hpz hpq] at h3
    have h4 := tri_mem_conj h3 h1
    rw [tri_apply_left hxz hxp, tri_apply_of_ne hxy.symm hyz hyp, tri_apply_right] at h4
    exact tri_mem_inv h4

/-- The relation of being linked by the subgroup is symmetric. -/
lemma Linked.symm {x y : Ω} (h : Linked L x y) : Linked L y x := by
  rcases h with rfl | ⟨z, hxy, hyz, hxz, h⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨z, hxy.symm, hxz, hyz, ?_⟩
    have := tri_mem_inv h
    rwa [tri_rot hyz.symm hxz.symm] at this

/-- The relation of being linked by the subgroup is transitive. -/
lemma Linked.trans {x y z : Ω} (h : Linked L x y) (h' : Linked L y z) : Linked L x z := by
  rcases eq_or_ne x z with rfl | hxz
  · exact Or.inl rfl
  rcases h with rfl | ⟨p, hxy, hyp, hxp, h⟩
  · exact h'
  rcases h' with rfl | ⟨q, hyz, hzq, hyq, h'⟩
  · exact Or.inr ⟨p, hxy, hyp, hxp, h⟩
  refine Or.inr ⟨y, hxz, hyz.symm, hxy, ?_⟩
  have := tri_mem_inv (tri_mem_of_tri_mem hxy hyz hxz hyp hxp hzq hyq h h')
  rwa [tri_rot hyz.symm hxz.symm, tri_rot hxy.symm hyz] at this

/-- Acting by a member of the subgroup preserves the link between two points. -/
lemma Linked.conj {g : Perm Ω} (hg : g ∈ L) {x y : Ω} (h : Linked L x y) :
    Linked L (g x) (g y) := by
  rcases h with rfl | ⟨z, hxy, hyz, hxz, h⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨g z, g.injective.ne hxy, g.injective.ne hyz, g.injective.ne hxz,
      tri_mem_conj hg h⟩

/-- For distinct `x`, `y`, `z` linked in succession by `L`, the cycle `tri x y z` lies in `L`. -/
lemma tri_mem_of_linked {x y z : Ω} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (h : Linked L x y) (h' : Linked L y z) : tri x y z ∈ L := by
  rcases h with rfl | ⟨p, -, hyp, hxp, h⟩
  · exact absurd rfl hxy
  rcases h' with rfl | ⟨q, -, hzq, hyq, h'⟩
  · exact absurd rfl hyz
  exact tri_mem_of_tri_mem hxy hyz hxz hyp hxp hzq hyq h h'

/-- If any two points are linked by 3-cycles in `L`, then `L` contains the alternating group. -/
theorem alternatingGroup_le_of_linked [Fintype Ω] (h : ∀ x y, Linked L x y) :
    alternatingGroup Ω ≤ L := by
  rw [← Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
  intro g hg
  obtain ⟨a, ha⟩ := hg.isCycle.nonempty_support
  have hd := hg.nodup_iff_mem_support.2 ha
  have he := hg.eq_swap_mul_swap_iff_mem_support.2 ha
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  rw [SetLike.mem_coe, he]
  exact tri_mem_of_linked hd.1.1 hd.2.1 hd.1.2 (h _ _) (h _ _)

end MathlibExt.GroupTheory.SimpleIntermediateGrowth
