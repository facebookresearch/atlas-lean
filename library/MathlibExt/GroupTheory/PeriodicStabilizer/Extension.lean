/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicStabilizer.Step
public import MathlibExt.GroupTheory.PeriodicStabilizer.Girth

/-!
# Covering one more element

For a countable group with a finite malnormal subgroup without
involutions, fix an involution outside the subgroup. One can embed the
group in another countable group and enlarge the subgroup, preserving
these properties, so that a prescribed element belongs to the subgroup
or to the double coset of the involution.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.PeriodicStabilizer

open DoubleCoset

variable {G Q : Type} [gg : Group G] [Group Q] {M : Subgroup G} {P : Subgroup Q}
  {t w y : G} {φ : G →* Q}

/-- By `DoubleCoset.eq`, an equality of double cosets persists under
a homomorphism and enlargement of the image subgroup. -/
theorem map_cosets (le : M.map φ ≤ P) (e : mk M M w = mk M M y) :
    mk P P (φ w) = mk P P (φ y) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.eq.mp e
  exact DoubleCoset.eq.mpr ⟨_, le ⟨a, ha, rfl⟩, _, le ⟨b, hb, rfl⟩, by rw [map_mul, map_mul]⟩

/-- Covering persists under a homomorphism and enlargement of the
image subgroup, by `DoubleCoset.eq`. -/
theorem Covered.map (h : Covered M t w) (le : M.map φ ≤ P) :
    Covered P (φ t) (φ w) :=
  h.imp (fun hw => le (Subgroup.mem_map_of_mem _ hw)) (map_cosets le)

private theorem exchange (e : mk M M w = mk M M y) (h : CanCover M t y) :
    CanCover M t w := by
  obtain ⟨Q, _, _, φ, P, fin, inj, le, mal, odd, hy⟩ := h
  refine ⟨Q, _, inferInstance, φ, P, fin, inj, le, mal, odd, ?_⟩
  have eq := (map_cosets le e).symm
  rcases hy with hy | hy
  · obtain ⟨a, ha, b, hb, he⟩ := DoubleCoset.eq.mp eq
    exact .inl (he.symm ▸ P.mul_mem (P.mul_mem ha hy) hb)
  exact .inr (hy.trans eq)

/-- In a countable group with a finite malnormal subgroup without
involutions, any element can be covered in an extension relative to
a self-inverse element outside the subgroup. -/
theorem extend [Countable G] [Finite M] (mal : MalnormalIn ⊤ M)
    (odd : ∀ x ∈ M, x * x = 1 → x = 1) (inv : t⁻¹ = t) (ht : t ∉ M) (w : G) :
    CanCover M t w := by
  by_cases h : Covered M t w
  · exact ⟨G, _, inferInstance, MonoidHom.id _, M, inferInstance,
      Function.injective_id, le_of_eq M.map_id, mal, odd, h⟩
  obtain ⟨y, e, s⟩ := choose_sides mal inv ht (fun m => h (.inl m)) (fun d => h (.inr d))
  obtain ⟨B, bg, bf, k, u, v, ki, bo, hu, hv, ne, ni, short⟩ :=
    finite_girth M fun x eq => Subtype.ext (odd x x.property (congrArg Subtype.val eq))
  let K : Bool → Type := fun i => cond i B G
  let groups : ∀ i, Group (K i) := Bool.rec (motive := fun i => Group (K i)) gg bg
  let count : Countable (K false) := inferInstanceAs (Countable G)
  let fin : Finite (K true) := bf
  exact exchange e (adjoin_square (K := K) (M := M) (k := k) (u := u) (v := v)
    mal s ki bo hu hv ne ni short)

end MathlibExt.GroupTheory.PeriodicStabilizer
