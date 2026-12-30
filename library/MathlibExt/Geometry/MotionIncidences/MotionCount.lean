/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MotionIncidences.Quadruples
public import MathlibExt.Geometry.MotionIncidences.SliceGrid

/-!
# From ordered quadruples to affine crossings

For two equal-length segments with the same displacement, three of the
four points determine the fourth. For different displacements at equal
length, the two motion lines meet in the affine chart. The point and
surface bounds ensure that every such crossing is counted.
-/

namespace MathlibExt.Geometry.MotionIncidences

local notation "P" => EuclideanSpace ℝ (Fin 2)
local notation "Quad" => ((P × P) × (P × P))

private def Parallel (a : Quad) : Prop := a.1.1 - a.2.1 = a.1.2 - a.2.2

private theorem parallel_count (A : Finset P) (T : Finset Quad)
    (ht : T ⊆ quadruples A) (hp : ∀ a ∈ T, Parallel a) : T.card ≤ A.card ^ 3 := by
  let f := fun a : Quad => (a.1, a.2.1)
  have hm (a) (ha : a ∈ T) : f a ∈ (A ×ˢ A) ×ˢ A := by
    obtain ⟨h, h', _⟩ := mem_pairs.mp (ht ha)
    exact Finset.mem_product.mpr ⟨h, (Finset.mem_product.mp h').1⟩
  have hi : Set.InjOn f T := by
    rintro ⟨⟨p, q⟩, p', q'⟩ ha ⟨⟨u, v⟩, u', v'⟩ hb he
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj he |>.imp Prod.mk.inj id
    have hh : q - q' = q - v' := (hp _ ha).symm.trans (hp _ hb)
    rw [show q' = v' from sub_right_injective hh]
  refine (Finset.card_le_card_of_injOn f hm hi).trans ?_
  rw [Finset.card_product, Finset.card_product, pow_succ, sq]

private theorem to_edge (A : Finset P) {a : Quad} (ha : a ∈ quadruples A) (hn : ¬Parallel a) :
    (motion a.1.1 a.1.2, motion a.2.1 a.2.2) ∈ edges (motions A) := by
  obtain ⟨h, h', he⟩ := mem_pairs.mp ha
  obtain ⟨hp, hq⟩ := Finset.mem_product.mp h
  obtain ⟨hp', hq'⟩ := Finset.mem_product.mp h'
  have hk : 4 * A.card ≤ cutoff (motions A).card := by
    rw [card_motions, cutoff]
    exact Nat.mul_le_mul_left _ ((Nat.le_sqrt'.mpr le_rfl).trans (Nat.le_succ _))
  refine mem_pairs.mpr ⟨mem_motions.mpr ⟨_, hp, _, hq, rfl⟩,
    mem_motions.mpr ⟨_, hp', _, hq', rfl⟩, ?_, cross_of_dist he hn, ?_, ?_⟩
  · intro e
    have h : a.1 = a.2 := motion_injective e
    apply hn
    unfold Parallel
    simp [h]
  · rintro _ ⟨x, hx, rfl⟩ _ _
    exact (point_bound A hx).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans hk)
  · rintro _ ⟨F, d, hd, hF, hf, rfl⟩ _ _
    exact (surface_bound A hF hf.ne_zero hd).trans hk

/-- The number of equal-distance ordered quadruples on a finite planar
set is bounded by the cube of its size plus the number of ordered
crossings of its motion lines satisfying both cutoffs. -/
public theorem quadruples_le (A : Finset P) :
    (quadruples A).card ≤ A.card ^ 3 + (edges (motions A)).card := by
  classical
  rw [← Finset.card_filter_add_card_filter_not Parallel]
  refine Nat.add_le_add (parallel_count A _ (Finset.filter_subset _ _)
    (fun _ h => (Finset.mem_filter.mp h).2)) ?_
  let f := fun a : P × P => motion a.1 a.2
  apply Finset.card_le_card_of_injOn (Prod.map f f)
  · exact fun _ ha => to_edge A (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
  · exact (motion_injective.prodMap motion_injective).injOn

end MathlibExt.Geometry.MotionIncidences
