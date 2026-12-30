/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.PairedPacking
public import MathlibExt.Combinatorics.UniversalCycles.LinkLift

/-!
# Converting paired path partitions into cycles with two exterior centers
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem cone_eq {V : Type*} [DecidableEq V] {U e f : Finset V} {x y : V}
    (outside : x ∉ U) (eu : e ⊆ U) (fu : f ⊆ U) (eq : insert x e = insert y f) : x = y ∧ e = f := by
  have xy : x = y := (Finset.mem_insert.mp (eq ▸ Finset.mem_insert_self x e)).resolve_right
    (fun h ↦ outside (fu h))
  subst y
  have remove := congrArg (fun s : Finset V ↦ s.erase x) eq
  rw [Finset.erase_insert (fun h ↦ outside (eu h)),
    Finset.erase_insert (fun h ↦ outside (fu h))] at remove
  exact ⟨rfl, remove⟩

/- **Two opposite exterior centers realize a paired path partition.** For $r>0$, let
$H$ be a family of $r$-sets on $U$ with a paired partition into paths with $r+1$ edges.
For distinct $x,y$ outside $U$, both complete cones on $H$, at $x$ and at $y$, together
partition into tight cycles of length $2(r+1)$. Every edge in this partition contains
exactly one of the two centers and no edge is wholly inner. The equality of covered
faces between the two path orientations is required for the collection, not row by row.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(tight cycles; exact two-center paired lifting derived here)][glockJoosKuhnOsthus2020]. -/
private theorem paired_two_exterior_lift {V : Type*} [DecidableEq V] {r : ℕ} (hr : 0 < r)
    (U : Finset V) (H : Finset (Finset V)) (inside : H ⊆ U.powersetCard r)
    (part : HasPairedPathPartition r H) (x y : V) (xy : x ≠ y) (xu : x ∉ U) (yu : y ∉ U) :
    let G := H.image (insert x) ∪ H.image (insert y)
    HasCyclePartition (r + 1) G ∧ ∀ e ∈ G, (e \ U = {x} ∨ e \ U = {y}) := by
  classical
  intro G
  obtain ⟨C, swap, rows⟩ := part
  let faces (w : ↥C) (z : Bool) := pathCopy r (r + 1) (w.val z)
  let center (b : Bool) := if b then y else x
  have member {w : ↥C} {z} {e} (h : e ∈ faces w z) : e ∈ H :=
    (rows z).2 ▸ Finset.mem_biUnion.mpr ⟨w.val, w.property, h⟩
  have lies {w : ↥C} {z} {e} (h : e ∈ faces w z) : e ⊆ U := (Finset.mem_powersetCard.mp
    (inside (member h))).1
  have centOut (z) : center z ∉ U := by cases z <;> assumption
  have centInj : Function.Injective center := by
    intro a b h; cases a <;> cases b <;> first | rfl | exact (xy h).elim | exact (xy h.symm).elim
  let fan (w : ↥C) (z : Bool) := (faces w z).image (insert (center z))
  let tile (w : ↥C) := fan w false ∪ fan w true
  have tagged {w : ↥C} {e} (he : e ∈ tile w) : ∃ z, e ∈ fan w z :=
    (Finset.mem_union.mp he).elim (fun h ↦ ⟨false, h⟩) (fun h ↦ ⟨true, h⟩)
  have covered : Finset.univ.biUnion tile = G := by
    ext e
    constructor
    · intro h; obtain ⟨w, _, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨z, u, hu, eq⟩ := (show ∃ z u, u ∈ faces w z ∧ insert (center z) u = e from by
        obtain ⟨z, hz⟩ := tagged h; obtain ⟨u, hu, eq⟩ := Finset.mem_image.mp hz
        exact ⟨z, u, hu, eq⟩)
      have hit := eq ▸ Finset.mem_image_of_mem (insert (center z)) (member hu)
      cases z <;> first | exact Finset.mem_union_left _ hit | exact Finset.mem_union_right _ hit
    · intro h
      have back (z : Bool) (hz : e ∈ H.image (insert (center z))) :
          e ∈ Finset.univ.biUnion tile := by
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨w, hw, fw⟩ := Finset.mem_biUnion.mp ((rows z).2.symm ▸ hf)
        refine Finset.mem_biUnion.mpr ⟨⟨w, hw⟩, Finset.mem_univ _, ?_⟩
        have hit := Finset.mem_image_of_mem (insert (center z)) fw
        cases z <;> first | exact Finset.mem_union_left _ hit | exact Finset.mem_union_right _ hit
      exact (Finset.mem_union.mp h).elim (back false) (back true)
  constructor
  · rw [← covered]; apply cycle_partition_union
    · intro i _ j _ ne; apply Finset.disjoint_left.mpr; intro e hi hj
      obtain ⟨a, ha⟩ := tagged hi; obtain ⟨b, hb⟩ := tagged hj
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨t, ht, eq⟩ := Finset.mem_image.mp hb
      obtain ⟨cab, ts⟩ := cone_eq (centOut b) (lies ht) (lies hs) eq
      have ba := centInj cab; subst b
      exact Finset.disjoint_left.mp ((rows a).1 i.property j.property (fun h ↦ ne (Subtype.ext h)))
        hs (ts ▸ ht)
    · intro w _
      have support (j) : w.val false j ∈ U := by
        obtain ⟨s, he, hv⟩ := link_path_vertex_in_face hr (w.val false) j; exact lies (w := w) he hv
      obtain ⟨b, f, other, eq⟩ := close_link_path hr (w.val false) x y xy
        (fun j h ↦ xu (h ▸ support j)) (fun j h ↦ yu (h ▸ support j))
      have same : b = w.val true := Function.Embedding.ext (fun j ↦
        (other j).trans ((swap w.val w.property j).symm))
      rw [same] at eq
      exact ⟨{f}, by simp, (Finset.singleton_biUnion ..).trans eq⟩
  · intro e he
    have side {z : V} (out : z ∉ U) (h : e ∈ H.image (insert z)) : e \ U = {z} := by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
      have inc := (Finset.mem_powersetCard.mp (inside hs)).1
      ext v; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; grind
    exact (Finset.mem_union.mp he).elim (fun h ↦ Or.inl (side xu h)) (fun h ↦ Or.inr (side yu h))

/-- **Zero-inner-cost bulk over disjoint exterior pairs.** For $r>0$, give each of finitely
many disjoint pairs of exterior centers a family of $r$-sets on the same inner set $U$.
If each such family has a paired path partition, the union of both cones for every pair
partitions into tight cycles of length $2(r+1)$. Every used edge has a singleton exterior
part. The inner faces may repeat across an arbitrary number of distinct pairs.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight cycles; simultaneous
pairing of exterior links)][glockJoosKuhnOsthus2020]. -/
public theorem disjoint_exterior_pairs_lift {I V : Type*} [Fintype I] [DecidableEq V] {r : ℕ}
    (hr : 0 < r) (U : Finset V) (x : I × Bool ↪ V) (out : ∀ i, x i ∉ U)
    (H : I → Finset (Finset V))
    (sub : ∀ i, H i ⊆ U.powersetCard r) (pairs : ∀ i, HasPairedPathPartition r (H i)) :
    let G := Finset.univ.biUnion fun i ↦ (H i).image (insert (x (i, false))) ∪
      (H i).image (insert (x (i, true)))
    HasCyclePartition (r + 1) G ∧ (∀ e ∈ G, (e \ U).card = 1) ∧
      Disjoint G (U.powersetCard (r + 1)) := by
  classical
  intro G
  have both (i : I) := paired_two_exterior_lift hr U (H i) (sub i) (pairs i) (x (i, false))
    (x (i, true)) (fun eq ↦ Bool.false_ne_true (congrArg Prod.snd (x.injective eq))) (out _) (out _)
  have mark (i : I) (e : Finset V) (h : e ∈ (H i).image (insert (x (i, false))) ∪
      (H i).image (insert (x (i, true)))) : ∃ b : Bool, e \ U = {x (i, b)} :=
    ((both i).2 e h).elim (fun he ↦ ⟨false, he⟩) (fun he ↦ ⟨true, he⟩)
  have once {e} (he : e ∈ G) : (e \ U).card = 1 := by
    obtain ⟨i, _, h⟩ := Finset.mem_biUnion.mp he; obtain ⟨b, eq⟩ := mark i e h
    rw [eq, Finset.card_singleton]
  refine ⟨cycle_partition_union Finset.univ _ ?_ (fun i _ ↦ (both i).1), fun _ h ↦ once h,
    Finset.disjoint_left.mpr fun e he hi ↦ ?_⟩
  · intro i _ j _ ne; apply Finset.disjoint_left.mpr; intro e hi hj
    obtain ⟨a, ha⟩ := mark i e hi; obtain ⟨b, hb⟩ := mark j e hj
    exact ne (congrArg Prod.fst (x.injective (Finset.singleton_inj.mp (ha.symm.trans hb))))
  · have eq := once he
    rw [Finset.sdiff_eq_empty_iff_subset.mpr (Finset.mem_powersetCard.mp hi).1,
      Finset.card_empty] at eq
    omega

end MathlibExt.Combinatorics.UniversalCycles
