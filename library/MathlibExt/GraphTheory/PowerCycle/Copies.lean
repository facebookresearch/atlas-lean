/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PowerCycle.Signatures
public import Mathlib.Combinatorics.SimpleGraph.Density
import Mathlib.Data.Fintype.Card

/-!
# Copying the edges meeting a vertex set

Use ordered edges throughout; both orientations of each edge are counted. Vertices in a
specified pool have just one copy. For all other vertices the second coordinate specifies
their copy. The bound on the order permits the replacement of all short circuits.
-/

@[expose] public section

open SimpleGraph Finset

namespace MathlibExt.GraphTheory.PowerCycle

universe u
variable {V : Type u} {G : SimpleGraph V} {Y U C K J E : Finset V} {m B N : ℕ}

/-- No circuit in `G` has length a power of two with exponent at least `N`. -/
def Avoids (G : SimpleGraph V) (N : ℕ) : Prop :=
  ∀ j ≥ N, ¬Circuit G (2 ^ j)

open Classical in
/-- Number of ordered adjacent pairs with both endpoints in `Y`, using `SimpleGraph.interedges`. -/
noncomputable def size (G : SimpleGraph V) (Y : Finset V) : ℕ :=
  (G.interedges Y Y).card

variable [DecidableEq V]

open Classical in
/-- The ordered edges on `Y` meeting `U`. -/
noncomputable def incident (G : SimpleGraph V) (Y U : Finset V) : Finset (V × V) :=
  G.interedges Y Y \ G.interedges (Y \ U) (Y \ U)

/-- Membership in `incident` in terms of adjacency and the two endpoint conditions. -/
@[simp] theorem mem_incident {x y : V} : (x, y) ∈ incident G Y U ↔
    x ∈ Y ∧ y ∈ Y ∧ G.Adj x y ∧ (x ∈ U ∨ y ∈ U) := by
  classical
  simp only [incident, mem_sdiff, mk_mem_interedges_iff]
  tauto

/-- Removing `U` loses precisely the ordered edges in `incident`, by
`Finset.card_sdiff_add_card_eq_card` and `SimpleGraph.interedges_mono`. -/
theorem size_remove (G : SimpleGraph V) (Y U : Finset V) :
    size G (Y \ U) + (incident G Y U).card = size G Y := by
  classical
  rw [add_comm]
  exact card_sdiff_add_card_eq_card (G.interedges_mono sdiff_subset sdiff_subset)

private noncomputable def copies (C K : Finset V) (m : ℕ) : Finset (V × ℕ) :=
  (C ×ˢ range m) ∪ (K ×ˢ {0})

private theorem order (hd : Disjoint C K) (m : ℕ) :
    (copies C K m).card = C.card * m + K.card := by
  unfold copies
  rw [card_union_of_disjoint, card_product, card_product, card_singleton, card_range, mul_one]
  exact disjoint_left.mpr fun _ h g => disjoint_left.mp hd (mem_product.mp h).1 (mem_product.mp g).1

private def glued (G : SimpleGraph V) (U J C K : Finset V) (m : ℕ) :
    SimpleGraph (copies C K m) where
  Adj a b := G.Adj a.val.1 b.val.1 ∧ (a.val.1 ∈ U ∨ b.val.1 ∈ U) ∧
    (a.val.1 ∈ J ∨ b.val.1 ∈ J ∨ a.val.2 = b.val.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.1.symm, by rcases h.2.2 with h | h | h <;> simp [h]⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private theorem project (hd : Disjoint C J) (hk : K ⊆ J) (he : Disjoint C E)
    (hj : Disjoint E J) (hs : Safe G J E B) (hb : C.card * m + K.card ≤ B)
    (hf : Avoids G N) : Avoids (glued G U J C K m) N := by
  classical
  let A := ↥(copies C K m)
  let f : A → V := fun a => a.val.1
  let i : A → ℕ := fun a => a.val.2
  have no (a : A) : f a ∉ E := by
    rcases mem_union.mp a.property with h | h
    · exact disjoint_left.mp he (mem_product.mp h).1
    · exact disjoint_left.mp hj.symm (hk (mem_product.mp h).1)
  have zero (a : A) (h : f a ∈ J) : i a = 0 := by
    rcases mem_union.mp a.property with h' | h'
    · exact (disjoint_left.mp hd (mem_product.mp h').1 h).elim
    · exact mem_singleton.mp (mem_product.mp h').2
  intro j hN cyc
  have bound : 2 ^ j ≤ B := by
    obtain ⟨a, l, -, dl, hl⟩ := cyc
    have h := (a :: l).toFinset.card_le_univ
    rw [List.toFinset_card_of_nodup dl, List.length_cons, hl, Fintype.card_coe,
      order (hd.mono_right hk)] at h
    exact h.trans hb
  refine hf j hN (hs (H := glued G U J C K m) f (fun _ _ h => h.1) no ?_ ?_ _ bound cyc)
  · intro a b ha eq
    exact Subtype.ext (Prod.ext eq ((zero a ha).trans (zero b (eq ▸ ha)).symm))
  · intro l hc dl hl
    have hi : (l.map i).IsChain Eq := by
      apply (List.isChain_map i).mpr
      exact hc.imp_of_mem_imp fun a b ha hb h =>
        (h.2.2.resolve_left (hl a ha)).resolve_left (hl b hb)
    have same := List.isChain_iff_pairwise.mp hi
    refine (List.nodup_map_iff_inj_on dl).mpr fun a ha b hb eq => Subtype.ext (Prod.ext eq ?_)
    exact same.forall_of_forall (fun _ _ => rfl) (List.mem_map_of_mem ha) (List.mem_map_of_mem hb)

private theorem count (hu : U ⊆ C) (hd : Disjoint C J) (hk : K ⊆ J)
    (hn : ∀ x ∈ U, ∀ y ∈ Y, G.Adj x y → y ∈ C ∨ y ∈ K) (m : ℕ) :
    (incident G Y U).card * m ≤ size (glued G U J C K m) univ := by
  classical
  let A := ↥(copies C K m)
  let readIndex (e : A × A) : (V × V) × ℕ :=
    ((e.1.val.1, e.2.val.1), if e.1.val.1 ∈ U then e.1.val.2 else e.2.val.2)
  conv_lhs => rw [← card_range m, ← card_product]
  refine card_le_card_of_surjOn readIndex ?_
  rintro ⟨⟨x, y⟩, i⟩ h
  obtain ⟨hxy, hi⟩ := mem_product.mp h
  obtain ⟨hx, hy, hxy, hU⟩ := mem_incident.mp hxy
  have hx' : x ∈ C ∨ x ∈ K := hU.elim (fun g => .inl (hu g)) (fun g => hn y g x hx hxy.symm)
  have hy' : y ∈ C ∨ y ∈ K := hU.elim (fun g => hn x g y hy hxy) (fun g => .inl (hu g))
  let idx (a : V) := if a ∈ J then 0 else i
  have mem (a : V) (ha : a ∈ C ∨ a ∈ K) : (a, idx a) ∈ copies C K m := by
    rcases ha with g | g
    · exact mem_union_left _ (mem_product.mpr ⟨g, by simpa [idx, disjoint_left.mp hd g] using hi⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨g, by simp [idx, hk g]⟩)
  refine ⟨(⟨_, mem x hx'⟩, ⟨_, mem y hy'⟩), ((glued G U J C K m).mk_mem_interedges_iff).mpr
    ⟨mem_univ _, mem_univ _, hxy, hU, ?_⟩, ?_⟩
  · change x ∈ J ∨ y ∈ J ∨ idx x = idx y
    unfold idx
    split_ifs <;> simp_all
  · by_cases h : x ∈ U
    · simp [readIndex, h, idx, disjoint_left.mp hd (hu h)]
    · simp [readIndex, h, idx, disjoint_left.mp hd (hu (hU.resolve_left h))]

/-- For a Boolean-colored graph satisfying `Avoids G N` and `Safe G J E B` with `E`
disjoint from `J`, take `U ⊆ C`, `K ⊆ J` such that `C` misses `J` and `E` and `C ∪ K`
contains every neighbor of `U` in `Y`. If `m |C| + |K| ≤ B`, there is a two-colorable
graph with the same avoidance condition and a vertex set of that size with at least
`m` times as many ordered edges as meet `U` in `Y`. -/
theorem copy_edges (hu : U ⊆ C) (hd : Disjoint C J) (hk : K ⊆ J)
    (hn : ∀ x ∈ U, ∀ y ∈ Y, G.Adj x y → y ∈ C ∨ y ∈ K)
    (he : Disjoint C E) (hj : Disjoint E J) (hs : Safe G J E B)
    (hb : C.card * m + K.card ≤ B) (hf : Avoids G N)
    (col : V → Bool) (hc : ∀ x y, G.Adj x y → col x ≠ col y) :
    ∃ (A : Type u) (H : SimpleGraph A) (S : Finset A) (d : A → Bool),
      (∀ x y, H.Adj x y → d x ≠ d y) ∧ Avoids H N ∧ S.card = C.card * m + K.card ∧
        (incident G Y U).card * m ≤ size H S := by
  classical
  refine ⟨_, glued G U J C K m, univ, fun a => col a.val.1, fun _ _ h => hc _ _ h.1,
    project hd hk he hj hs hb hf, ?_, count hu hd hk hn m⟩
  rw [card_univ, Fintype.card_coe, order (hd.mono_right hk)]

end MathlibExt.GraphTheory.PowerCycle
