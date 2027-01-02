/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Serialization
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Board
import Mathlib.Data.List.Nodup

/-!
# Enumerating the middle vertices

Enumerate the internal links by disk and local index, and the external links by the two
ordered endpoints of a board edge and a copy bit. The endpoint numbers need not distinguish
copies: the position in the list does.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour

open Sum List

variable {V E : Type} {n : ℕ}

private theorem serialized (w : Fan.Wiring V E) (s : Fan.Site V ≃ Fin n)
    (T : List (Fan.Middle V E)) (hn : T.Nodup) (ha : ∀ i, i ∈ T) :
    Fan.Lists w n (T.map fun m => ((s (Fan.ends w m).1).val, (s (Fan.ends w m).2).val)) := by
  let e : Fin T.length ≃ Fan.Middle V E := Equiv.ofBijective T.get
    ⟨nodup_iff_injective_get.mp hn, fun i => mem_iff_get.mp (ha i)⟩
  refine ⟨s, e.symm.trans (finCongr (by rw [length_map])), fun i => ?_⟩
  rw [get_eq_getElem, getElem_map]
  have h : T[(e.symm i).val] = i := e.apply_symm_apply i
  exact congrArg (fun j => ((s (Fan.ends w j).1).val, (s (Fan.ends w j).2).val)) h

namespace Board

variable {X C : Type} (B : Board X C)

open Classical in
/-- List the sixteen internal site pairs for each entry of `T`, then two equal port pairs
for each ordered pair in `T ×ˢ T` that is a board edge, using the site labels `s`. -/
@[expose] public noncomputable def links (T : List (Node X C)) (s : Fan.Site (Node X C) → ℕ) :
    List (ℕ × ℕ) :=
  ((T ×ˢ finRange 16).map fun z =>
    (s (z.1, (Fan.internal z.2).1), s (z.1, (Fan.internal z.2).2))) ++
  ((((T ×ˢ T).filter fun e => decide (B.Edge e.1 e.2)) ×ˢ [false, true]).map fun e =>
    (s (e.1.1, Fan.port (ports e.1.1 e.1.2).1), s (e.1.2, Fan.port (ports e.1.1 e.1.2).2)))

/-- Given an enumeration of all board nodes without repetitions and a bijection from sites
to the first `n` numbers, `links` serializes the fan wiring. -/
public theorem lists_links (T : List (Node X C)) (hn : T.Nodup) (ha : ∀ u, u ∈ T)
    (s : Fan.Site (Node X C) ≃ Fin n) :
    Fan.Lists B.wiring n (B.links T (fun t => (s t).val)) := by
  classical
  let edges := (T ×ˢ T).filter fun e => decide (B.Edge e.1 e.2)
  have he : ∀ e ∈ edges, B.Edge e.1 e.2 := fun e h => of_decide_eq_true (mem_filter.mp h).2
  let typed := edges.attachWith _ he
  let ms := ((T ×ˢ finRange 16).map inl) ++ ((typed ×ˢ [false, true]).map inr)
  have hm : ms.Nodup := by
    have ht : typed.Nodup := nodup_attachWith.mpr ((hn.product hn).filter _)
    refine nodup_append.mpr ⟨(hn.product (nodup_finRange _)).map inl_injective,
      (ht.product (by decide : [false, true].Nodup)).map inr_injective, ?_⟩
    intro a h b k
    obtain ⟨_, _, rfl⟩ := mem_map.mp h
    obtain ⟨_, _, rfl⟩ := mem_map.mp k
    simp
  have hall : ∀ i, i ∈ ms := by
    rintro (⟨u, i⟩ | ⟨e, b⟩)
    · exact mem_append_left _ (mem_map.mpr
        ⟨(u, i), mem_product.mpr ⟨ha _, mem_finRange _⟩, rfl⟩)
    · have het : e ∈ typed := (mem_attachWith he e).mpr (mem_filter.mpr
        ⟨mem_product.mpr ⟨ha _, ha _⟩, decide_eq_true e.property⟩)
      exact mem_append_right _ (mem_map.mpr
        ⟨(e, b), mem_product.mpr ⟨het, by cases b <;> simp⟩, rfl⟩)
  have heq : B.links T (fun t => (s t).val) = ms.map (fun i =>
      ((s (Fan.ends B.wiring i).1).val, (s (Fan.ends B.wiring i).2).val)) := by
    have hh : edges = typed.map Subtype.val := (attachWith_map_subtype_val he).symm
    unfold links
    rw [show filter _ (T ×ˢ T) = _ from hh]
    have prod {A B : Type} (a : List A) (b : List B) : a ×ˢ b =
        a.flatMap (fun x => b.map (Prod.mk x)) := rfl
    simp only [ms, map_append, List.map_map, prod, map_flatMap, flatMap_map,
      Function.comp_def, Fan.ends, wiring]
  rw [heq]
  exact serialized B.wiring s ms hm hall

end Board

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour
