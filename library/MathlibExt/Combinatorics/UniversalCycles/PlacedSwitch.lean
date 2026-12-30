/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.Transformer
import Mathlib.Data.Fintype.EquivFin

/-!
# Placing an exclusive switch at prescribed root vertices
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem fresh_extension {I P V : Type*}
    (src : I ↪ P) (dst : I ↪ V) (O : Finset V) (hroot : ∀ i, dst i ∈ O)
    (out : P ↪ {v : V // v ∉ O}) :
    ∃ g : P ↪ V, (∀ i, g (src i) = dst i) ∧ ∀ x, (∀ j, src j ≠ x) → g x ∉ O := by
  classical
  let f (x : P) := if h : ∃ j, src j = x then dst h.choose else (out x).val
  have on (i : I) : f (src i) = dst i := by
    have hi : ∃ j, src j = src i := ⟨i, rfl⟩
    simp only [f, hi, ↓reduceDIte]
    exact congrArg dst (src.injective hi.choose_spec)
  have away (x : P) (hx : ¬∃ i, src i = x) : f x = (out x).val := by simp [f, hx]
  have outO (x : P) : (out x).val ∉ O := (out x).property
  refine ⟨⟨f, ?_⟩, on, fun x hx ↦ (away x (not_exists.mpr hx)) ▸ outO x⟩
  intro a b hab
  by_cases ha : ∃ i, src i = a <;> by_cases hb : ∃ i, src i = b
  · obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    rw [on, on] at hab
    exact congrArg src (dst.injective hab)
  · obtain ⟨i, rfl⟩ := ha
    rw [on, away b hb] at hab
    exact False.elim (outO b (hab ▸ hroot i))
  · obtain ⟨i, rfl⟩ := hb
    rw [away a ha, on] at hab
    exact False.elim (outO a (hab.symm ▸ hroot i))
  · rw [away a ha, away b hb] at hab
    exact out.injective (Subtype.ext hab)

private theorem place {V : Type*} [DecidableEq V] {k : ℕ} (hk : 2 ≤ k)
    (S O : Finset V) (hs : S.card = k - 2) (hSO : S ⊆ O) (l r : Bool ↪ V)
    (hl : ∀ i, l i ∈ O ∧ l i ∉ S) (hr : ∀ j, r j ∈ O ∧ r j ∉ S) (hlr : ∀ i j, l i ≠ r j)
    (out : (Fin (2 * k) × Bool) ↪ {v : V // v ∉ O}) :
    ∃ T : Finset (Finset V), (∀ e ∈ T, ∃ v ∈ e, v ∉ O) ∧
      HasCyclePartition k (T ∪ {insert (l false) (insert (r false) S),
        insert (l true) (insert (r true) S)}) ∧
      HasCyclePartition k (T ∪ {insert (l false) (insert (r true) S),
        insert (l true) (insert (r false) S)}) := by
  classical
  obtain ⟨a, b, core, hab, ha, hb, hcore, T, hout, hp, hq⟩ := exclusive_corner_template k hk
  let E := Finset.equivOfCardEq (hcore.trans hs.symm)
  let srcCore (u : ↥core) := (u.val, false)
  let src := Sum.elim srcCore (Sum.elim (Prod.mk a) (Prod.mk b) : Bool ⊕ Bool → _)
  let dstCore (u : ↥core) := (E u).val
  let dst := Sum.elim dstCore (Sum.elim l r)
  have sci : Function.Injective srcCore := fun _ _ h ↦ Subtype.ext (congrArg Prod.fst h)
  have mk (v : Fin (2 * k)) : Function.Injective (Prod.mk v : Bool → _) :=
    fun _ _ h ↦ congrArg Prod.snd h
  have si : Function.Injective src := sci.sumElim
    ((mk a).sumElim (mk b) (fun _ _ h ↦ hab (congrArg Prod.fst h))) (fun u y ↦ by
        cases y with
        | inl i => exact fun h ↦ ha ((show u.val = a from congrArg Prod.fst h) ▸ u.property)
        | inr j => exact fun h ↦ hb ((show u.val = b from congrArg Prod.fst h) ▸ u.property))
  have dci : Function.Injective dstCore := Subtype.val_injective.comp E.injective
  have di : Function.Injective dst := dci.sumElim (l.injective.sumElim r.injective hlr)
    (fun u y ↦ by
    cases y with
    | inl i => exact fun h ↦ (hl i).2 ((show (E u).val = l i from h) ▸ (E u).property)
    | inr j => exact fun h ↦ (hr j).2 ((show (E u).val = r j from h) ▸ (E u).property))
  obtain ⟨g, on, away⟩ := fresh_extension (⟨src, si⟩ : _ ↪ _) ⟨dst, di⟩ O (fun i ↦ by
    rcases i with u | (u | u)
    · exact hSO (E u).property
    · exact (hl u).1
    · exact (hr u).1) out
  have ga (i : Bool) : g (a, i) = l i := on (Sum.inr (Sum.inl i))
  have gb (j : Bool) : g (b, j) = r j := on (Sum.inr (Sum.inr j))
  have gs (u : ↥core) : g (u.val, false) = (E u).val := on (Sum.inl u)
  have coreImg : (core.image (fun u ↦ (u, false))).image g = S := by
    rw [Finset.image_image]
    ext x
    constructor
    · intro h
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
      change g (u, false) ∈ S
      rw [gs ⟨u, hu⟩]
      exact (E ⟨u, hu⟩).property
    · intro hx
      let u := E.symm ⟨x, hx⟩
      exact Finset.mem_image.mpr ⟨u.val, u.property,
        (gs u).trans (congrArg Subtype.val (E.apply_symm_apply _))⟩
  refine ⟨T.image (Finset.image g), ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨v, hv, hvo⟩ := hout z hz
    refine ⟨g v, Finset.mem_image_of_mem _ hv, away v ?_⟩
    intro u heq
    apply hvo
    have eq := congrArg Prod.fst heq
    rcases u with u | (i | j)
    · exact eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem u.property)
    · exact eq ▸ Finset.mem_insert_self _ _
    · exact eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · simpa only [Finset.image_union, Finset.image_insert, Finset.image_singleton, ga, gb, coreImg]
      using cycle_partition_image hp g
  · simpa only [Finset.image_union, Finset.image_insert, Finset.image_singleton, ga, gb, coreImg]
      using cycle_partition_image hq g

/-- **Fresh exclusive corner switch.** In an infinite vertex set, let $S$ be a core of
$k-2$ vertices for $k\ge2$, with four distinct left and right choices outside it. For any
finite forbidden set $O$ containing the roots there is a common auxiliary family such that
each edge has a vertex outside $O$ and adjoining either diagonal of corners gives an exact
tight double-cycle decomposition.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: transformers; rooted switch)][glockKuhnLoOsthus2023]. -/
public theorem fresh_exclusive_corner {V : Type*} [Infinite V] [DecidableEq V] {k : ℕ} (hk : 2 ≤ k)
    (S O : Finset V) (hs : S.card = k - 2) (hSO : S ⊆ O) (l r : Bool ↪ V)
    (hl : ∀ i, l i ∈ O ∧ l i ∉ S) (hr : ∀ j, r j ∈ O ∧ r j ∉ S) (hlr : ∀ i j, l i ≠ r j) :
    ∃ T : Finset (Finset V), (∀ e ∈ T, ∃ v ∈ e, v ∉ O) ∧
      HasCyclePartition k (T ∪ {insert (l false) (insert (r false) S),
        insert (l true) (insert (r true) S)}) ∧
      HasCyclePartition k (T ∪ {insert (l false) (insert (r true) S),
        insert (l true) (insert (r false) S)}) := by
  classical
  let inst : Infinite {v : V // v ∉ O} := O.finite_toSet.infinite_compl.to_subtype
  let first := (Fintype.equivFin (Fin (2 * k) × Bool)).toEmbedding.trans Fin.valEmbedding
  exact place hk S O hs hSO l r hl hr hlr (first.trans (Infinite.natEmbedding _))

end MathlibExt.Combinatorics.UniversalCycles
