/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.Roster
public import MathlibExt.Combinatorics.UniversalCycles.SlotPath
public import MathlibExt.Combinatorics.UniversalCycles.Occurrences
import Mathlib.Data.Fintype.Sum

/-!
# An exclusive transformer between disjoint equal-degree families
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private abbrev clock {I : Type*} {k : ℕ} (p : Bool × (I × Fin k)) : ℕ :=
  if p.1 then k + p.2.2.val else p.2.2.val

private def tick {I : Type*} {k : ℕ} (n : Fin 2) (p : Bool × (I × Fin k)) : I × Fin (2 * k + 1) :=
  (p.2.1, ⟨clock p + n.val, by
    have h := p.2.2.isLt; have hn := n.isLt; dsimp [clock]; split_ifs <;> omega⟩)

private theorem tick_inj {I : Type*} {k : ℕ} (n : Fin 2) :
    Function.Injective (tick (I := I) (k := k) n) := by
  rintro ⟨b, i, j⟩ ⟨c, l, s⟩ h
  have hil : i = l := congrArg Prod.fst h
  have ht := congrArg (fun p : I × Fin (2 * k + 1) ↦ p.2.val) h
  have hj := j.isLt
  have hs := s.isLt
  change (if b then k + j.val else j.val) + n.val = (if c then k + s.val else s.val) + n.val at ht
  cases b <;> cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht
  · exact Prod.ext rfl (Prod.ext hil (show j = s from Fin.ext (by omega)))
  · omega
  · omega
  · exact Prod.ext rfl (Prod.ext hil (show j = s from Fin.ext (by omega)))

private theorem timeline (I : Type*) [Fintype I] [DecidableEq I] (k : ℕ) (hk : 0 < k) :
    let M := Finset.univ.filter fun p : I × Fin (2 * k + 1) ↦ 0 < p.2.val ∧ p.2.val < 2 * k
    (Finset.univ.image (tick (I := I) (k := k) 0) = M ∪ Finset.univ.image (fun i : I ↦ (i, 0))) ∧
    (Finset.univ.image (tick (I := I) (k := k) 1) = M ∪
      Finset.univ.image (fun i : I ↦ (i, Fin.last (2 * k)))) := by
  have ofTime (i : I) (t : ℕ) (ht : t < 2 * k) :
      ∃ p : Bool × (I × Fin k), p.2.1 = i ∧ clock p = t := by
    by_cases h : t < k
    · exact ⟨(false, i, ⟨t, h⟩), rfl, rfl⟩
    · exact ⟨(true, i, ⟨t - k, by omega⟩), rfl, by dsimp [clock]; omega⟩
  constructor <;> ext ⟨i, t⟩
  all_goals
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_filter]
  · constructor
    · rintro ⟨⟨b, l, j⟩, he⟩
      have hh := congrArg (fun p : I × Fin (2 * k + 1) ↦ p.2.val) he
      have hj := j.isLt
      by_cases hz : t.val = 0
      · exact Or.inr ⟨i, Prod.ext rfl (Fin.ext hz.symm)⟩
      · exact Or.inl ⟨by omega, by cases b <;> dsimp [tick, clock] at hh <;> omega⟩
    · intro h
      have ht : t.val < 2 * k := h.elim And.right (fun ⟨_, he⟩ ↦ by
        have h₁ := congrArg (fun z : I × Fin (2 * k + 1) ↦ z.2.val) he; dsimp at h₁; omega)
      obtain ⟨p, hp, hh⟩ := ofTime i t.val ht
      exact ⟨p, Prod.ext hp (Fin.ext (by change clock p + 0 = _; omega))⟩
  · constructor
    · rintro ⟨⟨b, l, j⟩, he⟩
      have hh := congrArg (fun p : I × Fin (2 * k + 1) ↦ p.2.val) he
      have hj := j.isLt
      by_cases hl : t.val = 2 * k
      · exact Or.inr ⟨i, Prod.ext rfl (Fin.ext hl.symm)⟩
      · exact Or.inl ⟨by cases b <;> dsimp [tick, clock] at hh <;> omega,
          by have ht := t.isLt; omega⟩
    · intro h
      have ht := t.isLt
      have hpos : 0 < t.val := h.elim And.left (fun ⟨_, he⟩ ↦ by
        have h₁ := congrArg (fun z : I × Fin (2 * k + 1) ↦ z.2.val) he; dsimp at h₁; omega)
      obtain ⟨p, hp, hh⟩ := ofTime i (t.val - 1) (by omega)
      exact ⟨p, Prod.ext hp (Fin.ext (by change clock p + 1 = t.val; omega))⟩

private theorem restricted_image {I V : Type*} [Fintype I] [DecidableEq V] (P : I → Prop)
    [DecidablePred P] (f : I → V) :
    Finset.univ.image (fun p : {i // P i} ↦ f p.val) = (Finset.univ.filter P).image f := by
  ext v
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, h⟩ ↦ ⟨i, i.property, h⟩, fun ⟨i, h, e⟩ ↦ ⟨⟨i, h⟩, e⟩⟩

/-- **Exclusive transformation of equal-degree families.** Let $A, B$ be disjoint finite
families of $k$-sets, with $k\ge2$, on an infinite vertex set. Suppose they have equal
degrees at every vertex. For every finite forbidden set $O$ there is a finite auxiliary
family $T$ with a vertex outside $O$ in each edge such that $T\cup A$ and $T\cup B$ both
have exact partitions into tight cycles of length $2k$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: transformers; equal-degree switch construction for tight cycles)][glockKuhnLoOsthus2023]. -/
public theorem equal_degree_transformer {V : Type*} [Infinite V] [DecidableEq V] {k : ℕ}
    (hk : 2 ≤ k) (A B : Finset (Finset V)) (ha : ∀ e ∈ A, e.card = k) (hb : ∀ e ∈ B, e.card = k)
    (hd : Disjoint A B) (hdeg : ∀ v, (A.filter (v ∈ ·)).card = (B.filter (v ∈ ·)).card)
    (O : Finset V) : ∃ T : Finset (Finset V), (∀ e ∈ T, ∃ v ∈ e, v ∉ O) ∧
      HasCyclePartition k (T ∪ A) ∧ HasCyclePartition k (T ∪ B) := by
  classical
  obtain ⟨r, b, ρ, hr, hb, hcount⟩ := equal_degree_rows (by omega) A B ha hb hdeg
  let I := ↥A
  let J := I × Fin k
  let U := I × Fin (2 * k + 1)
  let used := O ∪ (A ∪ B).biUnion id
  let inst : Infinite {v : V // v ∉ used} := used.finite_toSet.infinite_compl.to_subtype
  let E := (Fintype.equivFin (J ⊕ (J × Fin (k - 1)))).toEmbedding.trans Fin.valEmbedding
  let new := (E.trans (Infinite.natEmbedding {v : V // v ∉ used})).trans
    (Function.Embedding.subtype (· ∉ used))
  have outside (i : J ⊕ (J × Fin (k - 1))) : new i ∉ used :=
    (Infinite.natEmbedding {v : V // v ∉ used} (E i)).property
  let z : J ↪ V := Function.Embedding.inl.trans new
  let stock (p : J) := Finset.univ.image fun j : Fin (k - 1) ↦ new (.inr (p, j))
  have hzout (i : J) : z i ∉ O := fun h ↦ outside (.inl i) (Finset.mem_union_left _ h)
  have rOld (i : I) (j : Fin k) : r i j ∈ used := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨i.val, Finset.mem_union_left _ i.property,
      hr i ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
  have bOld (i : I) (j : Fin k) : b i j ∈ used := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨(ρ i).val, Finset.mem_union_right _ (ρ i).property,
      hb i ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
  have zr (p : J) (i : I) (j : Fin k) : z p ≠ r i j := fun h ↦ outside (.inl p) (h.symm ▸ rOld i j)
  have zb (p : J) (i : I) (j : Fin k) : z p ≠ b i j := fun h ↦ outside (.inl p) (h.symm ▸ bOld i j)
  obtain ⟨C, h0, he, huniq, hfresh, hvals, hstep⟩ := buffered_row_states (by omega) r b z zr zb
    (fun i j h ↦ Subtype.ext (by simpa only [hr] using h)) (fun i j h ↦ ρ.injective
      (Subtype.ext (by simpa only [hb] using h))) (fun i j h ↦ Finset.disjoint_left.mp hd i.property
          ((by simpa only [hr, hb] using h : i.val = (ρ j).val).symm ▸ (ρ j).property))
  let center (u : U) := C u.1 u.2.val
  have ci : Function.Injective center := fun ⟨i, t⟩ ⟨j, l⟩ h ↦ by
    obtain ⟨a, b⟩ := huniq i j t.val l.val (by have hh := t.isLt; omega)
      (by have hh := l.isLt; omega) h
    exact Prod.ext a (Fin.ext b)
  let L := used ∪ Finset.univ.image z
  let zz (p : J) : ↥L :=
    ⟨z p, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))⟩
  let rr (p : J) : ↥L := ⟨r p.1 p.2, Finset.mem_union_left _ (rOld ..)⟩
  let bb (p : J) : ↥L := ⟨b p.1 p.2, Finset.mem_union_left _ (bOld ..)⟩
  let j₀ : Fin (k - 1) := ⟨0, by omega⟩
  have separate (p : J) : Disjoint (stock p) L := by
    apply Finset.disjoint_left.mpr
    intro x hx hL
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    rcases Finset.mem_union.mp hL with h | h
    · exact outside _ h
    · obtain ⟨i, _, he⟩ := Finset.mem_image.mp h
      exact Sum.inl_ne_inr (new.injective he)
  have tag (p : J) : new (.inr (p, j₀)) ∈ stock p := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have si : Function.Injective stock := by
    intro p p' h
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp (h ▸ tag p)
    exact congrArg Prod.fst (Sum.inr.inj (new.injective he.symm))
  have centerSub (u : U) : center u ⊆ L := by
    intro x hx
    obtain ⟨j, h | h | h⟩ := hvals u.1 u.2.val x hx
    · exact h ▸ (rr (u.1, j)).property
    · exact h ▸ (zz (u.1, j)).property
    · exact h ▸ (bb (u.1, j)).property
  let store (s : J × ↥L) := insert s.2.val (stock s.1)
  have clear (p : J) (v : ↥L) : v.val ∉ stock p := fun h ↦
    Finset.disjoint_left.mp (separate p) h v.property
  have sti : Function.Injective store := by
    intro a b h
    have hm : a.2.val ∈ store b := h ▸ (show a.2.val ∈ store a from Finset.mem_insert_self _ _)
    have hv : a.2 = b.2 := Subtype.ext ((Finset.mem_insert.mp hm).resolve_right (clear _ _))
    have er (s : J × ↥L) : (store s).erase s.2.val = stock s.1 := Finset.erase_insert (clear _ _)
    apply Prod.ext (si ?_) hv
    rw [← er a, ← er b, h, hv]
  let enc : (U ⊕ J × ↥L) ↪ Finset V := ⟨Sum.elim center store, ci.sumElim sti (fun u p he ↦
    Finset.disjoint_left.mp (separate p.1) (tag p.1) (centerSub u
      (he.symm ▸ (show new (.inr (p.1, j₀)) ∈ store p from Finset.mem_insert_of_mem (tag _)))))⟩
  let before := tick (I := I) (k := k) 0
  let after := tick (I := I) (k := k) 1
  let start := Finset.univ.image (fun i : I ↦ (i, (0 : Fin (2 * k + 1))))
  let last := Finset.univ.image (fun i : I ↦ (i, Fin.last (2 * k)))
  let mid := Finset.univ.filter (fun u : U ↦ 0 < u.2.val ∧ u.2.val < 2 * k)
  have hA : start.image (fun u ↦ enc (.inl u)) = A := by
    change start.image center = A
    ext e
    simp only [start, Finset.image_image, Finset.mem_image, Finset.mem_univ, true_and,
      Function.comp_apply]
    change (∃ i : I, C i 0 = e) ↔ _
    simp only [h0, hr]
    exact ⟨fun ⟨i, h⟩ ↦ h ▸ i.property, fun h ↦ ⟨⟨e, h⟩, rfl⟩⟩
  have hB : last.image (fun u ↦ enc (.inl u)) = B := by
    change last.image center = B
    ext e
    simp only [last, Finset.image_image, Finset.mem_image, Finset.mem_univ, true_and,
      Function.comp_apply]
    change (∃ i : I, C i (2 * k) = e) ↔ _
    simp only [he, hb]
    exact ⟨fun ⟨i, h⟩ ↦ h ▸ (ρ i).property, fun h ↦ ⟨ρ.symm ⟨e, h⟩,
      congrArg Subtype.val (ρ.apply_symm_apply _)⟩⟩
  rw [← hA, ← hB]
  have tl := timeline I k (by omega)
  apply buffered_switch_schedule k zz rr bb (fun i h ↦ zr i i.1 i.2 (congrArg Subtype.val h))
    (fun i h ↦ zb i i.1 i.2 (congrArg Subtype.val h)) before after (tick_inj _) (tick_inj _)
    mid start last tl.1 tl.2 enc O
  · intro u hu
    obtain ⟨_, hpos, hlt⟩ := Finset.mem_filter.mp hu
    obtain ⟨j, hj⟩ := hfresh u.1 u.2.val hpos hlt
    exact ⟨_, hj, hzout _⟩
  · intro i l
    exact ⟨_, Finset.mem_insert_of_mem (tag i), fun h ↦ outside _ (Finset.mem_union_left _ h)⟩
  · rintro ⟨flag, p⟩ W
    obtain ⟨P, Q, hp, hq, rP, zP, zQ, bQ, R1, R2, B1, B2⟩ := hstep p.1 p.2
    have size : (stock p).card = k - 1 := by
      dsimp only [stock]
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦
        congrArg Prod.snd (Sum.inr.inj (new.injective h)))]
      simp
    have neP : P ≠ stock p := fun h ↦ Finset.disjoint_left.mp (separate p) (tag p)
      (centerSub (before (false, p)) (by
        change _ ∈ C p.1 p.2.val; rw [R1]; exact Finset.mem_insert_of_mem (h.symm ▸ tag p)))
    have neQ : Q ≠ stock p := fun h ↦ Finset.disjoint_left.mp (separate p) (tag p)
      (centerSub (before (true, p)) (by
        change _ ∈ C p.1 (k + p.2.val); rw [B1]; exact Finset.mem_insert_of_mem (h.symm ▸ tag p)))
    cases flag
    · change ∃ T, (∀ e ∈ T, ∃ v ∈ e, v ∉ W) ∧
          HasCyclePartition k (T ∪ {C p.1 p.2.val, store (p, zz p)}) ∧
          HasCyclePartition k (T ∪ {C p.1 (p.2.val + 1), store (p, rr p)})
      rw [R1, R2]
      exact fresh_context_exchange hk (Ne.symm (zr p p.1 p.2)) P (stock p) hp size neP
        rP (clear p (rr p))
        zP (clear p (zz p)) W
    · change ∃ T, (∀ e ∈ T, ∃ v ∈ e, v ∉ W) ∧
          HasCyclePartition k (T ∪ {C p.1 (k + p.2.val), store (p, bb p)}) ∧
          HasCyclePartition k (T ∪ {C p.1 (k + p.2.val + 1), store (p, zz p)})
      rw [B1, B2]
      exact fresh_context_exchange hk (zb p p.1 p.2) Q (stock p) hq size neQ zQ (clear p (zz p))
        bQ (clear p (bb p)) W
  · intro W
    let changed (p : J) := rr p ≠ bb p
    have counts (v : ↥L) :
        (Finset.univ.filter (rr · = v)).card = (Finset.univ.filter (bb · = v)).card := by
      simpa only [rr, bb, Subtype.ext_iff] using hcount v.val
    obtain ⟨π, hπ⟩ := match_changed_occurrences rr bb counts
    have size (i : {i // changed i}) : (stock i.val).card = k - 1 := by
      dsimp only [stock]
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦
        congrArg Prod.snd (Sum.inr.inj (new.injective h)))]
      simp
    obtain ⟨T, hT, hp, hq⟩ := storage_label_permutation hk
      (fun i : {i // changed i} ↦ stock i.val) size
      (fun _ _ h ↦ Subtype.ext (si h)) (fun i ↦ (rr i.val).val) (fun i j ↦ clear _ _) π W
    have blue' (i : {i // changed i}) : (rr (π i).val).val = (bb i.val).val :=
      congrArg Subtype.val (hπ i)
    simp only [blue'] at hq
    refine ⟨T, hT, ?_, ?_⟩
    · change HasCyclePartition k (T ∪ (Finset.univ.filter changed).image (fun i ↦ store (i, rr i)))
      rwa [← restricted_image changed (fun i ↦ store (i, rr i))]
    · change HasCyclePartition k (T ∪ (Finset.univ.filter changed).image (fun i ↦ store (i, bb i)))
      rwa [← restricted_image changed (fun i ↦ store (i, bb i))]

end MathlibExt.Combinatorics.UniversalCycles
