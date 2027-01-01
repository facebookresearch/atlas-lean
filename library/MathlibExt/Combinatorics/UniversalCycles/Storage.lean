/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.ContextSwitch
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option

/-!
# Relaying matched occurrences between storage tails

A private depot for each occurrence and a single temporary letter suffice. The auxiliary
edges used in the red and blue schedules are tracked as sets, including when labels repeat
at different occurrences.
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private abbrev TailKey (I : Type*) := Bool × I
private abbrev Key (I W : Type*) := TailKey I × Option W

private def relayRed {I W : Type*} [DecidableEq I] [DecidableEq W] (p : Equiv.Perm I)
    (w : I → W) (s : Bool × I) : Finset (Key I W) :=
  if s.1 then {((false, s.2), none), ((true, p s.2), some (w (p s.2)))}
  else {((false, s.2), some (w s.2)), ((true, s.2), none)}

private def relayBlue {I W : Type*} [DecidableEq I] [DecidableEq W] (p : Equiv.Perm I)
    (w : I → W) (s : Bool × I) : Finset (Key I W) :=
  if s.1 then {((false, s.2), some (w (p s.2))), ((true, p s.2), none)}
  else {((false, s.2), none), ((true, s.2), some (w s.2))}

private theorem relay_disjoint {I W : Type*} [DecidableEq I] [DecidableEq W]
    (p : Equiv.Perm I) (w : I → W) :
    (Set.univ : Set (Bool × I)).PairwiseDisjoint (relayRed p w) ∧
    (Set.univ : Set (Bool × I)).PairwiseDisjoint (relayBlue p w) := by
  constructor <;> intro ⟨a, i⟩ _ ⟨b, j⟩ _ hne <;> apply Finset.disjoint_left.mpr <;>
    intro x hx hy <;> cases a <;> cases b <;>
    simp only [relayRed, relayBlue, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
      Finset.mem_singleton] at hx hy <;> rcases hx with rfl | rfl <;> rcases hy with h | h <;>
    simp_all

private theorem relay_boundaries {I W : Type*} [Fintype I] [DecidableEq I] [DecidableEq W]
    (p : Equiv.Perm I) (w : I → W) : ∃ M : Finset (Key I W),
    (∀ z ∈ M, z.1.1 = true ∨ z.2 = none) ∧
    Finset.univ.biUnion (relayRed p w) = M ∪ Finset.univ.image (fun i ↦ ((false, i), some (w i))) ∧
    Finset.univ.biUnion (relayBlue p w) = M ∪
      Finset.univ.image (fun i ↦ ((false, i), some (w (p i)))) := by
  classical
  let middle (i : I) : Finset (Key I W) :=
    {((false, i), none), ((true, i), none), ((true, i), some (w i))}
  let M := Finset.univ.biUnion middle
  have hm {x : Key I W} : x ∈ M ↔
      ∃ i, x = ((false, i), none) ∨ x = ((true, i), none) ∨ x = ((true, i), some (w i)) := by
    simp [M, middle]
  refine ⟨M, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, rfl | rfl | rfl⟩ := hm.mp hz <;> simp
  · ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, hm,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨a, i⟩, h⟩
      cases a <;> simp only [relayRed, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton] at h
      · exact h.elim (fun e ↦ Or.inr ⟨i, e.symm⟩) (fun e ↦ Or.inl ⟨i, Or.inr (Or.inl e)⟩)
      · exact h.elim (fun e ↦ Or.inl ⟨i, Or.inl e⟩) (fun e ↦ Or.inl ⟨p i, Or.inr (Or.inr e)⟩)
    · rintro (⟨i, rfl | rfl | rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨(true, i), by simp [relayRed]⟩
      · exact ⟨(false, i), by simp [relayRed]⟩
      · exact ⟨(true, p.symm i), by simp [relayRed]⟩
      · exact ⟨(false, i), by simp [relayRed]⟩
  · ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, hm,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨a, i⟩, h⟩
      cases a <;> simp only [relayBlue, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton] at h
      · exact h.elim (fun e ↦ Or.inl ⟨i, Or.inl e⟩) (fun e ↦ Or.inl ⟨i, Or.inr (Or.inr e)⟩)
      · exact h.elim (fun e ↦ Or.inr ⟨i, e.symm⟩) (fun e ↦ Or.inl ⟨p i, Or.inr (Or.inl e)⟩)
    · rintro (⟨i, rfl | rfl | rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨(false, i), by simp [relayBlue]⟩
      · exact ⟨(true, p.symm i), by simp [relayBlue]⟩
      · exact ⟨(false, i), by simp [relayBlue]⟩
      · exact ⟨(true, i), by simp [relayBlue]⟩

/-- **Permuting labels among storage tails.** Let distinct $(k - 1)$-sets $S_i$, $k\ge2$,
be indexed by a finite set in an infinite alphabet. Original labels $w_i$ lie outside every
storage tail. For every permutation $p$ of the indices and every finite forbidden set $O$,
there is a finite auxiliary edge family with a vertex outside $O$ in each edge, such that
adjoining either the edges $S_i+w_i$ or the edges $S_i+w_{p(i)}$ gives an exact tight
double-cycle decomposition. Here addition to a set means inserting a vertex. Labels at
different indices need not be distinct or moved by the permutation.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: transformers; storage permutation)][glockKuhnLoOsthus2023]. -/
public theorem storage_label_permutation {I V : Type*} [Fintype I] [Infinite V] [DecidableEq V]
    {k : ℕ} (hk : 2 ≤ k) (S : I → Finset V) (hs : ∀ i, (S i).card = k - 1)
    (hi : Function.Injective S) (w : I → V) (hw : ∀ i j, w i ∉ S j) (p : Equiv.Perm I)
    (O : Finset V) : ∃ T : Finset (Finset V), (∀ e ∈ T, ∃ v ∈ e, v ∉ O) ∧
      HasCyclePartition k (T ∪ Finset.univ.image (fun i ↦ insert (w i) (S i))) ∧
      HasCyclePartition k (T ∪ Finset.univ.image (fun i ↦ insert (w (p i)) (S i))) := by
  classical
  let L := Finset.univ.image w
  let used := O ∪ L ∪ Finset.univ.biUnion S
  let inst : Infinite {v : V // v ∉ used} := used.finite_toSet.infinite_compl.to_subtype
  let E := (Fintype.equivFin (Option (I × Fin (k - 1)))).toEmbedding.trans Fin.valEmbedding
  let fresh := (E.trans (Infinite.natEmbedding {v : V // v ∉ used})).trans
    (Function.Embedding.subtype (· ∉ used))
  have hout (i : Option (I × Fin (k - 1))) : fresh i ∉ used :=
    (Infinite.natEmbedding {v : V // v ∉ used} (E i)).property
  let scratch := fresh none
  let P (i : I) := Finset.univ.image fun j : Fin (k - 1) ↦ fresh (some (i, j))
  let j₀ : Fin (k - 1) := ⟨0, by omega⟩
  have tag (i : I) : fresh (some (i, j₀)) ∈ P i := Finset.mem_image_of_mem _ (Finset.mem_univ j₀)
  have inS (i : I) (x : V) (hx : x ∈ S i) : x ∈ used := Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩)
  have inL (x : ↥L) : x.val ∈ used := Finset.mem_union_left _ (Finset.mem_union_right _ x.property)
  have nP (v : V) (hv : v ∈ used) (i : I) : v ∉ P i := fun h ↦ by
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp h
    exact hout _ (he.symm ▸ hv)
  have sp (i j : I) : S i ≠ P j := fun h ↦ hout _ (inS i _ (h.symm ▸ tag j))
  let tail : TailKey I → Finset V := fun i ↦ if i.1 then P i.2 else S i.2
  have ti : Function.Injective tail := by
    rintro ⟨b, i⟩ ⟨c, j⟩ h
    cases b <;> cases c
    · exact Prod.ext rfl (hi h)
    · exact (sp _ _ h).elim
    · exact (sp _ _ h.symm).elim
    · have hmem : fresh (some (i, j₀)) ∈ P j := (show P i = P j from h) ▸ tag i
      obtain ⟨l, _, he⟩ := Finset.mem_image.mp hmem
      exact Prod.ext rfl (congrArg Prod.fst (Option.some.inj (fresh.injective he.symm)))
  let w' (i : I) : ↥L := ⟨w i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  let val : Option ↥L → V := fun x ↦ x.elim scratch Subtype.val
  have nz (v : ↥L) : fresh none ≠ v.val := fun h ↦ hout none (h.symm ▸ inL v)
  have oldNe (i : I) : scratch ≠ w i := nz (w' i)
  have vi : Function.Injective val := by
    intro i j h
    cases i <;> cases j
    · rfl
    · exact (nz _ h).elim
    · exact (nz _ h.symm).elim
    · exact congrArg some (Subtype.ext h)
  have absent (x : Option ↥L) (t : TailKey I) : val x ∉ tail t := by
    rcases t with ⟨c, i⟩
    cases c <;> cases x with
    | none =>
      first | exact fun h ↦ hout none (inS _ _ h)
            | exact fun h ↦ by
                obtain ⟨j, _, he⟩ := Finset.mem_image.mp h
                exact Option.some_ne_none _ (fresh.injective he)
    | some x =>
      first | exact nP x.val (inL x) i
            | change x.val ∉ S i
              obtain ⟨j, _, hj⟩ := Finset.mem_image.mp x.property
              exact hj ▸ hw j i
  let edge (z : Key I ↥L) := insert (val z.2) (tail z.1)
  have ei : Function.Injective edge := by
    intro a b h
    have hm : val a.2 ∈ edge b := h ▸
      (show val a.2 ∈ edge a from Finset.mem_insert_self _ _)
    have hval := vi ((Finset.mem_insert.mp hm).resolve_right (absent _ _))
    have er (z : Key I ↥L) : (edge z).erase (val z.2) = tail z.1 := Finset.erase_insert (absent _ _)
    apply Prod.ext (ti ?_) hval
    rw [← er a, ← er b, h, hval]
  obtain ⟨M, hm, hred, hblue⟩ := relay_boundaries p w'
  let R := relayRed p w'
  let B := relayBlue p w'
  have image_dis (F : (Bool × I) → Finset (Key I ↥L)) (hd : Set.univ.PairwiseDisjoint F) :
      (↑(Finset.univ : Finset (Bool × I)) : Set (Bool × I)).PairwiseDisjoint
        (fun i ↦ (F i).image edge) :=
    fun i _ j _ hne ↦ (Finset.disjoint_image ei).mpr (hd (Set.mem_univ i) (Set.mem_univ j) hne)
  obtain ⟨hdr, hdb⟩ := relay_disjoint p w'
  apply glue_exclusive_transformers Finset.univ _ _ _ _ (M.image edge) O
    (image_dis R hdr) (image_dis B hdb)
  · rw [← Finset.biUnion_image, show Finset.univ.biUnion R = _ from hred,
      Finset.image_union, Finset.image_image]
    rfl
  · rw [← Finset.biUnion_image, show Finset.univ.biUnion B = _ from hblue,
      Finset.image_union, Finset.image_image]
    rfl
  · intro e he
    obtain ⟨⟨⟨c, i⟩, v⟩, hz, rfl⟩ := Finset.mem_image.mp he
    rcases hm _ hz with hc | hv
    · change c = true at hc; subst c
      exact ⟨_, Finset.mem_insert_of_mem (tag i), fun h ↦
        hout _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))⟩
    · change v = none at hv; subst v
      exact ⟨_, Finset.mem_insert_self _ _, fun h ↦
        hout none (Finset.mem_union_left _ (Finset.mem_union_left _ h))⟩
  · rintro ⟨c, i⟩ _ W
    have pc (j : I) : (P j).card = k - 1 := by
      rw [show P j = Finset.univ.image (fun l : Fin (k - 1) ↦ fresh (some (j, l))) from rfl,
        Finset.card_image_of_injective _ (fun _ _ h ↦
          congrArg Prod.snd (Option.some.inj (fresh.injective h)))]
      simp
    cases c
    · have h := fresh_context_exchange hk (x := w i) (y := scratch)
        (Ne.symm (oldNe i)) (S i) (P i) (hs i) (pc i) (sp _ _)
        (hw _ _) (nP _ (inL (w' i)) _) (absent none (false, i)) (absent none (true, i)) W
      simp only [R, B, relayRed, relayBlue, Bool.false_eq_true, ↓reduceIte,
        Finset.image_insert, Finset.image_singleton]
      exact h
    · have h := fresh_context_exchange hk (x := scratch) (y := w (p i))
        (oldNe (p i)) (S i) (P (p i)) (hs i) (pc _) (sp _ _)
        (absent none (false, i)) (absent none (true, p i)) (hw _ _) (nP _ (inL (w' (p i))) _) W
      simp only [R, B, relayRed, relayBlue, ↓reduceIte, Finset.image_insert,
        Finset.image_singleton]
      exact h

end MathlibExt.Combinatorics.UniversalCycles
