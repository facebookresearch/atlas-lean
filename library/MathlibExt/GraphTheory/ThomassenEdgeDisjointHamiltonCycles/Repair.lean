/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Finset.Card

/-!
# Repairing the endpoints of a directed path cover

Cut an interior vertex out of one path, then prepend it to a path with an exceptional
start. Doing the cut first allows the recipient to be the prefix of the path just cut.
Repair the side with the smaller exceptional set first. On the second pass the cut
must not expose a new exceptional endpoint on the side already repaired.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.TournamentPaths

open List Finset

variable {V : Type*} {R : V → V → Prop} {C D E : List (List V)} {x y : V}

/-- Each member of `C` is a nonempty directed chain in `R`. -/
def Chains (R : V → V → Prop) (C : List (List V)) : Prop :=
  ∀ l ∈ C, l ≠ [] ∧ l.IsChain R

/-- The first vertices of the nonempty paths, in cover order. -/
def starts (C : List (List V)) : List V := C.filterMap head?

/-- The last vertices of the nonempty paths, in cover order. -/
def ends (C : List (List V)) : List V := C.filterMap getLast?

/-- The directed pair `x, y` occurs consecutively in some member of `C`. -/
def Uses (C : List (List V)) (x y : V) : Prop := ∃ l ∈ C, [x, y] <:+: l

variable [DecidableEq V] {U A B : Finset V} {r p m : ℕ}

/-- `D` has the vertices of `C` with multiplicity, the same starts and ends in `U`
with multiplicity, and retains every consecutive pair of `C` internal to `U`. -/
structure Preserves (U : Finset V) (C D : List (List V)) : Prop where
  vertices : C.flatten.Perm D.flatten
  heads : ((starts C).filter (· ∈ U)).Perm ((starts D).filter (· ∈ U))
  tails : ((ends C).filter (· ∈ U)).Perm ((ends D).filter (· ∈ U))
  pairs : ∀ x ∈ U, ∀ y ∈ U, Uses C x y → Uses D x y

/-- Each member of `A` has more than `m` distinct predecessors in `R` among the
vertices covered by `C`. -/
def Supply (R : V → V → Prop) (C : List (List V)) (A : Finset V) (m : ℕ) : Prop :=
  ∀ v ∈ A, ∃ N : Finset V, m < N.card ∧ ∀ x ∈ N, x ∈ C.flatten ∧ R x v

private theorem Preserves.trans (h : Preserves U C D) (k : Preserves U D E) :
    Preserves U C E :=
  ⟨h.vertices.trans k.vertices, h.heads.trans k.heads, h.tails.trans k.tails,
    fun a ha b hb e => k.pairs a ha b hb (h.pairs a ha b hb e)⟩

omit [DecidableEq V] in
private theorem Supply.move (h : Supply R C A m) (e : C.flatten.Perm D.flatten)
    {n : ℕ} (hn : n ≤ m) : Supply R D A n := by
  intro v hv
  obtain ⟨N, hN, g⟩ := h v hv
  exact ⟨N, hn.trans_lt hN, fun a ha => ⟨e.mem_iff.mp (g a ha).1, (g a ha).2⟩⟩

omit [DecidableEq V] in
/-- A consecutive pair avoiding `x` is retained in one of the two pieces cut at `x`. -/
theorem pair_split {l t : List V} {a b : V} (ha : a ≠ x) (hb : b ≠ x)
    (h : [a, b] <:+: l ++ x :: t) : [a, b] <:+: l ∨ [a, b] <:+: t := by
  induction l with
  | nil =>
    rcases infix_cons_iff.mp h with h | h
    · exact (ha (cons_prefix_cons.mp h).1).elim
    · exact Or.inr h
  | cons c l ih =>
    rcases infix_cons_iff.mp h with h | h
    · cases l with
      | nil => exact (hb (cons_prefix_cons.mp (cons_prefix_cons.mp h).2).1).elim
      | cons d l =>
        have h' := cons_prefix_cons.mp h
        have h'' := cons_prefix_cons.mp h'.2
        rw [h'.1, h''.1]
        exact Or.inl ⟨[], l, rfl⟩
    · exact (ih h).imp_left fun e => e.trans (suffix_cons c l).isInfix

section

omit [DecidableEq V]

private theorem cut {l t : List V} {a b : V} (hc : Chains R C)
    (hl : (l ++ [a] ++ x :: b :: t) ∈ C) (hx : x ∉ U) :
    ∃ D, Chains R D ∧ C.flatten.Perm (x :: D.flatten) ∧
      (starts D).Perm (b :: starts C) ∧ (ends D).Perm (a :: ends C) ∧
      (∀ u ∈ U, ∀ v ∈ U, Uses C u v → Uses D u v) ∧ D.length = C.length + 1 := by
  classical
  let L := l ++ [a]
  let P := L ++ x :: b :: t
  let F := C.erase P
  have e : C.Perm (P :: F) := perm_cons_erase hl
  have hL : L ≠ [] := by simp [L]
  have hp : P.IsChain R := (hc _ hl).2
  have h₁ : L.IsChain R := hp.left_of_append
  have h₂ : (b :: t).IsChain R := hp.right_of_append.tail
  refine ⟨L :: (b :: t) :: F, ?_, e.flatten.trans ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases mem_cons.mp hq with rfl | hq
    · exact ⟨hL, h₁⟩
    rcases mem_cons.mp hq with rfl | hq
    · exact ⟨cons_ne_nil _ _, h₂⟩
    exact hc q (e.mem_iff.mpr (mem_cons_of_mem _ hq))
  · simp only [flatten_cons, P, List.append_assoc, cons_append]
    exact perm_middle
  · refine Perm.trans ?_ ((e.filterMap head?).symm.cons b)
    have he : P.head? = L.head? := head?_append_of_ne_nil L hL
    simp only [starts, filterMap_cons, he, head?_cons]
    cases L.head? <;> simp [Perm.swap]
  · refine Perm.trans ?_ ((e.filterMap getLast?).symm.cons a)
    have he : P.getLast? = (b :: t).getLast? :=
      (getLast?_append_of_ne_nil L (cons_ne_nil _ _)).trans
        (getLast?_cons_of_ne_nil (cons_ne_nil _ _))
    have hlast : L.getLast? = some a := getLast?_concat
    simp only [ends, filterMap_cons, he, hlast, Perm.refl]
  · rintro u hu v hv ⟨q, hq, h⟩
    rcases mem_cons.mp (e.mem_iff.mp hq) with rfl | hq
    · rcases pair_split (l := L) (t := b :: t) (x := x)
          (fun he => hx (he ▸ hu)) (fun he => hx (he ▸ hv)) h with h | h
      · exact ⟨L, by simp, h⟩
      · exact ⟨b :: t, by simp, h⟩
    exact ⟨q, by simp [hq], h⟩
  · simp only [e.length_eq, length_cons]

private theorem prepend {v : V} (hc : Chains R C) (hv : v ∈ starts C) (e : R x v) :
    ∃ D, Chains R D ∧ (x :: C.flatten).Perm D.flatten ∧
      (v :: starts D).Perm (x :: starts C) ∧ (ends D).Perm (ends C) ∧
      (∀ a b, Uses C a b → Uses D a b) ∧ D.length = C.length := by
  classical
  obtain ⟨q, hq, h⟩ := mem_filterMap.mp hv
  obtain ⟨t, rfl⟩ := head?_eq_some_iff.mp h
  let F := C.erase (v :: t)
  have g : C.Perm ((v :: t) :: F) := perm_cons_erase hq
  refine ⟨(x :: v :: t) :: F, ?_, g.flatten.cons x, ?_, ?_, ?_, ?_⟩
  · intro l hl
    rcases mem_cons.mp hl with rfl | hl
    · exact ⟨cons_ne_nil _ _, isChain_cons_cons.mpr ⟨e, (hc _ hq).2⟩⟩
    exact hc _ (g.mem_iff.mpr (mem_cons_of_mem _ hl))
  · exact (Perm.swap x v (starts F)).trans ((g.filterMap head?).symm.cons x)
  · refine Perm.trans ?_ (g.filterMap getLast?).symm
    simp only [ends, filterMap_cons, getLast?_cons_of_ne_nil (cons_ne_nil _ _), Perm.refl]
  · rintro a b ⟨l, hl, h⟩
    rcases mem_cons.mp (g.mem_iff.mp hl) with rfl | hl
    · exact ⟨x :: v :: t, by simp, h.trans (suffix_cons x _).isInfix⟩
    exact ⟨l, by simp [hl], h⟩
  · exact g.length_eq.symm

private theorem before_set {l : List V} (h : l.Nodup) (S : Finset V) :
    ∃ F : Finset V, F.card ≤ S.card ∧ ∀ (p q : List V) (a b : V),
      l = p ++ a :: b :: q → b ∈ S → a ∈ F := by
  classical
  let f := fun b : V => l[(l.idxOf b - 1)]?.getD b
  refine ⟨S.image f, card_image_le, ?_⟩
  rintro p q a b rfl hb
  refine Finset.mem_image.mpr ⟨b, hb, ?_⟩
  have h' : (p ++ [a] ++ b :: q).Nodup := by simpa using h
  have hnot : b ∉ p ++ [a] := fun hmem => h'.disjoint hmem (by simp)
  have hi : (p ++ a :: b :: q).idxOf b = p.length + 1 := by
    simpa using (idxOf_append_of_notMem (l₂ := b :: q) hnot)
  dsimp only [f]
  rw [hi, Nat.add_sub_cancel, getElem?_append_right le_rfl]
  simp

private theorem donor {v : V} (hn : C.flatten.Nodup)
    (hs : Supply R C A (2 * m + 3 * U.card + 2 * A.card + B.card))
    (hm : C.length ≤ m) (hv : v ∈ A) :
    ∃ (l t : List V) (a x b : V), (l ++ [a] ++ x :: b :: t) ∈ C ∧ R x v ∧
      x ∉ U ∧ x ∉ A ∧ b ∉ U ∧ b ∉ A ∧ a ∉ U ∧ a ∉ B := by
  classical
  obtain ⟨N, hN, h⟩ := hs _ hv
  obtain ⟨F, hf, f⟩ := before_set hn (U ∪ A)
  obtain ⟨G, hg, g⟩ := before_set (nodup_reverse.mpr hn) (U ∪ B)
  let H := (starts C).toFinset ∪ (ends C).toFinset
  have hH : H.card ≤ 2 * m := by
    have h₁ := (toFinset_card_le (starts C)).trans (length_filterMap_le head? C)
    have h₂ := (toFinset_card_le (ends C)).trans (length_filterMap_le getLast? C)
    exact (card_union_le _ _).trans (by omega)
  have hsmall : (H ∪ (U ∪ A) ∪ (F ∪ G)).card < N.card := by
    have h₁ := card_union_le U A
    have h₂ := card_union_le U B
    have h₃ := card_union_le H (U ∪ A)
    have h₄ := card_union_le F G
    exact (card_union_le _ _).trans_lt (by omega)
  obtain ⟨x, hx, hno⟩ := exists_mem_notMem_of_card_lt_card hsmall
  simp only [H, Finset.mem_union, mem_toFinset, not_or] at hno
  obtain ⟨w, hw, hxw⟩ := mem_flatten.mp (h x hx).1
  obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp hxw
  rcases eq_nil_or_concat p with rfl | ⟨l, a, rfl⟩
  · exact (hno.1.1.1 (mem_filterMap.mpr ⟨_, hw, rfl⟩)).elim
  rw [concat_eq_append] at hw
  cases q with
  | nil => exact (hno.1.1.2 (mem_filterMap.mpr ⟨_, hw, getLast?_concat⟩)).elim
  | cons b t =>
    refine ⟨l, t, a, x, b, hw, (h _ hx).2, hno.1.2.1, hno.1.2.2, ?_⟩
    obtain ⟨L, M, he⟩ := List.mem_iff_append.mp hw
    have hb : b ∉ U ∪ A := fun hb => hno.2.1 (f (L.flatten ++ (l ++ [a]))
      (t ++ M.flatten) x b (by simp [he]) hb)
    have ha : a ∉ U ∪ B := fun ha => hno.2.2 (g (M.flatten.reverse ++ (b :: t).reverse)
      (l.reverse ++ L.flatten.reverse) x a (by simp only [he, flatten_append, flatten_cons,
        reverse_append, reverse_cons, List.append_assoc, cons_append, nil_append]) ha)
    exact ⟨fun h => hb (mem_union_left _ h), fun h => hb (mem_union_right _ h),
      fun h => ha (mem_union_left _ h), fun h => ha (mem_union_right _ h)⟩

end

private theorem improve {v : V} (hc : Chains R C) (hn : C.flatten.Nodup)
    (hs : Supply R C A (2 * m + 3 * U.card + 2 * A.card + B.card))
    (hm : C.length ≤ m) (hu : Disjoint A U) (he : ∀ z ∈ ends C, z ∉ B)
    (hv : v ∈ starts C) (ha : v ∈ A) :
    ∃ D, Chains R D ∧ Preserves U C D ∧ (∀ z ∈ ends D, z ∉ B) ∧
      D.length = C.length + 1 ∧
      ((starts C).filter (· ∈ A)).length = ((starts D).filter (· ∈ A)).length + 1 := by
  obtain ⟨l, t, a, x, b, hl, e, hx, hxA, hb, hbA, haU, haB⟩ := donor hn hs hm ha
  obtain ⟨D, hd, cutV, cutS, cutT, cutP, cutL⟩ := cut hc hl hx
  have hv' := cutS.mem_iff.mpr (mem_cons_of_mem b hv)
  obtain ⟨E, hE, putV, putS, putT, putP, putL⟩ := prepend hd hv' e
  have s := putS.trans (cutS.cons x)
  have t' := putT.trans cutT
  have hvU : v ∉ U := Finset.disjoint_left.mp hu ha
  refine ⟨E, hE, ⟨cutV.trans putV, ?_, ?_, ?_⟩, ?_, putL.trans cutL, ?_⟩
  · simpa [hvU, hx, hb] using (s.filter (· ∈ U)).symm
  · simpa [haU] using (t'.filter (· ∈ U)).symm
  · exact fun u hu w hw h => putP u w (cutP u hu w hw h)
  · intro z hz
    rcases mem_cons.mp (t'.mem_iff.mp hz) with rfl | hz
    · exact haB
    · exact he _ hz
  · simpa [ha, hxA, hbA] using (s.filter (· ∈ A)).length_eq.symm

private theorem clean {C : List (List V)} (hc : Chains R C) (hn : C.flatten.Nodup)
    (hs : Supply R C A (2 * m + 3 * U.card + 2 * A.card + B.card))
    (hu : Disjoint A U) (he : ∀ z ∈ ends C, z ∉ B)
    (hm : C.length + ((starts C).filter (· ∈ A)).length ≤ m) :
    ∃ D, Chains R D ∧ Preserves U C D ∧ (∀ z ∈ starts D, z ∉ A) ∧
      (∀ z ∈ ends D, z ∉ B) ∧ D.length ≤ C.length + ((starts C).filter (· ∈ A)).length := by
  by_cases h : ∀ z ∈ starts C, z ∉ A
  · exact ⟨C, hc, ⟨.refl _, .refl _, .refl _, fun _ _ _ _ => id⟩, h, he, Nat.le_add_right ..⟩
  push Not at h
  obtain ⟨v, hv, ha⟩ := h
  obtain ⟨D, hd, hp, ht, hl, hdec⟩ := improve hc hn hs (by omega) hu he hv ha
  obtain ⟨E, hE, hp', h₁, h₂, hlen⟩ := clean hd (hp.vertices.nodup_iff.mp hn)
    (hs.move hp.vertices le_rfl) hu ht (by omega)
  exact ⟨E, hE, hp.trans hp', h₁, h₂, by omega⟩
termination_by ((starts C).filter (· ∈ A)).length
decreasing_by omega

private def rev (C : List (List V)) := C.map List.reverse

omit [DecidableEq V] in
private theorem rev_chains (h : Chains R C) : Chains (flip R) (rev C) := by
  intro l hl
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
  exact ⟨mt reverse_eq_nil_iff.mp (h q hq).1, isChain_reverse.mpr (h q hq).2⟩

omit [DecidableEq V] in
private theorem rev_perm (C : List (List V)) : C.flatten.Perm (rev C).flatten := by
  refine (reverse_perm C.flatten).symm.trans ?_
  rw [reverse_flatten]
  exact (reverse_perm _).flatten

omit [DecidableEq V] in
private theorem starts_rev (C : List (List V)) : starts (rev C) = ends C := by
  simp [starts, rev, ends]

omit [DecidableEq V] in
private theorem ends_rev (C : List (List V)) : ends (rev C) = starts C := by
  simp [starts, rev, ends]

private theorem rev_preserves (h : Preserves U C D) : Preserves U (rev C) (rev D) := by
  refine ⟨(rev_perm C).symm.trans (h.vertices.trans (rev_perm D)), ?_, ?_, ?_⟩
  · simpa only [starts_rev] using h.tails
  · simpa only [ends_rev] using h.heads
  · rintro a ha b hb ⟨l, hl, e⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
    obtain ⟨s, hs, hs'⟩ := h.pairs b hb a ha ⟨q, hq, by simpa using e.reverse⟩
    exact ⟨s.reverse, List.mem_map.mpr ⟨s, hs, rfl⟩, by simpa using hs'.reverse⟩

private theorem endpoint_count (l : List V) (hu : Disjoint A U) :
    (l.filter (· ∈ A)).length + (l.filter (· ∈ U)).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases hx : x ∈ A
    · have hy := Finset.disjoint_left.mp hu hx
      simp [hx, hy]
      omega
    by_cases hy : x ∈ U <;> simp [hx, hy] <;> omega

private theorem ordered_repair (hc : Chains R C) (hn : C.flatten.Nodup)
    (hu : Disjoint A U) (hw : Disjoint B U) (hab : A.card ≤ B.card)
    (ha : Supply R C A (2 * (r + 4 * p) + 3 * (U.card + A.card)))
    (hb : Supply (flip R) C B (2 * (r + 4 * p) + 3 * (U.card + B.card)))
    (h₁ : r ≤ ((starts C).filter (· ∈ U)).length)
    (h₂ : r ≤ ((ends C).filter (· ∈ U)).length) (hl : C.length ≤ r + p) :
    ∃ D, Chains R D ∧ Preserves U C D ∧ (∀ z ∈ starts D, z ∉ A) ∧
      (∀ z ∈ ends D, z ∉ B) ∧ D.length ≤ r + 4 * p := by
  have hcount := (endpoint_count (starts C) hu).trans (length_filterMap_le head? C)
  have hlim : C.length + ((starts C).filter (· ∈ A)).length ≤ r + 2 * p := by omega
  obtain ⟨D, hd, hp, hgood, _, hlen⟩ := clean (B := ∅) (m := r + 4 * p) hc hn
    (ha.move (.refl _) (by rw [card_empty]; omega)) hu (by simp) (by omega)
  have hcount' := (endpoint_count (ends D) hw).trans (length_filterMap_le getLast? D)
  have ht := h₂.trans_eq hp.tails.length_eq
  have hlim' : (rev D).length + ((starts (rev D)).filter (· ∈ B)).length ≤ r + 4 * p := by
    rw [starts_rev, rev, length_map]
    omega
  have e := hp.vertices.trans (rev_perm D)
  obtain ⟨E, he, hq, hgood', hgood'', hlen'⟩ := clean (B := A) (rev_chains hd)
    (e.nodup_iff.mp hn) (hb.move e (by omega)) hw (by rwa [ends_rev]) hlim'
  refine ⟨rev E, rev_chains he, hp.trans ?_, by rwa [starts_rev], by rwa [ends_rev], ?_⟩
  · simpa [rev, Function.comp_def] using rev_preserves hq
  · simpa [rev] using hlen'.trans hlim'

/-- Suppose a cover of nonempty directed chains has no repeated vertices and has at most
`r + p` paths, with at least `r` starts and at least `r` ends in `U`. Let `A` and `B`
be sets disjoint from `U`. Each vertex of `A` must have more than
`2 * (r + 4 * p) + 3 * (U.card + A.card)` predecessors among the covered vertices,
and likewise each vertex of `B` must have more than the corresponding bound for `B`
in successors. Then at most `r + 4 * p` nonempty directed chains suffice to cover the
same vertices with starts outside `A` and ends outside `B`, preserving the starts,
ends and consecutive pairs internal to `U`. -/
theorem repair (hc : Chains R C) (hn : C.flatten.Nodup)
    (hu : Disjoint A U) (hw : Disjoint B U)
    (ha : Supply R C A (2 * (r + 4 * p) + 3 * (U.card + A.card)))
    (hb : Supply (flip R) C B (2 * (r + 4 * p) + 3 * (U.card + B.card)))
    (h₁ : r ≤ ((starts C).filter (· ∈ U)).length)
    (h₂ : r ≤ ((ends C).filter (· ∈ U)).length) (hl : C.length ≤ r + p) :
    ∃ D, Chains R D ∧ Preserves U C D ∧ (∀ z ∈ starts D, z ∉ A) ∧
      (∀ z ∈ ends D, z ∉ B) ∧ D.length ≤ r + 4 * p := by
  rcases le_total A.card B.card with hab | hba
  · exact ordered_repair hc hn hu hw hab ha hb h₁ h₂ hl
  have e := rev_perm C
  obtain ⟨D, hd, hp, hs, ht, hlen⟩ := ordered_repair (r := r) (p := p)
    (rev_chains hc) (e.nodup_iff.mp hn) hw hu hba (hb.move e le_rfl) (ha.move e le_rfl)
    (by rwa [starts_rev]) (by rwa [ends_rev]) (by simpa [rev])
  refine ⟨rev D, rev_chains hd, ?_, by rwa [starts_rev], by rwa [ends_rev], ?_⟩
  · simpa [rev, Function.comp_def] using rev_preserves hp
  · simpa [rev] using hlen

end MathlibExt.GraphTheory.TournamentPaths
