/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CorralDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# CORRAL (BAG) belongs to NP

This module proves `MetaMathlibExt.Complexity.NPComplete.Corral.corral_mem_NP`: CORRAL (BAG)
belongs to NP.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.Corral

open SimpleGraph

/-- The corner points of the grid as pairs of naturals. -/
private def cornerNat (i : CorralInstance) (p : Fin (rows i + 1) × Fin (cols i + 1)) : ℕ × ℕ :=
  ((p.1 : ℕ), (p.2 : ℕ))

private theorem cornerNat_injective (i : CorralInstance) : Function.Injective (cornerNat i) := by
  intro p q h
  simp only [cornerNat, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

/-- Adjacency of corner points in the grid of lines, on their coordinates. -/
private def adjN (a b : ℕ × ℕ) : Prop :=
  (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) ∧ a.2 = b.2 ∨ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2) ∧ a.1 = b.1

private theorem lines_adj_iff (i : CorralInstance) (p q : Fin (rows i + 1) × Fin (cols i + 1)) :
    (Lines i).Adj p q ↔ adjN (cornerNat i p) (cornerNat i q) := by
  simp only [Lines, boxProd_adj, pathGraph_adj, adjN, cornerNat, Fin.ext_iff]

/-- The unordered consecutive pairs of a list. -/
private def pairsN (L : List (ℕ × ℕ)) : List (Sym2 (ℕ × ℕ)) :=
  List.zipWith (fun a b => s(a, b)) L L.tail

private theorem segments_eq (i : CorralInstance) {u : Fin (rows i + 1) × Fin (cols i + 1)}
    (l : (Lines i).Walk u u) : segments i l = pairsN (l.support.map (cornerNat i)) := by
  rw [segments, Walk.edges_eq_zipWith_support, pairsN, ← List.map_tail, List.map_zipWith,
    List.zipWith_map]
  rfl


/-- The loop conditions on a list of corner points: in range, consecutive points adjacent,
closed, no repeated point after the first, and at least three unit segments. -/
private def LoopOk (i : CorralInstance) (L : List (ℕ × ℕ)) : Prop :=
  (∀ q ∈ L, q.1 ≤ rows i ∧ q.2 ≤ cols i) ∧ L.IsChain adjN ∧ L.head? = L.getLast? ∧
    L.tail.Nodup ∧ 4 ≤ L.length

private theorem isChain_map_cornerNat (i : CorralInstance)
    (M : List (Fin (rows i + 1) × Fin (cols i + 1))) :
    (M.map (cornerNat i)).IsChain adjN ↔ M.IsChain (Lines i).Adj := by
  rw [List.isChain_map]
  exact List.IsChain.iff fun p q => (lines_adj_iff i p q).symm

private theorem exists_cycle_iff (i : CorralInstance) (P : List (Sym2 (ℕ × ℕ)) → Prop) :
    (∃ u : Fin (rows i + 1) × Fin (cols i + 1), ∃ l : (Lines i).Walk u u,
        l.IsCycle ∧ P (segments i l)) ↔
      ∃ L, LoopOk i L ∧ P (pairsN L) := by
  constructor
  · rintro ⟨u, l, hl, hP⟩
    refine ⟨l.support.map (cornerNat i), ⟨?_, ?_, ?_, ?_, ?_⟩, by rwa [← segments_eq]⟩
    · intro q hq
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hq
      exact ⟨Nat.lt_succ_iff.1 p.1.2, Nat.lt_succ_iff.1 p.2.2⟩
    · exact (isChain_map_cornerNat i _).2 l.isChain_adj_support
    · rw [List.head?_map, List.getLast?_map, List.head?_eq_some_head l.support_ne_nil,
        List.getLast?_eq_some_getLast l.support_ne_nil, Walk.head_support, Walk.getLast_support]
    · rw [← List.map_tail]
      exact hl.support_nodup.map (cornerNat_injective i)
    · rw [List.length_map, Walk.length_support]
      have := hl.three_le_length
      omega
  · rintro ⟨L, ⟨hr, hc, hhl, hnd, hlen⟩, hP⟩
    let M := L.pmap (fun q (h : q.1 ≤ rows i ∧ q.2 ≤ cols i) =>
      ((⟨q.1, Nat.lt_succ_of_le h.1⟩ : Fin (rows i + 1)), (⟨q.2, Nat.lt_succ_of_le h.2⟩ :
        Fin (cols i + 1)))) hr
    have hM : M.map (cornerNat i) = L := by
      simp only [M, List.map_pmap, cornerNat]
      exact List.pmap_eq_self.2 fun _ _ => rfl
    obtain ⟨u, M', hum⟩ : ∃ u M', M = u :: M' := by
      refine List.exists_cons_of_ne_nil ?_
      intro h
      have := congrArg List.length hM
      simp [h] at this
      omega
    have hchain : List.IsChain (Lines i).Adj (u :: M') := by
      rw [← hum, ← isChain_map_cornerNat, hM]
      exact hc
    have hlast : (u :: M').getLast (List.cons_ne_nil _ _) = u := by
      apply cornerNat_injective i
      have h1 := congrArg List.head? hM
      have h2 := congrArg List.getLast? hM
      rw [hum] at h1 h2
      rw [List.head?_map, List.head?_cons] at h1
      rw [List.getLast?_map, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at h2
      rw [hhl] at h1
      simp only [Option.map_some] at h1 h2
      exact (Option.some.inj (h2.trans h1.symm))
    have hnd' : M'.Nodup := by
      have : (M'.map (cornerNat i)).Nodup := by
        have ht : M'.map (cornerNat i) = (M.map (cornerNat i)).tail := by rw [hum]; rfl
        rw [ht, hM]
        exact hnd
      exact this.of_map _
    have hlen' : 3 ≤ M'.length := by
      have := congrArg List.length hM
      rw [hum] at this
      simp only [List.length_map, List.length_cons] at this
      omega
    refine ⟨u, (Walk.ofSupport (u :: M') (List.cons_ne_nil _ _) hchain).copy
      List.head_cons hlast, ?_, ?_⟩
    · rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def, Walk.length_copy,
        Walk.length_ofSupport]
      refine ⟨?_, by simp only [List.length_cons]; omega⟩
      have hnil : ¬ ((Walk.ofSupport (u :: M') (List.cons_ne_nil _ _) hchain).copy
          List.head_cons hlast).Nil := by
        rw [← Walk.length_eq_zero_iff, Walk.length_copy, Walk.length_ofSupport]
        simp only [List.length_cons]
        omega
      rw [Walk.support_tail_of_not_nil _ hnil, Walk.support_copy, Walk.support_ofSupport]
      exact hnd'
    · rw [segments_eq, Walk.support_copy, Walk.support_ofSupport, ← hum, hM]
      exact hP


/-! ### Rotations and position-wise checks -/

/-- The list rotated by one place: its tail followed by its head (`[default]` for the empty
list, as on the encodings). -/
private def rot {α : Type} [Inhabited α] (l : List α) : List α := l.tail ++ [l.headD default]

/-- `Q` holds at every position of two lists of equal length. -/
private def pairsAll {α β : Type} (Q : α → β → Bool) (as : List α) (bs : List β) : Bool :=
  decide (as.length = bs.length) && (as.zip bs).all fun p => Q p.1 p.2

private theorem length_rot {α : Type} [Inhabited α] {l : List α} (h : l ≠ []) :
    (rot l).length = l.length := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => simp [rot]

private theorem getElem_rot {α : Type} [Inhabited α] (l : List α) {j : ℕ} (hj : j + 1 < l.length) :
    (rot l)[j]'(by rw [length_rot (List.ne_nil_of_length_pos (by omega))]; omega) = l[j + 1] := by
  cases l with
  | nil => simp at hj
  | cons a t =>
    simp only [rot, List.tail_cons, List.headD_cons]
    rw [List.getElem_append_left (by simp at hj; omega)]
    simp

private theorem getElem_rot_last {α : Type} [Inhabited α] (l : List α) (h : 0 < l.length) :
    (rot l)[l.length - 1]'(by rw [length_rot (List.ne_nil_of_length_pos h)]; omega) = l[0] := by
  cases l with
  | nil => simp at h
  | cons a t =>
    simp only [rot, List.tail_cons, List.headD_cons, List.length_cons, Nat.add_sub_cancel]
    rw [List.getElem_append_right (by simp)]
    simp

private theorem pairsAll_iff {α β : Type} (Q : α → β → Bool) (as : List α) (bs : List β) :
    pairsAll Q as bs = true ↔ as.length = bs.length ∧
      ∀ j (h₁ : j < as.length) (h₂ : j < bs.length), Q as[j] bs[j] = true := by
  simp only [pairsAll, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun j h₁ h₂ => ?_⟩
    have := h (as[j], bs[j]) (List.mem_iff_getElem.2 ⟨j, by simp; omega, by simp⟩)
    simpa using this
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun p hp => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
    simp only [List.length_zip, lt_min_iff] at hj
    simpa using h j hj.1 hj.2

/-- A check of each item against the next one, the last one against the first. -/
private theorem pairsAll_rot_iff {α : Type} [Inhabited α] (Q : α → α → Bool) (l : List α)
    (hl : l ≠ []) : pairsAll Q l (rot l) = true ↔
      (∀ j (hj : j + 1 < l.length), Q l[j] l[j + 1] = true) ∧
        ∀ h : 0 < l.length, Q l[l.length - 1] l[0] = true := by
  rw [pairsAll_iff]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨fun j hj => ?_, fun hl' => ?_⟩
    · have := h j (by omega) (by rw [length_rot hl]; omega)
      rwa [getElem_rot l hj] at this
    · have := h (l.length - 1) (by omega) (by rw [length_rot hl]; omega)
      rwa [getElem_rot_last l hl'] at this
  · rintro ⟨h₁, h₂⟩
    refine ⟨(length_rot hl).symm, fun j hj _ => ?_⟩
    by_cases hlast : j + 1 < l.length
    · rw [getElem_rot l hlast]
      exact h₁ j hlast
    · have hj' : j = l.length - 1 := by omega
      subst hj'
      rw [getElem_rot_last l (by omega)]
      exact h₂ (by omega)


/-! ### The cycle on its corner points -/

private instance : DecidableRel adjN := fun _ _ => by unfold adjN; infer_instance

/-- The checks on the corner points of a cycle, in order and without repetition: at least three,
no repeats, all in the grid, and each adjacent to the next, the last to the first. -/
private def cycleOk (m n : ℕ) (C : List (ℕ × ℕ)) : Bool :=
  decide (3 ≤ C.length) && decide C.Nodup && C.all (fun q => decide (q.1 ≤ m ∧ q.2 ≤ n)) &&
    pairsAll (fun p q => decide (adjN p q)) C (rot C)

/-- The unit segments of the cycle through the points of `C`: each with the next, the last with
the first. -/
private def cycPairs (C : List (ℕ × ℕ)) : List (Sym2 (ℕ × ℕ)) :=
  (C.zip (rot C)).map fun e => s(e.1, e.2)

private theorem zipWith_tail_append {α β : Type} (f : α → α → β) :
    ∀ (l : List α) (h : l ≠ []) (x : α),
      List.zipWith f l (l.tail ++ [x]) = List.zipWith f l l.tail ++ [f (l.getLast h) x]
  | [], h, _ => (h rfl).elim
  | [a], _, x => by simp
  | a :: b :: l, _, x => by
    have ih := zipWith_tail_append f (b :: l) (List.cons_ne_nil _ _) x
    simp only [List.tail_cons] at ih
    simp [List.zipWith_cons_cons, ih]

private theorem mem_pairsN_iff_mem_cycPairs (C : List (ℕ × ℕ)) (h : C ≠ []) (x : Sym2 (ℕ × ℕ)) :
    x ∈ pairsN (C.getLast h :: C) ↔ x ∈ cycPairs C := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil h
  have hz : cycPairs (a :: t) = List.zipWith (fun p q => s(p, q)) (a :: t) (t ++ [a]) := by
    simp [cycPairs, rot, List.zip, List.map_zipWith]
  rw [hz, show t ++ [a] = (a :: t).tail ++ [a] from rfl,
    zipWith_tail_append _ (a :: t) h a, pairsN, List.tail_cons, List.zipWith_cons_cons]
  simp only [List.mem_cons, List.mem_append]
  rw [Sym2.eq_swap (a := (a :: t).getLast h)]
  tauto

private theorem loopOk_cons_getLast_iff (i : CorralInstance) (C : List (ℕ × ℕ)) (h : C ≠ []) :
    LoopOk i (C.getLast h :: C) ↔ cycleOk (rows i) (cols i) C = true := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil h
  simp only [LoopOk, cycleOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    pairsAll_rot_iff _ _ (List.cons_ne_nil a t), List.tail_cons, List.head?_cons,
    List.getLast?_cons_cons,
    List.length_cons]
  have hmem : ∀ q, q ∈ (a :: t).getLast h :: a :: t ↔ q ∈ a :: t := fun q => by
    simp only [List.mem_cons]
    constructor
    · rintro (rfl | hq)
      · exact List.mem_cons.1 (List.getLast_mem h)
      · exact hq
    · exact Or.inr
  rw [List.isChain_cons, List.isChain_iff_getElem]
  constructor
  · rintro ⟨hr, ⟨hhead, hchain⟩, -, hnd, hlen⟩
    refine ⟨⟨⟨by omega, hnd⟩, fun q hq => hr q ((hmem q).2 hq)⟩, fun j hj => hchain j hj,
      fun _ => ?_⟩
    have := hhead a (by simp)
    rwa [List.getLast_eq_getElem] at this
  · rintro ⟨⟨⟨hlen, hnd⟩, hr⟩, hchain, hwrap⟩
    refine ⟨fun q hq => hr q ((hmem q).1 hq), ⟨fun y hy => ?_, fun j hj => hchain j hj⟩,
      by simp [List.getLast?_eq_some_getLast h], hnd, by omega⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    have := hwrap (by simp)
    rw [List.getLast_eq_getElem]
    simpa using this


/-! ### Inside and visible squares for a list of unit segments -/

/-- Main's `Inside`, for a list `S` of unit segments in place of those of a loop. -/
private def insideS (i : CorralInstance) (S : List (Sym2 (ℕ × ℕ))) (r c : ℕ) : Prop :=
  ((List.range (cols i + 1)).filter fun d =>
    c < d ∧ s((r, d), (r + 1, d)) ∈ S).length % 2 = 1

private instance (i : CorralInstance) (S : List (Sym2 (ℕ × ℕ))) (r c : ℕ) :
    Decidable (insideS i S r c) :=
  inferInstanceAs (Decidable (_ % 2 = 1))

/-- Main's `visible`, for a list `S` of unit segments in place of those of a loop. -/
private def visibleS (i : CorralInstance) (S : List (Sym2 (ℕ × ℕ))) (r c : ℕ) : ℕ :=
  1 + ((List.range (cols i)).filter fun d =>
      d ≠ c ∧ ∀ t < cols i, min c d ≤ t → t ≤ max c d → insideS i S r t).length +
    ((List.range (rows i)).filter fun e =>
      e ≠ r ∧ ∀ t < rows i, min r e ≤ t → t ≤ max r e → insideS i S t c).length

/-- Every numbered square is inside and sees its number of squares. -/
private def Good (i : CorralInstance) (S : List (Sym2 (ℕ × ℕ))) : Prop :=
  ∀ r < rows i, ∀ c < cols i, 0 < number i r c →
    insideS i S r c ∧ visibleS i S r c = number i r c

private theorem insideS_congr (i : CorralInstance) {S S' : List (Sym2 (ℕ × ℕ))}
    (h : ∀ x, x ∈ S ↔ x ∈ S') (r c : ℕ) : insideS i S r c ↔ insideS i S' r c := by
  simp only [insideS, h]

private theorem visibleS_congr (i : CorralInstance) {S S' : List (Sym2 (ℕ × ℕ))}
    (h : ∀ x, x ∈ S ↔ x ∈ S') (r c : ℕ) : visibleS i S r c = visibleS i S' r c := by
  simp only [visibleS, insideS_congr i h]

private theorem good_congr (i : CorralInstance) {S S' : List (Sym2 (ℕ × ℕ))}
    (h : ∀ x, x ∈ S ↔ x ∈ S') : Good i S ↔ Good i S' := by
  simp only [Good, insideS_congr i h, visibleS_congr i h]

private theorem corralFeasible_iff (i : CorralInstance) :
    CorralFeasible i ↔ ∃ C, cycleOk (rows i) (cols i) C = true ∧ Good i (cycPairs C) := by
  have hfeas : CorralFeasible i ↔ ∃ u : Fin (rows i + 1) × Fin (cols i + 1),
      ∃ l : (Lines i).Walk u u, l.IsCycle ∧ Good i (segments i l) := Iff.rfl
  rw [hfeas, exists_cycle_iff i (Good i)]
  constructor
  · rintro ⟨L, hL, hg⟩
    have hne : L.tail ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [List.length_tail, List.length_nil] at this
      have := hL.2.2.2.2
      omega
    have hLeq : L = L.tail.getLast hne :: L.tail := by
      obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil (show L ≠ [] by rintro rfl; simp at hne)
      have hhl := hL.2.2.1
      simp only [List.head?_cons, List.tail_cons] at hhl hne ⊢
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.some.injEq,
        List.getLast_cons hne] at hhl
      rw [← hhl]
    refine ⟨L.tail, (loopOk_cons_getLast_iff i _ hne).1 (hLeq ▸ hL), ?_⟩
    rw [hLeq] at hg
    exact (good_congr i (mem_pairsN_iff_mem_cycPairs _ hne)).1 hg
  · rintro ⟨C, hC, hg⟩
    have hne : C ≠ [] := by
      rintro rfl
      simp [cycleOk] at hC
    exact ⟨_, (loopOk_cons_getLast_iff i C hne).2 hC,
      (good_congr i (mem_pairsN_iff_mem_cycPairs C hne)).2 hg⟩


private theorem count_succ (n c : ℕ) (P : ℕ → Prop) [DecidablePred P] (hc : c + 1 ≤ n) :
    ((List.range (n + 1)).filter fun d => decide (c < d ∧ P d)).length =
      ((List.range (n + 1)).filter fun d => decide (c + 1 < d ∧ P d)).length +
        if P (c + 1) then 1 else 0 := by
  change ((Finset.range (n + 1)).filter fun d => c < d ∧ P d).card =
    ((Finset.range (n + 1)).filter fun d => c + 1 < d ∧ P d).card + if P (c + 1) then 1 else 0
  have hsplit : (Finset.range (n + 1)).filter (fun d => c < d ∧ P d) =
      (Finset.range (n + 1)).filter (fun d => c + 1 < d ∧ P d) ∪
        (Finset.range (n + 1)).filter (fun d => d = c + 1 ∧ P d) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro ⟨hd, hcd, hp⟩
      by_cases h : c + 1 < d
      · exact Or.inl ⟨hd, h, hp⟩
      · exact Or.inr ⟨hd, by omega, hp⟩
    · rintro (⟨hd, h, hp⟩ | ⟨hd, rfl, hp⟩)
      · exact ⟨hd, by omega, hp⟩
      · exact ⟨hd, by omega, hp⟩
  rw [hsplit, Finset.card_union_of_disjoint]
  · congr 1
    split_ifs with h
    · rw [Finset.card_eq_one]
      exact ⟨c + 1, by ext d; simp only [Finset.mem_filter, Finset.mem_range,
        Finset.mem_singleton]; constructor <;> [exact fun h' => h'.2.1; exact fun h' => ⟨by omega,
          h', h' ▸ h⟩]⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro d - ⟨rfl, hp⟩
      exact h hp
  · rw [Finset.disjoint_left]
    intro d h₁ h₂
    simp only [Finset.mem_filter] at h₁ h₂
    omega

private theorem count_last (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (hn : 0 < n) :
    ((List.range (n + 1)).filter fun d => decide (n - 1 < d ∧ P d)).length =
      if P n then 1 else 0 := by
  change ((Finset.range (n + 1)).filter fun d => n - 1 < d ∧ P d).card = if P n then 1 else 0
  split_ifs with h
  · rw [Finset.card_eq_one]
    refine ⟨n, ?_⟩
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hd, hlt, -⟩
      omega
    · rintro rfl
      exact ⟨by omega, by omega, h⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro d hd ⟨hlt, hp⟩
    simp only [Finset.mem_range] at hd
    have : d = n := by omega
    subst this
    exact h hp

/-- The squares seen along a line from square `c`, on a maximal run `[a, b]` of squares with `P`:
all of the run but `c`. -/
private theorem count_run {n c a b : ℕ} (P : ℕ → Prop) [DecidablePred P] (hac : a ≤ c) (hcb : c ≤ b)
    (hb : b < n) (hin : ∀ t, a ≤ t → t ≤ b → P t) (hl : 0 < a → ¬ P (a - 1))
    (hr : b + 1 < n → ¬ P (b + 1)) :
    ((List.range n).filter fun d =>
      decide (d ≠ c ∧ ∀ t < n, min c d ≤ t → t ≤ max c d → P t)).length = b - a := by
  change ((Finset.range n).filter fun d =>
    d ≠ c ∧ ∀ t < n, min c d ≤ t → t ≤ max c d → P t).card = b - a
  have heq : (Finset.range n).filter (fun d => d ≠ c ∧ ∀ t < n, min c d ≤ t → t ≤ max c d → P t) =
      (Finset.Icc a b).erase c := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, Finset.mem_Icc]
    constructor
    · rintro ⟨hd, hdc, hall⟩
      refine ⟨hdc, ?_, ?_⟩
      · by_contra had
        have ha0 : 0 < a := by omega
        exact hl ha0 (hall (a - 1) (by omega) (by omega) (by omega))
      · by_contra hbd
        exact hr (by omega) (hall (b + 1) (by omega) (by omega) (by omega))
    · rintro ⟨hdc, had, hdb⟩
      exact ⟨by omega, hdc, fun t _ h₁ h₂ => hin t (by omega) (by omega)⟩
  rw [heq, Finset.card_erase_of_mem (by simp; omega), Nat.card_Icc]
  omega


/-! ### Inside squares row by row -/

private theorem inside_succ_iff (i : CorralInstance) (S : List (Sym2 (ℕ × ℕ))) (r c : ℕ)
    (hc : c + 1 < cols i) :
    insideS i S r c ↔ (s((r, c + 1), (r + 1, c + 1)) ∈ S ↔ ¬ insideS i S r (c + 1)) := by
  have h := count_succ (cols i) c (fun d => s((r, d), (r + 1, d)) ∈ S) (by omega)
  unfold insideS
  rw [h]
  by_cases hp : s((r, c + 1), (r + 1, c + 1)) ∈ S
  · simp only [hp, ↓reduceIte, true_iff]
    omega
  · simp only [hp, ↓reduceIte, Nat.add_zero, false_iff, not_not]

private theorem decide_inside_succ (i : CorralInstance) (S : List (Sym2 (ℕ × ℕ))) (r c : ℕ)
    (hc : c + 1 < cols i) :
    decide (insideS i S r c) =
      (decide (s((r, c + 1), (r + 1, c + 1)) ∈ S) ^^ decide (insideS i S r (c + 1))) := by
  have h := inside_succ_iff i S r c hc
  by_cases h₁ : s((r, c + 1), (r + 1, c + 1)) ∈ S <;>
    by_cases h₂ : insideS i S r (c + 1) <;> simp_all

private theorem inside_last (i : CorralInstance) (S : List (Sym2 (ℕ × ℕ))) (r : ℕ)
    (hn : 0 < cols i) :
    insideS i S r (cols i - 1) ↔ s((r, cols i), (r + 1, cols i)) ∈ S := by
  have h := count_last (cols i) (fun d => s((r, d), (r + 1, d)) ∈ S) hn
  unfold insideS
  rw [h]
  split_ifs with hp <;> simp [hp]

/-! ### Certificate records -/

/-- A record for a square: its row and column, whether it is inside the cycle, and the ends of the
runs of inside squares through it along its row (`a`, `b`) and along its column (`e₁`, `e₂`). -/
private abbrev Rec := ℕ × ℕ × Bool × ℕ × ℕ × ℕ × ℕ

/-- The row of a record. -/
private def rR (q : Rec) : ℕ := q.1
/-- The column of a record. -/
private def cR (q : Rec) : ℕ := q.2.1
/-- Whether a record's square is inside. -/
private def inR (q : Rec) : Bool := q.2.2.1
/-- The first column of a record's run along its row. -/
private def aR (q : Rec) : ℕ := q.2.2.2.1
/-- The last column of a record's run along its row. -/
private def bR (q : Rec) : ℕ := q.2.2.2.2.1
/-- The first row of a record's run along its column. -/
private def e₁R (q : Rec) : ℕ := q.2.2.2.2.2.1
/-- The last row of a record's run along its column. -/
private def e₂R (q : Rec) : ℕ := q.2.2.2.2.2.2

/-- Whether the vertical unit segment from `(r, d)` to `(r + 1, d)` joins two consecutive points of
the cycle through `C`. -/
private def segB (C : List (ℕ × ℕ)) (r d : ℕ) : Bool :=
  !pairsAll (fun p q => !decide ((p = (r, d) ∧ q = (r + 1, d)) ∨ (p = (r + 1, d) ∧ q = (r, d))))
    C (rot C)

private theorem segB_iff (C : List (ℕ × ℕ)) (r d : ℕ) (hC : C ≠ []) :
    segB C r d = true ↔ s((r, d), (r + 1, d)) ∈ cycPairs C := by
  simp only [segB, pairsAll, length_rot hC, decide_true, Bool.true_and, Bool.not_eq_true',
    List.all_eq_false, Bool.not_eq_false, decide_eq_true_eq, cycPairs, List.mem_map]
  constructor
  · rintro ⟨e, he, h⟩
    exact ⟨e, he, by rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂, Sym2.eq_swap]⟩
  · rintro ⟨e, he, h⟩
    refine ⟨e, he, ?_⟩
    rcases Sym2.eq_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨h₁, h₂⟩
    · exact Or.inr ⟨h₁, h₂⟩

/-- A record against the next one of its row (the first for the last): the same row; the next
column, or column `0` after the last; and the inside bit changes exactly at the vertical unit
segments between them, the last square being inside exactly when its right side is a segment. -/
private def stepOk (n : ℕ) (C : List (ℕ × ℕ)) (q q' : Rec) : Bool :=
  decide (rR q' = rR q) && decide (cR q < n) &&
    if cR q' = cR q + 1 then inR q == (segB C (rR q) (cR q + 1) ^^ inR q')
    else decide (cR q + 1 = n ∧ cR q' = 0) && inR q == segB C (rR q) n

/-- The checks on a row of records: the first is in column `0`, and each record against the next
one. -/
private def rowOk (n : ℕ) (C : List (ℕ × ℕ)) (rr : List Rec) : Bool :=
  rr.head?.all (fun q => cR q == 0) && pairsAll (stepOk n C) rr (rot rr)

/-- The row of the first record of a row of records (`0` for an empty row). -/
private def headRow (rr : List Rec) : ℕ := rR (rr.headD default)

/-- A row of records against the next row (the first for the last): the next row, or row `0`
after the last. -/
private def rowStep (m : ℕ) (rr rr' : List Rec) : Bool :=
  decide (headRow rr' = headRow rr + 1 ∨ (headRow rr + 1 = m ∧ headRow rr' = 0))

/-- Whether the record `q'` agrees with the runs that the record `q` gives: inside on them, and
outside just before and just after them. -/
private def runOk (q q' : Rec) : Bool :=
  decide ((rR q' = rR q ∧ aR q ≤ cR q' ∧ cR q' ≤ bR q → inR q' = true) ∧
    (rR q' = rR q ∧ (cR q' + 1 = aR q ∨ cR q' = bR q + 1) → inR q' = false) ∧
    (cR q' = cR q ∧ e₁R q ≤ rR q' ∧ rR q' ≤ e₂R q → inR q' = true) ∧
    (cR q' = cR q ∧ (rR q' + 1 = e₁R q ∨ rR q' = e₂R q + 1) → inR q' = false))

/-- The check of the record `q` of a square containing `k` (`0` for an empty square): nothing for
an empty square; otherwise the square is inside, and its runs contain it, lie in the grid, give `k`
visible squares, and agree with every record. -/
private def cellOk (m n : ℕ) (R : List (List Rec)) (k : ℕ) (q : Rec) : Bool :=
  !decide (0 < k) || (inR q && decide (aR q ≤ cR q ∧ cR q ≤ bR q ∧ bR q < n ∧ e₁R q ≤ rR q ∧
    rR q ≤ e₂R q ∧ e₂R q < m ∧ bR q + e₂R q + 1 = k + aR q + e₁R q) &&
    R.all fun rr => rr.all (runOk q))

/-- A certificate: the numbers of rows and columns, the corner points of the cycle, and the records
of the squares, row by row. -/
private abbrev Cert := (ℕ × ℕ) × List (ℕ × ℕ) × List (List Rec)

/-- The check of a certificate. -/
private def check (i : CorralInstance) (w : Cert) : Bool :=
  decide (0 < w.1.1) && decide (0 < w.1.2) && decide (i.length = w.1.1) &&
    i.all (fun row => decide (row.length = w.1.2)) && cycleOk w.1.1 w.1.2 w.2.1 &&
    decide (headRow (w.2.2.headD []) = 0) && pairsAll (rowStep w.1.1) w.2.2 (rot w.2.2) &&
    w.2.2.all (rowOk w.1.2 w.2.1) &&
    pairsAll (fun row rr => pairsAll (cellOk w.1.1 w.1.2 w.2.2) row rr) i w.2.2


/-! ### Soundness -/

private theorem headRow_eq {rr : List Rec} (h : 0 < rr.length) : headRow rr = rR rr[0] := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos h)
  rfl

private theorem check_sound {i : CorralInstance} {w : Cert} (h : check i w = true) :
    WellFormed i ∧ CorralFeasible i := by
  obtain ⟨⟨m, n⟩, C, R⟩ := w
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hm, hn⟩, hlen⟩, hrows⟩, hcyc⟩, hhead⟩, hRstep⟩, hRok⟩, hcells⟩ := h
  have hrowsi : rows i = m := hlen
  have hne : i ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hcolsi : cols i = n := by
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    exact hrows a (by simp)
  have hwf : WellFormed i :=
    ⟨by omega, by omega, fun row hrow => (hrows row hrow).trans hcolsi.symm⟩
  have hCne : C ≠ [] := by
    rintro rfl
    simp [cycleOk] at hcyc
  refine ⟨hwf, ?_⟩
  rw [pairsAll_iff] at hcells
  obtain ⟨hiR, hcells⟩ := hcells
  have hRlen : R.length = m := by omega
  have hrowlen : ∀ r (hr : r < R.length), R[r].length = n := fun r hr => by
    have := ((pairsAll_iff _ _ _).1 (hcells r (by omega) hr)).1
    rw [← this]
    exact hrows _ (List.getElem_mem _)
  have hRne : R ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hrne : ∀ r (hr : r < R.length), R[r] ≠ [] := fun r hr =>
    List.ne_nil_of_length_pos (by rw [hrowlen r hr]; exact hn)
  -- the records of each row are in columns `0, 1, …` and share the row of the first
  have hrowok : ∀ r (hr : r < R.length), (R[r].head?.all fun q => cR q == 0) = true ∧
      ∀ j (hj : j + 1 < R[r].length), stepOk n C R[r][j] R[r][j + 1] = true := fun r hr => by
    have := hRok R[r] (List.getElem_mem _)
    simp only [rowOk, Bool.and_eq_true, pairsAll_rot_iff _ _ (hrne r hr)] at this
    exact ⟨this.1, this.2.1⟩
  have hcol : ∀ r (hr : r < R.length) c (hc : c < R[r].length), cR R[r][c] = c := by
    intro r hr c
    induction c with
    | zero =>
      intro hc
      have h0 := (hrowok r hr).1
      obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hc)
      simp only [ht, List.head?_cons, Option.all_some, beq_iff_eq] at h0
      simp only [ht, List.getElem_cons_zero]
      exact h0
    | succ c ih =>
      intro hc
      have hs := (hrowok r hr).2 c hc
      have ihc := ih (by omega)
      unfold stepOk at hs
      split_ifs at hs with hif
      · rw [hif, ihc]
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        have := hrowlen r hr
        omega
  have hsame : ∀ r (hr : r < R.length) c (hc : c < R[r].length),
      rR R[r][c] = headRow R[r] := by
    intro r hr c
    induction c with
    | zero => intro hc; exact (headRow_eq hc).symm
    | succ c ih =>
      intro hc
      have hs := (hrowok r hr).2 c hc
      simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq] at hs
      rw [hs.1.1, ih (by omega)]
  have hheadrow : ∀ r (hr : r < R.length), headRow R[r] = r := by
    rw [pairsAll_rot_iff _ _ hRne] at hRstep
    intro r
    induction r with
    | zero =>
      intro hr
      obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hr)
      simp only [ht, List.headD_cons] at hhead
      simp only [ht, List.getElem_cons_zero]
      exact hhead
    | succ r ih =>
      intro hr
      have hs := hRstep.1 r hr
      simp only [rowStep, decide_eq_true_eq] at hs
      rw [ih (by omega)] at hs
      omega
  have hrow : ∀ r (hr : r < R.length) c (hc : c < R[r].length), rR R[r][c] = r := by
    intro r hr c hc
    rw [hsame r hr c hc, hheadrow r hr]
  -- the inside bits
  set S := cycPairs C
  have hin : ∀ r (hr : r < R.length) c (hc : c < R[r].length),
      inR R[r][c] = decide (insideS i S r c) := by
    intro r hr
    have hlenr := hrowlen r hr
    suffices key : ∀ k c (hc : c < R[r].length), c + k + 1 = n →
        inR R[r][c] = decide (insideS i S r c) from fun c hc => key (n - 1 - c) c hc (by omega)
    intro k
    induction k with
    | zero =>
      intro c hc hck
      have hw := ((pairsAll_rot_iff _ _ (hrne r hr)).1 ((hRok R[r] (List.getElem_mem _)) |>
        fun h => by simp only [rowOk, Bool.and_eq_true] at h; exact h.2)).2
        (Nat.zero_lt_of_lt hc)
      have hc' : c = R[r].length - 1 := by omega
      subst hc'
      have h0 : cR R[r][0] = 0 := hcol r hr 0 (by omega)
      have hl : cR R[r][R[r].length - 1] = R[r].length - 1 := hcol r hr _ (by omega)
      unfold stepOk at hw
      split_ifs at hw with hif
      · rw [h0, hl] at hif
        omega
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
      rw [hw.2.2, hrow r hr _ (by omega)]
      have := inside_last i S r (by omega)
      rw [hcolsi] at this
      rw [show R[r].length - 1 = n - 1 by omega]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, this, segB_iff _ _ _ hCne]
    | succ k ih =>
      intro c hc hck
      have hs := (hrowok r hr).2 c (by omega)
      have h1 : cR R[r][c + 1] = c + 1 := hcol r hr (c + 1) (by omega)
      have h0 : cR R[r][c] = c := hcol r hr c hc
      unfold stepOk at hs
      split_ifs at hs with hif
      swap
      · exact absurd (by rw [h1, h0]) hif
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
      rw [hs.2, ih (c + 1) (by omega) (by omega), hrow r hr c hc, h0,
        decide_inside_succ i S r c (by omega)]
      congr 1
      rw [Bool.eq_iff_iff, decide_eq_true_iff, segB_iff _ _ _ hCne]
  -- every numbered square
  have hgood : Good i S := by
    intro r hr c hc hk
    rw [hrowsi] at hr
    rw [hcolsi] at hc
    have hr' : r < i.length := by omega
    have hc' : c < i[r].length := by rw [hrows _ (List.getElem_mem _)]; exact hc
    have hrR : r < R.length := by omega
    have hcR : c < R[r].length := by rw [hrowlen r hrR]; exact hc
    have hcell := ((pairsAll_iff _ _ _).1 (hcells r hr' hrR)).2 c hc' hcR
    rw [show i[r][c] = number i r c by simp [number, List.getD_eq_getElem?_getD, hr', hc']]
      at hcell
    set q := R[r][c]
    simp only [cellOk, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcell
    rcases hcell with hk0 | ⟨⟨hqin, hac, hcb, hbn, her, hre, hem, harith⟩, hruns⟩
    · omega
    have hqr : rR q = r := hrow r hrR c hcR
    have hqc : cR q = c := hcol r hrR c hcR
    have hrun : ∀ r' (hr' : r' < R.length) c' (hc' : c' < R[r'].length),
        runOk q R[r'][c'] = true := fun r' hr' c' hc' =>
      hruns _ (List.getElem_mem _) _ (List.getElem_mem _)
    have hinsq := hin r hrR c hcR
    rw [hqin] at hinsq
    refine ⟨of_decide_eq_true hinsq.symm, ?_⟩
    have hrowc := count_run (n := cols i) (c := c) (a := aR q) (b := bR q)
      (fun t => insideS i S r t) (by omega) (by omega) (by omega)
      (fun t hat htb => by
        have ht : t < R[r].length := by rw [hrowlen r hrR]; omega
        have h := hrun r hrR t ht
        simp only [runOk, decide_eq_true_eq] at h
        have := h.1 ⟨by rw [hrow r hrR t ht, hqr], by rw [hcol r hrR t ht]; exact hat,
          by rw [hcol r hrR t ht]; exact htb⟩
        rw [hin r hrR t ht] at this
        exact of_decide_eq_true this)
      (fun ha hP => by
        have ht : aR q - 1 < R[r].length := by rw [hrowlen r hrR]; omega
        have h := hrun r hrR _ ht
        simp only [runOk, decide_eq_true_eq] at h
        have := h.2.1 ⟨by rw [hrow r hrR _ ht, hqr], Or.inl (by rw [hcol r hrR _ ht]; omega)⟩
        rw [hin r hrR _ ht] at this
        exact absurd hP (of_decide_eq_false this))
      (fun hb hP => by
        have ht : bR q + 1 < R[r].length := by rw [hrowlen r hrR]; omega
        have h := hrun r hrR _ ht
        simp only [runOk, decide_eq_true_eq] at h
        have := h.2.1 ⟨by rw [hrow r hrR _ ht, hqr], Or.inr (by rw [hcol r hrR _ ht])⟩
        rw [hin r hrR _ ht] at this
        exact absurd hP (of_decide_eq_false this))
    have hcolc := count_run (n := rows i) (c := r) (a := e₁R q) (b := e₂R q)
      (fun t => insideS i S t c) (by omega) (by omega) (by omega)
      (fun t hat htb => by
        have ht : t < R.length := by omega
        have htc : c < R[t].length := by rw [hrowlen t ht]; exact hc
        have h := hrun t ht c htc
        simp only [runOk, decide_eq_true_eq] at h
        have := h.2.2.1 ⟨by rw [hcol t ht c htc, hqc], by rw [hrow t ht c htc]; exact hat,
          by rw [hrow t ht c htc]; exact htb⟩
        rw [hin t ht c htc] at this
        exact of_decide_eq_true this)
      (fun ha hP => by
        have ht : e₁R q - 1 < R.length := by omega
        have htc : c < R[e₁R q - 1].length := by rw [hrowlen _ ht]; exact hc
        have h := hrun _ ht c htc
        simp only [runOk, decide_eq_true_eq] at h
        have := h.2.2.2 ⟨by rw [hcol _ ht c htc, hqc], Or.inl (by rw [hrow _ ht c htc]; omega)⟩
        rw [hin _ ht c htc] at this
        exact absurd hP (of_decide_eq_false this))
      (fun hb hP => by
        have ht : e₂R q + 1 < R.length := by omega
        have htc : c < R[e₂R q + 1].length := by rw [hrowlen _ ht]; exact hc
        have h := hrun _ ht c htc
        simp only [runOk, decide_eq_true_eq] at h
        have := h.2.2.2 ⟨by rw [hcol _ ht c htc, hqc], Or.inr (by rw [hrow _ ht c htc])⟩
        rw [hin _ ht c htc] at this
        exact absurd hP (of_decide_eq_false this))
    rw [visibleS, hrowc, hcolc]
    omega
  exact (corralFeasible_iff i).2 ⟨C, by rw [hrowsi, hcolsi]; exact hcyc, hgood⟩


/-! ### Completeness -/

/-- A maximal run of squares with `P` through square `c` of a line of `n` squares. -/
private theorem exists_run (P : ℕ → Prop) {n c : ℕ} (hc : c < n) (hP : P c) :
    ∃ a b, a ≤ c ∧ c ≤ b ∧ b < n ∧ (∀ t, a ≤ t → t ≤ b → P t) ∧ (0 < a → ¬ P (a - 1)) ∧
      (b + 1 < n → ¬ P (b + 1)) := by
  classical
  have hex : ∃ a, a ≤ c ∧ ∀ t, a ≤ t → t ≤ c → P t :=
    ⟨c, le_rfl, fun t h₁ h₂ => by rwa [show t = c by omega]⟩
  have ha := Nat.find_spec hex
  have hmin : ∀ a' < Nat.find hex, ¬ (a' ≤ c ∧ ∀ t, a' ≤ t → t ≤ c → P t) :=
    fun a' h => Nat.find_min hex h
  have hex' : ∃ k, c + k + 1 = n ∨ ¬ P (c + k + 1) := ⟨n - c - 1, Or.inl (by omega)⟩
  have hk := Nat.find_spec hex'
  have hkmin : ∀ k' < Nat.find hex', ¬ (c + k' + 1 = n ∨ ¬ P (c + k' + 1)) :=
    fun k' h => Nat.find_min hex' h
  have hkn : c + Nat.find hex' < n := by
    by_contra h
    exact hkmin (n - c - 1) (by omega) (Or.inl (by omega))
  refine ⟨Nat.find hex, c + Nat.find hex', ha.1, by omega, hkn, fun t hat htb => ?_,
    fun ha₀ hPa => ?_, fun hb hPb => ?_⟩
  · by_cases htc : t ≤ c
    · exact ha.2 t hat htc
    · have := hkmin (t - c - 1) (by omega)
      simp only [not_or, not_not] at this
      rw [show c + (t - c - 1) + 1 = t by omega] at this
      exact this.2
  · apply hmin (Nat.find hex - 1) (by omega)
    refine ⟨by omega, fun t h₁ h₂ => ?_⟩
    by_cases h : t = Nat.find hex - 1
    · rwa [h]
    · exact ha.2 t (by omega) h₂
  · rcases hk with hk | hk
    · omega
    · exact hk hPb

open Classical in
/-- The ends of a maximal run of squares with `P` through square `c` of a line of `n` squares when
`c` has `P`, and `(c, c)` otherwise. -/
private noncomputable def runOf (P : ℕ → Prop) (n c : ℕ) : ℕ × ℕ :=
  if h : c < n ∧ P c then
    (Classical.choose (exists_run P h.1 h.2),
      Classical.choose (Classical.choose_spec (exists_run P h.1 h.2)))
  else (c, c)

private theorem runOf_spec (P : ℕ → Prop) {n c : ℕ} (hc : c < n) (hP : P c) :
    (runOf P n c).1 ≤ c ∧ c ≤ (runOf P n c).2 ∧ (runOf P n c).2 < n ∧
      (∀ t, (runOf P n c).1 ≤ t → t ≤ (runOf P n c).2 → P t) ∧
      (0 < (runOf P n c).1 → ¬ P ((runOf P n c).1 - 1)) ∧
      ((runOf P n c).2 + 1 < n → ¬ P ((runOf P n c).2 + 1)) := by
  classical
  unfold runOf
  split
  · rename_i h
    exact Classical.choose_spec (Classical.choose_spec (exists_run P h.1 h.2))
  · rename_i h
    exact absurd ⟨hc, hP⟩ h

/-- The record of square `(r, c)` for the segments `S`. -/
private noncomputable def mkRec (i : CorralInstance) (S : List (Sym2 (ℕ × ℕ))) (r c : ℕ) : Rec :=
  (r, c, decide (insideS i S r c), (runOf (fun t => insideS i S r t) (cols i) c).1,
    (runOf (fun t => insideS i S r t) (cols i) c).2,
    (runOf (fun t => insideS i S t c) (rows i) r).1,
    (runOf (fun t => insideS i S t c) (rows i) r).2)

private theorem check_of_records {i : CorralInstance} (hwf : WellFormed i) {C : List (ℕ × ℕ)}
    (hC : cycleOk (rows i) (cols i) C = true) (hg : Good i (cycPairs C)) (R : List (List Rec))
    (hRlen : R.length = rows i) (hRrow : ∀ r (hr : r < R.length), R[r].length = cols i)
    (hRget : ∀ r (hr : r < R.length) c (hc : c < R[r].length), R[r][c] = mkRec i (cycPairs C) r c) :
    check i ((rows i, cols i), C, R) = true := by
  obtain ⟨hm, hn, hrows⟩ := hwf
  have hCne : C ≠ [] := by
    rintro rfl
    simp [cycleOk] at hC
  have hRne : R ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hmem : ∀ rr ∈ R, ∀ q ∈ rr, ∃ r < rows i, ∃ c < cols i, q = mkRec i (cycPairs C) r c := by
    intro rr hrr q hq
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hrr
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hq
    exact ⟨r, by omega, c, by rw [hRrow r hr] at hc; exact hc, hRget r hr c hc⟩
  have hhead : ∀ r (hr : r < R.length), headRow R[r] = r := by
    intro r hr
    have h0 : 0 < R[r].length := by rw [hRrow r hr]; exact hn
    rw [headRow_eq h0, hRget r hr 0 h0]
    rfl
  simp only [check, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨decide_eq_true hm, decide_eq_true hn⟩, decide_eq_true rfl⟩,
    fun row hrow => decide_eq_true (hrows row hrow)⟩, hC⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- the first row of records is row `0`
    have h0 : 0 < R.length := by omega
    have := hhead 0 h0
    obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos h0)
    subst ht
    exact decide_eq_true this
  · rw [pairsAll_rot_iff _ _ hRne]
    refine ⟨fun r hr => ?_, fun h => ?_⟩
    · rw [rowStep, decide_eq_true_iff, hhead r (by omega), hhead (r + 1) hr]
      omega
    · rw [rowStep, decide_eq_true_iff, hhead (R.length - 1) (by omega), hhead 0 h]
      omega
  · intro rr hrr
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hrr
    have hlen : R[r].length = cols i := hRrow r hr
    have hrne : R[r] ≠ [] := List.ne_nil_of_length_pos (by rw [hlen]; exact hn)
    simp only [rowOk, Bool.and_eq_true, pairsAll_rot_iff _ _ hrne]
    refine ⟨?_, fun c hc => ?_, fun h => ?_⟩
    · have h0 : 0 < R[r].length := by rw [hlen]; exact hn
      have := hRget r hr 0 h0
      obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos h0)
      simp only [ht, List.getElem_cons_zero] at this
      simp [ht, this, mkRec, cR]
    · have hc' : c < R[r].length := by omega
      rw [hRget r hr c hc', hRget r hr (c + 1) hc]
      have hcn : c + 1 < cols i := by rw [← hlen]; exact hc
      simp only [stepOk, mkRec, rR, cR, inR, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq]
      refine ⟨⟨trivial, decide_eq_true (by omega)⟩, ?_⟩
      rw [decide_inside_succ i _ r c hcn]
      congr 1
      rw [Bool.eq_iff_iff, decide_eq_true_iff, segB_iff _ _ _ hCne]
    · have hl : R[r].length - 1 < R[r].length := by omega
      rw [hRget r hr _ hl, hRget r hr 0 h]
      have hl' : R[r].length - 1 = cols i - 1 := by rw [hlen]
      have hne : ¬ (0 = cols i - 1 + 1) := by omega
      simp only [stepOk, mkRec, rR, cR, inR, hl', hne, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq]
      refine ⟨⟨trivial, by omega⟩, ⟨by omega, trivial⟩, ?_⟩
      rw [Bool.eq_iff_iff, decide_eq_true_iff, inside_last i _ r hn, segB_iff _ _ _ hCne]
  · rw [pairsAll_iff]
    refine ⟨by rw [hRlen]; rfl, fun r hr hrR => ?_⟩
    rw [pairsAll_iff]
    have hlen : R[r].length = cols i := hRrow r hrR
    have hirow : i[r].length = cols i := hrows _ (List.getElem_mem _)
    refine ⟨by omega, fun c hc hcR => ?_⟩
    rw [hRget r hrR c hcR]
    have hk : number i r c = i[r][c] := by simp [number, List.getD_eq_getElem?_getD, hr, hc]
    unfold cellOk
    by_cases h0 : i[r][c] = 0
    · simp [h0]
    have hpos : 0 < number i r c := by rw [hk]; omega
    have hr' : r < rows i := hr
    have hc' : c < cols i := by omega
    obtain ⟨hins, hvis⟩ := hg r hr' c hc' hpos
    set S := cycPairs C
    have hrun := runOf_spec (fun t => insideS i S r t) hc' hins
    have hcrun := runOf_spec (fun t => insideS i S t c) hr' hins
    have hrowc := count_run (fun t => insideS i S r t) hrun.1 hrun.2.1 hrun.2.2.1 hrun.2.2.2.1
      hrun.2.2.2.2.1 hrun.2.2.2.2.2
    have hcolc := count_run (fun t => insideS i S t c) hcrun.1 hcrun.2.1 hcrun.2.2.1
      hcrun.2.2.2.1 hcrun.2.2.2.2.1 hcrun.2.2.2.2.2
    rw [visibleS, hrowc, hcolc, hk] at hvis
    simp only [mkRec, rR, cR, inR, aR, bR, e₁R, e₂R, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine Or.inr ⟨⟨hins, decide_eq_true ⟨hrun.1, hrun.2.1, hrun.2.2.1, hcrun.1, hcrun.2.1,
      hcrun.2.2.1, by omega⟩⟩, fun rr hrr q' hq' => ?_⟩
    obtain ⟨r', hr'', c', hc'', rfl⟩ := hmem rr hrr q' hq'
    simp only [runOk, mkRec, rR, cR, inR, aR, bR, e₁R, e₂R, decide_eq_true_eq,
      decide_eq_false_iff_not]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨rfl, h₁, h₂⟩
      exact hrun.2.2.2.1 c' h₁ h₂
    · rintro ⟨rfl, h | h⟩
      · have := hrun.2.2.2.2.1 (by omega)
        rwa [show (runOf (fun t => insideS i S r' t) (cols i) c).1 - 1 = c' by omega] at this
      · have := hrun.2.2.2.2.2 (by omega)
        rwa [← h] at this
    · rintro ⟨rfl, h₁, h₂⟩
      exact hcrun.2.2.2.1 r' h₁ h₂
    · rintro ⟨rfl, h | h⟩
      · have := hcrun.2.2.2.2.1 (by omega)
        rwa [show (runOf (fun t => insideS i S t c') (rows i) r).1 - 1 = r' by omega] at this
      · have := hcrun.2.2.2.2.2 (by omega)
        rwa [← h] at this


/-! ### Verification on the encodings -/

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open BanksWinner (natEqRaw arcEqRaw)

/-- The encoding of a list rotated by one place: the frames after the first, then the first. -/
private def rotR (w : List Bool) : List Bool := afterFrame w ++ delimit (firstFrame w)

private theorem decode_rotR {α : Type} [MetaMathlibExt.BitstringEncoding α] [Inhabited α]
    {w : List Bool} {l : List α} (hw : bitDecode (α := List α) w = some l) (hl : l ≠ []) :
    bitDecode (α := List α) (rotR w) = some (rot l) := by
  obtain ⟨bs, rfl, hf⟩ := ResourceConstrainedScheduling.blocks_of_decode hw
  cases hf with
  | nil => exact absurd rfl hl
  | @cons b a bs t hb hrest =>
    rw [List.map_cons, List.flatten_cons] at hw ⊢
    rw [decode_list_delimit, hb] at hw
    simp only [Option.bind_some, Option.map_eq_some_iff, List.cons.injEq, true_and] at hw
    obtain ⟨t', ht', rfl⟩ := hw
    -- Appending a frame that decodes to `a` appends `a` to the decoded list.
    have snoc : ∀ (u : List α) (z : List Bool), bitDecode (α := List α) z = some u →
        bitDecode (α := List α) (z ++ delimit b) = some (u ++ [a]) := by
      intro u
      induction u with
      | nil =>
        intro z hz
        obtain ⟨cs, rfl, hcs⟩ := ResourceConstrainedScheduling.blocks_of_decode hz
        cases hcs
        rw [List.map_nil, List.flatten_nil, List.nil_append, ← List.append_nil (delimit b),
          decode_list_delimit, hb]
        rfl
      | cons a' u ih =>
        intro z hz
        obtain ⟨cs, rfl, hcs⟩ := ResourceConstrainedScheduling.blocks_of_decode hz
        cases hcs with
        | cons hc' _ =>
          rw [List.map_cons, List.flatten_cons] at hz ⊢
          rw [decode_list_delimit, hc'] at hz
          simp only [Option.bind_some, Option.map_eq_some_iff, List.cons.injEq, true_and] at hz
          obtain ⟨u', hu', rfl⟩ := hz
          rw [List.append_assoc, decode_list_delimit, hc', ih _ hu']
          rfl
    rw [rotR, firstFrame_delimit, afterFrame_delimit, snoc _ _ ht']
    rfl

private theorem all2_rotR {α : Type} [MetaMathlibExt.BitstringEncoding α] [Inhabited α]
    {P : List Bool → List Bool → List Bool → Bool} {Q : α → α → Bool} {c w : List Bool}
    {l : List α} (hw : bitDecode (α := List α) w = some l)
    (hPQ : ∀ x y a b, bitDecode (α := α) x = some a → bitDecode (α := α) y = some b →
      P c x y = Q a b) :
    all2 P c w (rotR w) = pairsAll Q l (rot l) := by
  rcases eq_or_ne l [] with rfl | hl
  · obtain ⟨bs, rfl, hf⟩ := ResourceConstrainedScheduling.blocks_of_decode hw
    cases hf
    have h₁ : firstFrame [] = [] := rfl
    have h₂ : afterFrame [] = [] := rfl
    simp only [List.map_nil, List.flatten_nil, rotR, h₁, h₂, List.nil_append]
    rw [← List.append_nil (delimit []), all2, blocks_delimit]
    rfl
  · rw [all2_decode hw (decode_rotR hw hl) hPQ]
    rfl


/-- The binary encoding of the sum of the numbers that two payloads denote. -/
private def addN (a b : List Bool) : List Bool := encodeNat (decodeNat a + decodeNat b)

/-- The binary encoding of the successor of the number that a payload denotes. -/
private def succN (a : List Bool) : List Bool := addN a (encodeNat 1)

-- The fields of a record, read on its encoding.
private def rowF (p : List Bool) : List Bool := firstFrame p
private def colF (p : List Bool) : List Bool := firstFrame (afterFrame p)
private def inF (p : List Bool) : Bool := (firstFrame (afterFrame (afterFrame p))).headD false
private def aF (p : List Bool) : List Bool := firstFrame (afterFrame (afterFrame (afterFrame p)))
private def bF (p : List Bool) : List Bool :=
  firstFrame (afterFrame (afterFrame (afterFrame (afterFrame p))))
private def e₁F (p : List Bool) : List Bool :=
  firstFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame p)))))
private def e₂F (p : List Bool) : List Bool :=
  afterFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame p)))))

private theorem fields_of_decode {p : List Bool} {q : Rec}
    (h : bitDecode (α := Rec) p = some q) :
    decodeNat (rowF p) = rR q ∧ decodeNat (colF p) = cR q ∧ inF p = inR q ∧
      decodeNat (aF p) = aR q ∧ decodeNat (bF p) = bR q ∧ decodeNat (e₁F p) = e₁R q ∧
        decodeNat (e₂F p) = e₂R q := by
  obtain ⟨r, c, b, a, b', e, e'⟩ := q
  obtain ⟨h₀, h⟩ := decode_pair_fields h
  obtain ⟨h₁, h⟩ := decode_pair_fields h
  obtain ⟨h₂, h⟩ := decode_pair_fields h
  obtain ⟨h₃, h⟩ := decode_pair_fields h
  obtain ⟨h₄, h⟩ := decode_pair_fields h
  obtain ⟨h₅, h₆⟩ := decode_pair_fields h
  refine ⟨Option.some.inj h₀, Option.some.inj h₁, ?_, Option.some.inj h₃, Option.some.inj h₄,
    Option.some.inj h₅, Option.some.inj h₆⟩
  simp [inF, bool_eq_of_decode h₂, inR]

/-- The test of a cycle step from the point `p` to the point `q` against the vertical unit segment
from `(r, d)` to `(r + 1, d)`, read on `delimit r ++ d`: true when the step is not that segment. -/
private def segStepR (rd p q : List Bool) : Bool :=
  !((arcEqRaw rd p && arcEqRaw (delimit (succN (firstFrame rd)) ++ afterFrame rd) q) ||
    (arcEqRaw (delimit (succN (firstFrame rd)) ++ afterFrame rd) p && arcEqRaw rd q))

/-- `segB` on the encodings of the cycle's points and of the two numbers. -/
private def segR (C r d : List Bool) : Bool := !all2 segStepR (delimit r ++ d) C (rotR C)

private theorem segR_eq {C : List Bool} {Cl : List (ℕ × ℕ)}
    (hC : bitDecode (α := List (ℕ × ℕ)) C = some Cl) (r d : List Bool) :
    segR C r d = segB Cl (decodeNat r) (decodeNat d) := by
  rw [segR, segB, all2_rotR hC]
  intro x y a b hx hy
  have hx₁ := Option.some.inj (decode_pair_fields hx).1
  have hx₂ := Option.some.inj (decode_pair_fields hx).2
  have hy₁ := Option.some.inj (decode_pair_fields hy).1
  have hy₂ := Option.some.inj (decode_pair_fields hy).2
  simp only [segStepR, arcEqRaw, firstFrame_delimit, afterFrame_delimit, succN, addN,
    Computability.decode_encodeNat, hx₁, hx₂, hy₁, hy₂]
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  simp only [Prod.mk.injEq]
  by_cases h₁ : a₁ = decodeNat r <;> by_cases h₂ : a₂ = decodeNat d <;>
    by_cases h₃ : b₁ = decodeNat r + 1 <;> by_cases h₄ : b₂ = decodeNat d <;>
    by_cases h₅ : a₁ = decodeNat r + 1 <;> by_cases h₆ : b₁ = decodeNat r <;> simp_all


private theorem head_of_decode {α : Type} [MetaMathlibExt.BitstringEncoding α] {w : List Bool}
    {a : α} {t : List α} (hw : bitDecode (α := List α) w = some (a :: t)) :
    bitDecode (α := α) (firstFrame w) = some a := by
  obtain ⟨bs, rfl, hf⟩ := ResourceConstrainedScheduling.blocks_of_decode hw
  cases hf with
  | cons hb _ => rwa [List.map_cons, List.flatten_cons, firstFrame_delimit]

private theorem headRow_of_decode {w : List Bool} {l : List Rec}
    (hw : bitDecode (α := List Rec) w = some l) : decodeNat (rowF (firstFrame w)) = headRow l := by
  cases l with
  | nil =>
    obtain ⟨bs, rfl, hf⟩ := ResourceConstrainedScheduling.blocks_of_decode hw
    cases hf
    rfl
  | cons q t => exact (fields_of_decode (head_of_decode hw)).1

/-- `stepOk` on the encodings, with `delimit n ++ C` as context. -/
private def stepR (nC x y : List Bool) : Bool :=
  natEqRaw (rowF x) (rowF y) && decide (decodeNat (colF x) < decodeNat (firstFrame nC)) &&
    if natEqRaw (succN (colF x)) (colF y) then
      inF x == (segR (afterFrame nC) (rowF x) (succN (colF x)) ^^ inF y)
    else (natEqRaw (firstFrame nC) (succN (colF x)) && natEqRaw [] (colF y)) &&
      inF x == segR (afterFrame nC) (rowF x) (firstFrame nC)

private theorem stepR_eq {n C : List Bool} {Cl : List (ℕ × ℕ)}
    (hC : bitDecode (α := List (ℕ × ℕ)) C = some Cl) {x y : List Bool} {q q' : Rec}
    (hx : bitDecode (α := Rec) x = some q) (hy : bitDecode (α := Rec) y = some q') :
    stepR (delimit n ++ C) x y = stepOk (decodeNat n) Cl q q' := by
  obtain ⟨hx₀, hx₁, hx₂, -⟩ := fields_of_decode hx
  obtain ⟨hy₀, hy₁, hy₂, -⟩ := fields_of_decode hy
  simp only [stepR, stepOk, natEqRaw, firstFrame_delimit, afterFrame_delimit, segR_eq hC, succN,
    addN, Computability.decode_encodeNat, show decodeNat [] = 0 from rfl, hx₀, hx₁, hx₂, hy₀, hy₁,
    hy₂, decide_eq_true_eq, Bool.decide_and]

/-- `rowOk` on the encodings, with `delimit n ++ C` as context. -/
private def rowOkR (nC rr : List Bool) : Bool :=
  natEqRaw [] (colF (firstFrame rr)) && all2 stepR nC rr (rotR rr)

private theorem rowOkR_eq {n C : List Bool} {Cl : List (ℕ × ℕ)}
    (hC : bitDecode (α := List (ℕ × ℕ)) C = some Cl) {rr : List Bool} {l : List Rec}
    (hrr : bitDecode (α := List Rec) rr = some l) :
    rowOkR (delimit n ++ C) rr = rowOk (decodeNat n) Cl l := by
  rw [rowOkR, rowOk, all2_rotR hrr fun x y a b hx hy => stepR_eq hC hx hy]
  congr 1
  cases l with
  | nil =>
    obtain ⟨bs, rfl, hf⟩ := ResourceConstrainedScheduling.blocks_of_decode hrr
    cases hf
    rfl
  | cons q t =>
    rw [natEqRaw, (fields_of_decode (head_of_decode hrr)).2.1, show decodeNat [] = 0 from rfl]
    simp only [List.head?_cons, Option.all_some]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]

/-- `rowStep` on the encodings, with the number of rows as context. -/
private def rowStepR (m x y : List Bool) : Bool :=
  natEqRaw (succN (rowF (firstFrame x))) (rowF (firstFrame y)) ||
    (natEqRaw m (succN (rowF (firstFrame x))) && natEqRaw [] (rowF (firstFrame y)))

private theorem rowStepR_eq (m : List Bool) {x y : List Bool} {l l' : List Rec}
    (hx : bitDecode (α := List Rec) x = some l) (hy : bitDecode (α := List Rec) y = some l') :
    rowStepR m x y = rowStep (decodeNat m) l l' := by
  simp only [rowStepR, rowStep, natEqRaw, succN, addN, Computability.decode_encodeNat,
    show decodeNat [] = 0 from rfl, headRow_of_decode hx, headRow_of_decode hy, Bool.decide_or,
    Bool.decide_and]


/-- Whether the first payload denotes a number at most the second's. -/
private def leN (a b : List Bool) : Bool := !decide (decodeNat b < decodeNat a)

@[simp] private theorem leN_eq (a b : List Bool) :
    leN a b = decide (decodeNat a ≤ decodeNat b) := by
  simp only [leN, ← decide_not, Nat.not_lt]

/-- `runOk` on the encodings of the two records. -/
private def runOkR (x y : List Bool) : Bool :=
  (!(natEqRaw (rowF x) (rowF y) && (leN (aF x) (colF y) && leN (colF y) (bF x))) || inF y) &&
    ((!(natEqRaw (rowF x) (rowF y) &&
        (natEqRaw (aF x) (succN (colF y)) || natEqRaw (succN (bF x)) (colF y))) || !inF y) &&
    ((!(natEqRaw (colF x) (colF y) && (leN (e₁F x) (rowF y) && leN (rowF y) (e₂F x))) || inF y) &&
    (!(natEqRaw (colF x) (colF y) &&
        (natEqRaw (e₁F x) (succN (rowF y)) || natEqRaw (succN (e₂F x)) (rowF y))) || !inF y)))

private theorem runOkR_eq {x y : List Bool} {q q' : Rec} (hx : bitDecode (α := Rec) x = some q)
    (hy : bitDecode (α := Rec) y = some q') : runOkR x y = runOk q q' := by
  obtain ⟨hx₀, hx₁, -, hx₃, hx₄, hx₅, hx₆⟩ := fields_of_decode hx
  obtain ⟨hy₀, hy₁, hy₂, -⟩ := fields_of_decode hy
  simp only [runOkR, runOk, natEqRaw, leN_eq, succN, addN, Computability.decode_encodeNat, hx₀,
    hx₁, hx₃, hx₄, hx₅, hx₆, hy₀, hy₁, hy₂]
  have hle : ∀ u v : ℕ, (!decide (u ≤ v)) = decide (v < u) := fun u v => by
    by_cases h : u ≤ v
    · simp [h, Nat.not_lt.2 h]
    · simp [h, Nat.lt_of_not_le h]
  cases inR q' <;> simp [imp_iff_not_or, Bool.decide_and, Bool.decide_or, hle]


/-- `cellOk` on the encodings, with `delimit m ++ (delimit n ++ R)` as context. -/
private def cellR (mnR k x : List Bool) : Bool :=
  !decide (0 < decodeNat k) || (inF x && (leN (aF x) (colF x) && (leN (colF x) (bF x) &&
    (decide (decodeNat (bF x) < decodeNat (firstFrame (afterFrame mnR))) &&
      (leN (e₁F x) (rowF x) && (leN (rowF x) (e₂F x) &&
        (decide (decodeNat (e₂F x) < decodeNat (firstFrame mnR)) &&
          natEqRaw (addN (addN k (aF x)) (e₁F x)) (succN (addN (bF x) (e₂F x))))))))) &&
    allF (fun c rr => allF runOkR c rr) x (afterFrame (afterFrame mnR)))

private theorem cellR_eq (m n : List Bool) {R : List Bool} {Rl : List (List Rec)}
    (hR : bitDecode (α := List (List Rec)) R = some Rl) {k x : List Bool} {kn : ℕ} {q : Rec}
    (hk : bitDecode (α := ℕ) k = some kn) (hx : bitDecode (α := Rec) x = some q) :
    cellR (delimit m ++ (delimit n ++ R)) k x = cellOk (decodeNat m) (decodeNat n) Rl kn q := by
  obtain ⟨hx₀, hx₁, hx₂, hx₃, hx₄, hx₅, hx₆⟩ := fields_of_decode hx
  have hall : allF (fun c rr => allF runOkR c rr) x R = Rl.all fun rr => rr.all (runOk q) :=
    allF_decode hR fun b rr hb => allF_decode hb fun y q' hy => runOkR_eq hx hy
  simp only [cellR, cellOk, natEqRaw, leN_eq, firstFrame_delimit, afterFrame_delimit, hall, succN,
    addN, Computability.decode_encodeNat, Option.some.inj hk, hx₀, hx₁, hx₂, hx₃, hx₄, hx₅, hx₆,
    Bool.decide_and]

/-- The cell checks on the encodings of the grid and of the records. -/
private def cellsR (mnR x R : List Bool) : Bool :=
  all2 (fun c row rr => all2 cellR c row rr) mnR x R

private theorem cellsR_eq (m n : List Bool) {x R : List Bool} {i : CorralInstance}
    {Rl : List (List Rec)} (hx : bitDecode (α := CorralInstance) x = some i)
    (hR : bitDecode (α := List (List Rec)) R = some Rl) :
    cellsR (delimit m ++ (delimit n ++ R)) x R =
      pairsAll (fun row rr => pairsAll (cellOk (decodeNat m) (decodeNat n) Rl) row rr) i Rl :=
  all2_decode hx hR fun _ _ _ _ hrow hrr =>
    all2_decode hrow hrr fun _ _ _ _ hk hq => cellR_eq m n hR hk hq

/-- Adjacency of two corner points on their encodings. -/
private def adjR (_c p q : List Bool) : Bool :=
  ((natEqRaw (firstFrame q) (succN (firstFrame p)) ||
      natEqRaw (firstFrame p) (succN (firstFrame q))) &&
    natEqRaw (afterFrame q) (afterFrame p)) ||
  ((natEqRaw (afterFrame q) (succN (afterFrame p)) ||
      natEqRaw (afterFrame p) (succN (afterFrame q))) &&
    natEqRaw (firstFrame q) (firstFrame p))

private theorem adjR_eq (c : List Bool) {x y : List Bool} {a b : ℕ × ℕ}
    (hx : bitDecode (α := ℕ × ℕ) x = some a) (hy : bitDecode (α := ℕ × ℕ) y = some b) :
    adjR c x y = decide (adjN a b) := by
  have hx₁ := Option.some.inj (decode_pair_fields hx).1
  have hx₂ := Option.some.inj (decode_pair_fields hx).2
  have hy₁ := Option.some.inj (decode_pair_fields hy).1
  have hy₂ := Option.some.inj (decode_pair_fields hy).2
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [adjR, natEqRaw, succN, addN, Computability.decode_encodeNat, hx₁, hx₂, hy₁, hy₂,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, adjN]

/-- `cycleOk` on the encodings of the two numbers and of the cycle's points. -/
private def cycleOkR (m n C : List Bool) : Bool :=
  frameLt (encodeNat 2) C && BanksWinner.nodupRaw false C &&
    allF (fun mn p => leN (firstFrame p) (firstFrame mn) && leN (afterFrame p) (afterFrame mn))
      (delimit m ++ n) C &&
    all2 adjR [] C (rotR C)

private theorem cycleOkR_eq (m n : List Bool) {C : List Bool} {Cl : List (ℕ × ℕ)}
    (hC : bitDecode (α := List (ℕ × ℕ)) C = some Cl) :
    cycleOkR m n C = cycleOk (decodeNat m) (decodeNat n) Cl := by
  have h₁ : frameLt (encodeNat 2) C = decide (3 ≤ Cl.length) := by
    rw [frameLt_decode hC, Computability.decode_encodeNat, Bool.eq_iff_iff, decide_eq_true_iff,
      decide_eq_true_iff]
    omega
  have h₃ : allF (fun mn p => leN (firstFrame p) (firstFrame mn) &&
      leN (afterFrame p) (afterFrame mn)) (delimit m ++ n) C =
        Cl.all fun q => decide (q.1 ≤ decodeNat m ∧ q.2 ≤ decodeNat n) :=
    allF_decode hC fun b a hb => by
      have hb₁ := Option.some.inj (decode_pair_fields hb).1
      have hb₂ := Option.some.inj (decode_pair_fields hb).2
      simp only [leN_eq, firstFrame_delimit, afterFrame_delimit, hb₁, hb₂, Bool.decide_and]
  rw [cycleOkR, cycleOk, h₁, BanksWinner.nodupRaw_pair hC, h₃,
    all2_rotR hC fun _ _ _ _ hx hy => adjR_eq [] hx hy]


/-- `check` on the encodings of the grid and of the certificate. -/
private def checkR (x w : List Bool) : Bool :=
  decide (0 < decodeNat (firstFrame (firstFrame w))) &&
    decide (0 < decodeNat (afterFrame (firstFrame w))) &&
    frameCountEq (firstFrame (firstFrame w)) x &&
    allF (fun n row => frameCountEq n row) (afterFrame (firstFrame w)) x &&
    cycleOkR (firstFrame (firstFrame w)) (afterFrame (firstFrame w)) (firstFrame (afterFrame w)) &&
    natEqRaw [] (rowF (firstFrame (firstFrame (afterFrame (afterFrame w))))) &&
    all2 rowStepR (firstFrame (firstFrame w)) (afterFrame (afterFrame w))
      (rotR (afterFrame (afterFrame w))) &&
    allF rowOkR (delimit (afterFrame (firstFrame w)) ++ firstFrame (afterFrame w))
      (afterFrame (afterFrame w)) &&
    cellsR (delimit (firstFrame (firstFrame w)) ++ (delimit (afterFrame (firstFrame w)) ++
      afterFrame (afterFrame w))) x (afterFrame (afterFrame w))

private theorem checkR_eq {x w : List Bool} {i : CorralInstance} {c : Cert}
    (hx : bitDecode (α := CorralInstance) x = some i) (hw : bitDecode (α := Cert) w = some c) :
    checkR x w = check i c := by
  obtain ⟨⟨m, n⟩, C, R⟩ := c
  obtain ⟨hmn, hCR⟩ := decode_pair_fields hw
  obtain ⟨hm, hn⟩ := decode_pair_fields hmn
  obtain ⟨hC, hR⟩ := decode_pair_fields hCR
  have hm' : decodeNat (firstFrame (firstFrame w)) = m := Option.some.inj hm
  have hn' : decodeNat (afterFrame (firstFrame w)) = n := Option.some.inj hn
  have hhead : decodeNat (rowF (firstFrame (firstFrame (afterFrame (afterFrame w))))) =
      headRow (R.headD []) := by
    cases R with
    | nil =>
      obtain ⟨bs, hb, hf⟩ := ResourceConstrainedScheduling.blocks_of_decode hR
      cases hf
      rw [hb]
      rfl
    | cons rr t => exact headRow_of_decode (head_of_decode hR)
  have hrows : allF (fun n row => frameCountEq n row) (afterFrame (firstFrame w)) x =
      i.all fun row => decide (row.length = n) :=
    allF_decode hx fun b row hb => by rw [frameCountEq_decode hb, hn']
  have hcells := cellsR_eq (firstFrame (firstFrame w)) (afterFrame (firstFrame w)) hx hR
  rw [hm', hn'] at hcells
  have hrok : allF rowOkR (delimit (afterFrame (firstFrame w)) ++ firstFrame (afterFrame w))
      (afterFrame (afterFrame w)) = R.all (rowOk n C) :=
    allF_decode hR fun b rr hb => by rw [rowOkR_eq hC hb, hn']
  have hrstep : all2 rowStepR (firstFrame (firstFrame w)) (afterFrame (afterFrame w))
      (rotR (afterFrame (afterFrame w))) = pairsAll (rowStep m) R (rot R) := by
    rw [all2_rotR hR fun _ _ _ _ hx hy => rowStepR_eq _ hx hy, hm']
  rw [checkR, check, natEqRaw, frameCountEq_decode hx, hrows, cycleOkR_eq _ _ hC, hm', hn', hhead,
    show decodeNat [] = 0 from rfl, hrstep, hrok, hcells]

/-- The verifier: the check on the encodings, for a grid and a certificate that decode. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := CorralInstance) q.1).isSome &&
    ((bitDecode (α := Cert) q.2).isSome && checkR q.1 q.2)


/-! ### Running time -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

section Poly

variable {a b c : List Bool → List Bool}

private theorem polyLeN (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => leN (a s) (b s) := polyNotB (polyNatLt hb ha)

private theorem polyAddN (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => addN (a s) (b s) := polyEncodeAdd ha hb

private theorem polySuccN (ha : IsPolyTime a) : IsPolyTime fun s => succN (a s) :=
  polyEncodeAdd ha (polyConst _)

private theorem polyRotR (ha : IsPolyTime a) : IsPolyTime fun s => rotR (a s) :=
  StreamScan.polyAppend (ha.comp polyAfterFrame)
    ((ha.comp polyFirstFrame).comp StreamScan.polyDelimit)

/-- The fields of a record, read on a polynomial-time encoding of it, are polynomial-time. -/
private theorem polyReads (ha : IsPolyTime a) :
    IsPolyTime (fun s => rowF (a s)) ∧ IsPolyTime (fun s => colF (a s)) ∧
      IsPolyTime (fun s => inF (a s)) ∧ IsPolyTime (fun s => aF (a s)) ∧
      IsPolyTime (fun s => bF (a s)) ∧ IsPolyTime (fun s => e₁F (a s)) ∧
      IsPolyTime (fun s => e₂F (a s)) := by
  refine ⟨ha.comp polyFirstFrame, (ha.comp polyAfterFrame).comp polyFirstFrame,
    polyHead (((ha.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame), ?_⟩
  have d₃ := ((ha.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  have d₅ := (d₃.comp polyAfterFrame).comp polyAfterFrame
  exact ⟨d₃.comp polyFirstFrame, (d₃.comp polyAfterFrame).comp polyFirstFrame,
    d₅.comp polyFirstFrame, d₅.comp polyAfterFrame⟩

private theorem polySegStepR (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => segStepR (a s) (b s) (c s) := by
  have arc {k p : List Bool → List Bool} (hk : IsPolyTime k) (hp : IsPolyTime p) :
      IsPolyTime fun s => arcEqRaw (k s) (p s) :=
    combine Bool.and (polyNatEq (hp.comp polyFirstFrame) (hk.comp polyFirstFrame))
      (polyNatEq (hp.comp polyAfterFrame) (hk.comp polyAfterFrame))
  have up := polyPack (polySuccN (ha.comp polyFirstFrame)) (ha.comp polyAfterFrame)
  exact polyNotB (combine Bool.or (combine Bool.and (arc ha hb) (arc up hc))
    (combine Bool.and (arc up hb) (arc ha hc)))

private theorem polySegR (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => segR (a s) (b s) (c s) := by
  have steps := polyAll2 (polySegStepR polyFirstFrame (polyAfterFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyAfterFrame)) (polyPack hb hc) ha (polyRotR ha)
  exact polyNotB steps

private theorem polyStepR (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => stepR (a s) (b s) (c s) := by
  obtain ⟨x₀, x₁, xin, -⟩ := polyReads hb
  obtain ⟨y₀, y₁, yin, -⟩ := polyReads hc
  have n := ha.comp polyFirstFrame
  have C := ha.comp polyAfterFrame
  have sx := polySuccN x₁
  exact combine Bool.and (combine Bool.and (polyNatEq y₀ x₀) (polyNatLt x₁ n))
    (polyIteB (polyNatEq y₁ sx) (combine (· == ·) xin (combine Bool.xor (polySegR C x₀ sx) yin))
      (combine Bool.and (combine Bool.and (polyNatEq sx n) (polyNatEq y₁ (polyConst [])))
        (combine (· == ·) xin (polySegR C x₀ n))))

private theorem polyRowOkR (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => rowOkR (a s) (b s) :=
  combine Bool.and (polyNatEq (polyReads (hb.comp polyFirstFrame)).2.1 (polyConst []))
    (polyAll2 (polyStepR polyFirstFrame (polyAfterFrame.comp polyFirstFrame)
      (polyAfterFrame.comp polyAfterFrame)) ha hb (polyRotR hb))

private theorem polyRowStepR (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => rowStepR (a s) (b s) (c s) := by
  have x₀ := (polyReads (hb.comp polyFirstFrame)).1
  have y₀ := (polyReads (hc.comp polyFirstFrame)).1
  exact combine Bool.or (polyNatEq y₀ (polySuccN x₀))
    (combine Bool.and (polyNatEq (polySuccN x₀) ha) (polyNatEq y₀ (polyConst [])))

private theorem polyRunOkR (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => runOkR (a s) (b s) := by
  obtain ⟨x₀, x₁, -, x₃, x₄, x₅, x₆⟩ := polyReads ha
  obtain ⟨y₀, y₁, yin, -⟩ := polyReads hb
  exact combine Bool.and
    (combine Bool.or (polyNotB (combine Bool.and (polyNatEq y₀ x₀)
      (combine Bool.and (polyLeN x₃ y₁) (polyLeN y₁ x₄)))) yin)
    (combine Bool.and
      (combine Bool.or (polyNotB (combine Bool.and (polyNatEq y₀ x₀)
        (combine Bool.or (polyNatEq (polySuccN y₁) x₃) (polyNatEq y₁ (polySuccN x₄)))))
        (polyNotB yin))
      (combine Bool.and
        (combine Bool.or (polyNotB (combine Bool.and (polyNatEq y₁ x₁)
          (combine Bool.and (polyLeN x₅ y₀) (polyLeN y₀ x₆)))) yin)
        (combine Bool.or (polyNotB (combine Bool.and (polyNatEq y₁ x₁)
          (combine Bool.or (polyNatEq (polySuccN y₀) x₅) (polyNatEq y₀ (polySuccN x₆)))))
          (polyNotB yin))))

private theorem polyCellR (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => cellR (a s) (b s) (c s) := by
  obtain ⟨x₀, x₁, xin, x₃, x₄, x₅, x₆⟩ := polyReads hc
  have m := ha.comp polyFirstFrame
  have n := (ha.comp polyAfterFrame).comp polyFirstFrame
  have hR := (ha.comp polyAfterFrame).comp polyAfterFrame
  have runs : IsPolyTime fun s =>
      allF (fun c rr => allF runOkR c rr) (c s) (afterFrame (afterFrame (a s))) :=
    polyAllF (P := fun c rr => allF runOkR c rr)
      (polyAllF (polyRunOkR polyFirstFrame polyAfterFrame) polyFirstFrame polyAfterFrame) hc hR
  exact combine Bool.or (polyNotB (polyNatLt (polyConst []) hb))
    (combine Bool.and (combine Bool.and xin
      (combine Bool.and (polyLeN x₃ x₁) (combine Bool.and (polyLeN x₁ x₄)
        (combine Bool.and (polyNatLt x₄ n) (combine Bool.and (polyLeN x₅ x₀)
          (combine Bool.and (polyLeN x₀ x₆) (combine Bool.and (polyNatLt x₆ m)
            (polyNatEq (polySuccN (polyAddN x₄ x₆)) (polyAddN (polyAddN hb x₃) x₅))))))))) runs)

private theorem polyCellsR (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => cellsR (a s) (b s) (c s) := by
  have x := polyAfterFrame.comp polyFirstFrame
  have y := polyAfterFrame.comp polyAfterFrame
  exact polyAll2 (P := fun c row rr => all2 cellR c row rr)
    (polyAll2 (polyCellR polyFirstFrame x y) polyFirstFrame x y) ha hb hc

private theorem polyAdjR (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => adjR (a s) (b s) (c s) := by
  have p₁ := hb.comp polyFirstFrame
  have p₂ := hb.comp polyAfterFrame
  have q₁ := hc.comp polyFirstFrame
  have q₂ := hc.comp polyAfterFrame
  exact combine Bool.or
    (combine Bool.and (combine Bool.or (polyNatEq (polySuccN p₁) q₁) (polyNatEq (polySuccN q₁) p₁))
      (polyNatEq p₂ q₂))
    (combine Bool.and (combine Bool.or (polyNatEq (polySuccN p₂) q₂) (polyNatEq (polySuccN q₂) p₂))
      (polyNatEq p₁ q₁))

private theorem polyCycleOkR (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => cycleOkR (a s) (b s) (c s) :=
  combine Bool.and (combine Bool.and (combine Bool.and
    (polyFrameLt (polyConst _) hc) (BanksWinner.polyNodupRaw false hc))
    (polyAllF (P := fun mn p => leN (firstFrame p) (firstFrame mn) &&
      leN (afterFrame p) (afterFrame mn))
      (combine Bool.and (polyLeN (polyAfterFrame.comp polyFirstFrame)
        (polyFirstFrame.comp polyFirstFrame))
        (polyLeN (polyAfterFrame.comp polyAfterFrame) (polyFirstFrame.comp polyAfterFrame)))
      (polyPack ha hb) hc))
    (polyAll2 (polyAdjR (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))
      (polyConst []) hc (polyRotR hc))

private theorem polyCheckR (hx : IsPolyTime a) (hw : IsPolyTime b) :
    IsPolyTime fun s => checkR (a s) (b s) := by
  have mn := hw.comp polyFirstFrame
  have m := mn.comp polyFirstFrame
  have n := mn.comp polyAfterFrame
  have C := (hw.comp polyAfterFrame).comp polyFirstFrame
  have R := (hw.comp polyAfterFrame).comp polyAfterFrame
  have hd := (polyReads ((R.comp polyFirstFrame).comp polyFirstFrame)).1
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt (polyConst []) m) (polyNatLt (polyConst []) n)) (polyFrameCountEq m hx))
      (polyAllF (P := fun n row => frameCountEq n row)
        (polyFrameCountEq polyFirstFrame polyAfterFrame) n hx))
      (polyCycleOkR m n C)) (polyNatEq hd (polyConst [])))
      (polyAll2 (polyRowStepR polyFirstFrame (polyAfterFrame.comp polyFirstFrame)
      (polyAfterFrame.comp polyAfterFrame)) m R (polyRotR R)))
      (polyAllF (polyRowOkR polyFirstFrame polyAfterFrame) (polyPack n C) R))
    (polyCellsR (polyPack m (polyPack n R)) hx R)

private theorem polyVerify : IsPolyTime verify := by
  have split : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have grid := polyFirstFrame.comp split
  have cert := polyAfterFrame.comp split
  have nat := polyDecodable_nat
  have recP : PolyDecodable Rec := polyDecodable_prod nat (polyDecodable_prod nat
    (polyDecodable_prod polyDecodable_bool (polyDecodable_prod nat (polyDecodable_prod nat
      (polyDecodable_prod nat nat)))))
  have certP : PolyDecodable Cert := polyDecodable_prod (polyDecodable_prod nat nat)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod nat nat))
      (polyDecodable_list (polyDecodable_list recP)))
  have gridP : PolyDecodable CorralInstance := polyDecodable_list (polyDecodable_list nat)
  have test := combine Bool.and (gridP _ grid)
    (combine Bool.and (certP _ cert) (polyCheckR grid cert))
  refine polyFromRaw test fun ⟨p, q⟩ => ?_
  rw [show bitEncode (p, q) = delimit (bitEncode p) ++ bitEncode q from rfl]
  simp [StreamScan.unframeBits_encode, verify]

end Poly


/-! ### The size of the certificate -/

private theorem length_encode_point_le {q : ℕ × ℕ} {L : ℕ} (h₁ : q.1 ≤ L) (h₂ : q.2 ≤ L) :
    (bitEncode q).length ≤ 3 * L + 1 := by
  obtain ⟨a, b⟩ := q
  simp only at h₁ h₂
  change (delimit (bitEncode a) ++ bitEncode b).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have := Nat.size_le.2 (h₁.trans_lt Nat.lt_two_pow_self)
  have := Nat.size_le.2 (h₂.trans_lt Nat.lt_two_pow_self)
  omega

private theorem length_encode_rec_le {q : Rec} {L : ℕ} (h₀ : rR q ≤ L) (h₁ : cR q ≤ L)
    (h₃ : aR q ≤ L) (h₄ : bR q ≤ L) (h₅ : e₁R q ≤ L) (h₆ : e₂R q ≤ L) :
    (bitEncode q).length ≤ 11 * L + 8 := by
  obtain ⟨r, c, t, a, b, e, e'⟩ := q
  simp only [rR, cR, aR, bR, e₁R, e₂R] at h₀ h₁ h₃ h₄ h₅ h₆
  change (delimit (bitEncode r) ++ (delimit (bitEncode c) ++ (delimit (bitEncode t) ++
    (delimit (bitEncode a) ++ (delimit (bitEncode b) ++ (delimit (bitEncode e) ++
      bitEncode e')))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have : (bitEncode t).length = 1 := rfl
  have := Nat.size_le.2 (h₀.trans_lt Nat.lt_two_pow_self)
  have := Nat.size_le.2 (h₁.trans_lt Nat.lt_two_pow_self)
  have := Nat.size_le.2 (h₃.trans_lt Nat.lt_two_pow_self)
  have := Nat.size_le.2 (h₄.trans_lt Nat.lt_two_pow_self)
  have := Nat.size_le.2 (h₅.trans_lt Nat.lt_two_pow_self)
  have := Nat.size_le.2 (h₆.trans_lt Nat.lt_two_pow_self)
  omega

private theorem runOf_le (P : ℕ → Prop) {n c : ℕ} (hc : c < n) :
    (runOf P n c).1 ≤ c ∧ (runOf P n c).2 < n := by
  classical
  by_cases hP : P c
  · have h := runOf_spec P hc hP
    exact ⟨h.1, h.2.2.1⟩
  · unfold runOf
    split
    · rename_i h
      exact absurd h.2 hP
    · exact ⟨le_rfl, hc⟩

private theorem length_le_of_cycleOk {m n : ℕ} {C : List (ℕ × ℕ)} (h : cycleOk m n C = true) :
    C.length ≤ (m + 1) * (n + 1) := by
  simp only [cycleOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨-, hnd⟩, hr⟩, -⟩ := h
  have hsub : C.toFinset ⊆ Finset.range (m + 1) ×ˢ Finset.range (n + 1) := by
    intro q hq
    obtain ⟨h₁, h₂⟩ := hr q (List.mem_toFinset.1 hq)
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  have := Finset.card_le_card hsub
  rwa [Finset.card_product, Finset.card_range, Finset.card_range,
    List.toFinset_card_of_nodup hnd] at this

private theorem exists_short_cert {x : List Bool} {i : CorralInstance}
    (hx : bitDecode (α := CorralInstance) x = some i) (hwf : WellFormed i)
    (hf : CorralFeasible i) :
    ∃ c : Cert, check i c = true ∧ (bitEncode c).length ≤ 100 * (x.length + 1) ^ 3 := by
  obtain ⟨C, hC, hg⟩ := (corralFeasible_iff i).1 hf
  set S := cycPairs C
  set R : List (List Rec) := (List.range (rows i)).map fun r =>
    (List.range (cols i)).map fun c => mkRec i S r c with hR
  have hRlen : R.length = rows i := by simp [R]
  have hRrow : ∀ r (hr : r < R.length), R[r].length = cols i := by simp [R]
  have hRget : ∀ r (hr : r < R.length) c (hc : c < R[r].length), R[r][c] = mkRec i S r c := by
    simp [R]
  refine ⟨((rows i, cols i), C, R), check_of_records hwf hC hg R hRlen hRrow hRget, ?_⟩
  -- the grid's dimensions are bounded by the input length
  set L := x.length
  have hm : rows i ≤ L := decoded_list_length_le hx
  have hsum : (i.map List.length).sum ≤ L :=
    sum_le_of_decode List.length (fun b row hb => decoded_list_length_le hb) hx
  have hmn : rows i * cols i ≤ L := by
    have : (i.map List.length).sum = rows i * cols i := by
      rw [List.map_congr_left (g := fun _ => cols i) fun row hrow => hwf.2.2 row hrow]
      simp [rows]
    omega
  have hn : cols i ≤ L := by
    have := hwf.1
    calc cols i ≤ rows i * cols i := Nat.le_mul_of_pos_left _ this
      _ ≤ L := hmn
  have hCl := length_le_of_cycleOk hC
  have hCenc : (bitEncode C).length ≤ C.length * (2 * (3 * L + 1) + 1) := by
    refine MinimumEquivalentDigraph.length_encode_list_le C _ fun q hq => ?_
    simp only [cycleOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hC
    obtain ⟨h₁, h₂⟩ := hC.1.2 q hq
    exact length_encode_point_le (by omega) (by omega)
  have hrow : ∀ rr ∈ R, (bitEncode rr).length ≤ cols i * (2 * (11 * L + 8) + 1) := by
    intro rr hrr
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hrr
    rw [← hRrow r hr]
    refine MinimumEquivalentDigraph.length_encode_list_le R[r] _ fun q hq => ?_
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hq
    rw [hRget r hr c hc]
    have hr' : r < rows i := by omega
    have hc' : c < cols i := by rw [← hRrow r hr]; exact hc
    have hrow := runOf_le (fun t => insideS i S r t) hc'
    have hcol := runOf_le (fun t => insideS i S t c) hr'
    exact length_encode_rec_le (by simp only [mkRec, rR]; omega) (by simp only [mkRec, cR]; omega)
      (by simp only [mkRec, aR]; omega) (by simp only [mkRec, bR]; omega)
      (by simp only [mkRec, e₁R]; omega) (by simp only [mkRec, e₂R]; omega)
  have hRenc := MinimumEquivalentDigraph.length_encode_list_le R _ hrow
  rw [hRlen] at hRenc
  have hmnenc := length_encode_point_le (q := (rows i, cols i)) hm hn
  change (delimit (bitEncode (rows i, cols i)) ++ (delimit (bitEncode C) ++
    bitEncode R)).length ≤ _
  simp only [List.length_append, length_delimit]
  have h₁ : C.length * (2 * (3 * L + 1) + 1) ≤ (L + 1) * (L + 1) * (2 * (3 * L + 1) + 1) := by
    refine Nat.mul_le_mul_right (2 * (3 * L + 1) + 1) (hCl.trans ?_)
    exact Nat.mul_le_mul (by omega) (by omega)
  have h₂ : rows i * (2 * (cols i * (2 * (11 * L + 8) + 1)) + 1) ≤ 2 * L * (22 * L + 17) + L := by
    have : rows i * (2 * (cols i * (2 * (11 * L + 8) + 1)) + 1) =
        2 * (rows i * cols i) * (22 * L + 17) + rows i := by ring
    rw [this]
    have := Nat.mul_le_mul_right (22 * L + 17) (Nat.mul_le_mul_left 2 hmn)
    omega
  have hpoly : 2 * (3 * L + 1) + 1 + (2 * ((L + 1) * (L + 1) * (2 * (3 * L + 1) + 1)) + 1 +
      (2 * L * (22 * L + 17) + L)) ≤ 100 * (L + 1) ^ 3 := by
    ring_nf
    nlinarith [sq_nonneg L]
  have hR' := hRenc.trans h₂
  have hC' := hCenc.trans h₁
  linarith


/-- **CORRAL (BAG) belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem corral_mem_NP :
    corralDec ∈ Cslib.Complexity.NP := by
  classical
  open Polynomial in
    refine ⟨C 100 * (X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := CorralInstance) x with
  | none => simp [corralDec, hx, verify]
  | some i =>
    simp only [corralDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hwf, hf⟩
      obtain ⟨c, hc, hsize⟩ := exists_short_cert hx hwf hf
      refine ⟨bitEncode c, by simpa using hsize, ?_⟩
      simp [verify, hx, checkR_eq hx (bitDecode_bitEncode c), hc]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c =>
        have hc : check i c = true := by simpa [verify, hx, hw, checkR_eq hx hw] using hv
        exact check_sound hc

end MetaMathlibExt.Complexity.NPComplete.Corral
