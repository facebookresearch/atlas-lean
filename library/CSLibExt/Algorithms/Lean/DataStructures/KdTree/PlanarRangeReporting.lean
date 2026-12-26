/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.KdTree.PlanarBounds
public import Mathlib.Data.Nat.Sqrt

/-!
# Output-sensitive orthogonal range reporting

The boundary-line argument follows D. Mount, *Orthogonal Range Searching and kd-Trees*,
CMSC 754 Lecture 14 (Maryland, Fall 2021), pp. 4–8, and P. K. Agarwal, *Orthogonal
Range Searching*, CPS234 Lecture 8 (Duke, 2005), §§8.3.1–8.3.3. Mount's example puts
an odd-size median in the left child; Agarwal stores it at the split node. Here the
median goes to the right child, and only leaves store points. We count the existing
split-only reporter's visits, not the work of Mount's cell-classifying counting query
or the separate range-tree construction in Agarwal §8.4.
-/

public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.KdTree.Planar

private abbrev RankPoint := Fin 2 → Int

private def oddSplits : KdTree 2 → Prop
  | .empty | .leaf _ => True
  | .node _ s l r => s % 2 = 1 ∧ oddSplits l ∧ oddSplits r

private theorem nextAxis_ne (a : Fin 2) : nextAxis a ≠ a := by
  obtain ha | ha : a = 0 ∨ a = 1 := by
    rcases a with ⟨a, ha⟩
    exact (show a = 0 ∨ a = 1 by omega).imp (fun h => Fin.ext h) (fun h => Fin.ext h)
  · subst a; decide
  · subst a; decide

private theorem nextAxis_nextAxis (a : Fin 2) : nextAxis (nextAxis a) = a := by
  obtain ha | ha : a = 0 ∨ a = 1 := by
    rcases a with ⟨a, ha⟩
    exact (show a = 0 ∨ a = 1 by omega).imp (fun h => Fin.ext h) (fun h => Fin.ext h)
  · subst a; decide
  · subst a; decide

-- The stable partition of the other order contains exactly the same multisets
-- as the two halves of the current order, without disturbing its sort order.
private theorem fromOrders_spec (a : Fin 2) (n : Nat) (xs ys : List RankPoint)
    (hn : xs.length = n) (hp : xs.Perm ys)
    (hx : xs.Pairwise (fun p q => p a < q a))
    (hy : ys.Pairwise (fun p q => p (nextAxis a) < q (nextAxis a)))
    (he : ∀ p ∈ xs, ∀ b, p b % 2 = 0) :
    let t := (fromOrders a n xs ys).1
    t.Valid ∧ MedianShape a n t ∧ oddSplits t ∧ t.toList.Perm xs := by
  induction n using Nat.strong_induction_on generalizing a xs ys with
  | ind n ih =>
    rcases n with _ | _ | m
    · have hnil : xs = [] := List.length_eq_zero_iff.mp hn
      subst xs
      rw [fromOrders]
      exact ⟨.empty, .empty a, trivial, .refl _⟩
    · obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hn
      rw [fromOrders]
      exact ⟨.leaf p, .leaf a p, trivial, .refl _⟩
    · let n := m + 2
      let k := n / 2
      let low := xs.take k
      let high := xs.drop k
      let s := headCoord a high - 1
      let pass := fun p : RankPoint => decide (p a ≤ s)
      let yl := ys.filter pass
      let yr := ys.filter fun p => !pass p
      change xs.length = n at hn
      have hk : k < n := by dsimp [k, n]; omega
      have hlo : low.length = k := by simp [low, hn, Nat.min_eq_left hk.le]
      have hhi : high.length = n - k := by simp [high, hn]
      have happ : low ++ high = xs := List.take_append_drop _ _
      have hsorted := List.pairwise_append.mp (happ ▸ hx : (low ++ high).Pairwise _)
      have hne : high ≠ [] := by
        intro h
        rw [h, List.length_nil] at hhi
        omega
      obtain ⟨q, qs, hq⟩ := List.exists_cons_of_ne_nil hne
      have hs : s = q a - 1 := by simp [s, headCoord, hq]
      have hl : ∀ p ∈ low, p a ≤ s := by
        intro p hm
        have := hsorted.2.2 p hm q (by simp [hq])
        omega
      have hr : ∀ p ∈ high, s < p a := by
        intro p hm
        rw [hq, List.mem_cons] at hm
        rcases hm with rfl | hm
        · omega
        · have hqh := hsorted.2.1
          rw [hq, List.pairwise_cons] at hqh
          have := hqh.1 p hm
          omega
      have hfilterL : xs.filter pass = low := by
        rw [← happ, List.filter_append, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr]
        · simp
        · intro p hm; simpa [pass] using not_le.mpr (hr p hm)
        · intro p hm; simpa [pass] using hl p hm
      have hfilterR : (xs.filter fun p => !pass p) = high := by
        rw [← happ, List.filter_append, List.filter_eq_nil_iff.mpr, List.filter_eq_self.mpr]
        · simp
        · intro p hm; simpa [pass] using not_le.mpr (hr p hm)
        · intro p hm; simpa [pass] using hl p hm
      have hpl : low.Perm yl := by simpa only [hfilterL] using hp.filter pass
      have hpr : high.Perm yr := by simpa only [hfilterR] using hp.filter (fun p => !pass p)
      have heven : ∀ p ∈ ys, ∀ b, p b % 2 = 0 := fun p hm => he p (hp.mem_iff.mpr hm)
      have hel : ∀ p ∈ yl, ∀ b, p b % 2 = 0 :=
        fun p hm => heven p (List.mem_filter.mp hm).1
      have her : ∀ p ∈ yr, ∀ b, p b % 2 = 0 :=
        fun p hm => heven p (List.mem_filter.mp hm).1
      obtain ⟨vl, ml, ol, pl⟩ := ih k hk (nextAxis a) yl low (hpl.length_eq.symm.trans hlo)
        hpl.symm (hy.filter _) (by simpa only [nextAxis_nextAxis] using hsorted.1) hel
      obtain ⟨vr, mr, or, pr⟩ := ih (n - k) (by dsimp [k, n]; omega) (nextAxis a) yr high
        (hpr.length_eq.symm.trans hhi) hpr.symm (hy.filter _)
        (by simpa only [nextAxis_nextAxis] using hsorted.2.1) her
      simp only [fromOrders, List.splitAt_eq, List.partition_eq_filter_filter]
      change (KdTree.node a s _ _).Valid ∧ MedianShape a n (.node a s _ _) ∧
        oddSplits (.node a s _ _) ∧ (KdTree.node a s _ _).toList.Perm xs
      have pll := pl.trans hpl.symm
      have prr := pr.trans hpr.symm
      refine ⟨.node vl vr (fun p hm => hl p (pll.mem_iff.mp hm))
        (fun p hm => (hr p (prr.mem_iff.mp hm)).le), .node (by dsimp [n]; omega) ml mr,
        ⟨?_, ol, or⟩, ?_⟩
      · have hqm : q ∈ xs := by rw [← happ]; simp [hq]
        have := he q hqm a
        omega
      · rw [toList_node]
        exact (pll.append prr).trans (happ ▸ List.Perm.refl (low ++ high))

private def encode (i j : Nat) (a : Fin 2) : Int := 2 * (if a = 0 then (i : Int) else j)

private def xIndex (p : RankPoint) : Nat := (p 0).toNat / 2

private theorem xIndex_encode (i j : Nat) : xIndex (encode i j) = i := by
  have hx : (2 * (i : Int)).toNat = 2 * i := by omega
  simp [xIndex, encode, hx]

private theorem scatter_size (rs : List RankPoint) (arr : Array RankPoint) :
    (rs.foldl (fun ar p => ar.setIfInBounds (xIndex p) p) arr).size = arr.size := by
  induction rs generalizing arr with
  | nil => rfl
  | cons p rs ih => simp [ih]

private theorem scatter_get (rs : List RankPoint) (arr : Array RankPoint) (p : RankPoint)
    (hs : (rs.map xIndex).Nodup) (hm : p ∈ rs) (hi : xIndex p < arr.size) :
    (rs.foldl (fun ar q => ar.setIfInBounds (xIndex q) q) arr)[xIndex p]? = some p := by
  have keep (qs : List RankPoint) (ar : Array RankPoint) (hn : xIndex p ∉ qs.map xIndex) :
      (qs.foldl (fun b q => b.setIfInBounds (xIndex q) q) ar)[xIndex p]? = ar[xIndex p]? := by
    induction qs generalizing ar with
    | nil => rfl
    | cons q qs ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hn
      rw [List.foldl_cons, ih _ hn.2, Array.getElem?_setIfInBounds_ne (Ne.symm hn.1)]
  induction rs generalizing arr with
  | nil => simp at hm
  | cons q qs ih =>
    rw [List.map_cons, List.nodup_cons] at hs
    rw [List.mem_cons] at hm
    rcases hm with rfl | hm
    · rw [List.foldl_cons, keep _ _ hs.1, Array.getElem?_setIfInBounds_self, ite_eq_left hi]
    · exact ih _ hs.2 hm (by simpa using hi)

private abbrev Entry (α : Type) := ((α × α) × Nat) × Nat

private def rankOf {α : Type} (e : Entry α) : RankPoint := encode e.1.2 e.2

private structure IndexSpec {α : Type} [LinearOrder α] (pts : List (α × α))
    (idx : Index α) (es : List (Entry α)) : Prop where
  valid : idx.tree.Valid
  shape : MedianShape 0 pts.length idx.tree
  odd : oddSplits idx.tree
  leaves : idx.tree.toList.Perm (es.map rankOf)
  points : (es.map fun e => e.1.1).Perm pts
  sortedX : idx.byX.toList.Pairwise (fun p q => p.1 ≤ q.1)
  sortedY : idx.byY.toList.Pairwise (· ≤ ·)
  getX : ∀ e ∈ es, idx.byX[e.1.2]? = some e.1.1
  getY : ∀ e ∈ es, idx.byY[e.2]? = some e.1.1.2

private theorem preprocess_spec {α : Type} [LinearOrder α] (pts : List (α × α)) :
    ∃ es, IndexSpec pts (preprocess pts).1 es := by
  let leX := fun p q : α × α => decide (p.1 ≤ q.1)
  let leY := fun p q : (α × α) × Nat => decide (p.1.2 ≤ q.1.2)
  let xs := pts.mergeSort leX
  let ys := xs.zipIdx.mergeSort leY
  let es := ys.zipIdx
  let rs := es.map rankOf
  let n := xs.length
  let ar := rs.foldl (fun arr p => arr.setIfInBounds (xIndex p) p)
    (Array.replicate n (fun _ => 0))
  let dictX := xs.toArray
  let dictY := (ys.map fun p => p.1.2).toArray
  have xp : xs.Perm pts := List.mergeSort_perm _ _
  have yp : ys.Perm xs.zipIdx := List.mergeSort_perm _ _
  have hn : n = pts.length := xp.length_eq
  have hidx : (rs.map xIndex).Perm (List.range n) := by
    simp only [rs, rankOf, List.map_map, Function.comp_def, xIndex_encode, es]
    change (ys.zipIdx.map (Prod.snd ∘ Prod.fst)).Perm (List.range n)
    rw [← List.map_map, List.zipIdx_map_fst]
    simpa [List.zipIdx_map_snd, List.range_eq_range'] using yp.map Prod.snd
  have hsize : ar.size = n := by simp [ar, scatter_size]
  have hget (p : RankPoint) (hp : p ∈ rs) : ar[xIndex p]? = some p := by
    apply scatter_get _ _ _ (hidx.nodup_iff.mpr List.nodup_range) hp
    simpa using List.mem_range.mp (hidx.mem_iff.mp (List.mem_map_of_mem hp))
  have hcover (i : Nat) (hi : i < n) : ∃ p ∈ rs, xIndex p = i :=
    List.mem_map.mp (hidx.mem_iff.mpr (List.mem_range.mpr hi))
  have hcoord (p : RankPoint) (hp : p ∈ rs) : p 0 = 2 * (xIndex p : Int) := by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
    simp [rankOf, encode, xIndex_encode]
  have hsortX : ar.toList.Pairwise (fun p q => p 0 < q 0) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have hi' : i < n := by simpa [hsize] using hi
    have hj' : j < n := by simpa [hsize] using hj
    obtain ⟨p, hp, hpi⟩ := hcover i hi'
    obtain ⟨q, hq, hqj⟩ := hcover j hj'
    have h₁ := hget p hp
    have h₂ := hget q hq
    rw [hpi, ← Array.getElem?_toList, List.getElem?_eq_getElem hi, Option.some.injEq] at h₁
    rw [hqj, ← Array.getElem?_toList, List.getElem?_eq_getElem hj, Option.some.injEq] at h₂
    rw [h₁, h₂, hcoord p hp, hcoord q hq, hpi, hqj]
    omega
  have hsortY : rs.Pairwise (fun p q => p (nextAxis 0) < q (nextAxis 0)) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    rw [List.getElem_map, List.getElem_map, List.getElem_zipIdx, List.getElem_zipIdx]
    have ha : nextAxis (0 : Fin 2) ≠ 0 := nextAxis_ne 0
    simp only [rankOf, encode, ite_eq_right ha, Nat.zero_add]
    omega
  have hnr : rs.Nodup := hsortY.imp fun h eq =>
    (ne_of_lt h) (congrArg (fun p : RankPoint => p (nextAxis 0)) eq)
  have hperm : ar.toList.Perm rs := by
    have hnd : ar.toList.Nodup := hsortX.imp fun h eq =>
      (ne_of_lt h) (congrArg (fun p : RankPoint => p 0) eq)
    apply (List.perm_ext_iff_of_nodup hnd hnr).mpr
    intro p
    constructor
    · intro hp
      obtain ⟨i, hi, hip⟩ := List.mem_iff_getElem.mp hp
      obtain ⟨q, hq, hqi⟩ := hcover i (by simpa [hsize] using hi)
      have hg := hget q hq
      rw [hqi, ← Array.getElem?_toList, List.getElem?_eq_getElem hi, hip, Option.some.injEq] at hg
      rwa [hg]
    · intro hp
      obtain ⟨hi, h⟩ := List.getElem?_eq_some_iff.mp ((Array.getElem?_toList).trans (hget p hp))
      exact List.mem_iff_getElem.mpr ⟨_, hi, h⟩
  have heven (p : RankPoint) (hp : p ∈ ar.toList) (a : Fin 2) : p a % 2 = 0 := by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hp)
    unfold rankOf encode
    split <;> omega
  obtain ⟨hv, hm, ho, hp⟩ := fromOrders_spec 0 n ar.toList rs (by simp [hsize])
    hperm hsortX hsortY heven
  have hencode (e : Entry α) (a : Fin 2) :
      (if a = 0 then 2 * (e.1.2 : Int) else 2 * (e.2 : Int)) = rankOf e a := by
    by_cases ha : a = 0 <;> simp [rankOf, encode, ha]
  have hspec : (preprocess pts).1 = ⟨(fromOrders 0 n ar.toList rs).1, dictX, dictY⟩ := by
    simp only [preprocess, TimeM.ret_mergeSortM, hencode]
    rfl
  refine ⟨es, ?_⟩
  rw [hspec]
  refine ⟨hv, hn ▸ hm, ho, hp.trans hperm, ?_, ?_, ?_, ?_, ?_⟩
  · change (ys.zipIdx.map (Prod.fst ∘ Prod.fst)).Perm pts
    rw [← List.map_map, List.zipIdx_map_fst]
    have hproj : (ys.map Prod.fst).Perm xs := by simpa [List.zipIdx_map_fst] using yp.map Prod.fst
    exact hproj.trans xp
  · apply (List.pairwise_mergeSort (le := leX) _ _ _).imp
    · exact fun h => of_decide_eq_true h
    · intro a b c hab hbc
      exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
    · intro a b; simpa [leX] using le_total a.1 b.1
  · apply List.pairwise_map.mpr
    apply (List.pairwise_mergeSort (le := leY) _ _ _).imp
    · exact fun h => of_decide_eq_true h
    · intro a b c hab hbc
      exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
    · intro a b; simpa [leY] using le_total a.1.2 b.1.2
  · intro e he
    have hey : e.1 ∈ ys := by
      simpa only [es, List.zipIdx_map_fst] using List.mem_map_of_mem (f := Prod.fst) he
    have hx := List.mem_zipIdx (yp.mem_iff.mp hey)
    simpa [dictX, List.getElem?_eq_getElem (by simpa using hx.2.1)] using hx.2.2.symm
  · intro e he
    have hy := List.mem_zipIdx he
    have hi : e.2 < ys.length := by simpa using hy.2.1
    simp [dictY, List.getElem?_eq_getElem hi, hy.2.2]

-- The boundary line is continued beyond the query box. On its own axis it
-- follows just one child, while on the other axis it can follow both.
private def lineVisits (b : Fin 2) (c : Int) : KdTree 2 → Nat
  | .empty | .leaf _ => 1
  | .node a s l r =>
    if a = b then 1 + (if c ≤ s then lineVisits b c l else lineVisits b c r)
    else 1 + lineVisits b c l + lineVisits b c r

private def lineCap : Nat → Bool → Nat
  | 0, _ => 1
  | h + 1, true => 1 + lineCap h false
  | h + 1, false => 1 + 2 * lineCap h true

private theorem lineVisits_le {a n t} (hs : MedianShape a n t) (b : Fin 2) (c : Int)
    (h : Nat) (hn : n ≤ 2 ^ h) : lineVisits b c t ≤ lineCap h (decide (a = b)) := by
  have pos (h : Nat) (s : Bool) : 1 ≤ lineCap h s := by
    cases h <;> cases s <;> simp [lineCap]
  induction hs generalizing h with
  | empty | leaf => apply pos
  | @node a n s l r htwo hl hr ihl ihr =>
    cases h with
    | zero => simp at hn; omega
    | succ h =>
      rw [pow_succ] at hn
      have hL := ihl h (by omega)
      have hR := ihr h (by omega)
      simp only [lineVisits]
      by_cases hab : a = b
      · subst b
        simp only [↓reduceIte, decide_true, lineCap]
        simp only [nextAxis_ne, decide_false] at hL hR
        by_cases hc : c ≤ s <;> simp [hc] <;> omega
      · have h01 (x : Fin 2) : x = 0 ∨ x = 1 := by
          rcases x with ⟨i, hi⟩
          exact (show i = 0 ∨ i = 1 by omega).imp (fun e => Fin.ext e) (fun e => Fin.ext e)
        have heq : nextAxis a = b := by
          rcases h01 a with ha | ha <;> rcases h01 b with hb | hb
          all_goals rw [ha, hb] at hab ⊢; first | contradiction | decide
        simp only [ite_eq_right hab, decide_eq_false hab, lineCap]
        simp only [heq, decide_true] at hL hR
        omega

private theorem lineCap_even (h : Nat) :
    lineCap (2 * h) true = 3 * 2 ^ h - 2 ∧ lineCap (2 * h) false = 4 * 2 ^ h - 3 := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [Nat.mul_succ, pow_succ]
    simp only [lineCap, ih.1, ih.2]
    have hp : 0 < 2 ^ h := Nat.two_pow_pos h
    omega

private theorem pow_clog_four_sqrt (n : Nat) : 2 ^ Nat.clog 4 n ≤ 2 * (1 + n.sqrt) := by
  by_cases hn : 1 < n
  · have hc : 0 < Nat.clog 4 n := by
      by_contra! h
      have hh := (Nat.clog_le_iff_le_pow (by decide : 1 < 4)).mp h
      simp at hh
      omega
    let h := (Nat.clog 4 n).pred
    have hstep : Nat.clog 4 n = h + 1 := by dsimp [h]; omega
    have hp : 4 ^ h < n := Nat.pow_pred_clog_lt_self 4 hn
    have hsq : (2 ^ h) * (2 ^ h) = 4 ^ h := by rw [← Nat.mul_pow]
    have hs : 2 ^ h ≤ n.sqrt := Nat.le_sqrt.mpr (hsq ▸ hp.le)
    rw [hstep, pow_succ]
    omega
  · have hc : Nat.clog 4 n ≤ 0 := (Nat.clog_le_iff_le_pow (by decide)).mpr (by simpa using hn)
    simp only [Nat.eq_zero_of_le_zero hc, pow_zero]
    omega

private def clip (f : RankPoint) (a : Fin 2) (s : Int) : RankPoint := Function.update f a s

private def lineCharge (A B : RankPoint) (t : KdTree 2) (b : Fin 2) (c : Int) : Nat :=
  if A b ≤ c ∧ c ≤ B b then lineVisits b c t else 0

private theorem lineCharge_split (A B : RankPoint) (a b : Fin 2) (s c : Int) (l r : KdTree 2)
    (hne : c ≠ s) :
    lineCharge A (clip B a (min (B a) s)) l b c +
      lineCharge (clip A a (max (A a) s)) B r b c +
      (if A b ≤ c ∧ c ≤ B b then 1 else 0) ≤ lineCharge A B (.node a s l r) b c := by
  by_cases hab : a = b
  · subst b
    simp only [lineCharge, clip, Function.update_self, lineVisits, ↓reduceIte,
      le_min_iff, max_le_iff]
    by_cases h₁ : A a ≤ c <;> by_cases h₂ : c ≤ B a <;> by_cases h₃ : c ≤ s
    all_goals
      have hs : (s ≤ c) ↔ ¬ (c ≤ s) := by omega
      simp [h₁, h₂, h₃, hs, Nat.add_comm]
  · simp only [lineCharge, clip, Function.update_of_ne (Ne.symm hab), lineVisits, ite_eq_right hab]
    split <;> omega

private def boxCharge (lo hi A B : RankPoint) (t : KdTree 2) : Nat :=
  lineCharge A B t 0 (lo 0) + lineCharge A B t 0 (hi 0) +
    lineCharge A B t 1 (lo 1) + lineCharge A B t 1 (hi 1)

private theorem fin2_forall {P : Fin 2 → Prop} : (∀ a, P a) ↔ P 0 ∧ P 1 := by
  refine ⟨fun h => ⟨h 0, h 1⟩, fun h a => ?_⟩
  rcases a with ⟨a, ha⟩
  obtain ha | ha : a = 0 ∨ a = 1 := by omega
  · subst a; exact h.1
  · subst a; exact h.2

private theorem shape_length {a n t} (hs : MedianShape a n t) : t.toList.length = n := by
  induction hs with
  | empty | leaf => rfl
  | node _ _ _ hl hr => simp [hl, hr]; omega

-- At a visited cell the accumulated split constraints meet the query on each
-- axis. A cell not contained in the query consumes at least one boundary-line
-- charge. Contained subtrees instead pay for all their visits by their leaves.
private theorem visits_le_charge {a n t} (hs : MedianShape a n t) (hv : t.Valid)
    (ho : oddSplits t) (lo hi : RankPoint)
    (he : ∀ b, lo b % 2 = 0 ∧ hi b % 2 = 0) (A B : RankPoint)
    (inCell : ∀ p ∈ t.toList, inBox A B p)
    (hmeet : ∀ b, A b ≤ hi b ∧ lo b ≤ B b) :
    reportVisits lo hi t ≤ 1 + 2 * boxCharge lo hi A B t + 2 * (t.report lo hi).length := by
  induction hs generalizing A B with
  | empty | leaf => simp only [reportVisits]; omega
  | @node a n s l r hh hl hr ihl ihr =>
    by_cases contained : ∀ b, lo b ≤ A b ∧ B b ≤ hi b
    · have hfull : (KdTree.node a s l r).report lo hi = (KdTree.node a s l r).toList := by
        rw [report_eq_filter hv]
        apply List.filter_eq_self.mpr
        intro p hp
        apply decide_eq_true
        intro b
        exact ⟨(contained b).1.trans (inCell p hp b).1, (inCell p hp b).2.trans (contained b).2⟩
      have hle := reportVisits_le_storedNodes lo hi (.node a s l r)
      rw [MedianShape.storedNodes_eq (.node hh hl hr)] at hle
      rw [hfull, shape_length (.node hh hl hr)]
      split at hle <;> omega
    · cases hv with
      | node vl vr hL hR =>
        obtain ⟨hs, ol, or⟩ := ho
        let BL := clip B a (min (B a) s)
        let AR := clip A a (max (A a) s)
        have leftCell (p : RankPoint) (hp : p ∈ l.toList) : inBox A BL p := by
          have H := inCell p (by simp [hp])
          intro b
          by_cases hb : b = a
          · subst b
            exact ⟨(H a).1, by simpa [BL, clip] using ⟨(H a).2, hL p hp⟩⟩
          · simpa [BL, clip, Function.update_of_ne hb] using H b
        have rightCell (p : RankPoint) (hp : p ∈ r.toList) : inBox AR B p := by
          have H := inCell p (by simp [hp])
          intro b
          by_cases hb : b = a
          · subst b
            exact ⟨by simpa [AR, clip] using ⟨(H a).1, hR p hp⟩, (H a).2⟩
          · simpa [AR, clip, Function.update_of_ne hb] using H b
        have charge (b : Fin 2) (c : Int) (hc : c % 2 = 0) :=
          lineCharge_split A B a b s c l r (by omega)
        have H₀ := charge 0 (lo 0) (he 0).1
        have H₁ := charge 0 (hi 0) (he 0).2
        have H₂ := charge 1 (lo 1) (he 1).1
        have H₃ := charge 1 (hi 1) (he 1).2
        have hex : A 0 ≤ lo 0 ∧ lo 0 ≤ B 0 ∨ A 0 ≤ hi 0 ∧ hi 0 ≤ B 0 ∨
            A 1 ≤ lo 1 ∧ lo 1 ≤ B 1 ∨ A 1 ≤ hi 1 ∧ hi 1 ≤ B 1 := by
          rw [fin2_forall] at contained
          have := hmeet 0
          have := hmeet 1
          omega
        have hcharge : boxCharge lo hi A BL l + boxCharge lo hi AR B r + 1 ≤
            boxCharge lo hi A B (.node a s l r) := by
          dsimp only [boxCharge, BL, AR]
          rcases hex with h | h | h | h
          · rw [ite_eq_left h] at H₀; omega
          · rw [ite_eq_left h] at H₁; omega
          · rw [ite_eq_left h] at H₂; omega
          · rw [ite_eq_left h] at H₃; omega
        have vl' : (if s < lo a then 0 else reportVisits lo hi l) ≤
            1 + 2 * boxCharge lo hi A BL l + 2 * (l.report lo hi).length := by
          split
          · omega
          · apply ihl vl ol A BL leftCell
            intro b
            by_cases hb : b = a
            · subst b
              simp only [BL, clip, Function.update_self, le_min_iff]
              exact ⟨(hmeet a).1, (hmeet a).2, by omega⟩
            · simpa [BL, clip, Function.update_of_ne hb] using hmeet b
        have vr' : (if hi a < s then 0 else reportVisits lo hi r) ≤
            1 + 2 * boxCharge lo hi AR B r + 2 * (r.report lo hi).length := by
          split
          · omega
          · apply ihr vr or AR B rightCell
            intro b
            by_cases hb : b = a
            · subst b
              simp only [AR, clip, Function.update_self, max_le_iff]
              exact ⟨⟨(hmeet a).1, by omega⟩, (hmeet a).2⟩
            · simpa [AR, clip, Function.update_of_ne hb] using hmeet b
        have hlen : ((KdTree.node a s l r).report lo hi).length =
            (l.report lo hi).length + (r.report lo hi).length := by
          simp [report_eq_filter (Valid.node vl vr hL hR), report_eq_filter vl,
            report_eq_filter vr, List.filter_append]
        simp only [reportVisits, hlen]
        omega

-- Search a slice whose passing keys form a prefix. Besides keeping the cut in
-- the slice, the specification identifies its relation to *every* key there.
private theorem cutRank_spec {β : Type} (keys : Array β) (pass : β → Bool)
    (hprefix : ∀ (i j : Nat) (hi : i < keys.size) (hj : j < keys.size),
      i ≤ j → pass keys[j] = true → pass keys[i] = true)
    (start len : Nat) (hbound : start + len ≤ keys.size) :
    let c := (cutRank keys pass start len).1
    (start ≤ c ∧ c ≤ start + len) ∧
      ∀ (i : Nat) (hi : i < keys.size), start ≤ i → i < start + len →
        (i < c ↔ pass keys[i] = true) := by
  induction len using Nat.strong_induction_on generalizing start with
  | ind len ih =>
    by_cases hzero : len = 0
    · subst len
      rw [cutRank]
      refine ⟨by simp, ?_⟩
      intro i _ h₁ h₂
      omega
    · let k := len / 2
      let m := start + k
      have hm : m < keys.size := by dsimp [m, k]; omega
      have hmk : m < start + len := by dsimp [m, k]; omega
      have hcut := cutRank.eq_def keys pass start len
      rw [ite_eq_right hzero] at hcut
      change cutRank keys pass start len =
        (let res := if keys[m]?.any pass then cutRank keys pass (m + 1) (len - (k + 1))
          else cutRank keys pass start k; (res.1, res.2 + 1)) at hcut
      rw [Array.getElem?_eq_getElem hm] at hcut
      by_cases hpass : pass keys[m] = true
      · simp only [Option.any, hpass, ↓reduceIte] at hcut
        rw [hcut]
        obtain ⟨hc, hs⟩ := ih (len - (k + 1)) (by omega) (m + 1) (by dsimp [m]; omega)
        change (start ≤ (cutRank keys pass (m + 1) (len - (k + 1))).1 ∧ _) ∧ _
        refine ⟨by omega, ?_⟩
        intro i hi hlo hhi
        by_cases him : i ≤ m
        · have hp := hprefix i m hi hm him hpass
          exact iff_of_true (by omega) hp
        · exact hs i hi (by omega) (by dsimp [m] at *; omega)
      · simp only [Option.any, ite_eq_right hpass] at hcut
        rw [hcut]
        obtain ⟨hc, hs⟩ := ih k (by dsimp [k]; omega) start (by dsimp [m] at hm; omega)
        refine ⟨by dsimp [m] at hmk; omega, ?_⟩
        intro i hi hlo hhi
        by_cases him : i < m
        · exact hs i hi hlo him
        · refine iff_of_false (by dsimp [m] at him; omega) ?_
          exact fun hp => hpass (hprefix m i hm hi (by omega) hp)

private theorem cutRank_endpoints {β α : Type} [LinearOrder α] (keys : Array β)
    (key : β → α) (sorted : keys.toList.Pairwise (fun p q => key p ≤ key q))
    (lo hi : α) (i : Nat) {p : β} (hp : keys[i]? = some p) :
    let L := (cutRank keys (fun x => key x < lo) 0 keys.size).1
    let U := (cutRank keys (fun x => key x ≤ hi) 0 keys.size).1
    (L ≤ i ↔ lo ≤ key p) ∧ (i < U ↔ key p ≤ hi) := by
  have mono (i j : Nat) (hi : i < keys.size) (hj : j < keys.size) (hij : i ≤ j) :
      key keys[i] ≤ key keys[j] := by
    rcases lt_or_eq_of_le hij with hij | rfl
    · exact List.pairwise_iff_getElem.mp sorted i j (by simpa using hi) (by simpa using hj) hij
    · exact le_rfl
  have lower (i j : Nat) (hi : i < keys.size) (hj : j < keys.size) (hij : i ≤ j)
      (hj' : decide (key keys[j] < lo) = true) : decide (key keys[i] < lo) = true :=
    decide_eq_true ((mono i j hi hj hij).trans_lt (of_decide_eq_true hj'))
  have upper (i j : Nat) (hi' : i < keys.size) (hj : j < keys.size) (hij : i ≤ j)
      (hj' : decide (key keys[j] ≤ hi) = true) : decide (key keys[i] ≤ hi) = true := by
    exact decide_eq_true ((mono i j hi' hj hij).trans (of_decide_eq_true hj'))
  obtain ⟨hi', rfl⟩ := Array.getElem?_eq_some_iff.mp hp
  have hL := (cutRank_spec keys (fun x => key x < lo) lower 0 keys.size (by simp)).2 i hi'
    (Nat.zero_le _) (by simpa only [Nat.zero_add])
  have hU := (cutRank_spec keys (fun x => key x ≤ hi) upper 0 keys.size (by simp)).2 i hi'
    (Nat.zero_le _) (by simpa only [Nat.zero_add])
  constructor
  · simpa only [not_lt, decide_eq_true_eq] using not_congr hL
  · simpa only [decide_eq_true_eq] using hU

private theorem cutRank_sqrt {β : Type} (keys : Array β) (pass : β → Bool) (n : Nat) :
    (cutRank keys pass 0 n).2 ≤ 4 * (1 + n.sqrt) + 2 := by
  let h := Nat.clog 4 n
  have hp : 2 ^ (2 * h) = 4 ^ h := by rw [Nat.pow_mul]
  have hn : n ≤ 4 ^ h := Nat.le_pow_clog (by decide) _
  have hc : Nat.clog 2 (n + 1) ≤ 2 * h + 1 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_succ, hp]
    have := Nat.pow_pos (by decide : 0 < 4) (n := h)
    omega
  have hle : h ≤ 2 ^ h := Nat.lt_two_pow_self.le
  have hpow := pow_clog_four_sqrt n
  change 2 ^ h ≤ _ at hpow
  have hw := cutRank_work_le keys pass 0 n
  omega

private theorem reportVisits_sqrt {n : Nat} {t : KdTree 2} (hm : MedianShape 0 n t)
    (hv : t.Valid) (ho : oddSplits t) (lo hi : RankPoint)
    (he : ∀ b, lo b % 2 = 0 ∧ hi b % 2 = 0) :
    reportVisits lo hi t ≤ 1 + 64 * (1 + n.sqrt) + 2 * (t.report lo hi).length := by
  let h := Nat.clog 4 n
  have hn : n ≤ 2 ^ (2 * h) := by rw [Nat.pow_mul]; exact Nat.le_pow_clog (by decide) _
  have hpow := pow_clog_four_sqrt n
  change 2 ^ h ≤ _ at hpow
  have hbound (A B : RankPoint) (b : Fin 2) (c : Int) :
      lineCharge A B t b c ≤ 8 * (1 + n.sqrt) := by
    have hline := lineVisits_le hm b c (2 * h) hn
    have hcap := lineCap_even h
    cases hb : decide ((0 : Fin 2) = b) <;> rw [hb] at hline
    all_goals
      unfold lineCharge
      split <;> omega
  -- The initial box is only a proof device. It contains the input ranks and
  -- has a nonempty intersection on each axis with every query considered here.
  let A : RankPoint := fun b => t.toList.foldr (fun p v => min (p b) v) (min (lo b) (hi b))
  let B : RankPoint := fun b => t.toList.foldr (fun p v => max (p b) v) (max (lo b) (hi b))
  have min_le (xs : List RankPoint) (b : Fin 2) (c : Int) :
      xs.foldr (fun p v => min (p b) v) c ≤ c ∧
        ∀ p ∈ xs, xs.foldr (fun q v => min (q b) v) c ≤ p b := by
    induction xs with
    | nil => simp
    | cons p xs ih =>
      refine ⟨(min_le_right ..).trans ih.1, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact min_le_left ..
      · exact (min_le_right ..).trans (ih.2 q hq)
  have le_max (xs : List RankPoint) (b : Fin 2) (c : Int) :
      c ≤ xs.foldr (fun p v => max (p b) v) c ∧
        ∀ p ∈ xs, p b ≤ xs.foldr (fun q v => max (q b) v) c := by
    induction xs with
    | nil => simp
    | cons p xs ih =>
      refine ⟨ih.1.trans (le_max_right ..), ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact le_max_left ..
      · exact (ih.2 q hq).trans (le_max_right ..)
  have hv' := visits_le_charge hm hv ho lo hi he A B
    (fun p hp b => ⟨(min_le _ _ _).2 p hp, (le_max _ _ _).2 p hp⟩)
    (fun b => ⟨(min_le _ _ _).1.trans (min_le_right ..), (le_max_left ..).trans (le_max _ _ _).1⟩)
  unfold boxCharge at hv'
  have := hbound A B 0 (lo 0)
  have := hbound A B 0 (hi 0)
  have := hbound A B 1 (lo 1)
  have := hbound A B 1 (hi 1)
  omega

private abbrev within {α : Type} [LinearOrder α] (lo hi p : α × α) : Prop :=
  lo.1 ≤ p.1 ∧ p.1 ≤ hi.1 ∧ lo.2 ≤ p.2 ∧ p.2 ≤ hi.2

private theorem query_spec {α : Type} [LinearOrder α] {pts : List (α × α)} {idx : Index α}
    {es : List (Entry α)} (spec : IndexSpec pts idx es)
    (sx : idx.byX.size = pts.length) (sy : idx.byY.size = pts.length) (lo hi : α × α) :
    let out := idx.query lo hi
    out.1.Perm (pts.filter (fun p => within lo hi p)) ∧
      out.2 ≤ 100 * (1 + pts.length.sqrt + out.1.length) := by
  let lx := cutRank idx.byX (fun p => p.1 < lo.1) 0 idx.byX.size
  let ux := cutRank idx.byX (fun p => p.1 ≤ hi.1) 0 idx.byX.size
  let ly := cutRank idx.byY (fun y => y < lo.2) 0 idx.byY.size
  let uy := cutRank idx.byY (fun y => y ≤ hi.2) 0 idx.byY.size
  let w := lx.2 + ux.2 + ly.2 + uy.2 + 1
  let L := encode lx.1 ly.1
  let U : RankPoint := fun a => encode ux.1 uy.1 a - 2
  let hits := idx.tree.report L U
  let get := fun p : RankPoint => idx.byX[xIndex p]?
  have eq : idx.query lo hi = if ux.1 ≤ lx.1 ∨ uy.1 ≤ ly.1 then ([], w)
      else (hits.filterMap get, w + reportVisits L U idx.tree + hits.length) := rfl
  have hw₁ := cutRank_sqrt idx.byX (fun p => p.1 < lo.1) idx.byX.size
  have hw₂ := cutRank_sqrt idx.byX (fun p => p.1 ≤ hi.1) idx.byX.size
  have hw₃ := cutRank_sqrt idx.byY (fun y => y < lo.2) idx.byY.size
  have hw₄ := cutRank_sqrt idx.byY (fun y => y ≤ hi.2) idx.byY.size
  have hw : w ≤ 16 * (1 + pts.length.sqrt) + 9 := by
    change lx.2 ≤ _ at hw₁
    change ux.2 ≤ _ at hw₂
    change ly.2 ≤ _ at hw₃
    change uy.2 ≤ _ at hw₄
    rw [sx] at hw₁ hw₂
    rw [sy] at hw₃ hw₄
    dsimp only [w]
    omega
  have bounds (e : Entry α) (he : e ∈ es) :
      (lx.1 ≤ e.1.2 ↔ lo.1 ≤ e.1.1.1) ∧ (e.1.2 < ux.1 ↔ e.1.1.1 ≤ hi.1) ∧
      (ly.1 ≤ e.2 ↔ lo.2 ≤ e.1.1.2) ∧ (e.2 < uy.1 ↔ e.1.1.2 ≤ hi.2) := by
    obtain ⟨hlx, hux⟩ := cutRank_endpoints idx.byX Prod.fst spec.sortedX lo.1 hi.1 _
      (spec.getX e he)
    obtain ⟨hly, huy⟩ := cutRank_endpoints idx.byY id spec.sortedY lo.2 hi.2 _ (spec.getY e he)
    exact ⟨hlx, hux, hly, huy⟩
  have hget (e : Entry α) (he : e ∈ es) : get (rankOf e) = some e.1.1 := by
    simpa only [get, rankOf, xIndex_encode] using spec.getX e he
  change (idx.query lo hi).1.Perm _ ∧ (idx.query lo hi).2 ≤ _
  rw [eq]
  split
  · rename_i hempty
    refine ⟨?_, by simp only [List.length_nil, Nat.add_zero]; omega⟩
    suffices hnil : (pts.filter fun p => within lo hi p) = [] by rw [hnil]
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (spec.points.mem_iff.mpr hp)
    intro h
    have hins : within lo hi e.1.1 := of_decide_eq_true h
    obtain ⟨hlx, hux, hly, huy⟩ := bounds e he
    have h₁ := hlx.mpr hins.1
    have h₂ := hux.mpr hins.2.1
    have h₃ := hly.mpr hins.2.2.1
    have h₄ := huy.mpr hins.2.2.2
    omega
  · have hbox (e : Entry α) (he : e ∈ es) : inBox L U (rankOf e) ↔ within lo hi e.1.1 := by
      change (∀ a, L a ≤ rankOf e a ∧ rankOf e a ≤ U a) ↔ _
      rw [fin2_forall]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [L, U, rankOf, encode, ↓reduceIte, ite_eq_right h10]
      obtain ⟨hlx, hux, hly, huy⟩ := bounds e he
      have hx₁ : 2 * (lx.1 : Int) ≤ 2 * (e.1.2 : Int) ↔ lx.1 ≤ e.1.2 := by omega
      have hx₂ : 2 * (e.1.2 : Int) ≤ 2 * (ux.1 : Int) - 2 ↔ e.1.2 < ux.1 := by omega
      have hy₁ : 2 * (ly.1 : Int) ≤ 2 * (e.2 : Int) ↔ ly.1 ≤ e.2 := by omega
      have hy₂ : 2 * (e.2 : Int) ≤ 2 * (uy.1 : Int) - 2 ↔ e.2 < uy.1 := by omega
      simp only [within, hx₁, hx₂, hy₁, hy₂, hlx, hux, hly, huy, and_assoc]
    have phits : hits.Perm ((es.map rankOf).filter (fun p => inBox L U p)) := by
      change (idx.tree.report L U).Perm _
      rw [report_eq_filter spec.valid]
      exact spec.leaves.filter _
    have pout : (hits.filterMap get).Perm (pts.filter (fun p => within lo hi p)) := by
      refine (phits.filterMap get).trans ?_
      rw [List.filterMap_filter, List.filterMap_map]
      have hdecode : es.filterMap (fun e => if decide (inBox L U (rankOf e)) = true then
          get (rankOf e) else none) =
          (es.map (fun e => e.1.1)).filter (fun p => within lo hi p) := by
        rw [← List.filterMap_eq_map, List.filter_filterMap]
        simp only [Function.comp_def, Option.filter_some]
        apply List.filterMap_congr rfl
        intro e he
        simp [hbox e he, hget e he]
      simp only [Function.comp_def]
      rw [hdecode]
      exact spec.points.filter _
    have hlen : (hits.filterMap get).length = hits.length := by
      let decode := fun p => (get p).getD lo
      have hmap : hits.filterMap get = hits.map decode := by
        rw [← List.filterMap_eq_map]
        apply List.filterMap_congr rfl
        intro p hp
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_filter.mp (phits.mem_iff.mp hp)).1
        simp [decode, hget e he]
      rw [hmap, List.length_map]
    have heven (a : Fin 2) : L a % 2 = 0 ∧ U a % 2 = 0 := by
      by_cases ha : a = 0 <;> simp only [L, U, encode, ha, ↓reduceIte] <;> omega
    have hv := reportVisits_sqrt spec.shape spec.valid spec.odd L U heven
    change reportVisits L U idx.tree ≤ 1 + 64 * (1 + pts.length.sqrt) + 2 * hits.length at hv
    refine ⟨pout, ?_⟩
    change w + reportVisits L U idx.tree + hits.length ≤ _
    rw [hlen]
    omega

/-- **Orthogonal range reporting in a kd-tree.** Over any linearly ordered coordinate type,
let $P$ have $n$ points with distinct x coordinates and distinct y coordinates. Preprocessing
once produces a valid alternating median-split rank tree rooted at the x axis. There is a
uniform constant $C>0$ bounding the stored tree constructors plus dictionary entries by
$C(n+1)$ and preprocessing work by $C(n+1)(1+\lceil\log_2 n\rceil)$. For any two corners,
the report is a permutation of the input filtered by the four closed inequalities, and query
work is at most $C(1+\lfloor\sqrt n\rfloor+k)$, where $k$ is its actual output length.
The logarithm convention at zero is zero. Each coordinate comparison, rank operation and
indexed lookup costs constant time. The same dictionaries are reused for every query. -/
theorem orthogonalRangeReporting :
    ∃ C : Nat, 0 < C ∧ ∀ (α : Type) [LinearOrder α] (pts : List (α × α)),
      (pts.map Prod.fst).Nodup → (pts.map Prod.snd).Nodup →
      let n := pts.length
      let (idx, buildWork) := preprocess pts
      idx.tree.Valid ∧ MedianShape 0 n idx.tree ∧
        idx.tree.storedNodes + idx.byX.size + idx.byY.size ≤ C * (n + 1) ∧
        buildWork ≤ C * (n + 1) * (1 + Nat.clog 2 n) ∧
        ∀ lo hi : α × α,
          let (out, queryWork) := idx.query lo hi
          out.Perm (pts.filter (fun p => lo.1 ≤ p.1 ∧ p.1 ≤ hi.1 ∧ lo.2 ≤ p.2 ∧ p.2 ≤ hi.2)) ∧
            queryWork ≤ C * (1 + n.sqrt + out.length) := by
  refine ⟨100, by decide, ?_⟩
  intro α _ pts _ _
  obtain ⟨es, sp⟩ := preprocess_spec pts
  obtain ⟨hn, hx, hy⟩ := preprocess_storage pts
  have hw := preprocess_work_le pts
  dsimp only at hn hx hy hw ⊢
  refine ⟨sp.valid, sp.shape, ?_, ?_, query_spec sp hx hy⟩
  · rw [hn, hx, hy]
    split <;> omega
  · calc
      _ ≤ 7 * (pts.length * Nat.clog 2 pts.length) + 12 * pts.length + 2 := hw
      _ ≤ 100 * (pts.length + 1) * (1 + Nat.clog 2 pts.length) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
        omega

end Cslib.Algorithms.Lean.KdTree.Planar
