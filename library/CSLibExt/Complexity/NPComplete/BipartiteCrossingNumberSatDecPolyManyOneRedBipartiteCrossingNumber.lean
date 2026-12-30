/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BipartiteCrossingNumberDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumLinearArrangement
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Data.List.PairwiseIdxOf
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.List.Sort
import Mathlib.Tactic.SplitIfs

/-!
# SAT reduces to BIPARTITE CROSSING NUMBER

`satDec_polyManyOneRed_bipartiteCrossingNumber` composes the reduction from SAT to minimum
linear arrangement with a polynomial-time construction of a bipartite multigraph.

The construction drops isolated vertices and gives each remaining vertex a bundle of parallel
edges to its match in the second layer. Each source edge gets a new vertex in that layer joined
to both endpoints. For each vertex strictly between the endpoints, one of these two edges must
cross its bundle. Placing the new vertices just after their earlier endpoint's match attains
this lower bound. Each bundle has more edges than the maximum possible number of crossings
among the edges incident to the new vertices.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BipartiteCrossingNumber

open OneSidedCrossingMinimization (crossings)

section Reduction

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Polynomial (X)

local notation "Edge" => ℕ × ℕ

private def endpoints (E : List Edge) : List ℕ := E.flatMap fun e => [e.1, e.2]

private def insertVertex (p : List ℕ × ℕ) : List ℕ :=
  if p.2 ∈ p.1 then p.1 else p.2 :: p.1

private def unique (L : List ℕ) : List ℕ := L.foldl (fun A v => insertVertex (A, v)) []

private theorem mem_unique (L : List ℕ) (v : ℕ) : v ∈ unique L ↔ v ∈ L := by
  have h (A : List ℕ) :
      v ∈ L.foldl (fun A u => insertVertex (A, u)) A ↔ v ∈ A ∨ v ∈ L := by
    induction L generalizing A with
    | nil => simp
    | cons u T ih =>
      rw [List.foldl_cons, ih]
      by_cases hu : u ∈ A
      · simp only [insertVertex, hu, ite_true, List.mem_cons]
        exact ⟨fun h => h.imp_right Or.inr, fun h => by
          rcases h with h | rfl | h
          · exact Or.inl h
          · exact Or.inl hu
          · exact Or.inr h⟩
      · simp only [insertVertex, hu, ite_false, List.mem_cons]
        tauto
  simpa [unique] using h []

private theorem unique_nodup (L : List ℕ) : (unique L).Nodup := by
  have h (A : List ℕ) (ha : A.Nodup) :
      (L.foldl (fun A u => insertVertex (A, u)) A).Nodup := by
    induction L generalizing A with
    | nil => exact ha
    | cons u T ih =>
      apply ih
      by_cases hu : u ∈ A <;> simp [insertVertex, hu, ha]
  exact h [] (by simp)

private def vertices (E : List Edge) : List ℕ := unique (endpoints E)

private theorem endpoints_mem {E : List Edge} {e : Edge} (he : e ∈ E) :
    e.1 ∈ vertices E ∧ e.2 ∈ vertices E := by
  simp only [vertices, mem_unique, endpoints, List.mem_flatMap]
  exact ⟨⟨e, he, by simp⟩, ⟨e, he, by simp⟩⟩

private def bottom (V : List ℕ) (m : ℕ) : List ℕ :=
  List.range m ++ V.map (m + ·)

private def anchors (V : List ℕ) (m : ℕ) : List Edge :=
  V.map fun v => (v, m + v)

private def legs (E : List Edge) : List Edge :=
  E.zipIdx.flatMap fun (e, j) => [(e.1, j), (e.2, j)]

private def noise (E : List Edge) : ℕ := (2 * E.length) * (2 * E.length)

private def weight (E : List Edge) : ℕ := noise E + 1

private def gadget (V : List ℕ) (E : List Edge) (K : ℕ) : BipartiteCrossingNumberInstance :=
  (V, bottom V E.length,
   (anchors V E.length).flatMap (List.replicate (weight E)) ++ legs E,
   weight E * (K - E.length) + noise E)

private def gap (p : ℕ → ℕ) (a b v : ℕ) : Bool :=
  decide (min (p a) (p b) < p v ∧ p v < max (p a) (p b))

private def total {α : Type*} (L : List α) (f : α → ℕ) : ℕ := (L.map f).sum

private theorem total_congr {α : Type*} {L : List α} {f g : α → ℕ}
    (h : ∀ a ∈ L, f a = g a) : total L f = total L g :=
  congrArg List.sum (List.map_congr_left h)

private theorem total_le {α : Type*} {L : List α} {f g : α → ℕ}
    (h : ∀ a ∈ L, f a ≤ g a) : total L f ≤ total L g :=
  List.sum_le_sum h

private theorem total_count {α : Type*} (L : List α) (f : α → Bool) :
    total L (fun a => if f a then 1 else 0) = L.countP f := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases h : f a <;> simp [total, h] at ih ⊢ <;> omega

private theorem rank_pairwise (L : List ℕ) (hL : L.Nodup) :
    L.Pairwise fun a b => L.idxOf a < L.idxOf b := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa only [hL.idxOf_getElem] using hij

private theorem gapCount {L : List ℕ} (hL : L.Nodup) {a b : ℕ} (ha : a ∈ L) (hb : b ∈ L) :
    L.countP (gap L.idxOf a b) = Nat.dist (L.idxOf a) (L.idxOf b) - 1 := by
  let p := L.idxOf
  have hp : (L.map p).Perm (List.range L.length) := by
    refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr fun j => ?_
    · exact List.Nodup.map_on (fun x hx y _ h => (List.idxOf_inj hx).mp h) hL
    · simp only [List.mem_map, List.mem_range]
      exact ⟨fun ⟨v, hv, e⟩ => e ▸ List.idxOf_lt_length_of_mem hv,
        fun hj => ⟨L[j], List.getElem_mem hj, hL.idxOf_getElem j hj⟩⟩
  let lo := min (p a) (p b)
  let hi := max (p a) (p b)
  have hiL : hi < L.length := max_lt (List.idxOf_lt_length_of_mem ha)
    (List.idxOf_lt_length_of_mem hb)
  let s := (List.range L.length).filter fun j => decide (lo < j ∧ j < hi)
  have hs : s.toFinset = Finset.Ioo lo hi := by
    ext j
    simp only [s, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Finset.mem_Ioo]
    omega
  calc
    L.countP (gap L.idxOf a b) = (L.map p).countP (fun j => decide (lo < j ∧ j < hi)) := by
      rw [List.countP_map]
      rfl
    _ = s.length := by rw [hp.countP_eq, List.countP_eq_length_filter]
    _ = hi - lo - 1 := by
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), hs, Nat.card_Ioo]
    _ = Nat.dist (p a) (p b) - 1 := by rw [Nat.dist_eq_max_sub_min]

private theorem gapCount_sublist {A L : List ℕ} (hL : L.Nodup) (h : A.Sublist L)
    {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) :
    Nat.dist (A.idxOf a) (A.idxOf b) ≤ Nat.dist (L.idxOf a) (L.idxOf b) := by
  have horder := (rank_pairwise L hL).sublist h
  have he : A.countP (gap A.idxOf a b) = A.countP (gap L.idxOf a b) := by
    apply List.countP_congr
    intro v hv
    simp only [gap, min_lt_iff, lt_max_iff,
      horder.idxOf_lt_iff ha hv, horder.idxOf_lt_iff hb hv,
      horder.idxOf_lt_iff hv ha, horder.idxOf_lt_iff hv hb]
  have hm := h.countP_le (p := gap L.idxOf a b)
  rw [← he, gapCount (h.nodup hL) ha hb, gapCount hL (h.subset ha) (h.subset hb)] at hm
  by_cases hab : a = b
  · simp [hab, Nat.dist_self]
  · have hne : L.idxOf a ≠ L.idxOf b := fun eq => hab ((List.idxOf_inj (h.subset ha)).mp eq)
    unfold Nat.dist at hm ⊢
    omega

private def arrangement (L : List ℕ) (E : List Edge) : ℕ :=
  total E fun e => Nat.dist (L.idxOf e.1) (L.idxOf e.2)

private def gaps (L : List ℕ) (E : List Edge) : ℕ :=
  total E fun e => L.countP (gap L.idxOf e.1 e.2)

private theorem arrangement_eq {L : List ℕ} {E : List Edge} (hL : L.Nodup)
    (hE : ∀ e ∈ E, e.1 ∈ L ∧ e.2 ∈ L ∧ e.1 ≠ e.2) :
    arrangement L E = gaps L E + E.length := by
  unfold arrangement gaps
  have hsum : total E (fun _ => (1 : ℕ)) = E.length := by simp [total]
  rw [← hsum]
  change total E _ = (E.map _).sum + (E.map _).sum
  rw [← List.sum_map_add]
  apply total_congr
  intro e he
  obtain ⟨h₁, h₂, hne⟩ := hE e he
  rw [gapCount hL h₁ h₂]
  have hne' : L.idxOf e.1 ≠ L.idxOf e.2 := fun h => hne ((List.idxOf_inj h₁).mp h)
  unfold Nat.dist
  omega

private theorem total_append {α : Type*} (X Y : List α) (f : α → ℕ) :
    total (X ++ Y) f = total X f + total Y f := by simp [total]

private theorem total_add {α : Type*} (X : List α) (f g : α → ℕ) :
    total X (fun a => f a + g a) = total X f + total X g := List.sum_map_add ..

private theorem total_mul {α : Type*} (X : List α) (b : ℕ) (f : α → ℕ) :
    total X (fun a => b * f a) = b * total X f := List.sum_map_mul_left ..

private theorem total_flatMap {α β : Type*} (X : List α) (g : α → List β) (f : β → ℕ) :
    total (X.flatMap g) f = total X (fun a => total (g a) f) := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    rw [List.flatMap_cons, total_append, ih]
    rfl

private theorem total_zipIdx {α : Type*} (L : List α) (f : α → ℕ) :
    total L.zipIdx (fun a => f a.1) = total L f := by
  simpa only [total, List.map_map, Function.comp_def] using
    congrArg (fun l => total l f) (List.zipIdx_map_fst 0 L)

private theorem total_repeated {α : Type*} (X : List α) (b : ℕ) (f : α → ℕ) :
    total (X.flatMap (List.replicate b)) f = b * total X f := by
  rw [total_flatMap, ← total_mul]
  apply total_congr
  intro a _
  simp [total]

private theorem total_swap {α β : Type*} (X : List α) (Y : List β) (f : α → β → ℕ) :
    total X (fun a => total Y (f a)) = total Y (fun b => total X (fun a => f a b)) := by
  induction X with
  | nil => simp [total]
  | cons a X ih =>
    change total Y (f a) + total X _ = total Y (fun b => f a b + total X _)
    rw [total_add, ih]

private def cross (p q : ℕ → ℕ) (e f : Edge) : Bool :=
  decide (p e.1 < p f.1 ∧ q f.2 < q e.2)

private def hit (p q : ℕ → ℕ) (e f : Edge) : ℕ := if cross p q e f then 1 else 0

private def mixed (p q : ℕ → ℕ) (m v : ℕ) (ej : Edge × ℕ) : ℕ :=
  hit p q (v, m + v) (ej.1.1, ej.2) + hit p q (ej.1.1, ej.2) (v, m + v) +
    (hit p q (v, m + v) (ej.1.2, ej.2) + hit p q (ej.1.2, ej.2) (v, m + v))

private def mainCross (p q : ℕ → ℕ) (V : List ℕ) (m : ℕ) : ℕ :=
  ((anchors V m).product (anchors V m)).countP fun ef => cross p q ef.1 ef.2

private def mixedCross (p q : ℕ → ℕ) (V : List ℕ) (E : List Edge) : ℕ :=
  total E.zipIdx fun ej => total V fun v => mixed p q E.length v ej

private theorem product_count {α β : Type*} (X : List α) (Y : List β) (f : α → β → Bool) :
    (X.product Y).countP (fun ab => f ab.1 ab.2) =
      total X (fun a => total Y (fun b => if f a b then 1 else 0)) := by
  simp only [List.product, List.countP_flatMap, List.countP_map, Function.comp_def]
  exact total_congr (fun a _ => (total_count Y (f a)).symm)

private theorem crossing_decompose (U W V : List ℕ) (E : List Edge) (b : ℕ) :
    crossings U W ((anchors V E.length).flatMap (List.replicate b) ++ legs E) =
      b * (b * mainCross U.idxOf W.idxOf V E.length) +
        b * mixedCross U.idxOf W.idxOf V E + crossings U W (legs E) := by
  let c := hit U.idxOf W.idxOf
  let A := anchors V E.length
  let R := A.flatMap (List.replicate b)
  let G := legs E
  have mix : mixedCross U.idxOf W.idxOf V E =
      total A (fun a => total G (c a)) + total G (fun g => total A (fun a => c g a)) := by
    rw [total_swap A G c, ← total_add]
    simp only [mixedCross, G, legs, total_flatMap]
    apply total_congr
    intro ej _
    simp only [total, A, anchors, List.map_map, Function.comp_def, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← List.sum_map_add]
    apply congrArg List.sum
    exact List.map_congr_left fun v _ => by simp only [mixed, c]
  change ((R ++ G).product (R ++ G)).countP
    (fun ef => cross U.idxOf W.idxOf ef.1 ef.2) = _
  rw [product_count _ _ (cross U.idxOf W.idxOf)]
  change total (R ++ G) (fun e => total (R ++ G) (c e)) = _
  rw [total_append]
  simp_rw [total_append R G, total_add]
  simp only [R, total_repeated, total_mul]
  rw [mix]
  change b * (b * total A (fun e => total A (c e))) +
      b * total A (fun e => total G (c e)) +
      (b * total G (fun g => total A (c g)) + total G (fun g => total G (c g))) = _
  change _ = b * (b * ((A.product A).countP (fun ef => cross U.idxOf W.idxOf ef.1 ef.2))) +
    b * (_ + _) + (G.product G).countP (fun ef => cross U.idxOf W.idxOf ef.1 ef.2)
  rw [product_count A A (cross U.idxOf W.idxOf), product_count G G (cross U.idxOf W.idxOf)]
  change _ = b * (b * total A (fun a => total A (c a))) +
    b * (total A (fun a => total G (c a)) + total G (fun g => total A (fun a => c g a))) +
    total G (fun g => total G (c g))
  rw [Nat.mul_add]
  ac_rfl

private theorem bottom_mem_anchor {V : List ℕ} {m v : ℕ} (hv : v ∈ V) :
    m + v ∈ bottom V m :=
  List.mem_append_right _ (List.mem_map_of_mem hv)

private theorem bottom_nodup {V : List ℕ} (hV : V.Nodup) (m : ℕ) : (bottom V m).Nodup := by
  rw [bottom, List.nodup_append]
  refine ⟨List.nodup_range, hV.map (fun _ _ h => Nat.add_left_cancel h), ?_⟩
  intro v hv w hw
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
  have := List.mem_range.mp hv
  omega

private theorem zipped {E : List Edge} {ej : Edge × ℕ} (h : ej ∈ E.zipIdx) :
    ∃ hj : ej.2 < E.length, E[ej.2] = ej.1 := by
  obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp h)
  exact ⟨hj, he⟩

private theorem gadget_wf {V : List ℕ} {E : List Edge} (hV : V.Nodup)
    (he : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V) (K : ℕ) : WellFormed (gadget V E K) := by
  refine ⟨hV, bottom_nodup hV _, ?_⟩
  intro e h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
    have eq : e = a := (List.mem_replicate.mp h).2
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    exact eq ▸ ⟨hv, bottom_mem_anchor hv⟩
  · obtain ⟨ej, hj, h⟩ := List.mem_flatMap.mp h
    obtain ⟨hj', eq⟩ := zipped hj
    have hb : ej.2 ∈ bottom V E.length := List.mem_append_left _ (List.mem_range.mpr hj')
    have he' := he ej.1 (eq ▸ List.getElem_mem hj')
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨he'.1, hb⟩
    · exact ⟨he'.2, hb⟩

private theorem mixed_eq {p q : ℕ → ℕ} {m : ℕ} {ej : Edge × ℕ} {v : ℕ}
    (hl : q (m + v) < q ej.2 ↔ p v ≤ min (p ej.1.1) (p ej.1.2))
    (hr : q ej.2 < q (m + v) ↔ min (p ej.1.1) (p ej.1.2) < p v) :
    mixed p q m v ej = if gap p ej.1.1 ej.1.2 v then 1 else 0 := by
  simp only [mixed, hit, cross, gap, hl, hr, Bool.decide_and, Bool.and_eq_true,
    decide_eq_true_eq, min_lt_iff, le_min_iff, lt_max_iff]
  split_ifs <;> omega

private theorem mixed_ge_gaps {U W V : List ℕ} {E : List Edge}
    (hu : U.Perm V) (hw : W.Perm (bottom V E.length)) :
    gaps U E ≤ mixedCross U.idxOf W.idxOf V E := by
  have hg := total_zipIdx E (fun e => U.countP (gap U.idxOf e.1 e.2))
  change total E _ ≤ _
  rw [← hg]
  apply total_le
  intro ej hj
  rw [hu.countP_eq, ← total_count]
  apply total_le
  intro v _
  have hm : ej.2 ∈ W := hw.mem_iff.mpr
    (List.mem_append_left _ (List.mem_range.mpr (zipped hj).choose))
  have hne : W.idxOf ej.2 ≠ W.idxOf (E.length + v) := by
    intro h
    have heq := (List.idxOf_inj hm).mp h
    have hlt := (zipped hj).choose
    omega
  unfold gap mixed hit cross
  split
  · rename_i h
    simp only [decide_eq_true_eq, min_lt_iff, lt_max_iff] at h
    rcases h with ⟨h | h, h' | h'⟩
    · omega
    · by_cases hr : W.idxOf ej.2 < W.idxOf (E.length + v)
      · simp [h', hr]; omega
      · have hr' : W.idxOf (E.length + v) < W.idxOf ej.2 := by omega
        simp [h, hr']; omega
    · by_cases hr : W.idxOf ej.2 < W.idxOf (E.length + v)
      · simp [h', hr]; omega
      · have hr' : W.idxOf (E.length + v) < W.idxOf ej.2 := by omega
        simp [h, hr']; omega
    · omega
  · exact Nat.zero_le _

private theorem sorted_lt_iff {L : List ℕ} {key : ℕ → ℕ}
    (hs : L.Pairwise fun a b => key a ≤ key b) {x y : ℕ}
    (hx : x ∈ L) (hy : y ∈ L) (hne : key x ≠ key y) :
    L.idxOf x < L.idxOf y ↔ key x < key y := by
  have h (a b : ℕ) (ha : a ∈ L) (hb : b ∈ L) (hlt : L.idxOf a < L.idxOf b) :
      key a ≤ key b := by
    have ha' := List.idxOf_lt_length_of_mem ha
    have hb' := List.idxOf_lt_length_of_mem hb
    simpa only [List.getElem_idxOf] using
      List.pairwise_iff_getElem.mp hs _ _ ha' hb' hlt
  have hi : L.idxOf x ≠ L.idxOf y := fun he => hne (congrArg key ((List.idxOf_inj hx).mp he))
  exact ⟨fun hab => lt_of_le_of_ne (h x y hx hy hab) hne,
    fun hab => by
      by_contra hn
      exact (not_le_of_gt hab) (h y x hy hx (by omega))⟩

private theorem good_bottom {U V : List ℕ} {E : List Edge} (hu : U.Perm V) :
    ∃ W : List ℕ, W.Perm (bottom V E.length) ∧
      mainCross U.idxOf W.idxOf V E.length = 0 ∧
      mixedCross U.idxOf W.idxOf V E = gaps U E := by
  let p := U.idxOf
  let m := E.length
  let key (j : ℕ) :=
    if j < m then
      let e := E[j]!
      2 * min (p e.1) (p e.2) + 1
    else 2 * p (j - m)
  let cmp (i j : ℕ) := decide (key i ≤ key j)
  let W := (bottom V m).mergeSort cmp
  have hw : W.Perm (bottom V m) := List.mergeSort_perm _ _
  have hs : W.Pairwise (fun a b => key a ≤ key b) := by
    have h := List.pairwise_mergeSort (le := cmp)
      (fun a b c hab hbc => by
        simp only [cmp, decide_eq_true_eq] at *
        exact le_trans hab hbc)
      (fun a b => by simpa [cmp] using le_total (key a) (key b)) (bottom V m)
    exact h.imp fun h => by simpa [cmp] using h
  have ha (v : ℕ) : key (m + v) = 2 * p v := by simp [key]
  have hm (v : ℕ) (hv : v ∈ V) : m + v ∈ W :=
    hw.mem_iff.mpr (bottom_mem_anchor hv)
  refine ⟨W, hw, ?_, ?_⟩
  · apply List.countP_eq_zero.mpr
    rintro ⟨a, b⟩ hab
    obtain ⟨hab₁, hab₂⟩ := List.mem_product.mp hab
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hab₁
    obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hab₂
    change ¬ (cross p W.idxOf (v, m + v) (w, m + w) = true)
    simp only [cross, decide_eq_true_eq]
    rintro ⟨hvw, hcross⟩
    have hk : key (m + v) < key (m + w) := by rw [ha, ha]; omega
    exact (sorted_lt_iff hs (hm v hv) (hm w hw') hk.ne).mpr hk |>.not_gt hcross
  · have hg :
        total E.zipIdx (fun ej => U.countP (gap p ej.1.1 ej.1.2)) = gaps U E :=
      total_zipIdx E (fun e => U.countP (gap p e.1 e.2))
    rw [← hg]
    apply total_congr
    intro ej hj
    obtain ⟨hj', he⟩ := zipped hj
    have hkey : key ej.2 = 2 * min (p ej.1.1) (p ej.1.2) + 1 := by
      have hjm : ej.2 < m := hj'
      have hget : E[ej.2]! = ej.1 := (getElem!_pos E ej.2 hj').trans he
      have hk : key ej.2 = 2 * min (p (E[ej.2]!).1) (p (E[ej.2]!).2) + 1 :=
        ite_eq_left hjm
      rw [hk, hget]
    have hjW : ej.2 ∈ W := hw.mem_iff.mpr
      (List.mem_append_left _ (List.mem_range.mpr hj'))
    rw [hu.countP_eq, ← total_count]
    apply total_congr
    intro v hv
    have hne : key (m + v) ≠ key ej.2 := by rw [ha, hkey]; omega
    apply mixed_eq
    · change W.idxOf (m + v) < W.idxOf ej.2 ↔ p v ≤ min (p ej.1.1) (p ej.1.2)
      rw [sorted_lt_iff hs (hm v hv) hjW hne, ha, hkey]
      omega
    · change W.idxOf ej.2 < W.idxOf (m + v) ↔ min (p ej.1.1) (p ej.1.2) < p v
      rw [sorted_lt_iff hs hjW (hm v hv) hne.symm, ha, hkey]
      omega

private theorem legs_bound (U W : List ℕ) (E : List Edge) :
    crossings U W (legs E) ≤ noise E := by
  have hlen : (legs E).length = 2 * E.length := by
    simp [legs, List.length_flatMap, List.map_const', Nat.mul_comm]
  unfold crossings
  refine List.countP_le_length.trans ?_
  simp [List.product, List.length_flatMap, List.map_const', hlen, noise]

private theorem gadget_correct {V : List ℕ} {E : List Edge} {K : ℕ}
    (hV : V.Nodup) (hE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2)
    (hK : E.length ≤ K) :
    BipartiteCrossingNumberFeasible (gadget V E K) ↔
      ∃ U : List ℕ, U.Perm V ∧ arrangement U E ≤ K := by
  have cost_eq (U : List ℕ) (hu : U.Perm V) :
      arrangement U E = gaps U E + E.length :=
    arrangement_eq (hu.nodup_iff.mpr hV) fun e he =>
      ⟨hu.mem_iff.mpr (hE e he).1, hu.mem_iff.mpr (hE e he).2.1, (hE e he).2.2⟩
  constructor
  · rintro ⟨U, W, hu, hw, hc⟩
    change U.Perm V at hu
    change W.Perm (bottom V E.length) at hw
    have hm := Nat.mul_le_mul_left (weight E) (mixed_ge_gaps hu hw)
    change crossings U W ((anchors V E.length).flatMap (List.replicate (weight E)) ++ legs E) ≤
      weight E * (K - E.length) + noise E at hc
    rw [crossing_decompose] at hc
    refine ⟨U, hu, ?_⟩
    rw [cost_eq U hu]
    by_contra hn
    have ht : K - E.length + 1 ≤ gaps U E := by omega
    have ht' := Nat.mul_le_mul_left (weight E) ht
    rw [Nat.mul_add, Nat.mul_one] at ht'
    simp only [weight] at hc hm ht'
    omega
  · rintro ⟨U, hu, hc⟩
    obtain ⟨W, hw, hzero, he⟩ := good_bottom (E := E) hu
    refine ⟨U, W, hu, hw, ?_⟩
    change crossings U W ((anchors V E.length).flatMap (List.replicate (weight E)) ++ legs E) ≤
      weight E * (K - E.length) + noise E
    rw [crossing_decompose, hzero, Nat.mul_zero, Nat.mul_zero, Nat.zero_add, he]
    rw [cost_eq U hu] at hc
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (legs_bound U W E)

private theorem compress_arrangement {n K : ℕ} {E : List Edge}
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) :
    MinimumLinearArrangement.MinimumLinearArrangementFeasible (n, E, K) ↔
      ∃ U : List ℕ, U.Perm (vertices E) ∧ arrangement U E ≤ K := by
  have hv (v : ℕ) (hm : v ∈ vertices E) : v ∈ List.range n := by
    simp only [vertices, mem_unique, endpoints, List.mem_flatMap] at hm
    obtain ⟨e, he, hm⟩ := hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact List.mem_range.mpr (hE _ he).1
    · exact List.mem_range.mpr (hE _ he).2
  change (∃ U : List ℕ, U.Perm (List.range n) ∧ arrangement U E ≤ K) ↔ _
  constructor
  · rintro ⟨U, hU, hK⟩
    let A := U.filter fun v => decide (v ∈ vertices E)
    have hsub : A.Sublist U := List.filter_sublist
    have hn : U.Nodup := hU.nodup_iff.mpr List.nodup_range
    have hp : A.Perm (vertices E) := by
      refine (List.perm_ext_iff_of_nodup (hsub.nodup hn) (unique_nodup _)).mpr ?_
      intro v
      simp only [A, List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun h => ⟨hU.mem_iff.mpr (hv v h), h⟩⟩
    refine ⟨A, hp, le_trans ?_ hK⟩
    apply total_le
    intro e he
    obtain ⟨ha, hb⟩ := endpoints_mem he
    exact gapCount_sublist hn hsub (hp.mem_iff.mpr ha) (hp.mem_iff.mpr hb)
  · rintro ⟨U, hU, hK⟩
    let R := (List.range n).filter fun v => decide (v ∉ vertices E)
    have hn : U.Nodup := hU.nodup_iff.mpr (unique_nodup _)
    have hR : R.Nodup := List.nodup_range.filter _
    have hA : (U ++ R).Nodup := by
      rw [List.nodup_append]
      refine ⟨hn, hR, ?_⟩
      intro v h₁ w h₂ eq
      subst w
      exact (of_decide_eq_true (List.mem_filter.mp h₂).2) (hU.mem_iff.mp h₁)
    have hp : (U ++ R).Perm (List.range n) := by
      refine (List.perm_ext_iff_of_nodup hA List.nodup_range).mpr ?_
      intro v
      simp only [R, List.mem_append, List.mem_filter, decide_eq_true_eq, hU.mem_iff]
      by_cases h : v ∈ vertices E <;> simp [h, hv v]
    refine ⟨U ++ R, hp, le_trans (le_of_eq ?_) hK⟩
    apply total_congr
    intro e he
    obtain ⟨ha, hb⟩ := endpoints_mem he
    rw [List.idxOf_append_of_mem (hU.mem_iff.mpr ha),
      List.idxOf_append_of_mem (hU.mem_iff.mpr hb)]

private abbrev Source := MinimumLinearArrangement.MinimumLinearArrangementInstance

private def sourceEdgeCheck (i : Source) (e : Edge) : Bool :=
  decide (e.1 < i.1) && decide (e.2 < i.1) && !decide (e.1 = e.2) &&
    i.2.1.all (fun f => !(decide (e.1 = f.2) && decide (e.2 = f.1)))

private def sourceCheck (i : Source) : Bool :=
  decide i.2.1.Nodup && i.2.1.all (sourceEdgeCheck i)

private theorem sourceCheck_spec (i : Source) :
    sourceCheck i = true ↔ MinimumLinearArrangement.WellFormed i := by
  simp only [sourceCheck, sourceEdgeCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_false_iff,
    MinimumLinearArrangement.WellFormed]
  apply and_congr_right
  intro _
  refine forall_congr' (fun e => forall_congr' (fun _ => ?_))
  constructor
  · rintro ⟨⟨⟨ha, hb⟩, hn⟩, hall⟩
    refine ⟨ha, hb, hn, fun hr => ?_⟩
    simpa using hall e.swap hr
  · rintro ⟨ha, hb, hn, hr⟩
    refine ⟨⟨⟨ha, hb⟩, hn⟩, ?_⟩
    intro f hf
    by_cases h : e.1 = f.2
    · refine Or.inr fun h' => hr ?_
      have heq : f = (e.2, e.1) := Prod.ext h'.symm h.symm
      rwa [← heq]
    · exact Or.inl h

private def rejected : BipartiteCrossingNumberInstance := ([0, 0], [], [], 0)

private def reduceInstance (i : Source) : BipartiteCrossingNumberInstance :=
  if sourceCheck i && !(decide (i.2.2 < i.2.1.length)) then
    gadget (vertices i.2.1) i.2.1 i.2.2
  else rejected

private theorem rejected_wf : ¬ WellFormed rejected := by
  intro h
  have := h.1
  simp [rejected] at this

private theorem reduceInstance_correct (i : Source) :
    MinimumLinearArrangement.WellFormed i ∧
      MinimumLinearArrangement.MinimumLinearArrangementFeasible i ↔
    WellFormed (reduceInstance i) ∧ BipartiteCrossingNumberFeasible (reduceInstance i) := by
  obtain ⟨n, E, K⟩ := i
  let i : Source := (n, E, K)
  change _ ∧ _ ↔ WellFormed (reduceInstance i) ∧ _
  by_cases h : MinimumLinearArrangement.WellFormed i
  · have hs := (sourceCheck_spec i).mpr h
    have he (e : Edge) (hem : e ∈ E) : e.1 ∈ vertices E ∧ e.2 ∈ vertices E ∧ e.1 ≠ e.2 :=
      ⟨(endpoints_mem hem).1, (endpoints_mem hem).2, (h.2 e hem).2.2.1⟩
    by_cases hk : E.length ≤ K
    · have hr : reduceInstance i = gadget (vertices E) E K := by
        simp [reduceInstance, hs, i, Nat.not_lt.mpr hk]
      have hV : (vertices E).Nodup := unique_nodup _
      have hG := gadget_wf hV (fun e hem => endpoints_mem (e := e) hem) K
      rw [hr, and_iff_right h, and_iff_right hG, gadget_correct hV he hk]
      exact compress_arrangement fun e hm => ⟨(h.2 e hm).1, (h.2 e hm).2.1⟩
    · have hr : reduceInstance i = rejected := by
        simp [reduceInstance, hs, i, Nat.lt_of_not_ge hk]
      rw [hr, and_iff_right h, iff_false_intro rejected_wf, false_and]
      apply iff_false_intro
      rintro ⟨U, hU, hC⟩
      have hp : U.Nodup := hU.nodup_iff.mpr List.nodup_range
      have hEU (e : Edge) (hm : e ∈ E) : e.1 ∈ U ∧ e.2 ∈ U ∧ e.1 ≠ e.2 :=
        ⟨hU.mem_iff.mpr (List.mem_range.mpr (h.2 e hm).1),
          hU.mem_iff.mpr (List.mem_range.mpr (h.2 e hm).2.1), (h.2 e hm).2.2.1⟩
      change arrangement U E ≤ K at hC
      rw [arrangement_eq hp hEU] at hC
      omega
  · have hs : sourceCheck i = false :=
      Bool.eq_false_iff.mpr (fun e => h ((sourceCheck_spec i).mp e))
    have hr : reduceInstance i = rejected := by simp [reduceInstance, hs]
    rw [hr, iff_false_intro h, false_and, iff_false_intro rejected_wf, false_and]

open PolyRaw (encode_pair encode_bool encode_list encode_nil encode_cons length_le_encode_list)

private theorem rawAll {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β → Bool} (hf : PolyRaw (fun p : α × β => f p.1 p.2)) :
    PolyRaw (fun p : α × List β => p.2.all (f p.1)) := by
  obtain ⟨F, hF, hFe⟩ := hf
  let P (c b : List Bool) := (F (delimit c ++ b)).headD false
  have hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s) :=
    polyHead ((polyPack polyFirstFrame polyAfterFrame).comp hF)
  refine ⟨fun s => [allF P (firstFrame s) (afterFrame s)],
    polyBit (polyAllF hP polyFirstFrame polyAfterFrame), fun ⟨a, L⟩ => ?_⟩
  have h (b : β) : P (bitEncode a) (bitEncode b) = f a b := by
    change (F (bitEncode (a, b))).headD false = _
    rw [hFe, encode_bool]
    rfl
  simp only [encode_pair, encode_bool, firstFrame_delimit, afterFrame_delimit, encode_list, allF,
    undelimitBlocks_flatten_delimit, List.all_map, Function.comp_def, h]

open PolyRaw (pair fst snd boolOp listFlatMap listFlatMapIdx listMap)
open BinaryNatArith (natAdd_raw natSub_raw natMul_raw)

private theorem rawMem : PolyRaw (fun p : ℕ × List ℕ => decide (p.1 ∈ p.2)) := by
  have h := rawAll (f := fun v w : ℕ => !decide (v = w))
    (boolOp (fun b _ => !b) PolyRaw.natEq (PolyRaw.const false))
  refine (boolOp (fun b _ => !b) h (PolyRaw.const false)).congr fun ⟨v, L⟩ => ?_
  by_cases hv : v ∈ L
  · have hfalse : L.all (fun w => !decide (v = w)) = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      have hh := List.all_eq_true.mp ht v hv
      simp at hh
    simp [hfalse, hv]
  · have htrue : L.all (fun w => !decide (v = w)) = true := by
      apply List.all_eq_true.mpr
      intro w hw
      have hne : v ≠ w := fun e => hv (e ▸ hw)
      simp [hne]
    simp [htrue, hv]

private theorem rawUnique : PolyRaw unique := by
  have hmem := (pair snd fst).comp rawMem
  have hi : PolyRaw insertVertex := by
    refine (PolyRaw.ite hmem fst (PolyRaw.cons snd fst)).congr fun p => ?_
    simp [insertVertex]
  have hbound (A L : List ℕ) :
      (bitEncode (L.foldl (fun A v => insertVertex (A, v)) A)).length ≤
        (bitEncode A).length + (bitEncode L).length := by
    induction L generalizing A with
    | nil => simp [encode_nil]
    | cons v L ih =>
      rw [List.foldl_cons, encode_cons, List.length_append]
      refine (ih _).trans ?_
      unfold insertVertex
      split <;> simp only [encode_cons, List.length_append] <;> omega
  have hf := PolyRaw.foldl hi X fun A L => by
    have h := hbound A L
    simp only [Polynomial.eval_X, encode_pair, List.length_append, length_delimit]
    omega
  exact (pair (PolyRaw.const []) PolyRaw.id).comp hf

private theorem rawSourceCheck : PolyRaw sourceCheck := by
  have hs : PolyRaw (fun p : Edge × Edge =>
      !(decide (p.1.1 = p.2.2) && decide (p.1.2 = p.2.1))) := by
    have hfst : PolyRaw (fun p : Edge × Edge => p.1) := fst
    have hsnd : PolyRaw (fun p : Edge × Edge => p.2) := snd
    have h₁ := (pair (hfst.comp fst) (hsnd.comp snd)).comp PolyRaw.natEq
    have h₂ := (pair (hfst.comp snd) (hsnd.comp fst)).comp PolyRaw.natEq
    exact boolOp (fun a b => !(a && b)) h₁ h₂
  have ha : PolyRaw (fun p : Source × Edge =>
      p.1.2.1.all (fun f => !(decide (p.2.1 = f.2) && decide (p.2.2 = f.1)))) :=
    (pair snd (fst.comp (snd.comp fst))).comp
      (rawAll (f := fun e f : Edge => !(decide (e.1 = f.2) && decide (e.2 = f.1))) hs)
  have hi : PolyRaw (fun p : Source × Edge => p.1) := fst
  have he : PolyRaw (fun p : Source × Edge => p.2) := snd
  have h₁ := (pair (he.comp fst) (hi.comp fst)).comp PolyRaw.natLt
  have h₂ := (pair (he.comp snd) (hi.comp fst)).comp PolyRaw.natLt
  have hn := (snd : PolyRaw (fun p : Source × Edge => p.2)).comp
    (boolOp (fun a _ => !a) PolyRaw.natEq (PolyRaw.const false))
  have hc : PolyRaw (fun p : Source × Edge => sourceEdgeCheck p.1 p.2) :=
    boolOp Bool.and (boolOp Bool.and (boolOp Bool.and h₁ h₂) hn) ha
  have hEdges : PolyRaw (fun i : Source => i.2.1) := snd.comp fst
  have hall := (pair PolyRaw.id hEdges).comp (rawAll (f := sourceEdgeCheck) hc)
  have hd : PolyRaw (fun L : List Edge => decide L.Nodup) := by
    refine ⟨fun x => [BanksWinner.nodupRaw false x],
      polyBit (BanksWinner.polyNodupRaw false polyId), fun L => ?_⟩
    change [BanksWinner.nodupRaw false (bitEncode L)] = [decide L.Nodup]
    rw [BanksWinner.nodupRaw_pair (bitDecode_bitEncode L)]
  exact boolOp Bool.and (hEdges.comp hd) hall

private theorem rawGadget : PolyRaw (fun p : Source => gadget (vertices p.2.1) p.2.1 p.2.2) := by
  have hadd : PolyRaw (fun p : ℕ × ℕ => p.1 + p.2) := natAdd_raw
  have hsub : PolyRaw (fun p : ℕ × ℕ => p.1 - p.2) := natSub_raw
  have hmul : PolyRaw (fun p : ℕ × ℕ => p.1 * p.2) := natMul_raw
  have hE : PolyRaw (fun E : List Edge => endpoints E) :=
    listFlatMap PolyRaw.id
      (PolyRaw.cons (snd.comp fst) (PolyRaw.singleton (snd.comp snd)))
  have hV : PolyRaw vertices := hE.comp rawUnique
  have hm : PolyRaw (fun E : List Edge => E.length) := PolyRaw.length
  have hsize := (pair (PolyRaw.const 2) hm).comp hmul
  have hnoise : PolyRaw noise := (pair hsize hsize).comp hmul
  have hw : PolyRaw weight := hnoise.comp PolyRaw.succ
  have hRange := PolyRaw.range hw ((2 * X) * (2 * X) + 1) fun E => by
    have h := length_le_encode_list E
    have h' := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h) (Nat.mul_le_mul_left 2 h)
    simpa [weight, noise] using Nat.add_le_add_right h' 1
  have hrepl : PolyRaw (fun p : List Edge × Edge => List.replicate (weight p.1) p.2) := by
    refine (listMap (f := fun p _ => p.2) (fst.comp hRange) (fst.comp snd)).congr fun p => ?_
    simp [List.map_const']
  have hsum : PolyRaw (fun p : List Edge × ℕ => p.1.length + p.2) :=
    (pair (fst.comp hm) snd).comp hadd
  have hb : PolyRaw (fun E => bottom (vertices E) E.length) :=
    PolyRaw.append PolyRaw.rangeLength (listMap hV hsum)
  have hA : PolyRaw (fun E => anchors (vertices E) E.length) :=
    listMap hV (pair snd hsum)
  have hR : PolyRaw (fun E => (anchors (vertices E) E.length).flatMap
      (List.replicate (weight E))) := listFlatMap hA hrepl
  have hL : PolyRaw legs := by
    have hj : PolyRaw (fun p : List Edge × (Edge × ℕ) => p.2.2) := snd.comp snd
    have hl := pair (snd.comp fst |>.comp fst) hj
    have hr := pair (snd.comp fst |>.comp snd) hj
    exact listFlatMapIdx PolyRaw.id (PolyRaw.cons hl (PolyRaw.singleton hr))
  have he : PolyRaw (fun p : Source => p.2.1) := snd.comp fst
  have hk : PolyRaw (fun p : Source => p.2.2) := snd.comp snd
  have hD := (pair hk (he.comp hm)).comp hsub
  have hK := (pair ((pair (he.comp hw) hD).comp hmul) (he.comp hnoise)).comp hadd
  exact pair (he.comp hV) (pair (he.comp hb) (pair (he.comp (PolyRaw.append hR hL)) hK))

private theorem rawReduce : PolyRaw reduceInstance := by
  have hm : PolyRaw (fun p : Source => p.2.1.length) := snd.comp (fst.comp PolyRaw.length)
  have hk : PolyRaw (fun p : Source => p.2.2) := snd.comp snd
  have hlt := (pair hk hm).comp PolyRaw.natLt
  exact PolyRaw.ite (boolOp (fun a b => a && !b) rawSourceCheck hlt) rawGadget
    (PolyRaw.const rejected)

private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := Source) x).elim rejected reduceInstance)

private theorem polyReduce : IsPolyTime reduce := by
  refine IsPolyTime.comp (PolyRaw.decodeElim ?_ ?_ rawReduce rejected)
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
  · exact polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_nat
        polyCanonical_nat)) polyCanonical_nat)
  · exact polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat)) polyDecodable_nat)

private theorem reduce_correct (x : List Bool) :
    MinimumLinearArrangement.minimumLinearArrangementDec x =
      bipartiteCrossingNumberDec (reduce x) := by
  cases h : bitDecode (α := Source) x with
  | none =>
    simp [MinimumLinearArrangement.minimumLinearArrangementDec, bipartiteCrossingNumberDec,
      reduce, h, bitDecode_bitEncode, rejected_wf]
  | some i =>
    simp only [MinimumLinearArrangement.minimumLinearArrangementDec, reduce, h, Option.elim,
      bipartiteCrossingNumberDec, bitDecode_bitEncode]
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using reduceInstance_correct i)

end Reduction

/-- **SAT reduces to BIPARTITE CROSSING NUMBER.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1983). -/
public theorem satDec_polyManyOneRed_bipartiteCrossingNumber :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec bipartiteCrossingNumberDec
    := by
  obtain ⟨f, hf, he⟩ :=
    MinimumLinearArrangement.satDec_polyManyOneRed_minimumLinearArrangement
  exact ⟨reduce ∘ f, MetaMathlibExt.ComplexityTheory.IsPolyTime.comp hf polyReduce,
    fun x => (he x).trans (reduce_correct (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.BipartiteCrossingNumber
