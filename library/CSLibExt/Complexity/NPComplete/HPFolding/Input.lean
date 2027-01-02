/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding.Strips
public import CSLibExt.Computability.Complexity.Karp.ColorComplete
import Mathlib.Tactic

/-!
# Exact packing data associated with the colour graph
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips

open Cslib.Complexity.Karp MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal Finset

namespace Pieces

abbrev Triple := ℕ × ℕ × ℕ

def test (X Y Z : ℕ → ℕ) (t : Triple) := X t.1 + Y t.2.1 + Z t.2.2

def point (n m e : ℕ) := 3 * n * m + e * (n+1)

def base (n e v c : ℕ) := 3 * (e * n + v) + c

def port (u w b c v : ℕ) : ℕ × ℕ :=
  if v = u then (b, b+c) else if v = w then (b+1, b+c)
  else (b+3+dummyRank u w v, b+3+dummyRank u w v)

theorem port_sum (X Y : ℕ → ℕ) (n u w b c : ℕ) (hu : u < n) (hw : w < n) (hne : u ≠ w) :
    (∑ v ∈ range n, (X (port u w b c v).1 + Y (port u w b c v).2)) =
      X b + X (b+1) + 2 * Y (b+c) + ∑ a ∈ range (n-2), (X (b+3+a) + Y (b+3+a)) := by
  let R := ((range n).erase u).erase w
  have mem (i : ℕ) : i ∈ R ↔ i ≠ w ∧ i ≠ u ∧ i < n := by simp [R]
  have hi : Set.InjOn (dummyRank u w) ↑R := by
    intro x hx y hy e
    have ax := (mem x).mp hx
    have ay := (mem y).mp hy
    unfold dummyRank at e
    split_ifs at e <;> omega
  have ran : R.image (dummyRank u w) = range (n - 2) := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      have h := (mem x).mp hx
      apply mem_range.mpr
      unfold dummyRank
      split_ifs <;> omega
    · rw [card_range, card_image_of_injOn hi]
      unfold R
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, mem_range.mpr hw⟩),
        card_erase_of_mem (mem_range.mpr hu), card_range]
      omega
  have hsum : (∑ a ∈ range (n - 2), (X (b+3+a) + Y (b+3+a))) =
      ∑ v ∈ R, (X (port u w b c v).1 + Y (port u w b c v).2) := by
    rw [← ran, sum_image hi]
    refine sum_congr rfl fun v hv => ?_
    obtain ⟨h₁,h₂,-⟩ := (mem v).mp hv
    simp [port, h₁, h₂]
  rw [hsum, ← add_sum_erase _ _ (mem_range.mpr hu),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨hne.symm, mem_range.mpr hw⟩)]
  simp only [port, ↓reduceIte, hne.symm, R]
  ring

def piece (X Y Z : ℕ → ℕ) (n m u w e c : ℕ) :=
  let b := point n m e
  X (b+2) + Y (b+c) + Z (b+n) +
  (∑ v ∈ range n, (X (base n e v c) + Y (base n e v c) + Z (b+v))) +
  (∑ v ∈ range n, (X (base n e v c) + Y (base n e v c) + Z (base n e v c))) +
  ∑ v ∈ range n, (X (port u w b c v).1 + Y (port u w b c v).2 + Z (base n e v c))

theorem triples_sum (n : ℕ) (es : List (ℕ × ℕ)) (X Y Z : ℕ → ℕ) :
    ((colorTriples n es).map (test X Y Z)).sum =
      ∑ e ∈ range es.length, ∑ c ∈ range 3,
        piece X Y Z n es.length (es.getD e (0,0)).1 (es.getD e (0,0)).2 e c := by
  let m := es.length
  have map (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
    rw [← List.sum_toFinset f List.nodup_range, List.toFinset_range]
  have flat (n : ℕ) (f : ℕ → List ℕ) :
      ((List.range n).flatMap f).sum = ∑ i ∈ range n, (f i).sum := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.sum_append, ih,
        sum_range_succ]
  have shift (f : ℕ → ℕ) : (∑ e ∈ range m, f ((e + 1) % m)) = ∑ e ∈ range m, f e := by
    cases m with
    | zero => simp
    | succ k =>
      rw [sum_range_succ, Nat.mod_self, sum_range_succ' f]
      exact congrArg (· + f 0) (sum_congr rfl fun i hi => by
        rw [Nat.mod_eq_of_lt (by have := mem_range.mp hi; omega)])
  have sumOne (c : ℕ) :
      ((freeTriples n m c).map (test X Y Z)).sum +
      ((passTriples n m c).map (test X Y Z)).sum +
      ((absorbTriples n m c).map (test X Y Z)).sum +
      ((portTriples n es c).map (test X Y Z)).sum =
        ∑ e ∈ range m, piece X Y Z n m (es.getD e (0,0)).1 (es.getD e (0,0)).2 e c := by
    have ports (v e : ℕ) :
        let uv := es.getD e (0,0)
        let b := point n m e
        test X Y Z (if v = uv.1 then (b,b+c,base n e v c)
          else if v = uv.2 then (b+1,b+c,base n e v c)
          else (b+3+dummyRank uv.1 uv.2 v,b+3+dummyRank uv.1 uv.2 v,base n e v c)) =
          X (port uv.1 uv.2 b c v).1 + Y (port uv.1 uv.2 b c v).2 + Z (base n e v c) := by
      dsimp only [port, test]
      split_ifs <;> rfl
    have per (v : ℕ) :
        (∑ e ∈ range m, Y (base n ((e + 1) % m) v c)) = ∑ e ∈ range m, Y (base n e v c) :=
      shift (fun e => Y (base n e v c))
    simp only [freeTriples, passTriples, absorbTriples, portTriples, List.map_flatMap, List.map_map,
      flat, map, Function.comp_apply]
    simp only [piece, sum_add_distrib]
    rw [sum_comm (s := range m) (t := range n) (f := fun e v => X (base n e v c)),
      sum_comm (s := range m) (t := range n) (f := fun e v => Y (base n e v c)),
      sum_comm (s := range m) (t := range n) (f := fun e v => Z (point n m e + v)),
      sum_comm (s := range m) (t := range n) (f := fun e v => Z (base n e v c)),
      sum_comm (s := range m) (t := range n) (f := fun e v =>
        X (port (es.getD e (0,0)).1 (es.getD e (0,0)).2 (point n m e) c v).1),
      sum_comm (s := range m) (t := range n) (f := fun e v =>
        Y (port (es.getD e (0,0)).1 (es.getD e (0,0)).2 (point n m e) c v).2)]
    unfold point base at ports per ⊢
    unfold m at ports per ⊢
    dsimp only at ports
    simp only [ports]
    simp only [test, sum_add_distrib, per]
  have three (f : ℕ → ℕ) : (∑ c ∈ range 3, f c) = f 0 + f 1 + f 2 := by
    simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [sum_comm, three, ← sumOne 0, ← sumOne 1, ← sumOne 2]
  simp only [colorTriples, List.map_append, List.sum_append, m]
  ac_rfl

theorem piece_sum (X Y Z : ℕ → ℕ) (n m u w e : ℕ) (hn : 3 ≤ n)
    (hu : u < n) (hw : w < n) (hne : u ≠ w) :
    let F := fun i => X i + Y i + Z i
    (∑ c ∈ range 3, piece X Y Z n m u w e c) =
      2 * (∑ v ∈ range n, ∑ c ∈ range 3, F (base n e v c)) +
      3 * (∑ j ∈ range (n + 1), F (point n m e + j)) := by
  let b := point n m e
  let F := fun i => X i + Y i + Z i
  let A (c : ℕ) := ∑ v ∈ range n, F (base n e v c)
  let B := (∑ a ∈ range (n - 2), (X (b+3+a) + Y (b+3+a)))
  let C := ∑ j ∈ range (n+1), Z (b+j)
  have calcC : C = (∑ j ∈ range n, Z (b+j)) + Z (b+n) := sum_range_succ _ _
  have per (c : ℕ) : piece X Y Z n m u w e c =
      2 * A c + C + (X b + X (b+1) + X (b+2) + 3 * Y (b+c) + B) := by
    have p := port_sum X Y n u w b c hu hw hne
    change _ = _ + B at p
    rw [sum_add_distrib] at p
    simp only [piece, A, F, sum_add_distrib, calcC, b] at p ⊢
    linear_combination p
  have tail : (∑ j ∈ range (n+1), F (b+j)) =
      X b + X (b+1) + X (b+2) + Y b + Y (b+1) + Y (b+2) + B + C := by
    have a : (∑ j ∈ range (n+1), (X (b+j) + Y (b+j))) =
        (∑ j ∈ range 3, (X (b+j) + Y (b+j))) + B := by
      rw [show n + 1 = 3 + (n - 2) by omega, sum_range_add]
      simp only [B, add_assoc]
    unfold F
    rw [sum_add_distrib, a]
    simp only [sum_range_succ, sum_range_zero, zero_add, add_zero, C]
    ac_rfl
  change _ = 2 * (∑ v ∈ range n, ∑ c ∈ range 3, F (base n e v c)) +
    3 * (∑ j ∈ range (n+1), F (b+j))
  rw [sum_comm (s := range n) (t := range 3), tail]
  have three (f : ℕ → ℕ) : (∑ c ∈ range 3, f c) = f 0 + f 1 + f 2 := by
    simp only [sum_range_succ, sum_range_zero, zero_add]
  change _ = 2 * (∑ c ∈ range 3, A c) + _
  rw [three, three, per, per, per, add_zero]
  ring

theorem balance (X Y Z : ℕ → ℕ) (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    let F := fun i => X i + Y i + Z i
    ((colorTriples n es).map (test X Y Z)).sum + (∑ i ∈ range (3*n*es.length), F i) =
      3 * (∑ i ∈ range ((4*n+1)*es.length), F i) := by
  let m := es.length
  let F := fun i => X i + Y i + Z i
  have tile (f : ℕ → ℕ) (u v : ℕ) :
      (∑ e ∈ range u, ∑ i ∈ range v, f (e*v+i)) = ∑ j ∈ range (u*v), f j := by
    induction u with
    | zero => simp
    | succ u ih => rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]
  have head : (∑ e ∈ range m, ∑ v ∈ range n, ∑ c ∈ range 3, F (base n e v c)) =
      ∑ i ∈ range (3*n*m), F i := by
    simp only [base, mul_comm 3 ( _ * n + _)]
    rw [tile (fun j => ∑ c ∈ range 3, F (j*3+c)) m n, tile, show m*n*3 = 3*n*m by ring]
  have tail : (∑ i ∈ range (3*n*m), F i) +
      (∑ e ∈ range m, ∑ j ∈ range (n+1), F (point n m e + j)) =
      ∑ i ∈ range ((4*n+1)*m), F i := by
    rw [show (4*n+1)*m = 3*n*m + m*(n+1) by ring, sum_range_add,
      ← tile (fun j => F (3*n*m+j)) m (n+1)]
    simp only [point, add_assoc]
  have one (e : ℕ) (h : e ∈ range m) :
      (∑ c ∈ range 3, piece X Y Z n m (es.getD e (0,0)).1 (es.getD e (0,0)).2 e c) =
      2 * (∑ v ∈ range n, ∑ c ∈ range 3, F (base n e v c)) +
      3 * (∑ j ∈ range (n+1), F (point n m e + j)) := by
    have hi : e < es.length := mem_range.mp h
    simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
    obtain ⟨h₁,h₂,h₃⟩ := he _ (List.getElem_mem hi)
    exact piece_sum X Y Z n m _ _ e hn h₁ h₂ h₃
  change ((colorTriples n es).map (test X Y Z)).sum + (∑ i ∈ range (3*n*m), F i) =
    3 * (∑ i ∈ range ((4*n+1)*m), F i)
  rw [triples_sum, sum_congr rfl one, sum_add_distrib, ← mul_sum, ← mul_sum, head, ← tail]
  ring

theorem graph_spec (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    let p := (9*n + 3)*es.length
    let B := binTarget ((4*n + 1)*es.length)
    let xs := colorItems n es
    Valid ⟨p,B,xs⟩ ∧ ((edgeGraph n es).Colorable 3 ↔ ExactFourBin p B xs) := by
  let ts := colorTriples n es
  let q := (4*n + 1)*es.length
  let cut := 3*n*es.length
  have hcut : cut ≤ q := by unfold cut q; nlinarith
  have hq : 1 ≤ q := by unfold q; nlinarith
  have gt (X Y Z : ℕ → ℕ) : test X Y Z = fun t => X t.1 + Y t.2.1 + Z t.2.2 := rfl
  have ht : ts.length + cut = 3*q := by
    have h := balance (fun _ => 1) (fun _ => 0) (fun _ => 0) n es hn he
    simpa only [gt, add_zero, List.map_const', List.sum_replicate, smul_eq_mul, sum_const,
      card_range, mul_one] using h
  have hlen : ts.length = (9*n+3)*es.length := by
    unfold cut q at ht
    nlinarith
  have hc (p : Triple → ℕ) (hp : p = Prod.fst ∨ p = (fun t => t.2.1) ∨ p = (fun t => t.2.2))
      (i : ℕ) : (ts.filter (fun t => decide (p t = i))).length + (if i < cut then 1 else 0) =
        3 * (if i < q then 1 else 0) := by
    let f (x : ℕ) := if x = i then 1 else 0
    have count (l : List Triple) : (l.filter (fun t => decide (p t = i))).length =
        (l.map (fun t => f (p t))).sum := by
      induction l with
      | nil => rfl
      | cons t l ih =>
        rw [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases h : p t = i <;> simp [h, f, ih, add_comm]
    have hF (k : ℕ) : (∑ j ∈ range k, f j) = if i < k then 1 else 0 := by
      simp only [f, sum_ite_eq', mem_range]
    rw [count, ← hF cut, ← hF q]
    rcases hp with rfl | rfl | rfl
    · simpa only [gt, add_zero] using balance f (fun _ => 0) (fun _ => 0) n es hn he
    · simpa only [gt, add_zero, zero_add] using balance (fun _ => 0) f (fun _ => 0) n es hn he
    · simpa only [gt, add_zero, zero_add] using balance (fun _ => 0) (fun _ => 0) f n es hn he
  have good (p : Triple → ℕ) (hp : p = Prod.fst ∨ p = (fun t => t.2.1) ∨ p = (fun t => t.2.2)) :
      (∀ t ∈ ts, p t < q) ∧ ∀ i < q,
        (ts.filter (fun t => decide (p t = i))).length = if i < cut then 2 else 3 := by
    constructor
    · intro t h
      have hmem : t ∈ ts.filter (fun r => decide (p r = p t)) := List.mem_filter.mpr ⟨h, by simp⟩
      have hpos := List.length_pos_of_mem hmem
      have := hc p hp (p t)
      split_ifs at this <;> omega
    · intro i hi
      have := hc p hp i
      split_ifs at * <;> omega
  have x := good Prod.fst (.inl rfl)
  have y := good (fun t => t.2.1) (.inr (.inl rfl))
  have z := good (fun t => t.2.2) (.inr (.inr rfl))
  have bounds : ∀ t ∈ ts, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q :=
    fun t ht => ⟨x.1 _ ht, y.1 _ ht, z.1 _ ht⟩
  have hw := fourBinItems_length_and_pos q cut ts hq hcut (by omega)
  have hs := fourBinItems_sum q cut ts hq hcut (by omega) bounds x.2 y.2 z.2
  have h₁ := threeDM_iff_exactFourBin q cut ts hq bounds x.2 y.2 z.2
  have h₂ := colorable_iff_threeDM n es hn hm he
  rw [hlen] at hw hs h₁
  exact ⟨⟨by dsimp only; nlinarith, hw.1, hs⟩, h₂.trans h₁⟩

end Pieces

def ofGraph (n : ℕ) (es : List (ℕ × ℕ)) : Data :=
  ⟨(9 * n + 3) * es.length, binTarget ((4 * n + 1) * es.length), colorItems n es⟩

def input (s : List Bool) : Data :=
  let g := (decodeE (reduceCol s)).getD (0, [])
  ofGraph g.1 g.2

theorem input_spec (s : List Bool) : Valid (input s) ∧
    (Cslib.CookLevin.satDec s = true ↔
      ExactFourBin (input s).p (input s).target (input s).items) := by
  have onGraph (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n) (hm : 1 ≤ es.length)
      (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
      Valid (ofGraph n es) ∧ (col3Dec (encodeE n es) = true ↔
        ExactFourBin (ofGraph n es).p (ofGraph n es).target (ofGraph n es).items) := by
    have h := Pieces.graph_spec n es hn hm he
    have bounds : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(he e h).1, (he e h).2.1⟩
    rw [col3Dec_encodeE_eq_true, and_iff_right bounds]
    exact h
  rw [satDec_eq_col3Dec_reduceCol]
  unfold input reduceCol
  split
  · rename_i φ _
    simp only [toCol, decodeE_encodeE, Option.getD_some]
    have h := colGood_colSt φ
    apply onGraph _ _ h.three_le
    · rw [List.length_reverse]
      exact List.length_pos_of_mem h.palette.1
    · simpa only [List.mem_reverse] using h.em_lt
  · simp only [noCol, decodeE_encodeE, Option.getD_some]
    exact onGraph _ _ (by decide) (by decide) (by decide)

end MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips
