/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.AchromaticNumberDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.Polynomial.Eval.Defs
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to ACHROMATIC NUMBER

Take Karp's SAT-to-CLIQUE reduction. For a graph on `n` vertices and target `k ≤ n`,
form the disjoint union of two graphs:

* a split graph with a clique of size `n - k` joined to an independent set of size `k`;
* the input graph joined to a clique of `n + 1` new vertices.

The target is `2 * n + 1`, the order of the second graph. At least one color is absent
from the split graph. Completeness forces every color to occur in the second graph, hence
exactly once there. At least `k` original vertices have colors absent from the split clique.
They form a clique, since no edge of the split graph can witness a pair of their colors.
Conversely, color the second graph injectively and reuse the original vertices' colors on
the split graph, putting the colors of a `k`-clique on its independent set.

For `k > n`, including the no-instance produced on malformed SAT input, return the empty
bit string. Otherwise the three new blocks of rows precede the original adjacency bits.
The edge-list encoder for DENSEST-K-SUBGRAPH converts this matrix to the required format
once we drop its last field.
-/

namespace MetaMathlibExt.Complexity.NPComplete.AchromaticNumber

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyIte length_bitEncode_bits)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open Cslib.Complexity.DensestKSubgraph.Internal CliqueCorrect CliqueReduction

/-! ### The two graphs and their coloring -/

-- Vertices in increasing order: split clique, independent set, new clique, input graph.
private def edgeBit (n k : ℕ) (bs : Bits) (e : ℕ × ℕ) : Bool :=
  if e.1 < n then decide (e.1 < n - k ∧ e.2 < n)
  else if e.1 < 2 * n + 1 then true
  else adjBits n bs (e.1 - (2 * n + 1)) (e.2 - (2 * n + 1))

private def gadget (n k : ℕ) (bs : Bits) : AchromaticNumberInstance :=
  (3 * n + 1, (pairs (3 * n + 1)).filter (edgeBit n k bs), 2 * n + 1)

private theorem mem_gadget {n k u v : ℕ} {bs : Bits} :
    (u, v) ∈ (gadget n k bs).2.1 ↔ u < v ∧ v < 3 * n + 1 ∧
      ((u < n - k ∧ v < n) ∨ (n ≤ u ∧ u < 2 * n + 1) ∨
        (2 * n + 1 ≤ u ∧ adjBits n bs (u - (2 * n + 1)) (v - (2 * n + 1)) = true)) := by
  simp only [gadget, List.mem_filter, mem_pairs, edgeBit]
  split_ifs <;> grind

private theorem gadget_wf (n k : ℕ) (bs : Bits) : WellFormed (gadget n k bs) := by
  refine ⟨(pairs_nodup _).filter _, ?_⟩
  rintro ⟨u, v⟩ he
  obtain ⟨hlt, hv, -⟩ := mem_gadget.mp he
  exact ⟨hlt.trans hv, hv, hlt.ne, fun h => hlt.not_gt (mem_gadget.mp h).1⟩

-- A permutation of the input vertices placing the chosen clique last.
private theorem cliqueLast {n k : ℕ} {s : Finset (Fin n)} (hs : s.card = k) :
    ∃ p : Equiv.Perm (Fin n), ∀ i : Fin n, n - k ≤ i.val → p i ∈ s := by
  have hk : k ≤ n := by simpa [hs] using Finset.card_le_univ s
  let f : Fin k → Fin n := fun i => ⟨n - k + i.val, by omega⟩
  let e := (Finset.equivFinOfCardEq hs).symm
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair f (fun i => (e i).val)
    (fun i j h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
    (Subtype.val_injective.comp e.injective)
  refine ⟨p, fun i hi => ?_⟩
  let j : Fin k := ⟨i.val - (n - k), by omega⟩
  have h : f j = i := Fin.ext (Nat.add_sub_of_le hi)
  rw [← h, hp]
  exact (e j).property

private theorem color_of_clique {n k : ℕ} {bs : Bits} {s : Finset (Fin n)}
    (hs : (toGraph n bs).IsNClique k s) : AchromaticNumberFeasible (gadget n k bs) := by
  obtain ⟨p, hp⟩ := cliqueLast hs.card_eq
  let c (v : ℕ) := if h : v < n then n + 1 + (p ⟨v, h⟩).val else v - n
  let l := (List.range (3 * n + 1)).map c
  have hmain (v : ℕ) (hv : n ≤ v) (hv' : v < 3 * n + 1) : l.getD v 0 = v - n := by
    rw [List.getD_eq_getElem _ _ (by simpa [l] using hv')]
    simp [l, c, Nat.not_lt.mpr hv]
  have hsplit (i : Fin n) : l.getD i.val 0 = n + 1 + (p i).val := by
    rw [List.getD_eq_getElem _ _ (by simp only [l, List.length_map, List.length_range]; omega)]
    simp [l, c, i.isLt]
  have cover (a b : ℕ) (ha : a < b) (hb : b < 2 * n + 1) :
      ∃ e ∈ (gadget n k bs).2.1, (l.getD e.1 0 = a ∧ l.getD e.2 0 = b) ∨
        (l.getD e.1 0 = b ∧ l.getD e.2 0 = a) := by
    by_cases h : a < n + 1
    · refine ⟨(n + a, n + b), mem_gadget.mpr ⟨by omega, by omega, Or.inr (Or.inl
        ⟨by omega, by omega⟩)⟩, Or.inl ?_⟩
      dsimp only
      rw [hmain _ (by omega) (by omega), hmain _ (by omega) (by omega)]
      omega
    obtain ⟨i, hi⟩ := p.surjective ⟨a - (n + 1), by omega⟩
    obtain ⟨j, hj⟩ := p.surjective ⟨b - (n + 1), by omega⟩
    have hia : (p i).val = a - (n + 1) := congrArg Fin.val hi
    have hjb : (p j).val = b - (n + 1) := congrArg Fin.val hj
    have hij : p i ≠ p j := fun e => by have := congrArg Fin.val e; omega
    have hne := Fin.val_ne_of_ne (show i ≠ j from fun e => hij (congrArg p e))
    by_cases hcl : n - k ≤ i.val ∧ n - k ≤ j.val
    · have hadj := (hs.isClique (hp i hcl.1) (hp j hcl.2) hij).2
      refine ⟨(n + a, n + b), mem_gadget.mpr ⟨by omega, by omega, Or.inr (Or.inr
        ⟨by omega, ?_⟩)⟩, Or.inl ?_⟩
      · rwa [show n + a - (2 * n + 1) = (p i).val by omega,
          show n + b - (2 * n + 1) = (p j).val by omega]
      · dsimp only
        rw [hmain _ (by omega) (by omega), hmain _ (by omega) (by omega)]
        omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨(i.val, j.val), mem_gadget.mpr ⟨hlt, by omega, Or.inl ⟨by omega, j.isLt⟩⟩,
        Or.inl ?_⟩
      dsimp only
      rw [hsplit, hsplit]
      omega
    · refine ⟨(j.val, i.val), mem_gadget.mpr ⟨hgt, by omega, Or.inl ⟨by omega, i.isLt⟩⟩,
        Or.inr ?_⟩
      dsimp only
      rw [hsplit, hsplit]
      omega
  refine ⟨2 * n + 1, le_rfl, l, by simp [gadget, l], ?_, ?_, ?_, ?_⟩
  · intro v hv
    change v < 3 * n + 1 at hv
    by_cases h : v < n
    · rw [hsplit ⟨v, h⟩]; omega
    · rw [hmain v (by omega) hv]; omega
  · intro a ha
    exact ⟨n + a, show n + a < 3 * n + 1 by omega, by rw [hmain _ (by omega) (by omega)]; omega⟩
  · rintro ⟨u, v⟩ he
    dsimp only
    obtain ⟨huv, hv, he⟩ := mem_gadget.mp he
    rcases he with ⟨_, hvn⟩ | h
    · rw [hsplit ⟨u, huv.trans hvn⟩, hsplit ⟨v, hvn⟩]
      exact fun e => huv.ne (congrArg Fin.val (p.injective (Fin.ext (Nat.add_left_cancel e))))
    · rw [hmain _ (by omega) (by omega), hmain _ (by omega) hv]; omega
  · intro a ha b hb hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact cover a b h hb
    · obtain ⟨e, he, hcol⟩ := cover b a h ha
      exact ⟨e, he, hcol.symm⟩

private theorem clique_of_color {n k : ℕ} {bs : Bits} (hk : k ≤ n)
    (h : AchromaticNumberFeasible (gadget n k bs)) : ∃ s, (toGraph n bs).IsNClique k s := by
  obtain ⟨q, hq, l, -, hrange, hused, -, hpair⟩ := h
  change ∀ v < 3 * n + 1, l.getD v 0 < q at hrange
  change 2 * n + 1 ≤ q at hq
  change ∀ a < q, ∃ v < 3 * n + 1, l.getD v 0 = a at hused
  let c (v : ℕ) := l.getD v 0
  have pair (a b : ℕ) (ha : a < q) (hb : b < q) (hne : a ≠ b) :
      ∃ u v, c u = a ∧ c v = b ∧
        ((u, v) ∈ (gadget n k bs).2.1 ∨ (v, u) ∈ (gadget n k bs).2.1) := by
    obtain ⟨⟨u, v⟩, he, hcol | hcol⟩ := hpair a ha b hb hne
    · exact ⟨u, v, hcol.1, hcol.2, Or.inl he⟩
    · exact ⟨v, u, hcol.2, hcol.1, Or.inr he⟩
  -- A color absent from the split graph sees every other color in the second component.
  let main := Finset.Ico n (3 * n + 1)
  have hm : main.card = 2 * n + 1 := by rw [Nat.card_Ico]; omega
  have hsmall : ((Finset.range n).image c).card < (Finset.range q).card := by
    apply lt_of_le_of_lt Finset.card_image_le
    simp only [Finset.card_range]; omega
  obtain ⟨a, ha, hmiss⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  have outside (v : ℕ) (hv : c v = a) : n ≤ v :=
    le_of_not_gt fun hlt => hmiss (Finset.mem_image.mpr ⟨v, Finset.mem_range.mpr hlt, hv⟩)
  have hall : Finset.range q ⊆ main.image c := by
    intro b hb
    by_cases hab : a = b
    · subst b
      obtain ⟨v, hv, hv'⟩ := hused a (Finset.mem_range.mp ha)
      exact Finset.mem_image.mpr ⟨v, Finset.mem_Ico.mpr ⟨outside v hv', hv⟩, hv'⟩
    obtain ⟨u, v, hu, hv, he⟩ := pair a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
    have := outside u hu
    rw [mem_gadget, mem_gadget] at he
    exact Finset.mem_image.mpr ⟨v, Finset.mem_Ico.mpr (by omega), hv⟩
  have hinj : Set.InjOn c ↑main := by
    apply Finset.card_image_iff.mp
    have hle := Finset.card_le_card hall
    rw [Finset.card_range] at hle
    exact le_antisymm Finset.card_image_le (by omega)
  -- At most n - k original vertices can have colors from the split clique.
  let orig (i : Fin n) := 2 * n + 1 + i.val
  have horig (i : Fin n) : orig i ∈ main := Finset.mem_Ico.mpr (by unfold orig; omega)
  let bad := (Finset.range (n - k)).image c
  let hits (i : Fin n) := c (orig i) ∈ bad
  have hcount : (Finset.univ.filter hits).card ≤ n - k := by
    have hle : (Finset.univ.filter hits).card ≤ bad.card := by
      refine Finset.card_le_card_of_injOn (fun i => c (orig i))
        (fun i hi => (Finset.mem_filter.mp hi).2) ?_
      intro i _ j _ he
      exact Fin.ext (Nat.add_left_cancel (hinj (horig i) (horig j) he))
    exact hle.trans (Finset.card_image_le.trans (Finset.card_range _).le)
  have hlarge : k ≤ (Finset.univ.filter fun i => ¬hits i).card := by
    have he := Finset.card_filter_add_card_filter_not (s := Finset.univ) hits
    rw [Finset.card_univ, Fintype.card_fin] at he
    omega
  obtain ⟨s, hsub, hs⟩ := Finset.exists_subset_card_eq hlarge
  refine ⟨s, ⟨?_, hs⟩⟩
  intro i hi j hj hij
  have havoid (x : Fin n) (hx : x ∈ s) (v : ℕ) (hv : c v = c (orig x)) : n - k ≤ v := by
    refine le_of_not_gt fun hlt => (Finset.mem_filter.mp (hsub hx)).2 ?_
    exact Finset.mem_image.mpr ⟨v, Finset.mem_range.mpr hlt, hv⟩
  have hlt (x : Fin n) : c (orig x) < q := hrange _ (Finset.mem_Ico.mp (horig x)).2
  have hne : c (orig i) ≠ c (orig j) := fun he =>
    hij (Fin.ext (Nat.add_left_cancel (hinj (horig i) (horig j) he)))
  obtain ⟨u, v, hu, hv, he⟩ := pair _ _ (hlt i) (hlt j) hne
  have hu' := havoid i hi u hu
  have hv' := havoid j hj v hv
  have bounds : u ∈ main ∧ v ∈ main := by
    rw [mem_gadget, mem_gadget] at he
    simp only [main, Finset.mem_Ico]; omega
  rw [hinj bounds.1 (horig i) hu, hinj bounds.2 (horig j) hv] at he
  refine ⟨hij, ?_⟩
  simp only [mem_gadget, orig, Nat.add_sub_cancel_left] at he
  rw [adjBits_comm n bs j.val i.val] at he
  by_contra hbad
  simp only [hbad, and_false, or_false] at he
  omega

/-! ### Writing the adjacency matrix in Karp's order -/

-- Each row starts with `a` absent edges. The remaining entries are constant and
-- their number decreases by one per row, ending at `b`.
private def rows (z : Bool) (a b : ℕ) : ℕ → Bits
  | 0 => []
  | r + 1 => List.replicate a false ++ List.replicate (b + r) z ++ rows z a b r

private theorem map_rows (z : Bool) (a b r N : ℕ) (f : ℕ × ℕ → Bool) (hN : N = r + b + a)
    (hf : ∀ u v, u < r → u < v → v < N → f (u, v) = if v < r + b then z else false) :
    (pairs N).map f = rows z a b r ++ (pairs (b + a)).map fun p => f (r + p.1, r + p.2) := by
  induction r generalizing N f with
  | zero => simp [hN, rows]
  | succ r ih =>
    let g (p : ℕ × ℕ) := f (p.1 + 1, p.2 + 1)
    have hi := ih (b + r + a) g (by omega) (by
      intro u v hu huv hv
      dsimp [g]
      rw [hf _ _ (by omega) (by omega) (by omega)]
      split_ifs <;> first | rfl | omega)
    have hrow : ((List.range (b + r + a)).reverse.map fun j => f (0, j + 1)) =
        List.replicate a false ++ List.replicate (b + r) z := by
      rw [List.range_add, List.reverse_append, List.map_append, ← List.map_reverse, List.map_map]
      congr 1
      · apply (List.map_eq_replicate_iff (l := (List.range a).reverse)
          (f := fun j => f (0, b + r + j + 1)) (b := false)).mpr _ |>.trans
        · simp
        · intro j hj
          simp at hj
          rw [hf _ _ (by omega) (by omega) (by omega), ite_eq_right (by omega)]
      · apply (List.map_eq_replicate_iff (l := (List.range (b + r)).reverse)
          (f := fun j => f (0, j + 1)) (b := z)).mpr _ |>.trans
        · simp
        · intro j hj
          simp at hj
          rw [hf _ _ (by omega) (by omega) (by omega), ite_eq_left (by omega)]
    rw [show N = b + r + a + 1 by omega, KGVerify.pairs_succ, List.map_append,
      List.map_map, List.map_map]
    change ((List.range (b + r + a)).reverse.map fun j => f (0, j + 1)) ++
      (pairs (b + r + a)).map g = _
    rw [hrow, hi, rows, List.append_assoc, List.append_assoc, List.append_assoc]
    simp only [g, Nat.succ_add, Nat.add_one]

private def matrix (n k : ℕ) (bs : Bits) : Bits :=
  rows true (2 * n + 1) k (n - k) ++ rows false (2 * n + 1) 0 k ++
    rows true 0 n (n + 1) ++ bs

private theorem matrix_eq (n k : ℕ) (bs : Bits) (hk : k ≤ n) (hb : bs.length = (pairs n).length) :
    matrix n k bs = (pairs (3 * n + 1)).map (edgeBit n k bs) := by
  have hr : (pairs n).map (fun p => adjBits n bs p.1 p.2) = bs := by
    apply List.ext_getElem (by simp [hb])
    intro i hi hi'
    rw [List.getElem_map]
    have hm := List.getElem_mem (l := pairs n) (n := i) (by omega)
    have hp := mem_pairs.mp (show ((pairs n)[i].1, (pairs n)[i].2) ∈ pairs n from hm)
    rw [adjBits_eq_getElem hb hp.1 hp.2]
    simp only [Prod.mk.eta, (pairs_nodup n).idxOf_getElem]
  unfold matrix
  rw [map_rows true (2 * n + 1) k (n - k) _ _ (by omega) (by
    intro u v hu huv hv
    simp only [edgeBit, ite_eq_left (show u < n by omega)]
    split <;> grind)]
  rw [map_rows false (2 * n + 1) 0 k _ _ (by omega) (by
    intro u v hu huv hv
    simp only [edgeBit, ite_eq_left (show n - k + u < n by omega), ite_self,
      decide_eq_false_iff_not]
    omega)]
  rw [map_rows true 0 n (n + 1) _ _ (by omega) (by
    intro u v hu huv hv
    simp only [edgeBit]; split_ifs <;> first | rfl | omega)]
  simp only [Nat.add_zero, List.append_assoc]
  congr 1; congr 1; congr 1
  refine hr.symm.trans ?_
  apply List.map_congr_left
  intro p _
  simp only [edgeBit, ite_eq_right (show ¬ n - k + (k + (n + 1 + p.1)) < n by omega),
    ite_eq_right (show ¬ n - k + (k + (n + 1 + p.1)) < 2 * n + 1 by omega)]
  congr 1 <;> omega

/-! ### Polynomial time for the matrix construction -/

-- Unary counters, with a zero separating each one from the rest of the string.
private def put (n : ℕ) (x : Bits) := List.replicate n true ++ false :: x

private def runLen (x : Bits) : ℕ :=
  (scan (fun q b => (q && b, if q && b then [true] else [])) (fun _ => []) true x).length

private def rest : Bits → Bits :=
  scan (fun q b => (q && b, if q then [] else [b])) (fun _ => []) true

@[simp] private theorem runLen_put (n : ℕ) (x : Bits) : runLen (put n x) = n := by
  induction n with
  | zero =>
    have h : scan (fun q b => (q && b, if q && b then [true] else [])) (fun _ => []) false x =
        [] := by induction x <;> simp_all [scan]
    simpa [put, runLen, scan] using h
  | succ n ih => simpa [put, runLen, List.replicate_succ, scan] using ih

@[simp] private theorem rest_put (n : ℕ) (x : Bits) : rest (put n x) = x := by
  induction n with
  | zero =>
    have h : scan (fun q b => (q && b, if q then [] else [b])) (fun _ => []) false x = x := by
      induction x <;> simp_all [scan]
    simp [put, rest, scan, h]
  | succ n ih => simpa [put, rest, List.replicate_succ, scan] using ih

private def UnaryTime (f : Bits → ℕ) := IsPolyTime fun x => List.replicate (f x) true

private theorem polyRest : IsPolyTime rest := polyScan _ _ _

private theorem polyFill (z : Bool) : IsPolyTime (fun x : Bits => List.replicate x.length z) := by
  convert polyScan (fun (_ : Unit) (_ : Bool) => ((), [z])) (fun _ => []) () using 1
  funext x
  induction x <;> simp_all [scan, List.replicate_succ]

private theorem unaryPrefix : UnaryTime runLen :=
  (polyScan (fun q b => (q && b, if q && b then [true] else [])) (fun _ => []) true).comp
    (polyFill true)

private theorem UnaryTime.comp {f : Bits → ℕ} {g : Bits → Bits} (hf : UnaryTime f)
    (hg : IsPolyTime g) : UnaryTime (fun x => f (g x)) := hg.comp hf

private theorem UnaryTime.add {f g : Bits → ℕ} (hf : UnaryTime f) (hg : UnaryTime g) :
    UnaryTime (fun x => f x + g x) := by
  simp only [UnaryTime, List.replicate_add]
  exact polyAppend hf hg

private theorem UnaryTime.const (n : ℕ) : UnaryTime fun _ => n := polyConst _

private theorem UnaryTime.put {f : Bits → ℕ} {g : Bits → Bits} (hf : UnaryTime f)
    (hg : IsPolyTime g) : IsPolyTime (fun x => put (f x) (g x)) :=
  polyAppend hf (polyAppend (polyConst [false]) hg)

private theorem UnaryTime.le {f g : Bits → ℕ} (hf : UnaryTime f) (hg : UnaryTime g) :
    IsPolyTime (fun x => decide (f x ≤ g x)) := by
  simpa [Function.comp_def] using (polyPair hg hf).comp polyLengthLe

-- Karp's independent-set to vertex-cover map subtracts the first unary field from the second.
private theorem UnaryTime.sub {f g : Bits → ℕ} (hf : UnaryTime f) (hg : UnaryTime g) :
    UnaryTime (fun x => f x - g x) := by
  have hkg : IsPolyTime (fun x => encodeKG (g x) (f x) []) := hg.put (hf.put (polyConst []))
  have hp := unaryPrefix.comp (hkg.comp isPolyTime_isToVc)
  unfold UnaryTime at hp ⊢
  convert polyIte (hg.le hf) hp (polyConst []) using 1
  funext x
  simp only [Function.comp_apply, isToVc, decodeKG_encodeKG, decide_eq_true_eq]
  split_ifs with h
  · rw [show encodeKG (f x - g x) (f x) [] = AchromaticNumber.put (f x - g x)
        (AchromaticNumber.put (f x) []) from rfl, runLen_put]
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge h)]

private theorem UnaryTime.fill {f : Bits → ℕ} (hf : UnaryTime f) (z : Bool) :
    IsPolyTime (fun x => List.replicate (f x) z) := by
  unfold UnaryTime at hf
  simpa [Function.comp_def] using hf.comp (polyFill z)

-- Reserve padding for the output so that a pass does not lengthen its input, even
-- on arbitrary strings. Each pass trades padding for one row and decrements `r`.
private def state (r a b pad : ℕ) (out : Bits) := put r (put a (put b (put pad out)))

private def nextRow (z : Bool) (x : Bits) : Bits :=
  let r := runLen x - 1
  let a := runLen (rest x)
  let b := runLen (rest (rest x))
  let y := rest (rest (rest x))
  state r a b (runLen y - (a + (b + r)))
    (rest y ++ (List.replicate a false ++ List.replicate (b + r) z))

private def rowStep (z : Bool) (x : Bits) : Bits :=
  if runLen x ≤ 0 then x else if (nextRow z x).length ≤ x.length then nextRow z x else x

private theorem polyRowStep (z : Bool) : IsPolyTime (rowStep z) := by
  have hid : IsPolyTime (fun x : Bits => x) := polyDecode polyEncode
  have hr := unaryPrefix.sub (.const 1)
  have ha := unaryPrefix.comp polyRest
  have hb := unaryPrefix.comp (polyRest.comp polyRest)
  have hy := (polyRest.comp polyRest).comp polyRest
  have hn : IsPolyTime (nextRow z) := hr.put (ha.put (hb.put
    (((unaryPrefix.comp hy).sub (ha.add (hb.add hr))).put
      (polyAppend (hy.comp polyRest) (polyAppend (ha.fill false) ((hb.add hr).fill z))))))
  have hle := (polyPair hid hn).comp polyLengthLe
  unfold rowStep
  simpa only [Function.comp_def, decide_eq_true_eq] using
    polyIte (unaryPrefix.le (.const 0)) hid (polyIte hle hn hid)

private theorem rowStep_run (z : Bool) (a b r pad t : ℕ) (out : Bits)
    (ht : r ≤ t) (hp : r * (a + b + r) ≤ pad) :
    rest^[4] ((rowStep z)^[t] (state r a b pad out)) = out ++ rows z a b r := by
  induction r generalizing pad t out with
  | zero =>
    have he : rowStep z (state 0 a b pad out) = state 0 a b pad out := by
      simp [rowStep, state]
    rw [Function.iterate_fixed he]
    simp [Function.iterate_succ_apply, state, rows]
  | succ r ih =>
    obtain _ | t := t
    · omega
    let row := List.replicate a false ++ List.replicate (b + r) z
    have hpad : r * (a + b + r) + (a + (b + r)) ≤ pad := by
      rw [Nat.succ_mul, ← Nat.add_assoc (a + b) r 1, Nat.mul_succ] at hp
      omega
    have hn : nextRow z (state (r + 1) a b pad out) =
        state r a b (pad - (a + (b + r))) (out ++ row) := by
      simp [nextRow, state, row]
    have hle : (nextRow z (state (r + 1) a b pad out)).length ≤
        (state (r + 1) a b pad out).length := by
      rw [hn]
      simp only [state, put, row, List.length_append, List.length_cons, List.length_replicate]
      omega
    have hs : rowStep z (state (r + 1) a b pad out) =
        state r a b (pad - (a + (b + r))) (out ++ row) := by
      rw [rowStep, ite_eq_right (by simp [state]), ite_eq_left hle, hn]
    rw [Function.iterate_succ_apply (rowStep z), hs, ih _ _ _ (by omega) (by omega), rows,
      List.append_assoc]

private theorem polyRows (z : Bool) {a b r : Bits → ℕ}
    (ha : UnaryTime a) (hb : UnaryTime b) (hr : UnaryTime r) :
    IsPolyTime fun x => rows z (a x) (b x) (r x) := by
  let pad (x : Bits) := (a x + b x + r x) ^ 2
  have hp : UnaryTime pad := by
    have hl := (ha.add hb).add hr
    unfold UnaryTime at hl ⊢
    convert (hl.comp (polySize (Polynomial.X ^ 2))).comp (polyFill true) using 1
    funext x
    simp only [Function.comp_apply, List.length_replicate, pad]
    exact congrArg (fun n => List.replicate n true) (show
      Polynomial.eval (a x + b x + r x) (Polynomial.X ^ 2) = (a x + b x + r x) ^ 2 by
        rw [Polynomial.eval_pow, Polynomial.eval_X]).symm
  let init (x : Bits) := state (r x) (a x) (b x) (pad x) []
  have hi : IsPolyTime init := hr.put (ha.put (hb.put (hp.put (polyConst []))))
  have hit := (polyRowStep z).iterate 0 (fun x => by
    rw [length_bitEncode_bits, length_bitEncode_bits, rowStep]
    split_ifs <;> omega)
  have hex : IsPolyTime (rest^[4]) := ((polyRest.comp polyRest).comp polyRest).comp polyRest
  convert (hi.comp hit).comp hex using 1
  funext x
  simp only [Function.comp_apply, length_bitEncode_bits]
  symm
  apply (rowStep_run z (a x) (b x) (r x) (pad x) _ [] ?_ ?_).trans (List.nil_append _)
  · simp only [init, state, put, List.length_append, List.length_cons, List.length_replicate]
    omega
  · unfold pad
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)

/-! ### Reuse the CLIQUE-to-DENSEST-K-SUBGRAPH edge-list encoder -/

-- Forget the last field (number of required edges) in a four-field instance.
private def dropLast (x : Bits) : Bits :=
  let first := field true false
  let tail := field false true
  delimit (first x) ++ (delimit (first (tail x)) ++ first (tail (tail x)))

private theorem polyDropLast : IsPolyTime dropLast := by
  have h := polyField true false
  have t := polyField false true
  exact polyAppend (h.comp polyDelimit) (polyAppend ((t.comp h).comp polyDelimit)
    ((t.comp t).comp h))

private theorem dropLast_encode (n : ℕ) (es : List (ℕ × ℕ)) (q m : ℕ) :
    dropLast (bitEncode (n, es, q, m)) = bitEncode (n, es, q) := by
  change dropLast (delimit (bitEncode n) ++ (delimit (bitEncode es) ++
    (delimit (bitEncode q) ++ bitEncode m))) =
      delimit (bitEncode n) ++ (delimit (bitEncode es) ++ bitEncode q)
  simp only [dropLast, field_delimit, Bool.false_eq_true, ↓reduceIte, List.append_nil,
    List.nil_append]

private theorem marked_map (es : List (ℕ × ℕ)) (f : ℕ × ℕ → Bool) :
    markedEdges es (es.map f) = es.filter f := by
  induction es with
  | nil => rfl
  | cons e es ih => cases h : f e <;> simp [markedEdges, h, ← ih]

private def convertKG (x : Bits) : Bits :=
  let k := runLen x
  let n := runLen (rest x)
  if k ≤ n then dropLast (cliqueToDensest
    (encodeKG (2 * n + 1) (3 * n + 1) (matrix n k (rest (rest x)))))
  else []

private theorem polyConvertKG : IsPolyTime convertKG := by
  have hk := unaryPrefix
  have hn := unaryPrefix.comp polyRest
  have hq : UnaryTime (fun x => 2 * runLen (rest x) + 1) := by
    simpa only [two_mul] using (hn.add hn).add (.const 1)
  have hN : UnaryTime (fun x => 3 * runLen (rest x) + 1) := by
    simpa only [show (3 : ℕ) = 2 + 1 from rfl, Nat.succ_mul, two_mul] using
      ((hn.add hn).add hn).add (.const 1)
  have hm := polyAppend (polyAppend (polyAppend (polyRows true hq hk (hn.sub hk))
    (polyRows false hq (.const 0) hk)) (polyRows true (.const 0) hn (hn.add (.const 1))))
      (polyRest.comp polyRest)
  have h := ((hq.put (hN.put hm)).comp isPolyTime_cliqueToDensest).comp polyDropLast
  unfold convertKG matrix encodeKG
  simpa only [decide_eq_true_eq, Function.comp_def, put, List.singleton_append] using
    polyIte (hk.le hn) h (polyConst [])

private theorem convertKG_correct (k n : ℕ) (bs : Bits) (hb : bs.length = (pairs n).length) :
    cliqueDec (encodeKG k n bs) = achromaticNumberDec (convertKG (encodeKG k n bs)) := by
  have hx : encodeKG k n bs = put k (put n bs) := rfl
  have hmap : convertKG (encodeKG k n bs) =
      if k ≤ n then bitEncode (gadget n k bs) else [] := by
    rw [convertKG, hx]
    simp only [runLen_put, rest_put]
    split_ifs with hk
    · rw [matrix_eq n k bs hk hb, cliqueToDensest, decodeKG_encodeKG]
      simp only [List.length_map, ↓reduceIte, edgesOfBits, marked_map, dropLast_encode]
      rfl
    · rfl
  rw [hmap, Bool.eq_iff_iff, cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hb]
  split_ifs with hk
  · simp only [achromaticNumberDec, bitDecode_bitEncode, decide_eq_true_eq,
      and_iff_right (gadget_wf n k bs)]
    exact ⟨fun ⟨_, hs⟩ => color_of_clique hs, clique_of_color hk⟩
  · have hno : achromaticNumberDec [] = false := rfl
    rw [hno, Bool.false_eq_true, iff_false]
    rintro ⟨s, hs⟩
    exact hk (by simpa [hs.card_eq] using Finset.card_le_univ s)

/-- **SAT reduces to ACHROMATIC NUMBER.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), ACHROMATIC NUMBER; M. Farber et al., "The achromatic number of graphs"
(1986). -/
public theorem satDec_polyManyOneRed_achromaticNumber :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec achromaticNumberDec := by
  refine ⟨convertKG ∘ reduceClique, isPolyTime_reduceClique.comp polyConvertKG, fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique, Function.comp_apply, reduceClique]
  cases Cslib.CookLevin.decodeCNF x with
  | none => exact convertKG_correct 1 0 [] rfl
  | some φ => exact convertKG_correct _ _ _ (by simp [cliqueBits])

end MetaMathlibExt.Complexity.NPComplete.AchromaticNumber
