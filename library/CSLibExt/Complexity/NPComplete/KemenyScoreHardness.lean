/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.KeyTheorems.PHCollapse
public import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
public import CSLibExt.Complexity.NPComplete.KemenyScoreDefs
public import CSLibExt.Computability.Complexity.Karp.Color
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryFrame
import CSLibExt.Algorithms.Lean.Graph.Kosaraju
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Ring

/-!
# SAT reduces to KEMENY SCORE

The reduction is for the canonical encoding of elections with an unrestricted number of voters.
The application of `Host.isPolyTime_reduction` in `Emits.binary` follows the emitter setup in
`CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum`, here using `UnaryNat.run_raw`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.KemenyScore

open Cslib.Algorithms.Lean.Online.ListUpdate
open Cslib.Algorithms.Lean.StronglyConnectedComponents.KosarajuInternal (idxOf_reverse_add)
open Cslib.Complexity.Karp
open BitstringEncoding

/-- An ordered pair of natural numbers representing the endpoints of an arc. -/
public abbrev Arc := ℕ × ℕ

-- The two extra names make the baseline (the number of unordered pairs minus one)
-- a polynomial with nonnegative coefficients, even for the empty graph.
/-- The number of candidates for a graph with `n` vertices: six for each vertex and two more. -/
public abbrev size (n : ℕ) := 6 * n + 2

/-- One less than the number of unordered pairs of distinct candidates below `size n`. -/
@[expose] public def base (n : ℕ) := 18 * n * n + 9 * n

/-- The cost of an arc in the ranking `π`: 0 if its source comes before its target, else 1. -/
@[expose] public def bad (π : List ℕ) (e : Arc) : ℕ := if π.idxOf e.1 < π.idxOf e.2 then 0 else 1

/-- The total cost of a list of arcs in the ranking `π`, counted with multiplicity. -/
@[expose] public def cost (π : List ℕ) (es : List Arc) := (es.map (bad π)).sum

/-! ### A pair of ballots for one comparison -/

-- In a ballot and its reverse every unordered pair disagrees with the ranking exactly once.
/-- For rankings `π` and `l` of the candidates below `size n`, the numbers of inversions of `l` and
of its reverse with respect to `π` add up to `base n + 1`. -/
public theorem opposite {n : ℕ} {π l : List ℕ} (hp : π.Perm (List.range (size n)))
    (hl : l.Perm (List.range (size n))) : inv l π + inv l.reverse π = base n + 1 := by
  let s := l.toFinset
  let t := (s ×ˢ s).filter fun e : Arc => π.idxOf e.2 < π.idxOf e.1
  have hnd := hl.nodup_iff.mpr List.nodup_range
  have hsum : inv l π + inv l.reverse π = t.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := t) (fun e => l.idxOf e.1 < l.idxOf e.2)]
    congr 1
    · simp only [inv, invSet, t, s, Finset.filter_filter, and_comm]
    · unfold inv invSet
      rw [List.toFinset_reverse]
      apply congrArg Finset.card
      ext ⟨x, y⟩
      simp only [t, s, Finset.mem_filter, Finset.mem_product, List.mem_toFinset]
      by_cases hx : x ∈ l <;> by_cases hy : y ∈ l <;> simp only [hx, hy, true_and,
        false_and, and_false]
      have := idxOf_reverse_add hnd hx
      have := idxOf_reverse_add hnd hy
      have hxy : l.idxOf x = l.idxOf y → π.idxOf x = π.idxOf y :=
        fun h => congrArg π.idxOf ((List.idxOf_inj hx).mp h)
      omega
  let r := fun e : Arc => π.idxOf e.2 < π.idxOf e.1
  have ht : t = s.offDiag.filter r := by
    ext ⟨x, y⟩
    simp only [t, r, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    grind
  have hswap : (s.offDiag.filter r).card = (s.offDiag.filter fun e => ¬r e).card := by
    have flip (e : Arc) (he : e ∈ s.offDiag) : r e.swap ↔ ¬ r e := by
      obtain ⟨hx, _, hne⟩ := Finset.mem_offDiag.mp he
      have hm := (hl.trans hp.symm).mem_iff.mp (List.mem_toFinset.mp hx)
      have h := mt (List.idxOf_inj (y := e.2) hm).mp hne
      simp only [r, Prod.fst_swap, Prod.snd_swap]
      omega
    apply Finset.card_bij (fun e _ => e.swap)
    · intro e he
      obtain ⟨h, hr⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨by simp at h ⊢; grind, fun h' => (flip e h).mp h' hr⟩
    · exact fun _ _ _ _ h => Prod.swap_injective h
    · intro e he
      obtain ⟨h, hr⟩ := Finset.mem_filter.mp he
      exact ⟨e.swap, Finset.mem_filter.mpr ⟨by simp at h ⊢; grind, (flip e h).mpr hr⟩, rfl⟩
  have hcard := Finset.card_filter_add_card_filter_not (s := s.offDiag) r
  have hs : s.card = size n := by
    rw [List.toFinset_card_of_nodup hnd, hl.length_eq, List.length_range]
  rw [← hswap, Finset.offDiag_card, hs] at hcard
  rw [hsum, ht]
  have hn : size n * size n = 2 * (base n + 1) + size n := by unfold size base; ring
  omega

-- Swapping just the first two names changes just their contribution.
private theorem swap_head {π t : List ℕ} {a b : ℕ} (ha : a ∈ π) (hab : a ≠ b) :
    inv (a :: b :: t) π + bad π (b, a) = inv (b :: a :: t) π + bad π (a, b) := by
  let l := a :: b :: t
  let m := b :: a :: t
  let s := l.toFinset ×ˢ l.toFinset
  have hs : m.toFinset = l.toFinset := by simp [m, l, Finset.insert_comm]
  have unit (e : Arc) (he : e ∈ s) : bad π e = ∑ p ∈ s, if p = e then bad π e else 0 := by
    simp [he]
  have hne := mt (List.idxOf_inj (y := b) ha).mp hab
  unfold inv invSet
  rw [hs, Finset.card_filter, Finset.card_filter, unit (b, a) (by simp [s, l]),
    unit (a, b) (by simp [s, l]), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨x, y⟩ _
  by_cases h : (x, y) = (a, b) ∨ (x, y) = (b, a)
  · rcases h with h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;>
      simp [List.idxOf_cons_ne, hab, Ne.symm hab, bad] <;> split_ifs <;> omega
  · have hlt : l.idxOf x < l.idxOf y ↔ m.idxOf x < m.idxOf y := by
      simp only [l, m, List.idxOf_cons, beq_iff_eq]
      grind
    simp only [l, m] at hlt
    simp only [not_or.mp h |>.1, not_or.mp h |>.2, ite_false, add_zero, hlt]

private def rest (n : ℕ) (e : Arc) :=
  (List.range (size n)).filter fun x => x != e.1 && x != e.2

private def votes (n : ℕ) (e : Arc) :=
  [e.1 :: e.2 :: rest n e, (e.2 :: e.1 :: rest n e).reverse]

/-- An arc is valid for `n` if its endpoints are distinct candidates below `size n`. -/
@[expose] public def valid (n : ℕ) (e : Arc) := e.1 < size n ∧ e.2 < size n ∧ e.1 ≠ e.2

private theorem votes_spec {n : ℕ} {π : List ℕ} (hp : π.Perm (List.range (size n)))
    {e : Arc} (he : valid n e) :
    (∀ v ∈ votes n e, v.Perm (List.range (size n))) ∧
      ((votes n e).map fun v => inv v π).sum = base n + 2 * bad π e := by
  obtain ⟨a, b⟩ := e
  obtain ⟨ha, hb, hab⟩ := he
  change a < size n at ha
  change b < size n at hb
  change a ≠ b at hab
  have ha' : a ∈ List.range (size n) := List.mem_range.mpr ha
  have hb' : b ∈ (List.range (size n)).erase a := by
    rw [List.nodup_range.erase_eq_filter]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hb, by simpa using Ne.symm hab⟩
  have hl : (a :: b :: rest n (a, b)).Perm (List.range (size n)) := by
    have h := (List.perm_cons_erase ha').trans ((List.perm_cons_erase hb').cons a)
    rw [(List.nodup_range.erase a).erase_eq_filter, List.nodup_range.erase_eq_filter,
      List.filter_filter] at h
    simpa [rest, Bool.and_comm] using h.symm
  have hm := (List.Perm.swap a b _).trans hl
  constructor
  · simpa [votes] using And.intro hl ((List.reverse_perm _).trans hm)
  · have haπ := hp.mem_iff.mpr ha'
    have h₁ := swap_head (t := rest n (a, b)) haπ hab
    have h₂ := opposite hp hm
    have h₃ : bad π (a, b) + bad π (b, a) = 1 := by
      have := mt (List.idxOf_inj (y := b) haπ).mp hab
      simp only [bad]; split_ifs <;> omega
    simp only [votes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    omega

/-! ### Comparisons encoding a three-coloring -/

-- Color i is available at vertex v when its left name precedes its right name.
private def left (v : ℕ) (i : Fin 3) := 6 * v + 2 * i.val
private def right (v : ℕ) (i : Fin 3) := 6 * v + (2 * i.val + 1)
private def own (v : ℕ) (i : Fin 3) : Arc := (left v i, right v i)

-- If both colors are available, at least one of these two arcs points backwards.
private def clash (u : ℕ) (i : Fin 3) (v : ℕ) (j : Fin 3) : List Arc :=
  [(right u i, left v j), (right v j, left u i)]

private def vertex (v : ℕ) :=
  [own v 0, own v 1, own v 2] ++ clash v 0 v 1 ++ clash v 0 v 2 ++ clash v 1 v 2

private def edge (e : Arc) :=
  clash e.1 0 e.2 0 ++ clash e.1 1 e.2 1 ++ clash e.1 2 e.2 2

/-- The arcs encoding the 3-colorability of the graph with `n` vertices and edge list `es`. -/
public def arcs (n : ℕ) (es : List Arc) := (List.range n).flatMap vertex ++ es.flatMap edge

/-- If every edge joins vertices below `n`, every arc in `arcs n es` is valid for `n`. -/
public theorem arcs_valid {n : ℕ} {es : List Arc} (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    ∀ a ∈ arcs n es, valid n a := by
  have hc (u v : ℕ) (hu : u < n) (hv : v < n) (i j : Fin 3) :
      ∀ a ∈ clash u i v j, valid n a := by
    simp [clash, valid, left, right, size]; omega
  simp only [arcs, List.forall_mem_append, List.forall_mem_flatMap, vertex, edge]
  constructor
  · intro v hv
    have hv' := List.mem_range.mp hv
    refine ⟨⟨⟨?_, hc v v hv' hv' _ _⟩, hc v v hv' hv' _ _⟩, hc v v hv' hv' _ _⟩
    simp [own, valid, left, right, size]; omega
  · intro e he
    have hh := hc _ _ (h e he).1 (h e he).2
    exact ⟨⟨hh _ _, hh _ _⟩, hh _ _⟩

private theorem cost_append (π : List ℕ) (xs ys : List Arc) :
    cost π (xs ++ ys) = cost π xs + cost π ys := by simp [cost]

private theorem cost_arcs (π : List ℕ) (n : ℕ) (es : List Arc) :
    cost π (arcs n es) = ((List.range n).map fun v => cost π (vertex v)).sum +
      (es.map fun e => cost π (edge e)).sum := by
  simp [arcs, cost, List.flatMap_def, List.sum_flatten, Function.comp_def]

private theorem clash_bound (π : List ℕ) (u : ℕ) (i : Fin 3) (v : ℕ) (j : Fin 3) :
    1 ≤ bad π (own u i) + bad π (own v j) + cost π (clash u i v j) := by
  simp [own, cost, clash, bad]
  grind

private theorem vertex_cost (π : List ℕ) (v : ℕ) :
    cost π (vertex v) = bad π (own v 0) + bad π (own v 1) + bad π (own v 2) +
      cost π (clash v 0 v 1) + cost π (clash v 0 v 2) + cost π (clash v 1 v 2) := by
  simp only [vertex, cost_append]
  simp [cost, add_assoc]

-- Summing the three clash bounds counts each own arc twice and each clash once,
-- so twice the cost is at least three.
private theorem vertex_bound (π : List ℕ) (v : ℕ) : 2 ≤ cost π (vertex v) := by
  have := clash_bound π v 0 v 1
  have := clash_bound π v 0 v 2
  have := clash_bound π v 1 v 2
  rw [vertex_cost]
  omega

-- At the bound every vertex has some available color, and no edge can incur a cost.
-- Even if a vertex has several available colors, any choice gives a proper coloring.
/-- If every edge joins vertices below `n` and some list `π` gives `arcs n es` a cost of at most
`2 * n`, the edge list `es` has a proper 3-coloring. -/
public theorem extract_color {n : ℕ} {es : List Arc} (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    {π : List ℕ} (hle : cost π (arcs n es) ≤ 2 * n) : ∃ c, ColProper c es := by
  rw [cost_arcs] at hle
  have hconst : ((List.range n).map fun _ => 2).sum = 2 * n := by simp [Nat.mul_comm]
  have hl := List.sum_le_sum (l := List.range n) (fun v _ => vertex_bound π v)
  rw [hconst] at hl
  have hex (v : ℕ) : ∃ i : Fin 3, v < n → bad π (own v i) = 0 := by
    by_contra! hn
    have hv := (hn 0).1
    have hgt : 2 < cost π (vertex v) := by
      rw [vertex_cost]
      have := (hn 0).2
      have := (hn 1).2
      have := (hn 2).2
      omega
    have hs := List.sum_lt_sum (fun _ => 2) (fun x => cost π (vertex x))
      (fun x _ => vertex_bound π x) ⟨v, List.mem_range.mpr hv, hgt⟩
    rw [hconst] at hs
    omega
  choose c hc using hex
  refine ⟨c, ?_⟩
  intro e he heq
  have hz : (es.map fun a => cost π (edge a)).sum = 0 := by omega
  have he0 := List.sum_eq_zero_iff.mp hz _ (List.mem_map.mpr ⟨e, he, rfl⟩)
  simp only [edge, cost_append] at he0
  have hb := clash_bound π e.1 (c e.1) e.2 (c e.2)
  rw [hc _ (h e he).1, hc _ (h e he).2, heq] at hb
  generalize c e.2 = i at hb
  fin_cases i <;> simp at hb <;> omega

-- Sort the unchosen right names first, then the chosen pairs (lefts before rights),
-- and finally the unchosen left names.
private def tier (c : ℕ → Fin 3) (x : ℕ) : ℕ :=
  if (c (x / 6)).val = x % 6 / 2 then 1 + x % 2 else if x % 2 = 0 then 3 else 0

/-- If every edge joins vertices below `n` and `es` has a proper 3-coloring, some ranking of the
candidates below `size n` gives `arcs n es` a cost of at most `2 * n`. -/
public theorem rank_color {n : ℕ} {es : List Arc} (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    {c : ℕ → Fin 3} (hc : ColProper c es) :
    ∃ π : List ℕ, π.Perm (List.range (size n)) ∧ cost π (arcs n es) ≤ 2 * n := by
  let le (x y : ℕ) := decide (tier c x ≤ tier c y)
  let π := (List.range (size n)).mergeSort le
  have hp : π.Perm (List.range (size n)) := List.mergeSort_perm _ _
  have hs : π.Pairwise (fun x y => le x y = true) := List.pairwise_mergeSort (le := le)
    (fun _ _ _ h₁ h₂ => decide_eq_true (le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂)))
    (by intro x y; simpa [le] using le_total (tier c x) (tier c y)) _
  have lt (x y : ℕ) (hx : x < size n) (hy : y < size n) (hlt : tier c x < tier c y) :
      π.idxOf x < π.idxOf y := by
    have mx := hp.mem_iff.mpr (List.mem_range.mpr hx)
    have my := hp.mem_iff.mpr (List.mem_range.mpr hy)
    have hn : π.idxOf x ≠ π.idxOf y := fun heq => (ne_of_lt hlt)
      (congrArg (tier c) ((List.idxOf_inj mx).mp heq))
    by_contra! hge
    have H := List.pairwise_iff_getElem.mp hs _ _ (List.idxOf_lt_length_of_mem my)
      (List.idxOf_lt_length_of_mem mx) (by omega)
    rw [List.getElem_idxOf, List.getElem_idxOf] at H
    exact (not_le_of_gt hlt) (of_decide_eq_true H)
  have tl (v : ℕ) (i : Fin 3) : tier c (left v i) = if c v = i then 1 else 3 := by
    unfold tier left
    rw [show (6 * v + 2 * i.val) / 6 = v by omega]
    split_ifs <;> omega
  have tr (v : ℕ) (i : Fin 3) : tier c (right v i) = if c v = i then 2 else 0 := by
    unfold tier right
    rw [show (6 * v + (2 * i.val + 1)) / 6 = v by omega]
    split_ifs <;> omega
  have cross (u v : ℕ) (hu : u < n) (hv : v < n) (i j : Fin 3)
      (hne : c u = i → c v ≠ j) : cost π (clash u i v j) = 0 := by
    have f := lt (right u i) (left v j) (by unfold right size; omega)
      (by unfold left size; omega) (by rw [tl, tr]; split_ifs <;> grind)
    have g := lt (right v j) (left u i) (by unfold right size; omega)
      (by unfold left size; omega) (by rw [tl, tr]; split_ifs <;> grind)
    simp [cost, clash, bad, f, g]
  have localCost (v : ℕ) (hv : v ∈ List.range n) : cost π (vertex v) ≤ 2 := by
    have hv' := List.mem_range.mp hv
    have hs' := lt (left v (c v)) (right v (c v)) (by unfold left size; omega)
      (by unfold right size; omega) (by simp [tl, tr])
    have hz : bad π (own v (c v)) = 0 := by simp [own, bad, hs']
    have hmax (i : Fin 3) : bad π (own v i) ≤ 1 := by unfold bad; split <;> omega
    rw [vertex_cost, cross v v hv' hv' 0 1 (by omega), cross v v hv' hv' 0 2 (by omega),
      cross v v hv' hv' 1 2 (by omega)]
    have := hmax 0
    have := hmax 1
    have := hmax 2
    generalize c v = i at hz
    fin_cases i <;> simp at hz <;> omega
  have edgeCost (e : Arc) (he : e ∈ es) : cost π (edge e) = 0 := by
    have z (i : Fin 3) := cross e.1 e.2 (h e he).1 (h e he).2 i i
      (fun hi hj => hc e he (hi.trans hj.symm))
    simp only [edge, cost_append, z, add_zero]
  refine ⟨π, hp, ?_⟩
  have hz : (es.map fun e => cost π (edge e)).sum = 0 := by
    apply List.sum_eq_zero_iff.mpr
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact edgeCost e he
  rw [cost_arcs, hz, add_zero]
  exact (List.sum_le_sum localCost).trans (by simp [Nat.mul_comm])

private def election (n : ℕ) (es : List Arc) : KemenyScoreInstance :=
  (size n, (arcs n es).flatMap (votes n), (arcs n es).length * base n + 4 * n)

private theorem election_correct {n : ℕ} {es : List Arc}
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = kemenyScoreDec (bitEncode (election n es)) := by
  have hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(h e he).1, (h e he).2.1⟩
  have hw : WellFormed (election n es) := by
    intro v hv
    obtain ⟨e, he, hv⟩ := List.mem_flatMap.mp hv
    exact (votes_spec (List.Perm.refl _) (arcs_valid hb e he)).1 v hv
  have score (π : List ℕ) (hp : π.Perm (List.range (size n))) (as : List Arc)
      (ha : ∀ a ∈ as, valid n a) :
      ((as.flatMap (votes n)).map fun v => inv v π).sum = as.length * base n + 2 * cost π as := by
    induction as with
    | nil => simp [cost]
    | cons a as ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append,
        (votes_spec hp (ha _ List.mem_cons_self)).2,
        ih (fun b h' => ha _ (List.mem_cons_of_mem a h'))]
      simp [cost, Nat.add_mul, Nat.mul_add]; omega
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hb, colorable_iff_exists_colProper h]
  simp only [kemenyScoreDec, bitDecode_bitEncode, decide_eq_true_eq, hw, true_and]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨π, hp, hle⟩ := rank_color hb hc
    refine ⟨π, hp, ?_⟩
    simp only [election, score π hp _ (arcs_valid hb)]
    omega
  · rintro ⟨π, hp, hle⟩
    simp only [election] at hp hle
    rw [score π hp _ (arcs_valid hb)] at hle
    exact extract_color hb (π := π) (by omega)

/-! ### Polynomial-time concatenation of variable-length outputs -/

open ComplexityTheory Computability Cslib.Complexity
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polySize polyLengthLe polyConst)
open Polynomial (X C)

/-- The unary word for a natural number `n` consists of `n` zero bits. -/
public abbrev unary (n : ℕ) : Bits := UnaryFrame.unary n

private theorem unary_eq (n : ℕ) : unary n = List.replicate n false := rfl

/-- Pack two words by prefixing each bit of the first with a one, then appending a zero
and the second word unchanged. -/
@[expose] public def pack (a b : Bits) := delimit a ++ b

/-- Given a bit-string code for each element, concatenate the codes of the list in order,
prefixing each bit by a one and terminating each code with a zero. -/
@[expose] public def frames {α : Type} (code : α → Bits) (xs : List α) :=
  xs.flatMap fun x => delimit (code x)

-- The first frame holds the context and the remaining input. A second frame pays for
-- the outputs still to be appended: if the first frame shrinks from m to k < m,
-- the padding shrinks by at least p(m), an upper bound on one output.
private def state (p : Polynomial ℕ) (input acc : Bits) :=
  pack input (pack (unary (input.length * p.eval input.length)) acc)

/-- Append `chunk` to the end of `acc`, or prepend it to `acc` if `rev` is true. -/
@[expose] public def joinChunk (rev : Bool) (acc chunk : Bits) :=
  if rev then chunk ++ acc else acc ++ chunk

private def advance (p : Polynomial ℕ) (f : Bits → Bits) (rev : Bool) (s : Bits) :=
  let z := firstFrame s
  let acc := afterFrame (afterFrame s)
  let next := pack (firstFrame z) (afterFrame (afterFrame z))
  if (afterFrame z).isEmpty then s else state p next (joinChunk rev acc (f z))

-- Clamp transitions on arbitrary bit strings to satisfy the iteration theorem.
-- On a well-framed state, `advance_cons` shows that the clamp never intervenes.
private def capped (g : Bits → Bits) (s : Bits) :=
  if decide ((g s).length ≤ s.length) then g s else s

private theorem polyState (p : Polynomial ℕ) {u v : Bits → Bits}
    (hu : IsPolyTime u) (hv : IsPolyTime v) : IsPolyTime (fun x => state p (u x) (v x)) := by
  have h := polyPack hu (polyPack (hu.comp (polySize (X * p))) hv)
  simpa only [state, pack, unary_eq, Function.comp_def, Polynomial.eval_mul,
    Polynomial.eval_X] using h

private theorem polyAdvance (p : Polynomial ℕ) {f : Bits → Bits} (hf : IsPolyTime f) (rev : Bool) :
    IsPolyTime (capped (advance p f rev)) := by
  have hid : IsPolyTime (id : Bits → Bits) := isPolyTime_id
  have hz := polyFirstFrame
  have ht := hz.comp polyAfterFrame
  have ha := polyAfterFrame.comp polyAfterFrame
  have hj : IsPolyTime fun s => joinChunk rev (afterFrame (afterFrame s)) (f (firstFrame s)) := by
    cases rev
    · exact polyAppend ha (hz.comp hf)
    · exact polyAppend (hz.comp hf) ha
  have hg : IsPolyTime (advance p f rev) := polyIte (ht.comp polyIsEmpty) hid
    (polyState p (polyPack (hz.comp hz) (ht.comp polyAfterFrame)) hj)
  exact polyIte ((polyPair hid hg).comp polyLengthLe) hg hid

private theorem advance_cons {p : Polynomial ℕ} {f : Bits → Bits}
    (hp : ∀ x, (f x).length ≤ p.eval x.length) (rev : Bool) (c b t a : Bits) :
    capped (advance p f rev) (state p (pack c (pack b t)) a) =
      state p (pack c t) (joinChunk rev a (f (pack c (pack b t)))) := by
  have hne : (pack b t).isEmpty = false := by
    cases b <;> rfl
  have h : advance p f rev (state p (pack c (pack b t)) a) =
      state p (pack c t) (joinChunk rev a (f (pack c (pack b t)))) := by
    unfold pack at hne
    simp [advance, state, pack, hne]
  have hlen : (pack c t).length + 1 ≤ (pack c (pack b t)).length := by
    simp only [pack, List.length_append, length_delimit]; omega
  -- The last copy of the bound is paid at the larger argument.
  have hpad' := Nat.mul_le_mul_right (p.eval (pack c (pack b t)).length) hlen
  have hm := Nat.mul_le_mul_left (pack c t).length
    (TM2Composition.eval_mono p (Nat.le_of_succ_le hlen))
  rw [Nat.add_mul, one_mul] at hpad'
  have hout := hp (pack c (pack b t))
  unfold capped
  rw [h, ite_eq_left (decide_eq_true (by
    have hj (x y : Bits) : (joinChunk rev x y).length = x.length + y.length := by
      cases rev <;> simp [joinChunk, Nat.add_comm]
    unfold state
    simp only [show ∀ x y, (pack x y).length = 2 * x.length + 1 + y.length from
      fun x y => by simp [pack, length_delimit], unary_eq, List.length_replicate, hj] at *
    omega))]

/-- The concatenation of the words `f (pack c (frames code ys))` over the nonempty suffixes `ys`
of a list, from the longest to the shortest, or in reverse order if `rev` is true. -/
@[expose] public def collect {α : Type} (rev : Bool) (f : Bits → Bits) (c : Bits)
    (code : α → Bits) : List α → Bits
  | [] => []
  | x :: xs => joinChunk (!rev) (collect rev f c code xs)
      (f (pack c (pack (code x) (frames code xs))))

/-- If `f` is computable in polynomial time, one polynomial-time map sends `pack c (frames code xs)`
to `collect rev f c code xs` for every encoding `code`, word `c` and list `xs`. -/
public theorem polyCollect {f : Bits → Bits} (hf : IsPolyTime f) (rev : Bool) :
    ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ (α : Type) (code : α → Bits) (c : Bits) (xs : List α),
      g (pack c (frames code xs)) = collect rev f c code xs := by
  obtain ⟨p, hp⟩ := hf.length_bound
  let step := capped (advance p f rev)
  have hit := (polyAdvance p hf rev).iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold capped; split <;> simp_all only [decide_eq_true_eq] <;> omega)
  have h := ((polyState p isPolyTime_id (polyConst [])).comp hit).comp
    (polyAfterFrame.comp polyAfterFrame)
  refine ⟨_, h, ?_⟩
  intro α code c xs
  have run (ys : List α) (a : Bits) (k : ℕ) (hk : (frames code ys).length ≤ k) :
      step^[k] (state p (pack c (frames code ys)) a) =
        state p (pack c []) (joinChunk rev a (collect rev f c code ys)) := by
    induction ys generalizing a k with
    | nil =>
      have fix : step (state p (pack c []) a) = state p (pack c []) a := by
        simp only [step, capped, advance, state, pack, firstFrame_delimit, afterFrame_delimit,
          List.isEmpty_nil, ↓reduceIte, le_refl, decide_true]
      rw [show frames code [] = [] from rfl, Function.iterate_fixed fix]
      cases rev <;> simp [joinChunk, collect]
    | cons y ys ih =>
      change (pack (code y) (frames code ys)).length ≤ k at hk
      simp only [pack, List.length_append, length_delimit] at hk
      cases k with
      | zero => omega
      | succ k =>
        change step^[k + 1] (state p (pack c (pack (code y) (frames code ys))) a) = _
        rw [Function.iterate_succ_apply, show step _ = _ from advance_cons hp rev c (code y)
          (frames code ys) a, ih _ k (by omega)]
        cases rev <;> simp [collect, joinChunk, List.append_assoc]
  simp only [Function.comp_apply, id_eq]
  rw [run xs [] _ (by
    rw [length_bitEncode_bits]
    simp only [state, pack, List.length_append, length_delimit]; omega)]
  cases rev <;> simp [state, pack, joinChunk]

/-- For bit-string families `src` and `dst` on the same type, `Emits src dst` means that
one total polynomial-time function sends `src x` to `dst x` for every `x`. Its output
outside the range of `src` is unspecified. -/
@[expose] public def Emits {α : Type} (src dst : α → Bits) :=
  ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ a, f (src a) = dst a

section
variable {α β : Type} {s a b : α → Bits}

/-- Every family of bit strings can emit itself in polynomial time. -/
public theorem Emits.self (s : α → Bits) : Emits s s := ⟨id, isPolyTime_id, fun _ => rfl⟩

/-- Every family of bit strings can emit any constant word in polynomial time. -/
public theorem Emits.const (s : α → Bits) (c : Bits) : Emits s (fun _ => c) :=
  ⟨_, polyConst c, fun _ => rfl⟩

/-- If `s` can emit both `a` and `b` in polynomial time, it can emit their concatenation
in that order in polynomial time. -/
public theorem Emits.append (ha : Emits s a) (hb : Emits s b) :
    Emits s fun x => a x ++ b x := by
  obtain ⟨_, hf, h⟩ := ha
  obtain ⟨_, hg, k⟩ := hb
  exact ⟨_, polyAppend hf hg, fun x => by rw [h, k]⟩

/-- If `s` can emit `a` in polynomial time, it can emit the framed word obtained by
prefixing each bit of `a` with a one and appending a zero in polynomial time. -/
public theorem Emits.frame (ha : Emits s a) : Emits s fun x => delimit (a x) := by
  obtain ⟨_, hf, h⟩ := ha
  exact ⟨_, hf.comp polyDelimit, fun x => congrArg delimit (h x)⟩

/-- If `s` can emit both `a` and `b` in polynomial time, it can emit their packed pair
in polynomial time. -/
public theorem Emits.pair (ha : Emits s a) (hb : Emits s b) : Emits s fun x => pack (a x) (b x) :=
  ha.frame.append hb

/-- If `s` can emit the packed pair of `a` and `b` in polynomial time, it can emit the
first word `a` in polynomial time. -/
public theorem Emits.fst (h : Emits s fun x => pack (a x) (b x)) : Emits s a := by
  obtain ⟨_, hf, h⟩ := h
  exact ⟨_, hf.comp polyFirstFrame, fun x => by
    rw [Function.comp_apply, h]; exact firstFrame_delimit ..⟩

/-- If `s` can emit the packed pair of `a` and `b` in polynomial time, it can emit the
second word `b` in polynomial time. -/
public theorem Emits.snd (h : Emits s fun x => pack (a x) (b x)) : Emits s b := by
  obtain ⟨_, hf, h⟩ := h
  exact ⟨_, hf.comp polyAfterFrame, fun x => by
    rw [Function.comp_apply, h]; exact afterFrame_delimit ..⟩

/-- If `s` can emit `n` in unary in polynomial time, and `m` is pointwise equal to a
fixed polynomial in `n` with natural coefficients, `s` can emit `m` in unary in polynomial time. -/
public theorem Emits.calcSize {n m : α → ℕ} (hn : Emits s fun x => unary (n x))
    (p : Polynomial ℕ) (h : ∀ x, p.eval (n x) = m x) : Emits s fun x => unary (m x) := by
  obtain ⟨_, hf, he⟩ := hn
  exact ⟨_, hf.comp (polySize p), fun x => by simp [he, unary_eq, h]⟩

/-- Suppose `s` can emit both the context `a x` and the framed codes of the elements of
`xs x` in polynomial time. Suppose one polynomial-time map sends the packed pair of `a x`
and `code y` to `out x y` for all `x` and `y`. For either fixed choice of `rev`, `s` can
emit in polynomial time the concatenation of these outputs over `xs x`, in reverse order if
`rev` is true and in the original order otherwise. -/
public theorem Emits.each {xs : α → List β} {code : β → Bits} {out : α → β → Bits}
    (hc : Emits s a) (hx : Emits s fun x => frames code (xs x))
    (ho : Emits (fun z : α × β => pack (a z.1) (code z.2)) (fun z => out z.1 z.2))
    (rev : Bool) : Emits s fun x =>
      (if rev then (xs x).reverse else xs x).flatMap (out x) := by
  obtain ⟨f, hf, he⟩ := ho
  obtain ⟨_, hi, hi'⟩ := hc.pair hx
  obtain ⟨g, hg, hg'⟩ := polyCollect ((polyPack polyFirstFrame
    (polyAfterFrame.comp polyFirstFrame)).comp hf) rev
  refine ⟨_, hi.comp hg, fun x => ?_⟩
  simp only [Function.comp_apply, hi', hg']
  generalize xs x = ys
  induction ys with
  | nil => cases rev <;> rfl
  | cons y ys ih =>
    have hxy : f (pack (a x) (code y)) = out x y := he (x, y)
    rw [collect, ih]
    unfold pack at hxy ⊢
    simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, hxy]
    cases rev <;> simp [joinChunk]

-- On a string of empty frames, the unprocessed suffix is the next index in unary.
/-- If `s` can emit `n` in unary in polynomial time, it can emit the framed unary codes of
all natural numbers below `n`, in increasing order, in polynomial time. -/
public theorem Emits.range {n : α → ℕ} (hn : Emits s fun x => unary (n x)) :
    Emits s fun x => frames unary (List.range (n x)) := by
  obtain ⟨_, hi, hi'⟩ := (Emits.const s []).pair hn
  obtain ⟨_, hg, hg'⟩ := polyCollect
    ((polyAfterFrame.comp polyAfterFrame).comp polyDelimit) true
  have hrep (k : ℕ) : unary k = frames (fun _ : Unit => []) (List.replicate k ()) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change false :: unary k = _
      rw [ih, List.replicate_succ]; rfl
  refine ⟨_, hi.comp hg, fun x => ?_⟩
  simp only [Function.comp_apply, hi', hrep, hg']
  generalize n x = k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, collect, ih, ← hrep, List.range_succ]
    simp only [Function.comp_apply, pack, afterFrame_delimit]
    simp [joinChunk, frames]

-- Run the public unary emitter in raw mode; the counter sees one symbol per input bit.
open Function TM2Program in
/-- If `s` can emit `n` in unary in polynomial time, it can emit the canonical binary
encoding of `n` in polynomial time. -/
public theorem Emits.binary {n : α → ℕ} (hn : Emits s fun x => unary (n x)) :
    Emits s fun x => bitEncode (n x) := by
  have hb : IsPolyTime (fun z : Bits => encodeNat z.length) := by
    refine Host.isPolyTime_reduction (c := UnaryNat.component false) (cX := .A) (cO := .O)
      (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
      _ (C 710 * X + C 306) rfl ?_
    intro z
    let st := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (z.map fun _ => EmitSS.U)
    obtain ⟨w, u, run, output, _⟩ := UnaryNat.run_raw z.length [] false st
      (by simp [st, cnt]) (by simp [st]) (by simp [st]) (by simp [st]) (by simp [st])
    refine ⟨w, u, ?_, ?_⟩
    · simpa [st, UnaryNat.component] using run
    · change u .O = List.map id _
      simpa using output
  obtain ⟨_, hf, he⟩ := hn
  exact ⟨_, hf.comp hb, fun x => by simp [he, unary_eq, BinaryNatEncoding.bitEncode_nat]⟩

end

/-! ### Writing the election -/

/-- Encode an arc as a packed pair of unary words, source first and target second. -/
public abbrev arcCode (e : Arc) : Bits := UnaryFrame.edgePayload e

private theorem arcCode_eq (e : Arc) : arcCode e = pack (unary e.1) (unary e.2) := rfl

/-- The 3-COLOR input encoding of a vertex count and an edge list: the count followed by
both endpoints of each edge in list order, each number written in ones terminated by a zero. -/
@[expose] public def graphInput (g : ℕ × List Arc) := encodeE g.1 g.2

-- Replace the separators of the unary edge list with the appropriate frame boundaries.
private def parseStep : Option Bool → Bool → Option Bool × Bits
  | none, true => (none, [true, false])
  | none, false => (some false, [false])
  | some false, true => (some false, [true, true, true, false])
  | some false, false => (some true, [true, false])
  | some true, true => (some true, [true, false])
  | some true, false => (some false, [false])

/-- For every vertex count and edge list, a single polynomial-time map converts the
3-COLOR encoding to a packed pair of the unary count and the framed arc codes in list
order. No bound on the endpoints or distinctness assumption is required. -/
public theorem parseGraph : Emits graphInput fun g => pack (unary g.1) (frames arcCode g.2) := by
  let read := scan parseStep (fun _ => [])
  have second (v : ℕ) (xs : Bits) : read (some true) (List.replicate v true ++ false :: xs) =
      delimit (unary v) ++ read (some false) xs := by
    induction v with
    | zero => rfl
    | succ v ih => exact congrArg (fun x => true :: false :: x) ih
  have both (u v : ℕ) (xs : Bits) : read (some false) (List.replicate u true ++ false ::
      (List.replicate v true ++ false :: xs)) =
      delimit (arcCode (u, v)) ++ read (some false) xs := by
    induction u with
    | zero => exact congrArg (fun x => true :: false :: x) (second v xs)
    | succ u ih => exact congrArg (fun x => true :: true :: true :: false :: x) ih
  have edges (es : List Arc) : read (some false) (edgeBits es) = frames arcCode es := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [show edgeBits (e :: es) = List.replicate e.1 true ++ false ::
        (List.replicate e.2 true ++ false :: edgeBits es) by simp [edgeBits, List.append_assoc],
        both, ih]
      rfl
  refine ⟨_, polyScan parseStep (fun _ => []) none, ?_⟩
  rintro ⟨n, es⟩
  change read none (encodeE n es) = pack (unary n) (frames arcCode es)
  rw [encodeE_eq]
  induction n with
  | zero => exact congrArg (false :: ·) (edges es)
  | succ n ih => exact congrArg (fun x => true :: false :: x) ih

section
variable {α : Type} {s : α → Bits} {u v : α → ℕ}

private theorem Emits.leftName (h : Emits s fun x => unary (u x)) (i : Fin 3) :
    Emits s fun x => unary (left (u x) i) :=
  h.calcSize (C 6 * X + C (2 * i.val)) (by simp [left])

private theorem Emits.rightName (h : Emits s fun x => unary (u x)) (i : Fin 3) :
    Emits s fun x => unary (right (u x) i) :=
  h.calcSize (C 6 * X + C (2 * i.val + 1)) (by simp [right])

private theorem Emits.cross (hu : Emits s fun x => unary (u x)) (hv : Emits s fun x => unary (v x))
    (i j : Fin 3) : Emits s fun x => frames arcCode (clash (u x) i (v x) j) := by
  have h := ((hu.rightName i).pair (hv.leftName j)).frame.append
    ((hv.rightName j).pair (hu.leftName i)).frame
  simpa [frames, clash, arcCode_eq] using h

private theorem Emits.vertex (hv : Emits s fun x => unary (v x)) :
    Emits s fun x => frames arcCode (vertex (v x)) := by
  have h (i : Fin 3) := ((hv.leftName i).pair (hv.rightName i)).frame
  have hv' := (((((h 0).append (h 1)).append (h 2)).append (hv.cross hv 0 1)).append
    (hv.cross hv 0 2)).append (hv.cross hv 1 2)
  simpa [frames, KemenyScore.vertex, own, arcCode_eq, List.append_assoc] using hv'

private theorem Emits.edge (hu : Emits s fun x => unary (u x)) (hv : Emits s fun x => unary (v x)) :
    Emits s fun x => frames arcCode (edge (u x, v x)) := by
  have he := ((hu.cross hv 0 0).append (hu.cross hv 1 1)).append (hu.cross hv 2 2)
  simpa only [frames, KemenyScore.edge, List.flatMap_append] using he

end

/-- One polynomial-time map converts the 3-COLOR encoding of every vertex count `n` and edge list
`es` to the framed arc codes of `arcs n es`, in list order. -/
public theorem emitArcs : Emits graphInput fun g => frames arcCode (arcs g.1 g.2) := by
  have h := parseGraph.fst
  have vertices := h.each (out := fun _ v => frames arcCode (vertex v)) h.range
    (Emits.self _ |>.snd.vertex) false
  have edges := h.each (out := fun _ e => frames arcCode (edge e)) parseGraph.snd (by
    have he := (Emits.self (fun z : (ℕ × List Arc) × Arc =>
      pack (unary z.1.1) (pack (unary z.2.1) (unary z.2.2)))).snd
    exact he.fst.edge he.snd) false
  simpa only [arcs, frames, List.flatMap_append, List.flatMap_assoc, Bool.false_eq_true,
    ↓reduceIte] using vertices.append edges

private def skipEnds (e : Arc) (x : ℕ) :=
  if x != e.1 && x != e.2 then delimit (bitEncode x) else []

private theorem emitSkip {α : Type} (e : α → Arc) :
    Emits (fun z : α × ℕ => pack (arcCode (e z.1)) (unary z.2)) fun z => skipEnds (e z.1) z.2 := by
  have hi := Emits.self fun z : α × ℕ =>
    pack (pack (unary (e z.1).1) (unary (e z.1).2)) (unary z.2)
  obtain ⟨_, ha, ha'⟩ := hi.fst.fst.binary
  obtain ⟨_, hb, hb'⟩ := hi.fst.snd.binary
  obtain ⟨_, hx, hx'⟩ := hi.snd.binary
  have test := IsPolyTime.combine Bool.or (polyNatEq hx ha) (polyNatEq hx hb)
  refine ⟨_, polyIte test (polyConst []) (hx.comp polyDelimit), ?_⟩
  intro z
  simp only [arcCode_eq, ha', hb', hx', skipEnds, Function.comp_apply, 
    BinaryNatEncoding.bitEncode_nat, decode_encodeNat, Bool.or_eq_true, decide_eq_true_eq,
    Bool.and_eq_true, bne_iff_ne]
  split_ifs <;> grind

open DenseSAT.Converter (bitEncode_eq_flatMap bitEncode_cons)

private theorem emitVotes {α : Type} {s : α → Bits} {n : α → ℕ} {e : α → Arc}
    (hn : Emits s fun x => unary (n x)) (he : Emits s fun x => arcCode (e x)) :
    Emits s fun x => bitEncode (votes (n x) (e x)) := by
  have full : Emits s fun x => unary (size (n x)) := hn.calcSize (C 6 * X + C 2) (by simp [size])
  have filtered (a : Arc) (xs : List ℕ) : xs.flatMap (skipEnds a) =
      bitEncode (xs.filter fun i => i != a.1 && i != a.2) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons, ih, List.filter_cons]
      unfold skipEnds
      split <;> simp [bitEncode_cons]
  have forward : Emits s fun x => bitEncode (rest (n x) (e x)) := by
    simpa only [filtered, rest, Bool.false_eq_true, ↓reduceIte] using
      he.each (out := fun x => skipEnds (e x)) full.range (emitSkip e) false
  have backward : Emits s fun x => bitEncode (rest (n x) (e x)).reverse := by
    simpa only [filtered, rest, List.filter_reverse, ↓reduceIte] using
      he.each (out := fun x => skipEnds (e x)) full.range (emitSkip e) true
  change Emits s fun x => pack (unary (e x).1) (unary (e x).2) at he
  have ends := he.fst.binary.frame.append he.snd.binary.frame
  have both := (ends.append forward).frame.append (backward.append ends).frame
  simpa [votes, bitEncode_eq_flatMap, List.append_assoc] using both

private theorem emitElection : Emits graphInput fun g => bitEncode (election g.1 g.2) := by
  have hn := parseGraph.fst
  have hm : Emits graphInput fun g => unary (size g.1) :=
    hn.calcSize (C 6 * X + C 2) (by simp [size])
  have hb : Emits graphInput fun g => unary (base g.1) :=
    hn.calcSize (C 18 * X * X + C 9 * X) (by simp [base])
  have extra : Emits graphInput fun g => unary (4 * g.1) := hn.calcSize (C 4 * X) (by simp)
  have total : Emits graphInput fun g => unary ((arcs g.1 g.2).length * base g.1) := by
    have all := hb.each (out := fun g _ => unary (base g.1)) emitArcs (Emits.self _ |>.fst) false
    simpa only [Bool.false_eq_true, ↓reduceIte, List.flatMap_def, List.map_const', unary_eq,
      List.flatten_replicate_replicate] using all
  have budget : Emits graphInput fun g => unary ((arcs g.1 g.2).length * base g.1 + 4 * g.1) := by
    simpa only [unary_eq, List.replicate_add] using total.append extra
  have ballots : Emits graphInput fun g => bitEncode ((arcs g.1 g.2).flatMap (votes g.1)) := by
    have hi := Emits.self (fun z : (ℕ × List Arc) × Arc => pack (unary z.1.1) (arcCode z.2))
    have all := hn.each (out := fun g a => bitEncode (votes g.1 a)) emitArcs
      (emitVotes hi.fst hi.snd) false
    simpa only [bitEncode_eq_flatMap, List.flatMap_assoc, Bool.false_eq_true, ↓reduceIte] using all
  exact hm.binary.pair (ballots.pair budget.binary)

/-- **SAT reduces to KEMENY SCORE.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Bartholdi, Tovey and Trick (1989); Dwork, Kumar, Naor and
Sivakumar (2001), Theorem 11. -/
public theorem satDec_polyManyOneRed_kemenyScore :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec kemenyScoreDec := by
  obtain ⟨f, hf, he⟩ := emitElection
  refine ⟨f ∘ reduceCol, isPolyTime_reduceCol.comp hf, fun x => ?_⟩
  obtain ⟨n, es, hx, h⟩ := GraphColoring.Hardness.reduceCol_range x
  have hout : f (encodeE n es) = bitEncode (election n es) := he (n, es)
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, hout]
  exact election_correct h

end MetaMathlibExt.Complexity.NPComplete.KemenyScore
