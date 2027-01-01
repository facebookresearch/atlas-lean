/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import CSLibExt.Algorithms.Lean.Graph.EdmondsKarpAugmentationBound
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Ring
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

@[expose] public section

namespace MathlibExt.Complexity.HypergraphKCutFixedKAMR29Problem0056Wanted

/-!
# Hypergraph $k$-cut for fixed $k$ is in P

Source: EGRES Open (Egerváry Research Group), list of open problems, Minimum k-way cut in a
hypergraph, https://oldlemon.cs.elte.hu/egres/open/Minimum_k-way_cut_in_a_hypergraph. UnsolvedMath
record UM-03000056 (`AMR-029-0056`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Stated as membership in the repository's bitstring class `P` of the decision version, as in
`WantedExt/Complexity/KeyTheorems/*InPWanted.lean`: given a hypergraph on `0, …, n - 1` with
non-negative integer hyperedge costs and a budget `B`, is there a partition of the vertices into `k`
non-empty parts whose crossing hyperedges cost at most `B` (the partition formulation of a `k`-cut
used by Chandrasekaran and Chekuri)? A polynomial-time algorithm that finds a minimum `k`-cut
decides this; the search question itself is not formalized.
-/

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Algorithms.Lean BreadthFirstSearch EdmondsKarp

/-! ## Residual networks on lists

The proof first realizes a minimum directed cut in `PolyRaw`, then uses it as a subroutine
at each of a fixed number of recursion levels. At each level the two lists of designated
vertices have lengths bounded in terms of the number of remaining parts alone. Some choice
recovers a largest first part of an optimal partition (`bounded_anchors`, `side_spec`).
Charge the crossing edges once and recurse on the edges wholly outside that part.

Store residual capacities directly. For a feasible flow every entry is nonnegative and
bounded by the sum of the two opposed capacities. Clamping to twice the total capacity
therefore preserves feasible steps and bounds the matrix even for an arbitrary initial state.
-/

private abbrev Matrix := List (List ℕ)
private abbrev Entries := List (ℕ × ℕ)
private abbrev Search := Entries × Entries

private def cell (m : Matrix) (i j : ℕ) : ℕ :=
  ((m[i]?.getD [])[j]?).getD 0

private def adjacent (m : Matrix) (back : Bool) (i : ℕ) : List ℕ :=
  (List.range m.length).filter fun j =>
    decide (0 < if back then cell m j i else cell m i j)

private def discover (d : ℕ) (s : Search) (v : ℕ) : Search :=
  if ((s.1.reverse ++ s.2).map Prod.fst).contains v then s
  else (s.1, s.2 ++ [(v, d)])

private def advance (m : Matrix) (back : Bool) (s : Search) : Search :=
  let e := s.2.headD (0, 0)
  if s.2.isEmpty then s else
    (adjacent m back e.1).foldl (discover (e.2 + 1)) (e :: s.1, s.2.tail)

private def search (m : Matrix) (back : Bool) (v : ℕ) : Search :=
  (List.range m.length).foldl (fun s _ => advance m back s) ([], [(v, 0)])

private def entries (s : Search) : Entries := s.1.reverse ++ s.2

-- Zero denotes an unreachable vertex; a finite distance is stored plus one.
private def label (s : Search) (v : ℕ) : ℕ :=
  (((entries s).filter fun e => e.1 == v).map fun e => e.2 + 1).headD 0

private def traceNext (m : Matrix) (s : Search) (d : ℕ) (p : ℕ × List ℕ) (i : ℕ) :
    ℕ × List ℕ :=
  let next := ((adjacent m false p.1).filter fun j => label s j == d - i).headD 0
  (next, p.1 :: p.2)

private def path (m : Matrix) : List ℕ :=
  let s := search m true 1
  let d := label s 0 - 1
  let p := ((List.range m.length).filter fun i => decide (i < d)).foldl (traceNext m s d) (0, [])
  if label s 0 == 0 then [] else (p.1 :: p.2).reverse

private def uses (es : List (ℕ × ℕ)) (u v : ℕ) : ℕ :=
  (es.filter fun e => (e.1 == u) && (e.2 == v)).length

private def update (c m : Matrix) : Matrix :=
  let es := (path m).zip (path m).tail
  let b := c.flatten.sum * 2
  let a := (es.map fun e => cell m e.1 e.2).foldl min b
  (List.range c.length).map fun i => (List.range c.length).map fun j =>
    min b (cell m i j + a * uses es j i - a * uses es i j)

private def reachable (c : Matrix) : List ℕ :=
  let vs := List.range c.length
  let fuel := vs.flatMap fun _ => vs.flatMap fun _ => vs
  let m := fuel.foldl (fun m _ => update c m) c
  (search m false 0).1.reverse.map Prod.fst

open PolyRaw FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

section

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def bits (a : α) := (bitEncode a).length

@[local simp] private theorem bits_nat (n : ℕ) : bits n = n.size :=
  BinaryNatEncoding.length_bitEncode _

@[local simp] private theorem bits_pair (a : α) (b : β) :
    bits (a, b) = 2 * bits a + 1 + bits b := PolyTime.len_pair a b

@[local simp] private theorem bits_nil : bits ([] : List α) = 0 := PolyTime.len_nil

@[local simp] private theorem bits_cons (a : α) (l : List α) :
    bits (a :: l) = 2 * bits a + 1 + bits l := PolyTime.len_cons a l

@[local simp] private theorem bits_append (l m : List α) :
    bits (l ++ m) = bits l + bits m := PolyTime.len_append l m

private theorem bits_mem {l : List α} {x : α} (h : x ∈ l) : bits x ≤ bits l := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem h
  rw [bits_append, bits_cons]
  omega

private theorem bits_le (l : List α) (n : ℕ) (h : ∀ e ∈ l, bits e ≤ n) :
    bits l ≤ (2 * n + 1) * l.length := by
  rw [Nat.mul_comm]
  exact MetaMathlibExt.Complexity.NPComplete.MinimumEquivalentDigraph.length_encode_list_le l n h

private theorem size_add (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have ha := Nat.size_le.mp (le_max_left a.size b.size)
  have hb := Nat.size_le.mp (le_max_right a.size b.size)
  omega

private theorem polyFold (f : α → β → γ → β)
    (hf : PolyRaw (fun p : (α × β) × γ => f p.1.1 p.1.2 p.2))
    (h : ∀ (w : α) (c : β) (l : List γ),
      bits (l.foldl (f w) c) ≤ 40 * (bits w + bits c + bits l + 1) ^ 3) :
    PolyRaw (fun p : (α × β) × List γ => p.2.foldl (f p.1.1) p.1.2) := by
  let F := fun p : (α × β) × γ => (p.1.1, f p.1.1 p.1.2 p.2)
  have eq (w : α) (c : β) (l : List γ) :
      l.foldl (fun a x => F (a, x)) (w, c) = (w, l.foldl (f w) c) := by
    induction l generalizing c with
    | nil => rfl
    | cons a l ih => exact ih _
  have hp : PolyRaw F := (PolyRaw.fst.comp PolyRaw.fst).pair hf
  have hp' := PolyRaw.foldl hp (2 * Polynomial.X + 1 +
      Polynomial.C 40 * (Polynomial.X + 1) ^ 3) (by
    rintro ⟨w, c⟩ l
    rw [eq]
    change bits _ ≤ Polynomial.eval (bits ((w, c), l)) _
    simp only [bits_pair, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_C]
    refine Nat.add_le_add ?_ ((h w c l).trans ?_)
    · omega
    · exact Nat.mul_le_mul_left 40 (Nat.pow_le_pow_left (by omega) 3))
  refine (hp'.comp PolyRaw.snd).congr ?_
  rintro ⟨⟨w, c⟩, l⟩
  rw [eq]

private theorem polyReverse : PolyRaw (fun l : List α => l.reverse) := by
  have hp : PolyRaw (fun p : List α × α => p.2 :: p.1) := PolyRaw.snd.cons PolyRaw.fst
  have hb (c l : List α) : bits (l.foldl (fun s x => x :: s) c) = bits c + bits l := by
    induction l generalizing c with
    | nil => simp
    | cons a l ih => rw [List.foldl_cons, ih, bits_cons, bits_cons]; omega
  have hf := PolyRaw.foldl hp Polynomial.X (fun c l => by
    rw [Polynomial.eval_X]
    change bits _ ≤ bits (c, l)
    rw [hb, bits_pair]
    omega)
  refine ((PolyRaw.nil.pair PolyRaw.id).comp hf).congr fun l => ?_
  exact List.reverse_inj.mp (by rw [List.reverse_foldl, List.reverse_reverse])

private theorem polyHeadD (d : α) : PolyRaw (fun l : List α => l.headD d) := by
  refine ⟨_, polyIte polyIsEmpty (polyConst (bitEncode d)) polyFirstFrame, fun l => ?_⟩
  cases l with
  | nil => rfl
  | cons a l =>
    rw [encode_cons, ite_eq_right (by cases bitEncode a <;> simp [delimit]), firstFrame_delimit]
    rfl

private theorem polyListTail : PolyRaw (fun l : List α => l.tail) := by
  refine ⟨_, polyAfterFrame, fun l => ?_⟩
  cases l with
  | nil => rfl
  | cons a l => rw [encode_cons, afterFrame_delimit]; rfl

private theorem polyGet (d : α) : PolyRaw (fun p : List α × ℕ => p.1[p.2]?.getD d) := by
  refine (PolyRaw.dropTakeOne.comp (polyHeadD d)).congr fun p => ?_
  simp [List.headD_eq_head?_getD, List.head?_take]

private theorem polyEmpty : PolyRaw (fun l : List α => l.isEmpty) := by
  refine ((PolyRaw.length.pair (PolyRaw.const 0)).comp PolyRaw.natEq).congr fun l => ?_
  apply Bool.eq_iff_iff.mpr
  simp

private theorem polyFilter {l : α → List β} (p : α → β → Bool) (hl : PolyRaw l)
    (hp : PolyRaw (fun x : α × β => p x.1 x.2)) :
    PolyRaw (fun a => (l a).filter (p a)) := by
  have hf := PolyRaw.listFlatMap (f := fun a x => if p a x then [x] else []) hl
    (hp.ite PolyRaw.snd.singleton PolyRaw.nil)
  refine hf.congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons x xs ih => cases hx : p a x <;> simp [hx, ih]

private theorem polyBEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a == g a) := by
  refine ((hf.pair hg).comp PolyRaw.natEq).congr fun a => Bool.eq_iff_iff.mpr ?_
  simp

private theorem polyContains {l : α → List ℕ} {x : α → ℕ} (hl : PolyRaw l) (hx : PolyRaw x) :
    PolyRaw (fun a => (l a).contains (x a)) := by
  have hf := polyFilter (fun a y => y == x a) hl (polyBEq PolyRaw.snd (PolyRaw.fst.comp hx))
  refine ((PolyRaw.boolOp (fun b _ => !b) (hf.comp polyEmpty) (PolyRaw.const true))).congr
    fun a => ?_
  apply Bool.eq_iff_iff.mpr
  simp [List.filter_eq_nil_iff]

end

private theorem polyCell {α : Type} [BitstringEncoding α] {m : α → Matrix} {i j : α → ℕ}
    (hm : PolyRaw m) (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw (fun x => cell (m x) (i x) (j x)) :=
  (((hm.pair hi).comp (polyGet [])).pair hj).comp (polyGet 0)

private theorem polyAdjacent : PolyRaw (fun p : Matrix × Bool × ℕ => adjacent p.1 p.2.1 p.2.2) := by
  refine polyFilter (fun (p : Matrix × Bool × ℕ) j =>
    decide (0 < if p.2.1 then cell p.1 j p.2.2 else cell p.1 p.2.2 j))
    (PolyRaw.fst.comp rangeLength) ?_
  have m : PolyRaw (fun p : (Matrix × Bool × ℕ) × ℕ => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have i : PolyRaw (fun p : (Matrix × Bool × ℕ) × ℕ => p.1.2.2) := PolyRaw.fst.comp snd_snd
  exact ((PolyRaw.const 0).pair ((PolyRaw.fst.comp snd_fst).ite
    (polyCell m PolyRaw.snd i) (polyCell m i PolyRaw.snd))).comp natLt

private theorem polyDiscover :
    PolyRaw (fun p : (ℕ × Search) × List ℕ => p.2.foldl (discover p.1.1) p.1.2) := by
  apply polyFold discover
  · have hs : PolyRaw (fun p : (ℕ × Search) × ℕ => p.1.2) := PolyRaw.fst.comp PolyRaw.snd
    have hl := hs.comp PolyRaw.fst
    have hr := hs.comp PolyRaw.snd
    have hm := PolyRaw.listMap (f := fun _ (v : ℕ × ℕ) => v.1)
      ((hl.comp polyReverse).append hr) snd_fst
    exact (polyContains hm PolyRaw.snd).ite hs
      (hl.pair (hr.append (PolyRaw.snd.pair (PolyRaw.fst.comp PolyRaw.fst)).singleton))
  · intro d c l
    have aux (s : Search) (xs : List ℕ) :
        bits (xs.foldl (discover d) s) ≤ bits s + 2 * bits xs + (2 * d.size + 3) * xs.length := by
      induction xs generalizing s with
      | nil => simp
      | cons x xs ih =>
        rw [List.foldl_cons, bits_cons, bits_nat, List.length_cons, Nat.mul_succ]
        apply (ih _).trans
        rcases s with ⟨a, b⟩
        simp only [discover, bits_pair]
        split <;> simp only [bits_pair, bits_append, bits_cons, bits_nil, bits_nat] <;> omega
    apply (aux c l).trans
    have hs : l.length ≤ bits l := length_le_encode_list _
    rw [bits_nat]
    apply (Nat.add_le_add_left (Nat.mul_le_mul_left (2 * d.size + 3) hs) _).trans
    ring_nf
    omega

private theorem polyAdvance :
    PolyRaw (fun p : (Matrix × Bool) × Search => advance p.1.1 p.1.2 p.2) := by
  have hr : PolyRaw (fun p : (Matrix × Bool) × Search => p.2.2) := snd_snd
  have he := hr.comp (polyHeadD (0, 0))
  have ha := ((PolyRaw.fst.comp PolyRaw.fst).pair
    ((PolyRaw.fst.comp PolyRaw.snd).pair (he.comp PolyRaw.fst))).comp polyAdjacent
  have hi := (he.cons snd_fst).pair (hr.comp polyListTail)
  exact (hr.comp polyEmpty).ite PolyRaw.snd
    (((((he.comp PolyRaw.snd).comp PolyRaw.succ).pair hi).pair ha).comp polyDiscover)

private def small (s : Search) (u d k : ℕ) : Prop :=
  s.1.length + s.2.length ≤ k ∧
    ∀ e ∈ s.1 ++ s.2, e.1.size ≤ u ∧ e.2.size ≤ d

private theorem discover_bound (s : Search) (u d k r : ℕ) (l : List ℕ)
    (hs : small s u d k) (hr : r.size ≤ d) (hl : ∀ i ∈ l, i.size ≤ u) :
    small (l.foldl (discover r) s) u d (k + l.length) := by
  induction l generalizing s k with
  | nil => exact hs
  | cons i l ih =>
    rw [List.foldl_cons, List.length_cons, show k + (l.length + 1) = k + 1 + l.length by omega]
    apply ih _ _ _ (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    have hi := hl i (by simp)
    obtain ⟨hlen, hm⟩ := hs
    unfold discover
    split
    · exact ⟨by omega, hm⟩
    · simp only [small, List.length_append, List.length_singleton, ← List.append_assoc,
        List.mem_append, List.mem_singleton]
      refine ⟨by omega, fun e he => ?_⟩
      rcases he with h | rfl
      · exact hm _ (List.mem_append.mpr h)
      · exact ⟨hi, hr⟩

private theorem advance_bound (s : Search) (m : Matrix) (back : Bool) (u d k : ℕ)
    (hs : small s u d k) (hu : m.length ≤ u) :
    small (advance m back s) u (d + 1) (k + m.length) := by
  rcases s with ⟨a, _ | ⟨⟨i, r⟩, q⟩⟩
  · exact ⟨hs.1.trans (by omega), fun e he =>
      ⟨(hs.2 e he).1, (hs.2 e he).2.trans (by omega)⟩⟩
  let l := adjacent m back i
  have hl : l.length ≤ m.length := by
    exact (List.length_filter_le _ _).trans_eq List.length_range
  have hr : r.size ≤ d := (hs.2 (i, r) (by simp)).2
  have ht : small ((i, r) :: a, q) u (d + 1) k := by
    refine ⟨?_, fun e he => ?_⟩
    · have := hs.1
      simp only [List.length_cons] at *
      omega
    have h := hs.2 e (by simpa [or_left_comm, or_assoc, or_comm] using he)
    exact ⟨h.1, h.2.trans (by omega)⟩
  have h := discover_bound _ _ _ _ (r + 1) l ht (by
    have := size_add r 1
    by_cases h : r = 0
    · simp [h]
    have hpos : 0 < r.size := by
      by_contra! hn
      have := Nat.size_le.mp hn
      simp at this
      omega
    rw [Nat.size_one] at this
    omega) (by
      intro j hj
      exact Nat.size_le.mpr ((List.mem_range.mp (List.mem_filter.mp hj).1).trans_le
        (hu.trans Nat.lt_two_pow_self.le)))
  exact ⟨h.1.trans (Nat.add_le_add_left hl k), h.2⟩

private theorem search_bound (w : Matrix × Bool) (c : Search) (l : List ℕ) :
    bits (l.foldl (fun s _ => advance w.1 w.2 s) c) ≤
      40 * (bits w + bits c + bits l + 1) ^ 3 := by
  let u := bits c + w.1.length
  let N := bits w + bits c + bits l + 1
  have hw : w.1.length ≤ bits w := by
    apply (length_le_encode_list w.1).trans
    change bits w.1 ≤ bits (w.1, w.2)
    rw [bits_pair]
    omega
  have start : small c u (bits c) (bits c) := by
    have h : bits (c.1 ++ c.2) ≤ bits c := by
      change bits (c.1 ++ c.2) ≤ bits (c.1, c.2)
      rw [bits_append, bits_pair]
      omega
    refine ⟨by simpa using (length_le_encode_list _).trans h, fun e he => ?_⟩
    have h' := (bits_mem he).trans h
    rcases e with ⟨i, j⟩
    simp only [bits_pair, bits_nat] at h'
    dsimp [u]
    constructor <;> omega
  let run := fun xs : List ℕ => xs.foldl (fun s _ => advance w.1 w.2 s) c
  have inv (xs : List ℕ) : small (run xs) u (bits c + xs.length)
      (bits c + xs.length * w.1.length) := by
    induction xs using List.reverseRecOn with
    | nil => simpa [run] using start
    | append_singleton xs x ih =>
      simpa [run, List.foldl_append, Nat.add_mul, Nat.add_assoc] using
        advance_bound _ _ w.2 _ _ _ ih (show w.1.length ≤ u by unfold u; omega)
  have hn : l.length ≤ bits l := length_le_encode_list _
  have hk : (run l).1.length + (run l).2.length ≤ N * N := by
    apply (inv l).1.trans
    have := Nat.mul_le_mul (show l.length + 1 ≤ N by unfold N; omega)
      (show bits c + w.1.length ≤ N by unfold N; omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add] at this
    omega
  have hm (e : ℕ × ℕ) (he : e ∈ (run l).1 ++ (run l).2) : bits e ≤ 3 * N := by
    obtain ⟨ha, hb⟩ := (inv l).2 e he
    rcases e with ⟨v, d⟩
    rw [bits_pair, bits_nat, bits_nat]
    unfold u at ha
    unfold N
    dsimp at ha hb
    omega
  have h1 := bits_le (run l).1 (3 * N) fun e he => hm e (List.mem_append_left _ he)
  have h2 := bits_le (run l).2 (3 * N) fun e he => hm e (List.mem_append_right _ he)
  have hsum := Nat.mul_le_mul_left (2 * (3 * N) + 1) hk
  rw [Nat.mul_add] at hsum
  change bits ((run l).1, (run l).2) ≤ 40 * N ^ 3
  rw [bits_pair]
  have hn1 : 1 ≤ N := by unfold N; omega
  have hn2 := Nat.pow_le_pow_right hn1 (show 2 ≤ 3 by decide)
  have hn3 : 1 ≤ N ^ 3 := Nat.one_le_pow _ _ hn1
  ring_nf at h1 h2 hsum hn2 hn3 ⊢
  omega

private theorem poly_search :
    PolyRaw (fun x : Matrix × Bool × ℕ => search x.1 x.2.1 x.2.2) := by
  have h := polyFold (fun (w : Matrix × Bool) (s : Search) (_ : ℕ) => advance w.1 w.2 s)
    (PolyRaw.fst.comp polyAdvance) search_bound
  exact (((PolyRaw.fst.pair snd_fst).pair
    (PolyRaw.nil.pair (snd_snd.pair (PolyRaw.const 0)).singleton)).pair
    (PolyRaw.fst.comp rangeLength)).comp h

private theorem polyLabel : PolyRaw (fun p : Search × ℕ => label p.1 p.2) := by
  have hs : PolyRaw (fun s : Search => entries s) :=
    (PolyRaw.fst.comp polyReverse).append PolyRaw.snd
  have hf := polyFilter (fun (p : Search × ℕ) e => e.1 == p.2) (PolyRaw.fst.comp hs)
    (polyBEq snd_fst (PolyRaw.fst.comp PolyRaw.snd))
  exact (PolyRaw.listMap (f := fun _ e => e.2 + 1) hf (snd_snd.comp PolyRaw.succ)).comp
    (polyHeadD 0)

private abbrev Trace := Matrix × Search × ℕ

private theorem trace_bound (w : Trace) (p : ℕ × List ℕ) (l : List ℕ) :
    bits (l.foldl (traceNext w.1 w.2.1 w.2.2) p) ≤
      40 * (bits w + bits p + bits l + 1) ^ 3 := by
  have hw : w.1.length ≤ bits w := by
    apply (length_le_encode_list w.1).trans
    change bits w.1 ≤ _
    rcases w with ⟨m, s⟩
    simp only [bits_pair]
    omega
  have hn (xs : List ℕ) (h : ∀ x ∈ xs, x < w.1.length) : (xs.headD 0).size ≤ bits w := by
    cases xs with
    | nil => simp
    | cons x xs => exact Nat.size_le.mpr ((h x (by simp)).trans_le
        (hw.trans Nat.lt_two_pow_self.le))
  have h1 (q : ℕ × List ℕ) (i : ℕ) :
      bits (traceNext w.1 w.2.1 w.2.2 q i) ≤ bits q + 2 * bits w + 1 := by
    rcases q with ⟨v, vs⟩
    simp only [traceNext, bits_pair, bits_cons, bits_nat]
    have ht := hn ((adjacent w.1 false v).filter fun j => label w.2.1 j == w.2.2 - i)
      (fun _ hj => List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp hj).1).1)
    omega
  have h (q : ℕ × List ℕ) : bits (l.foldl (traceNext w.1 w.2.1 w.2.2) q) ≤
      bits q + (2 * bits w + 1) * l.length := by
    induction l generalizing q with
    | nil => simp
    | cons i l ih =>
      rw [List.foldl_cons, List.length_cons, Nat.mul_succ]
      apply (ih _).trans
      have := h1 q i
      omega
  have hl : l.length ≤ bits l := length_le_encode_list _
  apply (h p).trans
  apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ hl) _).trans
  ring_nf
  omega

private theorem poly_path : PolyRaw path := by
  have ht : PolyRaw (fun p : (Trace × (ℕ × List ℕ)) × ℕ =>
      traceNext p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2) := by
    have hw : PolyRaw (fun p : (Trace × (ℕ × List ℕ)) × ℕ => p.1.1) :=
      PolyRaw.fst.comp PolyRaw.fst
    have hp : PolyRaw (fun p : (Trace × (ℕ × List ℕ)) × ℕ => p.1.2) :=
      PolyRaw.fst.comp PolyRaw.snd
    have ha := ((hw.comp PolyRaw.fst).pair ((PolyRaw.const false).pair
      (hp.comp PolyRaw.fst))).comp polyAdjacent
    have hr := (hw.comp snd_snd).natSub PolyRaw.snd
    have hs := hw.comp snd_fst
    have ht' : PolyRaw (fun x : ((Trace × (ℕ × List ℕ)) × ℕ) × ℕ =>
        label x.1.1.1.2.1 x.2) := ((PolyRaw.fst.comp hs).pair PolyRaw.snd).comp polyLabel
    have ht'' : PolyRaw (fun x : ((Trace × (ℕ × List ℕ)) × ℕ) × ℕ =>
        x.1.1.1.2.2 - x.1.2) := PolyRaw.fst.comp hr
    have hf := polyFilter (fun (p : (Trace × (ℕ × List ℕ)) × ℕ) j =>
      label p.1.1.2.1 j == p.1.1.2.2 - p.2) ha (polyBEq ht' ht'')
    exact (hf.comp (polyHeadD 0)).pair ((hp.comp PolyRaw.fst).cons (hp.comp PolyRaw.snd))
  have hf := polyFold (fun w : Trace => traceNext w.1 w.2.1 w.2.2) ht trace_bound
  have hs : PolyRaw (fun m : Matrix => search m true 1) :=
    (PolyRaw.id.pair (PolyRaw.const (true, 1))).comp poly_search
  have hx := (hs.pair (PolyRaw.const 0)).comp polyLabel
  have hd := hx.natSub (PolyRaw.const 1)
  have hl := polyFilter (fun m i => decide (i < label (search m true 1) 0 - 1)) rangeLength
    ((PolyRaw.snd.pair (PolyRaw.fst.comp hd)).comp natLt)
  have hp := (((PolyRaw.id.pair (hs.pair hd)).pair (PolyRaw.const (0, []))).pair hl).comp hf
  exact (polyBEq hx (PolyRaw.const 0)).ite PolyRaw.nil
    (((hp.comp PolyRaw.fst).cons (hp.comp PolyRaw.snd)).comp polyReverse)

private theorem sum_size (l : List ℕ) : l.sum.size ≤ bits l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, bits_cons, bits_nat]
    have := size_add a l.sum
    omega

private theorem polySum : PolyRaw (fun l : List ℕ => l.sum) := by
  have hp : PolyRaw (fun p : ℕ × ℕ => p.1 + p.2) := PolyRaw.fst.natAdd PolyRaw.snd
  have h (c : ℕ) (l : List ℕ) : l.foldl (· + ·) c = c + l.sum := by
    induction l generalizing c with
    | nil => simp
    | cons a l ih => rw [List.foldl_cons, ih, List.sum_cons, Nat.add_assoc]
  have hf := PolyRaw.foldl hp Polynomial.X (fun c l => by
    rw [Polynomial.eval_X]
    change bits (l.foldl (· + ·) c) ≤ bits (c, l)
    rw [h, bits_nat, bits_pair, bits_nat]
    have := size_add c l.sum
    have := sum_size l
    omega)
  refine (((PolyRaw.const 0).pair PolyRaw.id).comp hf).congr fun l => ?_
  exact (h 0 l).trans (Nat.zero_add _)

private theorem polyMin {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun x => min (f x) (g x)) := by
  refine (((hf.pair hg).comp natLt).ite hf hg).congr fun x => ?_
  simp only [decide_eq_true_eq]
  split <;> omega

private theorem polyBottleneck : PolyRaw (fun p : ℕ × List ℕ => p.2.foldl min p.1) := by
  have h (c : ℕ) (l : List ℕ) : l.foldl min c ≤ c := by
    induction l generalizing c with
    | nil => exact le_rfl
    | cons a l ih => exact (ih (min c a)).trans (min_le_left _ _)
  exact PolyRaw.foldl (polyMin PolyRaw.fst PolyRaw.snd) Polynomial.X (fun c l => by
    rw [Polynomial.eval_X]
    change bits (l.foldl min c) ≤ bits (c, l)
    rw [bits_nat, bits_pair, bits_nat]
    have := Nat.size_le_size (h c l)
    omega)

private theorem polyUses {α : Type} [BitstringEncoding α] {l : α → Entries} {i j : α → ℕ}
    (hl : PolyRaw l) (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw (fun x => uses (l x) (i x) (j x)) := by
  have h := polyFilter (fun x e => (e.1 == i x) && (e.2 == j x)) hl
    (boolOp (· && ·) (polyBEq snd_fst (PolyRaw.fst.comp hi))
      (polyBEq snd_snd (PolyRaw.fst.comp hj)))
  exact h.comp PolyRaw.length

private theorem poly_update : PolyRaw (fun x : Matrix × Matrix => update x.1 x.2) := by
  have he : PolyRaw (fun p : Matrix × Matrix => (path p.2).zip (path p.2).tail) :=
    ((PolyRaw.snd.comp poly_path).pair ((PolyRaw.snd.comp poly_path).comp polyListTail)).comp
      PolyRaw.zip
  have hb : PolyRaw (fun p : Matrix × Matrix => p.1.flatten.sum * 2) :=
    ((PolyRaw.fst.comp PolyRaw.flatten).comp polySum).natMul (PolyRaw.const 2)
  have hs := PolyRaw.listMap (f := fun p e => cell p.2 e.1 e.2) he
    (polyCell (PolyRaw.fst.comp PolyRaw.snd) snd_fst snd_snd)
  have ha := (hb.pair hs).comp polyBottleneck
  have hv : PolyRaw (fun p : Matrix × Matrix => List.range p.1.length) :=
    PolyRaw.fst.comp rangeLength
  unfold update
  dsimp only
  apply PolyRaw.listMap hv
  apply PolyRaw.listMap (PolyRaw.fst.comp hv)
  have hp : PolyRaw (fun p : ((Matrix × Matrix) × ℕ) × ℕ => p.1.1) :=
    PolyRaw.fst.comp PolyRaw.fst
  have hi : PolyRaw (fun p : ((Matrix × Matrix) × ℕ) × ℕ => p.1.2) :=
    PolyRaw.fst.comp PolyRaw.snd
  have hx := hp.comp ha
  have hy := hp.comp he
  exact polyMin (hp.comp hb) (((polyCell (hp.comp PolyRaw.snd) hi PolyRaw.snd).natAdd
    (hx.natMul (polyUses hy PolyRaw.snd hi))).natSub (hx.natMul (polyUses hy hi PolyRaw.snd)))

private theorem flatten_bits (c : Matrix) : bits c.flatten ≤ bits c := by
  induction c with
  | nil => exact le_rfl
  | cons a c ih => rw [List.flatten_cons, bits_append, bits_cons]; omega

private theorem update_bound (c m : Matrix) : bits (update c m) ≤ 40 * (bits c + 1) ^ 3 := by
  let b := c.flatten.sum * 2
  have hb : b.size ≤ bits c + 1 := by
    have h := (sum_size c.flatten).trans (flatten_bits c)
    rw [show b = c.flatten.sum + c.flatten.sum by unfold b; omega]
    have := size_add c.flatten.sum c.flatten.sum
    omega
  have hlen : (update c m).length = c.length := by simp [update]
  have hr (r : List ℕ) (h : r ∈ update c m) : bits r ≤ (2 * (bits c + 1) + 1) * c.length := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    refine (bits_le _ (bits c + 1) ?_).trans_eq (by rw [List.length_map, List.length_range])
    intro e he
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
    rw [bits_nat]
    exact (Nat.size_le_size (min_le_left _ _)).trans hb
  apply (bits_le _ _ hr).trans
  rw [hlen]
  apply (Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (show c.length ≤ bits c from
      length_le_encode_list _))) 1)).trans
  apply (Nat.mul_le_mul_left _ (show c.length ≤ bits c from length_le_encode_list _)).trans
  ring_nf
  omega

private theorem poly_reachable : PolyRaw reachable := by
  have h := polyFold (fun (c m : Matrix) (_ : ℕ) => update c m)
    (PolyRaw.fst.comp poly_update) (by
      intro c m l
      cases l using List.reverseRecOn with
      | nil =>
        rw [List.foldl_nil]
        ring_nf
        omega
      | append_singleton l i =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        apply (update_bound _ _).trans
        exact Nat.mul_le_mul_left 40 (Nat.pow_le_pow_left (by omega) 3))
  have hv : PolyRaw (fun c : Matrix => List.range c.length) := rangeLength
  have hf := PolyRaw.listFlatMap (f := fun c _ => (List.range c.length).flatMap fun _ =>
    List.range c.length) hv (PolyRaw.listFlatMap (f := fun p _ => List.range p.1.length)
      (PolyRaw.fst.comp hv) ((PolyRaw.fst.comp PolyRaw.fst).comp hv))
  have hm := ((PolyRaw.id.pair PolyRaw.id).pair hf).comp h
  have hs := (hm.pair (PolyRaw.const (false, 0))).comp poly_search
  exact PolyRaw.listMap (f := fun _ (e : ℕ × ℕ) => e.1)
    ((hs.comp PolyRaw.fst).comp polyReverse) snd_fst

/-! ## Correspondence with Edmonds–Karp

Projection forgets only the proofs of the vertex bounds. The adjacency order is preserved,
so path reconstruction chooses the same first eligible successor in both representations.
-/

private def represents {n : ℕ} (c : Fin n → Fin n → ℕ) (f : Flow n) (m : Matrix) : Prop :=
  m.length = n ∧ ∀ i j : Fin n, (cell m i.val j.val : ℤ) = residualAmount c f i j

private abbrev FinSearch (n : ℕ) := List (Fin n × ℕ) × List (Fin n × ℕ)

private def projectEntry {n : ℕ} (e : Fin n × ℕ) : ℕ × ℕ := (e.1.val, e.2)

private def project {n : ℕ} (z : FinSearch n) : Search :=
  (z.1.map projectEntry, z.2.map projectEntry)

private def scanOne {n : ℕ} (d : ℕ) (z : FinSearch n) (v : Fin n) : FinSearch n :=
  if ((z.1.reverse ++ z.2).map Prod.fst).contains v then z
  else (z.1, z.2 ++ [(v, d)])

private def tick {n : ℕ} (g : DirectedAdjacency (Fin n)) (z : FinSearch n) : FinSearch n :=
  match z.2 with
  | [] => z
  | e :: q => (g.adjacency e.1).foldl (scanOne (e.2 + 1)) (e :: z.1, q)

private theorem scanOne_project {n : ℕ} (d : ℕ) (z : FinSearch n) (v : Fin n) :
    discover d (project z) v.val = project (scanOne d z v) := by
  have h : (((project z).1.reverse ++ (project z).2).map Prod.fst).contains v.val =
      ((z.1.reverse ++ z.2).map Prod.fst).contains v := by
    apply Bool.eq_iff_iff.mpr
    simp [project, ← List.map_reverse, ← List.map_append, List.map_map, projectEntry,
      Function.comp_def, Fin.val_inj]
  unfold discover scanOne
  rw [h]
  split <;> simp [project, projectEntry]

private theorem tick_project {n : ℕ} (m : Matrix) (back : Bool) (g : DirectedAdjacency (Fin n))
    (ha : ∀ i, (g.adjacency i).map Fin.val = adjacent m back i.val) (z : FinSearch n) :
    advance m back (project z) = project (tick g z) := by
  rcases z with ⟨a, _ | ⟨e, q⟩⟩
  · rfl
  change (adjacent m back e.1.val).foldl (discover (e.2 + 1)) (project (e :: a, q)) =
    project ((g.adjacency e.1).foldl (scanOne (e.2 + 1)) (e :: a, q))
  rw [← ha, List.foldl_map]
  exact List.foldl_hom project (scanOne_project (e.2 + 1))

private theorem search_spec {n : ℕ} (m : Matrix) (back : Bool) (v : Fin n)
    (g : DirectedAdjacency (Fin n)) (hv : g.vertices.map Fin.val = List.range m.length)
    (ha : ∀ i, (g.adjacency i).map Fin.val = adjacent m back i.val) :
    (search m back v.val).1.reverse.map Prod.fst = (bfs g v).order.map Fin.val ∧
    ∀ w, label (search m back v.val) w.val = (((bfs g v).distance w).map Nat.succ).getD 0 := by
  let start : FinSearch n := ([], [(v, 0)])
  let z := g.vertices.foldr (fun _ => tick g) start
  have hz : search m back v.val = project z := by
    unfold search z
    rw [← hv, List.foldl_map, List.foldr_const, ← List.foldl_const (tick g) start g.vertices]
    exact List.foldl_hom project (g₁ := fun s (_ : Fin n) => tick g s)
      (g₂ := fun s (_ : Fin n) => advance m back s) (init := start) (l := g.vertices)
      (fun x _ => tick_project m back g ha x)
  have hmodel : bfs g v = (⟨fun w => ((z.1.reverse ++ z.2).find? fun e => e.1 == w).map Prod.snd,
      z.1.reverse.map Prod.fst⟩ : BFSResult (Fin n)) := by
    rw [bfs_eq_bfsModel]
    unfold bfsModel
    let report := fun u : FinSearch n => (⟨fun w =>
      ((u.1.reverse ++ u.2).find? fun e => e.1 == w).map Prod.snd,
      u.1.reverse.map Prod.fst⟩ : BFSResult (Fin n))
    apply congrArg report
    unfold z
    congr 1
    funext _ u
    rcases u with ⟨a, _ | ⟨e, q⟩⟩ <;> rfl
  rw [hz, hmodel]
  constructor
  · simp [project, List.map_reverse, List.map_map, Function.comp_def, projectEntry]
  intro w
  have hp : (fun e : Fin n × ℕ => e.1.val == w.val) = (fun e => e.1 == w) := by
    funext e
    apply Bool.eq_iff_iff.mpr
    simp [Fin.val_inj]
  simp only [label, entries, project, ← List.map_reverse, ← List.map_append,
    List.headD_eq_head?_getD, List.head?_map, List.head?_filter, List.find?_map,
    Option.map_map, Function.comp_def, projectEntry, hp]

private theorem vertices_eq (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

private theorem adjacency_eq {n : ℕ} {c : Fin n → Fin n → ℕ} {f : Flow n} {m : Matrix}
    (hm : represents c f m) (i : Fin n) :
    ((residualGraph c f).adjacency i).map Fin.val = adjacent m false i.val := by
  unfold adjacent
  rw [hm.1, ← vertices_eq, List.filter_map]
  apply congrArg (List.map Fin.val)
  apply List.filter_congr
  intro j _
  apply Bool.eq_iff_iff.mpr
  have h := hm.2 i j
  unfold residualAmount at h
  simp only [Function.comp_apply, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  omega

private theorem transpose_eq {n : ℕ} {c : Fin n → Fin n → ℕ} {f : Flow n} {m : Matrix}
    (hm : represents c f m) (i : Fin n) :
    ((residualGraph c f).transpose.adjacency i).map Fin.val = adjacent m true i.val := by
  unfold adjacent
  rw [hm.1, ← vertices_eq, List.filter_map]
  apply congrArg (List.map Fin.val)
  apply List.filter_congr
  intro j _
  apply Bool.eq_iff_iff.mpr
  have h := hm.2 j i
  unfold residualAmount at h
  change decide (i ∈ (residualGraph c f).adjacency j) = true ↔ decide (0 < cell m j i.val) = true
  rw [decide_eq_true_eq, decide_eq_true_eq]
  change (residualGraph c f).Edge j i ↔ _
  rw [residualGraph_edge_iff]
  omega

private def finish (p : ℕ × List ℕ) : List ℕ := (p.1 :: p.2).reverse

private theorem trace_spec {n : ℕ} (g : DirectedAdjacency (Fin n)) (m : Matrix) (z : Search)
    (dist : Fin n → Option ℕ) (t : Fin n)
    (ha : ∀ i, (g.adjacency i).map Fin.val = adjacent m false i.val)
    (hd : ∀ i, label z i.val = ((dist i).map Nat.succ).getD 0)
    (d r i : ℕ) (hi : d = i + r) (u : Fin n) (acc : List ℕ) (p : List (Fin n))
    (hp : pathFromDistances g dist t r u = some p) :
    finish ((List.range' i r).foldl (traceNext m z d) (u.val, acc)) =
      acc.reverse ++ p.map Fin.val := by
  induction r generalizing i u acc p with
  | zero =>
    rw [pathFromDistances] at hp
    split at hp
    · cases hp
      simp [finish]
    · contradiction
  | succ r ih =>
    rw [pathFromDistances] at hp
    cases hx : (g.adjacency u).find? (fun j => dist j == some r) with
    | none => simp [hx] at hp
    | some v =>
      rw [hx] at hp
      cases ht : pathFromDistances g dist t r v with
      | none => simp [ht] at hp
      | some q =>
        simp only [ht, Option.map_some, Option.some.injEq] at hp
        subst p
        have hnext : traceNext m z d (u.val, acc) i = (v.val, u.val :: acc) := by
          have hpred : (fun j : Fin n => label z j.val == d - i) = (fun j => dist j == some r) := by
            funext j
            rw [hd, show d - i = r + 1 by omega]
            cases dist j <;> simp
          unfold traceNext
          simp only [← ha u, List.headD_eq_head?_getD, List.head?_filter, List.find?_map,
            Function.comp_def, hpred, hx, Option.map_some, Option.getD_some]
        rw [List.range'_succ, List.foldl_cons, hnext, ih (i + 1) (by omega) v _ q ht]
        simp

private theorem fuel_eq {n d : ℕ} (h : d ≤ n) :
    ((List.range n).filter fun i => decide (i < d)) = List.range' 0 d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.range_add, List.filter_append]
  have h1 : ((List.range d).filter fun i => decide (i < d)) = List.range d :=
    List.filter_eq_self.mpr fun i hi => decide_eq_true (List.mem_range.mp hi)
  have h2 : (((List.range k).map fun i => d + i).filter fun i => decide (i < d)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    simp
  rw [h1, h2, List.append_nil, List.range_eq_range']

private theorem path_spec {n : ℕ} (c : Fin n → Fin n → ℕ) (f : Flow n) (m : Matrix)
    (s t : Fin n) (hs : s.val = 0) (ht : t.val = 1) (hm : represents c f m) :
    path m = ((shortestPath (residualGraph c f) s t).getD []).map Fin.val := by
  let g := residualGraph c f
  let z := search m true t.val
  let dist := (bfs g.transpose t).distance
  have hv : g.transpose.vertices.map Fin.val = List.range m.length := by
    rw [hm.1]
    exact vertices_eq n
  have hd : ∀ i : Fin n, label z i.val = ((dist i).map Nat.succ).getD 0 :=
    (search_spec m true t g.transpose hv (transpose_eq hm)).2
  cases he : dist s with
  | none =>
    have hn : shortestPath g s t = none := by
      change (bfs g.transpose t).distance s = none at he
      simp [shortestPath, he]
    have h0 : label (search m true 1) 0 = 0 := by simpa [z, ht, hs, he] using hd s
    simp [path, h0, show shortestPath (residualGraph c f) s t = none from hn]
  | some d =>
    have hr : g.Reachable s t := DirectedAdjacency.reachable_transpose_iff.mp
      ((distance_present_iff_reachable g.transpose t s).mp ⟨d, he⟩)
    obtain ⟨p, hp⟩ := (shortestPath_present_iff_reachable g s t).mpr hr
    have hp' : pathFromDistances g dist t d s = some p := by
      change (bfs g.transpose t).distance s = some d at he
      simpa [shortestPath, he, dist] using hp
    have hl := (pathFromDistances_sound g dist t hp').2
    have hn := length_le_of_shortestPath hp
    have hd' : d ≤ m.length := by rw [hm.1]; omega
    have hx := trace_spec g m z dist t (adjacency_eq hm) hd d d 0 (by omega) s [] p hp'
    have h0 : label (search m true 1) 0 = d + 1 := by
      simpa [z, ht, hs, he] using hd s
    rw [show shortestPath (residualGraph c f) s t = some p from hp]
    simpa [path, h0, fuel_eq hd', finish, z, ht, hs] using hx

private theorem cell_bound (m : Matrix) (i j : ℕ) : cell m i j ≤ m.flatten.sum := by
  unfold cell
  cases h : m[i]? with
  | none => simp
  | some r =>
    simp only [Option.getD_some]
    cases h' : r[j]? with
    | none => simp
    | some a =>
      exact List.single_le_sum (fun _ _ => Nat.zero_le _) a (List.mem_flatten.mpr
        ⟨r, List.mem_of_getElem? h, List.mem_of_getElem? h'⟩)

private theorem residual_bound {n : ℕ} {c : Fin n → Fin n → ℕ} {f : Flow n} {a : Matrix}
    {s t : Fin n} (ha : represents c (zeroFlow n) a) (hf : IsFeasible c s t f) (i j : Fin n) :
    0 ≤ residualAmount c f i j ∧ residualAmount c f i j ≤ (↑(a.flatten.sum * 2 : ℕ) : ℤ) := by
  have h (u v : Fin n) : c u v ≤ a.flatten.sum := by
    have hh := ha.2 u v
    simp only [residualAmount, zeroFlow, sub_zero, Nat.cast_inj] at hh
    rw [← hh]
    exact cell_bound _ _ _
  have := h i j
  have := h j i
  have := hf.capacity_bounds i j
  unfold residualAmount
  omega

private def trail {n : ℕ} (p : List (Fin n)) : Entries :=
  (p.map Fin.val).zip (p.map Fin.val).tail

private theorem trail_cons {n : ℕ} (u v : Fin n) (p : List (Fin n)) :
    trail (u :: v :: p) = (u.val, v.val) :: trail (v :: p) := rfl

private theorem uses_delta {n : ℕ} (p : List (Fin n)) (i j : Fin n) :
    (uses (trail p) i.val j.val : ℤ) - uses (trail p) j.val i.val = edgeDelta p i j := by
  induction p with
  | nil => simp [uses, trail, edgeDelta]
  | cons u p ih =>
    cases p with
    | nil => simp [uses, trail, edgeDelta]
    | cons v p =>
      rw [trail_cons, edgeDelta]
      unfold uses at *
      simp only [List.filter_cons, Bool.and_eq_true, beq_iff_eq, Fin.val_inj, localDelta]
      split_ifs <;> (try simp only [List.length_cons, Nat.cast_add, Nat.cast_one]) <;> grind

private def bottleneck (m : Matrix) (b : ℕ) (es : Entries) : ℕ :=
  (es.map fun e => cell m e.1 e.2).foldl min b

private theorem bottleneck_spec {n : ℕ} {c : Fin n → Fin n → ℕ} {f : Flow n} {m : Matrix}
    (hm : represents c f m) (p : List (Fin n)) (u v : Fin n) (b : ℕ) :
    (bottleneck m b (trail (u :: v :: p)) : ℤ) =
      min (b : ℤ) (pathBottleneck c f (u :: v :: p)) := by
  induction p generalizing u v b with
  | nil =>
    change ((min b (cell m u.val v.val) : ℕ) : ℤ) = _
    rw [Nat.cast_min, hm.2, pathBottleneck]
  | cons w p ih =>
    change (bottleneck m (min b (cell m u.val v.val)) (trail (v :: w :: p)) : ℤ) = _
    rw [ih, Nat.cast_min, hm.2, pathBottleneck, min_assoc]

private theorem step_amount {n : ℕ} {c : Fin n → Fin n → ℕ} {f : Flow n} {a m : Matrix}
    {s t : Fin n} (ha : represents c (zeroFlow n) a) (hf : IsFeasible c s t f)
    (hm : represents c f m) (p : List (Fin n)) (i j : Fin n) :
    (bottleneck m (a.flatten.sum * 2) (trail p) : ℤ) * edgeDelta p i j =
      pathBottleneck c f p * edgeDelta p i j := by
  rcases p with _ | ⟨u, _ | ⟨v, p⟩⟩
  · simp [edgeDelta]
  · simp [edgeDelta]
  rw [bottleneck_spec hm, min_eq_right]
  apply le_trans _ (residual_bound ha hf u v).2
  cases p with
  | nil => exact le_rfl
  | cons w p => rw [pathBottleneck]; exact min_le_left _ _

private theorem update_spec {n : ℕ} (c : Fin n → Fin n → ℕ) (f : Flow n) (a m : Matrix)
    (s t : Fin n) (hs : s.val = 0) (ht : t.val = 1) (hf : IsFeasible c s t f)
    (ha : represents c (zeroFlow n) a) (hm : represents c f m) :
    IsFeasible c s t (step c s t f) ∧ represents c (step c s t f) (update a m) := by
  have hf' : IsFeasible c s t (step c s t f) := by
    unfold step
    cases h : shortestPath (residualGraph c f) s t with
    | none => exact hf
    | some p => exact augment_pathBottleneck_feasible c s t f hf p (shortestPath_sound h).1
  refine ⟨hf', by simpa [update] using ha.1, fun i j => ?_⟩
  let es := (path m).zip (path m).tail
  let b := a.flatten.sum * 2
  let d := bottleneck m b es
  have he : step c s t f i j = f i j + (d : ℤ) *
      ((uses es i.val j.val : ℤ) - uses es j.val i.val) := by
    unfold step d es b
    rw [path_spec c f m s t hs ht hm]
    cases h : shortestPath (residualGraph c f) s t with
    | none => simp [uses]
    | some p =>
      change augment f p (pathBottleneck c f p) i j = f i j +
        (bottleneck m (a.flatten.sum * 2) (trail p) : ℤ) *
          ((uses (trail p) i.val j.val : ℤ) - uses (trail p) j.val i.val)
      rw [uses_delta, step_amount ha hf hm]
      rfl
  have hi : i.val < a.length := by rw [ha.1]; exact i.isLt
  have hj : j.val < a.length := by rw [ha.1]; exact j.isLt
  have hu : cell (update a m) i.val j.val =
      min b (cell m i.val j.val + d * uses es j.val i.val - d * uses es i.val j.val) := by
    unfold cell update
    simp only [List.getElem?_map, List.getElem?_range hi, List.getElem?_range hj,
      Option.map_some, Option.getD_some]
    rfl
  rw [hu]
  have hm' := hm.2 i j
  have hb := residual_bound ha hf' i j
  rw [mul_sub, ← Nat.cast_mul, ← Nat.cast_mul] at he
  unfold residualAmount at hm' hb ⊢
  unfold b
  omega

private theorem cubic_flow {n : ℕ} (c : Fin n → Fin n → ℕ) (s t : Fin n) (st : s ≠ t) :
    (step c s t)^[n ^ 3] (zeroFlow n) = edmondsKarp c s t := by
  have iter (f : Flow n) (m : ℕ) : run c s t m f = (step c s t)^[m] f := by
    induction m generalizing f with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply, ← ih]
      cases hp : shortestPath (residualGraph c f) s t with
      | none =>
        have hs : step c s t f = f := by simp [step, hp]
        rw [hs, run_eq_of_no_path c s t f hp, run_eq_of_no_path c s t f hp]
      | some p => simp [step, run, st, hp]
  let F := fun i => (step c s t)^[i] (zeroFlow n)
  have stop (i : ℕ) (hi : ¬(residualGraph c (F i)).Reachable s t) (j : ℕ) (hj : i ≤ j) :
      F j = F i := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
    unfold F
    rw [Nat.add_comm, Function.iterate_add_apply, ← iter]
    exact run_eq_of_no_path c s t _ ((shortestPath_eq_none_iff_not_reachable _ _ _).mpr hi) r
  obtain ⟨i, hi, hs⟩ := exists_not_reachable_iterate_step (capacity := c) st (zeroFlow n)
  have hx := edmondsKarp_no_augmenting_path c st
  rw [edmondsKarp, ite_eq_right st, iter] at hx ⊢
  rcases le_total (sourceCapacity c s + 1) (n ^ 3) with h | h
  · exact stop _ hx _ h
  · have hle : i ≤ n ^ 3 := by omega
    exact (stop i hs _ hle).trans (stop i hs _ (hle.trans h)).symm

private theorem reachable_spec {n : ℕ} (c : Fin n → Fin n → ℕ) (a : Matrix)
    (s t : Fin n) (hs : s.val = 0) (ht : t.val = 1) (ha : represents c (zeroFlow n) a) :
    ∀ i : Fin n, i.val ∈ reachable a ↔ i ∈ residualCut c (edmondsKarp c s t) s := by
  let F := fun r => (step c s t)^[r] (zeroFlow n)
  let M := fun r => (update a)^[r] a
  have h (r : ℕ) : IsFeasible c s t (F r) ∧ represents c (F r) (M r) := by
    induction r with
    | zero => exact ⟨zeroFlow_feasible _ _ _, ha⟩
    | succ r ih =>
      unfold F M
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact update_spec _ _ _ _ _ _ hs ht ih.1 ha ih.2
  have hst : s ≠ t := by intro h; subst t; omega
  have hm : represents c (edmondsKarp c s t) (M (n ^ 3)) := by
    rw [← cubic_flow _ _ _ hst]
    exact (h _).2
  have hv : (residualGraph c (edmondsKarp c s t)).vertices.map Fin.val =
      List.range (M (n ^ 3)).length := by rw [hm.1]; exact vertices_eq _
  have hr := (search_spec _ false s _ hv (adjacency_eq hm)).1
  rw [hs] at hr
  let vs := List.range a.length
  have hlen : (vs.flatMap fun _ => vs.flatMap fun _ => vs).length = n ^ 3 := by
    simp [List.length_flatMap, List.map_const', List.sum_replicate, vs, ha.1]
    ring
  intro i
  unfold reachable
  dsimp only
  rw [List.foldl_const, hlen]
  change i.val ∈ (search (M (n ^ 3)) false 0).1.reverse.map Prod.fst ↔ _
  rw [hr]
  simp [residualCut, Fin.val_inj]

/-! ## Weighted partitions -/

private abbrev Edges := List (List ℕ × ℕ)
private abbrev Instance := ℕ × Edges × ℕ
private abbrev Arcs := List (ℕ × ℕ × ℕ)

private def valid (v : List ℕ) (es : Edges) : Prop := ∀ e ∈ es, ∀ i ∈ e.1, i ∈ v

private def cost (es : Edges) (f : ℕ → ℕ) : ℕ :=
  ((es.filter fun e => e.1.any fun i => e.1.any fun j => !(f i == f j)).map Prod.snd).sum

private theorem cost_const (es : Edges) (u : ℕ) : cost es (fun _ => u) = 0 := by
  unfold cost
  rw [List.filter_eq_nil_iff.mpr (by simp)]
  rfl

private def feasible (k : ℕ) (v : List ℕ) (es : Edges) (b : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i ∈ v, f i < k) ∧ (∀ j < k, ∃ i ∈ v, f i = j) ∧ cost es f ≤ b

private def cut (es : Edges) (x : List ℕ) : ℕ := cost es fun i => (x.contains i).toNat

private def outside (es : Edges) (x : List ℕ) : Edges :=
  es.filter fun e => !(e.1.any fun i => x.contains i)

private def rest (v x : List ℕ) : List ℕ := v.filter fun i => !(x.contains i)

private def separates (v a b x : List ℕ) : Prop :=
  x ⊆ v ∧ a ⊆ x ∧ ∀ i ∈ b, i ∉ x

private def best (v : List ℕ) (es : Edges) (a b x : List ℕ) : Prop :=
  separates v a b x ∧ x.Nodup ∧ ∀ y : List ℕ, y.Nodup → separates v a b y →
    cut es x < cut es y ∨ (cut es x = cut es y ∧ y.length ≤ x.length)

private def anchors (v a b : List ℕ) : Prop :=
  a ≠ [] ∧ b ≠ [] ∧ a ⊆ v ∧ b ⊆ v ∧ ∀ i ∈ a, i ∉ b

private def mixed (e : List ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ i ∈ e, ∃ j ∈ e, f i ≠ f j

private def crosses (e x : List ℕ) : Prop :=
  (∃ i ∈ e, i ∈ x) ∧ (∃ j ∈ e, j ∉ x)

open Classical in
private theorem cost_cons (e : List ℕ × ℕ) (es : Edges) (f : ℕ → ℕ) :
    cost (e :: es) f = (if mixed e.1 f then e.2 else 0) + cost es f := by
  unfold cost
  rw [List.filter_cons]
  have hp : (e.1.any fun i => e.1.any fun j => !(f i == f j)) = true ↔ mixed e.1 f := by
    simp [mixed]
  by_cases h : mixed e.1 f <;> simp only [hp, h, ↓reduceIte, List.map_cons, List.sum_cons,
    zero_add]

private theorem mixed_mark (e x : List ℕ) :
    mixed e (fun i => (x.contains i).toNat) ↔ crosses e x := by
  constructor
  · rintro ⟨i, hi, j, hj, h⟩
    by_cases h₁ : i ∈ x <;> by_cases h₂ : j ∈ x <;> simp [h₁, h₂] at h
    · exact ⟨⟨i, hi, h₁⟩, ⟨j, hj, h₂⟩⟩
    · exact ⟨⟨j, hj, h₂⟩, ⟨i, hi, h₁⟩⟩
  · rintro ⟨⟨i, hi, h₁⟩, ⟨j, hj, h₂⟩⟩
    exact ⟨i, hi, j, hj, by simp [h₁, h₂]⟩

open Classical in
private theorem cut_cons (e : List ℕ × ℕ) (es : Edges) (x : List ℕ) :
    cut (e :: es) x = (if crosses e.1 x then e.2 else 0) + cut es x := by
  simp only [cut, cost_cons, mixed_mark]

private def paint (x : List ℕ) (f : ℕ → ℕ) (i : ℕ) := if i ∈ x then 0 else f i + 1

private theorem cost_paint (es : Edges) (x : List ℕ) (f : ℕ → ℕ) :
    cost es (paint x f) = cut es x + cost (outside es x) f := by
  classical
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [cost_cons, cut_cons, ih]
    have ho : outside (e :: es) x =
        if ∃ i ∈ e.1, i ∈ x then outside es x else e :: outside es x := by
      simp [outside, List.filter_cons, List.any_eq_false]
      split_ifs <;> grind
    rw [ho]
    by_cases h : ∃ i ∈ e.1, i ∈ x
    · have hm : mixed e.1 (paint x f) ↔ crosses e.1 x := by
        refine ⟨?_, ?_⟩
        · rintro ⟨i, hi, j, hj, hn⟩
          refine ⟨h, ?_⟩
          by_contra! hall
          simp [paint, hall _ hi, hall _ hj] at hn
        · rintro ⟨⟨i, hi, h₁⟩, ⟨j, hj, h₂⟩⟩
          exact ⟨i, hi, j, hj, by simp [paint, h₁, h₂]⟩
      simp only [hm, h, ↓reduceIte, Nat.add_assoc]
    · have hn : ∀ i ∈ e.1, i ∉ x := fun i hi h' => h ⟨i, hi, h'⟩
      have hm : mixed e.1 (paint x f) ↔ mixed e.1 f := by
        exact exists_congr fun i => and_congr_right fun hi => exists_congr fun j =>
          and_congr_right fun hj => by simp [paint, hn i hi, hn j hj]
      have hx : ¬crosses e.1 x := fun hx => h hx.1
      rw [ite_eq_right h, ite_eq_right hx, cost_cons, if_congr hm rfl rfl]
      omega

private theorem cut_submodular (es : Edges) (p x : List ℕ) :
    cut es (p.filter x.contains) + cut es (p ++ x) ≤ cut es p + cut es x := by
  classical
  induction es with
  | nil => exact le_rfl
  | cons e es ih =>
    rw [cut_cons, cut_cons, cut_cons, cut_cons]
    have h₁ : crosses e.1 (p.filter x.contains) → crosses e.1 p ∨ crosses e.1 x := by
      simp only [crosses, List.mem_filter, List.contains_iff_mem]
      grind
    have h₂ : crosses e.1 (p ++ x) → crosses e.1 p ∨ crosses e.1 x := by
      simp only [crosses, List.mem_append]
      grind
    have h₃ : crosses e.1 (p.filter x.contains) → crosses e.1 (p ++ x) →
        crosses e.1 p ∧ crosses e.1 x := by
      simp only [crosses, List.mem_filter, List.contains_iff_mem, List.mem_append]
      grind
    split_ifs <;> grind

/-! ## Bounded separating sets

A minimal set of designated vertices cannot have $2k-2$ members. Each omitted
vertex would give a cheaper cut. Count the cuts crossing one edge using the set of
indices missing at each of its vertices. Thresholds starting at three leave room for
two partitions, each with a separate part for half of the singleton profiles.
-/

section Anchors

private def parts (k : ℕ) (v : List ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i ∈ v, f i < k) ∧ (∀ j < k, ∃ i ∈ v, f i = j)

private def profile (r : ℕ) (X : ℕ → List ℕ) (u : ℕ) :=
  (Finset.range r).filter fun i => u ∉ X i

private def level (v : List ℕ) (J : ℕ → Finset ℕ) (t : ℕ) :=
  v.filter fun u => decide ((J u).card < t)

open Classical in
private noncomputable def colour (m start : ℕ) (s : Finset ℕ) : ℕ :=
  if h : ∃ i < m, s = {start + i} then h.choose + 1 else 0

private theorem colour_singleton (m start i : ℕ) (hi : i < m) :
    colour m start {start + i} = i + 1 := by
  have h : ∃ j < m, ({start + i} : Finset ℕ) = {start + j} := ⟨i, hi, rfl⟩
  unfold colour
  rw [dite_eq_left h]
  have he : i = h.choose := Nat.add_left_cancel (Finset.singleton_inj.mp h.choose_spec.2)
  exact congrArg Nat.succ he.symm

private theorem colour_parts {m : ℕ} {v : List ℕ} {J : ℕ → Finset ℕ} (start : ℕ)
    (hz : ∃ u ∈ v, 2 ≤ (J u).card)
    (hs : ∀ i < m, ∃ u ∈ v, J u = {start + i}) :
    parts (m + 1) v (fun u => colour m start (J u)) := by
  simp only [parts]
  constructor
  · intro u _
    unfold colour
    split
    next h => exact Nat.succ_lt_succ h.choose_spec.1
    · omega
  · rintro (_ | i) hi
    · obtain ⟨u, hu, h⟩ := hz
      refine ⟨u, hu, ?_⟩
      unfold colour
      split
      next h' => rw [h'.choose_spec.2, Finset.card_singleton] at h; omega
      · rfl
    · obtain ⟨u, hu, h⟩ := hs i (by omega)
      exact ⟨u, hu, by rw [h, colour_singleton _ _ _ (by omega)]⟩

private theorem singleton_of_mixed {e : List ℕ} {J : ℕ → Finset ℕ} {m start : ℕ}
    (h : mixed e fun u => colour m start (J u)) :
    ∃ i < m, ∃ u ∈ e, J u = {start + i} := by
  obtain ⟨u, hu, w, hw, hne⟩ := h
  by_contra! hn
  have h (a : ℕ) (ha : a ∈ e) : colour m start (J a) = 0 := by
    unfold colour
    exact dite_eq_right fun ⟨i, hi, h⟩ => hn i hi a ha h
  exact hne ((h _ hu).trans (h _ hw).symm)

open Classical in
private noncomputable def flag (p : Prop) := if p then (1 : ℕ) else 0

open Classical in
private theorem edge_budget (e v : List ℕ) (k : ℕ) (X : ℕ → List ℕ) (he : e ⊆ v) :
    let r := 2 * k + 2
    let J := profile r X
    flag (mixed e fun u => colour (k + 1) 0 (J u)) +
      flag (mixed e fun u => colour (k + 1) (k + 1) (J u)) +
      ((Finset.Icc 3 r).filter fun t => crosses e (level v J t)).card ≤
      ((Finset.range r).filter fun i => crosses e (X i)).card := by
  let r := 2 * k + 2
  let J := profile r X
  let U := (Finset.range r).filter fun i => ∃ u ∈ e, i ∈ J u
  let I := U.filter fun i => ∀ u ∈ e, i ∈ J u
  have hI : I ⊆ U := Finset.filter_subset _ _
  have low (u : ℕ) (h : u ∈ e) : I ⊆ J u := fun _ hi => (Finset.mem_filter.mp hi).2 u h
  have high (u : ℕ) (h : u ∈ e) : J u ⊆ U := fun i hi =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, u, h, hi⟩
  have hc : ((Finset.range r).filter fun i => crosses e (X i)) = U \ I := by
    ext i
    simp only [I, U, J, profile, crosses, Finset.mem_sdiff, Finset.mem_filter]
    grind
  have ht : ((Finset.Icc 3 r).filter fun t => crosses e (level v J t)) ⊆
      Finset.Icc (max 2 I.card + 1) U.card := by
    intro t ht
    obtain ⟨ht, ⟨u, hu, hu'⟩, ⟨w, hw, hw'⟩⟩ := Finset.mem_filter.mp ht
    have ht3 := (Finset.mem_Icc.mp ht).1
    have hi := Finset.card_le_card (low u hu)
    have hj := Finset.card_le_card (high w hw)
    simp only [level, List.mem_filter, decide_eq_true_eq] at hu' hw'
    have hn : ¬ (J w).card < t := fun h => hw' ⟨he hw, h⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have ht' := Finset.card_le_card ht
  rw [Nat.card_Icc] at ht'
  have mix (s : ℕ) (h : mixed e fun u => colour (k + 1) s (J u)) :
      I.card ≤ 1 ∧ I.card < U.card := by
    obtain ⟨i, _, u, hu, hj⟩ := singleton_of_mixed h
    have hi := Finset.card_le_card (low u hu)
    rw [hj, Finset.card_singleton] at hi
    refine ⟨hi, Finset.card_lt_card ⟨hI, ?_⟩⟩
    intro hsub
    obtain ⟨x, hx, y, hy, hne⟩ := h
    have eq (z : ℕ) (hz : z ∈ e) : J z = I :=
      Finset.Subset.antisymm ((high _ hz).trans hsub) (low _ hz)
    exact hne (congrArg (colour (k + 1) s) ((eq x hx).trans (eq y hy).symm))
  have both (hl : mixed e fun u => colour (k + 1) 0 (J u))
      (hr : mixed e fun u => colour (k + 1) (k + 1) (J u)) : I.card = 0 ∧ 2 ≤ U.card := by
    obtain ⟨i, hi, u, hu, he₁⟩ := singleton_of_mixed hl
    obtain ⟨j, _, w, hw, he₂⟩ := singleton_of_mixed hr
    have hne : 0 + i ≠ k + 1 + j := by omega
    have h₁ := low u hu
    have h₂ := low w hw
    have h₃ := high u hu
    have h₄ := high w hw
    rw [he₁] at h₁ h₃
    rw [he₂] at h₂ h₄
    have hi0 : I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha =>
      hne ((Finset.mem_singleton.mp (h₁ ha)).symm.trans (Finset.mem_singleton.mp (h₂ ha)))
    have hsub : ({0 + i, k + 1 + j} : Finset ℕ) ⊆ U :=
      Finset.insert_subset (Finset.singleton_subset_iff.mp h₃) h₄
    have hne' : i ≠ k + 1 + j := by omega
    exact ⟨by simp [hi0], by simpa [hne'] using Finset.card_le_card hsub⟩
  dsimp only
  rw [hc, Finset.card_sdiff_of_subset hI]
  change flag (mixed e fun u => colour (k + 1) 0 (J u)) +
      flag (mixed e fun u => colour (k + 1) (k + 1) (J u)) +
      ((Finset.Icc 3 r).filter fun t => crosses e (level v J t)).card ≤ _
  unfold flag
  split_ifs with h₁ h₂ h₂
  · have := both h₁ h₂; omega
  · have := mix _ h₁; omega
  · have := mix _ h₂; omega
  · omega

private theorem family_budget (es : Edges) (v : List ℕ) (k : ℕ) (X : ℕ → List ℕ)
    (he : valid v es) :
    let r := 2 * k + 2
    let J := profile r X
    cost es (fun u => colour (k + 1) 0 (J u)) + cost es (fun u => colour (k + 1) (k + 1) (J u)) +
      (∑ t ∈ Finset.Icc 3 r, cut es (level v J t)) ≤ ∑ i ∈ Finset.range r, cut es (X i) := by
  classical
  let r := 2 * k + 2
  let J := profile r X
  let f := fun u => colour (k + 1) 0 (J u)
  let g := fun u => colour (k + 1) (k + 1) (J u)
  change cost es f + cost es g + (∑ t ∈ Finset.Icc 3 r, cut es (level v J t)) ≤
    ∑ i ∈ Finset.range r, cut es (X i)
  induction es with
  | nil => simp [cost, cut]
  | cons e es ih =>
    have ht := ih (fun a h => he a (List.mem_cons_of_mem _ h))
    have hb := edge_budget e.1 v k X (fun i hi => he e (by simp) i hi)
    have hsum (s : Finset ℕ) (q : ℕ → List ℕ) :
        (∑ i ∈ s, cut (e :: es) (q i)) =
          (s.filter fun i => crosses e.1 (q i)).card * e.2 + ∑ i ∈ s, cut es (q i) := by
      simp only [cut_cons, Finset.sum_add_distrib, ← Finset.sum_filter,
        Finset.sum_const, smul_eq_mul]
    rw [cost_cons, cost_cons, hsum _ (level v J), hsum _ X]
    have hw := Nat.mul_le_mul_right e.2 hb
    change (flag (mixed e.1 f) + flag (mixed e.1 g) +
      ((Finset.Icc 3 r).filter fun t => crosses e.1 (level v J t)).card) * e.2 ≤
      ((Finset.range r).filter fun i => crosses e.1 (X i)).card * e.2 at hw
    simp only [Nat.add_mul, flag, ite_mul, one_mul, zero_mul] at hw
    omega

private def forces (v : List ℕ) (es : Edges) (t : List ℕ) (c : ℕ) (a : Finset ℕ) :=
  ∀ x : List ℕ, separates v a.toList t x → c ≤ cut es x

private theorem no_family (k : ℕ) (v : List ℕ) (es : Edges) (t : List ℕ) (c : ℕ)
    (a : Finset ℕ) (he : valid v es) (ha : a.toList ⊆ v) (ht : t ⊆ v) (hne : t ≠ [])
    (hf : forces v es t c a) (hopt : ∀ f, parts (k + 2) v f → c ≤ cost es f)
    (A : ℕ → ℕ) (X : ℕ → List ℕ)
    (hA : ∀ i < 2 * k + 2, A i ∈ a)
    (hinj : ∀ i < 2 * k + 2, ∀ j < 2 * k + 2, A i = A j → i = j)
    (hX : ∀ i < 2 * k + 2, separates v (a.erase (A i)).toList t (X i) ∧
      cut es (X i) < c) : False := by
  let r := 2 * k + 2
  let J := profile r X
  have ham (i : ℕ) (hi : i < r) : A i ∉ X i := by
    obtain ⟨⟨hv, h, hx⟩, hc⟩ := hX i hi
    intro hm
    apply Nat.not_le_of_gt hc
    apply hf _ ⟨hv, ?_, hx⟩
    intro u hu
    by_cases heq : u = A i
    · exact heq.symm ▸ hm
    · exact h (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨heq, Finset.mem_toList.mp hu⟩))
  have hat (u : ℕ) (hu : u ∈ a) (i : ℕ) (hi : i ∈ J u) : u = A i := by
    obtain ⟨h, hx⟩ := Finset.mem_filter.mp hi
    by_contra hm
    exact hx ((hX i (Finset.mem_range.mp h)).1.2.1
      (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hm, hu⟩)))
  have hs (i : ℕ) (hi : i < r) : J (A i) = {i} := by
    ext j
    rw [Finset.mem_singleton]
    refine ⟨fun hj => (hinj i hi j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      (hat _ (hA i hi) j hj)).symm, ?_⟩
    intro hji
    subst j
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ham i hi⟩
  have hsmall (u : ℕ) (hu : u ∈ a) : (J u).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact hinj i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) j
      (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) ((hat u hu i hi).symm.trans (hat u hu j hj))
  have hbig (u : ℕ) (hu : u ∈ t) : (J u).card = r := by
    have h : J u = Finset.range r := by
      exact Finset.filter_eq_self.mpr fun i hi => (hX i (Finset.mem_range.mp hi)).1.2.2 _ hu
    rw [h, Finset.card_range]
  have hz : ∃ u ∈ v, 2 ≤ (J u).card := by
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil t hne
    exact ⟨u, ht hu, by rw [hbig u hu]; unfold r; omega⟩
  have part (s : ℕ) (h : s ≤ k + 1) : c ≤ cost es (fun u => colour (k + 1) s (J u)) := by
    apply hopt
    apply colour_parts _ hz
    intro i hi
    have hlt : s + i < r := by unfold r; omega
    exact ⟨A (s + i), ha (Finset.mem_toList.mpr (hA _ hlt)), hs _ hlt⟩
  have levels : (∑ _i ∈ Finset.Icc 3 r, c) ≤ ∑ i ∈ Finset.Icc 3 r, cut es (level v J i) := by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hi, hi'⟩ := Finset.mem_Icc.mp hi
    apply hf
    refine ⟨fun _ h => (List.mem_filter.mp h).1, ?_, ?_⟩
    · intro u hu
      have := hsmall u (Finset.mem_toList.mp hu)
      exact List.mem_filter.mpr ⟨ha hu, decide_eq_true (by omega)⟩
    · intro u hu h
      have hh := of_decide_eq_true (List.mem_filter.mp h).2
      have := hbig u hu
      omega
  have upper : (∑ i ∈ Finset.range r, cut es (X i)) < ∑ _i ∈ Finset.range r, c := by
    apply Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by unfold r; omega)⟩
    exact fun i hi => (hX i (Finset.mem_range.mp hi)).2
  rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, show r + 1 - 3 = 2 * k by unfold r; omega]
    at levels
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul,
    show r * c = 2 * k * c + 2 * c by unfold r; ring] at upper
  have hl := part 0 (by omega)
  have hr := part (k + 1) le_rfl
  have hb := family_budget es v k X he
  have htotal := (Nat.add_le_add (Nat.add_le_add hl hr) levels).trans_lt (hb.trans_lt upper)
  omega

private theorem small_anchors (k : ℕ) (v : List ℕ) (es : Edges) (p t : List ℕ)
    (he : valid v es) (ha : anchors v p t) (hp : forces v es t (cut es p) p.toFinset)
    (hopt : ∀ f, parts (k + 2) v f → cut es p ≤ cost es f) :
    ∃ a : Finset ℕ, a.Nonempty ∧ a.toList ⊆ p ∧ forces v es t (cut es p) a ∧
      a.card ≤ 2 * k + 1 := by
  classical
  let good := p.toFinset.powerset.filter fun a => a.Nonempty ∧ forces v es t (cut es p) a
  have hm : p.toFinset ∈ good := by
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil p ha.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl),
      ⟨i, List.mem_toFinset.mpr hi⟩, hp⟩
  obtain ⟨a, hag, hmin⟩ := Finset.exists_min_image good Finset.card ⟨_, hm⟩
  obtain ⟨has, hne, hf⟩ := Finset.mem_filter.mp hag
  have hsub := Finset.mem_powerset.mp has
  have hap : a.toList ⊆ p := fun _ h => List.mem_toFinset.mp (hsub (Finset.mem_toList.mp h))
  refine ⟨a, hne, hap, hf, ?_⟩
  by_contra! hlarge
  let r := 2 * k + 2
  have hlen : r ≤ a.toList.length := by rw [Finset.length_toList]; unfold r; omega
  let A := fun i : ℕ => a.toList[i]?.getD 0
  have hget (i : ℕ) (hi : i < r) : A i = a.toList.get ⟨i, hi.trans_le hlen⟩ := by
    simp [A, List.getElem?_eq_getElem (hi.trans_le hlen)]
  have hA (i : ℕ) (hi : i < r) : A i ∈ a := by
    rw [hget _ hi]
    exact Finset.mem_toList.mp (List.get_mem _ _)
  have hinj (i : ℕ) (hi : i < r) (j : ℕ) (hj : j < r) (h : A i = A j) : i = j := by
    rw [hget i hi, hget j hj] at h
    exact congrArg Fin.val (List.nodup_iff_injective_get.mp a.nodup_toList h)
  have exists_cut (i : ℕ) : ∃ x, i < r → separates v (a.erase (A i)).toList t x ∧
      cut es x < cut es p := by
    by_cases hi : i < r
    · have hc := Finset.card_erase_of_mem (hA i hi)
      have hnot : ¬forces v es t (cut es p) (a.erase (A i)) := by
        intro hx
        have hg : a.erase (A i) ∈ good := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hsub),
            Finset.card_pos.mp (by omega), hx⟩
        have := hmin _ hg
        omega
      unfold forces at hnot
      push Not at hnot
      obtain ⟨x, hsep, hlt⟩ := hnot
      exact ⟨x, fun _ => ⟨hsep, hlt⟩⟩
    · exact ⟨[], fun h => (hi h).elim⟩
  choose X hX using exists_cut
  exact no_family k v es t (cut es p) a he (List.Subset.trans hap ha.2.2.1) ha.2.2.2.1 ha.2.1 hf
    hopt A X hA hinj hX

private def zeroes (v : List ℕ) (f : ℕ → ℕ) := v.filter fun i => f i == 0

private theorem optimum (k : ℕ) (v : List ℕ) (es : Edges) (b : ℕ) (h : feasible k v es b) :
    ∃ f, parts k v f ∧ cost es f ≤ b ∧ (∀ g, parts k v g → cost es f ≤ cost es g) ∧
      ∀ g, parts k v g → cost es g ≤ cost es f → (zeroes v g).length ≤ (zeroes v f).length := by
  classical
  obtain ⟨f, hf, hs, hb⟩ := h
  have hex : ∃ c, ∃ g, parts k v g ∧ cost es g = c := ⟨_, f, ⟨hf, hs⟩, rfl⟩
  let c := Nat.find hex
  obtain ⟨g, hg, hc⟩ := Nat.find_spec hex
  have hmin (u : ℕ → ℕ) (hu : parts k v u) : c ≤ cost es u := Nat.find_min' hex ⟨u, hu, rfl⟩
  let P := fun n => ∃ u, parts k v u ∧ cost es u = c ∧ (zeroes v u).length = n
  have hP : P (zeroes v g).length := ⟨g, hg, hc, rfl⟩
  have len (u : ℕ → ℕ) : (zeroes v u).length ≤ v.length := List.length_filter_le _ _
  obtain ⟨u, hu, heq, hlen⟩ := Nat.findGreatest_spec (len g) hP
  refine ⟨u, hu, heq.le.trans ((hmin f ⟨hf, hs⟩).trans hb),
    fun f' h' => heq.le.trans (hmin f' h'), ?_⟩
  intro y hy hyc
  rw [hlen]
  exact Nat.le_findGreatest (len y) (show P (zeroes v y).length from
    ⟨y, hy, le_antisymm (hyc.trans heq.le) (hmin y hy), rfl⟩)

private theorem cost_congr (es : Edges) (f g : ℕ → ℕ)
    (h : ∀ e ∈ es, ∀ i ∈ e.1, f i = g i) : cost es f = cost es g := by
  unfold cost
  congr 2
  apply List.filter_congr
  intro e he
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
  exact exists_congr fun i => and_congr_right fun hi => exists_congr fun j =>
    and_congr_right fun hj => by rw [h e he i hi, h e he j hj]

private theorem outside_mono (es : Edges) (f : ℕ → ℕ) {x y : List ℕ} (h : x ⊆ y) :
    cost (outside es y) f ≤ cost (outside es x) f := by
  induction es with
  | nil => exact le_rfl
  | cons e es ih =>
    have aux (z : List ℕ) : outside (e :: es) z =
        if ∀ i ∈ e.1, i ∉ z then e :: outside es z else outside es z := by
      simp [outside, List.filter_cons, List.any_eq_false]
    rw [aux, aux]
    have ht : (∀ i ∈ e.1, i ∉ y) → (∀ i ∈ e.1, i ∉ x) :=
      fun hy i hi hix => hy i hi (h hix)
    split_ifs with hy hx hx
    · rw [cost_cons, cost_cons]; omega
    · exact (hx (ht hy)).elim
    · rw [cost_cons]; omega
    · exact ih

private theorem reverse_subset {p y : List ℕ} (hn : p.Nodup) (hs : p ⊆ y)
    (hl : y.length ≤ p.length) : y ⊆ p := by
  have hsub : p.toFinset ⊆ y.toFinset := fun _ hi =>
    List.mem_toFinset.mpr (hs (List.mem_toFinset.mp hi))
  have hle : y.toFinset.card ≤ p.toFinset.card := by
    rw [List.toFinset_card_of_nodup hn]
    exact (List.toFinset_card_le y).trans hl
  have h := Finset.eq_of_subset_of_card_le hsub hle
  intro i hi
  exact List.mem_toFinset.mp (h.symm ▸ List.mem_toFinset.mpr hi)

private theorem bounded_anchors (k : ℕ) (v : List ℕ) (es : Edges) (b : ℕ)
    (hv : v.Nodup) (he : valid v es) (h : feasible (k + 2) v es b) :
    ∃ a t : List ℕ, anchors v a t ∧ a.length ≤ 2 * k + 1 ∧ t.length ≤ k + 1 ∧
      ∀ x, best v es a t x → cut es x ≤ b ∧
        feasible (k + 1) (rest v x) (outside es x) (b - cut es x) := by
  obtain ⟨f, hf, hb, hmin, hmax⟩ := optimum _ _ _ _ h
  let p := zeroes v f
  let g := fun i => f i - 1
  have hpn : p.Nodup := hv.filter _
  have hp (i : ℕ) : i ∈ p ↔ i ∈ v ∧ f i = 0 := by simp [p, zeroes]
  have hpv : p ⊆ v := fun i hi => ((hp i).mp hi).1
  obtain ⟨u, hu, hu0⟩ := hf.2 0 (by omega)
  have hup := (hp u).mpr ⟨hu, hu0⟩
  have witnesses (j : ℕ) : ∃ i, j < k + 1 → i ∈ v ∧ f i = j + 1 := by
    by_cases hj : j < k + 1
    · obtain ⟨i, hi⟩ := hf.2 (j + 1) (by omega)
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose w hw using witnesses
  let t := (List.range (k + 1)).map w
  have hwt (j : ℕ) (hj : j < k + 1) : w j ∈ t :=
    List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  have ha : anchors v p t := by
    refine ⟨List.ne_nil_of_mem hup, List.ne_nil_of_mem (hwt 0 (by omega)), hpv, ?_, ?_⟩
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      exact (hw _ (List.mem_range.mp hj)).1
    · intro i hi ht
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
      have := ((hp _).mp hi).2
      have := (hw _ (List.mem_range.mp hj)).2
      omega
  have hc : cost es f = cut es p + cost (outside es p) g := by
    rw [← cost_paint]
    apply cost_congr
    intro e h i hi
    have hv' := he _ h _ hi
    simp only [paint, hp, hv', true_and, g]
    split <;> omega
  have hopt (f' : ℕ → ℕ) (h' : parts (k + 2) v f') : cut es p ≤ cost es f' := by
    have := hmin f' h'
    omega
  have hparts (y : List ℕ) (hy : separates v p t y) : parts (k + 2) v (paint y g) := by
    constructor
    · intro i hi
      have := hf.1 i hi
      unfold paint g
      split <;> omega
    · rintro (_ | j) hj
      · exact ⟨u, hu, by simp [paint, hy.2.1 hup]⟩
      · have hj' : j < k + 1 := by omega
        obtain ⟨hi, heq⟩ := hw j hj'
        exact ⟨w j, hi, by simp [paint, hy.2.2 _ (hwt j hj'), g, heq]⟩
  have hforce : forces v es t (cut es p) p.toFinset := by
    intro y hy
    have hs : p ⊆ y := fun _ hi => hy.2.1 (by simpa using hi)
    have hm := hmin _ (hparts y ⟨hy.1, hs, hy.2.2⟩)
    rw [cost_paint] at hm
    have := outside_mono es g hs
    omega
  obtain ⟨a, hne, hap, hfa, hlen⟩ := small_anchors k v es p t he ha hforce hopt
  obtain ⟨j, hj⟩ := hne
  refine ⟨a.toList, t, ⟨List.ne_nil_of_mem (Finset.mem_toList.mpr hj), ha.2.1,
    List.Subset.trans hap hpv, ha.2.2.2.1, fun i hi => ha.2.2.2.2 i (hap hi)⟩,
    by simpa using hlen, by simp [t], ?_⟩
  intro x hx
  have hpx : separates v a.toList t p := ⟨hpv, hap, fun i hi hi' => ha.2.2.2.2 i hi' hi⟩
  have hcx := hfa x hx.1
  obtain ⟨hxe, hxl⟩ := (hx.2.2 p hpn hpx).resolve_left (by omega)
  have hi : separates v a.toList t (p.filter x.contains) := by
    refine ⟨fun _ h => hpv (List.mem_filter.mp h).1, fun i h => ?_,
      fun i h h' => hpx.2.2 i h (List.mem_filter.mp h').1⟩
    exact List.mem_filter.mpr ⟨hap h, List.contains_iff_mem.mpr (hx.1.2.1 h)⟩
  have hy : separates v p t (p ++ x) := by
    refine ⟨?_, fun _ h => List.mem_append_left _ h, ?_⟩
    · intro i hi
      exact (List.mem_append.mp hi).elim (fun h' => hpv h') (fun h' => hx.1.1 h')
    · intro i h hi
      exact (List.mem_append.mp hi).elim (hpx.2.2 i h) (hx.1.2.2 i h)
  have hcy : cut es (p ++ x) ≤ cut es p := by
    have := cut_submodular es p x
    have := hfa _ hi
    omega
  have hcost : cost es (paint (p ++ x) g) ≤ cost es f := by
    rw [cost_paint, hc]
    exact Nat.add_le_add hcy (outside_mono es g hy.2.1)
  have hmax' := hmax _ (hparts _ hy) hcost
  have hyz : p ++ x ⊆ zeroes v (paint (p ++ x) g) := by
    intro i hi
    exact List.mem_filter.mpr ⟨hy.1 hi, beq_iff_eq.mpr (ite_eq_left hi)⟩
  have hxp : x ⊆ p := fun _ h' => reverse_subset hpn (List.Subset.trans hy.2.1 hyz) hmax'
    (hyz (List.mem_append_right _ h'))
  have hpx' : p ⊆ x := reverse_subset hx.2.1 hxp hxl
  refine ⟨by omega, g, fun i hi => ?_, fun j hj => ?_, ?_⟩
  · have hi : i ∈ v ∧ i ∉ x := by simpa [rest] using hi
    have := hf.1 i hi.1
    have hf0 : f i ≠ 0 := fun h0 => hi.2 (hpx' ((hp i).mpr ⟨hi.1, h0⟩))
    unfold g
    omega
  · obtain ⟨hi, heq⟩ := hw j hj
    exact ⟨w j, by simp [rest, hi, hx.1.2.2 _ (hwt j hj)], by simp [g, heq]⟩
  · have := outside_mono es g hpx'
    omega

end Anchors

/-! ## Incidence network

Nodes 0 and 1 are the terminals, followed by a node per vertex and two nodes per edge record.
The unit arcs break ties in favor of larger source sides.
-/

private def arcs (v : List ℕ) (es : Edges) (a t : List ℕ) : Arcs :=
  let code := fun i => 2 + v.idxOf i
  let scale := v.length + 1
  let prohibit := scale * ((es.map Prod.snd).sum + 1)
  (v.map fun i => (0, code i, 1)) ++
    (a.map fun i => (0, code i, prohibit)) ++ (t.map fun i => (code i, 1, prohibit)) ++
    es.zipIdx.flatMap fun e =>
      let u := 2 + v.length + 2 * e.2
      (u, u + 1, scale * e.1.2) :: e.1.1.flatMap fun i =>
        [(code i, u, prohibit), (u + 1, code i, prohibit)]

private def network (v : List ℕ) (es : Edges) (a t : List ℕ) : Matrix :=
  let ns := List.range (2 + v.length + 2 * es.length)
  let l := arcs v es a t
  ns.map fun i => ns.map fun j =>
    ((l.filter fun e => (e.1 == i) && (e.2.1 == j)).map fun e => e.2.2).sum

private def side (v : List ℕ) (es : Edges) (a t : List ℕ) : List ℕ :=
  let r := reachable (network v es a t)
  v.filter fun i => r.contains (2 + v.idxOf i)

section Network

open Classical in
private noncomputable def fee (d : ℕ → Prop) (a : ℕ × ℕ × ℕ) : ℕ :=
  if d a.1 ∧ ¬d a.2.1 then a.2.2 else 0

private noncomputable def charge (d : ℕ → Prop) (l : Arcs) := (l.map (fee d)).sum

private def amount (l : Arcs) (i j : ℕ) : ℕ :=
  ((l.filter fun e => (e.1 == i) && (e.2.1 == j)).map fun e => e.2.2).sum

private def table (n : ℕ) (l : Arcs) : Matrix :=
  (List.range n).map fun i => (List.range n).map fun j => amount l i j

private def capacity (n : ℕ) (l : Arcs) (i j : Fin n) := amount l i.val j.val

private theorem table_spec (n : ℕ) (l : Arcs) :
    represents (capacity n l) (zeroFlow n) (table n l) := by
  refine ⟨by simp [table], fun i j => ?_⟩
  simp only [cell, table, List.getElem?_map, List.getElem?_range i.isLt,
    List.getElem?_range j.isLt, Option.map_some, Option.getD_some, residualAmount, zeroFlow,
    sub_zero, capacity]

private theorem capacity_cons {n : ℕ} (l : Arcs) (u v : Fin n) (w : ℕ) (i j : Fin n) :
    (capacity n ((u.val, v.val, w) :: l) i j : ℤ) =
      (if u = i then if v = j then (w : ℤ) else 0 else 0) + capacity n l i j := by
  unfold capacity amount
  by_cases hu : u = i <;> by_cases hv : v = j <;>
    simp [Fin.val_inj, hu, hv]

private theorem charge_eq {n : ℕ} (l : Arcs) (hl : ∀ a ∈ l, a.1 < n ∧ a.2.1 < n)
    (S : Finset (Fin n)) (d : ℕ → Prop) (h : ∀ i : Fin n, i ∈ S ↔ d i.val) :
    cutCapacity (capacity n l) S = (charge d l : ℤ) := by
  classical
  induction l with
  | nil => simp [cutCapacity, capacity, amount, charge]
  | cons a l ih =>
    obtain ⟨hu, hv⟩ := hl a (by simp)
    let u : Fin n := ⟨a.1, hu⟩
    let v : Fin n := ⟨a.2.1, hv⟩
    have h1 := ih (fun e he => hl e (List.mem_cons_of_mem _ he))
    change cutCapacity (capacity n ((u.val, v.val, a.2.2) :: l)) S = _
    unfold cutCapacity at h1 ⊢
    simp only [capacity_cons, Finset.sum_add_distrib, h1]
    have hd (i : Fin n) : (∑ j ∈ Finset.univ \ S,
        if u = i then if v = j then (a.2.2 : ℤ) else 0 else 0) =
        if u = i then if v ∉ S then (a.2.2 : ℤ) else 0 else 0 := by
      by_cases hi : u = i <;> simp [hi]
    simp only [hd, Finset.sum_ite_eq, h, charge, List.map_cons, List.sum_cons, Nat.cast_add]
    simp [fee, u, v, ite_and]

private theorem table_min (n : ℕ) (hn : 2 ≤ n) (l : Arcs)
    (hl : ∀ a ∈ l, a.1 < n ∧ a.2.1 < n) :
    let r := fun i => i ∈ reachable (table n l)
    r 0 ∧ ¬r 1 ∧ ∀ d : ℕ → Prop, d 0 → ¬d 1 → charge r l ≤ charge d l := by
  classical
  let c := capacity n l
  let s : Fin n := ⟨0, by omega⟩
  let t : Fin n := ⟨1, by omega⟩
  have st : s ≠ t := by simp [s, t]
  let S := residualCut c (edmondsKarp c s t) s
  have hr := reachable_spec c (table n l) s t rfl rfl (table_spec n l)
  refine ⟨(hr s).mpr ?_, fun h => ?_, fun d h0 h1 => ?_⟩
  · rw [residualCut, List.mem_toFinset, order_mem_iff_reachable]
    exact Relation.ReflTransGen.refl
  · have ht := (hr t).mp h
    rw [residualCut, List.mem_toFinset, order_mem_iff_reachable] at ht
    exact edmondsKarp_no_augmenting_path c st ht
  · let T := Finset.univ.filter fun i : Fin n => d i.val
    have hs : s ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
    have ht : t ∉ T := fun h => h1 (Finset.mem_filter.mp h).2
    have hle := flowValue_le_cutCapacity c s t _ (edmondsKarp_feasible c s t) T hs ht
    rw [edmondsKarp_minCut c st, charge_eq l hl S (fun i => i ∈ reachable (table n l))
      (fun i => (hr i).symm), charge_eq l hl T d (by simp [T])] at hle
    exact_mod_cast hle

private def vertex (v : List ℕ) (i : ℕ) := 2 + v.idxOf i
private def pin (v : List ℕ) (j : ℕ) := 2 + v.length + 2 * j
private def scale (v : List ℕ) := v.length + 1
private def barrier (v : List ℕ) (es : Edges) := scale v * ((es.map Prod.snd).sum + 1)

private def gadget (v : List ℕ) (b j : ℕ) (e : List ℕ × ℕ) : Arcs :=
  let u := pin v j
  (u, u + 1, scale v * e.2) :: e.1.flatMap fun i =>
    [(vertex v i, u, b), (u + 1, vertex v i, b)]

private theorem arcs_bound (v : List ℕ) (es : Edges) (a t : List ℕ) (he : valid v es)
    (ha : anchors v a t) : ∀ z ∈ arcs v es a t,
      z.1 < 2 + v.length + 2 * es.length ∧ z.2.1 < 2 + v.length + 2 * es.length := by
  have hv (i : ℕ) (hi : i ∈ v) : v.idxOf i < v.length := List.idxOf_lt_length_iff.mpr hi
  intro z hz
  simp only [arcs, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at hz
  rcases hz with ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨⟨e, j⟩, hj, h⟩
  · have := hv i hi; dsimp; omega
  · have := hv i (ha.2.2.1 hi); dsimp; omega
  · have := hv i (ha.2.2.2.1 hi); dsimp; omega
  have hm : e ∈ es := by
    have h' := List.mem_map_of_mem (f := Prod.fst) hj
    simpa [List.zipIdx_map_fst] using h'
  have hlt := (List.mem_zipIdx hj).2.1
  rcases h with rfl | ⟨i, hi, h⟩
  · dsimp; omega
  have := hv i (he e hm i hi)
  rcases h with rfl | rfl <;> dsimp <;> omega

private abbrev IndexedEdge := (List ℕ × ℕ) × ℕ

private def meets (e x : List ℕ) := ∃ i ∈ e, i ∈ x
private def inside (e x : List ℕ) := ∀ i ∈ e, i ∈ x

private def extendSide (v : List ℕ) (es : Edges) (x : List ℕ) (q : ℕ) : Prop :=
  q = 0 ∨ (∃ i ∈ x, q = vertex v i) ∨ ∃ p ∈ es.zipIdx,
    (q = pin v p.2 ∧ meets p.1.1 x) ∨ (q = pin v p.2 + 1 ∧ inside p.1.1 x)

private theorem vertex_lt_pin {v : List ℕ} {i : ℕ} (hi : i ∈ v) (j : ℕ) :
    vertex v i < pin v j := by
  have := List.idxOf_lt_length_iff.mpr hi
  unfold vertex pin
  omega

private theorem extend_terminals (v : List ℕ) (es : Edges) (x : List ℕ) :
    extendSide v es x 0 ∧ ¬extendSide v es x 1 := by
  refine ⟨Or.inl rfl, ?_⟩
  rintro (h | ⟨i, _, h⟩ | ⟨p, _, h⟩)
  · omega
  · unfold vertex at h; omega
  · unfold pin at h; omega

private theorem extend_vertex {v x : List ℕ} {es : Edges} (hx : x ⊆ v) {i : ℕ} (hi : i ∈ v) :
    extendSide v es x (vertex v i) ↔ i ∈ x := by
  refine ⟨?_, fun h => Or.inr (Or.inl ⟨i, h, rfl⟩)⟩
  rintro (h | ⟨j, hj, h⟩ | ⟨p, _, h⟩)
  · unfold vertex at h; omega
  · have he : v.idxOf i = v.idxOf j := Nat.add_left_cancel h
    have he' := List.getElem?_idxOf hi
    rw [he, List.getElem?_idxOf (hx hj)] at he'
    exact Option.some.inj he' ▸ hj
  · have := vertex_lt_pin hi p.2
    omega

private theorem index_unique {es : Edges} {p q : IndexedEdge} (hp : p ∈ es.zipIdx)
    (hq : q ∈ es.zipIdx) (h : p.2 = q.2) : p.1 = q.1 := by
  rcases p with ⟨e, j⟩
  rcases q with ⟨e', j'⟩
  change j = j' at h
  subst j'
  exact (List.mem_zipIdx hp).2.2.trans (List.mem_zipIdx hq).2.2.symm

private theorem extend_pins {v x : List ℕ} {es : Edges} (hx : x ⊆ v)
    {p : IndexedEdge} (hp : p ∈ es.zipIdx) :
    (extendSide v es x (pin v p.2) ↔ meets p.1.1 x) ∧
    (extendSide v es x (pin v p.2 + 1) ↔ inside p.1.1 x) := by
  constructor
  · refine ⟨?_, fun h => Or.inr (Or.inr ⟨p, hp, Or.inl ⟨rfl, h⟩⟩)⟩
    rintro (h | ⟨i, hi, h⟩ | ⟨q, hq, ⟨he, hm⟩ | ⟨he, _⟩⟩)
    · unfold pin at h; omega
    · have := vertex_lt_pin (hx hi) p.2; omega
    · rw [index_unique hp hq (by unfold pin at he; omega)]
      exact hm
    · unfold pin at he; omega
  · refine ⟨?_, fun h => Or.inr (Or.inr ⟨p, hp, Or.inr ⟨rfl, h⟩⟩)⟩
    rintro (h | ⟨i, hi, h⟩ | ⟨q, hq, ⟨he, _⟩ | ⟨he, hm⟩⟩)
    · unfold pin at h; omega
    · have := vertex_lt_pin (hx hi) p.2; omega
    · unfold pin at he; omega
    · rw [index_unique hp hq (by unfold pin at he; omega)]
      exact hm

private theorem charge_append (d : ℕ → Prop) (a b : Arcs) :
    charge d (a ++ b) = charge d a + charge d b := by simp [charge]

private theorem charge_cons (d : ℕ → Prop) (a : ℕ × ℕ × ℕ) (l : Arcs) :
    charge d (a :: l) = fee d a + charge d l := by simp [charge]

private theorem charge_member {d : ℕ → Prop} {l : Arcs} {a : ℕ × ℕ × ℕ} (ha : a ∈ l) :
    fee d a ≤ charge d l := List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem ha)

private theorem charge_zero {d : ℕ → Prop} {l : Arcs} (h : ∀ a ∈ l, d a.1 → d a.2.1) :
    charge d l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [charge_cons, ih (fun i hi => h _ (List.mem_cons_of_mem _ hi)), Nat.add_zero]
    exact ite_eq_right (fun hn => hn.2 (h a (by simp) hn.1))

private theorem indexed_valid {v : List ℕ} {es : Edges} (he : valid v es)
    {p : IndexedEdge} (hp : p ∈ es.zipIdx) : p.1 ∈ es ∧ p.1.1 ⊆ v := by
  have hm : p.1 ∈ es := by
    have := List.mem_map_of_mem (f := Prod.fst) hp
    simpa [List.zipIdx_map_fst] using this
  exact ⟨hm, fun i hi => he _ hm i hi⟩

open Classical in
private theorem gadget_eq {v x : List ℕ} {es : Edges} (he : valid v es) (hx : x ⊆ v)
    {p : IndexedEdge} (hp : p ∈ es.zipIdx) (b : ℕ) :
    charge (extendSide v es x) (gadget v b p.2 p.1) =
      scale v * (if crosses p.1.1 x then p.1.2 else 0) := by
  obtain ⟨hl, hr⟩ := extend_pins hx hp
  unfold gadget
  dsimp only
  rw [charge_cons, charge_zero, Nat.add_zero]
  · have hc : crosses p.1.1 x ↔ meets p.1.1 x ∧ ¬inside p.1.1 x := by
      simp [crosses, meets, inside]
    simp [fee, hl, hr, hc, mul_ite]
  · intro a ha
    obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp ha
    have hm := (indexed_valid he hp).2 hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact fun h => hl.mpr ⟨i, hi, (extend_vertex hx hm).mp h⟩
    · exact fun h => (extend_vertex hx hm).mpr (hr.mp h i hi)

open Classical in
private theorem gadget_le {v x : List ℕ} {es : Edges} {d : ℕ → Prop} (he : valid v es)
    (hx : ∀ i ∈ v, d (vertex v i) ↔ i ∈ x) {p : IndexedEdge} (hp : p ∈ es.zipIdx) :
    scale v * (if crosses p.1.1 x then p.1.2 else 0) ≤
      charge d (gadget v (barrier v es) p.2 p.1) := by
  split
  next hc =>
    have hle : scale v * p.1.2 ≤ barrier v es := by
      apply Nat.mul_le_mul_left
      exact (List.single_le_sum (fun _ _ => Nat.zero_le _) _
        (List.mem_map_of_mem (f := Prod.snd) (indexed_valid he hp).1)).trans (Nat.le_succ _)
    obtain ⟨⟨i, hi, hix⟩, ⟨j, hj, hjx⟩⟩ := hc
    have di := (hx i ((indexed_valid he hp).2 hi)).mpr hix
    have dj := mt (hx j ((indexed_valid he hp).2 hj)).mp hjx
    by_cases hu : d (pin v p.2)
    · by_cases hv : d (pin v p.2 + 1)
      · apply hle.trans
        have ha : (pin v p.2 + 1, vertex v j, barrier v es) ∈
            gadget v (barrier v es) p.2 p.1 := by
          apply List.mem_cons_of_mem
          exact List.mem_flatMap.mpr ⟨j, hj, by simp⟩
        simpa [fee, hv, dj] using charge_member (d := d) ha
      · have ha : (pin v p.2, pin v p.2 + 1, scale v * p.1.2) ∈
            gadget v (barrier v es) p.2 p.1 := List.mem_cons_self
        simpa [fee, hu, hv] using charge_member (d := d) ha
    · apply hle.trans
      have ha : (vertex v i, pin v p.2, barrier v es) ∈ gadget v (barrier v es) p.2 p.1 := by
        apply List.mem_cons_of_mem
        exact List.mem_flatMap.mpr ⟨i, hi, by simp⟩
      simpa [fee, di, hu] using charge_member (d := d) ha
  · simp

private def units (v : List ℕ) : Arcs := v.map fun i => (0, vertex v i, 1)
private def sources (v a : List ℕ) (b : ℕ) : Arcs := a.map fun i => (0, vertex v i, b)
private def sinks (v t : List ℕ) (b : ℕ) : Arcs := t.map fun i => (vertex v i, 1, b)

private theorem split_charge (d : ℕ → Prop) (v : List ℕ) (es : Edges) (a t : List ℕ) :
    charge d (arcs v es a t) = charge d (units v) + charge d (sources v a (barrier v es)) +
      charge d (sinks v t (barrier v es)) +
      (es.zipIdx.map fun p => charge d (gadget v (barrier v es) p.2 p.1)).sum := by
  have hf (l : List IndexedEdge) :
      charge d (l.flatMap fun p => gadget v (barrier v es) p.2 p.1) =
        (l.map fun p => charge d (gadget v (barrier v es) p.2 p.1)).sum := by
    induction l with
    | nil => rfl
    | cons p l ih => rw [List.flatMap_cons, charge_append, ih, List.map_cons, List.sum_cons]
  rw [← hf, ← charge_append, ← charge_append, ← charge_append]
  rfl

open Classical in
private theorem split_cut (v : List ℕ) (es : Edges) (x : List ℕ) :
    (es.zipIdx.map fun p => scale v * (if crosses p.1.1 x then p.1.2 else 0)).sum =
      scale v * cut es x := by
  have h (l : List IndexedEdge) :
      (l.map fun p => scale v * (if crosses p.1.1 x then p.1.2 else 0)).sum =
        scale v * cut (l.map Prod.fst) x := by
    induction l with
    | nil => simp [cut, cost]
    | cons p l ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, cut_cons, Nat.mul_add]
  simpa [List.zipIdx_map_fst] using h es.zipIdx

private theorem charge_units (v x : List ℕ) (d : ℕ → Prop) (h0 : d 0)
    (hd : ∀ i ∈ v, d (vertex v i) ↔ i ∈ x) (hv : v.Nodup) (hx : x.Nodup) (hs : x ⊆ v) :
    charge d (units v) = v.length - x.length := by
  have h (l : List ℕ) (hl : l ⊆ v) : charge d (l.map fun i => (0, vertex v i, 1)) +
      (l.filter x.contains).length = l.length := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      have hi := hd i (hl (by simp))
      have ht := ih (fun _ h => hl (List.mem_cons_of_mem _ h))
      rw [List.map_cons, charge_cons, List.filter_cons, List.length_cons]
      by_cases hm : i ∈ x <;> simp [fee, hi, hm, h0] <;> omega
  have hlen : (v.filter x.contains).length = x.length := by
    rw [← List.toFinset_card_of_nodup (hv.filter _), ← List.toFinset_card_of_nodup hx]
    congr 1
    ext i
    simp only [List.mem_toFinset, List.mem_filter, List.contains_iff_mem]
    exact ⟨And.right, fun h => ⟨hs h, h⟩⟩
  have hu : charge d (units v) + (v.filter x.contains).length = v.length := h v (by rfl)
  omega

private theorem charge_extend {v x : List ℕ} {es : Edges} {a t : List ℕ}
    (hv : v.Nodup) (he : valid v es) (ha : anchors v a t) (hx : x.Nodup)
    (hs : separates v a t x) : charge (extendSide v es x) (arcs v es a t) =
      v.length - x.length + scale v * cut es x := by
  let d := extendSide v es x
  obtain ⟨h0, h1⟩ := extend_terminals v es x
  have hd : ∀ i ∈ v, d (vertex v i) ↔ i ∈ x := fun _ hi => extend_vertex hs.1 hi
  have hl : charge d (sources v a (barrier v es)) = 0 := by
    apply charge_zero
    intro z hz _
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    exact (hd i (ha.2.2.1 hi)).mpr (hs.2.1 hi)
  have hr : charge d (sinks v t (barrier v es)) = 0 := by
    apply charge_zero
    intro z hz h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    exact (hs.2.2 i hi ((hd i (ha.2.2.2.1 hi)).mp h)).elim
  change charge d _ = _
  rw [split_charge, charge_units v x d h0 hd hv hx hs.1, hl, hr, Nat.add_zero, ← split_cut]
  congr 2
  exact List.map_congr_left fun p hp => gadget_eq he hs.1 hp _

private theorem cut_bound (es : Edges) (x : List ℕ) : cut es x ≤ (es.map Prod.snd).sum := by
  induction es with
  | nil => exact le_rfl
  | cons e es ih => rw [cut_cons, List.map_cons, List.sum_cons]; split <;> omega

private theorem side_spec (v : List ℕ) (es : Edges) (a t : List ℕ)
    (hv : v.Nodup) (he : valid v es) (ha : anchors v a t) : best v es a t (side v es a t) := by
  let x := side v es a t
  let r := fun i => i ∈ reachable (network v es a t)
  have hh : r 0 ∧ ¬r 1 ∧ ∀ d : ℕ → Prop, d 0 → ¬d 1 →
      charge r (arcs v es a t) ≤ charge d (arcs v es a t) :=
    table_min _ (by omega) _ (arcs_bound v es a t he ha)
  obtain ⟨h0, h1, hmin⟩ := hh
  have hd : ∀ i ∈ v, r (vertex v i) ↔ i ∈ x := by
    intro i hi
    simp [r, vertex, x, side, hi]
  have hx : x ⊆ v := fun _ h => (List.mem_filter.mp h).1
  have hn : x.Nodup := hv.filter _
  have upper (y : List ℕ) (hny : y.Nodup) (hy : separates v a t y) :
      charge r (arcs v es a t) ≤ v.length - y.length + scale v * cut es y := by
    obtain ⟨h, h'⟩ := extend_terminals v es y
    exact (hmin _ h h').trans_eq (charge_extend hv he ha hny hy)
  have hsep : separates v a t a.dedup := by
    refine ⟨fun _ h => ha.2.2.1 (List.mem_dedup.mp h), fun _ h => List.mem_dedup.mpr h,
      fun i hi h => ha.2.2.2.2 i (List.mem_dedup.mp h) hi⟩
  have low : charge r (arcs v es a t) < barrier v es := by
    apply (upper a.dedup (List.nodup_dedup _) hsep).trans_lt
    have := Nat.mul_le_mul_left (scale v) (cut_bound es a.dedup)
    unfold barrier
    rw [Nat.mul_succ]
    unfold scale at *
    omega
  have parts := split_charge r v es a t
  have hl : a ⊆ x := by
    intro i hi
    apply (hd i (ha.2.2.1 hi)).mp
    by_contra h
    have hm : (0, vertex v i, barrier v es) ∈ sources v a (barrier v es) :=
      List.mem_map.mpr ⟨i, hi, rfl⟩
    have hle := charge_member (d := r) hm
    simp only [fee, h0, h, not_false_eq_true, and_self, ↓reduceIte] at hle
    omega
  have ht : ∀ i ∈ t, i ∉ x := by
    intro i hi h
    have h' := (hd i (ha.2.2.2.1 hi)).mpr h
    have hm : (vertex v i, 1, barrier v es) ∈ sinks v t (barrier v es) :=
      List.mem_map.mpr ⟨i, hi, rfl⟩
    have hle := charge_member (d := r) hm
    simp only [fee, h', h1, not_false_eq_true, and_self, ↓reduceIte] at hle
    omega
  have lower : v.length - x.length + scale v * cut es x ≤ charge r (arcs v es a t) := by
    rw [parts, charge_units v x r h0 hd hv hn hx, ← split_cut]
    apply Nat.add_le_add (by omega)
    exact List.sum_le_sum fun p hp => gadget_le he hd hp
  refine ⟨⟨hx, hl, ht⟩, hn, fun y hny hy => ?_⟩
  have hxy := lower.trans (upper y hny hy)
  have hxlen : x.length ≤ v.length := hn.length_le_of_subset hx
  have hylen : y.length ≤ v.length := hny.length_le_of_subset hy.1
  change cut es x < cut es y ∨ (cut es x = cut es y ∧ y.length ≤ x.length)
  rcases lt_trichotomy (cut es x) (cut es y) with h | h | h
  · exact .inl h
  · rw [h] at hxy
    exact .inr ⟨h, by omega⟩
  · have hgt := Nat.mul_le_mul_left (scale v) h
    rw [Nat.mul_succ] at hgt
    unfold scale at hgt hxy
    omega

end Network

/-! ## Recursive decision and compaction of isolated vertices -/

private def tuples (v : List ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => [] :: v.flatMap fun i => (tuples v k).map (i :: ·)

private theorem polyTuples (k : ℕ) : PolyRaw (fun v : List ℕ => tuples v k) := by
  induction k with
  | zero => exact PolyRaw.const [[]]
  | succ k ih =>
    have h := PolyRaw.listMap (f := fun (p : List ℕ × ℕ) l => p.2 :: l)
      (PolyRaw.fst.comp ih) ((PolyRaw.fst.comp PolyRaw.snd).cons PolyRaw.snd)
    have hl := PolyRaw.listFlatMap (f := fun (v : List ℕ) i => (tuples v k).map (i :: ·))
      PolyRaw.id h
    exact PolyRaw.nil.cons hl

private def solve : ℕ → List ℕ → Edges → ℕ → Bool
  | 0, v, _, _ => v.isEmpty
  | 1, v, _, _ => !v.isEmpty
  | k + 2, v, es, b =>
      (tuples v (2 * k + 1)).any fun a => (tuples v (k + 1)).any fun t =>
        let x := side v es a t
        !x.isEmpty && decide (cut es x ≤ b) &&
          solve (k + 1) (rest v x) (outside es x) (b - cut es x)

private theorem mem_tuples (v a : List ℕ) (m : ℕ) (ha : a ⊆ v) (hl : a.length ≤ m) :
    a ∈ tuples v m := by
  induction m generalizing a with
  | zero => simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl), tuples]
  | succ m ih =>
    cases a with
    | nil => simp [tuples]
    | cons i a =>
      rw [tuples]
      apply List.mem_cons_of_mem
      exact List.mem_flatMap.mpr ⟨i, ha (by simp), List.mem_map.mpr
        ⟨a, ih a (fun _ h => ha (List.mem_cons_of_mem i h)) (Nat.le_of_succ_le_succ hl), rfl⟩⟩

private theorem valid_outside {v : List ℕ} {es : Edges} (he : valid v es) (x : List ℕ) :
    valid (rest v x) (outside es x) := by
  intro e he' i hi
  obtain ⟨hm, hall⟩ := List.mem_filter.mp he'
  rw [Bool.not_eq_true', List.any_eq_false] at hall
  exact List.mem_filter.mpr ⟨he e hm i hi, by simpa using hall i hi⟩

private theorem solve_spec (k : ℕ) (v : List ℕ) (es : Edges) (b : ℕ) (hv : v.Nodup)
    (he : valid v es) : solve k v es b = true ↔ feasible k v es b := by
  induction k generalizing v es b with
  | zero =>
    rw [solve, List.isEmpty_iff]
    constructor
    · rintro rfl
      exact ⟨fun _ => 0, by simp, by simp, by rw [cost_const]; omega⟩
    · rintro ⟨f, h, _⟩
      exact List.eq_nil_iff_forall_not_mem.mpr fun i hi => Nat.not_lt_zero _ (h i hi)
  | succ k ih =>
    cases k with
    | zero =>
      simp only [solve, Bool.not_eq_true', List.isEmpty_eq_false_iff]
      constructor
      · intro h
        obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil v h
        refine ⟨fun _ => 0, by simp, ?_, by rw [cost_const]; omega⟩
        exact fun j hj => ⟨i, hi, show 0 = j by omega⟩
      · rintro ⟨f, _, hon, _⟩ h
        obtain ⟨i, hi, _⟩ := hon 0 (by decide)
        simp [h] at hi
    | succ k =>
      simp only [solve, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        List.isEmpty_eq_false_iff, decide_eq_true_eq]
      constructor
      · rintro ⟨a, _, t, _, ⟨hne, hcost⟩, hrec⟩
        let x := side v es a t
        have hx : x ⊆ v := fun _ h => (List.mem_filter.mp h).1
        have ho := valid_outside he x
        obtain ⟨f, hlt, hon, hb⟩ := (ih (rest v x) (outside es x) (b - cut es x)
          (hv.filter _) ho).mp hrec
        refine ⟨paint x f, fun i hi => ?_, ?_, ?_⟩
        · unfold paint
          split
          · omega
          next h => exact Nat.succ_lt_succ (hlt i (by simp [rest, hi, h]))
        · rintro (_ | j) hj
          · obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil x hne
            exact ⟨i, hx hi, by simp [paint, hi]⟩
          · obtain ⟨i, hi, hf⟩ := hon j (by omega)
            have hi : i ∈ v ∧ i ∉ x := by simpa [rest] using hi
            exact ⟨i, hi.1, by simp [paint, hi.2, hf]⟩
        · rw [cost_paint]
          change cut es x ≤ b at hcost
          omega
      · intro h
        obtain ⟨a, t, ha, hla, hlt, hx⟩ := bounded_anchors k v es b hv he h
        let x := side v es a t
        have hbest := side_spec v es a t hv he ha
        obtain ⟨hc, hr⟩ := hx x hbest
        have ho := valid_outside he x
        refine ⟨a, mem_tuples _ _ _ ha.2.2.1 hla, t, mem_tuples _ _ _ ha.2.2.2.1 hlt,
          ⟨?_, hc⟩, (ih (rest v x) (outside es x) _ (hv.filter _) ho).mpr hr⟩
        obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil a ha.1
        exact List.ne_nil_of_mem (hbest.1.2.1 hi)

-- A prefix of length |active| + k contains at least k unused labels if that many exist.
private def compact (k n : ℕ) (es : Edges) : List ℕ :=
  let used := (es.flatMap Prod.fst).dedup
  (used ++ ((List.range (used.length + k)).filter fun i => decide (i < n))).dedup

private def check (k : ℕ) (p : Instance) : Bool :=
  let (n, es, b) := p
  (es.all fun e => e.1.all fun i => decide (i < n)) &&
    (if k == 0 then n == 0 else solve k (compact k n es) es b)

private theorem compact_active (k n : ℕ) (es : Edges) : valid (compact k n es) es := by
  intro e he i hi
  simp only [compact, List.mem_dedup, List.mem_append]
  exact Or.inl (List.mem_flatMap.mpr ⟨e, he, hi⟩)

private theorem isolate_compaction (k n : ℕ) (es : Edges) (b : ℕ) (hk : 0 < k)
    (he : valid (List.range n) es) :
    feasible k (compact k n es) es b ↔ feasible k (List.range n) es b := by
  let used := (es.flatMap Prod.fst).dedup
  have hu : ∀ i ∈ used, i < n := by
    intro i hi
    obtain ⟨e, h, hi⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hi)
    exact List.mem_range.mp (he e h i hi)
  have hc (i : ℕ) : i ∈ compact k n es ↔ i ∈ used ∨ (i < used.length + k ∧ i < n) := by
    simp only [compact, List.mem_dedup, List.mem_append, List.mem_filter, List.mem_range,
      decide_eq_true_eq, used]
  have sub (i : ℕ) (hi : i ∈ compact k n es) : i ∈ List.range n := by
    rcases (hc i).mp hi with h | h
    · exact List.mem_range.mpr (hu i h)
    · exact List.mem_range.mpr h.2
  constructor
  · rintro ⟨f, hlt, hon, hb⟩
    let g := fun i => if i ∈ compact k n es then f i else 0
    refine ⟨g, fun i _ => ?_, fun j hj => ?_, ?_⟩
    · unfold g
      split
      · exact hlt _ ‹_›
      · exact hk
    · obtain ⟨i, hi, rfl⟩ := hon j hj
      exact ⟨i, sub i hi, by simp [g, hi]⟩
    · rw [cost_congr es g f (by
        intro e h i hi
        simp [g, compact_active k n es e h i hi])]
      exact hb
  rintro ⟨f, hlt, hon, hb⟩
  by_cases hn : n ≤ used.length + k
  · refine ⟨f, fun i hi => hlt i (sub _ hi), fun j hj => ?_, hb⟩
    obtain ⟨i, hi, hf⟩ := hon j hj
    exact ⟨i, (hc i).mpr (.inr ⟨(List.mem_range.mp hi).trans_le hn, List.mem_range.mp hi⟩), hf⟩
  let unused := Finset.range (used.length + k) \ used.toFinset
  have hsub : used.toFinset.card ≤ used.length := List.toFinset_card_le _
  have hlen : k ≤ unused.toList.length := by
    rw [Finset.length_toList]
    have h := Finset.card_le_card (Finset.inter_subset_left
      (s₁ := used.toFinset) (s₂ := Finset.range (used.length + k)))
    unfold unused
    rw [Finset.card_sdiff, Finset.card_range]
    omega
  let g := fun i => if i ∈ used then f i else unused.toList.idxOf i % k
  refine ⟨g, fun i hi => ?_, fun j hj => ?_, ?_⟩
  · unfold g
    split
    · exact hlt _ (sub _ hi)
    · exact Nat.mod_lt _ hk
  · let r : Fin unused.toList.length := ⟨j, hj.trans_le hlen⟩
    let i := unused.toList.get r
    have hi : i ∈ unused := Finset.mem_toList.mp (List.get_mem _ _)
    obtain ⟨hv, hnot⟩ := Finset.mem_sdiff.mp hi
    have hv' := Finset.mem_range.mp hv
    have hnu : i ∉ used := fun h => hnot (List.mem_toFinset.mpr h)
    refine ⟨i, (hc i).mpr (.inr ⟨hv', by omega⟩), ?_⟩
    rw [show g i = unused.toList.idxOf i % k by simp [g, hnu]]
    have hi' : unused.toList.idxOf i = j := List.get_idxOf unused.nodup_toList r
    rw [hi', Nat.mod_eq_of_lt hj]
  · rw [cost_congr es g f (by
      intro e h i hi
      have hmem : i ∈ used := List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨e, h, hi⟩)
      simp [g, hmem])]
    exact hb

/-! ## Polynomial time on the binary encoding -/

private theorem polyNot {α : Type} [BitstringEncoding α] {p : α → Bool} (hp : PolyRaw p) :
    PolyRaw (fun a => !p a) := boolOp (fun b _ => !b) hp (PolyRaw.const false)

private theorem polyAny {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} (p : α → β → Bool) (hl : PolyRaw l)
    (hp : PolyRaw (fun x : α × β => p x.1 x.2)) : PolyRaw (fun a => (l a).any (p a)) := by
  refine (polyNot ((polyFilter p hl hp).comp polyEmpty)).congr fun a => Bool.eq_iff_iff.mpr ?_
  simp [List.filter_eq_nil_iff]

private theorem polyAll {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} (p : α → β → Bool) (hl : PolyRaw l)
    (hp : PolyRaw (fun x : α × β => p x.1 x.2)) : PolyRaw (fun a => (l a).all (p a)) := by
  refine ((polyFilter (fun a x => !p a x) hl (polyNot hp)).comp polyEmpty).congr
    fun a => Bool.eq_iff_iff.mpr ?_
  simp [List.filter_eq_nil_iff]

private theorem polyDedup : PolyRaw (fun l : List ℕ => l.dedup) := by
  let f := fun (s : List ℕ) (x : ℕ) => if s.contains x then s else x :: s
  have hp : PolyRaw (fun p : List ℕ × ℕ => f p.1 p.2) :=
    (polyContains PolyRaw.fst PolyRaw.snd).ite PolyRaw.fst (PolyRaw.snd.cons PolyRaw.fst)
  have hb (c l : List ℕ) : bits (l.foldl f c) ≤ bits c + bits l := by
    induction l generalizing c with
    | nil => simp
    | cons a l ih =>
      rw [List.foldl_cons, bits_cons]
      apply (ih _).trans
      unfold f
      split
      · omega
      · rw [bits_cons]; omega
  have hf := PolyRaw.foldl hp Polynomial.X (fun c l => by
    rw [Polynomial.eval_X]
    change bits (l.foldl f c) ≤ bits (c, l)
    rw [bits_pair]
    exact (hb c l).trans (by omega))
  refine ((PolyRaw.nil.pair polyReverse).comp hf).congr fun l => ?_
  change l.reverse.foldl f [] = l.dedup
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
    simp [f, List.dedup_cons]

private theorem polyIndex : PolyRaw (fun p : List ℕ × ℕ => p.1.idxOf p.2) := by
  let f := fun (i r x : ℕ) => if x == i then 0 else r + 1
  have hp : PolyRaw (fun p : (ℕ × ℕ) × ℕ => f p.1.1 p.1.2 p.2) :=
    (polyBEq PolyRaw.snd (PolyRaw.fst.comp PolyRaw.fst)).ite (PolyRaw.const 0)
      ((PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.succ)
  have hf := polyFold f hp (by
    intro i r l
    have hb (x : ℕ) : (l.foldl (f i) x).size ≤ x.size + 2 * l.length := by
      induction l generalizing x with
      | nil => simp
      | cons a l ih =>
        rw [List.foldl_cons, List.length_cons]
        apply (ih _).trans
        have := size_add x 1
        rw [Nat.size_one] at this
        unfold f
        split
        · rw [Nat.size_zero]; omega
        · omega
    have hl : l.length ≤ bits l := length_le_encode_list _
    rw [bits_nat, bits_nat, bits_nat]
    apply (hb r).trans
    ring_nf
    omega)
  refine (((PolyRaw.snd.pair (PolyRaw.const 0)).pair (PolyRaw.fst.comp polyReverse)).comp
    hf).congr fun ⟨l, i⟩ => ?_
  change l.reverse.foldl (f i) 0 = l.idxOf i
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
    by_cases h : a = i
    · simp [f, h]
    · simp [f, h, List.idxOf_cons_ne l h]

private abbrev Query := List ℕ × Edges × List ℕ × List ℕ
private abbrev Record := (List ℕ × ℕ) × ℕ

private theorem polyCode {α : Type} [BitstringEncoding α] {v : α → List ℕ} {i : α → ℕ}
    (hv : PolyRaw v) (hi : PolyRaw i) : PolyRaw (fun x => 2 + (v x).idxOf (i x)) :=
  (PolyRaw.const 2).natAdd ((hv.pair hi).comp polyIndex)

private theorem polyArcs : PolyRaw (fun p : Query => arcs p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hv : PolyRaw (fun p : Query => p.1) := PolyRaw.fst
  have he : PolyRaw (fun p : Query => p.2.1) := snd_fst
  have ha : PolyRaw (fun p : Query => p.2.2.1) := snd_snd.comp PolyRaw.fst
  have ht : PolyRaw (fun p : Query => p.2.2.2) := snd_snd.comp PolyRaw.snd
  have hw := (PolyRaw.listMap (f := fun _ (e : List ℕ × ℕ) => e.2) he snd_snd).comp polySum
  have hs := (hv.comp PolyRaw.length).comp PolyRaw.succ
  have hb := hs.natMul (hw.comp PolyRaw.succ)
  have hc := polyCode (PolyRaw.fst.comp hv) PolyRaw.snd
  have hu : PolyRaw (fun p : Query × Record => 2 + p.1.1.length + 2 * p.2.2) :=
    ((PolyRaw.const 2).natAdd (PolyRaw.fst.comp (hv.comp PolyRaw.length))).natAdd
      ((PolyRaw.const 2).natMul snd_snd)
  unfold arcs
  dsimp only
  refine PolyRaw.append (PolyRaw.append (PolyRaw.append ?_ ?_) ?_) ?_
  · apply PolyRaw.listMap hv
    exact (PolyRaw.const 0).pair (hc.pair (PolyRaw.const 1))
  · apply PolyRaw.listMap ha
    exact (PolyRaw.const 0).pair (hc.pair (PolyRaw.fst.comp hb))
  · apply PolyRaw.listMap ht
    exact hc.pair ((PolyRaw.const 1).pair (PolyRaw.fst.comp hb))
  apply PolyRaw.listFlatMap (he.comp PolyRaw.zipIdx)
  apply PolyRaw.cons
  · exact hu.pair ((hu.comp PolyRaw.succ).pair
      ((PolyRaw.fst.comp hs).natMul (snd_fst.comp PolyRaw.snd)))
  apply PolyRaw.listFlatMap (snd_fst.comp PolyRaw.fst)
  have hc' : PolyRaw (fun x : (Query × Record) × ℕ => 2 + x.1.1.1.idxOf x.2) :=
    polyCode (PolyRaw.fst.comp (PolyRaw.fst.comp hv)) PolyRaw.snd
  have hb' : PolyRaw (fun x : (Query × Record) × ℕ =>
      (x.1.1.1.length + 1) * ((x.1.1.2.1.map Prod.snd).sum + 1)) :=
    PolyRaw.fst.comp (PolyRaw.fst.comp hb)
  exact (hc'.pair ((PolyRaw.fst.comp hu).pair hb')).cons
    (((PolyRaw.fst.comp hu).comp PolyRaw.succ).pair (hc'.pair hb')).singleton

private theorem polyNodes :
    PolyRaw (fun p : Query => List.range (2 + p.1.length + 2 * p.2.1.length)) := by
  have hr : PolyRaw (fun p : Query => [0, 0] ++ p.1 ++
      p.2.1.map (fun _ => 0) ++ p.2.1.map (fun _ => 0)) := by
    have hm : PolyRaw (fun p : Query => p.2.1.map (fun _ => (0 : ℕ))) :=
      PolyRaw.listMap (f := fun _ _ => 0) snd_fst (PolyRaw.const 0)
    exact (((PolyRaw.const [0, 0]).append PolyRaw.fst).append hm).append hm
  refine (hr.comp rangeLength).congr fun p => ?_
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
  congr 1
  omega

private theorem polyNetwork :
    PolyRaw (fun p : Query => network p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold network
  dsimp only
  apply PolyRaw.listMap polyNodes
  apply PolyRaw.listMap (PolyRaw.fst.comp polyNodes)
  apply PolyRaw.comp _ polySum
  apply PolyRaw.listMap (f := fun _ (e : ℕ × ℕ × ℕ) => e.2.2) _ (PolyRaw.snd.comp snd_snd)
  apply polyFilter _ (PolyRaw.fst.comp (PolyRaw.fst.comp polyArcs))
  exact boolOp (· && ·) (polyBEq snd_fst (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.snd)))
    (polyBEq (PolyRaw.snd.comp snd_fst) (PolyRaw.fst.comp PolyRaw.snd))

set_option maxHeartbeats 800000 in
-- Checking the composition unfolds both the network tabulation and the cubic flow iteration.
private theorem poly_side : PolyRaw (fun p : Query => side p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have h : PolyRaw (fun p : Query => reachable (network p.1 p.2.1 p.2.2.1 p.2.2.2)) :=
    polyNetwork.comp poly_reachable
  have h' : PolyRaw (fun p : Query × ℕ => 2 + p.1.1.idxOf p.2) :=
    polyCode (PolyRaw.fst.comp PolyRaw.fst) PolyRaw.snd
  exact polyFilter (fun (p : Query) i =>
    (reachable (network p.1 p.2.1 p.2.2.1 p.2.2.2)).contains (2 + p.1.idxOf i)) PolyRaw.fst
    (polyContains (PolyRaw.fst.comp h) h')

private theorem polyMark {α : Type} [BitstringEncoding α] {x : α → List ℕ} {i : α → ℕ}
    (hx : PolyRaw x) (hi : PolyRaw i) : PolyRaw (fun a => ((x a).contains (i a)).toNat) := by
  refine ((polyContains hx hi).ite (PolyRaw.const 1) (PolyRaw.const 0)).congr fun a => ?_
  cases (x a).contains (i a) <;> rfl

private theorem polyCut : PolyRaw (fun p : Edges × List ℕ => cut p.1 p.2) := by
  unfold cut cost
  apply PolyRaw.comp _ polySum
  apply PolyRaw.listMap (f := fun _ (e : List ℕ × ℕ) => e.2) _ snd_snd
  apply polyFilter _ PolyRaw.fst
  apply polyAny _ snd_fst
  apply polyAny _ (PolyRaw.fst.comp snd_fst)
  have hx : PolyRaw (fun p : (((Edges × List ℕ) × List ℕ × ℕ) × ℕ) × ℕ => p.1.1.1.2) :=
    PolyRaw.fst.comp (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.snd))
  exact polyNot (polyBEq (polyMark hx (PolyRaw.fst.comp PolyRaw.snd)) (polyMark hx PolyRaw.snd))

private theorem polyOutside : PolyRaw (fun p : Edges × List ℕ => outside p.1 p.2) := by
  unfold outside
  apply polyFilter _ PolyRaw.fst
  apply polyNot
  apply polyAny _ snd_fst
  exact polyContains (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.snd)) PolyRaw.snd

private theorem polyRest : PolyRaw (fun p : List ℕ × List ℕ => rest p.1 p.2) := by
  unfold rest
  apply polyFilter _ PolyRaw.fst
  exact polyNot (polyContains (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd)

private abbrev Subproblem := List ℕ × Edges × ℕ

private theorem poly_solve (k : ℕ) :
    PolyRaw (fun p : Subproblem => solve k p.1 p.2.1 p.2.2) := by
  induction k with
  | zero => exact PolyRaw.fst.comp polyEmpty
  | succ k ih =>
    cases k with
    | zero => exact polyNot (PolyRaw.fst.comp polyEmpty)
    | succ k =>
      simp only [solve]
      apply polyAny _ (PolyRaw.fst.comp (polyTuples (2 * k + 1)))
      apply polyAny _ (PolyRaw.fst.comp (PolyRaw.fst.comp (polyTuples (k + 1))))
      have hp : PolyRaw (fun p : (Subproblem × List ℕ) × List ℕ => p.1.1) :=
        PolyRaw.fst.comp PolyRaw.fst
      have hv := hp.comp PolyRaw.fst
      have he := hp.comp snd_fst
      have hb := hp.comp snd_snd
      have hx := (hv.pair (he.pair ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd))).comp
        poly_side
      have hc := (he.pair hx).comp polyCut
      have hr := (hv.pair hx).comp polyRest
      have ho := (he.pair hx).comp polyOutside
      have hle := polyNot ((hb.pair hc).comp PolyRaw.natLt)
      have hrec := (hr.pair (ho.pair (hb.natSub hc))).comp ih
      refine (boolOp (· && ·) (boolOp (· && ·) (polyNot (hx.comp polyEmpty)) hle) hrec).congr
        fun p => ?_
      simp only [← decide_not, not_lt]

private theorem poly_check (k : ℕ) : PolyRaw (check k) := by
  have hv : PolyRaw (fun x : Instance => x.2.1.all fun e => e.1.all fun i => decide (i < x.1)) := by
    apply polyAll (fun (x : Instance) (e : List ℕ × ℕ) => e.1.all fun i => decide (i < x.1)) snd_fst
    apply polyAll (fun (p : Instance × List ℕ × ℕ) i => decide (i < p.1.1)) snd_fst
    exact (PolyRaw.snd.pair (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst))).comp natLt
  have hu : PolyRaw (fun x : Instance => (x.2.1.flatMap Prod.fst).dedup) :=
    (PolyRaw.listFlatMap (f := fun (_ : Instance) (e : List ℕ × ℕ) => e.1) snd_fst snd_fst).comp
      polyDedup
  have hr : PolyRaw (fun x : Instance =>
      List.range ((x.2.1.flatMap Prod.fst).dedup.length + k)) := by
    refine ((hu.append (PolyRaw.const (List.replicate k 0))).comp rangeLength).congr fun x => ?_
    simp
  have hc : PolyRaw (fun x : Instance => compact k x.1 x.2.1) :=
    (hu.append (polyFilter (fun (x : Instance) i => decide (i < x.1)) hr
      ((PolyRaw.snd.pair (PolyRaw.fst.comp PolyRaw.fst)).comp natLt))).comp polyDedup
  exact boolOp (· && ·) hv ((PolyRaw.const (k == 0)).ite
    (polyBEq PolyRaw.fst (PolyRaw.const 0)) ((hc.pair PolyRaw.snd).comp (poly_solve k)))

open Classical in
/-- **Decision version of hypergraph $k$-cut.** For a natural number $k$, this is the decision
problem on bitstrings that decodes an input as a triple $(n, E, B)$: a number $n$ of vertices
$0, \dots, n-1$, a list $E$ of hyperedges, each a list of vertices with a natural-number cost, and
a natural-number budget $B$. It accepts the input iff every hyperedge lists only vertices below
$n$ and there is a partition of the vertices into $k$ non-empty parts, given by a map $f$ from
$\{0, \dots, n-1\}$ onto $\{0, \dots, k-1\}$, such that the total cost of the hyperedges in $E$
(counted with multiplicity) that meet two different parts is at most $B$. Inputs that do not
decode are rejected. -/
noncomputable def hypergraphKCutDec (k : ℕ) : DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := ℕ × (List (List ℕ × ℕ) × ℕ)) x with
  | some (n, (E, B)) => decide (
      (∀ e ∈ E, ∀ v ∈ e.1, v < n) ∧
      ∃ f : ℕ → ℕ, (∀ v < n, f v < k) ∧ (∀ j < k, ∃ v < n, f v = j) ∧
        ((E.filter fun e => ∃ u ∈ e.1, ∃ v ∈ e.1, f u ≠ f v).map Prod.snd).sum ≤ B)
  | none => false

/-- **The EGRES question on hypergraph $k$-cut for fixed $k$.** The statement that for every natural
number $k$, the decision version of hypergraph $k$-cut is in the complexity class P. That problem
accepts a hypergraph on the vertices $0, \dots, n-1$, given by hyperedges with natural-number
costs, and a budget $B$ iff every hyperedge lists only vertices below $n$ and some partition of the
vertices into $k$ non-empty parts has total cost of the hyperedges meeting two parts at most $B$;
inputs that do not decode are rejected. -/
def hypergraphKCutInP : Prop :=
  ∀ k : ℕ, hypergraphKCutDec k ∈ P

private theorem check_spec (k : ℕ) :
    hypergraphKCutDec k = fun x => (bitDecode (α := Instance) x).elim false (check k) := by
  funext x
  unfold hypergraphKCutDec
  cases hd : bitDecode (α := Instance) x with
  | none => rfl
  | some p =>
    rcases p with ⟨n, es, b⟩
    apply Bool.eq_iff_iff.mpr
    simp only [Option.elim_some, check, decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true]
    apply and_congr_right
    intro he
    have hv : valid (List.range n) es := fun e h i hi => List.mem_range.mpr (he e h i hi)
    have hc (f : ℕ → ℕ) :
        ((es.filter fun e => decide (∃ i ∈ e.1, ∃ j ∈ e.1, f i ≠ f j)).map Prod.snd).sum =
          cost es f := by
      unfold cost
      congr 2
      apply List.filter_congr
      intro e _
      apply Bool.eq_iff_iff.mpr
      simp
    simp only [hc]
    by_cases hk : k = 0
    · subst k
      simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq]
      constructor
      · rintro ⟨f, h, _⟩
        by_contra hn
        exact Nat.not_lt_zero _ (h 0 (by omega))
      · intro hn
        subst n
        exact ⟨fun _ => 0, by simp, by simp, by rw [cost_const]; omega⟩
    · have hne : (k == 0) = false := by simp [hk]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [solve_spec k (compact k n es) es b (List.nodup_dedup _) (compact_active k n es),
        isolate_compaction k n es b (Nat.pos_of_ne_zero hk) hv]
      simp [feasible]

/--
**Hypergraph $k$-cut for fixed $k$ is in P.** For every natural number $k$, the decision version
of hypergraph $k$-cut is in the complexity class P. That problem accepts a hypergraph on the
vertices $0, \dots, n-1$, given by hyperedges with natural-number costs, and a budget $B$ iff every
hyperedge lists only vertices below $n$ and some partition of the vertices into $k$ non-empty parts
has total cost of the hyperedges meeting two parts at most $B$; inputs that do not decode are
rejected.

Chandrasekaran and Chekuri give, for every fixed $k$, a deterministic polynomial-time algorithm for
hypergraph $k$-cut with non-negative hyperedge costs, which decides this problem.

Source: EGRES Open (Egerváry Research Group), list
of open problems, Minimum k-way cut in a hypergraph,
https://oldlemon.cs.elte.hu/egres/open/Minimum_k-way_cut_in_a_hypergraph; resolution: K.
Chandrasekaran and C. Chekuri, Hypergraph k-cut for fixed k in deterministic polynomial time, FOCS
2020; arXiv:2009.12442, abstract: for hypergraphs with non-negative hyperedge costs and fixed k, a
deterministic polynomial-time algorithm for Hypergraph-k-cut (a least-cost F ⊆ E such that G - F has
at least k components, equivalently a partition of V into k non-empty parts minimizing the cost of
crossing hyperedges), https://arxiv.org/abs/2009.12442.
-/
public theorem hypergraphKCutInP_holds : hypergraphKCutInP := by
  intro k
  change IsPolyTime (hypergraphKCutDec k)
  rw [check_spec]
  open FrameLoop in
    exact PolyRaw.decodeElim
      (polyCanonical_prod polyCanonical_nat
        (polyCanonical_prod (polyCanonical_list
          (polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat))
          polyCanonical_nat))
      (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod (polyDecodable_list
          (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat))
          polyDecodable_nat)) (poly_check k) false

end MathlibExt.Complexity.HypergraphKCutFixedKAMR29Problem0056Wanted
