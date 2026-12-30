/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Blossom.Bounds
public import CSLibExt.Computability.Complexity.PolyTimeKit.List
public import CSLibExt.Computability.Complexity.PolyTimeKit.Loop
public import CSLibExt.Computability.Complexity.PolyTimeKit.NatBasic
public import CSLibExt.Computability.Complexity.PolyTimeKit.ListSlices
public import CSLibExt.Computability.Complexity.PolyTimeKit.NatMagnitude
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edmonds' blossom algorithm runs in polynomial time

The decision procedure `Cslib.Algorithms.Lean.Blossom.matchingAlgo` (well-formedness of an edge
list and a lower bound on the size of a maximum matching) is polynomial-time computable
(`Cslib.Algorithms.Lean.Blossom.isPolyTime_matchingAlgo`), in the sense of
`MetaMathlibExt.ComplexityTheory.IsPolyTime` for the canonical bitstring encodings.

The proof composes closure lemmas of `Cslib.Complexity.PolyTimeKit`, one lemma for every
operation of `CSLibExt.Algorithms.Lean.Graph.Blossom.Defs`, in composed form: if the arguments are
polynomial-time functions of an input $a$ of a polynomial-time decodable type, then so is the
operation applied to them.

* The folds keep sublists of their input, renamed copies of its edges, or entries and positions
  of its lists, so their accumulators stay polynomially bounded.
* The vertex count $n$ of the search bounds the length of its table ($2n$ walks) and its number
  of rounds ($n$), so it is read in unary, and the lemmas for `bfs`, `findWalk`, `descendStep`,
  `improve`, `outerStep` and `maxMatching` take a polynomial bound on $n$.
* The four loops (the search, the shrinking and expansion phases of one augmentation and the
  outer loop) run a number of rounds bounded by the number of edges or vertices, and their states
  stay polynomially bounded by the size bounds of `CSLibExt.Algorithms.Lean.Graph.Blossom.Bounds`.
  Those bounds assume that the edge lists have their endpoints below $n$, so the lemmas for
  `improve`, `outerStep` and `maxMatching` assume it too; in the proofs, an edge list that fails
  this test is replaced by `[]`, which changes nothing where the test passes.
* `matchingAlgo` renumbers the vertices to at most twice the number of edges before the search
  (`vertexList`, `relabel`), so every loop count is polynomial in the input length although the
  input vertex count is written in binary.

A list of $L$ vertices below $2^N$ has an encoding of length at most $L (2N + 1)$, a list of $L$
edges with endpoints below $2^N$ one of length at most $L (6N + 3)$, and every number in a list is
below two to the encoding length of the list; these estimates turn the size bounds into
encoding-length bounds.

## Main statements

* `isPolyTime_improve`, `isPolyTime_maxMatching`: one augmentation and the maximum matching.
* `isPolyTime_matchingAlgo`: the decision procedure.

Every operation `f` of `CSLibExt.Algorithms.Lean.Graph.Blossom.Defs` has a composed lemma
`isPolyTime_f`.

The algorithm is that of [J. Edmonds, *Paths, trees, and flowers*][edmonds1965paths];
polynomial time is the repository's `IsPolyTime`, computability by a multi-stack Turing machine
in time polynomial in the length of the input encoding.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Blossom

open MetaMathlibExt ComplexityTheory BitstringEncoding Cslib.Complexity Cslib.Complexity.PolyTimeKit

/-! ### Encoding lengths -/

section Lengths

variable {β γ : Type} [BitstringEncoding β] [BitstringEncoding γ]

-- The first component of a pair has an encoding at most as long as the pair.
private theorem length_bitEncode_fst_le (p : β × γ) :
    (bitEncode p.1).length ≤ (bitEncode p).length := by
  rw [length_bitEncode_prod p]; omega

-- The second component of a pair has an encoding at most as long as the pair.
private theorem length_bitEncode_snd_le (p : β × γ) :
    (bitEncode p.2).length ≤ (bitEncode p).length := by
  rw [length_bitEncode_prod p]; omega

-- An element of a list has an encoding at most as long as the list.
private theorem length_bitEncode_le_of_mem' {a : β} {l : List β} (h : a ∈ l) :
    (bitEncode a).length ≤ (bitEncode l).length := by
  have := length_bitEncode_le_of_mem h; omega

-- A natural number below `2 ^ N` is encoded by at most `N` bits.
private theorem length_bitEncode_nat_le_of_lt {v N : ℕ} (h : v < 2 ^ N) :
    (bitEncode v).length ≤ N := by
  rw [MetaMathlibExt.BinaryNatEncoding.length_bitEncode]; exact Nat.size_le.mpr h

-- A list of at most `L` vertices below `2 ^ N`.
private theorem length_bitEncode_verts_le {l : List ℕ} {L N : ℕ} (hl : l.length ≤ L)
    (h : VertsLt (2 ^ N) l) : (bitEncode l).length ≤ L * (2 * N + 1) :=
  (length_bitEncode_list_le fun x hx => length_bitEncode_nat_le_of_lt (h x hx)).trans
    (Nat.mul_le_mul_right _ hl)

-- An edge with endpoints below `2 ^ N`.
private theorem length_bitEncode_edge_le {e : ℕ × ℕ} {N : ℕ} (h1 : e.1 < 2 ^ N) (h2 : e.2 < 2 ^ N) :
    (bitEncode e).length ≤ 3 * N + 1 := by
  rw [length_bitEncode_prod]
  have := length_bitEncode_nat_le_of_lt h1
  have := length_bitEncode_nat_le_of_lt h2
  omega

-- A list of at most `L` edges with endpoints below `2 ^ N`.
private theorem length_bitEncode_edges_le {l : List (ℕ × ℕ)} {L N : ℕ} (hl : l.length ≤ L)
    (h : EdgesLt (2 ^ N) l) : (bitEncode l).length ≤ L * (6 * N + 3) := by
  refine (length_bitEncode_list_le (m := 3 * N + 1) fun e he =>
    length_bitEncode_edge_le (h e he).1 (h e he).2).trans ?_
  rw [show 2 * (3 * N + 1) + 1 = 6 * N + 3 by ring]
  exact Nat.mul_le_mul_right _ hl

-- A larger exponent.
private theorem two_pow_mono {M N : ℕ} (h : M ≤ N) : 2 ^ M ≤ 2 ^ N :=
  Nat.pow_le_pow_right (by omega) h

-- Every entry of a list of naturals is below two to the encoding length of the list.
private theorem vertsLt_two_pow (l : List ℕ) : VertsLt (2 ^ (bitEncode l).length) l :=
  fun _ hx => lt_two_pow_length_of_mem hx

-- Every endpoint of an edge list is below two to the encoding length of the list.
private theorem edgesLt_two_pow (l : List (ℕ × ℕ)) : EdgesLt (2 ^ (bitEncode l).length) l := by
  intro e he
  have h1 := length_bitEncode_le_of_mem' he
  have h2 := length_bitEncode_fst_le e
  have h3 := length_bitEncode_snd_le e
  exact ⟨(lt_two_pow_length_bitEncode e.1).trans_le (two_pow_mono (by omega)),
    (lt_two_pow_length_bitEncode e.2).trans_le (two_pow_mono (by omega))⟩

-- A larger bound.
private theorem EdgesLt.mono {b b' : ℕ} {l : List (ℕ × ℕ)} (h : EdgesLt b l) (hb : b ≤ b') :
    EdgesLt b' l :=
  fun e he => ⟨(h e he).1.trans_le hb, (h e he).2.trans_le hb⟩

-- A larger bound.
private theorem VertsLt.mono {b b' : ℕ} {l : List ℕ} (h : VertsLt b l) (hb : b ≤ b') :
    VertsLt b' l :=
  fun x hx => (h x hx).trans_le hb

-- A bound `n ≤ N` on the vertices gives the bound `2 ^ N`.
private theorem EdgesLt.two_pow {n N : ℕ} {l : List (ℕ × ℕ)} (h : EdgesLt n l) (hn : n ≤ N) :
    EdgesLt (2 ^ N) l :=
  h.mono (hn.trans Nat.lt_two_pow_self.le)

-- A bound `n ≤ N` on the vertices gives the bound `2 ^ N`.
private theorem VertsLt.two_pow {n N : ℕ} {l : List ℕ} (h : VertsLt n l) (hn : n ≤ N) :
    VertsLt (2 ^ N) l :=
  h.mono (hn.trans Nat.lt_two_pow_self.le)

end Lengths

/-! ### Running a map on a vertex count in unary -/

section Unary

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

-- Agreeing everywhere with a polynomial-time map.
private theorem isPolyTime_congr {f g : α → β} (hf : IsPolyTime f) (h : ∀ a, f a = g a) :
    IsPolyTime g :=
  funext h ▸ hf

-- A map `g n x` that is polynomial-time when the count `n` is read in unary runs in polynomial
-- time on every polynomially bounded count.
private theorem polyUnary [Decodable α] {g : ℕ → β → γ}
    (hg : IsPolyTime fun p : List Bool × β => g p.1.length p.2) {n : α → ℕ} {x : α → β}
    (hn : IsPolyTime n) (pn : Polynomial ℕ) (hb : ∀ a, n a ≤ pn.eval (bitEncode a).length)
    (hx : IsPolyTime x) : IsPolyTime fun a => g (n a) (x a) := by
  have h := IsPolyTime.comp (polyProd (polyListReplicate hn (isPolyTime_const false) pn hb) hx) hg
  simpa only [Function.comp_def, List.length_replicate] using h

end Unary

/-! ### Basic tests -/

variable {α : Type} [BitstringEncoding α] [Decodable α]

-- `touches` of polynomial-time arguments is polynomial-time.
theorem isPolyTime_touches {x : α → ℕ} {e : α → ℕ × ℕ} (hx : IsPolyTime x)
    (he : IsPolyTime e) : IsPolyTime fun a => touches (x a) (e a) :=
  polyOr (polyEqNat (polyFst he) hx) (polyEqNat (polySnd he) hx)

-- `isPair` of polynomial-time arguments is polynomial-time.
theorem isPolyTime_isPair {u v : α → ℕ} {e : α → ℕ × ℕ} (hu : IsPolyTime u)
    (hv : IsPolyTime v) (he : IsPolyTime e) : IsPolyTime fun a => isPair (u a) (v a) (e a) :=
  polyOr (polyAnd (polyEqNat (polyFst he) hu) (polyEqNat (polySnd he) hv))
    (polyAnd (polyEqNat (polyFst he) hv) (polyEqNat (polySnd he) hu))

-- `hasEdge` of polynomial-time arguments is polynomial-time.
theorem isPolyTime_hasEdge {E : α → List (ℕ × ℕ)} {u v : α → ℕ} (hE : IsPolyTime E)
    (hu : IsPolyTime u) (hv : IsPolyTime v) : IsPolyTime fun a => hasEdge (E a) (u a) (v a) :=
  polyListAny (c := fun a => (u a, v a)) (g := fun t : (ℕ × ℕ) × (ℕ × ℕ) => isPair t.1.1 t.1.2 t.2)
    (polyProd hu hv) hE
    (isPolyTime_isPair (polyFst (polyFst isPolyTime_id)) (polySnd (polyFst isPolyTime_id))
      (polySnd isPolyTime_id))

-- `exposed` of polynomial-time arguments is polynomial-time.
theorem isPolyTime_exposed {M : α → List (ℕ × ℕ)} {x : α → ℕ} (hM : IsPolyTime M)
    (hx : IsPolyTime x) : IsPolyTime fun a => exposed (M a) (x a) :=
  polyNot (polyListAny (c := x) (g := fun t : ℕ × (ℕ × ℕ) => touches t.1 t.2) hx hM
    (isPolyTime_touches (polyFst isPolyTime_id) (polySnd isPolyTime_id)))

-- `memV` of polynomial-time arguments is polynomial-time.
theorem isPolyTime_memV {l : α → List ℕ} {x : α → ℕ} (hl : IsPolyTime l) (hx : IsPolyTime x) :
    IsPolyTime fun a => memV (l a) (x a) :=
  polyListAny (c := x) (g := fun t : ℕ × ℕ => decide (t.2 = t.1)) hx hl
    (polyEqNat (polySnd isPolyTime_id) (polyFst isPolyTime_id))

-- `other` of polynomial-time arguments is polynomial-time.
theorem isPolyTime_other {x : α → ℕ} {e : α → ℕ × ℕ} (hx : IsPolyTime x) (he : IsPolyTime e) :
    IsPolyTime fun a => other (x a) (e a) :=
  polyIf (polyEqNat (polyFst he) hx) (polySnd he) (polyFst he)

/-! ### Positions, filters and pairs -/

-- `idxOf` on pairs `(l, y)`.
private theorem poly_idxOf : IsPolyTime fun p : List ℕ × ℕ => idxOf p.1 p.2 :=
  polyFoldl (c := fun p : List ℕ × ℕ => p) (l := fun p => List.range p.1.length)
    (init := fun p => p.1.length)
    (f := fun t : (List ℕ × ℕ) × ℕ × ℕ =>
      if decide (t.2.1 = t.1.1.length) && decide (t.1.1.getD t.2.2 0 = t.1.2) then t.2.2
      else t.2.1)
    isPolyTime_id
    (polyListRange (polyListLength (polyFst isPolyTime_id)) Polynomial.X fun p => by
      rw [Polynomial.eval_X]
      exact (length_le_length_bitEncode p.1).trans (length_bitEncode_fst_le p))
    (polyListLength (polyFst isPolyTime_id))
    (polyIf (polyAnd
        (polyEqNat (polyFst (polySnd isPolyTime_id))
          (polyListLength (polyFst (polyFst isPolyTime_id))))
        (polyEqNat (polyListGetD (polyFst (polyFst isPolyTime_id)) (polySnd (polySnd isPolyTime_id))
          (isPolyTime_const 0)) (polySnd (polyFst isPolyTime_id))))
      (polySnd (polySnd isPolyTime_id)) (polyFst (polySnd isPolyTime_id)))
    Polynomial.X fun p j _ => by
      change (bitEncode (((List.range p.1.length).take j).foldl
        (fun r i => if decide (r = p.1.length) && decide (p.1.getD i 0 = p.2) then i else r)
        p.1.length)).length ≤ _
      rw [MetaMathlibExt.BinaryNatEncoding.length_bitEncode, Polynomial.eval_X]
      have h1 := (idxOf_bound p.1 p.2).2 j
      have h2 := length_le_length_bitEncode p.1
      have h3 := length_bitEncode_fst_le p
      exact (size_le_self _).trans (by omega)

-- `idxOf` of polynomial-time arguments is polynomial-time.
theorem isPolyTime_idxOf {l : α → List ℕ} {y : α → ℕ} (hl : IsPolyTime l) (hy : IsPolyTime y) :
    IsPolyTime fun a => idxOf (l a) (y a) :=
  IsPolyTime.comp (polyProd hl hy) poly_idxOf

-- `dropTouch` on pairs `(x, M)`.
private theorem poly_dropTouch : IsPolyTime fun p : ℕ × List (ℕ × ℕ) => dropTouch p.1 p.2 :=
  polyFoldl (c := fun p : ℕ × List (ℕ × ℕ) => p.1) (l := fun p => p.2) (init := fun _ => [])
    (f := fun t : ℕ × List (ℕ × ℕ) × (ℕ × ℕ) =>
      if touches t.1 t.2.2 then t.2.1 else t.2.1 ++ [t.2.2])
    (polyFst isPolyTime_id) (polySnd isPolyTime_id) (isPolyTime_const [])
    (polyIf (isPolyTime_touches (polyFst isPolyTime_id) (polySnd (polySnd isPolyTime_id)))
      (polyFst (polySnd isPolyTime_id))
      (polyListAppend (polyFst (polySnd isPolyTime_id))
        (polyCons (polySnd (polySnd isPolyTime_id)) (isPolyTime_const []))))
    Polynomial.X fun p j _ => by
      change (bitEncode (dropTouch p.1 (p.2.take j))).length ≤ _
      rw [Polynomial.eval_X]
      exact (length_bitEncode_sublist
        ((dropTouch_bound _ _).1.trans (List.take_sublist j p.2))).trans
        (length_bitEncode_snd_le p)

-- `dropTouch` of polynomial-time arguments is polynomial-time.
theorem isPolyTime_dropTouch {x : α → ℕ} {M : α → List (ℕ × ℕ)} (hx : IsPolyTime x)
    (hM : IsPolyTime M) : IsPolyTime fun a => dropTouch (x a) (M a) :=
  IsPolyTime.comp (polyProd hx hM) poly_dropTouch

-- `pairsOf` on lists.
private theorem poly_pairsOf : IsPolyTime fun l : List ℕ => pairsOf l :=
  polyListRangeMap (n := fun l : List ℕ => l.length / 2) (c := fun l => l)
    (g := fun t : List ℕ × ℕ => (t.1.getD (2 * t.2) 0, t.1.getD (2 * t.2 + 1) 0))
    (polyDiv2Nat (polyListLength isPolyTime_id)) isPolyTime_id
    (polyProd
      (polyListGetD (polyFst isPolyTime_id)
        (polyMulNat (isPolyTime_const 2) (polySnd isPolyTime_id))
        (isPolyTime_const 0))
      (polyListGetD (polyFst isPolyTime_id)
        (polySuccNat (polyMulNat (isPolyTime_const 2) (polySnd isPolyTime_id)))
        (isPolyTime_const 0)))
    Polynomial.X fun l => by
      rw [Polynomial.eval_X]
      exact (Nat.div_le_self _ _).trans (length_le_length_bitEncode l)

-- `pairsOf` of a polynomial-time argument is polynomial-time.
omit [Decodable α] in
theorem isPolyTime_pairsOf {l : α → List ℕ} (hl : IsPolyTime l) :
    IsPolyTime fun a => pairsOf (l a) :=
  IsPolyTime.comp hl poly_pairsOf

-- `wellFormed` of polynomial-time arguments is polynomial-time.
theorem isPolyTime_wellFormed {n : α → ℕ} {E : α → List (ℕ × ℕ)} (hn : IsPolyTime n)
    (hE : IsPolyTime E) : IsPolyTime fun a => wellFormed (n a) (E a) :=
  polyListAll (c := n)
    (g := fun t : ℕ × (ℕ × ℕ) =>
      decide (t.2.1 < t.1) && decide (t.2.2 < t.1) && !decide (t.2.1 = t.2.2)) hn hE
    (polyAnd (polyAnd (polyLtNat (polyFst (polySnd isPolyTime_id)) (polyFst isPolyTime_id))
        (polyLtNat (polySnd (polySnd isPolyTime_id)) (polyFst isPolyTime_id)))
      (polyNot (polyEqNat (polyFst (polySnd isPolyTime_id)) (polySnd (polySnd isPolyTime_id)))))

/-! ### Tables -/

-- A list that is empty or an entry of `W` is encoded within the encoding of `W`.
private theorem length_bitEncode_le_of_mem_or_nil {w : List ℕ} {W : List (List ℕ)}
    (h : w ∈ W ∨ w = []) : (bitEncode w).length ≤ (bitEncode W).length := by
  rcases h with h | rfl
  · exact length_bitEncode_le_of_mem' h
  · exact Nat.zero_le _

/-! ### One extension of the search -/

-- `extendTo` on tuples `(E, M, W, x, odd)`.
private theorem poly_extendTo :
    IsPolyTime fun p : List (ℕ × ℕ) × List (ℕ × ℕ) × List (List ℕ) × ℕ × Bool =>
      extendTo p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  have hM : IsPolyTime fun t : (List (ℕ × ℕ) × List (ℕ × ℕ) × List (List ℕ) × ℕ × Bool) ×
      List ℕ × (ℕ × ℕ) => t.1.2.1 := polyFst (polySnd (polyFst isPolyTime_id))
  have hW : IsPolyTime fun t : (List (ℕ × ℕ) × List (ℕ × ℕ) × List (List ℕ) × ℕ × Bool) ×
      List ℕ × (ℕ × ℕ) => t.1.2.2.1 := polyFst (polySnd (polySnd (polyFst isPolyTime_id)))
  have hx : IsPolyTime fun t : (List (ℕ × ℕ) × List (ℕ × ℕ) × List (List ℕ) × ℕ × Bool) ×
      List ℕ × (ℕ × ℕ) => t.1.2.2.2.1 :=
    polyFst (polySnd (polySnd (polySnd (polyFst isPolyTime_id))))
  have hodd : IsPolyTime fun t : (List (ℕ × ℕ) × List (ℕ × ℕ) × List (List ℕ) × ℕ × Bool) ×
      List ℕ × (ℕ × ℕ) => t.1.2.2.2.2 :=
    polySnd (polySnd (polySnd (polySnd (polyFst isPolyTime_id))))
  have hacc : IsPolyTime fun t : (List (ℕ × ℕ) × List (ℕ × ℕ) × List (List ℕ) × ℕ × Bool) ×
      List ℕ × (ℕ × ℕ) => t.2.1 := polyFst (polySnd isPolyTime_id)
  have he : IsPolyTime fun t : (List (ℕ × ℕ) × List (ℕ × ℕ) × List (List ℕ) × ℕ × Bool) ×
      List ℕ × (ℕ × ℕ) => t.2.2 := polySnd (polySnd isPolyTime_id)
  have ho := isPolyTime_other hx he
  have hget := polyListGetD hW
    (polyAddNat (polyMulNat (isPolyTime_const 2) ho)
      (polyIf hodd (isPolyTime_const 0) (isPolyTime_const 1)))
    (isPolyTime_const [])
  refine polyFoldl
    (c := fun p : List (ℕ × ℕ) × List (ℕ × ℕ) × List (List ℕ) × ℕ × Bool => p)
    (l := fun p => p.1) (init := fun _ => [])
    (f := fun t : (List (ℕ × ℕ) × List (ℕ × ℕ) × List (List ℕ) × ℕ × Bool) ×
        List ℕ × (ℕ × ℕ) =>
      if decide (t.2.1.length = 0) && touches t.1.2.2.2.1 t.2.2 &&
          (if t.1.2.2.2.2 then !hasEdge t.1.2.1 t.1.2.2.2.1 (other t.1.2.2.2.1 t.2.2)
            else hasEdge t.1.2.1 t.1.2.2.2.1 (other t.1.2.2.2.1 t.2.2)) &&
          !decide ((t.1.2.2.1.getD (2 * other t.1.2.2.2.1 t.2.2 +
            (if t.1.2.2.2.2 then 0 else 1)) []).length = 0) then
        t.1.2.2.2.1 :: t.1.2.2.1.getD (2 * other t.1.2.2.2.1 t.2.2 +
          (if t.1.2.2.2.2 then 0 else 1)) []
      else t.2.1)
    isPolyTime_id (polyFst isPolyTime_id) (isPolyTime_const [])
    (polyIf (polyAnd (polyAnd (polyAnd (polyEqNat (polyListLength hacc) (isPolyTime_const 0))
          (isPolyTime_touches hx he))
          (polyIf hodd (polyNot (isPolyTime_hasEdge hM hx ho)) (isPolyTime_hasEdge hM hx ho)))
        (polyNot (polyEqNat (polyListLength hget) (isPolyTime_const 0))))
      (polyCons hx hget) hacc)
    (Polynomial.C 3 * Polynomial.X + 1) fun p j _ => ?_
  change (bitEncode (extendTo (p.1.take j) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)).length ≤ _
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  have h1 := length_bitEncode_snd_le p
  have h2 := length_bitEncode_snd_le p.2
  have h3 := length_bitEncode_fst_le p.2.2
  have h4 := length_bitEncode_snd_le p.2.2
  have h5 := length_bitEncode_fst_le p.2.2.2
  rcases extendTo_cases (p.1.take j) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 with h | ⟨w, hw, h⟩
  · rw [h]; exact Nat.zero_le _
  · rw [h, length_bitEncode_cons]
    have := length_bitEncode_le_of_mem_or_nil hw
    omega

-- `extendTo` of polynomial-time arguments is polynomial-time.
theorem isPolyTime_extendTo {E M : α → List (ℕ × ℕ)} {W : α → List (List ℕ)} {x : α → ℕ}
    {odd : α → Bool} (hE : IsPolyTime E) (hM : IsPolyTime M) (hW : IsPolyTime W)
    (hx : IsPolyTime x) (hodd : IsPolyTime odd) :
    IsPolyTime fun a => extendTo (E a) (M a) (W a) (x a) (odd a) :=
  IsPolyTime.comp (polyProd hE (polyProd hM (polyProd hW (polyProd hx hodd)))) poly_extendTo

/-! ### Rounds of the search -/

-- `bfsStep` with the vertex count in unary.
private theorem poly_bfsStepU :
    IsPolyTime fun p : List Bool × List (ℕ × ℕ) × List (ℕ × ℕ) × List (List ℕ) =>
      bfsStep p.1.length p.2.1 p.2.2.1 p.2.2.2 := by
  have hW : IsPolyTime fun t : (List (ℕ × ℕ) × List (ℕ × ℕ) × List (List ℕ)) × ℕ => t.1.2.2 :=
    polySnd (polySnd (polyFst isPolyTime_id))
  have hs : IsPolyTime fun t : (List (ℕ × ℕ) × List (ℕ × ℕ) × List (List ℕ)) × ℕ => t.2 :=
    polySnd isPolyTime_id
  have hget := polyListGetD hW hs (isPolyTime_const [])
  exact polyListRangeMap
    (n := fun p : List Bool × List (ℕ × ℕ) × List (ℕ × ℕ) × List (List ℕ) => 2 * p.1.length)
    (c := fun p => p.2)
    (g := fun t : (List (ℕ × ℕ) × List (ℕ × ℕ) × List (List ℕ)) × ℕ =>
      if decide ((t.1.2.2.getD t.2 []).length = 0) then
        extendTo t.1.1 t.1.2.1 t.1.2.2 (t.2 / 2) (decide (t.2 % 2 = 1))
      else t.1.2.2.getD t.2 [])
    (polyMulNat (isPolyTime_const 2) (polyListLength (polyFst isPolyTime_id)))
    (polySnd isPolyTime_id)
    (polyIf (polyEqNat (polyListLength hget) (isPolyTime_const 0))
      (isPolyTime_extendTo (polyFst (polyFst isPolyTime_id))
        (polyFst (polySnd (polyFst isPolyTime_id))) hW
        (polyDiv2Nat hs) (polyEqNat (polyMod2Nat hs) (isPolyTime_const 1)))
      hget)
    (Polynomial.C 2 * Polynomial.X) fun p => by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have := (length_le_length_bitEncode p.1).trans (length_bitEncode_fst_le p)
      omega

-- `bfsStep` of polynomial-time arguments is polynomial-time when the vertex count is
-- polynomially bounded.
theorem isPolyTime_bfsStep {n : α → ℕ} {E M : α → List (ℕ × ℕ)} {W : α → List (List ℕ)}
    (hn : IsPolyTime n) (pn : Polynomial ℕ) (hb : ∀ a, n a ≤ pn.eval (bitEncode a).length)
    (hE : IsPolyTime E) (hM : IsPolyTime M) (hW : IsPolyTime W) :
    IsPolyTime fun a => bfsStep (n a) (E a) (M a) (W a) :=
  polyUnary (g := fun n (q : List (ℕ × ℕ) × List (ℕ × ℕ) × List (List ℕ)) =>
    bfsStep n q.1 q.2.1 q.2.2) poly_bfsStepU hn pn hb (polyProd hE (polyProd hM hW))

-- `bfsInit` with the vertex count in unary.
private theorem poly_bfsInitU :
    IsPolyTime fun p : List Bool × List (ℕ × ℕ) => bfsInit p.1.length p.2 := by
  have hs : IsPolyTime fun t : List (ℕ × ℕ) × ℕ => t.2 := polySnd isPolyTime_id
  exact polyListRangeMap (n := fun p : List Bool × List (ℕ × ℕ) => 2 * p.1.length)
    (c := fun p => p.2)
    (g := fun t : List (ℕ × ℕ) × ℕ =>
      if decide (t.2 % 2 = 0) && exposed t.1 (t.2 / 2) then [t.2 / 2] else [])
    (polyMulNat (isPolyTime_const 2) (polyListLength (polyFst isPolyTime_id)))
    (polySnd isPolyTime_id)
    (polyIf (polyAnd (polyEqNat (polyMod2Nat hs) (isPolyTime_const 0))
        (isPolyTime_exposed (polyFst isPolyTime_id) (polyDiv2Nat hs)))
      (polyCons (polyDiv2Nat hs) (isPolyTime_const [])) (isPolyTime_const []))
    (Polynomial.C 2 * Polynomial.X) fun p => by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have := (length_le_length_bitEncode p.1).trans (length_bitEncode_fst_le p)
      omega

-- `bfsInit` of polynomial-time arguments is polynomial-time when the vertex count is
-- polynomially bounded.
theorem isPolyTime_bfsInit {n : α → ℕ} {M : α → List (ℕ × ℕ)} (hn : IsPolyTime n)
    (pn : Polynomial ℕ) (hb : ∀ a, n a ≤ pn.eval (bitEncode a).length) (hM : IsPolyTime M) :
    IsPolyTime fun a => bfsInit (n a) (M a) :=
  polyUnary (g := fun n (q : List (ℕ × ℕ)) => bfsInit n q) poly_bfsInitU hn pn hb hM

-- Encoding length of a search table: `2n` walks of at most `n + 1` vertices below `n`.
private theorem length_bitEncode_table_le {W : List (List ℕ)} {n N : ℕ} (hn : n ≤ N)
    (hl : W.length = 2 * n) (hw : ∀ w ∈ W, w.length ≤ n + 1 ∧ VertsLt n w) :
    (bitEncode W).length ≤ 2 * N * (2 * ((N + 1) * (2 * N + 1)) + 1) := by
  refine (length_bitEncode_list_le (m := (N + 1) * (2 * N + 1)) fun w hw' =>
    length_bitEncode_verts_le (by have := (hw w hw').1; omega) ((hw w hw').2.two_pow hn)).trans ?_
  rw [hl]
  gcongr

-- `bfs` with the vertex count in unary.
private theorem poly_bfsU :
    IsPolyTime fun p : List Bool × List (ℕ × ℕ) × List (ℕ × ℕ) =>
      bfs p.1.length p.2.1 p.2.2 :=
  polyIterate (ctx := fun p : List Bool × List (ℕ × ℕ) × List (ℕ × ℕ) => p)
    (init := fun p => bfsInit p.1.length p.2.2) (k := fun p => p.1.length)
    (step := fun t : (List Bool × List (ℕ × ℕ) × List (ℕ × ℕ)) × List (List ℕ) =>
      bfsStep t.1.1.length t.1.2.1 t.1.2.2 t.2)
    isPolyTime_id
    (IsPolyTime.comp (polyProd (polyFst isPolyTime_id) (polySnd (polySnd isPolyTime_id)))
      poly_bfsInitU)
    (polyListLength (polyFst isPolyTime_id))
    (IsPolyTime.comp
      (polyProd (polyFst (polyFst isPolyTime_id))
        (polyProd (polyFst (polySnd (polyFst isPolyTime_id)))
          (polyProd (polySnd (polySnd (polyFst isPolyTime_id))) (polySnd isPolyTime_id))))
      poly_bfsStepU)
    Polynomial.X
    (fun p => by
      rw [Polynomial.eval_X]
      exact (length_le_length_bitEncode p.1).trans (length_bitEncode_fst_le p))
    (Polynomial.C 2 * Polynomial.X *
      (Polynomial.C 2 * ((Polynomial.X + 1) * (Polynomial.C 2 * Polynomial.X + 1)) + 1))
    fun p j hj => by
      change (bitEncode ((bfsStep p.1.length p.2.1 p.2.2)^[j]
        (bfsInit p.1.length p.2.2))).length ≤ _
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one]
      have hn := (length_le_length_bitEncode p.1).trans (length_bitEncode_fst_le p)
      obtain ⟨h1, h2⟩ := bfs_iterate_bound p.1.length p.2.1 p.2.2 j
      exact length_bitEncode_table_le hn h1 fun w hw =>
        ⟨(h2 w hw).1.trans (by omega), (h2 w hw).2⟩

-- `bfs` of polynomial-time arguments is polynomial-time when the vertex count is
-- polynomially bounded.
theorem isPolyTime_bfs {n : α → ℕ} {E M : α → List (ℕ × ℕ)} (hn : IsPolyTime n)
    (pn : Polynomial ℕ) (hb : ∀ a, n a ≤ pn.eval (bitEncode a).length) (hE : IsPolyTime E)
    (hM : IsPolyTime M) : IsPolyTime fun a => bfs (n a) (E a) (M a) :=
  polyUnary (g := fun n (q : List (ℕ × ℕ) × List (ℕ × ℕ)) => bfs n q.1 q.2) poly_bfsU hn pn hb
    (polyProd hE hM)

/-! ### Picking a walk -/

-- `pickWalk` with the vertex count in unary.
private theorem poly_pickWalkU :
    IsPolyTime fun p : List Bool × List (ℕ × ℕ) × List (List ℕ) =>
      pickWalk p.1.length p.2.1 p.2.2 :=
  polyFoldl (c := fun p : List Bool × List (ℕ × ℕ) × List (List ℕ) => p.2)
    (l := fun p => List.range p.1.length) (init := fun _ => [])
    (f := fun t : (List (ℕ × ℕ) × List (List ℕ)) × List ℕ × ℕ =>
      if decide (t.2.1.length = 0) && exposed t.1.1 t.2.2 then t.1.2.getD (2 * t.2.2 + 1) []
      else t.2.1)
    (polySnd isPolyTime_id)
    (polyListRange (polyListLength (polyFst isPolyTime_id)) Polynomial.X fun p => by
      rw [Polynomial.eval_X]
      exact (length_le_length_bitEncode p.1).trans (length_bitEncode_fst_le p))
    (isPolyTime_const [])
    (polyIf (polyAnd
          (polyEqNat (polyListLength (polyFst (polySnd isPolyTime_id))) (isPolyTime_const 0))
        (isPolyTime_exposed (polyFst (polyFst isPolyTime_id)) (polySnd (polySnd isPolyTime_id))))
      (polyListGetD (polySnd (polyFst isPolyTime_id))
        (polySuccNat (polyMulNat (isPolyTime_const 2) (polySnd (polySnd isPolyTime_id))))
        (isPolyTime_const []))
      (polyFst (polySnd isPolyTime_id)))
    Polynomial.X fun p j _ => by
      rw [Polynomial.eval_X]
      have hinv : ∀ l : List ℕ, ((l.foldl (fun acc x =>
          if decide (acc.length = 0) && exposed p.2.1 x then p.2.2.getD (2 * x + 1) []
          else acc) []) ∈ p.2.2 ∨ (l.foldl (fun acc x =>
          if decide (acc.length = 0) && exposed p.2.1 x then p.2.2.getD (2 * x + 1) []
          else acc) []) = []) := fun l =>
        List.foldlRecOn (motive := fun acc : List ℕ => acc ∈ p.2.2 ∨ acc = []) l _ (Or.inr rfl)
          fun acc h x _ => by
            split
            · exact getD_mem_or _ _ _
            · exact h
      exact (length_bitEncode_le_of_mem_or_nil (hinv _)).trans
        ((length_bitEncode_snd_le p.2).trans (length_bitEncode_snd_le p))

-- `pickWalk` of polynomial-time arguments is polynomial-time when the vertex count is
-- polynomially bounded.
theorem isPolyTime_pickWalk {n : α → ℕ} {M : α → List (ℕ × ℕ)} {W : α → List (List ℕ)}
    (hn : IsPolyTime n) (pn : Polynomial ℕ) (hb : ∀ a, n a ≤ pn.eval (bitEncode a).length)
    (hM : IsPolyTime M) (hW : IsPolyTime W) : IsPolyTime fun a => pickWalk (n a) (M a) (W a) :=
  polyUnary (g := fun n (q : List (ℕ × ℕ) × List (List ℕ)) => pickWalk n q.1 q.2)
    poly_pickWalkU hn pn hb (polyProd hM hW)

-- `findWalk` with the vertex count in unary.
private theorem poly_findWalkU :
    IsPolyTime fun p : List Bool × List (ℕ × ℕ) × List (ℕ × ℕ) =>
      findWalk p.1.length p.2.1 p.2.2 :=
  IsPolyTime.comp
    (polyProd (polyFst isPolyTime_id) (polyProd (polySnd (polySnd isPolyTime_id)) poly_bfsU))
    poly_pickWalkU

-- `findWalk` of polynomial-time arguments is polynomial-time when the vertex count is
-- polynomially bounded.
theorem isPolyTime_findWalk {n : α → ℕ} {E M : α → List (ℕ × ℕ)} (hn : IsPolyTime n)
    (pn : Polynomial ℕ) (hb : ∀ a, n a ≤ pn.eval (bitEncode a).length) (hE : IsPolyTime E)
    (hM : IsPolyTime M) : IsPolyTime fun a => findWalk (n a) (E a) (M a) :=
  polyUnary (g := fun n (q : List (ℕ × ℕ) × List (ℕ × ℕ)) => findWalk n q.1 q.2) poly_findWalkU
    hn pn hb (polyProd hE hM)

/-! ### Loop erasure -/

-- `eraseStep` of polynomial-time arguments is polynomial-time.
theorem isPolyTime_eraseStep {st : α → List ℕ × ℕ × Bool} {y : α → ℕ} (hst : IsPolyTime st)
    (hy : IsPolyTime y) : IsPolyTime fun a => eraseStep (st a) (y a) := by
  have h1 := polyFst hst
  have hi := isPolyTime_idxOf h1 hy
  exact polyIf (polySnd (polySnd hst)) hst
    (polyIf (polyEqNat hi (polyListLength h1))
      (polyProd (polyCons hy h1) (polyProd (isPolyTime_const 0) (isPolyTime_const false)))
      (polyIf (polyEqNat (polyMod2Nat hi) (isPolyTime_const 1))
        (polyProd (polyListDrop hi h1) (polyProd (isPolyTime_const 0) (isPolyTime_const false)))
        (polyProd h1 (polyProd hi (isPolyTime_const true)))))

-- `eraseLoops` on walks.
private theorem poly_eraseLoops : IsPolyTime fun w : List ℕ => eraseLoops w :=
  polyFoldl (c := fun _ : List ℕ => false) (l := fun w => w) (init := fun _ => ([], 0, false))
    (f := fun t : Bool × (List ℕ × ℕ × Bool) × ℕ => eraseStep t.2.1 t.2.2)
    (isPolyTime_const false) isPolyTime_id (isPolyTime_const ([], 0, false))
    (isPolyTime_eraseStep (polyFst (polySnd isPolyTime_id)) (polySnd (polySnd isPolyTime_id)))
    (Polynomial.C 2 * (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) + 1 +
      (Polynomial.C 2 * Polynomial.X + 1 + 1)) fun w j _ => by
      change (bitEncode (eraseLoops (w.take j))).length ≤ _
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one]
      obtain ⟨h1, h2, h3⟩ := eraseLoops_bound w j
      have hw := length_le_length_bitEncode w
      have hl := length_bitEncode_verts_le (L := (bitEncode w).length) (by omega)
        (fun x hx => vertsLt_two_pow w x (h2 x hx))
      rw [length_bitEncode_prod, length_bitEncode_prod,
        MetaMathlibExt.BinaryNatEncoding.length_bitEncode, length_bitEncode_bool]
      have hs := size_le_self (eraseLoops (w.take j)).2.1
      omega

-- `eraseLoops` of a polynomial-time argument is polynomial-time.
omit [Decodable α] in
theorem isPolyTime_eraseLoops {w : α → List ℕ} (hw : IsPolyTime w) :
    IsPolyTime fun a => eraseLoops (w a) :=
  IsPolyTime.comp hw poly_eraseLoops

/-! ### Flipping along a path -/

-- `flipPath` on pairs `(P, M)`.
private theorem poly_flipPath : IsPolyTime fun p : List ℕ × List (ℕ × ℕ) => flipPath p.1 p.2 :=
  polyListAppend
    (polyFoldl (c := fun p : List ℕ × List (ℕ × ℕ) => p.1) (l := fun p => p.2)
      (init := fun _ => [])
      (f := fun t : List ℕ × List (ℕ × ℕ) × (ℕ × ℕ) =>
        if memV t.1 t.2.2.1 || memV t.1 t.2.2.2 then t.2.1 else t.2.1 ++ [t.2.2])
      (polyFst isPolyTime_id) (polySnd isPolyTime_id) (isPolyTime_const [])
      (polyIf (polyOr
            (isPolyTime_memV (polyFst isPolyTime_id) (polyFst (polySnd (polySnd isPolyTime_id))))
          (isPolyTime_memV (polyFst isPolyTime_id) (polySnd (polySnd (polySnd isPolyTime_id)))))
        (polyFst (polySnd isPolyTime_id))
        (polyListAppend (polyFst (polySnd isPolyTime_id))
          (polyCons (polySnd (polySnd isPolyTime_id)) (isPolyTime_const []))))
      Polynomial.X fun p j _ => by
        rw [Polynomial.eval_X]
        exact (length_bitEncode_sublist ((flipPath_bound p.1 p.2).2.2 j)).trans
          (length_bitEncode_snd_le p))
    (isPolyTime_pairsOf (polyFst isPolyTime_id))

-- `flipPath` of polynomial-time arguments is polynomial-time.
theorem isPolyTime_flipPath {P : α → List ℕ} {M : α → List (ℕ × ℕ)} (hP : IsPolyTime P)
    (hM : IsPolyTime M) : IsPolyTime fun a => flipPath (P a) (M a) :=
  IsPolyTime.comp (polyProd hP hM) poly_flipPath

/-! ### Shrinking a cycle -/

-- `contractV` of polynomial-time arguments is polynomial-time.
theorem isPolyTime_contractV {C : α → List ℕ} {v : α → ℕ} (hC : IsPolyTime C)
    (hv : IsPolyTime v) : IsPolyTime fun a => contractV (C a) (v a) :=
  polyIf (isPolyTime_memV hC hv) (polyListGetD hC (isPolyTime_const 0) (isPolyTime_const 0)) hv

-- `contract` on pairs `(C, E)`.
private theorem poly_contract : IsPolyTime fun p : List ℕ × List (ℕ × ℕ) => contract p.1 p.2 := by
  have hC : IsPolyTime fun t : List ℕ × List (ℕ × ℕ) × (ℕ × ℕ) => t.1 := polyFst isPolyTime_id
  have h1 := isPolyTime_contractV hC (polyFst (polySnd (polySnd isPolyTime_id)))
  have h2 := isPolyTime_contractV hC (polySnd (polySnd (polySnd isPolyTime_id)))
  refine polyFoldl (c := fun p : List ℕ × List (ℕ × ℕ) => p.1) (l := fun p => p.2)
    (init := fun _ => [])
    (f := fun t : List ℕ × List (ℕ × ℕ) × (ℕ × ℕ) =>
      if decide (contractV t.1 t.2.2.1 = contractV t.1 t.2.2.2) then t.2.1
      else t.2.1 ++ [(contractV t.1 t.2.2.1, contractV t.1 t.2.2.2)])
    (polyFst isPolyTime_id) (polySnd isPolyTime_id) (isPolyTime_const [])
    (polyIf (polyEqNat h1 h2) (polyFst (polySnd isPolyTime_id))
      (polyListAppend (polyFst (polySnd isPolyTime_id))
        (polyCons (polyProd h1 h2) (isPolyTime_const []))))
    (Polynomial.X * (Polynomial.C 6 * Polynomial.X + Polynomial.C 3)) fun p j _ => ?_
  change (bitEncode (contract p.1 (p.2.take j))).length ≤ _
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hb := contract_bound p.1 (p.2.take j)
  have h1 := length_bitEncode_fst_le p
  have h2 := length_bitEncode_snd_le p
  have hE : EdgesLt (2 ^ (bitEncode p).length) (p.2.take j) := fun e he =>
    (edgesLt_two_pow p.2).mono (two_pow_mono h2) e (List.mem_of_mem_take he)
  have hl : (contract p.1 (p.2.take j)).length ≤ (bitEncode p).length :=
    hb.1.trans ((List.length_take_le' j p.2).trans
      ((length_le_length_bitEncode p.2).trans h2))
  exact length_bitEncode_edges_le hl
    (hb.2.2 _ hE ((vertsLt_two_pow p.1).mono (two_pow_mono h1)))

-- `contract` of polynomial-time arguments is polynomial-time.
theorem isPolyTime_contract {C : α → List ℕ} {E : α → List (ℕ × ℕ)} (hC : IsPolyTime C)
    (hE : IsPolyTime E) : IsPolyTime fun a => contract (C a) (E a) :=
  IsPolyTime.comp (polyProd hC hE) poly_contract

/-! ### Expanding a shrunken cycle -/

-- `partnerOf` on pairs `(x, N)`.
private theorem poly_partnerOf : IsPolyTime fun p : ℕ × List (ℕ × ℕ) => partnerOf p.1 p.2 :=
  polyFoldl (c := fun p : ℕ × List (ℕ × ℕ) => p.1) (l := fun p => p.2) (init := fun p => p.1)
    (f := fun t : ℕ × ℕ × (ℕ × ℕ) => if touches t.1 t.2.2 then other t.1 t.2.2 else t.2.1)
    (polyFst isPolyTime_id) (polySnd isPolyTime_id) (polyFst isPolyTime_id)
    (polyIf (isPolyTime_touches (polyFst isPolyTime_id) (polySnd (polySnd isPolyTime_id)))
      (isPolyTime_other (polyFst isPolyTime_id) (polySnd (polySnd isPolyTime_id)))
      (polyFst (polySnd isPolyTime_id)))
    Polynomial.X fun p j _ => by
      change (bitEncode (partnerOf p.1 (p.2.take j))).length ≤ _
      rw [Polynomial.eval_X]
      have h1 := length_bitEncode_fst_le p
      have h2 := length_bitEncode_snd_le p
      refine length_bitEncode_nat_le_of_lt ((partnerOf_bound p.1 (p.2.take j)).2 _
        ((lt_two_pow_length_bitEncode p.1).trans_le (two_pow_mono h1)) fun e he => ?_)
      exact (edgesLt_two_pow p.2).mono (two_pow_mono h2) e (List.mem_of_mem_take he)

-- `partnerOf` of polynomial-time arguments is polynomial-time.
theorem isPolyTime_partnerOf {x : α → ℕ} {N : α → List (ℕ × ℕ)} (hx : IsPolyTime x)
    (hN : IsPolyTime N) : IsPolyTime fun a => partnerOf (x a) (N a) :=
  IsPolyTime.comp (polyProd hx hN) poly_partnerOf

-- `entryOf` on tuples `(E, C, y)`.
private theorem poly_entryOf :
    IsPolyTime fun p : List (ℕ × ℕ) × List ℕ × ℕ => entryOf p.1 p.2.1 p.2.2 := by
  have hC : IsPolyTime fun t : (List ℕ × ℕ) × ℕ × (ℕ × ℕ) => t.1.1 :=
    polyFst (polyFst isPolyTime_id)
  have hy : IsPolyTime fun t : (List ℕ × ℕ) × ℕ × (ℕ × ℕ) => t.1.2 :=
    polySnd (polyFst isPolyTime_id)
  have he : IsPolyTime fun t : (List ℕ × ℕ) × ℕ × (ℕ × ℕ) => t.2.2 :=
    polySnd (polySnd isPolyTime_id)
  have ho := isPolyTime_other hy he
  refine polyFoldl (c := fun p : List (ℕ × ℕ) × List ℕ × ℕ => p.2) (l := fun p => p.1)
    (init := fun p => p.2.2)
    (f := fun t : (List ℕ × ℕ) × ℕ × (ℕ × ℕ) =>
      if decide (t.2.1 = t.1.2) && touches t.1.2 t.2.2 && memV t.1.1 (other t.1.2 t.2.2) then
        other t.1.2 t.2.2
      else t.2.1)
    (polySnd isPolyTime_id) (polyFst isPolyTime_id) (polySnd (polySnd isPolyTime_id))
    (polyIf (polyAnd (polyAnd (polyEqNat (polyFst (polySnd isPolyTime_id)) hy)
        (isPolyTime_touches hy he)) (isPolyTime_memV hC ho)) ho (polyFst (polySnd isPolyTime_id)))
    Polynomial.X fun p j _ => ?_
  change (bitEncode (entryOf (p.1.take j) p.2.1 p.2.2)).length ≤ _
  rw [Polynomial.eval_X]
  have h1 := length_bitEncode_snd_le p
  have h2 := length_bitEncode_fst_le p.2
  have h3 := length_bitEncode_snd_le p.2
  exact length_bitEncode_nat_le_of_lt ((entryOf_bound (p.1.take j) p.2.1 p.2.2).2 _
    ((lt_two_pow_length_bitEncode p.2.2).trans_le (two_pow_mono (by omega)))
    ((vertsLt_two_pow p.2.1).mono (two_pow_mono (by omega))))

-- `entryOf` of polynomial-time arguments is polynomial-time.
theorem isPolyTime_entryOf {E : α → List (ℕ × ℕ)} {C : α → List ℕ} {y : α → ℕ}
    (hE : IsPolyTime E) (hC : IsPolyTime C) (hy : IsPolyTime y) :
    IsPolyTime fun a => entryOf (E a) (C a) (y a) :=
  IsPolyTime.comp (polyProd hE (polyProd hC hy)) poly_entryOf

-- `rotateTo` of polynomial-time arguments is polynomial-time.
theorem isPolyTime_rotateTo {C : α → List ℕ} {j : α → ℕ} (hC : IsPolyTime C)
    (hj : IsPolyTime j) : IsPolyTime fun a => rotateTo (C a) (j a) :=
  polyListAppend (polyListDrop hj hC) (polyListTake hj hC)

-- `expandWith` of polynomial-time arguments is polynomial-time.
theorem isPolyTime_expandWith {C : α → List ℕ} {N : α → List (ℕ × ℕ)} {y u : α → ℕ}
    (hC : IsPolyTime C) (hN : IsPolyTime N) (hy : IsPolyTime y) (hu : IsPolyTime u) :
    IsPolyTime fun a => expandWith (C a) (N a) (y a) (u a) := by
  have hb := polyListGetD hC (isPolyTime_const 0) (isPolyTime_const 0)
  exact polyListAppend (polyListAppend (isPolyTime_dropTouch hb hN)
      (polyIf (polyEqNat hy hb) (isPolyTime_const [])
        (polyCons (polyProd hu hy) (isPolyTime_const []))))
    (isPolyTime_pairsOf (polyListDrop (isPolyTime_const 1) (isPolyTime_rotateTo hC
      (polyIf (polyEqNat hy hb) (isPolyTime_const 0) (isPolyTime_idxOf hC hu)))))

-- `expand` of polynomial-time arguments is polynomial-time.
theorem isPolyTime_expand {E : α → List (ℕ × ℕ)} {C : α → List ℕ} {N : α → List (ℕ × ℕ)}
    (hE : IsPolyTime E) (hC : IsPolyTime C) (hN : IsPolyTime N) :
    IsPolyTime fun a => expand (E a) (C a) (N a) := by
  have hy := isPolyTime_partnerOf (polyListGetD hC (isPolyTime_const 0) (isPolyTime_const 0)) hN
  exact isPolyTime_expandWith hC hN hy (isPolyTime_entryOf hE hC hy)

/-! ### One augmentation step -/

-- `shrinkFlower` of polynomial-time arguments is polynomial-time.
theorem isPolyTime_shrinkFlower {E M : α → List (ℕ × ℕ)} {S : α → List (List (ℕ × ℕ) × List ℕ)}
    {r : α → List ℕ × ℕ × Bool} (hE : IsPolyTime E) (hM : IsPolyTime M) (hS : IsPolyTime S)
    (hr : IsPolyTime r) : IsPolyTime fun a => shrinkFlower (E a) (M a) (S a) (r a) := by
  have hC := polyListReverse (polyListTake (polySuccNat (polyFst (polySnd hr))) (polyFst hr))
  have hP := polyListReverse (polyListDrop (polyFst (polySnd hr)) (polyFst hr))
  exact polyProd (isPolyTime_contract hC hE)
    (polyProd (isPolyTime_contract hC (isPolyTime_flipPath hP hM))
      (polyProd (polyCons (polyProd hE hC) hS) (isPolyTime_const 0)))

-- `onErased` of polynomial-time arguments is polynomial-time.
theorem isPolyTime_onErased {E M : α → List (ℕ × ℕ)} {S : α → List (List (ℕ × ℕ) × List ℕ)}
    {r : α → List ℕ × ℕ × Bool} (hE : IsPolyTime E) (hM : IsPolyTime M) (hS : IsPolyTime S)
    (hr : IsPolyTime r) : IsPolyTime fun a => onErased (E a) (M a) (S a) (r a) :=
  polyIf (polySnd (polySnd hr)) (isPolyTime_shrinkFlower hE hM hS hr)
    (polyProd hE (polyProd (isPolyTime_flipPath (polyFst hr) hM)
      (polyProd hS (isPolyTime_const 1))))

-- `onWalk` of polynomial-time arguments is polynomial-time.
theorem isPolyTime_onWalk {E M : α → List (ℕ × ℕ)} {S : α → List (List (ℕ × ℕ) × List ℕ)}
    {w : α → List ℕ} (hE : IsPolyTime E) (hM : IsPolyTime M) (hS : IsPolyTime S)
    (hw : IsPolyTime w) : IsPolyTime fun a => onWalk (E a) (M a) (S a) (w a) :=
  polyIf (polyEqNat (polyListLength hw) (isPolyTime_const 0))
    (polyProd hE (polyProd hM (polyProd hS (isPolyTime_const 2))))
    (isPolyTime_onErased hE hM hS (isPolyTime_eraseLoops hw))

-- `descendStep` with the vertex count in unary.
private theorem poly_descendStepU :
    IsPolyTime fun p : List Bool × DescendState => descendStep p.1.length p.2 := by
  have hst : IsPolyTime fun p : List Bool × DescendState => p.2 := polySnd isPolyTime_id
  have hE := polyFst hst
  have hM := polyFst (polySnd hst)
  have hW := isPolyTime_findWalk (polyListLength (polyFst isPolyTime_id)) Polynomial.X
    (fun p => by
      rw [Polynomial.eval_X]
      exact (length_le_length_bitEncode p.1).trans (length_bitEncode_fst_le p)) hE hM
  exact polyIf (polyEqNat (polySnd (polySnd (polySnd hst))) (isPolyTime_const 0))
    (isPolyTime_onWalk hE hM (polyFst (polySnd (polySnd hst))) hW) hst

-- `descendStep` of polynomial-time arguments is polynomial-time when the vertex count is
-- polynomially bounded.
theorem isPolyTime_descendStep {n : α → ℕ} {st : α → DescendState} (hn : IsPolyTime n)
    (pn : Polynomial ℕ) (hb : ∀ a, n a ≤ pn.eval (bitEncode a).length) (hst : IsPolyTime st) :
    IsPolyTime fun a => descendStep (n a) (st a) :=
  polyUnary (g := descendStep) poly_descendStepU hn pn hb hst

-- `ascendStep` of a polynomial-time argument is polynomial-time.
theorem isPolyTime_ascendStep {st : α → List (ℕ × ℕ) × List (List (ℕ × ℕ) × List ℕ)}
    (hst : IsPolyTime st) : IsPolyTime fun a => ascendStep (st a) := by
  have hg := polyListGetD (polySnd hst) (isPolyTime_const 0)
    (isPolyTime_const (([], []) : List (ℕ × ℕ) × List ℕ))
  exact polyIf (polyEqNat (polyListLength (polySnd hst)) (isPolyTime_const 0)) hst
    (polyProd (isPolyTime_expand (polyFst hg) (polySnd hg) (polyFst hst))
      (polyListDrop (isPolyTime_const 1) (polySnd hst)))

/-! ### Encoding lengths of loop states -/

-- A stack of shrunken cycles: at most `s` entries, each an edge list of at most `m` edges and a
-- cycle of at most `n + 1` vertices, all below `n ≤ B`.
private theorem length_bitEncode_stack_le {S : List (List (ℕ × ℕ) × List ℕ)} {n m s B : ℕ}
    (hn : n ≤ B) (hS : S.length ≤ s)
    (h : ∀ p ∈ S, p.1.length ≤ m ∧ EdgesLt n p.1 ∧ p.2.length ≤ n + 1 ∧ VertsLt n p.2) :
    (bitEncode S).length ≤
      s * (2 * (2 * (m * (6 * B + 3)) + 1 + (B + 1) * (2 * B + 1)) + 1) := by
  refine (length_bitEncode_list_le
    (m := 2 * (m * (6 * B + 3)) + 1 + (B + 1) * (2 * B + 1)) fun p hp => ?_).trans
    (Nat.mul_le_mul_right _ hS)
  obtain ⟨h1, h2, h3, h4⟩ := h p hp
  rw [length_bitEncode_prod]
  have e1 := length_bitEncode_edges_le h1 (h2.two_pow hn)
  have e2 := length_bitEncode_verts_le (L := B + 1) (by omega) (h4.two_pow hn)
  omega

-- Encoding length of a shrinking state from `DescendBound`, with vertices below `n ≤ B`.
private theorem length_bitEncode_descend_le {n m a s B : ℕ} {st : DescendState}
    (h : DescendBound n m a s st) (hn : n ≤ B) :
    (bitEncode st).length ≤ 2 * (m * (6 * B + 3)) + 1 + (2 * (a * (6 * B + 3)) + 1 +
      (2 * (s * (2 * (2 * (m * (6 * B + 3)) + 1 + (B + 1) * (2 * B + 1)) + 1)) + 1 + 2)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [length_bitEncode_prod, length_bitEncode_prod, length_bitEncode_prod,
    MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
  have e1 := length_bitEncode_edges_le h1 (h2.two_pow hn)
  have e2 := length_bitEncode_edges_le h3 (h4.two_pow hn)
  have e3 := length_bitEncode_stack_le hn h5 h6
  have e4 : st.2.2.2.size ≤ 2 := (size_le_self _).trans h7
  omega

-- Encoding length of an expansion state from `AscendBound`, with vertices below `n ≤ B`.
private theorem length_bitEncode_ascend_le {n m a s B : ℕ}
    {st : List (ℕ × ℕ) × List (List (ℕ × ℕ) × List ℕ)} (h : AscendBound n m a s st)
    (hn : n ≤ B) :
    (bitEncode st).length ≤ 2 * (a * (6 * B + 3)) + 1 +
      s * (2 * (2 * (m * (6 * B + 3)) + 1 + (B + 1) * (2 * B + 1)) + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [length_bitEncode_prod]
  have e1 := length_bitEncode_edges_le h1 (h2.two_pow hn)
  have e2 := length_bitEncode_stack_le hn h3 h4
  omega

-- The encoding-length bound of a shrinking state is cubic in a common bound `B ≥ 1`.
private theorem cube_descend {m a s B : ℕ} (hm : m ≤ B) (ha : a ≤ 3 * B ^ 2) (hs : s ≤ B)
    (hB : 1 ≤ B) :
    2 * (m * (6 * B + 3)) + 1 + (2 * (a * (6 * B + 3)) + 1 +
      (2 * (s * (2 * (2 * (m * (6 * B + 3)) + 1 + (B + 1) * (2 * B + 1)) + 1)) + 1 + 2)) ≤
      256 * B ^ 3 := by
  have e1 : m * (6 * B + 3) ≤ B * (6 * B + 3) := Nat.mul_le_mul_right _ hm
  have e2 : a * (6 * B + 3) ≤ 3 * B ^ 2 * (6 * B + 3) := Nat.mul_le_mul_right _ ha
  have e3 : s * (2 * (2 * (m * (6 * B + 3)) + 1 + (B + 1) * (2 * B + 1)) + 1) ≤
      B * (2 * (2 * (B * (6 * B + 3)) + 1 + (B + 1) * (2 * B + 1)) + 1) :=
    Nat.mul_le_mul hs (by omega)
  have h2 : B ^ 2 ≤ B ^ 3 := Nat.pow_le_pow_right hB (by omega)
  have h1 : B ≤ B ^ 2 := by nlinarith
  nlinarith

-- The encoding-length bound of an expansion state is cubic in a common bound `B ≥ 1`.
private theorem cube_ascend {m a s B : ℕ} (hm : m ≤ B) (ha : a ≤ 3 * B ^ 2) (hs : s ≤ B)
    (hB : 1 ≤ B) :
    2 * (a * (6 * B + 3)) + 1 + s * (2 * (2 * (m * (6 * B + 3)) + 1 + (B + 1) * (2 * B + 1)) + 1)
      ≤ 256 * B ^ 3 := by
  have e2 : a * (6 * B + 3) ≤ 3 * B ^ 2 * (6 * B + 3) := Nat.mul_le_mul_right _ ha
  have e3 : s * (2 * (2 * (m * (6 * B + 3)) + 1 + (B + 1) * (2 * B + 1)) + 1) ≤
      B * (2 * (2 * (B * (6 * B + 3)) + 1 + (B + 1) * (2 * B + 1)) + 1) :=
    Nat.mul_le_mul hs (by have := Nat.mul_le_mul_right (6 * B + 3) hm; omega)
  have h2 : B ^ 2 ≤ B ^ 3 := Nat.pow_le_pow_right hB (by omega)
  have h1 : B ≤ B ^ 2 := by nlinarith
  nlinarith

-- The matching bound of the shrinking phase is at most `3 (N + 2) ^ 2`.
private theorem descend_matching_le {M j n N : ℕ} (hM : M ≤ N) (hj : j ≤ N + 1) (hn : n ≤ N) :
    M + j * (n + 1) ≤ 3 * (N + 2) ^ 2 := by
  have : j * (n + 1) ≤ (N + 1) * (N + 1) := Nat.mul_le_mul hj (by omega)
  nlinarith

-- The matching bound of the expansion phase is at most `3 (N + 2) ^ 2`.
private theorem ascend_matching_le {M m t n N : ℕ} (hM : M ≤ N) (hm : m ≤ N) (ht : t ≤ N + 1)
    (hn : n ≤ N) : M + (m + 1) * (n + 1) + t * (n + 2) ≤ 3 * (N + 2) ^ 2 := by
  have h1 : (m + 1) * (n + 1) ≤ (N + 1) * (N + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : t * (n + 2) ≤ (N + 1) * (N + 2) := Nat.mul_le_mul ht (by omega)
  nlinarith

/-! ### Edge lists below the vertex count -/

-- An edge list whose endpoints are all below `n`, and `[]` in place of any other.
private def clampE (n : ℕ) (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if E.all (fun e => decide (e.1 < n) && decide (e.2 < n)) then E else []

private theorem clampE_edgesLt (n : ℕ) (E : List (ℕ × ℕ)) : EdgesLt n (clampE n E) := by
  unfold clampE
  split
  · rename_i h
    intro e he
    have := List.all_eq_true.1 h e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  · intro e he
    exact absurd he List.not_mem_nil

private theorem clampE_of {n : ℕ} {E : List (ℕ × ℕ)} (h : EdgesLt n E) : clampE n E = E := by
  unfold clampE
  split
  · rfl
  · rename_i hc
    refine absurd (List.all_eq_true.2 fun e he => ?_) hc
    simp [(h e he).1, (h e he).2]

private theorem clampE_length_le (n : ℕ) (E : List (ℕ × ℕ)) :
    (clampE n E).length ≤ E.length := by
  unfold clampE
  split <;> simp

private theorem isPolyTime_clampE {n : α → ℕ} {E : α → List (ℕ × ℕ)} (hn : IsPolyTime n)
    (hE : IsPolyTime E) : IsPolyTime fun a => clampE (n a) (E a) :=
  polyIf (polyListAll (c := n) (g := fun t : ℕ × (ℕ × ℕ) => decide (t.2.1 < t.1) &&
      decide (t.2.2 < t.1)) hn hE
    (polyAnd (polyLtNat (polyFst (polySnd isPolyTime_id)) (polyFst isPolyTime_id))
      (polyLtNat (polySnd (polySnd isPolyTime_id)) (polyFst isPolyTime_id))))
    hE (isPolyTime_const [])

-- Iterates of two maps that agree on an invariant set preserved by the second.
private theorem iterate_eq_of_inv {σ : Type} {f g : σ → σ} {P : σ → Prop}
    (hP : ∀ s, P s → P (g s)) (hfg : ∀ s, P s → f s = g s) {s : σ} (hs : P s) (j : ℕ) :
    f^[j] s = g^[j] s ∧ P (g^[j] s) := by
  induction j with
  | zero => exact ⟨rfl, hs⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1]
    exact ⟨hfg _ ih.2, hP _ ih.2⟩

/-! ### One augmentation -/

-- `finishImprove` of polynomial-time arguments is polynomial-time when every state of its
-- expansion phase has a polynomially bounded encoding.
theorem isPolyTime_finishImprove {E M : α → List (ℕ × ℕ)} {d : α → DescendState}
    (hE : IsPolyTime E) (hM : IsPolyTime M) (hd : IsPolyTime d) (p : Polynomial ℕ)
    (hb : ∀ a, ∀ t ≤ (E a).length + 1,
      (bitEncode (ascendStep^[t] ((d a).2.1, (d a).2.2.1))).length ≤
        p.eval (bitEncode a).length) :
    IsPolyTime fun a => finishImprove (E a) (M a) (d a) := by
  obtain ⟨q, hq⟩ := polyLengthBound hE
  have hloop : IsPolyTime fun a => ascendStep^[(E a).length + 1] ((d a).2.1, (d a).2.2.1) :=
    polyIterate (ctx := fun _ => false) (init := fun a => ((d a).2.1, (d a).2.2.1))
      (k := fun a => (E a).length + 1)
      (step := fun t : Bool × (List (ℕ × ℕ) × List (List (ℕ × ℕ) × List ℕ)) => ascendStep t.2)
      (isPolyTime_const false) (polyProd (polyFst (polySnd hd)) (polyFst (polySnd (polySnd hd))))
      (polySuccNat (polyListLength hE)) (isPolyTime_ascendStep (polySnd isPolyTime_id)) (q + 1)
      (fun a => by
        simp only [Polynomial.eval_add, Polynomial.eval_one]
        have := (length_le_length_bitEncode (E a)).trans (hq a)
        omega)
      p hb
  exact polyIf (polyEqNat (polySnd (polySnd (polySnd hd))) (isPolyTime_const 1))
    (polyProd (isPolyTime_const true) (polyFst hloop)) (polyProd (isPolyTime_const false) hM)

-- `improve` on edge lists below the vertex count, with the vertex count in unary.
private theorem poly_improveC :
    IsPolyTime fun p : List Bool × List (ℕ × ℕ) × List (ℕ × ℕ) =>
      improve p.1.length (clampE p.1.length p.2.1) (clampE p.1.length p.2.2) := by
  have hn : IsPolyTime fun p : List Bool × List (ℕ × ℕ) × List (ℕ × ℕ) => p.1.length :=
    polyListLength (polyFst isPolyTime_id)
  have hE := isPolyTime_clampE hn (polyFst (polySnd isPolyTime_id))
  have hM := isPolyTime_clampE hn (polySnd (polySnd isPolyTime_id))
  -- the sizes `n`, `|E|` and `|M|` are at most the input length
  have hsz : ∀ p : List Bool × List (ℕ × ℕ) × List (ℕ × ℕ),
      p.1.length ≤ (bitEncode p).length ∧
      (clampE p.1.length p.2.1).length ≤ (bitEncode p).length ∧
      (clampE p.1.length p.2.2).length ≤ (bitEncode p).length := fun p => by
    have h1 := length_bitEncode_fst_le p
    have h2 := length_bitEncode_snd_le p
    have h3 := length_bitEncode_fst_le p.2
    have h4 := length_bitEncode_snd_le p.2
    have h5 := length_le_length_bitEncode p.1
    have h6 := length_le_length_bitEncode p.2.1
    have h7 := length_le_length_bitEncode p.2.2
    have h8 := clampE_length_le p.1.length p.2.1
    have h9 := clampE_length_le p.1.length p.2.2
    omega
  have hd := polyIterate
    (ctx := fun p : List Bool × List (ℕ × ℕ) × List (ℕ × ℕ) => p.1)
    (init := fun p => (clampE p.1.length p.2.1, clampE p.1.length p.2.2, [], 0))
    (k := fun p => (clampE p.1.length p.2.1).length + 1)
    (step := fun t : List Bool × DescendState => descendStep t.1.length t.2)
    (polyFst isPolyTime_id)
    (polyProd hE (polyProd hM (polyProd (isPolyTime_const []) (isPolyTime_const 0))))
    (polySuccNat (polyListLength hE))
    (isPolyTime_descendStep (polyListLength (polyFst isPolyTime_id)) Polynomial.X
      (fun t => by
        rw [Polynomial.eval_X]
        exact (length_le_length_bitEncode t.1).trans (length_bitEncode_fst_le t))
      (polySnd isPolyTime_id))
    (Polynomial.X + 1)
    (fun p => by
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      have := (hsz p).2.1
      omega)
    (Polynomial.C 256 * (Polynomial.X + Polynomial.C 2) ^ 3)
    (fun p j hj => by
      change (bitEncode ((descendStep p.1.length)^[j]
        (clampE p.1.length p.2.1, clampE p.1.length p.2.2, [], 0))).length ≤ _
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X]
      obtain ⟨hn, hE, hM⟩ := hsz p
      have h := descend_iterate_bound (clampE_edgesLt p.1.length p.2.1)
        (clampE_edgesLt p.1.length p.2.2) j
      have hj' : j ≤ (bitEncode p).length + 1 := by omega
      exact (length_bitEncode_descend_le h (by omega : p.1.length ≤ (bitEncode p).length + 2)).trans
        (cube_descend (by omega) (descend_matching_le hM hj' hn)
          (by omega) (by omega)))
  refine isPolyTime_finishImprove hE hM hd (Polynomial.C 256 * (Polynomial.X + Polynomial.C 2) ^ 3)
    fun p t ht => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X]
  obtain ⟨hn, hE, hM⟩ := hsz p
  have h := (improve_bound (clampE_edgesLt p.1.length p.2.1)
    (clampE_edgesLt p.1.length p.2.2)).1 t
  have ht' : t ≤ (bitEncode p).length + 1 := by omega
  exact (length_bitEncode_ascend_le h (by omega : p.1.length ≤ (bitEncode p).length + 2)).trans
    (cube_ascend (by omega) (ascend_matching_le hM hE ht' hn) (by omega) (by omega))

/-- **One augmentation takes polynomial time.** Let $n$, $E$ and $M$ map inputs $a$ of a
polynomial-time decodable type to a natural number and two lists of pairs of natural numbers,
each computable in polynomial time for the canonical bitstring encodings. Suppose that
$n(a) \le p(|e(a)|)$ for a polynomial $p$, where $|e(a)|$ is the length of the encoding of $a$,
and that all endpoints of the pairs of $E(a)$ and of $M(a)$ are below $n(a)$. Then one
augmentation of Edmonds' algorithm (`improve`) for $n(a)$ vertices, the edge list $E(a)$ and the
matching $M(a)$ is computable in polynomial time from $a$. -/
theorem isPolyTime_improve {n : α → ℕ} {E M : α → List (ℕ × ℕ)} (hn : IsPolyTime n)
    (pn : Polynomial ℕ) (hb : ∀ a, n a ≤ pn.eval (bitEncode a).length) (hE : IsPolyTime E)
    (hM : IsPolyTime M) (hlE : ∀ a, EdgesLt (n a) (E a)) (hlM : ∀ a, EdgesLt (n a) (M a)) :
    IsPolyTime fun a => improve (n a) (E a) (M a) :=
  isPolyTime_congr (polyUnary (g := fun n (q : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
    improve n (clampE n q.1) (clampE n q.2)) poly_improveC hn pn hb (polyProd hE hM))
    fun a => by
      dsimp only
      rw [clampE_of (hlE a), clampE_of (hlM a)]

/-! ### Maximum matching -/

-- `keepBetter` of polynomial-time arguments is polynomial-time.
theorem isPolyTime_keepBetter {M : α → List (ℕ × ℕ)} {r : α → Bool × List (ℕ × ℕ)}
    (hM : IsPolyTime M) (hr : IsPolyTime r) : IsPolyTime fun a => keepBetter (M a) (r a) :=
  polyIf (polyFst hr) (polySnd hr) hM

-- `outerStep` of polynomial-time arguments is polynomial-time when the vertex count is
-- polynomially bounded and bounds the endpoints of both edge lists.
theorem isPolyTime_outerStep {n : α → ℕ} {E M : α → List (ℕ × ℕ)} (hn : IsPolyTime n)
    (pn : Polynomial ℕ) (hb : ∀ a, n a ≤ pn.eval (bitEncode a).length) (hE : IsPolyTime E)
    (hM : IsPolyTime M) (hlE : ∀ a, EdgesLt (n a) (E a)) (hlM : ∀ a, EdgesLt (n a) (M a)) :
    IsPolyTime fun a => outerStep (n a) (E a) (M a) :=
  isPolyTime_keepBetter hM (isPolyTime_improve hn pn hb hE hM hlE hlM)

-- `maxMatching` on an edge list below the vertex count, with the vertex count in unary.
private theorem poly_maxMatchingC :
    IsPolyTime fun p : List Bool × List (ℕ × ℕ) =>
      maxMatching p.1.length (clampE p.1.length p.2) := by
  have hn : IsPolyTime fun t : (List Bool × List (ℕ × ℕ)) × List (ℕ × ℕ) => t.1.1.length :=
    polyListLength (polyFst (polyFst isPolyTime_id))
  have hstep := isPolyTime_outerStep hn Polynomial.X
    (fun t => by
      rw [Polynomial.eval_X]
      have h1 := length_le_length_bitEncode t.1.1
      have h2 := length_bitEncode_fst_le t.1
      have h3 := length_bitEncode_fst_le t
      omega)
    (isPolyTime_clampE hn (polySnd (polyFst isPolyTime_id)))
    (isPolyTime_clampE hn (polySnd isPolyTime_id))
    (fun t => clampE_edgesLt _ _) (fun t => clampE_edgesLt _ _)
  -- the loop agrees with the outer loop of `maxMatching` on the clamped edge list
  have hit : ∀ (p : List Bool × List (ℕ × ℕ)) (j : ℕ),
      (fun s => outerStep p.1.length (clampE p.1.length p.2) (clampE p.1.length s))^[j] [] =
        (outerStep p.1.length (clampE p.1.length p.2))^[j] [] ∧
      EdgesLt p.1.length ((outerStep p.1.length (clampE p.1.length p.2))^[j] []) := fun p j =>
    iterate_eq_of_inv (P := EdgesLt p.1.length)
      (fun s hs => (outerStep_bound (clampE_edgesLt _ _) hs).2)
      (fun s hs => by simp only [clampE_of hs])
      (fun _ he => absurd he List.not_mem_nil) j
  have h := polyIterate (ctx := fun p : List Bool × List (ℕ × ℕ) => p) (init := fun _ => [])
    (k := fun p => p.1.length)
    (step := fun t : (List Bool × List (ℕ × ℕ)) × List (ℕ × ℕ) =>
      outerStep t.1.1.length (clampE t.1.1.length t.1.2) (clampE t.1.1.length t.2))
    isPolyTime_id (isPolyTime_const []) (polyListLength (polyFst isPolyTime_id)) hstep Polynomial.X
    (fun p => by
      rw [Polynomial.eval_X]
      exact (length_le_length_bitEncode p.1).trans (length_bitEncode_fst_le p))
    (Polynomial.X * (Polynomial.C 2 * (Polynomial.X + 1) * (Polynomial.X + Polynomial.C 2)) *
      (Polynomial.C 6 * Polynomial.X + Polynomial.C 3))
    (fun p j hj => by
      change (bitEncode ((fun s => outerStep p.1.length (clampE p.1.length p.2)
        (clampE p.1.length s))^[j] [])).length ≤ _
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one]
      rw [(hit p j).1]
      have hn := (length_le_length_bitEncode p.1).trans (length_bitEncode_fst_le p)
      have hE := (clampE_length_le p.1.length p.2).trans
        ((length_le_length_bitEncode p.2).trans (length_bitEncode_snd_le p))
      have h := outer_iterate_bound (clampE_edgesLt p.1.length p.2) j
      refine length_bitEncode_edges_le ?_ (h.2.two_pow hn)
      refine h.1.trans ?_
      have : 2 * ((clampE p.1.length p.2).length + 1) * (p.1.length + 2) ≤
          2 * ((bitEncode p).length + 1) * ((bitEncode p).length + 2) := by
        gcongr
      exact Nat.mul_le_mul (by omega) this)
  exact isPolyTime_congr h fun p => (hit p p.1.length).1

/-- **Computing a maximum matching takes polynomial time.** Let $n$ and $E$ map inputs $a$ of a
polynomial-time decodable type to a natural number and a list of pairs of natural numbers, each
computable in polynomial time for the canonical bitstring encodings. Suppose that
$n(a) \le p(|e(a)|)$ for a polynomial $p$, where $|e(a)|$ is the length of the encoding of $a$,
and that all endpoints of the pairs of $E(a)$ are below $n(a)$. Then the matching that Edmonds'
algorithm (`maxMatching`) computes for $n(a)$ vertices and the edge list $E(a)$ is computable in
polynomial time from $a$. -/
theorem isPolyTime_maxMatching {n : α → ℕ} {E : α → List (ℕ × ℕ)} (hn : IsPolyTime n)
    (pn : Polynomial ℕ) (hb : ∀ a, n a ≤ pn.eval (bitEncode a).length) (hE : IsPolyTime E)
    (hlE : ∀ a, EdgesLt (n a) (E a)) : IsPolyTime fun a => maxMatching (n a) (E a) :=
  isPolyTime_congr (polyUnary (g := fun n (E : List (ℕ × ℕ)) => maxMatching n (clampE n E))
    poly_maxMatchingC hn pn hb hE) fun a => by
      rw [clampE_of (hlE a)]

/-! ### Renumbering and the decision procedure -/

-- `addV` of polynomial-time arguments is polynomial-time.
theorem isPolyTime_addV {l : α → List ℕ} {x : α → ℕ} (hl : IsPolyTime l) (hx : IsPolyTime x) :
    IsPolyTime fun a => addV (l a) (x a) :=
  polyIf (isPolyTime_memV hl hx) hl (polyListAppend hl (polyCons hx (isPolyTime_const [])))

-- `vertexList` on edge lists.
private theorem poly_vertexList : IsPolyTime fun E : List (ℕ × ℕ) => vertexList E :=
  polyFoldl (c := fun _ : List (ℕ × ℕ) => false) (l := fun E => E) (init := fun _ => [])
    (f := fun t : Bool × List ℕ × (ℕ × ℕ) => addV (addV t.2.1 t.2.2.1) t.2.2.2)
    (isPolyTime_const false) isPolyTime_id (isPolyTime_const [])
    (isPolyTime_addV (isPolyTime_addV (polyFst (polySnd isPolyTime_id))
      (polyFst (polySnd (polySnd isPolyTime_id)))) (polySnd (polySnd (polySnd isPolyTime_id))))
    (Polynomial.C 2 * Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) fun E j _ => by
      change (bitEncode (vertexList (E.take j))).length ≤ _
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one]
      obtain ⟨h1, h2⟩ := (vertexList_bound E).2.2 j
      have hE := length_le_length_bitEncode E
      refine length_bitEncode_verts_le (by omega) fun x hx => ?_
      obtain ⟨e, he, hx⟩ := h2 x hx
      rcases hx with rfl | rfl
      · exact (edgesLt_two_pow E e he).1
      · exact (edgesLt_two_pow E e he).2

-- `vertexList` of a polynomial-time argument is polynomial-time.
omit [Decodable α] in
theorem isPolyTime_vertexList {E : α → List (ℕ × ℕ)} (hE : IsPolyTime E) :
    IsPolyTime fun a => vertexList (E a) :=
  IsPolyTime.comp hE poly_vertexList

-- `relabel` of polynomial-time arguments is polynomial-time.
theorem isPolyTime_relabel {V : α → List ℕ} {E : α → List (ℕ × ℕ)} (hV : IsPolyTime V)
    (hE : IsPolyTime E) : IsPolyTime fun a => relabel (V a) (E a) :=
  polyListMap (c := V) (g := fun t : List ℕ × (ℕ × ℕ) => (idxOf t.1 t.2.1, idxOf t.1 t.2.2))
    hV hE (polyProd (isPolyTime_idxOf (polyFst isPolyTime_id) (polyFst (polySnd isPolyTime_id)))
      (isPolyTime_idxOf (polyFst isPolyTime_id) (polySnd (polySnd isPolyTime_id))))

/-- **Edmonds' matching algorithm runs in polynomial time.** The decision procedure
`matchingAlgo` is computable in polynomial time for the canonical bitstring encodings. On a
natural number $n$, a list $E$ of pairs of natural numbers and a natural number $K$, it tests
that every pair $(u, v)$ of $E$ has $u < n$, $v < n$ and $u \ne v$, and that a maximum matching
of $E$ (a largest set of pairwise vertex-disjoint pairs of $E$), computed by Edmonds' blossom
algorithm, has at least $K$ edges. -/
theorem isPolyTime_matchingAlgo : IsPolyTime matchingAlgo := by
  have hE : IsPolyTime fun i : ℕ × List (ℕ × ℕ) × ℕ => i.2.1 := polyFst (polySnd isPolyTime_id)
  have hV := isPolyTime_vertexList hE
  have hmax := isPolyTime_maxMatching (polyListLength hV) (Polynomial.C 2 * Polynomial.X)
    (fun i => by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have h1 := (vertexList_bound i.2.1).1
      have h2 := length_le_length_bitEncode i.2.1
      have h3 := length_bitEncode_fst_le i.2
      have h4 := length_bitEncode_snd_le i
      omega)
    (isPolyTime_relabel hV hE) fun i => (relabel_vertexList_bound i.2.1).2.2
  exact polyAnd (isPolyTime_wellFormed (polyFst isPolyTime_id) hE)
    (polyLeNat (polySnd (polySnd isPolyTime_id)) (polyListLength hmax))

end Cslib.Algorithms.Lean.Blossom
