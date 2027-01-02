/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Integer linear programming in fixed dimension: polynomial-time integer arithmetic
-/
module

public import CSLibExt.Complexity.KeyTheorems.ILPFixedDimInPDefs
public import CSLibExt.Computability.Complexity.PolyTime.RingArithmetic
public import CSLibExt.Computability.Complexity.PolyTimeKit.Int
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTimeKit.List

/-!
# Integer linear programming in fixed dimension: polynomial-time integer arithmetic

The integers of an instance are given by magnitude and sign, as in `decodeIntILP`. Passing from
these pairs to integers and back is polynomial-time (`isPolyTime_decodeIntILP`,
`isPolyTime_encodeIntILP`), so that the integer arithmetic of `Cslib.Complexity.PolyTimeKit` applies
to them. The pairs form a ring code of the integers (`intCode`), which gives the dot product of two
integer vectors in a fixed dimension (`intDot`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.ComplexityTheory.PolyTime
open Cslib.Complexity.PolyTimeKit

/-! ### Magnitude–sign pairs -/

/-- **Magnitude–sign pair of an integer.** For an integer $z$, the pair $(|z|, s)$ whose sign $s$ is
true exactly when $z \ge 0$. -/
def encodeIntILP (z : ℤ) : ℕ × Bool := (z.natAbs, decide (0 ≤ z))

/-- **Decoding the pair of an integer.** For every integer $z$, the pair $(|z|, s)$ with $s$ true
exactly when $z \ge 0$ decodes to $z$. -/
theorem decode_encodeIntILP (z : ℤ) : decodeIntILP (encodeIntILP z) = z := by
  by_cases h : 0 ≤ z <;> simp only [encodeIntILP, decodeIntILP, h, decide_true, decide_false,
    ↓reduceIte, Bool.false_eq_true] <;> omega

/-- **Decoding a nonnegative pair.** For every natural number $m$, the pair $(m, \mathrm{true})$
decodes to $m$. -/
theorem decodeIntILP_true (m : ℕ) : decodeIntILP (m, true) = m := rfl

/-- **Magnitude of a decoded integer.** For every natural number $m$ and every sign $s$, the integer
decoded from $(m, s)$ has absolute value $m$. -/
theorem natAbs_decodeIntILP (p : ℕ × Bool) : (decodeIntILP p).natAbs = p.1 := by
  obtain ⟨m, s⟩ := p
  cases s <;> simp [decodeIntILP]

/-- **Decoding an integer is polynomial-time.** The map sending a pair $(m, s)$ of a natural number
and a sign to $m$ if $s$ is true and to $-m$ if $s$ is false is polynomial-time computable. -/
theorem isPolyTime_decodeIntILP : IsPolyTime decodeIntILP :=
  polyIf snd (polyCastInt fst) (polyNegInt (polyCastInt fst))

/-- **Encoding an integer by magnitude and sign is polynomial-time.** The map sending an integer $z$
to the pair $(|z|, s)$ with $s$ true exactly when $z \ge 0$ is polynomial-time computable. -/
theorem isPolyTime_encodeIntILP : IsPolyTime encodeIntILP := by
  refine pair (of_eq (polyAddNat (polyToNatInt polyId) (polyToNatInt (polyNegInt polyId)))
    fun z => ?_) (polyLeInt (const 0) polyId)
  omega

/-- **Magnitude–sign pairs as a ring code of the integers.** The pair $(m, s)$ is a code of $m$ if
$s$ is true and of $-m$ if $s$ is false. The chosen codes of $0$ and $1$ are $(0, \mathrm{true})$
and $(1, \mathrm{true})$, and the chosen code of the value $z$ of a sum, a product or a negative is
$(|z|, t)$ with $t$ true exactly when $z \ge 0$. -/
def intCode : RingCode (ℕ × Bool) ℤ where
  val := decodeIntILP
  zero := (0, true)
  one := (1, true)
  add p := encodeIntILP (decodeIntILP p.1 + decodeIntILP p.2)
  mul p := encodeIntILP (decodeIntILP p.1 * decodeIntILP p.2)
  neg a := encodeIntILP (-decodeIntILP a)
  val_zero := rfl
  val_one := rfl
  val_add _ := decode_encodeIntILP _
  val_mul _ := decode_encodeIntILP _
  val_neg _ := decode_encodeIntILP _
  isPolyTime_add := by
    exact (polyAddInt (fst.comp isPolyTime_decodeIntILP) (snd.comp isPolyTime_decodeIntILP)).comp
      isPolyTime_encodeIntILP
  isPolyTime_mul := by
    exact (polyMulInt (fst.comp isPolyTime_decodeIntILP) (snd.comp isPolyTime_decodeIntILP)).comp
      isPolyTime_encodeIntILP
  isPolyTime_neg := (polyNegInt isPolyTime_decodeIntILP).comp isPolyTime_encodeIntILP

/-! ### Vectors -/

/-- **Entry of an integer vector.** For a list $a$ of magnitude–sign pairs and a natural number $j$,
the integer decoded from the $j$-th pair of $a$, counted from $0$, and $0$ when $a$ has at most $j$
pairs. -/
def rowEnt (a : List (ℕ × Bool)) (j : ℕ) : ℤ := decodeIntILP (a.getD j (0, true))

/-- **Reading an entry of an integer vector is polynomial-time.** For a fixed natural number $j$,
the map sending a list of magnitude–sign pairs to its entry $j$ as an integer, and to $0$ when it
has at most $j$ pairs, is polynomial-time computable. -/
theorem isPolyTime_rowEnt (j : ℕ) : IsPolyTime fun a => rowEnt a j :=
  (polyListGetD polyId (const j) (const (0, true))).comp isPolyTime_decodeIntILP

/-- **Entries of a tabulated integer vector.** For natural numbers $i < N$ and a function $F$ from
the natural numbers to magnitude–sign pairs, entry $i$ of the vector $(F(0), \dots, F(N-1))$ is the
integer decoded from $F(i)$. -/
theorem rowEnt_range_map {N i : ℕ} (hi : i < N) (F : ℕ → ℕ × Bool) :
    rowEnt ((List.range N).map F) i = decodeIntILP (F i) := by
  simp [rowEnt, List.getElem?_range hi]

/-- **Decoding an integer vector entry by entry.** For a list $z$ of magnitude–sign pairs and a
natural number $j$, entry $j$ of the list of the decoded integers, read as $0$ past the end, is
entry $j$ of $z$. -/
theorem getD_map_decode (z : List (ℕ × Bool)) (j : ℕ) :
    (z.map decodeIntILP).getD j 0 = rowEnt z j := by
  rw [rowEnt, show (0 : ℤ) = decodeIntILP (0, true) from rfl, List.getD_map]

/-- **Dot product of integer vectors.** For a natural number $m$ and two lists $a, b$ of
magnitude–sign pairs, a pair that decodes to $\sum_{j < m} a_j b_j$, where missing entries count as
$0$. -/
def intDot (m : ℕ) : List (ℕ × Bool) × List (ℕ × Bool) → ℕ × Bool := intCode.dot m

/-- **Value of the integer dot product.** For a natural number $m$ and two lists $a, b$ of
magnitude–sign pairs, `intDot m (a, b)` decodes to $\sum_{j < m} a_j b_j$, where $a_j$ and $b_j$ are
the integers decoded from the $j$-th pairs, and $0$ past the end of a list. -/
theorem decode_intDot (m : ℕ) (p : List (ℕ × Bool) × List (ℕ × Bool)) :
    decodeIntILP (intDot m p) = ∑ j ∈ Finset.range m, rowEnt p.1 j * rowEnt p.2 j :=
  intCode.val_dot m p

/-- **Integer dot products of fixed length are polynomial-time.** For a fixed natural number $m$,
the map `intDot m` is polynomial-time computable. It sends two lists of magnitude–sign pairs to a
pair that decodes to the dot product of their first $m$ entries, where missing entries count as
$0$. -/
theorem isPolyTime_intDot (m : ℕ) : IsPolyTime (intDot m) := intCode.isPolyTime_dot m

end MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP
