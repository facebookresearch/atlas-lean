/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Equality of grammar-compressed strings in polynomial time
-/
module

public import CSLibExt.Computability.Complexity.StraightLine.Basic
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.StraightLine.Recompression.PolyTimeLoop

/-!
# Equality of grammar-compressed strings in polynomial time

Deciding whether two rules of a straight-line grammar describe the same string is computable in
polynomial time, on the canonical bitstring encodings (`polyRaw_eval_eq`). The decision procedure is
`Recompression.recompEq`.
-/

@[expose] public section

namespace Cslib.Complexity.StraightLine

open MetaMathlibExt.BitstringEncoding PolynomialEncoding PolynomialEncoding.PolyRaw Recompression

/-- **Equality of grammar-compressed strings is polynomial-time.** The map sending a straight-line
grammar `G` and two indices `i` and `j` to whether rules `i` and `j` of `G` describe the same
string is raw polynomial-time.

Source: W. Plandowski, *Testing equivalence of morphisms on context-free languages*, Algorithms –
ESA '94, LNCS 855 (1994), 460–470 (not read; unverified), for the result; the proof is derived here,
by the recompression technique of A. Jeż, *Recompression: a simple and powerful technique for word
equations*, Journal of the ACM 63(1) (2016), Article 4 (not read; unverified). -/
theorem polyRaw_eval_eq :
    PolyRaw (fun q : Grammar × ℕ × ℕ => decide (eval q.1 q.2.1 = eval q.1 q.2.2)) := by
  let P : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 34
  refine (polyRaw_recompEq (Polynomial.C 2 * (Polynomial.C 4 * P) * P)).congr fun q => ?_
  set n := (bitEncode q).length with hn
  have hP : P.eval n = 2 * n + 34 := by simp [P]
  have hT : (Polynomial.C 2 * (Polynomial.C 4 * P) * P).eval n =
      2 * (4 * (2 * n + 34)) * (2 * n + 34) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, hP]
  have hG : (bitEncode q.1).length ≤ n := by
    rw [hn, length_encode_prod q]; omega
  rw [hT]
  refine recompEq_eq (by omega) ?_ ?_
  · have := symCount_le_encode q.1
    omega
  · have h₁ := length_eval_le_encode q.1 q.2.1
    have h₂ := length_eval_le_encode q.1 q.2.2
    have h₃ : 2 ^ (2 * (bitEncode q.1).length) + 2 ^ (2 * (bitEncode q.1).length) =
        2 ^ (2 * (bitEncode q.1).length + 1) := by rw [pow_succ]; omega
    have h₄ : 2 ^ (2 * (bitEncode q.1).length + 1) ≤ 2 ^ (2 * n + 34) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega

end Cslib.Complexity.StraightLine
