/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.Sieve
public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.LargeEuler

/-!
# Prime divisors forced by fixed exponents

A short list of divisors can already use more places than remain.
Verify primality and divisibility for each entry. The argument needs
no assertion that any list exhausts the divisors of a geometric sum.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.OddPerfectSupport

/-- Rows indexed by base, containing exponents and selected divisors. -/
def divisorRows : ℕ → List (ℕ × List ℕ)
  | 5 =>
    [(2, [31]),
     (4, [11, 71]),
     (6, [19531]),
     (8, [19, 31, 829]),
     (10, [12207031]),
     (12, [305175781]),
     (14, [11, 31, 71, 181, 1741]),
     (16, [409, 466344409]),
     (18, [191, 6271, 3981071]),
     (20, [31, 379, 19531, 519499]),
     (22, [8971]),
     (24, [11, 71, 101, 251, 401, 9384251]),
     (26, [19, 31, 109, 271, 829, 4159, 31051]),
     (28, [59, 35671]),
     (30, [1861]),
     (32, [31, 199]),
     (34, [11, 71, 211, 631, 4201, 19531, 85280581]),
     (36, [149]),
     (38, [31, 79])]
  | 7 =>
    [(4, [2801]),
     (6, [29, 4733]),
     (10, [1123, 293459]),
     (16, [14009]),
     (18, [419]),
     (22, [47, 3083])]
  | 11 =>
    [(2, [7, 19]),
     (4, [5, 3221]),
     (6, [43, 45319]),
     (8, [7, 19, 1772893]),
     (10, [15797, 1806113]),
     (12, [1093]),
     (14, [5, 7, 19, 3221, 195019441])]
  | 13 =>
    [(1, [7]),
     (4, [30941]),
     (6, [5229043]),
     (9, [7, 11, 2411, 30941]),
     (10, [23, 419, 859, 18041]),
     (12, [53, 264031, 1803647]),
     (13, [7, 29, 22079, 5229043]),
     (16, [103, 443])]
  | 17 =>
    [(2, [307]),
     (4, [88741]),
     (6, [25646167]),
     (8, [19, 307, 1270657]),
     (12, [212057]),
     (14, [307, 88741]),
     (16, [10949])]
  | 19 =>
    [(4, [151, 911]),
     (6, [701, 70841]),
     (10, [104281, 62060021]),
     (12, [599, 29251, 133338869])]
  | 23 =>
    [(2, [7, 79]),
     (4, [292561]),
     (6, [29, 5336717]),
     (8, [7, 19, 79, 7792003]),
     (10, [11])]
  | 29 =>
    [(2, [13, 67]),
     (4, [732541]),
     (6, [7, 88009573]),
     (8, [13, 67, 14437, 41203])]
  | 31 =>
    [(4, [5, 11, 17351]),
     (6, [917087137]),
     (10, [23, 397, 617, 150332843]),
     (12, [42407])]
  | 37 =>
    [(1, [19]),
     (4, [11, 41, 4271]),
     (6, [71, 37140797])]
  | 41 =>
    [(2, [1723]),
     (4, [5, 579281]),
     (6, [43, 113229229])]
  | 43 =>
    [(4, [3500201])]
  | 47 =>
    [(2, [37, 61]),
     (4, [11, 31, 14621]),
     (6, [43, 256128979])]
  | 53 =>
    [(2, [7, 409]),
     (4, [11, 131, 5581])]
  | 59 =>
    [(2, [3541]),
     (4, [11, 41, 151, 181]),
     (6, [43, 281, 757, 4691]),
     (8, [1459, 3541, 28910719])]
  | 61 =>
    [(1, [31]),
     (4, [5, 131, 21491])]
  | 67 =>
    [(4, [761, 26881])]
  | 71 =>
    [(2, [5113]),
     (4, [5, 11, 211, 2221]),
     (6, [7, 883, 21020917])]
  | 73 =>
    [(1, [37]),
     (4, [28792661])]
  | 79 =>
    [(4, [39449441])]
  | 83 =>
    [(2, [19, 367])]
  | 89 =>
    [(2, [8011]),
     (4, [131, 691, 701])]
  | 97 =>
    [(1, [7])]
  | _ => []

/-- Selected prime divisors of the geometric sum at a given base and exponent. -/
def hints (p k : ℕ) : List ℕ :=
  if p < 100 then
    match (divisorRows p).find? (fun b => b.1 == k) with
    | some row => row.2
    | none => []
  else []

private def verifyEntry (p k q : ℕ) : Bool :=
  5 ≤ q && q ≤ 31000 ^ 2 && sieve 31000 q && q ∣ geom p k

set_option maxHeartbeats 4000000 in
-- The kernel computes the factorial through 31000 for the largest entries.
set_option maxRecDepth 100000 in
private theorem checked :
    (List.range 100).all (fun p =>
      (divisorRows p).all fun b => b.2.all (verifyEntry p b.1)) = true := by
  decide +kernel

/-- A returned divisor is a prime at least five and below the omitted
Euler bound, and divides the specified geometric sum. -/
theorem hints_spec {p k q : ℕ} (h : q ∈ hints p k) :
    q.Prime ∧ 5 ≤ q ∧ q < cutoff ∧ q ∣ geom p k := by
  unfold hints at h
  split at h
  · rename_i hp
    split at h
    · rename_i row he
      have hk := List.find?_some he
      rw [beq_iff_eq] at hk
      have hv := List.all_eq_true.mp
        (List.all_eq_true.mp (List.all_eq_true.mp checked p (List.mem_range.mpr hp))
          row (List.mem_of_find?_eq_some he)) q h
      simp only [verifyEntry, Bool.and_eq_true, decide_eq_true_eq, hk] at hv
      have hu : 31000 ^ 2 < cutoff := by decide
      exact ⟨prime_of_sieve (by omega) hv.1.1.2 hv.1.2, hv.1.1.1, hv.1.1.2.trans_lt hu, hv.2⟩
    simp at h
  simp at h

end MetaMathlibExt.OddPerfectSupport
