/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PellLucasSequence
public import MathlibExt.NumberTheory.PellNumberSequence

/-!
# Coprime Pell and Pell–Lucas numbers

Consecutive terms of the Pell–Lucas sequence are coprime, and so are the Pell and Pell–Lucas
numbers of the same index.
-/

public section

namespace MathlibExt.NumberTheory.PellLucasDiophantineWanted

/-- **Consecutive Pell–Lucas numbers are coprime.** For every natural number $n$, the Pell–Lucas
numbers $Q_n$ and $Q_{n+1}$ satisfy $\gcd(Q_n, Q_{n+1}) = 1$.

Source: Sérgio Mendes, "The Diophantine Equation
`Q_n^x + Q_{n+1}^x = y^2`", Lemma 4. -/
theorem gcd_pellLucasSequence_succ (n : ℕ) :
    Nat.gcd (MetaMathlibExt.pellLucasSequence n)
      (MetaMathlibExt.pellLucasSequence (n + 1)) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [MetaMathlibExt.pellLucasSequence_succ_succ, Nat.gcd_mul_right_add_right, Nat.gcd_comm]
    exact ih

/-- **Pell and Pell–Lucas numbers are coprime.** For every natural number $n$, the Pell number
$P_n$ and the Pell–Lucas number $Q_n$ satisfy $\gcd(P_n, Q_n) = 1$.

Source: Sérgio Mendes, "The Diophantine Equation
`Q_n^x + Q_{n+1}^x = y^2`", Lemma 3. -/
theorem gcd_pellNumber_pellLucasSequence (n : ℕ) :
    Nat.gcd (MetaMathlibExt.pellNumber n)
      (MetaMathlibExt.pellLucasSequence n) = 1 := by
  have step (n : ℕ) :
      MetaMathlibExt.pellNumber (n + 1) =
          MetaMathlibExt.pellLucasSequence n + MetaMathlibExt.pellNumber n ∧
        MetaMathlibExt.pellLucasSequence (n + 1) =
          MetaMathlibExt.pellLucasSequence n + 2 * MetaMathlibExt.pellNumber n := by
    induction n with
    | zero => decide
    | succ n ih =>
      change MetaMathlibExt.pellNumber (n + 2) =
          MetaMathlibExt.pellLucasSequence (n + 1) + MetaMathlibExt.pellNumber (n + 1) ∧
        MetaMathlibExt.pellLucasSequence (n + 2) =
          MetaMathlibExt.pellLucasSequence (n + 1) + 2 * MetaMathlibExt.pellNumber (n + 1)
      rw [MetaMathlibExt.pellNumber, MetaMathlibExt.pellLucasSequence_succ_succ]
      omega
  induction n with
  | zero => simp [MetaMathlibExt.pellNumber]
  | succ n ih =>
    obtain ⟨hP, hQ⟩ := step n
    rw [hP, hQ, Nat.two_mul, ← Nat.add_assoc, Nat.gcd_self_add_right, Nat.gcd_add_self_left,
      Nat.gcd_comm]
    exact ih

end MathlibExt.NumberTheory.PellLucasDiophantineWanted
