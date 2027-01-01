/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Divisors
import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.ShortCases
import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.MiddleCases
import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.LongCases
import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.Omitted
import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.CasesFour
import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.CasesTwo

/-!
# Eleven prime divisors in the absence of three

A counterexample would give an Euler prime and a support of at most ten
primes, including five and seven. The exponent of five is positive and
even. Use its exact value below forty and a single case with a large
Euler prime from forty on. The finite checks exclude all twenty cases.
-/

namespace MetaMathlibExt

namespace OddPerfectSupport

private theorem initial_excluded {e : ℕ} (he : e ∈ labels) : Excludes (e == 0) (startAt e) := by
  have hc : labels ⊆ [8, 14, 16, 18, 20, 24, 26, 28, 34] ++
      [0, 2, 4, 6, 10, 12, 22, 30, 32, 36, 38] := by decide
  rcases List.mem_append.mp (hc he) with hs | hl
  · exact short_cases e hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case0
  · exact case2
  · exact case4
  · exact case6
  · exact case10
  · exact case12
  · exact case22
  · exact case30
  · exact case32
  · exact case36
  · exact case38

end OddPerfectSupport

/-- **Odd perfect numbers not divisible by three have at least eleven prime divisors.** Every odd
perfect number that is not divisible by $3$ has at least $11$ distinct prime divisors. This is due
to Kishore (1981) and Hagis (1983).

Source: Andrew Stone, *Improved Upper Bounds for Odd Perfect Numbers -- Part I*, INTEGERS 24
(2024), Article A114, Lemma 1 (vi) (`integers-2024-A114-lem-1`). -/
public theorem oddPerfect_eleven_le_card_primeFactors_of_not_three_dvd (N : ℕ)
    (hodd : Odd N) (hperf : N.Perfect) (h3 : ¬ 3 ∣ N) : 11 ≤ N.primeFactors.card := by
  by_contra! hcard
  obtain ⟨E, hc⟩ := OddPerfectSupport.candidate_of hodd hperf h3 (by omega)
  obtain ⟨e, he, hf⟩ := hc.root
  exact OddPerfectSupport.initial_excluded he (OddPerfectSupport.root e, 11)
    List.mem_cons_self N E hf

end MetaMathlibExt
