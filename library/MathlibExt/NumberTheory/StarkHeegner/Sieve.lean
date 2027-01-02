/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.FiniteCases
import MathlibExt.NumberTheory.NumberField.RabinowitschPrimeValues

/-!
# A finite sieve below $360000$

Write $d=24t+19$, so that Rabinowitsch's polynomial has constant term $6t+5$. In the
range $163<d<360000$, one of the first nineteen values of the polynomial has a common factor
with the product of the primes from $5$ through $47$. The two finite indices encode $t$ as
$120i+j$. No external witness table is needed.
-/

namespace MetaMathlibExt.StarkHeegner

open NumberField

private abbrev sieveProduct : ℕ := 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47

private theorem small_divisor_sieve (i : Fin 125) (j : Fin 120) :
    let t := 120 * i.val + j.val
    6 < t → ¬∀ k : Fin 19, sieveProduct.Coprime (k.val ^ 2 + k.val + (6 * t + 5)) := by
  revert i j
  decide +kernel

/-- **Finite exclusion below $360000$.** For $0<d<360000$ squarefree and $K$ a quadratic
number field containing $\sqrt{-d}$, the class number is one exactly for
$d\in\{1,2,3,7,11,19,43,67,163\}$. The finite sieve uses only the values of
$k^2+k+(d+1)/4$ at $0\le k\le18$ to exclude the remaining prime candidates above $163$.

Source: [J. Booher, *Modular curves and the class number one problem*
(Theorem 1)][booher2014classone]. The cutoff and the finite sieve are verified here. -/
public theorem classNumber_one_iff_below_sieve {K : Type*} [Field K] [NumberField K] {d : ℕ}
    (hd : 0 < d) (hs : Squarefree d) (hlt : d < 360000) (hdeg : Module.finrank ℚ K = 2)
    {x : K} (hx : x ^ 2 = -(d : K)) :
    classNumber K = 1 ↔ d ∈ ({1, 2, 3, 7, 11, 19, 43, 67, 163} : Finset ℕ) := by
  by_cases hb : d ≤ 163
  · exact classNumber_one_iff_of_le hd hs hb hdeg hx
  · have hout : d ∉ ({1, 2, 3, 7, 11, 19, 43, 67, 163} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    refine iff_of_false (fun hc ↦ ?_) hout
    obtain ⟨hp, hr, -⟩ := prime_and_residue (by omega) hs hdeg hx hc
    let t := d / 24
    have hdt : d = 24 * t + 19 := by dsimp [t]; omega
    have hlarge : 47 < 6 * t + 5 := by
      by_contra! h
      have heq : d = 187 := by omega
      rw [heq] at hp
      exact (by decide +kernel : ¬Nat.Prime 187) hp
    have hpoly := (rabinowitsch_prime_values hdeg hp (n := 6 * t + 5)
      (by omega) (by omega) hx).mp hc
    let i : Fin 125 := ⟨t / 120, by omega⟩
    let j : Fin 120 := ⟨t % 120, Nat.mod_lt _ (by decide)⟩
    have ht : 120 * i.val + j.val = t := by dsimp [i, j]; omega
    have he := small_divisor_sieve i j
    dsimp only at he
    rw [ht] at he
    apply he (by omega)
    intro k
    have hk := k.isLt
    have hv := hpoly k.val (by omega)
    have hcop {q : ℕ} (hq : q.Prime) (hltq : q ≤ 47) :
        q.Coprime (k.val ^ 2 + k.val + (6 * t + 5)) :=
      (Nat.coprime_primes hq hv).mpr (by omega)
    simp only [sieveProduct, Nat.coprime_mul_iff_left]
    repeat' constructor
    all_goals exact hcop (by decide) (by decide)

end MetaMathlibExt.StarkHeegner
