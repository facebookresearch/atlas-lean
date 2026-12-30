/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.PrimeFin
public import MathlibExt.Data.Set.Density
import MathlibExt.NumberTheory.ErdosProblem851.NearFull
import MathlibExt.NumberTheory.ErdosProblem851.PrimeCount

/-!
# Romanoff's theorem and Erdős problem 851
-/

@[expose] public section

/-!
# Erdős Problem #851

Romanoff's theorem gives positive lower density for the integers of the form
`2 ^ k + p` with `p` prime. Moreover, for every `ε > 0` there is `r` such that
the integers of the form `2 ^ k + n` with `n` having at most `r` distinct prime
divisors have lower density at least `1 - ε`.
UnsolvedMath record `EP-851`, dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.NumberTheory.ErdosProblem851Wanted

/-- **Natural numbers with at most $r$ distinct prime factors.** For natural numbers $n$ and $r$,
$n$ has at most $r$ distinct prime factors when $n = 0$ or at most $r$ distinct primes divide $n$;
the number $0$ is counted as having no prime factors.

Source: EP-851 [Erdős Problems]. -/
def HasAtMostRPrimeFactors (n r : ℕ) : Prop :=
  n.primeFactors.card ≤ r

/-- **Sums of a power of two and a number with few prime factors.** For a natural number $r$, a
natural number $m$ is of this form when $m = 2^k + n$ for some natural numbers $k$ and $n$ such
that $n = 0$ or at most $r$ distinct primes divide $n$.

Source: EP-851 [Erdős Problems]. -/
def Representable (r m : ℕ) : Prop :=
  ∃ k n : ℕ, m = 2 ^ k + n ∧ HasAtMostRPrimeFactors n r

/-- **Sums of a power of two and a prime.** A natural number $m$ is of this form when
$m = 2^k + p$ for some natural number $k$ and some prime $p$.

Source: Romanoff's theorem in EP-851 [Erdős Problems]. -/
def PrimeRepresentable (m : ℕ) : Prop :=
  ∃ k p : ℕ, m = 2 ^ k + p ∧ p.Prime

/-- **Erdős Problem 851.** The proposition asserts two things. First, the set of natural numbers
of the form $2^k + p$, with $k$ a natural number and $p$ prime, has positive lower density
(Romanoff's theorem). Second, for every real number $\varepsilon > 0$ there is a natural number
$r$ such that the set of natural numbers of the form $2^k + n$, with $k$ and $n$ natural numbers
and with $n = 0$ or at most $r$ distinct primes dividing $n$, has lower density at least
$1 - \varepsilon$.

Source: EP-851 [Erdős Problems]. -/
noncomputable def Statement : Prop :=
  0 < Set.lowerDensity {m | PrimeRepresentable m} ∧
    ∀ (ε : ℝ), ε > 0 → ∃ r : ℕ, 1 - ε ≤ Set.lowerDensity {m | Representable r m}

private theorem lowerDensity_of_counts (P : ℕ → Prop) (c : ℝ)
    (h : ∀ᶠ N : ℕ in Filter.atTop, open Classical in
      N * c ≤ (((Finset.range N).filter P).card : ℝ)) : c ≤ Set.lowerDensity {m | P m} := by
  classical
  apply Filter.le_liminf_of_le (Filter.isCoboundedUnder_ge_of_le _ (fun n ↦
    Set.partialDensity_le_one {m | P m} Set.univ n))
  filter_upwards [h, Filter.eventually_ge_atTop 1] with N hN hpos
  have he : ({m | P m} ∩ Set.Iio N : Set ℕ) = ↑((Finset.range N).filter P) := by
    ext m; simp [and_comm]
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, he, Set.ncard_coe_finset,
    Set.ncard_Iio_nat]
  exact (le_div_iff₀ (Nat.cast_pos.mpr hpos)).mpr (by linarith only [hN])

/--
**Erdős Problem 851 on powers of two plus numbers with few prime factors.** The statement that the
set of natural numbers of the form $2^k + p$, with $k$ a natural number and $p$ prime, has positive
lower density, and that for every real number $\varepsilon > 0$ there is a natural number $r$ such
that the set of natural numbers of the form $2^k + n$, with $k$ and $n$ natural numbers and with
$n = 0$ or at most $r$ distinct primes dividing $n$, has lower density at least $1 - \varepsilon$.

The first part is due to N. P. Romanoff (Math. Ann. 109 (1934), 668–678): erdosproblems.com/851
reports that "Romanoff [Ro34] proved that the set of integers of the form $2^k+p$ (where $p$ is
prime) has positive lower density". The page's question is "Let $\epsilon>0$. Is there some
$r\ll_\epsilon 1$ such that the density of integers of the form $2^k+n$, where $k\geq 0$ and $n$ has
at most $r$ prime divisors, is at least $1-\epsilon$?", and the page reports that "This was solved,
using GPT-5.2 Pro, by Price (see the comments)"; that solution is unrefereed.

Source: N. P. Romanoff, Über einige Sätze der additiven Zahlentheorie, Math. Ann. 109 (1934),
668–678, doi:10.1007/BF01449161; T. F. Bloom, Erdős Problems, Problem #851,
https://www.erdosproblems.com/851 (read via a cached copy of 28 November 2026).
-/
public theorem Statement_holds : Statement := by
  obtain ⟨c, hc, hprime⟩ := Romanoff.eventually_prime_count
  refine ⟨hc.trans_le (lowerDensity_of_counts PrimeRepresentable c hprime), ?_⟩
  intro ε hε
  obtain ⟨r, hr⟩ := Romanoff.eventually_almost_count ε hε
  exact ⟨r, lowerDensity_of_counts (Representable r) (1 - ε) hr⟩

end MathlibExt.NumberTheory.ErdosProblem851Wanted
