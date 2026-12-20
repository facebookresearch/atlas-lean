/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.Assumptions
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Lattice.Nat

/-!
# Pollard's rho with Floyd cycle detection

Operation counts and factor extraction for one attempt, with expected bounds under
an explicit random-map model.
-/

@[expose] public section

namespace Cslib.Crypto.PollardRho

open Cslib.Crypto.PublicKey.Assumptions
open Cslib.Crypto.PublicKey.RSA

noncomputable section

/-- Polynomial iteration on the canonical representatives modulo `N`. -/
def step (f : Polynomial ℤ) (N a : ℕ) : ℕ :=
  (f.eval (a : ℤ) % (N : ℤ)).toNat

/-- The orbit of `step f N` from `seed % N`: its `i`-th term is `step f N` applied `i` times to
`seed % N`. -/
def orbit (f : Polynomial ℤ) (N seed i : ℕ) : ℕ :=
  (step f N)^[i] (seed % N)

/-- Slow value, fast value, last gcd, evaluation count, and gcd count after `i` steps.
The initial state performs no comparison. -/
def floydRun (f : Polynomial ℤ) (N seed : ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ
  | 0 => (seed % N, seed % N, 0, 0, 0)
  | i + 1 =>
    let (a, b, _, evaluations, gcds) := floydRun f N seed i
    let a' := step f N a
    let b' := step f N (step f N b)
    (a', b', Int.gcd ((b' : ℤ) - (a' : ℤ)) N, evaluations + 3, gcds + 1)

/-- The least index `j` with `x j = x i` for some `i < j` (`0` when no value repeats). -/
def firstRepeat (x : ℕ → ℕ) : ℕ :=
  sInf {j | ∃ i < j, x i = x j}

/-- The earlier occurrence of the first repeated value. -/
def cycleStart (x : ℕ → ℕ) : ℕ :=
  sInf {i | i < firstRepeat x ∧ x i = x (firstRepeat x)}

/-- First positive comparison at which Floyd's two iterates meet. -/
def meetingIndex (x : ℕ → ℕ) : ℕ :=
  sInf {i | 0 < i ∧ x i = x (2 * i)}

/-- The integer difference `x (2 * i) - x i` used by the gcd, computed in `ℤ` to avoid truncated
natural subtraction. -/
def difference (x : ℕ → ℕ) (i : ℕ) : ℤ :=
  (x (2 * i) : ℤ) - (x i : ℤ)

/-- First positive step with a gcd greater than one, including a failed gcd equal to `N`. -/
def factorIndex (N : ℕ) (x : ℕ → ℕ) : ℕ :=
  sInf {i | 0 < i ∧ 1 < Int.gcd (difference x i) N}

/-- Output of one rho attempt: `(d, N / d)` with `d = gcd(x (2 * j) - x j, N)` at
`j = factorIndex N x`; a simultaneous collision gives `d = N`, hence `(N, 1)`. -/
def factorOutput (N : ℕ) (x : ℕ → ℕ) : ℕ × ℕ :=
  let d := Int.gcd (difference x (factorIndex N x)) N
  (d, N / d)

/-- Expectation under uniformly distributed coins of a nonempty finite type. -/
def uniformMean (S : Type*) [Fintype S] (a : S → ℝ) : ℝ :=
  (∑ s, a s) / Fintype.card S

/-- Sample one function uniformly, then reuse it throughout the orbit from the fixed seed. -/
def randomMapLaw (p : ℕ) (seed : Fin p) : PMF (ℕ → ℕ) :=
  letI : Nonempty (Fin p → Fin p) := ⟨id⟩
  (Cslib.Probability.PMF.uniformOfFintype (Fin p → Fin p)).map
    fun g i => (g^[i] seed).val

/-- **Pollard's rho with Floyd cycle detection.** For composite `N` and a prime divisor `p`,
the orbit modulo `p` has preperiod `μ` and cycle length `λ`. Its first positive Floyd meeting
is the least positive multiple of `λ` at least `μ`, at most `μ + λ`. Every Floyd step uses
three polynomial evaluations and one gcd. At a meeting the gcd is divisible by `p`; it is a
proper factor exactly when the difference is not divisible by all of `N`. Noncollision modulo
`N / p` is sufficient even for repeated prime factors, and is equivalent when `p` and `N / p`
are coprime. An attempt stops at the first gcd greater than one, possibly before this meeting.

The random-map model is equality of orbit laws with one uniformly sampled function on `Fin p`,
reused from a fixed seed. It is an explicit hypothesis on uniformly sampled polynomial/seed
pairs, not an assertion about every fixed polynomial. There is an absolute constant bounding
the expected `μ + λ`, meeting index, and attempt length by `C * sqrt p`. For `p ≤ sqrt N`,
the attempt uses expected `O(N^(1/4))` Floyd steps. Factor extraction requires the stated
noncollision condition; if it holds for every coin, the existing RSA factoring experiment
for any key with this modulus succeeds with probability one. Counts exclude bit complexity
and any cost of choosing the polynomial or restarting a failed attempt.

Sources: J. M. Pollard, "A Monte Carlo Method for Factorization", BIT Numerical Mathematics
15(3), 1975, pp. 331–334; D. E. Knuth, *The Art of Computer Programming*, Volume 2:
*Seminumerical Algorithms*, 3rd edition, Addison-Wesley, 1997, Section 4.5.4. -/
theorem_wanted pollardRhoFloyd :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N p : ℕ) (hN : 1 < N) (hp : p.Prime) (hpdiv : p ∣ N) (hpN : p < N)
        (S : Type) [Fintype S] [Nonempty S] (f : S → Polynomial ℤ) (seed : S → ℕ),
      let x := fun s => orbit (f s) N (seed s)
      let y := fun s i => x s i % p
      let μ := fun s => cycleStart (y s)
      let period := fun s => firstRepeat (y s) - μ s
      let t := fun s => meetingIndex (y s)
      let j := fun s => factorIndex N (x s)
      let A := fun n s => factorOutput n (orbit (f s) n (seed s))
      (∀ s,
        0 < period s ∧ firstRepeat (y s) = μ s + period s ∧ μ s + period s ≤ p ∧
        (∀ i, (0 < i ∧ y s i = y s (2 * i)) ↔
          (0 < i ∧ μ s ≤ i ∧ period s ∣ i)) ∧
        0 < t s ∧ t s = period s * ((max (μ s) 1 + period s - 1) / period s) ∧
        t s ≤ μ s + period s ∧
        (∀ i, 0 < i →
          floydRun (f s) N (seed s) i =
            (x s i, x s (2 * i), Int.gcd (difference (x s) i) N, 3 * i, i)) ∧
        p ∣ Int.gcd (difference (x s) (t s)) N ∧
        (IsFactorization N
            (Int.gcd (difference (x s) (t s)) N,
              N / Int.gcd (difference (x s) (t s)) N) ↔
          ¬ (N : ℤ) ∣ difference (x s) (t s)) ∧
        (x s (2 * t s) % (N / p) ≠ x s (t s) % (N / p) →
          IsFactorization N (A N s)) ∧
        (p.Coprime (N / p) →
          ((¬ (N : ℤ) ∣ difference (x s) (t s)) ↔
            x s (2 * t s) % (N / p) ≠ x s (t s) % (N / p))) ∧
        0 < j s ∧ j s ≤ t s ∧
        ((¬ (N : ℤ) ∣ difference (x s) (t s)) → IsFactorization N (A N s))) ∧
      ((∀ s, ¬ (N : ℤ) ∣ difference (x s) (t s)) →
        ∀ (key : Key), key.n = N → factorGame (PMF.pure key) A = PMF.pure true) ∧
      (∀ (z : Fin p),
        (Cslib.Probability.PMF.uniformOfFintype S).map y = randomMapLaw p z →
        uniformMean S (fun s => (μ s + period s : ℕ)) ≤ C * Real.sqrt p ∧
        uniformMean S (fun s => t s) ≤ C * Real.sqrt p ∧
        uniformMean S (fun s => j s) ≤ C * Real.sqrt p ∧
        ((p : ℝ) ≤ Real.sqrt N →
          uniformMean S (fun s => j s) ≤ C * Real.sqrt (Real.sqrt N) ∧
          uniformMean S (fun s => (3 * j s : ℕ)) ≤
            3 * C * Real.sqrt (Real.sqrt N)))

end

end Cslib.Crypto.PollardRho

end
