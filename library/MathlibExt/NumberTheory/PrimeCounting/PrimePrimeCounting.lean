/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import MathlibExt.NumberTheory.PrimeNumberTheorem

/-!
# The iterated prime-counting function

Let $\pi(x)$ be the number of primes at most the real number $x$. This file proves
$\pi(\pi(x)) \sim x / (\log x)^2$ as $x \to \infty$, by applying the prime number theorem at $x$
and again at $\pi(x)$.

## Main results

* `MetaMathlibExt.primeCounting_primeCounting_isEquivalent`: $\pi(\pi(x)) \sim x / (\log x)^2$.

## References

* [K. A. Broughan and A. R. Barnett, *On the Subsequence of Primes Having Prime Subscripts*,
  Journal of Integer Sequences 12 (2009), Article 09.2.3 (Theorem, lines
  225–234)][broughan2009primesubscripts] (not read; unverified)
* The repository page
  `explicit-bounds-for-the-prime-counting-function/prime-prime-counting-asymptotic.md` under
  `graph/roadmap/NumberTheory/distribution-of-primes/prime-number-theorem` states this
  asymptotic.
-/

namespace MetaMathlibExt

open Asymptotics Filter

/-- `log (x / log x) ~ log x`: the two differ by `log (log x)`, which is `o(log x)`. -/
private lemma ppc_log_div_log_isEquivalent :
    (fun x : ℝ => Real.log (x / Real.log x)) ~[atTop] Real.log := by
  refine IsLittleO.isEquivalent ?_
  have hloglog : (fun x : ℝ => Real.log (Real.log x)) =o[atTop] Real.log :=
    Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop
  refine hloglog.neg_left.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [Pi.sub_apply, Real.log_div (by positivity) (Real.log_pos hx).ne']
  ring

/-- **Asymptotic of iterated prime counting.** Let $\pi(x)$ be the number of primes at most the
real number $x$. Then $\pi(\pi(x)) \sim x / (\log x)^2$ as $x \to \infty$: the ratio of
$\pi(\pi(x))$ to $x / (\log x)^2$ tends to $1$. The Lean proof is written here: it applies
`MathlibExt.NumberTheory.PrimeNumberTheoremWanted.prime_number_theorem` at $x$ and at $\pi(x)$.

Source: [K. A. Broughan and A. R. Barnett, *On the Subsequence of Primes Having Prime
Subscripts*, Journal of Integer Sequences 12 (2009), Article 09.2.3 (Theorem, lines
225–234)][broughan2009primesubscripts] (not read; unverified). -/
public theorem primeCounting_primeCounting_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop
      (fun x : ℝ => (Nat.primeCounting (Nat.primeCounting ⌊x⌋₊) : ℝ))
      (fun x : ℝ => x / ((Real.log x) ^ 2)) := by
  have hpi : Tendsto (fun x : ℝ => Nat.primeCounting ⌊x⌋₊) atTop atTop :=
    Nat.tendsto_primeCounting.comp tendsto_nat_floor_atTop
  -- The prime number theorem in a real variable: `π(⌊x⌋₊) ~ ⌊x⌋₊ / log ⌊x⌋₊ ~ x / log x`.
  have hfloor : (fun x : ℝ => (⌊x⌋₊ : ℝ)) ~[atTop] fun x => x := isEquivalent_nat_floor
  have hfloorq : (fun x : ℝ => (⌊x⌋₊ : ℝ) / Real.log (⌊x⌋₊ : ℝ)) ~[atTop]
      fun x => x / Real.log x :=
    hfloor.div (hfloor.log tendsto_id)
  have hy : (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] fun x => x / Real.log x :=
    (MathlibExt.NumberTheory.PrimeNumberTheoremWanted.prime_number_theorem.comp_tendsto
      (tendsto_nat_floor_atTop (α := ℝ))).trans hfloorq
  have hy_top : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hpi
  -- The prime number theorem at `π(⌊x⌋₊)`, which tends to infinity.
  have hpnt :=
    MathlibExt.NumberTheory.PrimeNumberTheoremWanted.prime_number_theorem.comp_tendsto hpi
  -- `log π(⌊x⌋₊) ~ log (x / log x) ~ log x`.
  have hlog : (fun x : ℝ => Real.log (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] Real.log :=
    (hy.log (hy.tendsto_atTop hy_top)).trans ppc_log_div_log_isEquivalent
  have hquot : (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) /
      Real.log (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop]
      fun x : ℝ => x / Real.log x / Real.log x :=
    hy.div hlog
  refine (hpnt.trans hquot).congr_right ?_
  filter_upwards with x
  rw [div_div, sq]

end MetaMathlibExt
