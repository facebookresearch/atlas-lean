/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace InformationTheory
open Real Finset

/-- **Affinity of a Poisson-sized iid sample with potentially different intensities.**
Under the two hypotheses, draw a Poisson sample size of mean $r$ or $s$, then draw that
many independent marks from $p$ or $q$ on a finite mark set. The observed word includes its length.
If $B$ is the one-mark Hellinger affinity, the entire experiment has affinity
$\exp(-(r+s)/2+\sqrt{rs}\,B)$. For equal intensities this gives $\exp(-r(1-B))$,
including the empty word; zero intensities and disjoint mark supports need no exception.
The displayed sum uses the actual masses of all ordered words of each length.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.1, equation (7.5), p. 117, defines the affinity via the square roots
of the two probability laws. The random-length product formula with two Poisson intensities
is derived here for finite mark alphabets.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem poissonized_sample_affinity {X : Type*} [Fintype X] (p q : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    let P := fun (t : ℝ) (v : X → ℝ) (n : ℕ) (w : Fin n → X) =>
      (exp (-t) * t^n / n.factorial) * ∏ i, v (w i)
    let B := ∑ x, sqrt (p x * q x)
    (∑' n : ℕ, ∑ w : Fin n → X, sqrt (P r p n w * P s q n w)) =
      exp (-(r+s)/2 + sqrt (r*s)*B) := by
  classical
  intro P B
  let u := sqrt (r*s)
  let t := -(r+s)/2
  have usq : u^2 = r*s := sq_sqrt (mul_nonneg hr hs)
  have et : exp t ^ 2 = exp (-r)*exp (-s) := by
    rw [sq,←exp_add,←exp_add]; congr 1; dsimp [t]; ring
  have atom n (w : Fin n → X) : sqrt (P r p n w * P s q n w) =
      exp t * u^n / n.factorial * ∏ i, sqrt (p (w i)*q (w i)) := by
    have pp : 0 ≤ P r p n w := by
      have h := prod_nonneg (s := univ) (fun i _ => hp (w i)); dsimp only [P]; positivity
    have qq : 0 ≤ P s q n w := by
      have h := prod_nonneg (s := univ) (fun i _ => hq (w i)); dsimp only [P]; positivity
    have uu : 0 ≤ u := sqrt_nonneg _
    apply (sqrt_eq_iff_eq_sq (mul_nonneg pp qq) (by positivity)).mpr
    dsimp only [P]; rw [mul_pow,div_pow,mul_pow,et,←pow_mul, Nat.mul_comm n 2,pow_mul,usq,
      mul_pow,←prod_pow]; simp_rw [sq_sqrt (mul_nonneg (hp _) (hq _))]; rw [prod_mul_distrib]; ring
  have power n : (∑ w : Fin n → X, ∏ i, sqrt (p (w i)*q (w i))) = B^n := by
    simpa [B] using (sum_pow' (univ : Finset X) (fun x => sqrt (p x*q x)) n).symm
  have lengthMass n : (∑ w : Fin n → X, sqrt (P r p n w * P s q n w)) =
      exp t * ((u*B)^n / n.factorial) := by
    simp_rw [atom]; rw [←mul_sum,power,mul_pow]; ring
  simp_rw [lengthMass]; rw [tsum_mul_left,(NormedSpace.expSeries_div_hasSum_exp (u*B)).tsum_eq,
    ←Real.exp_eq_exp_ℝ,←exp_add]

end InformationTheory
