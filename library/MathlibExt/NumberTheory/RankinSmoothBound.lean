/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SmoothNumberCountingPsi
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-!
# Rankin's inequality for smooth integers

A smooth integer at most the size cutoff contributes at least one after weighting.
Summing the geometric series over the permitted prime factors gives Rankin's bound.

## References

* K. S. Kedlaya, *Revisiting the sieve of Eratosthenes*, §3, Lemma 1 (Rankin), p. 2,
  <https://kskedlaya.org/18.785/eratosthenes.pdf>.
-/

namespace MathlibExt.NumberTheory

open Finset Real

/-- **Rankin's Euler product bound for the number of smooth integers.**
For real $x,z\ge1$, let $\Psi(x,z)$ count the positive integers $n\le x$ all of whose prime
factors are at most $z$. For every real $\delta>0$, this count is at most $x^\delta$ times
the product of $(1-p^{-\delta})^{-1}$ over the primes $p\le z$.

Source: K. S. Kedlaya, *Revisiting the sieve of Eratosthenes*, §3, Lemma 1 (Rankin), p. 2,
MIT 18.785, Spring 2007, <https://kskedlaya.org/18.785/eratosthenes.pdf>. -/
public theorem rankin_smooth_bound (x z δ : ℝ) (hx : 1 ≤ x) (hz : 1 ≤ z) (hδ : 0 < δ) :
    (MetaMathlibExt.smoothNumberCountingPsi x z hx hz : ℝ) ≤
      x ^ δ * ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - (p : ℝ) ^ (-δ))⁻¹ := by
  classical
  let f : ℕ →* ℝ :=
    { toFun := fun n ↦ (n:ℝ)^(-δ)
      map_one' := by simp
      map_mul' := fun m n ↦ by simp [Real.mul_rpow] }
  let N := ⌊z⌋₊+1
  let S := Nat.smoothNumbersUpTo ⌊x⌋₊ N
  have hf {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    change ‖(p:ℝ)^(-δ)‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_lt_zero.mpr hδ)
  have H := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hf N).2
  let e : S → N.smoothNumbers := fun n ↦ ⟨n.val,(Nat.mem_smoothNumbersUpTo.mp n.property).2⟩
  have hinj : Function.Injective e := fun a b h ↦
    Subtype.ext (congrArg (fun n : N.smoothNumbers ↦ n.val) h)
  have le (n : S) : 1 ≤ x^δ*f (e n) := by
    have hh := Nat.mem_smoothNumbersUpTo.mp n.property
    have hn : (0:ℝ)<n.val := by exact_mod_cast Nat.pos_of_ne_zero hh.2.1
    have hnx : (n.val:ℝ) ≤ x := (by exact_mod_cast hh.1 : (n.val:ℝ) ≤ ⌊x⌋₊).trans
      (Nat.floor_le (zero_le_one.trans hx))
    change 1 ≤ x^δ * (n.val:ℝ)^(-δ); rw [Real.rpow_neg hn.le,← div_eq_mul_inv]
    exact (one_le_div (Real.rpow_pos_of_pos hn _)).mpr (Real.rpow_le_rpow hn.le hnx hδ.le)
  have sub : ∑ n : S, f (e n) ≤ ∏ p ∈ Nat.primesBelow N, (1-f p)⁻¹ := by
    rw [← H.tsum_eq,← Finset.sum_image (g := e) (f := fun n : N.smoothNumbers ↦ f n.val)
      (s := univ) hinj.injOn]
    apply Summable.sum_le_tsum _ (fun _ _ ↦ by dsimp [f]; positivity) H.summable
  calc (MetaMathlibExt.smoothNumberCountingPsi x z hx hz:ℝ) = ∑ _ : S, (1:ℝ) := by
         simp [S,N,MetaMathlibExt.smoothNumberCountingPsi]
       _ ≤ ∑ n : S, x^δ*f (e n) := sum_le_sum fun n _ ↦ le n
       _ = _ := (Finset.mul_sum ..).symm
       _ ≤ _ := mul_le_mul_of_nonneg_left sub (Real.rpow_nonneg (zero_le_one.trans hx) _)

end MathlibExt.NumberTheory
