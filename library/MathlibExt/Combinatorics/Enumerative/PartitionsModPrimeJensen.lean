/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`PartitionsJensen/Target.lean`
(ChironTheCentaur/rh-lab-partitions-jensen, commit 57beb8dbff7b84e125931fe2e53080f325f4f108):
Copyright (c) 2026 Sky (GitHub: ChironTheCentaur). All rights reserved.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
Authors: Sky (GitHub: ChironTheCentaur)
-/

module

public import MathlibExt.Combinatorics.Enumerative.ColoredPartitionsJensen.Bridge
public import MathlibExt.Combinatorics.Enumerative.PartitionsModPrimeJensen.PartsModCircle

/-!
# Eventual hyperbolicity of Jensen polynomials for partitions into parts `≡ a (mod p)`

`MetaMathlibExt.eventually_jensen_hyperbolic_partitions_parts_mod`: for a prime `p`, an integer
`1 ≤ a < p`, and every `d ≥ 1`, the Jensen polynomials of degree `d` of the number `b_{a,p}(n)` of
partitions of `n` all of whose parts are congruent to `a` modulo `p` are hyperbolic for all large
shifts `n` (Bal, Haraldson, Males and Thompson, *Jensen Polynomials Associated with Wright's Circle
Method: Hyperbolicity and Turán Inequalities*, INTEGERS 25 (2025), Article A36, Theorem 4, part 2).

Proof:

* `PartitionsModPrimeJensen.card_filter_eq_bPM`: the partition count of the statement equals
  `bPM p a m = #(restricted m (· % p = a))`, by `rfl`;
* `PartitionsModPrimeJensen.partsMod_asymp` (circle method): for prime `p` and `1 ≤ a < p`, there
  exists `c₀` such that for every `J`, `b_{a,p}(n) = partsMain A s₀ q J n · (1 + ρ(n))` with
  `|ρ(n)| ≤ C n^{c₀ − J/2}` eventually (where `A = π²/(6p)`, `s₀ = 1/2 − a/p`, `q 0 > 0`);
* taking `J = ⌈2 c₀ + 3d/2⌉₊ + 1` gives `c₀ − J/2 < −3d/4`, so
  `log b_{a,p}(n) − log partsMain(n) = O(n^{c₀ − J/2}) = o(n^{(1/2 − 2)d/2})` (`log_bPM_bound`);
* `PartitionsModPrimeJensen.partsMain_model`: for `A > 0` and `q 0 > 0`, `log partsMain ∈ S_{1/2}`
  to every order and is eventually strictly concave (`(log partsMain)'' ≤ −c x^{−3/2}`), so
  `ColoredPartitionsJensen.eventually_card_roots_of_InS` concludes.
-/

@[expose] public section

open Filter Asymptotics Polynomial Topology
open MetaMathlibExt.ColoredPartitionsJensen MetaMathlibExt.PartitionsModPrimeJensen

namespace MetaMathlibExt.PartitionsModPrimeJensen

/-- The number of partitions of `m` in which each part `i` satisfies `i % p = a` (equivalent to
congruence `i ≡ a [MOD p]` for `a < p`) equals `bPM p a m`. -/
theorem card_filter_eq_bPM (p a m : ℕ) :
    (Finset.univ.filter fun π : Nat.Partition m => ∀ i ∈ π.parts, i % p = a).card = bPM p a m :=
  rfl

/-- For `e < 0`, `n ^ e → 0` as `n → ∞`. -/
private lemma tendsto_natCast_rpow_neg {e : ℝ} (he : e < 0) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ e) atTop (𝓝 0) := by
  have := (tendsto_rpow_neg_atTop (y := -e) (by linarith)).comp tendsto_natCast_atTop_atTop
  refine this.congr fun n => ?_
  simp only [Function.comp_apply, neg_neg]

/-- Logarithmic form of the `partsMod_asymp` asymptotic: for `e < 0`, eventually positive
`partsMain A s₀ q J`, and `(bPM p a n : ℝ) = partsMain A s₀ q J n * (1 + ρ)` with
`|ρ| ≤ C n^e`, eventually `bPM p a n > 0` and
`|log (bPM p a n) − log (partsMain A s₀ q J n)| ≤ 2 C n^e`. -/
theorem log_bPM_bound {p a : ℕ} {A s₀ e C : ℝ} {q : ℕ → ℝ} {J : ℕ} (he : e < 0)
    (hM : ∀ᶠ x : ℝ in atTop, 0 < partsMain A s₀ q J x)
    (h : ∀ᶠ n : ℕ in atTop, ∃ ρ : ℝ, |ρ| ≤ C * (n : ℝ) ^ e ∧
      (bPM p a n : ℝ) = partsMain A s₀ q J n * (1 + ρ)) :
    ∀ᶠ n : ℕ in atTop, 0 < (bPM p a n : ℝ) ∧
      |Real.log (bPM p a n : ℝ) - Real.log (partsMain A s₀ q J n)| ≤ 2 * (C * (n : ℝ) ^ e) := by
  have hsmall : ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ e < 1 / 2 := by
    have := (tendsto_natCast_rpow_neg he).const_mul C
    rw [mul_zero] at this
    exact (tendsto_order.1 this).2 (1 / 2) (by norm_num)
  filter_upwards [h, hsmall, tendsto_natCast_atTop_atTop.eventually hM] with n ⟨ρ, hρ, hn⟩ hs hMn
  have hρ' : 1 / 2 ≤ 1 + ρ := by linarith [neg_abs_le ρ]
  have h1 : 0 < 1 + ρ := by linarith
  refine ⟨hn ▸ mul_pos hMn h1, ?_⟩
  rw [hn, Real.log_mul hMn.ne' h1.ne', add_sub_cancel_left]
  have := abs_log_le_two_mul hρ'
  rw [add_sub_cancel_left] at this
  linarith

end MetaMathlibExt.PartitionsModPrimeJensen

namespace MetaMathlibExt

open scoped Classical in
private theorem isLittleO_natCast_rpow {a b : ℝ} (h : a < b) :
    (fun n : ℕ => (n : ℝ) ^ a) =o[atTop] (fun n : ℕ => (n : ℝ) ^ b) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (a - b)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (by linarith : 0 < b - a)).comp tendsto_natCast_atTop_atTop
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, neg_sub]
  refine ((isLittleO_one_iff ℝ).2 ht).mul_isBigO (isBigO_refl (fun n : ℕ => (n : ℝ) ^ b) atTop)
    |>.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← Real.rpow_add (by exact_mod_cast hn), sub_add_cancel]
  · exact Eventually.of_forall fun _ => one_mul _

/-- **Eventual hyperbolicity for partitions into parts $\equiv a \pmod{p}$.** Let $p$ be a prime,
let $a$ be an integer with $1 \le a < p$, and let $d \ge 1$ be an integer. For $m \in \mathbb{N}$
let $b_{a,p}(m)$ be the number of partitions of $m$ all of whose parts are congruent to $a$
modulo $p$. Then for all sufficiently large $n$ the Jensen polynomial
$J^{d,n}(X) = \sum_{j=0}^{d} \binom{d}{j} b_{a,p}(n + j) X^j$ is hyperbolic: the number of its
real roots, counted with multiplicity, equals its degree.

In the source, $b_{a,p}(n)$ is the coefficient of $q^n$ in $1/(q^a; q^p)_\infty$, and the case
$a = 0$ is also admitted there, although $(1; q^p)_\infty = 0$; the source also gives an asymptotic
formula, a Hermite-limit statement and higher order Turán inequalities, which are not part of
this statement.

Source: [J. Bal, F. Haraldson, J. Males and I. Thompson, *Jensen Polynomials Associated with
Wright's Circle Method: Hyperbolicity and Turán Inequalities* (Theorem 4(2),
p. 5)][bal2025jensen]. -/
theorem eventually_jensen_hyperbolic_partitions_parts_mod {p a : ℕ}
    (hp : p.Prime) (ha : 1 ≤ a) (hap : a < p) {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ n in atTop,
      (∑ j ∈ Finset.range (d + 1), C ((d.choose j : ℝ) *
          ((Finset.univ.filter fun π : Nat.Partition (n + j) =>
            ∀ i ∈ π.parts, i % p = a).card : ℝ)) * X ^ j).roots.card =
        (∑ j ∈ Finset.range (d + 1), C ((d.choose j : ℝ) *
          ((Finset.univ.filter fun π : Nat.Partition (n + j) =>
            ∀ i ∈ π.parts, i % p = a).card : ℝ)) * X ^ j).natDegree := by
  obtain ⟨c₀, hasymp⟩ := partsMod_asymp hp ha hap
  set J : ℕ := ⌈2 * c₀ + 3 * (d : ℝ) / 2⌉₊ + 1 with hJdef
  obtain ⟨q, hq, C', hC'⟩ := hasymp J
  have hJ : c₀ - (J : ℝ) / 2 < (1 / 2 - 2 : ℝ) * d / 2 := by
    have h1 : 2 * c₀ + 3 * (d : ℝ) / 2 ≤ ⌈2 * c₀ + 3 * (d : ℝ) / 2⌉₊ := Nat.le_ceil _
    have h2 : (J : ℝ) = ⌈2 * c₀ + 3 * (d : ℝ) / 2⌉₊ + 1 := by rw [hJdef]; push_cast; ring
    rw [h2]; linarith
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have he : c₀ - (J : ℝ) / 2 < 0 := by linarith
  obtain ⟨hMpos, hMin, c, hc, hconc⟩ := partsMain_model (pA_pos hp.pos) (pS p a) q hq J
  have hb := log_bPM_bound he hMpos hC'
  have hε : (fun n : ℕ => Real.log (bPM p a n : ℝ) - Real.log (partsMain (pA p) (pS p a) q J n))
      =o[atTop] fun n : ℕ => (n : ℝ) ^ ((1 / 2 - 2 : ℝ) * d / 2) := by
    refine IsBigO.trans_isLittleO (g := fun n : ℕ => (n : ℝ) ^ (c₀ - (J : ℝ) / 2)) ?_
      (isLittleO_natCast_rpow hJ)
    refine IsBigO.of_bound (2 * C') (hb.mono fun n hn => ?_)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    linarith [hn.2]
  exact eventually_card_roots_of_InS (α := fun n => (bPM p a n : ℝ)) (d := d) hd
    (hb.mono fun n hn => hn.1) (hMin d) (by norm_num) (by norm_num) hc hconc hε

end MetaMathlibExt
