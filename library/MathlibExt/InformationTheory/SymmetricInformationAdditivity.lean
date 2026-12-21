/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators

universe u

namespace InformationTheory

open Finset Real

private noncomputable abbrev info {X T : Type*} [Fintype X] [Fintype T]
    (p : X → ℝ) (k : X → T → ℝ) :=
  ∑ y, ∑ x, let q := ∑ i, p i*k i y; p x*(k x y-q)*log (k x y/q)

private lemma pair_form {X T : Type*} [Fintype X] [Fintype T] (p : X → ℝ) (k : X → T → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1) (hk : ∀ x y, 0 < k x y) :
    info p k = ∑ x, ∑ j, p x*p j * ∑ y, k x y * log (k x y/k j y) := by
  have hpos : ∃ i, 0 < p i := by by_contra! he; have := sum_nonpos (s := univ) (fun i _ => he i)
                                 linarith
  obtain ⟨i,hi⟩ := hpos
  have point (v : X → ℝ) (hv : ∀ x, 0 < v x) :
      let q := ∑ x, p x*v x
      (∑ x, p x*(v x-q)*log (v x/q)) = ∑ x, ∑ j, p x*p j*(v x*log (v x/v j)) := by
    let q := ∑ x, p x*v x
    have hq : 0 < q := (mul_pos hi (hv i)).trans_le
      (single_le_sum (fun x _ => mul_nonneg (hp x) (hv x).le) (mem_univ i))
    change (∑ x, p x*(v x-q)*log (v x/q)) = _
    have left (x) : p x*(v x-q)*log (v x/q) =
        p x*v x*log (v x) - q*(p x*log (v x)) - (p x*v x)*log q + p x*(q*log q) := by
      rw [log_div (hv x).ne' hq.ne']; ring
    have right (x j) : p x*p j*(v x*log (v x/v j)) =
        p j*(p x*v x*log (v x)) - (p x*v x)*(p j*log (v j)) := by
      rw [log_div (hv x).ne' (hv j).ne']; ring
    simp_rw [left,right]; simp only [sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,hn,one_mul]
    change _ - _ - q*log q + q*log q = _ - q*_; ring
  dsimp only [info]; simp_rw [point (fun x => k x _) (fun x => hk x _)]
  simp only [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro x _; rw [sum_comm]

/-- **Symmetric KL information adds across conditionally independent observations.** Let the
input alphabet and the two output alphabets be finite, let $p$ be an input law, and let the two
channels have strictly positive rows. The symmetric KL information is the expected KL divergence
from one channel row to another when their input labels are drawn independently from the prior.
Consequently two observations that are independent given the input contribute the sum of their
separate symmetric informations, with no requirement that the observations be marginally
independent.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.8, (7.49)–(7.52), pp. 135–136. The source argues in the discrete case.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem symmetric_information_additivity {X A B : Type u} [Fintype X] [Fintype A] [Fintype B]
    (p : X → ℝ) (K : X → A → ℝ) (L : X → B → ℝ) (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1)
    (hk : ∀ x y, 0 < K x y) (hl : ∀ x z, 0 < L x z) (hk1 : ∀ x, ∑ y, K x y = 1)
    (hl1 : ∀ x, ∑ z, L x z = 1) :
    let J := fun {T : Type u} [Fintype T] (k : X → T → ℝ) =>
      ∑ y, ∑ x, let q := ∑ i, p i*k i y; p x*(k x y-q)*log (k x y/q)
    J K = ∑ x, ∑ j, p x*p j * ∑ y, K x y * log (K x y/K j y) ∧
      J (fun x (yz : A × B) => K x yz.1 * L x yz.2) = J K + J L := by
  refine ⟨pair_form p K hp hn hk, ?_⟩
  change info p (fun x (yz : A × B) => K x yz.1 * L x yz.2) = info p K + info p L
  rw [pair_form p (fun x (yz : A × B) => K x yz.1 * L x yz.2) hp hn
      (fun x yz => mul_pos (hk x yz.1) (hl x yz.2)),
    pair_form _ _ hp hn hk, pair_form _ _ hp hn hl, ← sum_add_distrib]
  apply sum_congr rfl; intro x _; rw [← sum_add_distrib]; apply sum_congr rfl; intro j _
  rw [← mul_add]; congr 1; rw [Fintype.sum_prod_type]
  have term (a b) : K x a * L x b * log (K x a * L x b / (K j a * L j b)) =
      L x b * (K x a * log (K x a/K j a)) + K x a * (L x b * log (L x b/L j b)) := by
    rw [mul_div_mul_comm,log_mul (div_pos (hk _ _) (hk _ _)).ne' (div_pos (hl _ _) (hl _ _)).ne']
    ring
  simp_rw [term]; simp only [sum_add_distrib,← sum_mul,← mul_sum,hk1,hl1,one_mul]

end InformationTheory
