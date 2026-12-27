/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SmoothPrimePairsEH.Coloring
public import MathlibExt.NumberTheory.SmoothPrimePairsEH.Regroup
import Mathlib.Tactic

/-!
# Signed expansion of the quadratic sieve weight

The centering constant is always `6/p`, even when the translated hit is omitted.
For each prime in the union of two supports, the product of the two local factors
is affine in the hit indicator. Its average is affine in the hit density. Expanding
both products over the same subsets keeps the signs until after subtraction.
-/

namespace MetaMathlibExt.SmoothPrimePairsEH

open Finset

noncomputable section

/-- The sum over squarefree divisors in the sieve, centered at `6/p` for each prime even
when `K` omits a shift. The argument `n` is in the coordinates translated by `b`. -/
@[expose] public def amplitude (W : ℕ) (X : ℝ) (K : Finset (Fin 6)) (b n : ℕ) :=
  ∑ d ∈ sift W X, profile W X d * ∏ p ∈ d.primeFactors, (6 / (p : ℝ) - hit K b n p)

/-- Square of the amplitude on the translated presieve class, zero off it. -/
@[expose] public def weight (W v : ℕ) (X : ℝ) (K : Finset (Fin 6)) (b n : ℕ) :=
  residue W (v + b) n * amplitude W X K b n ^ 2

private def c (u : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ u then (6 / (p : ℝ)) ^ 2 else 6 / (p : ℝ)

private def l (u : Finset ℕ) (p : ℕ) : ℝ := if p ∈ u then 1 - 12 / (p : ℝ) else -1

/-- The product of the local first moments for primes in just one of `d,e` and the local
second moments for shared primes, at the supplied hit densities `t`. -/
@[expose] public def average (d e : ℕ) (t : ℕ → ℝ) :=
  ∏ p ∈ d.primeFactors ∪ e.primeFactors,
    if p ∈ d.primeFactors ∩ e.primeFactors then (6 / (p : ℝ)) ^ 2 + (1 - 12 / (p : ℝ)) * t p
    else 6 / (p : ℝ) - t p

/-- The weighted sum of the products of local moments over ordered sieve divisor pairs. -/
@[expose] public def mainSum (W : ℕ) (X : ℝ) (t : ℕ → ℝ) :=
  ∑ d ∈ sift W X, ∑ e ∈ sift W X, profile W X d * profile W X e * average d e t

/-- For every finite set `s` of primes coprime to `W` of product at most `X²`, the mass
in the translated presieve class with a hit at every prime of `s` differs from `C` times
the product of the densities by at most `6 ^ s.card * G (∏ p ∈ s, p)`. -/
@[expose] public def ClassBound (W v : ℕ) (X : ℝ) (K : Finset (Fin 6)) (b : ℕ)
    (S : Finset ℕ) (w t : ℕ → ℝ) (C : ℝ) (G : ℕ → ℝ) : Prop :=
  ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) → (∀ p ∈ s, W.Coprime p) →
    (∏ p ∈ s, p : ℕ) ≤ ⌊X ^ 2⌋₊ →
    |(∑ n ∈ S, w n * residue W (v + b) n * ∏ p ∈ s, hit K b n p) - C * ∏ p ∈ s, t p| ≤
      6 ^ s.card * G (∏ p ∈ s, p)

variable {W v d e b : ℕ} {X C : ℝ} {K : Finset (Fin 6)} {S : Finset ℕ} {w t G : ℕ → ℝ}

private theorem support (hd : d ∈ sift W X) (he : e ∈ sift W X) :
    let s := d.primeFactors ∪ e.primeFactors
    (∀ p ∈ s, Nat.Prime p ∧ W.Coprime p) ∧ (∏ p ∈ s, p : ℕ) ≤ ⌊X ^ 2⌋₊ := by
  obtain ⟨hd0, hdX, hcd⟩ := mem_reduced.mp (mem_filter.mp hd).1
  obtain ⟨he0, heX, hce⟩ := mem_reduced.mp (mem_filter.mp he).1
  rw [← Nat.primeFactors_mul hd0.ne' he0.ne']
  refine ⟨fun p h => ⟨Nat.prime_of_mem_primeFactors h,
    (hcd.mul_right hce).of_dvd_right (Nat.dvd_of_mem_primeFactors h)⟩, ?_⟩
  apply (Nat.le_of_dvd (mul_pos hd0 he0) (Nat.prod_primeFactors_dvd _)).trans
  apply Nat.le_floor
  rw [Nat.cast_mul, sq]
  exact mul_le_mul hdX heX (by positivity) ((Nat.cast_nonneg _).trans hdX)

private theorem affine (d e n : ℕ) (K : Finset (Fin 6)) (b : ℕ) :
    let u := d.primeFactors ∩ e.primeFactors
    (∏ p ∈ d.primeFactors, (6 / (p : ℝ) - hit K b n p)) *
      (∏ p ∈ e.primeFactors, (6 / (p : ℝ) - hit K b n p)) =
      ∏ p ∈ d.primeFactors ∪ e.primeFactors, (c u p + l u p * hit K b n p) := by
  let s := d.primeFactors ∪ e.primeFactors
  let u := d.primeFactors ∩ e.primeFactors
  let z (p : ℕ) := 6 / (p : ℝ) - hit K b n p
  have h : s.filter (· ∈ u) = u := by ext; simp [s, u]; tauto
  have he : ∏ p ∈ u, z p = ∏ p ∈ s, if p ∈ u then z p else 1 := by
    rw [← prod_filter, h]
  change (∏ p ∈ d.primeFactors, z p) * (∏ p ∈ e.primeFactors, z p) = _
  rw [← prod_union_inter, he, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  change z p * (if p ∈ u then z p else 1) = c u p + l u p * hit K b n p
  unfold c l z hit
  split_ifs <;> ring

private theorem expand (s : Finset ℕ) (a z : ℕ → ℝ) (t : ℕ → ℝ) (u : ℕ → ℕ → ℝ)
    (S : Finset ℕ) (w : ℕ → ℝ) (C : ℝ) :
    (∑ i ∈ S, w i * ∏ p ∈ s, (a p + z p * u i p)) - C * ∏ p ∈ s, (a p + z p * t p) =
      ∑ r ∈ s.powerset, ((∏ p ∈ r, z p) * ∏ p ∈ s \ r, a p) *
        ((∑ i ∈ S, w i * ∏ p ∈ r, u i p) - C * ∏ p ∈ r, t p) := by
  have key (y : ℕ → ℝ) : (∏ p ∈ s, (a p + z p * y p)) =
      ∑ r ∈ s.powerset, ((∏ p ∈ r, z p) * ∏ p ∈ s \ r, a p) * ∏ p ∈ r, y p := by
    simp_rw [add_comm (a _)]
    rw [Finset.prod_add]
    apply sum_congr rfl
    intro r _
    rw [prod_mul_distrib]
    ring
  simp_rw [key, Finset.mul_sum]
  rw [sum_comm, ← sum_sub_distrib]
  apply sum_congr rfl
  intro r _
  rw [mul_sub, Finset.mul_sum, mul_left_comm C]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

private theorem coeff {s r : Finset ℕ} (u : Finset ℕ) (H : Presieve W v)
    (hp : ∀ p ∈ s, Nat.Prime p ∧ W.Coprime p) (hr : r ⊆ s) :
    |(∏ p ∈ r, l u p) * ∏ p ∈ s \ r, c u p| ≤
      (((∏ p ∈ s \ r, p).divisors.card : ℝ) ^ 3) / (∏ p ∈ s \ r, p : ℕ) := by
  have h6 (p) (h : p ∈ s) : (6 : ℝ) / p ≤ 1 := by
    have hb := H.large (hp p h).1 (hp p h).2
    exact (div_le_one (by exact_mod_cast (hp p h).1.pos)).mpr (by exact_mod_cast
      (show 6 ≤ p by omega))
  rw [abs_mul, abs_prod, abs_prod]
  have h1 : (∏ p ∈ r, |l u p|) ≤ 1 := by
    apply prod_le_one₀ (fun _ _ => abs_nonneg _)
    intro p h
    unfold l
    split
    · rw [abs_le, show (12 : ℝ) / p = 2 * (6 / (p : ℝ)) by ring]
      constructor <;> linarith [h6 p (hr h), show 0 ≤ (6 : ℝ) / p by positivity]
    · norm_num
  apply (mul_le_of_le_one_left (prod_nonneg fun _ _ => abs_nonneg _) h1).trans
  apply le_trans (b := ∏ p ∈ s \ r, 6 / (p : ℝ))
  · apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
    intro p h
    have h0 : 0 ≤ (6 : ℝ) / p := by positivity
    unfold c
    split
    · rw [abs_of_nonneg (sq_nonneg _), sq]
      exact mul_le_of_le_one_right h0 (h6 p (mem_sdiff.mp h).1)
    · exact le_of_eq (abs_of_nonneg h0)
  · rw [prod_div_distrib, prod_const, ← Nat.cast_prod]
    exact div_le_div_of_nonneg_right (six_pow_le fun p h => (hp p (mem_sdiff.mp h).1).1)
      (Nat.cast_nonneg _)

private theorem pair_bound (H : Presieve W v) (hG : ∀ n, 0 ≤ G n)
    (h : ClassBound W v X K b S w t C G) (hd : d ∈ sift W X) (he : e ∈ sift W X) :
    let u := d.primeFactors ∩ e.primeFactors
    |(∑ n ∈ S, w n * residue W (v + b) n *
      ∏ p ∈ d.primeFactors ∪ e.primeFactors, (c u p + l u p * hit K b n p)) - C * average d e t| ≤
        pairError (d.primeFactors ∪ e.primeFactors) G := by
  let s := d.primeFactors ∪ e.primeFactors
  let u := d.primeFactors ∩ e.primeFactors
  have ha : average d e t = ∏ p ∈ s, (c u p + l u p * t p) := by
    apply prod_congr rfl
    intro p _
    unfold c l u
    split <;> ring
  obtain ⟨hp, hb⟩ := support hd he
  dsimp only
  rw [ha, expand s (c u) (l u) t (hit K b) S (fun n => w n * residue W (v + b) n) C]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro r hr
  have hrs := mem_powerset.mp hr
  have hrp := fun p h => (hp p (hrs h)).1
  have hm := Nat.le_of_dvd (prod_pos fun p h => (hp p h).1.pos)
    (prod_dvd_prod_of_subset r s id hrs)
  have h1 := h r hrp (fun p h => (hp p (hrs h)).2) (hm.trans hb)
  have h2 := h1.trans (mul_le_mul_of_nonneg_right (six_pow_le hrp) (hG _))
  rw [abs_mul]
  apply (mul_le_mul (coeff u H hp hrs) h2 (abs_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

private def entry (W v : ℕ) (K : Finset (Fin 6)) (b : ℕ)
    (S : Finset ℕ) (w : ℕ → ℝ) (d e : ℕ) : ℝ :=
  let u := d.primeFactors ∩ e.primeFactors
  ∑ n ∈ S, w n * residue W (v + b) n *
    ∏ p ∈ d.primeFactors ∪ e.primeFactors, (c u p + l u p * hit K b n p)

private theorem sum_entry (W v : ℕ) (X : ℝ) (K : Finset (Fin 6)) (b : ℕ)
    (S : Finset ℕ) (w : ℕ → ℝ) :
    (∑ n ∈ S, w n * weight W v X K b n) = ∑ d ∈ sift W X, ∑ e ∈ sift W X,
      profile W X d * profile W X e * entry W v K b S w d e := by
  simp only [weight, amplitude, sq, sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [entry, Finset.mul_sum]
  apply sum_congr rfl
  intro n _
  rw [← affine]
  ring

/-- For a presieve, `X > 1`, and nonnegative class errors satisfying `ClassBound`, the
weighted sieve sum differs from `C * mainSum W X t` by at most `totalError X G`. -/
public theorem expansion (H : Presieve W v) (hx : 1 < X) (hG : ∀ n, 0 ≤ G n)
    (h : ClassBound W v X K b S w t C G) :
    |(∑ n ∈ S, w n * weight W v X K b n) - C * mainSum W X t| ≤ totalError X G := by
  rw [sum_entry, mainSum]
  simp only [Finset.mul_sum, ← sum_sub_distrib]
  apply le_trans _ (sum_pairError W hx G hG)
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro d hd
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro e he
  rw [mul_left_comm C, ← mul_sub, abs_mul]
  obtain ⟨hd0, hd1⟩ := profile_bounds hx W d
  obtain ⟨he0, he1⟩ := profile_bounds hx W e
  rw [abs_of_nonneg (mul_nonneg hd0 he0)]
  exact mul_le_mul ((mul_le_mul hd1 he1 he0 (by norm_num)).trans (by norm_num))
    (pair_bound H hG h hd he) (abs_nonneg _) (by norm_num)

end

end MetaMathlibExt.SmoothPrimePairsEH
