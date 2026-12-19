/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.HashedGramCovariance
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Two different Gram queries on the same two-bucket sketch

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.6, Problem 3.6, pp. 75–76, concerns a squared counter. The
negative covariance and dependent bucket assignments in this finite example are verified here.
-/

open Finset MathlibExt.Probability.HashedGramCovariance
open MathlibExt.Probability.FiniteProbability (expectation)

namespace MathlibExtTest.HashedGramCovariance

/-- **Exhaustive negative covariance on four keys.** Use two buckets, assigning the first
three keys independent bits and the last their XOR. Every pair of bucket values is uniform,
but four values have fixed parity. Enumerate all eight bucket tables and all sixteen sign
tables independently. The two distinct vector pairs below have true inner products one and
two; the estimated means are one and two, but the centered product averages to minus one.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.6, Problem 3.6(1)–(2), p. 76, asks about a single quadratic
query. This enumeration uses all entries of the actual shared bucket sketches. -/
public theorem two_buckets :
    let h (a : Fin 3 → Bool) : Fin 4 → Bool := ![a 0, a 1, a 2, xor (xor (a 0) (a 1)) (a 2)]
    let x : Fin 4 → ℤ := ![1, 1, 0, 0]
    let y : Fin 4 → ℤ := ![0, 1, 1, 0]
    let u : Fin 4 → ℤ := ![1, -1, 1, 0]
    let v : Fin 4 → ℤ := ![0, -1, 1, -1]
    let g (k : (Fin 3 → Bool) × (Fin 4 → Bool)) := gram (h k.1) k.2 x y
    let l (k : (Fin 3 → Bool) × (Fin 4 → Bool)) := gram (h k.1) k.2 u v
    (∀ i j, i ≠ j → ∀ b c, (univ.filter fun a ↦ h a i = b ∧ h a j = c).card = 2) ∧
    (∑ i, x i * y i) = 1 ∧ (∑ i, u i * v i) = 2 ∧ (∑ k, g k) = 128 ∧ (∑ k, l k) = 256 ∧
      (∑ k, (g k - 1) * (l k - 2)) = -128 := by
  decide +kernel

/-- Uniform weights on all sign tables of `Fin n` are four-wise fair once the fibre counts
are right. -/
private theorem fourWise_uniform {n : ℕ}
    (hc : ∀ T : Finset (Fin n), T.card ≤ 4 → ∀ a : T → Bool,
      (univ.filter fun z : Fin n → Bool ↦ (fun i : T ↦ z i) = a).card * 2 ^ T.card = 2 ^ n) :
    FourWise (fun _ ↦ (1 : ℝ) / 2 ^ n) (fun z : Fin n → Bool ↦ z) := by
  refine ⟨fun _ ↦ by positivity, fun T hT a ↦ ?_⟩
  rw [sum_const, nsmul_eq_mul]
  have h := hc T hT a
  have h' : ((univ.filter fun z : Fin n → Bool ↦ (fun i : T ↦ z i) = a).card : ℝ) * 2 ^ T.card =
      2 ^ n := by exact_mod_cast h
  field_simp; linarith

private theorem fourWise_four : FourWise (fun _ ↦ (1 : ℝ) / 2 ^ 4) (fun z : Fin 4 → Bool ↦ z) :=
  fourWise_uniform (by decide +kernel)

private theorem fourWise_two : FourWise (fun _ ↦ (1 : ℝ) / 2 ^ 2) (fun z : Fin 2 → Bool ↦ z) :=
  fourWise_uniform (by decide +kernel)

private theorem mean_indicator {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] (w : ℝ) :
    mean (fun _ ↦ w) (fun a ↦ if P a then 1 else 0) = (univ.filter P).card * w := by
  simp [mean, expectation, mul_comm, sum_ite]

/-- **The real-valued covariance theorem on the dependent-bucket fixture.** With uniform
weights on the eight bucket tables and the sixteen sign tables, the weighted covariance of the
two estimates of `two_buckets` is minus one. -/
public theorem two_buckets_real :
    let h (a : Fin 3 → Bool) : Fin 4 → Bool := ![a 0, a 1, a 2, xor (xor (a 0) (a 1)) (a 2)]
    let x : Fin 4 → ℝ := ![1, 1, 0, 0]
    let y : Fin 4 → ℝ := ![0, 1, 1, 0]
    let u : Fin 4 → ℝ := ![1, -1, 1, 0]
    let v : Fin 4 → ℝ := ![0, -1, 1, -1]
    mean (fun _ : Fin 3 → Bool ↦ (1 : ℝ) / 8) (fun b ↦
      mean (fun _ : Fin 4 → Bool ↦ (1 : ℝ) / 2 ^ 4) (fun z ↦
        (gram (h b) z x y - ∑ i, x i * y i) * (gram (h b) z u v - ∑ i, u i * v i))) = -1 := by
  intro h x y u v
  rw [covariance fourWise_four]
  have hcol (i j : Fin 4) (hij : i ≠ j) :
      mean (fun _ : Fin 3 → Bool ↦ (1 : ℝ) / 8) (fun b ↦ if h b i = h b j then 1 else 0) =
        1 / 2 := by
    have := uniform_collision (fun _ : Fin 3 → Bool ↦ (1 : ℝ) / 8) h i j (fun b c ↦ by
      rw [mean_indicator]
      have hc := two_buckets.1 i j hij b c
      simp only [h] at hc ⊢; rw [hc]; norm_num)
    simpa using this
  rw [sum_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four]
  rw [hcol 0 1 (by decide), hcol 0 2 (by decide), hcol 0 3 (by decide), hcol 1 2 (by decide),
    hcol 1 3 (by decide), hcol 2 3 (by decide)]
  norm_num [x, y, u, v]

/-- **Zero error under an injective bucket map.** With the identity bucket map on two keys
and uniform four-wise fair signs, the weighted squared Frobenius error of any two-row matrix
is zero. -/
public theorem injective_zero (X : Fin 2 → Fin 2 → ℝ) :
    mean (fun _ : Unit ↦ (1 : ℝ)) (fun b ↦
      mean (fun _ : Fin 2 → Bool ↦ (1 : ℝ) / 2 ^ 2) (fun z ↦ ∑ r, ∑ t,
        (gram ((fun _ : Unit ↦ (id : Fin 2 → Fin 2)) b) z (X r) (X t) -
          ∑ i, X r i * X t i) ^ 2)) = 0 := by
  rw [frobenius fourWise_two]
  apply sum_eq_zero; intro e he
  have hne : e.1 ≠ e.2 := ne_of_lt (mem_filter.mp he).2
  simp [mean, expectation, hne]

/-- **Squared Frobenius error two in one bucket.** With every key in one bucket and uniform
four-wise fair signs, the two-row identity matrix has weighted squared Frobenius error two. -/
public theorem one_bucket_two :
    let X : Fin 2 → Fin 2 → ℝ := fun r i ↦ if r = i then 1 else 0
    mean (fun _ : Unit ↦ (1 : ℝ)) (fun b ↦
      mean (fun _ : Fin 2 → Bool ↦ (1 : ℝ) / 2 ^ 2) (fun z ↦ ∑ r, ∑ t,
        (gram ((fun _ : Unit ↦ fun _ : Fin 2 ↦ ()) b) z (X r) (X t) -
          ∑ i, X r i * X t i) ^ 2)) = 2 := by
  intro X
  rw [frobenius fourWise_two]
  rw [sum_filter, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, mean, expectation, X]

end MathlibExtTest.HashedGramCovariance
