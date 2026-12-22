/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCube
import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import MathlibExt.Probability.MarkovChainContraction
import MathlibExt.InformationTheory.ConditionalMutualInformation

/-!
# From parity bias to total variation

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §24.2, Lemma 24.2.15 and its proof, pp. 464–465, and Lemma
24.2.17, p. 465.
-/

public section

namespace InformationTheory

open Finset BooleanCube
open MathlibExt.Probability.MarkovChainContraction (tvDist)

/-- **Parity test on a binary word.** The output is `true` when an odd number of the selected
coordinates are `true`; in particular the empty test returns `false`.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §24.2, Definition 24.2.10, p. 463, for the nonzero linear tests;
the empty subset gives the zero test. -/
@[expose] def parityBit {n : ℕ} (S : Finset (Fin n)) (x : BoolCube n) : Bool :=
  decide (Odd (S.filter (fun i ↦ x i = true)).card)

private abbrev flipBits {n : ℕ} (x : BoolCube n) : BoolCube n := fun i ↦ !(x i)

private lemma flip_injective {n : ℕ} : Function.Injective (@flipBits n) := by
  intro x y h
  funext i
  simpa only [flipBits, Bool.not_not] using congrArg Bool.not (congrFun h i)

private noncomputable abbrev sign {n : ℕ} (S : Finset (Fin n)) (x : BoolCube n) :=
  cubeChi n S (flipBits x)

private lemma sign_formula {n} (S : Finset (Fin n)) (x : BoolCube n) :
    sign S x = if parityBit S x then (-1 : ℝ) else 1 := by
  have hv (i : Fin n) : cubeVal (flipBits x i) = if x i = true then -1 else 1 := by
    cases h : x i <;> simp [flipBits, h]
  change (∏ i ∈ S, cubeVal (flipBits x i)) = _
  simp only [hv, ← prod_filter, prod_const, parityBit, decide_eq_true_eq]
  split_ifs with h
  · exact h.neg_one_pow
  · exact (Nat.not_odd_iff_even.mp h).neg_one_pow

private lemma abs_sign {n} (S : Finset (Fin n)) (x : BoolCube n) : |sign S x| = 1 := by
  rw [sign_formula]; split <;> norm_num

private lemma sum_mass {α : Type*} [Fintype α] (p : PMF α) : ∑ x, (p x).toReal = 1 := by
  have h := congrArg ENNReal.toReal p.tsum_coe
  rwa [ENNReal.tsum_toReal_eq (fun x ↦ p.apply_ne_top x), tsum_fintype, ENNReal.toReal_one] at h

private lemma sign_mean {n} (p : PMF (BoolCube n)) (S : Finset (Fin n)) :
    ∑ x, (p x).toReal * sign S x = 1 - 2 * ((p.map (parityBit S)) true).toReal := by
  let q := p.map (parityBit S)
  have hsum := sum_mass q
  rw [Fintype.sum_bool] at hsum
  simp only [sign_formula]
  rw [sum_toReal_mul_comp p (parityBit S) (fun b ↦ if b then (-1 : ℝ) else 1), Fintype.sum_bool]
  change (q true).toReal * (-1) + (q false).toReal * 1 = 1 - 2 * (q true).toReal
  linarith

/-- **Pointwise deviation from a uniform atom.** Let $\varepsilon\ge 0$. If every nonempty parity
has probability of one within $\varepsilon$ of $1/2$, then each atom differs from $2^{-n}$ by at
most $2\varepsilon$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §24.2, proof of Lemma 24.2.15, pp. 464–465, for a uniformly seeded
generator. The estimate here is for any finite law with the specified parity biases. -/
theorem abs_mass_sub_uniform_le_of_parityBias {n : ℕ} (p : PMF (BoolCube n)) {ε : ℝ}
    (hε : 0 ≤ ε) (hb : ∀ S : Finset (Fin n), S.Nonempty →
      |((p.map (parityBit S)) true).toReal - 1/2| ≤ ε) (a : BoolCube n) :
    |(p a).toReal - (2 ^ n : ℝ)⁻¹| ≤ 2 * ε := by
  classical
  let A (S : Finset (Fin n)) := ∑ x, (p x).toReal * sign S x
  have hA0 : A ∅ = 1 := by simpa [A, sign] using sum_mass p
  have hA (S : Finset (Fin n)) (hS : S.Nonempty) : |A S| ≤ 2 * ε := by
    have h := abs_le.mp (hb S hS)
    rw [show A S = _ from sign_mean p S, abs_le]
    constructor <;> linarith
  have kernel (x : BoolCube n) : ∑ S, sign S x * sign S a = if x = a then (2 : ℝ)^n else 0 := by
    simpa only [sign, flip_injective.eq_iff] using
      sum_cubeChi_apply_mul_cubeChi_apply_eq_ite (flipBits x) (flipBits a)
  have expand : ∑ S, A S * sign S a = (p a).toReal * 2 ^ n := by
    simp only [A, sum_mul, mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum, kernel, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  let term (S : Finset (Fin n)) := A S * sign S a - (if S = ∅ then 1 else 0)
  have hterm (S : Finset (Fin n)) : |term S| ≤ 2 * ε := by
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp [term, hA0, sign, hε]
    · simpa only [term, ite_eq_right hs.ne_empty, sub_zero, abs_mul, abs_sign, mul_one] using
        hA S hs
  have bound : |(p a).toReal * 2 ^ n - 1| ≤ (2 ^ n : ℝ) * (2 * ε) := by
    calc _ = |∑ S, term S| := by simp [term, sum_sub_distrib, expand]
         _ ≤ ∑ S, |term S| := abs_sum_le_sum_abs ..
         _ ≤ ∑ _S : Finset (Fin n), 2 * ε := sum_le_sum fun S _ ↦ hterm S
         _ = _ := by simp [Fintype.card_finset, nsmul_eq_mul]
  have hn : 0 < (2 : ℝ)^n := by positivity
  apply (mul_le_mul_iff_of_pos_right hn).mp
  rwa [← abs_of_pos hn, ← abs_mul, abs_of_pos hn, sub_mul, inv_mul_cancel₀ hn.ne', mul_comm (2*ε)]

/-- **Total variation from uniform.** Let $\varepsilon\ge 0$. If each nontrivial parity test has
error at most $\varepsilon$ relative to a fair bit, then the law on the $n$-cube has total
variation distance at most $2^n\varepsilon$ from uniform. The distance is half the sum of
absolute mass differences.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §24.2, Lemma 24.2.15, pp. 464–465, for an ε-biased generator. The
statement here allows arbitrary probability mass functions on the cube. -/
theorem tvDist_uniform_le_of_parityBias {n : ℕ} (p : PMF (BoolCube n)) {ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ S : Finset (Fin n), S.Nonempty → |((p.map (parityBit S)) true).toReal - 1/2| ≤ ε) :
    tvDist p (PMF.uniformFintype (BoolCube n)) ≤ 2 ^ n * ε := by
  have h := Finset.sum_le_sum (s := (univ : Finset (BoolCube n))) fun x _ ↦
    abs_mass_sub_uniform_le_of_parityBias p hε hb x
  simp only [sum_const, card_univ, card_boolCube, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  change 1/2 * (∑ x, |(p x).toReal - ((PMF.uniformFintype (BoolCube n)) x).toReal|) ≤ _
  simp only [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [card_boolCube]
  push_cast
  linarith

/-- **Uniformity on any $t$ coordinates.** Let $\varepsilon\ge 0$ and let a law on the $n$-cube
give every nonempty parity on at most $t$ coordinates probability of one within $\varepsilon$
of $1/2$. Reading an ordered tuple of $t$ distinct coordinates is then within $2^t\varepsilon$
of uniform in total variation. Only parities involving at most $t$ coordinates need satisfy
the bias bound.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §24.2, Lemma 24.2.17, p. 465, for a generator with all nonzero
parities biased by at most ε. Only parities on at most $t$ coordinates are required here. -/
theorem tvDist_map_coordinates_uniform_le {n t : ℕ} (p : PMF (BoolCube n)) (e : Fin t ↪ Fin n)
    {ε : ℝ} (hε : 0 ≤ ε) (hb : ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ t →
      |((p.map (parityBit S)) true).toReal - 1/2| ≤ ε) :
    tvDist (p.map (fun x ↦ x ∘ e)) (PMF.uniformFintype (BoolCube t)) ≤ 2 ^ t * ε := by
  apply tvDist_uniform_le_of_parityBias _ hε
  intro S hs
  have h := hb (S.map e) hs.map (by simpa using S.card_le_univ)
  have he : (parityBit S ∘ fun x : BoolCube n ↦ x ∘ e) = parityBit (S.map e) := by
    funext x
    simp [parityBit, filter_map, Function.comp_def]
  rwa [PMF.map_comp, he]

end InformationTheory
