/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.XorConstruction
public import MathlibExt.Probability.TotalVariationDistance
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Probability.MarkovChain.PermutationTupleKernel
import MathlibExt.Probability.MarkovMixing

/-!
# XOR lemma for statistical distance

Let `p₀` and `p₁` be probability mass functions on a finite type `α`. At every point `x` of
`Fin (n + 1) → α`, the masses of the two XOR laws `xorLaw p₀ p₁ n false` and
`xorLaw p₀ p₁ n true`, as real numbers, differ by `2⁻ⁿ ∏ᵢ (p₀ (x i) - p₁ (x i))`. When the
singletons of `α` are measurable, summing absolute values shows that the total variation distance
between the induced measures of the two XOR laws is the total variation distance between `p₀`
and `p₁` raised to the power `n + 1`, the number of coordinates.

## Main results

* `toReal_xorLaw_false_sub_toReal_xorLaw_true`: the mass identity
  `(xorLaw p₀ p₁ n false x).toReal - (xorLaw p₀ p₁ n true x).toReal =
  2⁻ⁿ * ∏ i, ((p₀ (x i)).toReal - (p₁ (x i)).toReal)`.
* `totalVariationDist_xorLaw`: for a finite type `α` with measurable singletons,
  `totalVariationDist (xorLaw p₀ p₁ n false).toMeasure (xorLaw p₀ p₁ n true).toMeasure =
  totalVariationDist p₀.toMeasure p₁.toMeasure ^ (n + 1)`.

## Implementation notes

The product `∏ᵢ (-1) ^ bᵢ` of the signs of a selector `b` is the sign of its `parity`; CSLibExt's
piling-up module proves the same identity for its own XOR of bits, which `MathlibExt` cannot
import. Expanding `∏ᵢ (p₀ (x i) - p₁ (x i))` over all selectors (`Fintype.prod_sum`) and
splitting the sum by parity (`Fintype.sum_fiberwise`) gives the mass identity from
`xorLaw_apply`. With measurable singletons, both total variation distances are half the `ℓ¹`
distances of the masses (`PermutationTupleKernel.totalVariationDist_toMeasure_eq_tvDist`), and
the sum over all `x` of `∏ᵢ |p₀ (x i) - p₁ (x i)|` is `(∑ₐ |p₀ a - p₁ a|) ^ (n + 1)`
(`Fintype.sum_pow`).

## References

* A. Sahai and S. Vadhan, *A Complete Problem for Statistical Zero Knowledge*, J. ACM 50(2)
  (2003), 196–249, Lemma 3.5 (p. 210) and Proposition 3.6 (p. 211).
-/

public section

namespace MathlibExt.Probability.XorConstruction

open MathlibExt.Probability.TotalVariationDistance

-- The product of the signs `(-1) ^ bᵢ` of a selector is the sign of its parity.
private theorem prod_sign_eq {n : ℕ} (b : Fin n → Bool) :
    ∏ i, (if b i then (-1 : ℝ) else 1) = if parity b then -1 else 1 := by
  induction n with
  | zero => simp [parity]
  | succ n ih =>
    have h : (∏ i : Fin n, if b i.castSucc then (-1 : ℝ) else 1) =
        if parity (Fin.init b) then -1 else 1 := ih (Fin.init b)
    rw [Fin.prod_univ_castSucc, parity, h]
    cases b (Fin.last n) <;> cases parity (Fin.init b) <;> simp

variable {α : Type*} [Fintype α]

-- The real mass of an XOR law: the average over its parity class of the real product masses.
private theorem toReal_xorLaw_apply (p₀ p₁ : PMF α) (n : ℕ) (c : Bool)
    (x : Fin (n + 1) → α) :
    (xorLaw p₀ p₁ n c x).toReal =
      ((2 : ℝ) ^ n)⁻¹ *
        ∑ b : ParitySelector (n + 1) c, ∏ i, (cond (b.val i) p₁ p₀ (x i)).toReal := by
  rw [xorLaw_apply, ENNReal.toReal_sum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_inv, ENNReal.toReal_pow]
    norm_num
  · intro b _
    exact ENNReal.mul_ne_top (by simp) (ENNReal.prod_ne_top fun i _ ↦ PMF.apply_ne_top _ _)

/-- **Mass difference of the two XOR laws.** Let $X$ be a finite set and let $p_0, p_1$ be
probability mass functions on $X$. For $n \in \mathbb{N}$ and $k = n + 1$, and for each parity
$c \in \{0, 1\}$ (that is, false or true), let $\mathrm{XOR}_k(p_0, p_1; c)$ be the law on $X^k$
of the XOR construction: a selector $b \in \{0, 1\}^k$ is drawn uniformly among those with
$b_1 \oplus \dots \oplus b_k = c$, and then each $x_i$ is drawn from $p_{b_i}$ independently. For
every $x \in X^k$ the two masses differ by

$$
\mathrm{XOR}_k(p_0, p_1; 0)(x) - \mathrm{XOR}_k(p_0, p_1; 1)(x) =
  2^{-n} \prod_{i=1}^{k} \bigl(p_0(x_i) - p_1(x_i)\bigr).
$$

Source: derived here. A. Sahai and S. Vadhan, *A Complete Problem for Statistical Zero
Knowledge*, J. ACM 50(2) (2003) 196–249, use a two-coordinate case in the proof of Proposition 3.6
(p. 211), where $Z_c$ draws its first coordinate from $X_a$ and its second from $Y_b$ for uniform
$a, b$ with $a \oplus b = c$: writing distributions as mass vectors, they compute
$\tfrac12 |Z_0 - Z_1|_1 = \tfrac14 |(X_0 - X_1) \otimes (Y_0 - Y_1)|_1$. -/
theorem toReal_xorLaw_false_sub_toReal_xorLaw_true (p₀ p₁ : PMF α) (n : ℕ)
    (x : Fin (n + 1) → α) :
    (xorLaw p₀ p₁ n false x).toReal - (xorLaw p₀ p₁ n true x).toReal =
      ((2 : ℝ) ^ n)⁻¹ * ∏ i, ((p₀ (x i)).toReal - (p₁ (x i)).toReal) := by
  classical
  have hcoord (i : Fin (n + 1)) : (p₀ (x i)).toReal - (p₁ (x i)).toReal =
      ∑ j : Bool, (if j then (-1 : ℝ) else 1) * (cond j p₁ p₀ (x i)).toReal := by
    simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, ↓reduceIte,
      Bool.false_eq_true]
    ring
  have hexp : ∏ i, ((p₀ (x i)).toReal - (p₁ (x i)).toReal) =
      ∑ b : Fin (n + 1) → Bool,
        (if parity b then (-1 : ℝ) else 1) * ∏ i, (cond (b i) p₁ p₀ (x i)).toReal := by
    rw [Finset.prod_congr rfl fun i _ ↦ hcoord i, Fintype.prod_sum]
    refine Fintype.sum_congr _ _ fun b ↦ ?_
    rw [Finset.prod_mul_distrib, prod_sign_eq]
  rw [hexp, ← Fintype.sum_fiberwise parity, Fintype.sum_bool, toReal_xorLaw_apply,
    toReal_xorLaw_apply]
  have htrue : ∑ b : {b : Fin (n + 1) → Bool // parity b = true},
      (if parity b.val then (-1 : ℝ) else 1) * ∏ i, (cond (b.val i) p₁ p₀ (x i)).toReal =
      -∑ b : ParitySelector (n + 1) true, ∏ i, (cond (b.val i) p₁ p₀ (x i)).toReal := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_congr _ _ fun b ↦ ?_
    rw [b.2]
    simp
  have hfalse : ∑ b : {b : Fin (n + 1) → Bool // parity b = false},
      (if parity b.val then (-1 : ℝ) else 1) * ∏ i, (cond (b.val i) p₁ p₀ (x i)).toReal =
      ∑ b : ParitySelector (n + 1) false, ∏ i, (cond (b.val i) p₁ p₀ (x i)).toReal := by
    refine Fintype.sum_congr _ _ fun b ↦ ?_
    rw [b.2]
    simp
  rw [htrue, hfalse]
  ring

/-- **Total variation distance between the two XOR laws.** Let $X$ be a finite set in which
every singleton is measurable, and let $p_0, p_1$ be probability mass functions on $X$. For
$n \in \mathbb{N}$ and $k = n + 1$, and for each parity $c \in \{0, 1\}$ (that is, false or true),
let $\mathrm{XOR}_k(p_0, p_1; c)$ be the law on $X^k$ of the XOR construction: a selector
$b \in \{0, 1\}^k$ is drawn uniformly among those with $b_1 \oplus \dots \oplus b_k = c$, and then
each $x_i$ is drawn from $p_{b_i}$ independently. With $X^k$ carrying the product σ-algebra, the
total variation distances of the induced probability measures satisfy

$$
\delta\bigl(\mathrm{XOR}_k(p_0, p_1; 0), \mathrm{XOR}_k(p_0, p_1; 1)\bigr) = \delta(p_0, p_1)^k,
$$

where $\delta(\mu, \nu) = \sup_B |\mu(B) - \nu(B)|$, the supremum over the measurable sets $B$.

Source: A. Sahai and S. Vadhan, *A Complete Problem for Statistical Zero Knowledge*, J. ACM
50(2) (2003) 196–249, Lemma 3.5 (the XOR Lemma, p. 210), which they derive from Proposition 3.6
(p. 211) and an induction argument. Their version is for distributions sampled by two circuits
$C_0$ and $C_1$, with circuits $D_0$ and $D_1$ for the two distributions of this construction
computed from $(C_0, C_1, 1^k)$ in polynomial time: $\|D_0 - D_1\| = \|C_0 - C_1\|^k$, where
for distributions $X$ and $Y$ on a discrete set $D$, $\|X - Y\|$ is the maximum over the subsets
$S$ of $D$ of $|\Pr[X \in S] - \Pr[Y \in S]|$ (Section 2.3, p. 204). -/
theorem totalVariationDist_xorLaw [MeasurableSpace α] [MeasurableSingletonClass α]
    (p₀ p₁ : PMF α) (n : ℕ) :
    totalVariationDist (xorLaw p₀ p₁ n false).toMeasure (xorLaw p₀ p₁ n true).toMeasure =
      totalVariationDist p₀.toMeasure p₁.toMeasure ^ (n + 1) := by
  rw [PermutationTupleKernel.totalVariationDist_toMeasure_eq_tvDist,
    PermutationTupleKernel.totalVariationDist_toMeasure_eq_tvDist,
    MarkovMixing.tvDist_eq_sum_abs_sub_div_two, MarkovMixing.tvDist_eq_sum_abs_sub_div_two]
  simp_rw [toReal_xorLaw_false_sub_toReal_xorLaw_true, abs_mul, Finset.abs_prod]
  have hpow := Fintype.sum_pow (fun a ↦ |(p₀ a).toReal - (p₁ a).toReal|) (n + 1)
  rw [← Finset.mul_sum, ← hpow, abs_of_pos (by positivity), div_pow, pow_succ]
  field_simp
  ring

end MathlibExt.Probability.XorConstruction
