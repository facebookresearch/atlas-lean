/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import MathlibExt.Probability.FiniteStatisticalDistance
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Walsh coefficients for overlapping binary parity extraction

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.5, p. 170. Vadhan proves an asymptotic error guarantee for parities of
disjoint blocks. Here the rows may overlap and their output bits may be dependent; the joint
character and collision formulas are derived separately.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.InformationTheory.OverlappingParityExtraction

open Finset Real
open MathlibExt.Probability.MarkovMixing (tvDist tvDist_eq_sum_abs_sub_div_two)

variable {n m : ℕ}

/-- **Binary words.** A word of length $n$ is indexed by its positions and takes its values
in the two-element field, so sums implement parity; length zero is allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.5, p. 170, takes binary sources and outputs. -/
abbrev Word (n : ℕ) := Fin n → ZMod 2

/-- **Signed binary character.** The character indexed by $u$ has sign $+1$ on even dot
product with $y$, and $-1$ otherwise. In particular the zero character is constantly one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.5, p. 170, uses block parity. The simultaneous character tests on all output
coordinates are used here for the overlapping case. -/
def chi (u y : Word m) : ℝ := if ∑ j, u j * y j = 0 then 1 else -1

/-- **Parity map with arbitrary row supports.** Output one field dot product for each row.
There is no disjointness or rank assumption on the binary matrix.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.5, p. 170, uses disjoint blocks. This map extends that particular construction to
arbitrary binary row selections. -/
def parity (A : Fin m → Word n) (x : Word n) : Word m := fun j ↦ ∑ i, A j i * x i

/-- **Input support selected by an output mask.** Sum the selected rows over the binary field
and retain the nonzero coordinates. An input appearing an even number of times cancels.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.5, p. 170, analyzes disjoint parities. This transposed support tracks cancellations
for their generalization to overlapping parities. -/
def support (A : Fin m → Word n) (u : Word m) : Finset (Fin n) :=
  univ.filter fun i ↦ ∑ j, u j * A j i ≠ 0

/-- **Joint output atom under independent bits.** Sum over the entire fiber of the specified
output, using Bernoulli input masses with probability $p_i$ of one. The probabilistic
interpretation requires $0\le p_i\le1$; the algebraic identities hold without this restriction.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.5, p. 170, assumes independent bits of bounded bias. Here their pushforward is
computed for a general finite matrix, not just for individual bits. -/
noncomputable def output (A : Fin m → Word n) (p : Fin n → ℝ) (y : Word m) : ℝ :=
  ∑ x : Word n, if parity A x = y then ∏ i, (if x i = 0 then 1-p i else p i) else 0

private def sign (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

private lemma bit (a : ZMod 2) : a = 0 ∨ a = 1 := by decide +revert

private lemma sign_add (a b : ZMod 2) : sign (a+b) = sign a * sign b := by
  rcases bit a with rfl|rfl <;> rcases bit b with rfl|rfl <;> norm_num [sign]; decide

private lemma chi_prod (u y : Word m) : chi u y = ∏ i, sign (u i * y i) := by
  suffices h : ∀ s : Finset (Fin m), sign (∑ j ∈ s, u j * y j) = ∏ i ∈ s, sign (u i * y i) from h _
  intro s; induction s using Finset.induction_on with
  | empty => simp [sign]
  | insert i s hi ih => simp [hi, sign_add, ih]

private lemma sum_bits (f : ZMod 2 → ℝ) : ∑ b, f b = f 0 + f 1 := Fin.sum_univ_two f

/-- **Walsh transform of the actual output law.** For any binary output mask, the expected
signed character is the product of $1-2p_i$ over its transposed support. The empty support
gives one, even for a nonzero output mask in the left kernel.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.5, p. 170, takes the parity of each block. The exact signed formula here is derived
for every output mask and independent nonidentical inputs. -/
theorem walsh (A : Fin m → Word n) (p : Fin n → ℝ) (u : Word m) :
    (∑ y, output A p y * chi u y) = ∏ i ∈ support A u, (1-2*p i) := by
  let v i := ∑ j, u j * A j i
  have dual (x : Word n) : chi u (parity A x) = chi v x := by
    have h : (∑ j, u j * parity A x j) = ∑ i, v i * x i := by
      simp only [parity, v, sum_mul, mul_sum, mul_assoc]; rw [sum_comm]
    simp only [chi, h]
  unfold output; simp_rw [sum_mul]; rw [sum_comm]
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  simp_rw [dual, chi_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b ↦ (if b = 0 then 1-p i else p i) * sign (v i * b))]
  have h i : (∑ b, (if b = 0 then 1-p i else p i) * sign (v i * b)) =
      (if v i ≠ 0 then 1-2*p i else 1) := by
    rw [sum_bits]; rcases bit (v i) with h|h <;> norm_num [sign,h]; ring
  simp only [h, ← prod_filter]; rfl

private lemma orthogonal (y z : Word m) :
    (∑ u, chi u y * chi u z) = if y = z then (2 : ℝ)^m else 0 := by
  simp_rw [chi_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j b ↦ sign (b * y j) * sign (b * z j))]
  have h j : (∑ b, sign (b * y j) * sign (b * z j)) = if y j = z j then 2 else 0 := by
    rw [sum_bits]; rcases bit (y j) with hy|hy <;> rcases bit (z j) with hz|hz <;>
      norm_num [sign, hy, hz]
  simp_rw [h]; split_ifs with eq
  · subst z; simp
  · obtain ⟨i,hi⟩ := (show ∃ i, y i ≠ z i by simpa [funext_iff] using eq)
    exact prod_eq_zero (mem_univ i) (by simp [hi])

private def coeff (q : Word m → ℝ) (u : Word m) := ∑ y, q y * chi u y

private lemma inv (q : Word m → ℝ) (y : Word m) :
    ∑ u, coeff q u * chi u y = (2:ℝ)^m * q y := by
  simp only [coeff, sum_mul, mul_assoc]; rw [sum_comm]
  simp_rw [← mul_sum, orthogonal]; simp [mul_ite, sum_ite_eq', mul_comm]

private lemma parseval (q : Word m → ℝ) :
    ∑ u, (coeff q u)^2 = (2:ℝ)^m * ∑ y, q y ^ 2 := by
  calc
    _ = ∑ u, ∑ y, q y * (coeff q u * chi u y) := sum_congr rfl fun u _ ↦ by
      rw [sq, ← show coeff q u * coeff q u = ∑ y, q y * (coeff q u * chi u y) from by
        conv_lhs => rhs; unfold coeff
        rw [mul_sum]; exact sum_congr rfl fun y _ ↦ by ring]
    _ = _ := by rw [sum_comm]; simp_rw [← mul_sum, inv]; rw [mul_sum]
                exact sum_congr rfl fun y _ ↦ by ring

/-- **Output law by Walsh inversion.** The probability of each output is a signed sum of
transposed-support products divided by $2^m$, including the constant mask. Thus joint atoms
are determined even when the output bits are not independent.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.5, p. 170, gives a disjoint-block extractor. This inversion formula for arbitrary
overlapping rows is derived here. -/
theorem atom (A : Fin m → Word n) (p : Fin n → ℝ) (y : Word m) :
    output A p y = (∑ u, (∏ i ∈ support A u, (1-2*p i)) * chi u y) / 2^m := by
  have h := inv (output A p) y; simp_rw [coeff, walsh] at h
  apply (eq_div_iff (by positivity)).mpr; simpa only [mul_comm (output A p y)] using h.symm

/-- **Nonconstant Walsh energy.** Sum the squared character means over all nonzero output
masks. Each input bias enters once per selected input, after cancellation in the transpose.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.5, p. 170, bounds the error of disjoint parity blocks. The general nonconstant
energy expression is defined for the present matrix analysis. -/
noncomputable def spectrum (A : Fin m → Word n) (p : Fin n → ℝ) : ℝ :=
  ∑ u ∈ univ.erase 0, ∏ i ∈ support A u, (1-2*p i)^2

/-- **Exact collision excess and joint statistical distance.** For independent input bits
with success probabilities in $[0,1]$, the output masses are normalized and nonnegative. The
collision probability exceeds its uniform baseline by exactly the nonconstant Walsh energy
divided by $2^m$. Joint total variation is at most half the square root of that energy.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.5, p. 170, addresses disjoint blocks. The collision identity and the joint TV bound
for overlapping rows are established here by Parseval. -/
theorem joint (A : Fin m → Word n) (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    let q := output A p
    (∀ y, 0 ≤ q y) ∧ (∑ y, q y) = 1 ∧
      (∑ y, q y ^ 2) - ((2 : ℝ)^m)⁻¹ = spectrum A p / 2^m ∧
      tvDist q (fun _ ↦ ((2 : ℝ)^m)⁻¹) ≤ √(spectrum A p) / 2 := by
  classical
  intro q
  have h0 : coeff q 0 = 1 := by simp [coeff, q, walsh, support]
  have hn : ∑ y, q y = 1 := by simpa [coeff, chi] using h0
  have hsum : spectrum A p + 1 = (2 : ℝ)^m * ∑ y, q y ^ 2 := by
    have he := sum_erase_add univ (fun u : Word m ↦ (coeff q u)^2) (mem_univ 0)
    rw [h0, one_pow, parseval] at he
    simpa only [coeff, q, walsh, prod_pow, spectrum] using he
  have hpow : (0 : ℝ) < 2^m := by positivity
  have hN : Fintype.card (Word m) = 2^m := by simp [Word]
  refine ⟨fun y ↦ sum_nonneg (fun x _ ↦ ?_), hn, ?_, ?_⟩
  · split_ifs; exacts [prod_nonneg fun i _ ↦ by split_ifs <;> linarith [(hp i).1,(hp i).2], le_rfl]
  · rw [eq_div_iff hpow.ne']; field_simp; nlinarith
  · let U := ((2 : ℝ)^m)⁻¹
    have hc : (∑ y, (q y - U)^2) = (∑ y, q y ^ 2) - U := by
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hn, sum_const,
        card_univ, hN, Nat.cast_pow, Nat.cast_ofNat, nsmul_eq_mul]; dsimp [U]; field_simp; ring
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Word m)) (fun _ ↦ (1 : ℝ))
      (fun y ↦ |q y - U|)
    simp only [one_mul, one_pow, sum_const, card_univ, hN, Nat.cast_pow, Nat.cast_ofNat,
      nsmul_eq_mul, mul_one, sq_abs, hc, mul_sub] at h
    have hs : 0 ≤ spectrum A p := sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ sq_nonneg _
    rw [tvDist_eq_sum_abs_sub_div_two]; change _ ≤ √(spectrum A p) / 2
    dsimp only [U] at h; nlinarith [Real.sq_sqrt hs, Real.sqrt_nonneg (spectrum A p),
      mul_inv_cancel₀ hpow.ne']

/-- **Weight enumerator and distance criterion.** If every input bias has magnitude at most
$\rho\le1$, count the nonzero output masks by the Hamming weight of their row sum. The energy
is bounded by the resulting enumerator at $\rho^2$. A lower bound $d$ on every such weight
therefore gives TV at most $\tfrac12\sqrt{(2^m-1)(\rho^2)^d}$. For $d>0$ this assumption
excludes a rank defect: zero-weight nonzero masks may not be dropped from the enumerator.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.5, p. 170, gives a disjoint-block construction. This weight-enumerator sufficient
condition concerns any supplied binary matrix, not a construction of a code meeting specific
parameters. -/
theorem enumerator (A : Fin m → Word n) (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ i, |1 - 2 * p i| ≤ ρ) {d : ℕ}
    (hd : ∀ u : Word m, u ≠ 0 → d ≤ (support A u).card) :
    let masks := univ.erase (0 : Word m)
    let sumW := ∑ w ∈ range (n+1),
      ((masks.filter fun u ↦ (support A u).card = w).card : ℝ) * (ρ^2)^w
    spectrum A p ≤ sumW ∧ sumW ≤ ((2 : ℝ)^m-1) * (ρ^2)^d ∧
      tvDist (output A p) (fun _ ↦ ((2 : ℝ)^m)⁻¹) ≤ √(((2 : ℝ)^m-1) * (ρ^2)^d) / 2 := by
  classical
  intro masks sumW
  have he : sumW = ∑ u ∈ masks, (ρ^2)^(support A u).card := by
    have h := sum_fiberwise_of_maps_to' (s := masks) (t := range (n+1))
      (g := fun u ↦ (support A u).card) (fun u _ ↦ mem_range.mpr (by
        have hc := card_le_univ (support A u); simp only [Fintype.card_fin] at hc; omega))
      (fun w ↦ (ρ^2)^w)
    simpa [sumW] using h
  have h1 : spectrum A p ≤ sumW := by
    rw [he]; apply sum_le_sum; intro u _; rw [← prod_const]
    apply prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) (fun i _ ↦ ?_)
    simpa using pow_le_pow_left₀ (abs_nonneg (1-2*p i)) (hb i) 2
  have h2 : sumW ≤ ((2 : ℝ)^m-1) * (ρ^2)^d := by
    rw [he]; calc
      _ ≤ ∑ _u ∈ masks, (ρ^2)^d := sum_le_sum fun u hu ↦ pow_le_pow_of_le_one
        (sq_nonneg _) (by nlinarith [mul_nonneg hρ.1 (sub_nonneg.mpr hρ.2)])
        (hd u (ne_of_mem_erase hu))
      _ = _ := by simp [masks, card_erase_of_mem, Nat.cast_sub (Nat.one_le_pow m 2 (by decide))]
  exact ⟨h1,h2,(joint A p hp).2.2.2.trans (by gcongr; exact h1.trans h2)⟩

end MathlibExt.InformationTheory.OverlappingParityExtraction
