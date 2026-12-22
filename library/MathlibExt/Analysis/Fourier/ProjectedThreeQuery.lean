/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Fourier expansion and completeness of the projected noisy three-query test

The third query copies coordinates along a map, multiplies by the first query, and adds
independent sign noise. Even multiplicities of a copied coordinate cancel. We expand the
finite noise kernel directly, so the same test and transform compute over rational weights.
For matching coordinate tables, the only relevant noise bit is the one at the selected source
coordinate. Marginalizing the independent flip mask gives exact completeness.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, joint author draft
of 8 January 2007, §19.4, test (1), its completeness calculation and Lemma 19.16, pp. 394–395,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the local Fourier calculation,
not a hardness reduction, parallel repetition theorem, or decoding theorem.
-/

public section

namespace BooleanAnalysis.ProjectedTest

open Finset
open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private def sign (K : Type*) [Ring K] (b : Bool) : K := if b then 1 else -1
private def chi (K : Type*) [Field K] (S : Finset I) (x : I → Bool) := ∏ i ∈ S, sign K (x i)

/-- **Odd-fiber image of a Fourier support.**
A target coordinate belongs to the projected support if it has an odd number of selected
preimages. An ordinary set image is not sufficient when the coordinate map identifies indices.

Source: Arora and Barak, 8 January 2007 draft, definition preceding Lemma 19.16, p. 394,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the source's parity image. -/
@[expose] def parityImage (h : I → J) (S : Finset I) : Finset J :=
  univ.filter fun j ↦ Odd (S.filter (fun i ↦ h i = j)).card

omit [Fintype I] [DecidableEq I] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem copy_char (h : I → J) (S : Finset I) (y : J → Bool) :
    (∏ i ∈ S, sign K (y (h i))) = chi K (parityImage h S) y := by
  unfold chi parityImage
  rw [Finset.prod_filter, ← prod_fiberwise' S h (fun j ↦ sign K (y j))]
  apply prod_congr rfl; intro j _; simp only [prod_const]
  cases b : y j <;> simp [sign, neg_one_pow_eq_ite, ← Nat.not_even_iff_odd]

/-- **Normalized Walsh coefficient of a sign table.**
With true denoting the positive sign, average the table times the product of its input signs on
$S$ under uniform inputs. The coefficient can be evaluated exactly over the rationals.

Source: Arora and Barak, 8 January 2007 draft, §19.3.1, pp. 388–389 and Lemma 19.16, p. 394,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the uniform normalization used
for the projected test; the field parameter permits both rational and real values. -/
def coefficient (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f : (I → Bool) → Bool) (S : Finset I) : K := 𝔼 x, sign K (f x) * chi K S x

/-- **The coefficient as an average of signs.** $\hat f(S)$ is the uniform average over inputs
$x$ of $\pm 1$, the sign of $f(x)$, times the product over $i \in S$ of the signs of $x_i$, where
true counts as $1$ and false as $-1$. -/
theorem coefficient_eq_expect_ite (f : (I → Bool) → Bool) (S : Finset I) :
    coefficient K f S =
      𝔼 x, (if f x then (1 : K) else -1) * ∏ i ∈ S, (if x i then (1 : K) else -1) := by
  simp only [coefficient, chi, sign]

/-- **Check three sign replies.**
Read $f(u),g(y),f(v)$ and accept if the first two signs multiply to the third. The distribution
of the third query $v$ is specified by the noise kernel, not by this predicate.

Source: Arora and Barak, 8 January 2007 draft, §19.4, test (1), p. 394,
<https://theory.cs.princeton.edu/complexity/book.pdf>. -/
@[expose] def passes (f : (I → Bool) → Bool) (g : (J → Bool) → Bool)
    (u : I → Bool) (y : J → Bool) (v : I → Bool) := (f u == g y) == f v

private def weight (r : K) (h : I → J) (u : I → Bool) (y : J → Bool) (v : I → Bool) :=
  ∏ i, (1 + r * sign K (u i) * sign K (y (h i)) * sign K (v i))

/-- **Acceptance probability with independent noise on the copied query.**
Choose $u,y$ independently and uniformly. In each coordinate, $v_i$ equals the sign product
$u_i y_{h(i)}$ with probability $1-\rho$, and its negative with probability $\rho$.
Conditional on $u,y$, the coordinates of $v$ are independent. For $0\le\rho\le1$ the formula
is an actual probability; its polynomial extension is defined at other field elements too.

Source: Arora and Barak, 8 January 2007 draft, §19.4, test (1), p. 394,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Averaging the product kernel against
uniform $v$ samples the stated flip law without introducing an extra noise variable. -/
def acceptance (ρ : K) (h : I → J) (f : (I → Bool) → Bool) (g : (J → Bool) → Bool) : K :=
  𝔼 y, 𝔼 u, 𝔼 v, weight (1-2*ρ) h u y v * (if passes f g u y v then 1 else 0)

/-- **Sampling independent flips gives the kernel acceptance mass.**
Start at the coordinatewise product of the first point and the copied second point. For a flip
mask $z$, give each true coordinate weight $\rho$ and each false coordinate weight $1-\rho$,
then multiply the weights. Summing over these masks agrees with integrating over the third
address. This is a probability law for $0\le\rho\le1$, including both deterministic endpoints.

Source: Arora and Barak, 8 January 2007 draft, §19.4, test (1), p. 394,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This relates the source's independent
noise signs to the finite kernel used in the Fourier calculation. -/
theorem acceptance_eq_flips (ρ : K) (h : I → J) (f : (I → Bool) → Bool) (g : (J → Bool) → Bool) :
    acceptance ρ h f g = 𝔼 y, 𝔼 u, ∑ z : I → Bool,
      (∏ i, if z i then ρ else 1 - ρ) *
        (if passes f g u y (fun i ↦ (u i == y (h i)) != z i) then 1 else 0) := by
  unfold acceptance; apply expect_congr rfl; intro y _; apply expect_congr rfl; intro u _
  let base (i : I) := u i == y (h i)
  let sw (z : I → Bool) (i : I) := base i != z i
  have inv (z) : sw (sw z) = z := by
    funext i; dsimp [sw]; cases base i <;> cases z i <;> rfl
  let e : (I → Bool) ≃ (I → Bool) := ⟨sw, sw, inv, inv⟩
  let t := fun v ↦ weight (1 - 2 * ρ) h u y v * (if passes f g u y v then 1 else 0)
  have he := e.sum_comp t
  rw [Fintype.expect_eq_sum_div_card]; change (∑ v, t v) / _ = _
  rw [← he, Finset.sum_div]; apply sum_congr rfl; intro z _
  have full : (Fintype.card (I → Bool) : K) = ∏ _ : I, (2 : K) := by simp
  change (weight (1 - 2 * ρ) h u y (e z) * _) / _ = _
  rw [full, mul_div_right_comm]; congr 1
  unfold weight; rw [← prod_div_distrib]; apply prod_congr rfl; intro i _
  change (1 + (1 - 2 * ρ) * sign K (u i) * sign K (y (h i)) *
    sign K ((u i == y (h i)) != z i)) / 2 = _
  cases u i <;> cases y (h i) <;> cases z i <;> simp [sign] <;> ring

omit [Fintype J] [DecidableEq J] in
private theorem weight_mean (r : K) (h : I → J) (u : I → Bool) (y : J → Bool) :
    (𝔼 v, weight r h u y v) = 1 := by
  let b (i : I) (z : Bool) := 1 + r * sign K (u i) * sign K (y (h i)) * sign K z
  have hb (i) : (∑ z, b i z) = 2 := by rw [Fintype.sum_bool]; simp [b, sign]; ring
  rw [Fintype.expect_eq_sum_div_card]
  change (∑ v : I → Bool, ∏ i, b i (v i)) / (Fintype.card (I → Bool) : K) = 1
  rw [← Fintype.prod_sum b]; simp only [hb]; simp

omit [DecidableEq I] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem expand (r : K) (h : I → J) (u : I → Bool) (y : J → Bool) (v : I → Bool) :
    weight r h u y v = ∑ S : Finset I,
      r ^ S.card * chi K S u * chi K (parityImage h S) y * chi K S v := by
  unfold weight; rw [prod_one_add, powerset_univ]; apply sum_congr rfl; intro S _
  simp only [prod_mul_distrib, prod_const]; rw [copy_char h S y]; rfl

omit [Fintype J] [DecidableEq J] in
private theorem signed (r : K) (h : I → J) (f : (I → Bool) → Bool) (g : (J → Bool) → Bool)
    (u : I → Bool) (y : J → Bool) :
    2 * (𝔼 v, weight r h u y v * (if passes f g u y v then 1 else 0)) - 1 =
      𝔼 v, weight r h u y v * (sign K (f u) * sign K (g y) * sign K (f v)) := by
  nth_rw 2 [← weight_mean r h u y]
  rw [mul_expect, ← expect_sub_distrib]; apply expect_congr rfl; intro v _
  unfold passes; cases f u <;> cases g y <;> cases f v <;> simp [sign] <;> ring

/-- **Exact bias of the projected three-query test.**
Twice the acceptance probability minus one equals a sum over supports $S$. Each term is the
squared coefficient of $f$ at $S$ times the coefficient of $g$ at the odd-fiber image of $S$,
weighted by $(1-2\rho)^{|S|}$. For arbitrary sign tables the sum includes the empty support.

Source: Arora and Barak, 8 January 2007 draft, Lemma 19.16 and its proof, pp. 394–395,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The equality occurs in the proof before
using folding to remove the zero mode. Different cube widths are allowed here. -/
theorem bias_eq (ρ : K) (h : I → J) (f : (I → Bool) → Bool) (g : (J → Bool) → Bool) :
    2 * acceptance ρ h f g - 1 = ∑ S : Finset I,
      (1 - 2 * ρ)^S.card * (coefficient K f S)^2 * coefficient K g (parityImage h S) := by
  let r := 1 - 2 * ρ
  let F (S : Finset I) (x : I → Bool) := sign K (f x) * chi K S x
  let G (S : Finset I) (y : J → Bool) := sign K (g y) * chi K (parityImage h S) y
  have avg (y : J → Bool) (u : I → Bool) :
      𝔼 v, weight r h u y v * (sign K (f u) * sign K (g y) * sign K (f v)) =
      ∑ S, r^S.card * F S u * G S y * coefficient K f S := by
    simp_rw [expand, sum_mul, expect_sum_comm]; apply sum_congr rfl; intro S _
    rw [coefficient, mul_expect]; apply expect_congr rfl; intro v _; dsimp [F,G]; ring
  have first : 2 * acceptance ρ h f g - 1 = 𝔼 y, 𝔼 u, ∑ S, r^S.card * F S u * G S y *
      coefficient K f S := by
    unfold acceptance
    simp_rw [← avg, ← signed, expect_sub_distrib, ← mul_expect, Fintype.expect_const]; rfl
  rw [first]; simp_rw [expect_sum_comm]; apply sum_congr rfl; intro S _
  have factor (y : J → Bool) :
      (𝔼 u, r^S.card * F S u * G S y * coefficient K f S) =
      (r^S.card * coefficient K f S ^ 2) * G S y := by
    have hp := mul_expect univ (F S) (r^S.card * G S y * coefficient K f S)
    calc
      _ = 𝔼 u, (r^S.card * G S y * coefficient K f S) * F S u := by
        apply expect_congr rfl; intro u _; ring
      _ = _ := by rw [← hp]; change _ * coefficient K f S = _; ring
  simp_rw [factor, ← mul_expect]; rfl

private theorem zero_mean (f : (I → Bool) → Bool) (fold : ∀ x, f (fun i ↦ !(x i)) = !(f x)) :
    coefficient K f ∅ = 0 := by
  let e : (I → Bool) ≃ (I → Bool) := ⟨fun x i ↦ !(x i), fun x i ↦ !(x i),
    fun x ↦ by funext i; simp, fun x ↦ by funext i; simp⟩
  have hc (x) : sign K (f (e x)) = -sign K (f x) := by
    change sign K (f (fun i ↦ !(x i))) = _; rw [fold]; cases f x <;> simp [sign]
  have ht := Fintype.expect_equiv e (fun x ↦ -sign K (f x)) (fun x ↦ sign K (f x))
    (fun x ↦ (hc x).symm)
  rw [expect_neg_distrib] at ht; simp only [coefficient, chi, prod_empty, mul_one]; linarith

/-- **High acceptance of folded tables forces nonempty projected Fourier correlation.**
If the test accepts with probability at least $1/2+\delta$ and $f(-u)=-f(u)$, the nonempty
support sum is at least $2\delta$. Folding just $f$ is enough. The bias $\delta$ may be negative;
$0\le\rho\le1$ is needed for interpreting acceptance as probability, not for the algebra.

Source: Arora and Barak, 8 January 2007 draft, Lemma 19.16, pp. 394–395,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source assumes bifolded tables; the
vanishing constant coefficient of the first table suffices to remove the empty term. -/
theorem folded_bound (ρ δ : K) (h : I → J) (f : (I → Bool) → Bool) (g : (J → Bool) → Bool)
    (fold : ∀ x, f (fun i ↦ !(x i)) = !(f x)) (rate : 1 / 2 + δ ≤ acceptance ρ h f g) :
    2 * δ ≤ ∑ S ∈ (univ : Finset (Finset I)).erase ∅,
      (1 - 2 * ρ)^S.card * (coefficient K f S)^2 * coefficient K g (parityImage h S) := by
  have he := bias_eq ρ h f g
  rw [← sum_erase_add _ _ (mem_univ (∅ : Finset I)), zero_mean f fold] at he
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero] at he
  linarith

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
/-- **Matching long codes pass exactly when their selected coordinate is not flipped.**
Take $f(u)=u_b$ and $g(y)=y_{h(b)}$. Encode positive signs by `true`, but encode a physical
flip by `true` in the mask $z$. For every pair of query inputs, the predicate returns the
negation of $z_b$. The map $h$ need not be injective, and flips at other coordinates do not
enter the decision even if they have the same image as $b$.

Source: S. Arora and B. Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 web draft, §19.4, test (1) and the completeness calculation, p. 394. The
source cancels the three answers to obtain the selected noise sign. The mask here records a
flip rather than a positive sign. -/
theorem passes_long_codes (h : I → J) (b : I) (u : I → Bool) (y : J → Bool) (z : I → Bool) :
    passes (fun x ↦ x b) (fun x ↦ x (h b)) u y (fun i ↦ (u i == y (h i)) != z i) = !(z b) := by
  change ((u b == y (h b)) == ((u b == y (h b)) != z b)) = !(z b)
  cases u b <;> cases y (h b) <;> cases z b <;> rfl

/-- **Exact acceptance of matching dictator long codes under product noise.**
For a selected coordinate $b$ of the first table, use the coordinate $h(b)$ of the second.
Uniform query inputs and independent flips of rate $0\le\rho\le1$ give acceptance $1-\rho$.
Summing out every flip except $b$ proves the equality even for a many-to-one projection.
The finite-sum identity extends algebraically to every $\rho$ in the ordered field.

Source: S. Arora and B. Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 web draft, Definition 19.10, p. 391, identifies a long code with its coordinate
table. Section 19.4, completeness of test (1), p. 394, gives the probability for matching
labels. Here the product-law marginal is proved from a finite sum and the two coordinate types
may have different sizes. -/
theorem long_code_completeness (ρ : K) (h : I → J) (b : I) :
    acceptance ρ h (fun x ↦ x b) (fun x ↦ x (h b)) = 1 - ρ := by
  let mass (t : Bool) : K := if t then ρ else 1 - ρ
  let keep (t : Bool) : K := if t then 0 else 1
  let localMass (i : I) (t : Bool) := mass t * (if i = b then keep t else 1)
  have marginal : (∑ z : I → Bool, (∏ i, mass (z i)) * keep (z b)) = 1 - ρ := by
    calc _ = ∑ z : I → Bool, ∏ i, localMass i (z i) := by
               apply sum_congr rfl; intro z _
               simp only [localMass, prod_mul_distrib, Fintype.prod_ite_eq']
         _ = ∏ i, ∑ t : Bool, localMass i t := (Fintype.prod_sum _).symm
         _ = ∏ i : I, (if i = b then 1 - ρ else 1) := by
               apply prod_congr rfl; intro i _
               by_cases hi : i = b <;> simp [localMass, mass, keep, hi]
         _ = 1 - ρ := Fintype.prod_ite_eq' b (fun _ ↦ 1 - ρ)
  rw [acceptance_eq_flips]
  simp_rw [passes_long_codes]
  have hk (t : Bool) : (if !t then (1 : K) else 0) = keep t := by cases t <;> rfl
  simp_rw [hk]
  change (𝔼 _y : J → Bool, 𝔼 _u : I → Bool, ∑ z : I → Bool, (∏ i, mass (z i)) * keep (z b)) = _
  simp only [marginal, Fintype.expect_const]

/-- **Fourier expansion and completeness of the projected three-bit test.**
Let $I,J$ be finite sets, $h:I\to J$ any map and $\rho$ an element of a linearly ordered
field. For sign tables $A$ on the $J$-cube and $B$ on the $I$-cube, acceptance equals
$1/2+(1/2)\sum_{S\subseteq I}(1-2\rho)^{|S|}\widehat B(S)^2\widehat A(h_2(S))$,
where $h_2(S)$ contains the coordinates with an odd number of preimages in $S$. For every
$b\in I$, taking $B(u)=u_b$ and $A(y)=y_{h(b)}$ gives exactly $1-\rho$. For $0\le\rho\le1$,
acceptance is a probability and $\rho$ is the independent flip probability. The algebraic
identities require neither folding nor that range restriction.

Source: S. Arora and B. Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 web draft, §19.4, test (1), its completeness analysis, and the calculation in
the proof of Lemma 19.16, pp. 394–395. The formula includes the empty support, which vanishes
for folded tables; `acceptance` takes the twice-queried table as its first table argument. -/
theorem fourier_expansion_and_completeness (ρ : K) (h : I → J) :
    (∀ (A : (J → Bool) → Bool) (B : (I → Bool) → Bool),
      acceptance ρ h B A = 1 / 2 + (1 / 2) * ∑ S : Finset I,
        (1 - 2 * ρ) ^ S.card * (coefficient K B S) ^ 2 * coefficient K A (parityImage h S)) ∧
    (∀ b : I, acceptance ρ h (fun x ↦ x b) (fun x ↦ x (h b)) = 1 - ρ) := by
  refine ⟨fun A B ↦ ?_, long_code_completeness ρ h⟩
  linarith [bias_eq ρ h B A]

end BooleanAnalysis.ProjectedTest
