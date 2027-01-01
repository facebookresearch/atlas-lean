/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

private def chooseSymbol {A : Type*} (b : Bool) (u v : A) := if b then u else v
private noncomputable def coin (p : ℝ) (b c : Bool) := (if b=c then p else 1-p)/2
private lemma local_law {A : Type*} [Fintype A] [DecidableEq A] (π : A → ℝ) (mass : ∑ a, π a = 1)
    (p : ℝ) (x y : A) :
    (∑ z : (Bool × Bool) × A × A,coin p z.1.1 z.1.2 * (π z.2.1*π z.2.2) *
      (if chooseSymbol z.1.1 z.2.1 z.2.2=x then 1 else 0) *
      (if chooseSymbol z.1.2 z.2.1 z.2.2=y then 1 else 0)) =
        π x*((if x=y then p else 0)+(1-p)*π y) := by
  classical
  have kernel b c : (∑ u : A,∑ v : A,π u*π v*(if chooseSymbol b u v=x then 1 else 0)*
      (if chooseSymbol c u v=y then 1 else 0)) =
      if b=c then (if x=y then π x else 0) else π x*π y := by
    cases b <;> cases c <;> by_cases eq : x=y <;>
      simp [chooseSymbol,mul_ite, ← mul_sum, ← sum_mul,mass,eq,eq_comm]
    ring
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  have group (b c : Bool) (u v : A) : coin p b c*(π u*π v)*
      (if chooseSymbol b u v=x then 1 else 0)*(if chooseSymbol c u v=y then 1 else 0) =
        coin p b c*(π u*π v*(if chooseSymbol b u v=x then 1 else 0)*
          (if chooseSymbol c u v=y then 1 else 0)) := by ring
  simp_rw [group, ← mul_sum,kernel,Fintype.sum_bool]; by_cases eq : x=y <;> simp [coin,eq] <;> ring

/-- **Product retain-or-redraw law.** For $n$ coordinates, laws $\pi_i$ on a finite alphabet
and retention probabilities $p_i$, the mass of a pair of words $(x, y)$ is
$\prod_i \pi_i(x_i)\bigl([x_i = y_i]\,p_i + (1-p_i)\,\pi_i(y_i)\bigr)$: coordinates are
independent and $x_i$ has law $\pi_i$. To obtain $y_i$, copy $x_i$ with probability $p_i$
and otherwise draw independently from $\pi_i$, possibly drawing $x_i$ again. -/
noncomputable def noisyPairLaw {A : Type*} [DecidableEq A] {n : ℕ} (π : Fin n → A → ℝ)
    (p : Fin n → ℝ) (x y : Fin n → A) : ℝ :=
  ∏ i, π i (x i) * ((if x i = y i then p i else 0) + (1 - p i) * π i (y i))

/-- **The retain-or-redraw law is a probability law.** If each $\pi_i$ is a probability law on
a finite alphabet and each $p_i \in [0,1]$, then every mass of `noisyPairLaw` is nonnegative and
the masses of all pairs of words sum to one. -/
theorem noisyPairLaw_nonneg_and_sum {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ}
    (π : Fin n → A → ℝ) (non : ∀ i a, 0 ≤ π i a) (mass : ∀ i, ∑ a, π i a = 1)
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) :
    (∀ x y, 0 ≤ noisyPairLaw π p x y) ∧ ∑ x, ∑ y, noisyPairLaw π p x y = 1 := by
  classical
  refine ⟨fun x y => prod_nonneg (fun i _ => mul_nonneg (non i _) (add_nonneg
      (by split <;> linarith [(hp i).1]) (mul_nonneg (sub_nonneg.mpr (hp i).2) (non i _)))),?_⟩
  let f (i : Fin n) (z : A × A) :=
    π i z.1 * ((if z.1 = z.2 then p i else 0) + (1 - p i) * π i z.2)
  have local_mass i : ∑ z : A × A, f i z = 1 := by
    rw [Fintype.sum_prod_type]
    have row a : ∑ b, f i (a, b) = π i a := by
      simp only [f, ← mul_sum, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, mass i,
        mul_one]
      ring
    simp only [row, mass i]
  rw [← Fintype.sum_prod_type',
    ← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => A) (fun _ => A)).sum_comp]
  change ∑ z : Fin n → A × A, ∏ i, f i (z i) = 1
  rw [← Fintype.prod_sum f]; simp [local_mass]

/-- **Two sampled symbols per coordinate realize a product noise test, atom by atom.**
At each of $n$ positions sample two independent candidates with law $\pi_i$ on a finite
alphabet (each $\pi_i$ nonnegative with total mass one), with the candidate pairs independent
across positions. Independently across positions and of the candidates, choose two fair
selector bits that agree with probability $p_i\in[0,1]$, and let each bit select one of the two
symbols. Then for every pair of words $(x, y)$, the probability that the two selected words
are $x$ and $y$ equals the mass `noisyPairLaw π p x y` (nonnegative) of the product law that
retains coordinate $i$ with probability $p_i$ and otherwise redraws it from $\pi_i$. In terms
of the selectors' sign correlation $r_i = 2p_i - 1$, the retention probability is
$(1+r_i)/2$; for instance, with one fair binary coordinate and $r = 0$, the two outputs agree
with probability $3/4$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May
2021 arXiv edition, Definition 8.26, p. 214, and Exercise 8.34(a–b), p. 241. The definition
gives the retain-or-redraw coupling and the exercise asks about a common alphabet law, one
correlation and threshold restrictions. The coordinate-dependent laws and retention
probabilities, parameterized by selector agreement rather than sign correlation, are proved
here. -/
theorem product_noise_selector {A : Type*} [Fintype A] [DecidableEq A] (n : ℕ)
    (π : Fin n → A → ℝ) (non : ∀ i a, 0 ≤ π i a) (mass : ∀ i, ∑ a, π i a = 1)
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) :
    ∀ x y : Fin n → A, 0 ≤ noisyPairLaw π p x y ∧
      (∑ z : Fin n → (Bool × Bool) × A × A, ∏ i,
        ((if (z i).1.1=(z i).1.2 then p i else 1-p i)/2)*
        (π i (z i).2.1*π i (z i).2.2)*
        (if (if (z i).1.1 then (z i).2.1 else (z i).2.2)=x i then 1 else 0)*
        (if (if (z i).1.2 then (z i).2.1 else (z i).2.2)=y i then 1 else 0)) =
          noisyPairLaw π p x y := by
  classical
  intro x y
  refine ⟨(noisyPairLaw_nonneg_and_sum π non mass p hp).1 x y,?_⟩
  let K (i : Fin n) (z : (Bool × Bool) × A × A) := coin (p i) z.1.1 z.1.2*(π i z.2.1*π i z.2.2)*
    (if chooseSymbol z.1.1 z.2.1 z.2.2=x i then 1 else 0)*
    (if chooseSymbol z.1.2 z.2.1 z.2.2=y i then 1 else 0)
  change (∑ z : Fin n → (Bool × Bool) × A × A,∏ i,K i (z i))=_
  rw [← Fintype.prod_sum K]; apply prod_congr rfl; intro i _; exact local_law (π i) (mass i) ..

/-- **Selected additive scores are affine in the selector signs.** For fixed candidate words
$u, v$ of length $n$ over any alphabet, single-coordinate real scores $w_i$ and an offset $t$,
there are a real $t'$ and reals $a_i$ such that for every selector word $b$, the score
$t + \sum_i w_i(c_i)$ equals $t' + \sum_i a_i s_i$, where $c_i$ is $u_i$ and $s_i = 1$ if $b_i$
is true, and $c_i$ is $v_i$ and $s_i = -1$ otherwise. Thresholding such a score is therefore a
linear threshold rule on the selector signs. -/
theorem selector_affine_score {A : Type*} {n : ℕ} (u v : Fin n → A) (w : Fin n → A → ℝ)
    (t : ℝ) : ∃ t' : ℝ, ∃ a : Fin n → ℝ, ∀ b : Fin n → Bool,
      t+(∑ i,w i (if b i then u i else v i))=t'+∑ i,a i*(if b i then 1 else -1) := by
  refine ⟨t+∑ i,(w i (u i)+w i (v i))/2,fun i => (w i (u i)-w i (v i))/2,?_⟩
  intro b; rw [add_assoc, ← sum_add_distrib]; congr 1; apply sum_congr rfl; intro i _
  cases h : b i <;> simp <;> ring

end MathlibExt.Complexity
