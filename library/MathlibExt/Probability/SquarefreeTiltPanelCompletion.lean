/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Independent completion of tilted score panels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§2.2.3, Theorem 2.21, p. 22. Vadhan uses independent repetitions. The squarefree score test
separating pairwise information from realizable full independence is local.
-/

@[expose] public section

namespace MathlibExt.Probability.SquarefreeTiltPanelCompletion
open Polynomial Finset

/-- **Numerator selected by a binary panel pattern.**
For each readout write its success response as the reduced fraction $N_i/D_i$ in the
positive tilt parameter. Use $N_i$ for a one and $D_i-N_i$ for a zero, then multiply
the selected factors. This uses only the marginal responses, not any presumption that
the observed joint law factors.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§2.2.3, Theorem 2.21, p. 22. Vadhan discusses independent binary repetitions. This
score-polynomial bookkeeping for a tilted panel is local. -/
noncomputable def pick {I : Type*} [Fintype I] (N D : I → ℚ[X]) (b : I → Bool) : ℚ[X] :=
  ∏ i, if b i then N i else D i-N i

private theorem identity (P Q : ℚ[X]) (eq : ∀ t : ℚ,0<t → P.eval t=Q.eval t) : P=Q :=
  eq_of_infinite_eval_eq P Q ((Set.Ioi_infinite (0:ℚ)).mono (fun t ht ↦ eq t ht))

/-- **Pair audits determine the only possible independent completion over a squarefree score law.**
A finite panel of bits has rational score polynomials. Tilting by $t>0$ weights score $k$ by
$t^k$. The total $P$ is nonzero and squarefree. Each marginal success fraction $N_i/D_i$ is
reduced with nonzero denominator dividing $P$. Suppose each pair has a score numerator for
simultaneous success that, after tilting, agrees with the product of its two marginals at every
positive rational setting (cross-multiplied). Then the product of *all* marginal denominators
divides $P$. Writing $P=H\prod D_i$, there is exactly one candidate score polynomial for each
full pattern: $H$ times its selected numerator product. A fully independent completion by
nonnegative score masses exists precisely when all coefficients of these candidates are
nonnegative. The candidates already sum to $P$. The given panel need not itself have
mutually independent bits. The score-mass reading has in mind panels of at least three bits
and a total with nonnegative coefficients, but the theorem assumes neither.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§2.2.3, Theorem 2.21, p. 22. Vadhan uses independent samples in randomized algorithms. The
implication from pairwise tilt audits to this independent-completion test is local. -/
theorem complete {I : Type*} [Fintype I] [DecidableEq I] (P : ℚ[X]) (pn : P ≠ 0)
    (sf : Squarefree P) (N D : I → ℚ[X])
    (red : ∀ i, IsCoprime (D i) (N i)) (div : ∀ i, D i ∣ P)
    (audit : ∀ i j, i ≠ j → ∃ B : ℚ[X], ∀ t : ℚ, 0 < t →
      (P*N i*N j).eval t=(B*D i*D j).eval t) :
    ∃ H : ℚ[X], P=H*(∏ i,D i) ∧ (∑ b,H*pick N D b)=P ∧
      ((∃ Q : (I → Bool) → ℚ[X], (∀ b k,0≤(Q b).coeff k) ∧
        ∀ b (t : ℚ),0<t → (Q b*(∏ i,D i)).eval t=(P*pick N D b).eval t) ↔
        ∀ b k,0≤(H*pick N D b).coeff k) ∧
      ∀ (Q : (I → Bool) → ℚ[X]),
        (∀ b (t : ℚ),0<t → (Q b*(∏ i,D i)).eval t=(P*pick N D b).eval t) →
          ∀ b,Q b=H*pick N D b := by
  classical
  have nz (i) : D i≠0 := by intro z; have h := div i; rw [z,zero_dvd_iff] at h; exact pn h
  have cp {i j} (other : i≠j) : IsCoprime (D i) (D j) := by
    apply IsRelPrime.isCoprime; intro f fi fj
    have strip {i} (d : f ∣ D i) : IsCoprime f (N i) := by
      obtain ⟨z,eq⟩ := d; have h := red i; rw [eq] at h; exact h.of_mul_left_left
    have safe := (strip fi).mul_right (strip fj)
    obtain ⟨B,h⟩ := audit i j other; have eq := identity _ _ h
    have divides : f*f ∣ P*(N i*N j) := by
      rw [←mul_assoc,eq,mul_assoc]; exact dvd_mul_of_dvd_right (mul_dvd_mul fi fj) B
    exact sf f ((show IsCoprime (f*f) (N i*N j) by simpa only [pow_two] using safe.pow_left (m
        := 2)).dvd_of_dvd_mul_right divides)
  have joint := prod_dvd_of_coprime (t := (univ : Finset I)) (fun i _ j _ h ↦ cp h) (fun i _ ↦
      div i)
  obtain ⟨H,ph⟩ := joint; have total : P=H*∏ i,D i := by rw [ph,mul_comm]
  have norm : ∑ b : I → Bool,pick N D b=∏ i,D i := by
    dsimp [pick]
    rw [←Fintype.prod_sum (fun i (b : Bool) ↦ if b then N i else D i-N i)]
    simp only [Fintype.sum_bool,Bool.false_eq_true,
      ite_true,ite_false]; congr 1; funext i; ring
  have unique (Q : (I → Bool) → ℚ[X])
      (law : ∀ b (t : ℚ),0<t → (Q b*(∏ i,D i)).eval t=(P*pick N D b).eval t) (b) :
      Q b=H*pick N D b := by
    have eq := identity _ _ (law b); rw [total] at eq
    apply mul_right_cancel₀ (prod_ne_zero_iff.mpr (fun i _ ↦ nz i) : (∏ i,D i)≠0)
    linear_combination eq
  refine ⟨H,total,by rw [←mul_sum,norm,total],⟨?_,?_⟩,unique⟩
  · rintro ⟨Q,pos,law⟩ b k; rw [← unique Q law b]; exact pos b k
  · intro pos; refine ⟨_,pos,fun b t _ ↦ ?_⟩; rw [total]; congr 1; ring

end MathlibExt.Probability.SquarefreeTiltPanelCompletion
