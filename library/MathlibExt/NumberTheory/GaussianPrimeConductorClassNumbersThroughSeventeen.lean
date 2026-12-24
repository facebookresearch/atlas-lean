/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticOrderFormClasses
import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
import Mathlib.Tactic.NormNum

/-! # Class numbers of seven orders of prime conductor in the Gaussian field -/

namespace MetaMathlibExt
open NumberField Module
variable {K : Type*} [Field K] [NumberField K]

private theorem conductor_card (hK : finrank ℚ K = 2) (hD : discr K < 0) (p : ℕ) (hp : 0 < p) :
    Nat.card (ClassGroup (orderOfConductor K p)) = gaussClassNumber ((p:ℤ)^2 * discr K) := by
  obtain ⟨δ, hδ⟩ := exists_sq_eq_discr hK
  let σ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  let s : ℂ := Complex.I * (Real.sqrt |(discr K : ℝ)| : ℂ)
  have hs : s ^ 2 = (discr K : ℂ) := by
    have hr : (Real.sqrt |(discr K : ℝ)|) ^ 2 = -(discr K : ℝ) := by
      rw [Real.sq_sqrt (abs_nonneg _), abs_of_neg (by exact_mod_cast hD)]
    simp only [s, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hr, Complex.ofReal_neg,
      Complex.ofReal_intCast, neg_mul, one_mul, neg_neg]
  have hσ : σ δ ^ 2 = s ^ 2 := by rw [hs, ← map_pow, hδ, map_intCast]
  obtain ⟨γ, hγ, hpos⟩ : ∃ γ : K, γ ^ 2 = discr K ∧ σ γ = s := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hσ with h | h
    · exact ⟨δ, hδ, h⟩
    · exact ⟨-δ, by simpa using hδ, by simp [h]⟩
  exact natCard_classGroup_orderOfConductor_eq_gaussClassNumber hD σ hγ hpos
    (mem_integralClosure_iff_of_sq_eq_discr hK hγ) p hp

private abbrev rowOK (d a b : ℤ) :=
  let c := (b^2-d)/(4*a)
  decide (0<a ∧ discrim a b c<0 ∧ |b|≤a ∧ a≤c ∧ ((|b|=a ∨ a=c) → 0≤b)) &&
    decide (discrim a b c=d ∧ Int.gcd (Int.gcd a b : ℤ) c=1)

private def fast (d : ℤ) : ℕ := ∑ a ∈ Finset.Icc (1:ℤ) ((-d).toNat.sqrt : ℤ),
  ((Finset.Icc (-a) a).filter (fun b ↦ rowOK d a b)).card

private lemma count (d : ℤ) : gaussClassNumber d=fast d := by
  unfold gaussClassNumber reducedFormsOfDiscriminant fast
  rw [Finset.filter_filter,Finset.filter_biUnion]
  simp_rw [Finset.filter_image]
  rw [Finset.card_biUnion]; swap
  · intro a _ b _ ne; apply Finset.disjoint_left.mpr
    intro z h j; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨k,_,e⟩ := Finset.mem_image.mp j; exact ne (congrArg Prod.fst e).symm
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.card_image_of_injective _ (by intro b c e; exact congrArg (fun q ↦ q.2.1) e)]
  congr 1; ext b; simp only [Finset.mem_filter,rowOK,Bool.and_eq_true,decide_eq_true_eq]
  rw [BinaryQuadraticForm.IsGaussReduced]; tauto

set_option maxRecDepth 65536 in
/-- **Class numbers of Gaussian orders of prime conductor through seventeen.**
Let $K$ be a quadratic field containing an element $i$ with $i^2 = -1$. For the conductors
$p = 2, 3, 5, 7, 11, 13, 17$, the class group of invertible fractional ideals modulo principal
ones of the order $\mathbb Z + p\mathcal O_K = \mathbb Z[pi]$ has $1, 2, 2, 4, 6, 6, 8$
elements, respectively.

Source: K. Conrad, [*The conductor ideal of an order*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/conductor.pdf),
Example 5.4, pp. 16–17: $h(\mathbb Z[2i]) = 1$, and $h(\mathbb Z[pi]) = (p - (-1)^{(p-1)/2})/2$
for odd primes $p$. The table printed after that formula lists $3$ at $p = 11$ and at $p = 13$,
which disagrees with the formula; the values stated here are the formula's. The reduced-form
enumeration certificates are derived here. -/
public theorem gaussian_prime_conductor_class_numbers_through_seventeen (hK : finrank ℚ K = 2)
    {i : K} (hi : i ^ 2 = -1) :
    [2,3,5,7,11,13,17].map (fun p : ℕ ↦ Nat.card (ClassGroup (orderOfConductor K p))) =
      [1,2,2,4,6,6,8] := by
  have D : discr K= -4 := by
    have hs : Squarefree (-1:ℤ) := by simp
    simpa using discr_eq_of_sq_eq hK (m:= -1) (by simpa using hi) hs (by decide)
  have C (p : ℕ) (hp : 0<p) : Nat.card (ClassGroup (orderOfConductor K p)) =
      gaussClassNumber ((p:ℤ)^2*(-4)) := by rw [← D]; exact conductor_card hK (by omega) p hp
  let ps : List ℕ := [2,3,5,7,11,13,17]
  calc
    _ = ps.map (fun p : ℕ ↦ gaussClassNumber ((p:ℤ)^2*(-4))) := by
      apply List.map_congr_left; intro p hp; apply C; simp at hp; omega
    _ = _ := by simp only [count]; decide +kernel

end MetaMathlibExt
