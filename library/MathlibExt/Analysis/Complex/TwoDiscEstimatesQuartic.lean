/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.Rouche
public import MathlibExt.Analysis.Meromorphic.RiemannSphere
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Tactic.ComputeDegree

/-!
# Two zeros in the unit disc and an outer radius for a quartic

The quartic `X ^ 4 + 12 X ^ 3 + 24 X ^ 2 + 4 X + 6` has exactly two zeros in the open unit disc,
counted with multiplicity, and all four of its zeros have norm at most `46`.

The count in the disc compares the quartic with `X ^ 4 + 24 X ^ 2` on the unit circle through
`MathlibExt.Analysis.Complex.Rouche.rouche_closedBall`, which equates the divisor sums of the two
polynomial functions on the open disc. `Polynomial.finsum_divisor_eval_eq_card_roots_filter`
turns such a divisor sum into a number of roots, through `Polynomial.meromorphicOrderAt_eval`. The
comparison polynomial is `X ^ 2 (X ^ 2 + 24)`, whose only zero in the disc is the double zero at
the origin. The outer radius comes from the triangle inequality: at a point of norm greater than
`46` the leading term outweighs the other four. The source reaches the radius instead by applying
Rouché's theorem on the circles of radius `46 + ε`.

The count of zeros in the open unit disc is `discRootCount`, in
`library/WantedExt/Analysis/AMR22Problem4015Wanted.lean`. A module of `MathlibExt` does not import
`WantedExt`, so the statement writes that count out: the number of roots of norm less than `1`,
counted with multiplicity. `Complex.rouche_of_isBounded`, in
`library/MathlibExt/Analysis/Complex/RoucheCurve.lean`, is Rouché's theorem on bounded open sets,
counting zeros through `analyticOrderNatAt` rather than through divisors.
-/

@[expose] public section

open Polynomial Metric

namespace Polynomial

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- **The divisor of a polynomial counts its roots.** For a nonzero polynomial $p$ over a
nontrivially normed field and a set $U$ of the field, the divisor of the function
$z \mapsto p(z)$ on $U$ adds up to the number of roots of $p$ in $U$, counted with
multiplicity.

Source: derived here. -/
theorem finsum_divisor_eval_eq_card_roots_filter {p : 𝕜[X]} (hp : p ≠ 0) (U : Set 𝕜)
    [DecidablePred (· ∈ U)] :
    ∑ᶠ z, MeromorphicOn.divisor (fun w => p.eval w) U z = ((p.roots.filter (· ∈ U)).card : ℤ) := by
  classical
  have hm : MeromorphicOn (fun w => p.eval w) U :=
    fun z _ => (AnalyticOnNhd.eval_polynomial p z (Set.mem_univ z)).meromorphicAt
  have hdiv : ∀ z, MeromorphicOn.divisor (fun w => p.eval w) U z =
      if z ∈ U then (p.rootMultiplicity z : ℤ) else 0 := by
    intro z
    by_cases hz : z ∈ U
    · rw [MeromorphicOn.divisor_apply hm hz, Polynomial.meromorphicOrderAt_eval hp z]
      simp [hz]
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz]
      simp [hz]
  rw [finsum_congr hdiv, finsum_eq_sum_of_support_subset (s := p.roots.toFinset)]
  · have h1 : ∀ z ∈ p.roots.toFinset, (if z ∈ U then (p.rootMultiplicity z : ℤ) else 0) =
        (((p.roots.filter (· ∈ U)).count z : ℕ) : ℤ) := by
      intro z _
      rw [Multiset.count_filter, count_roots]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h1]
    have h2 : ∑ z ∈ p.roots.toFinset, ((p.roots.filter (· ∈ U)).count z : ℤ) =
        ∑ z ∈ (p.roots.filter (· ∈ U)).toFinset, ((p.roots.filter (· ∈ U)).count z : ℤ) := by
      symm
      apply Finset.sum_subset
      · intro z hz
        simp only [Multiset.mem_toFinset, Multiset.mem_filter] at hz ⊢
        exact hz.1
      · intro z _ hz
        simp only [Multiset.mem_toFinset] at hz
        simp [Multiset.count_eq_zero.mpr hz]
    rw [h2, ← Nat.cast_sum, Multiset.toFinset_sum_count_eq]
  · intro z hz
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Nat.cast_eq_zero, not_forall] at hz
    obtain ⟨_, hz⟩ := hz
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp]
    by_contra h
    exact hz (rootMultiplicity_eq_zero h)

end Polynomial

namespace MathlibExt.Analysis.Complex.TwoDiscEstimatesQuartic

/-- **Two zeros in the unit disc and an outer radius for a quartic.** The complex polynomial
$P(z) = z^4 + 12z^3 + 24z^2 + 4z + 6$ has exactly two zeros in the open unit disc $|z| < 1$,
counted with multiplicity. It has four zeros in all, counted with multiplicity, and each of them
satisfies $|z| \le 46$.

Source: [J. Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field* (§5.4,
Example 5.4.5, p. 141)][lebl2026gcca]. -/
theorem two_zeros_in_unit_disc_and_outer_radius :
    let P : ℂ[X] := X ^ 4 + C 12 * X ^ 3 + C 24 * X ^ 2 + C 4 * X + C 6
    (P.roots.filter (fun z : ℂ => ‖z‖ < 1)).card = 2 ∧ P.roots.card = 4 ∧
      ∀ z ∈ P.roots, ‖z‖ ≤ 46 := by
  classical
  intro P
  let Q : ℂ[X] := X ^ 4 + C 24 * X ^ 2
  let G : ℂ[X] := C 12 * X ^ 3 + C 4 * X + C 6
  have hPQG : ∀ z, P.eval z = Q.eval z + G.eval z := by
    intro z
    simp only [P, Q, G, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring
  have hP0 : P ≠ 0 := by
    intro h
    have := congrArg (eval 0) h
    simp [P] at this
  have hQ0 : Q ≠ 0 := by
    intro h
    have := congrArg (eval 1) h
    norm_num [Q] at this
  -- On the unit circle, `‖G‖ ≤ 22 < 23 ≤ ‖Q‖`.
  have hR := MathlibExt.Analysis.Complex.Rouche.rouche_closedBall (c := 0) (R := 1) one_pos
    (f := fun z => Q.eval z) (g := fun z => G.eval z)
    (fun z _ => AnalyticOnNhd.eval_polynomial Q z (Set.mem_univ z))
    (fun z _ => AnalyticOnNhd.eval_polynomial G z (Set.mem_univ z)) (by
      intro z hz
      have hz1 : ‖z‖ = 1 := by simpa using hz
      have hG : ‖G.eval z‖ ≤ 22 := by
        simp only [G, eval_add, eval_mul, eval_C, eval_pow, eval_X]
        calc ‖12 * z ^ 3 + 4 * z + 6‖ ≤ ‖12 * z ^ 3‖ + ‖4 * z‖ + ‖(6 : ℂ)‖ := norm_add₃_le
          _ = 22 := by
            simp only [norm_mul, norm_pow, hz1]
            norm_num
      have hQ : 23 ≤ ‖Q.eval z‖ := by
        simp only [Q, eval_add, eval_mul, eval_C, eval_pow, eval_X]
        have h1 : ‖(24 : ℂ) * z ^ 2‖ = 24 := by
          simp only [norm_mul, norm_pow, hz1]
          norm_num
        have h2 : ‖z ^ 4‖ = 1 := by simp [norm_pow, hz1]
        have h3 := norm_sub_norm_le ((24 : ℂ) * z ^ 2) (-(z ^ 4))
        rw [norm_neg, sub_neg_eq_add, add_comm] at h3
        linarith
      linarith)
  have hfun : (fun z => Q.eval z + G.eval z) = fun z => P.eval z :=
    funext fun z => (hPQG z).symm
  have hball : ∀ p : ℂ[X], p.roots.filter (· ∈ ball (0 : ℂ) 1) =
      p.roots.filter (fun z : ℂ => ‖z‖ < 1) :=
    fun p => Multiset.filter_congr fun z _ => mem_ball_zero_iff
  rw [hfun, finsum_divisor_eval_eq_card_roots_filter hQ0,
    finsum_divisor_eval_eq_card_roots_filter hP0, hball, hball] at hR
  -- `Q = X ^ 2 (X ^ 2 + 24)`: the double zero at `0` lies in the disc, and the zeros of
  -- `X ^ 2 + 24` do not.
  have hQcount : (Q.roots.filter (fun z : ℂ => ‖z‖ < 1)).card = 2 := by
    have hfac : Q = X ^ 2 * (X ^ 2 + C 24) := by
      simp only [Q]
      ring
    have h2ne : (X ^ 2 + C 24 : ℂ[X]) ≠ 0 := by
      intro h
      have := congrArg (eval 0) h
      simp at this
    have hfar : (X ^ 2 + C 24 : ℂ[X]).roots.filter (fun z : ℂ => ‖z‖ < 1) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro z hz hlt
      rw [mem_roots h2ne, IsRoot, eval_add, eval_pow, eval_X, eval_C] at hz
      have hz2 : z ^ 2 = -24 := by linear_combination hz
      have hn : ‖z‖ ^ 2 = 24 := by
        have := congrArg norm hz2
        rw [norm_pow, norm_neg] at this
        rw [this]
        norm_num
      nlinarith [norm_nonneg z]
    rw [hfac, roots_mul (hfac ▸ hQ0), roots_X_pow, Multiset.filter_add, hfar, add_zero,
      Multiset.filter_nsmul, Multiset.filter_singleton]
    simp
  refine ⟨?_, ?_, ?_⟩
  · have := hR.symm.trans (congrArg (fun n : ℕ => (n : ℤ)) hQcount)
    exact_mod_cast this
  · rw [IsAlgClosed.card_roots_eq_natDegree]
    simp only [P]
    compute_degree!
  · intro z hz
    rw [mem_roots hP0, IsRoot] at hz
    by_contra hlt
    push Not at hlt
    have hz1 : 1 ≤ ‖z‖ := by linarith
    simp only [P, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hz
    have hz4 : z ^ 4 = -(12 * z ^ 3 + 24 * z ^ 2 + 4 * z + 6) := by linear_combination hz
    have key : ‖z‖ ^ 4 ≤ 12 * ‖z‖ ^ 3 + 24 * ‖z‖ ^ 2 + 4 * ‖z‖ + 6 := by
      rw [← norm_pow, hz4, norm_neg]
      calc ‖12 * z ^ 3 + 24 * z ^ 2 + 4 * z + 6‖
          ≤ ‖12 * z ^ 3 + 24 * z ^ 2 + 4 * z‖ + ‖(6 : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖12 * z ^ 3‖ + ‖24 * z ^ 2‖ + ‖4 * z‖ + ‖(6 : ℂ)‖ := by
            gcongr
            exact norm_add₃_le
        _ = 12 * ‖z‖ ^ 3 + 24 * ‖z‖ ^ 2 + 4 * ‖z‖ + 6 := by
            simp only [norm_mul, norm_pow]
            norm_num
    have h2 : ‖z‖ ^ 2 ≤ ‖z‖ ^ 3 := pow_le_pow_right₀ hz1 (by norm_num)
    have h1 : ‖z‖ ≤ ‖z‖ ^ 3 := by
      calc ‖z‖ = ‖z‖ ^ 1 := (pow_one _).symm
        _ ≤ ‖z‖ ^ 3 := pow_le_pow_right₀ hz1 (by norm_num)
    have h0 : 1 ≤ ‖z‖ ^ 3 := one_le_pow₀ hz1
    have hpos : 0 < ‖z‖ ^ 3 := by positivity
    nlinarith [mul_pos hpos (sub_pos.mpr hlt)]

end MathlibExt.Analysis.Complex.TwoDiscEstimatesQuartic
