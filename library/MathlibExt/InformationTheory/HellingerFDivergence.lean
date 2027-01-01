/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ConditionalFDivergence
public import MathlibExt.Probability.HellingerDistance
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# The squared Hellinger distance as an f-divergence

For distributions `P` and `Q` on a finite alphabet, with `P(a) = 0` wherever `Q(a) = 0`, the
squared Hellinger distance of their measures (`hellingerDist`, with the normalising constant
`½`) is the f-divergence `D_f(P ‖ Q) = ∑ₐ Q(a) f(P(a) / Q(a))` (`fDiv`) of the generator
`f(t) = ½ (√t - 1)²` (`hellingerDist_sq_eq_fDiv`).

Since `f` is convex on `[0, ∞)`, the finite f-divergence results then apply to the Hellinger
distance (`hellingerDist_map_le_and_sq_bind_le`):

* lumping along any map does not increase it, through `fDiv_map_le`;
* its square is jointly convex under mixtures with a common prior, through
  `InformationTheory.conditional_fDiv_mixture`.

## Implementation notes

The measure of a distribution on a finite alphabet is the counting measure with the distribution
as density, so `hellingerDist_withDensity` writes the squared distance as
`½ ∑ₐ (√P(a) - √Q(a))²`; each term equals `Q(a) f(P(a) / Q(a))` when `Q(a) > 0`, and both vanish
when `Q(a) = 0`.

## References

* I. Csiszár and P. C. Shields, *Information Theory and Statistics: A Tutorial*, Foundations and
  Trends in Communications and Information Theory 1(4) (2004), 417–528, Lemma 4.1 (lumping
  property) (not read; unverified), for the lumping inequality of f-divergences.
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of
  August 16, 2024, §7.2, Theorem 7.5(c), pp. 120–121 (not read; unverified), for the mixture
  inequality of f-divergences.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Probability.HellingerDistance

open MeasureTheory MathlibExt.InformationTheory.FDivergence Finset

variable {α : Type*}

-- The measure of a distribution has the distribution as density with respect to the counting
-- measure.
private theorem toMeasure_eq_count_withDensity [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : PMF α) : P.toMeasure = Measure.count.withDensity (fun a => P a) := by
  ext s hs
  rw [withDensity_apply _ hs, PMF.toMeasure_apply_eq_tsum, ← lintegral_indicator hs,
    lintegral_count]

-- The Hellinger generator `½ (√t - 1)²` is convex on `[0, ∞)`.
private theorem convexOn_hellingerGen :
    ConvexOn ℝ (Set.Ici 0) (fun t : ℝ => (√t - 1) ^ 2 / 2) := by
  have h : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ => (1 / 2 : ℝ) • id t + -√t + 1 / 2) :=
    (((convexOn_id (convex_Ici 0)).smul (by norm_num)).add
      Real.strictConcaveOn_sqrt.concaveOn.neg).add_const _
  refine h.congr fun t ht => ?_
  have h2 : √t ^ 2 = t := Real.sq_sqrt (Set.mem_Ici.mp ht)
  simp only [id, smul_eq_mul]
  nlinarith [h2]

/-- **The squared Hellinger distance is an f-divergence.** Let $P$ and $Q$ be probability
distributions on a finite set $A$, with $P(a) = 0$ whenever $Q(a) = 0$, and let $d_H$ be the
Hellinger distance of the corresponding measures, normalised so that
$d_H(P, Q)^2 = \frac12 \int (\sqrt{dP/d\zeta} - \sqrt{dQ/d\zeta})^2 \, d\zeta$ for a measure
$\zeta$ dominating both. Then
$$d_H(P, Q)^2 = \sum_{a \in A} Q(a)\, f\!\left(\frac{P(a)}{Q(a)}\right),
\qquad f(t) = \tfrac12 \left(\sqrt t - 1\right)^2,$$
the f-divergence of $P$ from $Q$ with generator $f$, where a term with $Q(a) = 0$ is $0$.

Source: derived here. -/
theorem hellingerDist_sq_eq_fDiv [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (P Q : PMF α) (hPQ : ∀ a, Q a = 0 → P a = 0) :
    hellingerDist P.toMeasure Q.toMeasure ^ 2 =
      fDiv (fun t => (√t - 1) ^ 2 / 2) (fun a => (P a).toReal) (fun a => (Q a).toReal) := by
  rw [toMeasure_eq_count_withDensity P, toMeasure_eq_count_withDensity Q,
    hellingerDist_withDensity (measurable_of_finite _) (measurable_of_finite _)
      (ae_of_all _ fun a => P.apply_ne_top a) (ae_of_all _ fun a => Q.apply_ne_top a),
    Real.sq_sqrt (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)),
    integral_count]
  unfold fDiv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hq : Q a = 0
  · simp [hq, hPQ a hq]
  · have hqpos : 0 < (Q a).toReal := ENNReal.toReal_pos hq (Q.apply_ne_top a)
    have hs : √(Q a).toReal ^ 2 = (Q a).toReal := Real.sq_sqrt hqpos.le
    have hspos : 0 < √(Q a).toReal := Real.sqrt_pos.mpr hqpos
    dsimp only
    rw [Real.sqrt_div' _ hqpos.le]
    field_simp
    rw [hs]
    ring

-- A distribution pushed along a map, as a lumping.
private theorem map_toReal_eq_lump [Fintype α] {β : Type*} [DecidableEq β] (P : PMF α)
    (g : α → β) (b : β) : ((P.map g) b).toReal = lump g (fun a => (P a).toReal) b := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun a _ => by
    split_ifs
    · exact P.apply_ne_top a
    · exact ENNReal.zero_ne_top]
  unfold lump
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : g a = b
  · simp [h]
  · simp [h, Ne.symm h]

-- A mixture of distributions, as a weighted sum.
private theorem bind_toReal {I : Type*} [Fintype I] (π : PMF I) (P : I → PMF α) (a : α) :
    ((π.bind P) a).toReal = ∑ i, (π i).toReal * (P i a).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun i _ =>
    ENNReal.mul_ne_top (π.apply_ne_top i) ((P i).apply_ne_top a)]
  exact Finset.sum_congr rfl fun i _ => ENNReal.toReal_mul

/-- **Lumping and mixtures do not increase the Hellinger distance.** Let $A$, $B$ and $I$ be
finite sets, and let $d_H$ be the Hellinger distance of the measures of distributions, normalised
so that $d_H(P, Q)^2 = \frac12 \int (\sqrt{dP/d\zeta} - \sqrt{dQ/d\zeta})^2 \, d\zeta$ for a
measure $\zeta$ dominating both.

1. For distributions $P$ and $Q$ on $A$ with $Q(a) > 0$ for every $a$, and every map
   $g : A \to B$, the image distributions satisfy $d_H(g_* P, g_* Q) \le d_H(P, Q)$, where
   $(g_* P)(b) = \sum_{a : g(a) = b} P(a)$.
2. For a distribution $\pi$ on $I$ and distributions $P_i$ and $Q_i$ on $A$ such that
   $P_i(a) = 0$ whenever $Q_i(a) = 0$ and $\pi(i) > 0$, the mixtures $\sum_i \pi(i) P_i$ and
   $\sum_i \pi(i) Q_i$ satisfy
   $d_H\bigl(\sum_i \pi(i) P_i, \sum_i \pi(i) Q_i\bigr)^2 \le \sum_i \pi(i)\, d_H(P_i, Q_i)^2$.

Source: derived here, except for the two inequalities for the f-divergence
$\sum_a Q(a) f(P(a)/Q(a))$ with $f(t) = \frac12 (\sqrt t - 1)^2$, which equals $d_H(P, Q)^2$: the
first is I. Csiszár and P. C. Shields, *Information Theory and Statistics: A Tutorial*,
Foundations and Trends in Communications and Information Theory 1(4) (2004), 417–528, Lemma 4.1
(lumping property) (not read; unverified), and the second is Y. Polyanskiy and Y. Wu,
*Information Theory: From Coding to Learning*, author edition of August 16, 2024, §7.2,
Theorem 7.5(c), pp. 120–121 (not read; unverified). -/
theorem hellingerDist_map_le_and_sq_bind_le [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {β I : Type*} [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] [Fintype I] :
    (∀ (P Q : PMF α), (∀ a, Q a ≠ 0) → ∀ g : α → β,
      hellingerDist (P.map g).toMeasure (Q.map g).toMeasure ≤
        hellingerDist P.toMeasure Q.toMeasure) ∧
    (∀ (π : PMF I) (P Q : I → PMF α), (∀ i, π i ≠ 0 → ∀ a, Q i a = 0 → P i a = 0) →
      hellingerDist (π.bind P).toMeasure (π.bind Q).toMeasure ^ 2 ≤
        ∑ i, (π i).toReal * hellingerDist (P i).toMeasure (Q i).toMeasure ^ 2) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  refine ⟨fun P Q hQ g => ?_, fun π P Q hs => ?_⟩
  · -- The image of `Q` vanishes only off the range of `g`, where the image of `P` vanishes too.
    have hmap : ∀ b, (Q.map g) b = 0 → (P.map g) b = 0 := by
      intro b hb
      rw [PMF.map_apply, tsum_eq_zero_iff] at hb ⊢
      intro a
      have := hb a
      split_ifs at this ⊢ with h
      · exact absurd this (hQ a)
      · rfl
    have h1 := hellingerDist_sq_eq_fDiv (P.map g) (Q.map g) hmap
    have h2 := hellingerDist_sq_eq_fDiv P Q fun a ha => absurd ha (hQ a)
    have hle := fDiv_map_le convexOn_hellingerGen (P := fun a => (P a).toReal)
      (Q := fun a => (Q a).toReal) (fun a => ENNReal.toReal_nonneg)
      (fun a => ENNReal.toReal_pos (hQ a) (Q.apply_ne_top a)) g
    have hlP : lump g (fun a => (P a).toReal) = fun b => ((P.map g) b).toReal :=
      funext fun b => (map_toReal_eq_lump P g b).symm
    have hlQ : lump g (fun a => (Q a).toReal) = fun b => ((Q.map g) b).toReal :=
      funext fun b => (map_toReal_eq_lump Q g b).symm
    rw [hlP, hlQ] at hle
    rw [← h1, ← h2] at hle
    exact (sq_le_sq₀ (hellingerDist_nonneg _ _) (hellingerDist_nonneg _ _)).mp hle
  · -- Both sides are f-divergences, and the mixture bound applies.
    have hbind : ∀ a, (π.bind Q) a = 0 → (π.bind P) a = 0 := by
      intro a ha
      rw [PMF.bind_apply, tsum_eq_zero_iff] at ha ⊢
      intro i
      rcases mul_eq_zero.mp (ha i) with h | h
      · rw [h, zero_mul]
      · by_cases hπ : π i = 0
        · rw [hπ, zero_mul]
        · rw [hs i hπ a h, mul_zero]
    have hmix := (InformationTheory.conditional_fDiv_mixture π P Q convexOn_hellingerGen hs).2
    simp only [← bind_toReal] at hmix
    rw [hellingerDist_sq_eq_fDiv _ _ hbind]
    refine hmix.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    by_cases hπ : π i = 0
    · simp [hπ]
    · rw [hellingerDist_sq_eq_fDiv _ _ (hs i hπ)]

end MathlibExt.Probability.HellingerDistance
