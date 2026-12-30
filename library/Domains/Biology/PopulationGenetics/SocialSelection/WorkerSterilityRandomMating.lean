/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.SocialSelection.WorkerSterility
public import Mathlib.Order.Interval.Set.ProjIcc

/-!
# Colony dynamics for a worker-sterility allele from random mating

The colony dynamics of `Domains.Biology.PopulationGenetics.SocialSelection.WorkerSterility`, with
the rate at which colonies are founded given by the mating of each gyne with `n` drones drawn at
random: the number of her mates that carry `a` is binomial.

## Main definitions

* `IsRandomMatingColonyDynamicsAt`: the model equation at a time, with binomial mating.

## Main results

* `isRandomMatingColonyDynamicsAt_iff`: this is the same model as `IsColonyDynamicsAt`, whose
  founding rate is `(n choose m) x_G y_A^(n-m) y_a^m`.

## References

* J. W. Olejarz, B. Allen, C. Veller and M. A. Nowak, *The evolution of non-reproductive workers
  in insect colonies with haplodiploid genetics*, eLife 4 (2015) e08918, Model section and
  Materials and methods, "Description of the model" (Eqs. (5)–(9)).
-/

@[expose] public section

open MeasureTheory
open MathlibExt.Probability.PoissonWeakConvergence (binomialProbMeasure)

namespace Domains.Biology.PopulationGenetics.WorkerSterility

/-- **Colony dynamics model for worker-sterility alleles.** A large haplodiploid population has the
wild-type allele $A$ and the sterility allele $a$ at one locus. Every virgin queen (gyne) mates with
$n \ge 1$ males drawn at random from the population. A colony is labelled by its queen's genotype
$G \in \{AA, Aa, aa\}$ and the number $m \in \{0, \dots, n\}$ of her mates carrying $a$, and
$X_{G,m}(t) \ge 0$ is the number of such colonies at time $t$. Let $x_G$ be the numbers of gynes and
$y_A, y_a$ the numbers of drones that the colonies produce at time $t$. The model holds at $t$ if
$$\dot X_{G,m} = x_G (y_A + y_a)^n\, \Pr[\mathrm{Bin}(n, q) = m] - \phi X_{G,m}, \qquad
q = \frac{y_a}{y_A + y_a}, \qquad
\phi = \frac{(x_{AA} + x_{Aa} + x_{aa})(y_A + y_a)^n}{c},$$
where $\phi$ is a density-dependent death rate and $c > 0$ a constant. The first term is
$\binom{n}{m} x_G y_A^{n-m} y_a^m$ (`isRandomMatingColonyDynamicsAt_iff`). If there are no drones,
it is $0$ for every $q$, and $q$ is read as $0$.

The allele $a$ acts in workers as a recessive allele, so that only $aa$ workers are
non-reproductive, or as a dominant allele, so that $Aa$ and $aa$ workers are (`D`). If $z$ is the
fraction of a colony's workers that are non-reproductive, the colony produces reproductives at rate
$r_z \ge 0$, and a fraction $p_z \in [0, 1]$ of its males are laid by the queen, the rest by
reproductive workers in proportion to their genotypes; $r_0 = 1$ and $p_1 = 1$. Females come from
one of the queen's two alleles and the allele of a random mate, males from one of the alleles of the
queen or of a worker (`gyneNumber`, `droneNumber`). The factors $g, k \in (0, 1]$ are the fraction
of a colony's females that are gynes and the fraction of its males that are able to mate.

Source: J. W. Olejarz, B. Allen, C. Veller and M. A. Nowak, *The evolution of non-reproductive
workers in insect colonies with haplodiploid genetics*, eLife 4 (2015), e08918, Model section and
Materials and methods ("Description of the model", Eqs. (5)–(9), (14)–(15); Figs. 1 and 2). -/
def IsRandomMatingColonyDynamicsAt (D : Dominance) (r p : ℝ → ℝ) (n : ℕ) [NeZero n] (c g k : ℝ)
    (X : ℝ → Colony n → ℝ) (t : ℝ) : Prop :=
  let x : Genotype → ℝ := g • gyneNumber D r n (X t)
  let y : Allele → ℝ := k • droneNumber D r p n (X t)
  let q : unitInterval := Set.projIcc 0 1 zero_le_one (y .a / (y .A + y .a))
  0 < c ∧ g ∈ Set.Ioc 0 1 ∧ k ∈ Set.Ioc 0 1 ∧
    r 0 = 1 ∧ p 1 = 1 ∧ (∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r z ∧ p z ∈ Set.Icc 0 1) ∧
    (∀ i, 0 ≤ X t i) ∧
    HasDerivAt X (fun i => x i.1 * (y .A + y .a) ^ n *
      (binomialProbMeasure n q : Measure ℝ).real {((i.2 : ℕ) : ℝ)} - deathRate n c x y * X t i) t

variable {n : ℕ} [NeZero n]

private theorem daughterFraction_nonneg (i : Colony n) (g : Genotype) :
    0 ≤ daughterFraction n i g :=
  ENNReal.toReal_nonneg

private theorem sterileFraction_mem_Icc (D : Dominance) (i : Colony n) :
    sterileFraction D n i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun g _ => daughterFraction_nonneg i g, ?_⟩
  calc sterileFraction D n i ≤ ∑ g, daughterFraction n i g :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun g _ _ => daughterFraction_nonneg i g
    _ = 1 := by
        have h := PMF.tsum_coe (daughterLaw n i)
        rw [tsum_fintype] at h
        simp only [daughterFraction]
        rw [← ENNReal.toReal_sum fun g _ => PMF.apply_ne_top _ _, h, ENNReal.toReal_one]

private theorem droneNumber_nonneg (D : Dominance) {r p : ℝ → ℝ}
    (hrp : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r z ∧ p z ∈ Set.Icc 0 1) {X : Colony n → ℝ}
    (hX : ∀ i, 0 ≤ X i) (s : Allele) : 0 ≤ droneNumber D r p n X s := by
  refine Finset.sum_nonneg fun i _ => ?_
  obtain ⟨hr, hp⟩ := hrp _ (sterileFraction_mem_Icc D i)
  have hw : 0 ≤ workerSonFraction D n i s :=
    div_nonneg (Finset.sum_nonneg fun g _ => mul_nonneg (daughterFraction_nonneg i g)
      ENNReal.toReal_nonneg) (Finset.sum_nonneg fun g _ => daughterFraction_nonneg i g)
  exact mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg hp.1 ENNReal.toReal_nonneg)
    (mul_nonneg (sub_nonneg.2 hp.2) hw)) hr) (hX i)

/-- **Random mating gives the binomial founding rates.** For $n \ge 1$ matings, either dominance and
all parameters, the model `IsRandomMatingColonyDynamicsAt`, in which each gyne mates with $n$ drones
drawn at random, holds at a time $t$ if and only if `IsColonyDynamicsAt` does, in which gynes of
genotype $G$ found colonies with $m$ mates carrying $a$ at the rate
$\binom{n}{m} x_G y_A^{n-m} y_a^m$. This includes the case $y_A + y_a = 0$ of no drones, where both
rates are $0$.

Source: derived here from `colonyField_eq_binomialProbMeasure`. -/
theorem isRandomMatingColonyDynamicsAt_iff {D : Dominance} {r p : ℝ → ℝ} {c g k : ℝ}
    {X : ℝ → Colony n → ℝ} {t : ℝ} :
    IsRandomMatingColonyDynamicsAt D r p n c g k X t ↔ IsColonyDynamicsAt D r p n c g k X t := by
  unfold IsRandomMatingColonyDynamicsAt IsColonyDynamicsAt
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hk =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hrp =>
    and_congr_right fun hX => ?_
  set x : Genotype → ℝ := g • gyneNumber D r n (X t)
  set y : Allele → ℝ := k • droneNumber D r p n (X t)
  have hy0 (s : Allele) : 0 ≤ y s := mul_nonneg hk.1.le (droneNumber_nonneg D hrp hX s)
  suffices h : (fun i : Colony n => x i.1 * (y .A + y .a) ^ n *
      (binomialProbMeasure n (Set.projIcc 0 1 zero_le_one (y .a / (y .A + y .a))) :
        Measure ℝ).real {((i.2 : ℕ) : ℝ)} - deathRate n c x y * X t i) =
      colonyField n c x y (X t) by rw [h]
  funext i
  rcases (add_nonneg (hy0 .A) (hy0 .a)).eq_or_lt with h0 | hpos
  · have hA : y .A = 0 := by linarith [hy0 .A, hy0 .a]
    have ha : y .a = 0 := by linarith [hy0 .A, hy0 .a]
    have hn : n ≠ 0 := NeZero.ne n
    have hm : (0 : ℝ) ^ (n - i.2) * 0 ^ (i.2 : ℕ) = 0 := by
      rw [← pow_add, Nat.sub_add_cancel (Fin.is_le i.2), zero_pow hn]
    rw [colonyField, hA, ha, add_zero, zero_pow hn, mul_assoc _ _ (0 ^ (i.2 : ℕ)), hm]
    ring
  · refine (colonyField_eq_binomialProbMeasure c x y (X t) i hpos _ ?_).symm
    rw [Set.projIcc_of_mem _ ⟨div_nonneg (hy0 .a) hpos.le,
      (div_le_one hpos).2 (le_add_of_nonneg_left (hy0 .A))⟩]

end Domains.Biology.PopulationGenetics.WorkerSterility
