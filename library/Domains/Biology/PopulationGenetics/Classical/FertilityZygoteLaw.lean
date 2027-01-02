/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.LambdaFlemingViot
public import Domains.Biology.PopulationGenetics.HardyWeinberg
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Positivity

/-!
# The fertility-weighted zygote law

At one autosomal locus with two alleles, a mating pair is formed at random and its fertility may
depend on both parental genotypes. `zygoteLaw` is the genotype distribution of the zygotes: the
fertility-weighted mixture of the Mendelian offspring laws of the crosses.
-/

@[expose] public section

open scoped NNReal
open Domains.Biology.PopulationGenetics.Coalescent.LambdaFlemingViot (freqSimplex)
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg (transmit)

namespace Domains.Biology.PopulationGenetics.FertilitySelection

/-- **The fertility-weighted zygote law** at one autosomal locus with alleles $A$ and $a$. The
genotypes $AA$, $Aa$, $aa$ are numbered $0, 1, 2$. Let $u$ and $v$ be the genotype distributions of
adult males and females, and let a mating of a male of genotype $i$ with a female of genotype $j$
have probability $u_i v_j$ and fertility $f_{ij} \ge 0$. Suppose that the mean fertility
$\bar f(u, v) = \sum_{i, j} u_i v_j f_{ij}$ is positive. Then the genotype distribution of the
zygotes is

$$z_g = \frac{1}{\bar f(u, v)} \sum_{i, j} u_i v_j f_{ij} M(g \mid i, j).$$

Here $M(\cdot \mid i, j)$ is the law of the unordered genotype formed by one gamete of each parent,
drawn independently, where a parent transmits each of its two alleles with probability $1/2$. The
law is not defined when the mean fertility is $0$.

Source: K. E. Holsinger, M. W. Feldman and L. Altenberg, *Selection for increased mutation rates
with fertility differences between matings*, Genetics 112 (1986), 909–922, Appendix, steps 1–3
(mating weights and normalization), where both sexes have the same genotype frequencies. -/
noncomputable def zygoteLaw (u v : freqSimplex 3) (f : Fin 3 → Fin 3 → ℝ≥0)
    (hf : 0 < ∑ i, ∑ j, u.1 i * v.1 j * f i j) : freqSimplex 3 :=
  ⟨fun g => (∑ i, ∑ j, u.1 i * v.1 j * f i j * (cross i j g).toReal) /
      ∑ i, ∑ j, u.1 i * v.1 j * f i j, by
    refine ⟨fun g => div_nonneg
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_) hf.le, ?_⟩
    · have hu := u.2.1 i
      have hv := v.2.1 j
      positivity
    · have hsum : ∀ i j, ∑ g, (cross i j g).toReal = 1 := fun i j => by
        have h := (cross i j).tsum_coe
        rw [tsum_fintype] at h
        rw [← ENNReal.toReal_sum fun g _ => PMF.apply_ne_top _ g, h, ENNReal.toReal_one]
      rw [← Finset.sum_div, div_eq_one_iff_eq hf.ne', Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hsum, mul_one]⟩
where
  /-- The two alleles of each genotype, with `true` for `A`, in one of the two possible orders. -/
  alleles : Fin 3 → Bool × Bool := ![(true, true), (true, false), (false, false)]
  /-- The unordered genotype of an ordered pair of alleles. -/
  genotype : Bool × Bool → Fin 3
    | (true, true) => 0
    | (false, false) => 2
    | _ => 1
  /-- The law `M(· | i, j)` of the offspring genotype of a male `i` and a female `j`. -/
  cross (i j : Fin 3) : PMF (Fin 3) :=
    ((transmit (alleles j)).bind fun a => (transmit (alleles i)).map (Prod.mk a)).map genotype

end Domains.Biology.PopulationGenetics.FertilitySelection
