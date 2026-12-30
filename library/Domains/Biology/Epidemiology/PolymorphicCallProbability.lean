/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Allele frequency maximizing polymorphic calls

## Main results

* `isMaxOn_polymorphicCallProbability`: for a fixed number $C \ge 2$ of lineages, the probability
  $1 - (1 - p)^C - p^C$ that an error-free biallelic assay reports a polymorphic call is largest,
  over allele frequencies $p \in (0, 1)$, at $p = 1/2$.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.PolymorphicCallProbability

/-- **Probability of a polymorphic call.** For a sample of $C$ haploid lineages and a biallelic
assay with alternate-allele frequency $p$, the probability that the error-free assay reports a
polymorphic call is

$$\Pr(\mathrm{poly} \mid C) = 1 - (1 - p)^C - p^C.$$

The page obtains this closed form from a binomial count of the lineages carrying the alternate
allele; taking the closed form as the definition, for every natural number $C$ and real $p$, is
introduced here. The page takes $C \ge 1$ and $p \in (0, 1)$.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`epidemic-inference-and-testing/inference-from-surveillance-data/complexity-of-infection/`
`allele-frequency-maximizing-polymorphic-calls.md`, which credits [K. Galinsky, C. Valim,
A. Salmier, B. de Thoisy, L. Musset, E. Legrand, A. Faust, M. L. Baniecki, D. Ndiaye,
R. F. Daniels, D. L. Hartl, et al., *COIL: a methodology for evaluating malarial complexity of
infection using likelihood from single nucleotide polymorphism data* (Methods (binomial model of
alternate-allele counts and the three assay outcomes))][galinsky2015coil] (not read;
unverified). -/
def polymorphicCallProbability (C : ℕ) (p : ℝ) : ℝ := 1 - (1 - p) ^ C - p ^ C

/-- **Allele frequency maximizing polymorphic calls.** For a fixed number $C \ge 2$ of lineages, the
probability $\Pr(\mathrm{poly} \mid C) = 1 - (1 - p)^C - p^C$ that an error-free biallelic assay
reports a polymorphic call, viewed as a function of the alternate-allele frequency
$p \in (0, 1)$, is maximized at $p = 1/2$.

The hypothesis $C \ge 2$ is the page's; the proof does not need it, as the conclusion holds for
every natural number $C$ (for $C \le 1$ the function is constant).

It follows from the convexity of $x \mapsto x^C$ on $[0, \infty)$, Mathlib's `convexOn_pow`.

Source: Derived here from the repository page `graph/roadmap/Biology/epidemiology/`
`epidemic-inference-and-testing/inference-from-surveillance-data/complexity-of-infection/`
`allele-frequency-maximizing-polymorphic-calls.md`, which credits [K. Galinsky, C. Valim,
A. Salmier, B. de Thoisy, L. Musset, E. Legrand, A. Faust, M. L. Baniecki, D. Ndiaye,
R. F. Daniels, D. L. Hartl, et al., *COIL: a methodology for evaluating malarial complexity of
infection using likelihood from single nucleotide polymorphism data* (Methods (binomial model of
alternate-allele counts and the three assay outcomes); Results (Figure 1 and its discussion:
higher MAF increases separation of the polymorphic-call distributions))][galinsky2015coil] (not
read; unverified). -/
theorem isMaxOn_polymorphicCallProbability (C : ℕ) (_hC : 2 ≤ C) :
    IsMaxOn (polymorphicCallProbability C) (Set.Ioo 0 1) (1 / 2) := by
  -- Jensen's inequality for the convex function `x ↦ x ^ C` on `[0, ∞)` at `p` and `1 - p`, with
  -- weights `1 / 2`, gives `(1 / 2) ^ C ≤ (p ^ C + (1 - p) ^ C) / 2`.
  refine isMaxOn_iff.mpr fun p hp => ?_
  have h := (convexOn_pow C).2 (Set.mem_Ici.mpr hp.1.le)
    (Set.mem_Ici.mpr (sub_nonneg.mpr hp.2.le)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • (1 - p) = 1 / 2 := by
    simp only [smul_eq_mul]
    ring
  rw [hmid] at h
  simp only [smul_eq_mul] at h
  have h2 : (1 - 1 / 2 : ℝ) ^ C = (1 / 2) ^ C := by norm_num
  simp only [polymorphicCallProbability]
  linarith

end Domains.Biology.Epidemiology.PolymorphicCallProbability
