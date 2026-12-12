/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.HardyWeinberg

/-!
# Joint maternal and fetal genotype law

At one biallelic autosomal locus, a mother with Hardy–Weinberg genotype proportions passes one
of her two alleles by fair segregation. The independently drawn paternal allele has the same
population allele frequencies. The ordered joint law retains which allele was transmitted by
the mother and which by the father.

## References

* G. H. Hardy, *Mendelian proportions in a mixed population*, Science 28 (1908), 49–50,
  for the genotype proportions under random mating.
-/

public section

open MathlibExt.Biology.PopulationGenetics.HardyWeinberg

namespace Domains.Biology.StatisticalGenetics.MaternalFetal

/-- **Joint maternal and fetal genotype law.** For a biallelic parental genotype law `G`, draw
an ordered maternal genotype at the Hardy–Weinberg proportions of `gamete G`. Draw a maternal
transmission from this genotype by fair segregation and a paternal allele independently from
`gamete G`. Return the maternal genotype and the ordered fetal genotype (transmitted maternal
allele first). -/
noncomputable def maternalFetalGenotypeLaw (G : PMF (Bool × Bool)) :
    PMF ((Bool × Bool) × (Bool × Bool)) :=
  (offspring G).bind fun m ↦ (transmit m).bind fun t ↦ (gamete G).map fun p ↦ (m, (t, p))

/-- **Mass of an ordered maternal and fetal genotype pair.** Under `maternalFetalGenotypeLaw G`,
the outcome `((a, b), (t, d))` has mass `gamete G a * gamete G b * transmit (a, b) t * gamete G d`.
The alleles are Boolean, and `t` is transmitted by the mother and `d` by the father. -/
theorem maternalFetalGenotypeLaw_apply (G : PMF (Bool × Bool)) (a b t d : Bool) :
    maternalFetalGenotypeLaw G ((a, b), (t, d)) =
      gamete G a * gamete G b * transmit (a, b) t * gamete G d := by
  cases a <;> cases b <;> cases t <;> cases d <;>
    simp [maternalFetalGenotypeLaw, PMF.bind_apply, PMF.map_apply, tsum_fintype,
      offspring_apply, mul_assoc]

end Domains.Biology.StatisticalGenetics.MaternalFetal
