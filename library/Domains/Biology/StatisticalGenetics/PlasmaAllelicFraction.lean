/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.Absolute
public import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Expected maternal-plasma allelic fraction under fetal inheritance states

`Domains.Biology.StatisticalGenetics.PlasmaAllelicFraction.MaternalInheritanceState` enumerates
the maternal inheritance states of the fetus, and
`Domains.Biology.StatisticalGenetics.PlasmaAllelicFraction.plasmaHomologOneFraction` is the
expected fraction of homolog-I alleles among plasma reads. The theorem
`Domains.Biology.StatisticalGenetics.PlasmaAllelicFraction.plasmaHomologOneFraction_eq` evaluates
it in each state.
-/

public section

namespace Domains.Biology.StatisticalGenetics.PlasmaAllelicFraction

open MathlibExt.Biology.CancerGenomics.Absolute (germlineAF)

/-- **Maternal inheritance state of the fetus.** At a locus at which the mother is heterozygous,
with her two alleles assigned by phasing to homolog I and homolog II, the maternal inheritance
state records which maternal homologs the fetus carries: $H_1$ and $H_2$ are the euploid states,
in which the fetus inherits one copy of homolog I, respectively of homolog II; $H_{11}$ and
$H_{22}$ are the single-parental-homolog states of a fetus trisomic through a maternal meiotic
error, in which it inherits two copies of one homolog; and $H_{12}$ is the both-parental-homologs
state, in which it inherits one copy of each. This enumeration of the five states as a type is
introduced here.

Source: as defined on the repository page
[Expected maternal-plasma allelic fraction under fetal inheritance states](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/statistical-genetics/family-based-and-pedigree-methods/lander-green-multipoint-pedigree-likelihood/phase-aware-fetal-aneuploidy-detection/expected-plasma-allelic-fraction-under-fetal-inheritance-states.md),
which credits [G. Genovese, C. J. Mello, P.-R. Loh, R. E. Handsaker, S. Kashin, C. W. Whelan,
L. A. Bayer-Zwirello and S. A. McCarroll, *Chromosomal phase improves aneuploidy detection in
non-invasive prenatal testing at low fetal DNA fractions* (Methods "NIPT
simulation")][genovese2022chromosomal] (not read; unverified). -/
inductive MaternalInheritanceState
  /-- The euploid state in which the fetus inherits homolog I. -/
  | homologOne
  /-- The euploid state in which the fetus inherits homolog II. -/
  | homologTwo
  /-- The trisomic state in which the fetus inherits two copies of homolog I. -/
  | twoHomologOne
  /-- The trisomic state in which the fetus inherits two copies of homolog II. -/
  | twoHomologTwo
  /-- The trisomic state in which the fetus inherits one copy of each homolog. -/
  | bothHomologs
  deriving DecidableEq, Repr

namespace MaternalInheritanceState

/-- **Fetal copies of the locus.** A euploid fetus carries $2$ copies of the locus, one inherited
from the mother and one from the father, and a fetus trisomic through a maternal meiotic error
carries $3$, two inherited from the mother and one from the father.

Source: as defined on the repository page
[Expected maternal-plasma allelic fraction under fetal inheritance states](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/statistical-genetics/family-based-and-pedigree-methods/lander-green-multipoint-pedigree-likelihood/phase-aware-fetal-aneuploidy-detection/expected-plasma-allelic-fraction-under-fetal-inheritance-states.md),
which credits [G. Genovese, C. J. Mello, P.-R. Loh, R. E. Handsaker, S. Kashin, C. W. Whelan,
L. A. Bayer-Zwirello and S. A. McCarroll, *Chromosomal phase improves aneuploidy detection in
non-invasive prenatal testing at low fetal DNA fractions* (Methods "NIPT
simulation")][genovese2022chromosomal] (not read; unverified). -/
def fetalCopies : MaternalInheritanceState → ℕ
  | homologOne | homologTwo => 2
  | twoHomologOne | twoHomologTwo | bothHomologs => 3

/-- **Maternally inherited fetal copies of homolog I.** The number of copies of the mother's
homolog I among the fetal copies inherited from the mother: one in the euploid state $H_1$, two in
the trisomic state $H_{11}$, one in the trisomic state $H_{12}$, and none in $H_2$ or $H_{22}$.

Source: as defined on the repository page
[Expected maternal-plasma allelic fraction under fetal inheritance states](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/statistical-genetics/family-based-and-pedigree-methods/lander-green-multipoint-pedigree-likelihood/phase-aware-fetal-aneuploidy-detection/expected-plasma-allelic-fraction-under-fetal-inheritance-states.md),
which credits [G. Genovese, C. J. Mello, P.-R. Loh, R. E. Handsaker, S. Kashin, C. W. Whelan,
L. A. Bayer-Zwirello and S. A. McCarroll, *Chromosomal phase improves aneuploidy detection in
non-invasive prenatal testing at low fetal DNA fractions* (Methods "NIPT
simulation")][genovese2022chromosomal] (not read; unverified). -/
def homologOneCopies : MaternalInheritanceState → ℕ
  | homologOne => 1
  | homologTwo => 0
  | twoHomologOne => 2
  | twoHomologTwo => 0
  | bothHomologs => 1

@[simp] public theorem fetalCopies_homologOne : homologOne.fetalCopies = 2 := by
  rw [fetalCopies]

@[simp] public theorem fetalCopies_homologTwo : homologTwo.fetalCopies = 2 := by
  rw [fetalCopies]

@[simp] public theorem fetalCopies_twoHomologOne : twoHomologOne.fetalCopies = 3 := by
  rw [fetalCopies]

@[simp] public theorem fetalCopies_twoHomologTwo : twoHomologTwo.fetalCopies = 3 := by
  rw [fetalCopies]

@[simp] public theorem fetalCopies_bothHomologs : bothHomologs.fetalCopies = 3 := by
  rw [fetalCopies]

@[simp] public theorem homologOneCopies_homologOne : homologOne.homologOneCopies = 1 := by
  rw [homologOneCopies]

@[simp] public theorem homologOneCopies_homologTwo : homologTwo.homologOneCopies = 0 := by
  rw [homologOneCopies]

@[simp] public theorem homologOneCopies_twoHomologOne : twoHomologOne.homologOneCopies = 2 := by
  rw [homologOneCopies]

@[simp] public theorem homologOneCopies_twoHomologTwo : twoHomologTwo.homologOneCopies = 0 := by
  rw [homologOneCopies]

@[simp] public theorem homologOneCopies_bothHomologs : bothHomologs.homologOneCopies = 1 := by
  rw [homologOneCopies]

end MaternalInheritanceState

/-- **Expected fraction of homolog-I alleles among plasma reads.** At a locus at which the mother
is heterozygous, maternal plasma contains cell-free DNA with fetal fraction $f$, which the page
takes in $[0, 1)$: each maternal allele copy contributes with weight proportional to $1 - f$ and
each fetal allele copy with weight proportional to $f$. Writing $n(t)$ for the fetal copies of the
locus in the maternal inheritance state $t$ ($2$ for a euploid state and $3$ for a trisomic one)
and $h(t)$ for its maternally inherited copies of homolog I ($1$ for $H_1$, $0$ for $H_2$, $2$ for
$H_{11}$, $0$ for $H_{22}$ and $1$ for $H_{12}$), the mother contributes one copy of homolog I out
of two, and the fetus $h(t)$ out of $n(t)$ together with its paternally inherited allele, which
contributes on average one half to homolog I because it matches either maternal allele with equal
probability. The expected fraction of homolog-I alleles among plasma reads is therefore

$$
\pi(t) = \frac{(1 - f) \cdot 1 + f \, (h(t) + \tfrac12)}{(1 - f) \cdot 2 + f \, n(t)},
$$

which is the expected allelic fraction of a germline variant present in $h(t) + \tfrac12$ copies
per fetus at a locus of fetal copy number $n(t)$, in a mixture of fetal fraction $f$ with diploid
maternal cells.

Source: as defined on the repository page
[Expected maternal-plasma allelic fraction under fetal inheritance states](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/statistical-genetics/family-based-and-pedigree-methods/lander-green-multipoint-pedigree-likelihood/phase-aware-fetal-aneuploidy-detection/expected-plasma-allelic-fraction-under-fetal-inheritance-states.md),
which credits [G. Genovese, C. J. Mello, P.-R. Loh, R. E. Handsaker, S. Kashin, C. W. Whelan,
L. A. Bayer-Zwirello and S. A. McCarroll, *Chromosomal phase improves aneuploidy detection in
non-invasive prenatal testing at low fetal DNA fractions* (Methods "NIPT
simulation")][genovese2022chromosomal] (not read; unverified). -/
noncomputable def plasmaHomologOneFraction (t : MaternalInheritanceState) (f : NNReal) : ℝ :=
  germlineAF f t.fetalCopies (t.homologOneCopies + 1 / 2)

public theorem plasmaHomologOneFraction_def (t : MaternalInheritanceState) (f : NNReal) :
    plasmaHomologOneFraction t f =
      ((1 - (f : ℝ)) * 1 + (f : ℝ) * ((t.homologOneCopies : ℝ) + 1 / 2)) /
        ((1 - (f : ℝ)) * 2 + (f : ℝ) * (t.fetalCopies : ℝ)) := by
  rw [plasmaHomologOneFraction, germlineAF, MathlibExt.Biology.CancerGenomics.Absolute.mixCopy]
  ring_nf

/-- **Expected maternal-plasma allelic fraction under fetal inheritance states.** Let the mother
be heterozygous at the locus, with her alleles assigned by phasing to homolog I and homolog II,
and let $f$ be the fetal fraction, which the page takes in $[0, 1)$. Then the expected fraction of
homolog-I alleles among plasma reads is $\tfrac12 + f/(2 + f)$ in the trisomic state $H_{11}$,
$\tfrac12 + f/4$ in the euploid state $H_1$, $\tfrac12$ in the trisomic state $H_{12}$,
$\tfrac12 - f/4$ in the euploid state $H_2$, and $\tfrac12 - f/(2 + f)$ in the trisomic state
$H_{22}$. A single-parental-homolog segment therefore shifts the fraction about twice as far as a
euploid one, the ratio of the two shifts being $4/(2 + f)$, and a both-parental-homologs segment
not at all. The identities do not require the page's bound $f < 1$ on the fetal fraction.

Source: as stated on the repository page
[Expected maternal-plasma allelic fraction under fetal inheritance states](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/statistical-genetics/family-based-and-pedigree-methods/lander-green-multipoint-pedigree-likelihood/phase-aware-fetal-aneuploidy-detection/expected-plasma-allelic-fraction-under-fetal-inheritance-states.md),
which credits [G. Genovese, C. J. Mello, P.-R. Loh, R. E. Handsaker, S. Kashin, C. W. Whelan,
L. A. Bayer-Zwirello and S. A. McCarroll, *Chromosomal phase improves aneuploidy detection in
non-invasive prenatal testing at low fetal DNA fractions* (Methods "NIPT
simulation")][genovese2022chromosomal] (not read; unverified). -/
public theorem plasmaHomologOneFraction_eq (f : NNReal) :
    plasmaHomologOneFraction .twoHomologOne f = 1 / 2 + (f : ℝ) / (2 + (f : ℝ)) ∧
      plasmaHomologOneFraction .homologOne f = 1 / 2 + (f : ℝ) / 4 ∧
      plasmaHomologOneFraction .bothHomologs f = 1 / 2 ∧
      plasmaHomologOneFraction .homologTwo f = 1 / 2 - (f : ℝ) / 4 ∧
      plasmaHomologOneFraction .twoHomologTwo f = 1 / 2 - (f : ℝ) / (2 + (f : ℝ)) := by
  have hf : (0 : ℝ) ≤ (f : ℝ) := f.coe_nonneg
  have h2f : (2 : ℝ) + (f : ℝ) ≠ 0 := by linarith
  have h2 : (1 - (f : ℝ)) * 2 + (f : ℝ) * 2 ≠ 0 := by
    have : (1 - (f : ℝ)) * 2 + (f : ℝ) * 2 = 2 := by ring
    rw [this]; norm_num
  have h3 : (1 - (f : ℝ)) * 2 + (f : ℝ) * 3 ≠ 0 := by
    have : (1 - (f : ℝ)) * 2 + (f : ℝ) * 3 = 2 + (f : ℝ) := by ring
    rw [this]; exact h2f
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [plasmaHomologOneFraction_def, MaternalInheritanceState.fetalCopies_homologOne,
      MaternalInheritanceState.fetalCopies_homologTwo,
      MaternalInheritanceState.fetalCopies_twoHomologOne,
      MaternalInheritanceState.fetalCopies_twoHomologTwo,
      MaternalInheritanceState.fetalCopies_bothHomologs,
      MaternalInheritanceState.homologOneCopies_homologOne,
      MaternalInheritanceState.homologOneCopies_homologTwo,
      MaternalInheritanceState.homologOneCopies_twoHomologOne,
      MaternalInheritanceState.homologOneCopies_twoHomologTwo,
      MaternalInheritanceState.homologOneCopies_bothHomologs, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_zero] <;>
    rw [div_eq_iff (by assumption)] <;> field_simp <;> ring

end Domains.Biology.StatisticalGenetics.PlasmaAllelicFraction
