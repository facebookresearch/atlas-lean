/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A Moran model of a homing drive with resistance alleles

C. Noble, B. Adlam, G. M. Church, K. M. Esvelt and M. A. Nowak study a well-mixed population
of `N` diploid individuals at one locus with three allele classes — wild type `W`, homing
drive `D` and drive-resistant `R` — hence six unordered genotypes with reproductive rates
`f α > 0`. One step of the chain draws two parents without replacement with probability
proportional to their rates, forms an offspring from their gametes, and removes one uniformly
chosen individual, so the population size is constant.

The transmission probabilities are those of the page: a `WD` heterozygote transmits `D` with
probability `(1 + P)/2` and `R` with probability `(1 - P)/2`, where `P` is the homing
parameter; every other heterozygote transmits each of its two alleles with probability `1/2`,
and a homozygote transmits its allele.

This module states that symbolic mathematics only: the genotypes, the transmission and
offspring probabilities, the state of the chain and its one-step law.

## Main definitions

* `Allele`, `Genotype`, `Genotype.alleles`: the three allele classes and the six genotypes,
  as finite index types, with their allele pairs.
* `gamete P α A`: the probability that genotype `α` transmits allele `A`.
* `offspring P α β γ`: the probability that parents `α`, `β` produce genotype `γ`.
* `Counts`, `succCount`, `parentProb`, `stepProb`, `transitionMatrix`, `fixedStates`: the
  genotype counts of the population (a finite type), the counts after a birth and a death,
  the parental sampling probability, the probability of a birth–death pair, the transition
  matrix of the chain, and the states in which an allele is fixed.
* `alleleCount`, `IsFixed`: the allele counts of a state and the fixation of an allele.

## Main results

* `sum_gamete`: the transmission probabilities of a genotype sum to `1` for `P ∈ [0,1]`.
* `gamete_nonneg`, `offspring_nonneg`: both are nonnegative for `P ∈ [0,1]`.
* `sum_offspring`: the offspring probabilities of a pair of parents sum to `1`, the page's
  remark that the symmetrized formula is a probability distribution.

The fixation statements are in
`WantedExt.Biology.PopulationGenetics.MoranHomingDriveWanted`.

## References

* C. Noble, B. Adlam, G. M. Church, K. M. Esvelt and M. A. Nowak, "Current CRISPR gene drive
  systems are likely to be highly invasive in wild populations", *eLife* 7 (2018), e33423,
  <https://doi.org/10.7554/eLife.33423>, Materials and methods, "Well-mixed finite population
  model", equations (1)–(2).
-/

open Finset

@[expose] public section

namespace Domains.Biology.PopulationGenetics.MoranHomingDrive

/-- **The three allele classes**, indexed as `0 = W` (wild type), `1 = D` (homing drive) and
`2 = R` (drive-resistant). -/
abbrev Allele : Type := Fin 3

namespace Allele

/-- The wild-type allele. -/
abbrev W : Allele := 0
/-- The homing-drive allele. -/
abbrev D : Allele := 1
/-- The drive-resistant allele. -/
abbrev R : Allele := 2

end Allele

/-- **The six unordered genotypes**, indexed as
`0 = WW, 1 = WD, 2 = WR, 3 = DD, 4 = DR, 5 = RR`. -/
abbrev Genotype : Type := Fin 6

namespace Genotype

/-- The wild-type homozygote. -/
abbrev WW : Genotype := 0
/-- The wild-type/drive heterozygote. -/
abbrev WD : Genotype := 1
/-- The wild-type/resistant heterozygote. -/
abbrev WR : Genotype := 2
/-- The drive homozygote. -/
abbrev DD : Genotype := 3
/-- The drive/resistant heterozygote. -/
abbrev DR : Genotype := 4
/-- The resistant homozygote. -/
abbrev RR : Genotype := 5

/-- The ordered pair of alleles of a genotype. -/
def alleles : Genotype → Allele × Allele :=
  ![(Allele.W, Allele.W), (Allele.W, Allele.D), (Allele.W, Allele.R),
    (Allele.D, Allele.D), (Allele.D, Allele.R), (Allele.R, Allele.R)]

/-- Whether a genotype is homozygous. -/
def isHomozygote (γ : Genotype) : Bool := γ.alleles.1 = γ.alleles.2

/-- The number of copies of an allele in a genotype. -/
def count (γ : Genotype) (A : Allele) : ℕ :=
  (if γ.alleles.1 = A then 1 else 0) + if γ.alleles.2 = A then 1 else 0

end Genotype

/-- **The transmission probabilities** `q^A_α`: a homozygote transmits its allele; a `WD`
heterozygote transmits `D` with probability `(1 + P)/2` and `R` with probability `(1 - P)/2`,
because a failed conversion leaves a resistant allele; every other heterozygote transmits
each of its alleles with probability `1/2`.

Source: C. Noble, B. Adlam, G. M. Church, K. M. Esvelt and M. A. Nowak, *eLife* 7 (2018),
e33423, Materials and methods, the transmission table displayed after equation (2). -/
noncomputable def gamete (P : ℝ) : Genotype → Allele → ℝ :=
  ![![1, 0, 0],
    ![0, (1 + P) / 2, (1 - P) / 2],
    ![1 / 2, 0, 1 / 2],
    ![0, 1, 0],
    ![0, 1 / 2, 1 / 2],
    ![0, 0, 1]]

/-- **The offspring probabilities** `q^γ_{αβ}`: the symmetrized product of the parental
transmission probabilities, halved for a homozygous offspring so that the six probabilities
sum to `1`.

Source: C. Noble, B. Adlam, G. M. Church, K. M. Esvelt and M. A. Nowak, *eLife* 7 (2018),
e33423, Materials and methods, equation (2). -/
noncomputable def offspring (P : ℝ) (α β γ : Genotype) : ℝ :=
  (gamete P α γ.alleles.1 * gamete P β γ.alleles.2 +
      gamete P α γ.alleles.2 * gamete P β γ.alleles.1) /
    (if γ.isHomozygote then 2 else 1)

/-- **The genotype counts** of a population of size `N`. -/
structure Counts (N : ℕ) where
  /-- The number of individuals of each genotype. -/
  count : Genotype → ℕ
  /-- The counts sum to the population size. -/
  sum_eq : ∑ γ, count γ = N

namespace Counts

variable {N : ℕ}

/-- Two states with the same counts are equal. -/
@[ext] theorem ext {c c' : Counts N} (h : c.count = c'.count) : c = c' := by
  cases c; cases c'; simpa using h

/-- No genotype is more frequent than the population size. -/
theorem count_le (c : Counts N) (γ : Genotype) : c.count γ ≤ N := by
  calc c.count γ ≤ ∑ β, c.count β := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ γ)
    _ = N := c.sum_eq

noncomputable instance : Fintype (Counts N) :=
  Fintype.ofInjective
    (fun c : Counts N => fun γ => (⟨c.count γ, Nat.lt_succ_of_le (c.count_le γ)⟩ : Fin (N + 1)))
    (fun c c' h => by
      refine Counts.ext (funext fun γ => ?_)
      have := congrFun h γ
      simpa using congrArg Fin.val this)

instance : DecidableEq (Counts N) := fun c c' =>
  decidable_of_iff (c.count = c'.count) ⟨fun h => Counts.ext h, fun h => by rw [h]⟩

end Counts

/-- **The counts after a birth of genotype `γ` and a death of genotype `δ`**: one more of
`γ` and one fewer of `δ`, which is the original state when `γ = δ`. -/
def succCount (cnt : Genotype → ℕ) (γ δ : Genotype) : Genotype → ℕ :=
  fun x => cnt x + (if x = γ then 1 else 0) - (if x = δ then 1 else 0)

/-- **The number of copies of an allele** in a population. -/
def alleleCount {N : ℕ} (c : Counts N) (A : Allele) : ℕ :=
  ∑ γ, γ.count A * c.count γ

/-- **Fixation of an allele**: every individual carries two copies of it. -/
def IsFixed {N : ℕ} (c : Counts N) (A : Allele) : Prop := alleleCount c A = 2 * N

/-- **The parental sampling probability**: genotype `α` is drawn with probability
proportional to its total reproductive rate.

Source: C. Noble, B. Adlam, G. M. Church, K. M. Esvelt and M. A. Nowak, *eLife* 7 (2018),
e33423, Materials and methods, equation (1). -/
noncomputable def parentProb {N : ℕ} (f : Genotype → ℝ) (c : Counts N) (α : Genotype) : ℝ :=
  f α * c.count α / ∑ β, f β * c.count β

/-- **One step of the chain**: a pair of parents is drawn without replacement with
probability proportional to the reproductive rates, their offspring has genotype `γ` with
probability `offspring P α β γ`, and an individual of genotype `δ` dies with probability
`c.count δ / N`. It is `0` when `N ≤ 1`, where no two parents can be drawn without
replacement.

Source: C. Noble, B. Adlam, G. M. Church, K. M. Esvelt and M. A. Nowak, *eLife* 7 (2018),
e33423, Materials and methods, the three events of a step. -/
noncomputable def stepProb {N : ℕ} (P : ℝ) (f : Genotype → ℝ) (c : Counts N)
    (γ δ : Genotype) : ℝ :=
  (∑ α, ∑ β, parentProb f c α *
      (f β * c.count β - (if α = β then f β else 0)) /
        (∑ ε, f ε * c.count ε - f α) * offspring P α β γ) *
    (c.count δ / N)

/-- **The transition matrix of the chain** on the finite state space: the probability of
moving from `c` to `c'` is the total probability of the birth–death pairs that take `c` to
`c'`.

Source: C. Noble, B. Adlam, G. M. Church, K. M. Esvelt and M. A. Nowak, *eLife* 7 (2018),
e33423, Materials and methods, the three events of a step. -/
noncomputable def transitionMatrix {N : ℕ} (P : ℝ) (f : Genotype → ℝ) :
    Matrix (Counts N) (Counts N) ℝ :=
  fun c c' => ∑ γ, ∑ δ, if succCount c.count γ δ = c'.count then stepProb P f c γ δ else 0

/-- **The states in which an allele is fixed.** -/
noncomputable def fixedStates (N : ℕ) : Finset (Counts N) :=
  open Classical in Finset.univ.filter fun c => ∃ A : Allele, IsFixed c A

variable {P : ℝ}

/-- **The transmission probabilities are nonnegative** for a homing parameter in `[0,1]`. -/
theorem gamete_nonneg (hP : P ∈ Set.Icc (0 : ℝ) 1) (α : Genotype) (A : Allele) :
    0 ≤ gamete P α A := by
  obtain ⟨hP0, hP1⟩ := hP
  fin_cases α <;> fin_cases A <;> simp [gamete] <;> linarith

/-- **The transmission probabilities of a genotype sum to `1`.**

Source: C. Noble, B. Adlam, G. M. Church, K. M. Esvelt and M. A. Nowak, *eLife* 7 (2018),
e33423, Materials and methods, the transmission table displayed after equation (2). -/
theorem sum_gamete (α : Genotype) : ∑ A, gamete P α A = 1 := by
  fin_cases α <;>
    norm_num [gamete, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_succ, Allele.W, Allele.D, Allele.R]
  ring_nf

/-- **The offspring probabilities are nonnegative** for a homing parameter in `[0,1]`. -/
theorem offspring_nonneg (hP : P ∈ Set.Icc (0 : ℝ) 1) (α β γ : Genotype) :
    0 ≤ offspring P α β γ := by
  have h1 := gamete_nonneg hP α γ.alleles.1
  have h2 := gamete_nonneg hP α γ.alleles.2
  have h3 := gamete_nonneg hP β γ.alleles.1
  have h4 := gamete_nonneg hP β γ.alleles.2
  rw [offspring]
  split_ifs
  · exact div_nonneg (by nlinarith) (by norm_num)
  · exact div_nonneg (by nlinarith) (by norm_num)

/-- **A genotype transmits only its own alleles**, except that the drive heterozygote also
transmits the resistant allele, which a failed conversion creates.

Source: C. Noble, B. Adlam, G. M. Church, K. M. Esvelt and M. A. Nowak, *eLife* 7 (2018),
e33423, Materials and methods, the transmission table displayed after equation (2); derived
here. -/
theorem gamete_eq_zero_of_not_mem {α : Genotype} {A : Allele} (hA : A ≠ Allele.R)
    (h1 : α.alleles.1 ≠ A) (h2 : α.alleles.2 ≠ A) : gamete P α A = 0 := by
  fin_cases α <;> fin_cases A <;>
    simp_all [gamete, Genotype.alleles, Allele.W, Allele.D, Allele.R, Matrix.cons_val_zero,
      Matrix.cons_val_one]

/-- **The offspring probabilities of a pair of parents sum to `1`**: the symmetrization and
the factor for homozygotes make the six values a probability distribution, which is the
page's remark about the offspring formula.

Source: C. Noble, B. Adlam, G. M. Church, K. M. Esvelt and M. A. Nowak, *eLife* 7 (2018),
e33423, Materials and methods, equation (2). -/
theorem sum_offspring (α β : Genotype) : ∑ γ, offspring P α β γ = 1 := by
  fin_cases α <;> fin_cases β <;>
    norm_num [offspring, gamete, Genotype.alleles, Genotype.isHomozygote, Fin.sum_univ_six,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_succ,
      Allele.W, Allele.D, Allele.R] <;>
    ring

end Domains.Biology.PopulationGenetics.MoranHomingDrive
