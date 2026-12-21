/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.HardyWeinberg
public import MathlibExt.Probability.PoissonWeakConvergence
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Colony dynamics of a worker-sterility allele in haplodiploid insects

The model of Olejarz, Allen, Veller and Nowak (2015) for the evolution of non-reproductive
workers. Females are diploid and males haploid; one locus has the alleles `A`, with which workers
lay male eggs, and `a`, with which they do not, as a recessive or a dominant allele. A virgin
queen (gyne) mates with `n ≥ 1` drones; a colony is labelled by its queen's genotype
`G ∈ {AA, Aa, aa}` and the number `m ≤ n` of her mates carrying `a`
(`Colony n = Genotype × Fin (n + 1)`), and `X i` is the number of colonies of type `i`. With
`x G` gynes of genotype `G` and `y s` drones with allele `s`, the colony numbers evolve by

`Ẋ (G, m) = (n choose m) x_G y_A^(n-m) y_a^m - φ X (G, m)`,
`φ = (x_AA + x_Aa + x_aa) (y_A + y_a)^n / c` (`colonyField`, `deathRate`).

The reproductives come from the colonies. The queen makes a daughter from one of her two alleles
(`transmit`, Mendel's law) and the allele of a uniformly chosen mate (`spermLaw`), so a colony's
daughters have the genotype law `daughterLaw`. Workers are daughters; under recessive sterility
the `aa` workers are sterile, under dominant sterility all workers carrying `a`
(`Dominance.IsSterile`), and `z` is the sterile fraction of the workers (`sterileFraction`).
A colony with a fraction `z` of sterile workers produces reproductives at the rate `r z`, and a
fraction `p z` of its sons are laid by the queen, from one of her alleles; the others are laid by
the reproductive workers in proportion to their genotypes, each from one of its alleles
(`workerSonFraction`, `droneFraction`). Summing over colonies gives the numbers of gynes and
drones (`gyneNumber`, `droneNumber`), and `modelField` is the resulting vector field on the
colony numbers.

## Main definitions

* `Allele`, `Genotype`, `Colony`: the alleles, the female genotypes and the colony types.
* `spermLaw`, `daughterLaw`, `daughterFraction`: the allele of a queen's stored sperm, the
  genotype law of her daughters, and its masses.
* `Dominance`, `Dominance.IsSterile`, `sterileFraction`: the two sterility rules and the sterile
  fraction `z` of a colony's workers.
* `workerSonFraction`, `droneFraction`: the allele fractions among the sons of a colony's
  reproductive workers and among all its sons.
* `gyneNumber`, `droneNumber`: the numbers of gynes and drones the colonies produce.
* `deathRate`, `colonyField`, `modelField`: the death rate `φ`, the colony vector field for given
  gynes and drones, and the vector field of the model.
* `IsColonyDynamicsAt`: the model equation at a time, with the full reproductive fractions
  `g` and `k`, nonnegative counts and the bounds and normalizations of `r` and `p`.

## Main results

* `IsColonyDynamicsAt.hasDerivAt`: the derivative with reproductive fractions `g` and `k` is
  `g kⁿ` times `modelField`.
* `daughterFraction_wildTypeQueen`, `daughterFraction_heterozygousQueen`,
  `daughterFraction_mutantQueen`: the genotype fractions of the daughters of `AA,m`, `Aa,m` and
  `aa,m` colonies, whose queens are wild-type, heterozygous and mutant homozygotes.
* `sterileFraction_recessive`, `sterileFraction_dominant`: `z = 0, m/(2n), m/n` for recessive and
  `z = m/n, (n+m)/(2n), 1` for dominant sterility, in `AA,m`, `Aa,m` and `aa,m` colonies.
* `gyneNumber_recessive`: the numbers of gynes under recessive sterility.
* `workerSonFraction_recessive`, `droneFraction_recessive`: under recessive sterility, the fraction
  of `A` sons of the reproductive workers, and the fraction of `A` drones
  `(2n - m + m p₀)/(2n)`, `(n(3 - p) - m(2 - p))/(2(2n - m))` with `p = p_{m/(2n)}`, and
  `(1 - p_{m/n})/2`.
* `colonyField_eq_binomialProbMeasure`: the rate at which gynes of genotype `G` found `G,m`
  colonies is `x_G (y_A + y_a)^n` times the binomial probability that `m` of `n` drones drawn at
  random carry `a`.
* `sum_colonyField_eq_zero`, `sum_eq_of_hasDerivAt_modelField`: the death rate `φ` keeps the
  total number of colonies at `c`: the field sums to `0` where the total is `c`, and every
  solution of the model whose total is `c` at one time has total `c` at all times.

## Implementation notes

The vector field is the source's Eq. (5) with Eqs. (6)–(7), and the gyne and drone numbers are
those of its Eqs. (8)–(9) with `g = k = 1`, where `0 < g ≤ 1` and `0 < k ≤ 1` are the fractions
of a colony's female and male offspring that become reproductives; the rescaled Eqs. (14)–(15)
have the same form. Multiplying `x` by `g` and `y` by `k` multiplies the vector field by the
constant `g kⁿ`, which the time change of the source's Eq. (10) absorbs. The number `n ≥ 1` of
matings is the parameter `n` with `[NeZero n]`.

The colony's offspring are derived from Mendel's law rather than written down: the queen's
daughters (`daughterLaw`) and sons (`transmit`) and the workers' sons are laws built from
`transmit`, and the fractions of the source's Eqs. (8)–(9) are theorems. The sterility rule is
a parameter, so the definitions cover both cases of the source, which writes the numbers of
gynes and drones out for each. The field `modelField` accepts arbitrary functions `r` and `p`
of type `ℝ → ℝ`. Its domain is unrestricted, while `IsColonyDynamicsAt` requires `p 1 = 1` and
`r 0 = 1`. The condition `p 1 = 1` matters for the drones of `aa,n` colonies, whose workers are
all sterile: there `workerSonFraction` is `0 / 0 = 0`, and `p 1 = 1` makes its weight `1 - p 1`
vanish. The formulas for the numbers of gynes keep `r 0` explicit.

The conservation of the total along solutions (`sum_eq_of_hasDerivAt_modelField`) is stated for
solutions defined for all times; its proof solves the linear equation
`(Σ X - c)' = -(x_AA + x_Aa + x_aa) (y_A + y_a)^n / c · (Σ X - c)` with an integrating factor.

## References

* J. W. Olejarz, B. Allen, C. Veller and M. A. Nowak, *The evolution of non-reproductive workers
  in insect colonies with haplodiploid genetics*, eLife 4 (2015) e08918, the version of record
  (CC BY 4.0) read on PubMed Central (PMC4755779): the Model section and Figures 1 and 2, and
  Materials and methods, "Description of the model" (Eqs. (5)–(7)), "Reproductives with a
  dominant sterility allele" (Eq. (8)), "Reproductives with a recessive sterility allele"
  (Eq. (9)), "Rescaling of the model variables" (Eqs. (10)–(13)) and the rescaled reproductives
  (Eqs. (14)–(15)).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg (transmit transmit_apply)
open MathlibExt.Probability.PoissonWeakConvergence (binomialProbMeasure)

namespace Domains.Biology.PopulationGenetics.WorkerSterility

/-- **Alleles at the worker-sterility locus.** The two alleles `A` and `a`.

Source: J. W. Olejarz, B. Allen, C. Veller and M. A. Nowak, *The evolution of non-reproductive
workers in insect colonies with haplodiploid genetics*, eLife 4 (2015) e08918, Model, the
alleles `A` and `a`. -/
inductive Allele where
  | A
  | a
  deriving DecidableEq

instance : Fintype Allele where
  elems := {.A, .a}
  complete x := by cases x <;> simp

/-- **Female genotypes at the worker-sterility locus.** The three genotypes `AA`, `Aa` and `aa`.

Source: J. W. Olejarz, B. Allen, C. Veller and M. A. Nowak, *The evolution of non-reproductive
workers in insect colonies with haplodiploid genetics*, eLife 4 (2015) e08918, Model, the
genotypes `AA`, `Aa` and `aa` of queens and workers. -/
inductive Genotype where
  | AA
  | Aa
  | aa
  deriving DecidableEq

instance : Fintype Genotype where
  elems := {.AA, .Aa, .aa}
  complete x := by cases x <;> simp

private theorem Allele.sum_eq {M : Type*} [AddCommMonoid M] (f : Allele → M) :
    ∑ s, f s = f .A + f .a := by
  rw [show (Finset.univ : Finset Allele) = {.A, .a} from rfl, Finset.sum_pair (by decide)]

private theorem Genotype.sum_eq {M : Type*} [AddCommMonoid M] (f : Genotype → M) :
    ∑ g, f g = f .AA + f .Aa + f .aa := by
  rw [show (Finset.univ : Finset Genotype) = {.AA, .Aa, .aa} from rfl,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]

/-- **The alleles of a genotype.** `AA ↦ (A, A)`, `Aa ↦ (A, a)` and `aa ↦ (a, a)`, as a pair of
a maternal and a paternal allele.

Source: J. W. Olejarz, B. Allen, C. Veller and M. A. Nowak, *The evolution of non-reproductive
workers in insect colonies with haplodiploid genetics*, eLife 4 (2015) e08918, Model, the
genotypes `AA`, `Aa` and `aa`. -/
def Genotype.alleles : Genotype → Allele × Allele
  | .AA => (.A, .A)
  | .Aa => (.A, .a)
  | .aa => (.a, .a)

/-- **The genotype of a pair of alleles.** `(A, A) ↦ AA`, `(a, a) ↦ aa`, and `(A, a)` and
`(a, A)` both `↦ Aa`.

Source: J. W. Olejarz, B. Allen, C. Veller and M. A. Nowak, *The evolution of non-reproductive
workers in insect colonies with haplodiploid genetics*, eLife 4 (2015) e08918, Model, the
genotypes `AA`, `Aa` and `aa`. -/
def Genotype.ofAlleles : Allele × Allele → Genotype
  | (.A, .A) => .AA
  | (.a, .a) => .aa
  | _ => .Aa

/-- **Colony types.** For `n` matings, a pair `(G, m)` of the queen's genotype `G` and the
number `m ∈ {0, …, n}` of her mates that carry `a`.

Source: J. W. Olejarz, B. Allen, C. Veller and M. A. Nowak, *The evolution of non-reproductive
workers in insect colonies with haplodiploid genetics*, eLife 4 (2015) e08918, Model and
Figure 1A, the `3(n + 1)` types `AAm`, `Aam` and `aam` of fertilized queens. -/
abbrev Colony (n : ℕ) := Genotype × Fin (n + 1)

/-- **A queen's stored sperm.** For `n ≥ 1` mates `j < n` and `m ≤ n`, where the mates `j < m`
carry `a` and the others `A`, the law of the allele of a uniformly chosen mate:
`spermLaw n m = (uniform law on Fin n).map (j ↦ if j < m then a else A)`.

Source: J. W. Olejarz, B. Allen, C. Veller and M. A. Nowak, *The evolution of non-reproductive
workers in insect colonies with haplodiploid genetics*, eLife 4 (2015) e08918, Model: from her
mates' sperm, the queen selects an `A` allele with probability `(n - m)/n` or an `a` allele with
probability `m/n`. -/
noncomputable def spermLaw (n : ℕ) [NeZero n] (m : Fin (n + 1)) : PMF Allele :=
  (PMF.uniformFintype (Fin n)).map fun j : Fin n => if j.val < m.val then .a else .A

/-- **The genotype law of a colony's daughters.** In a colony `i = (G, m)`, the genotype of the
pair of an allele `q` transmitted by the queen (`transmit G.alleles`) and an allele `s` of her
stored sperm (`spermLaw n m`), drawn independently.

Source: J. W. Olejarz, B. Allen, C. Veller and M. A. Nowak, *The evolution of non-reproductive
workers in insect colonies with haplodiploid genetics*, eLife 4 (2015) e08918, Model and
Figure 1B,C: the queen makes a female by randomly selecting one of the two alleles from her own
genotype and pairing it with an allele selected randomly from the sperm of one of her mates. -/
noncomputable def daughterLaw (n : ℕ) [NeZero n] (i : Colony n) : PMF Genotype :=
  (transmit i.1.alleles).bind fun q => (spermLaw n i.2).map fun s => Genotype.ofAlleles (q, s)

/-- **The genotype fractions of a colony's daughters.** `daughterFraction n i g` is the mass of
`daughterLaw n i` at `g`, as a real number.

Source: J. W. Olejarz, B. Allen, C. Veller and M. A. Nowak, *The evolution of non-reproductive
workers in insect colonies with haplodiploid genetics*, eLife 4 (2015) e08918, Model and
Figure 1B,C, the proportions of the females a queen produces. -/
noncomputable def daughterFraction (n : ℕ) [NeZero n] (i : Colony n) (g : Genotype) : ℝ :=
  (daughterLaw n i g).toReal

/-- **The dominance of the sterility allele.** `recessive` or `dominant`.

Source: J. W. Olejarz, B. Allen, C. Veller and M. A. Nowak, *The evolution of non-reproductive
workers in insect colonies with haplodiploid genetics*, eLife 4 (2015) e08918, Model, a
recessive or a dominant mutant allele `a`. -/
inductive Dominance where
  | recessive
  | dominant
  deriving DecidableEq

/-- **Sterile workers.** Under recessive sterility the workers of genotype `aa` are sterile;
under dominant sterility those of genotypes `Aa` and `aa`.

Source: J. W. Olejarz, B. Allen, C. Veller and M. A. Nowak, *The evolution of non-reproductive
workers in insect colonies with haplodiploid genetics*, eLife 4 (2015) e08918, Model: if `a` is
recessive, `aa` workers are sterile, and if it is dominant, `Aa` and `aa` workers do not produce
males. -/
def Dominance.IsSterile : Dominance → Genotype → Prop
  | .recessive, g => g = .aa
  | .dominant, g => g ≠ .AA

instance (D : Dominance) : DecidablePred D.IsSterile := fun g => by
  cases D <;> unfold Dominance.IsSterile <;> infer_instance

/-- **The sterile fraction `z` of a colony's workers.** The mass that `daughterLaw n i` puts on
the genotypes that are sterile under `D`:
`sterileFraction D n i = ∑ g with D.IsSterile g, daughterFraction n i g`.

Source: J. W. Olejarz, B. Allen, C. Veller and M. A. Nowak, *The evolution of non-reproductive
workers in insect colonies with haplodiploid genetics*, eLife 4 (2015) e08918, Model, the
fraction `z` of non-reproductive workers in a colony. -/
noncomputable def sterileFraction (D : Dominance) (n : ℕ) [NeZero n] (i : Colony n) : ℝ :=
  ∑ g with D.IsSterile g, daughterFraction n i g

/-- **The allele fractions among the sons of a colony's reproductive workers.** The
reproductive workers lay sons in proportion to their genotypes, each son from an allele the
worker transmits: `workerSonFraction D n i s` is
`(∑ g with ¬ D.IsSterile g, daughterFraction n i g * transmit g.alleles s) /
(∑ g with ¬ D.IsSterile g, daughterFraction n i g)`, which is `0` when every worker is sterile.

Source: introduced here, for the allele fractions among workers' sons of J. W. Olejarz,
B. Allen, C. Veller and M. A. Nowak, *The evolution of non-reproductive workers in insect
colonies with haplodiploid genetics*, eLife 4 (2015) e08918 (Model and Figure 1B,C, the "Workers'
Sons" column), which are stated there for colonies with reproductive workers; the value `0` when
every worker is sterile is a convention introduced here. -/
noncomputable def workerSonFraction (D : Dominance) (n : ℕ) [NeZero n] (i : Colony n)
    (s : Allele) : ℝ :=
  (∑ g with ¬ D.IsSterile g, daughterFraction n i g * (transmit g.alleles s).toReal) /
    ∑ g with ¬ D.IsSterile g, daughterFraction n i g

/-- **The allele fractions among a colony's sons.** A fraction `p z` of the sons, with
`z = sterileFraction D n i`, are laid by the queen, each from an allele she transmits, and the
rest by the reproductive workers: for `i = (G, m)`,
`droneFraction D p n i s = p z * transmit G.alleles s + (1 - p z) * workerSonFraction D n i s`.

Source: introduced here, for the allele fractions among a colony's drones of J. W. Olejarz,
B. Allen, C. Veller and M. A. Nowak, *The evolution of non-reproductive workers in insect
colonies with haplodiploid genetics*, eLife 4 (2015) e08918 (Model and Figure 2A, the fraction
`p_z` of males that come from the queen; Materials and methods, Eqs. (8)–(9), the numbers of
drones), which are stated there for a fraction `p_z ∈ [0, 1]` with `p_1 = 1`. -/
noncomputable def droneFraction (D : Dominance) (p : ℝ → ℝ) (n : ℕ) [NeZero n] (i : Colony n)
    (s : Allele) : ℝ :=
  p (sterileFraction D n i) * (transmit i.1.alleles s).toReal +
    (1 - p (sterileFraction D n i)) * workerSonFraction D n i s

/-- **The numbers of gynes.** With a colony `i` producing reproductives at the rate
`r (sterileFraction D n i)`,
`gyneNumber D r n X g = ∑ i, daughterFraction n i g * r (sterileFraction D n i) * X i`.

Source: introduced here, for the numbers `x_AA`, `x_Aa` and `x_aa` of gynes of J. W. Olejarz,
B. Allen, C. Veller and M. A. Nowak, *The evolution of non-reproductive workers in insect
colonies with haplodiploid genetics*, eLife 4 (2015) e08918 (Materials and methods, Eqs. (8)–(9);
Model and Figure 2B, the rate `r_z`), which are stated there for numbers `X ≥ 0` of colonies, a
colony efficiency `r_z` with `r_0 = 1`, and the fraction `0 < g ≤ 1` of females that are gynes,
here `g = 1`. -/
noncomputable def gyneNumber (D : Dominance) (r : ℝ → ℝ) (n : ℕ) [NeZero n] (X : Colony n → ℝ)
    (g : Genotype) : ℝ :=
  ∑ i, daughterFraction n i g * r (sterileFraction D n i) * X i

/-- **The numbers of drones.**
`droneNumber D r p n X s = ∑ i, droneFraction D p n i s * r (sterileFraction D n i) * X i`.

Source: introduced here, for the numbers `y_A` and `y_a` of drones of J. W. Olejarz, B. Allen,
C. Veller and M. A. Nowak, *The evolution of non-reproductive workers in insect colonies with
haplodiploid genetics*, eLife 4 (2015) e08918 (Materials and methods, Eqs. (8)–(9)), which are
stated there for numbers `X ≥ 0` of colonies, a colony efficiency `r_z` with `r_0 = 1`, a
fraction `p_z ∈ [0, 1]` with `p_1 = 1`, and the fraction `0 < k ≤ 1` of males able to mate,
here `k = 1`. -/
noncomputable def droneNumber (D : Dominance) (r p : ℝ → ℝ) (n : ℕ) [NeZero n]
    (X : Colony n → ℝ) (s : Allele) : ℝ :=
  ∑ i, droneFraction D p n i s * r (sterileFraction D n i) * X i

/-- **The density-dependent death rate.**
`deathRate n c x y = (x AA + x Aa + x aa) * (y A + y a) ^ n / c`, with a quotient by `0` read as
`0`.

Source: introduced here, for the death rate `φ` of J. W. Olejarz, B. Allen, C. Veller and
M. A. Nowak, *The evolution of non-reproductive workers in insect colonies with haplodiploid
genetics*, eLife 4 (2015) e08918 (Materials and methods, "Description of the model", Eq. (7)),
which is stated there for numbers of gynes and drones and a total number `c > 0` of colonies. -/
noncomputable def deathRate (n : ℕ) (c : ℝ) (x : Genotype → ℝ) (y : Allele → ℝ) : ℝ :=
  (x .AA + x .Aa + x .aa) * (y .A + y .a) ^ n / c

/-- **The colony vector field.** For gyne numbers `x`, drone numbers `y` and colony numbers `X`,
`colonyField n c x y X (G, m) = (n choose m) * x G * y A ^ (n - m) * y a ^ m -
deathRate n c x y * X (G, m)`.

Source: introduced here, for the vector field of J. W. Olejarz, B. Allen, C. Veller and
M. A. Nowak, *The evolution of non-reproductive workers in insect colonies with haplodiploid
genetics*, eLife 4 (2015) e08918 (Materials and methods, "Description of the model", Eq. (5)),
which is stated there for numbers of colonies, gynes and drones and a total number `c > 0` of
colonies. -/
noncomputable def colonyField (n : ℕ) (c : ℝ) (x : Genotype → ℝ) (y : Allele → ℝ)
    (X : Colony n → ℝ) (i : Colony n) : ℝ :=
  (n.choose i.2 : ℝ) * x i.1 * y .A ^ (n - i.2) * y .a ^ (i.2 : ℕ) - deathRate n c x y * X i

/-- **The vector field of the model.** The colony vector field with the gynes and drones the
colonies produce:
`modelField D r p n c X = colonyField n c (gyneNumber D r n X) (droneNumber D r p n X) X`.

Source: introduced here, for the model of J. W. Olejarz, B. Allen, C. Veller and M. A. Nowak,
*The evolution of non-reproductive workers in insect colonies with haplodiploid genetics*,
eLife 4 (2015) e08918 (Materials and methods, Eqs. (5)–(7) with the numbers of gynes and drones
of Eqs. (8)–(9)), which is stated there for numbers `X ≥ 0` of colonies, a total number `c > 0`
of colonies, a colony efficiency `r_z` with `r_0 = 1`, a fraction `p_z ∈ [0, 1]` with
`p_1 = 1`, and the fractions `0 < g ≤ 1` and `0 < k ≤ 1` of offspring that become
reproductives, here `g = k = 1`. -/
noncomputable def modelField (D : Dominance) (r p : ℝ → ℝ) (n : ℕ) [NeZero n] (c : ℝ)
    (X : Colony n → ℝ) : Colony n → ℝ :=
  colonyField n c (gyneNumber D r n X) (droneNumber D r p n X) X

/-- **Colony dynamics for a worker-sterility allele at time $t$.** For $n \ge 1$ matings,
$X_{G,m}(t) \ge 0$ counts colonies with queen genotype $G$ and $m$ mates carrying $a$. Fix either
recessive or dominant sterility `D`. For sterile worker fraction $z \in [0,1]$, the reproductive
rate $r_z$ is nonnegative and the queen's share $p_z$ of males belongs to $[0,1]$, with
$r_0 = p_1 = 1$. The fractions $g,k \in (0,1]$ of females becoming gynes and males able to mate
give $x_G = g$ times `gyneNumber` at $G$ and $y_s = k$ times `droneNumber` at allele $s$.
Daughters inherit from the queen and a random mate. Each son inherits from the queen or from
a reproductive worker sampled in proportion to genotype.

For constant $c > 0$, the derivative at $t$ satisfies
$$
\dot X_{G,m} = \binom{n}{m} x_G y_A^{n-m} y_a^m -
  \frac{(x_{AA} + x_{Aa} + x_{aa})(y_A + y_a)^n}{c} X_{G,m}.
$$

Source: the ATLAS page *Colony dynamics model for worker-sterility alleles*, including the
common factors in its Expansion. It cites [J. W. Olejarz, B. Allen, C. Veller and M. A. Nowak,
*The evolution of non-reproductive workers in insect colonies with haplodiploid genetics*
(Model and Materials and methods, Eqs. (5)–(9))][olejarz2015workers] (not read; unverified). -/
def IsColonyDynamicsAt (D : Dominance) (r p : ℝ → ℝ) (n : ℕ) [NeZero n] (c g k : ℝ)
    (X : ℝ → Colony n → ℝ) (t : ℝ) : Prop :=
  0 < c ∧ g ∈ Set.Ioc 0 1 ∧ k ∈ Set.Ioc 0 1 ∧
    r 0 = 1 ∧ p 1 = 1 ∧ (∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r z ∧ p z ∈ Set.Icc 0 1) ∧
    (∀ i, 0 ≤ X t i) ∧ HasDerivAt X (colonyField n c (g • gyneNumber D r n (X t))
      (k • droneNumber D r p n (X t)) (X t)) t

variable {n : ℕ} [NeZero n]

/-- **Reproductive fractions rescale the colony field.** At a time $t$ satisfying
`IsColonyDynamicsAt`, the derivative of the colony numbers is $g k^n$ times the field
`modelField` with both fractions set to one.

Source: derived here from `IsColonyDynamicsAt` by homogeneity of the birth and death terms. -/
theorem IsColonyDynamicsAt.hasDerivAt {D : Dominance} {r p : ℝ → ℝ} {c g k : ℝ}
    {X : ℝ → Colony n → ℝ} {t : ℝ} (h : IsColonyDynamicsAt D r p n c g k X t) :
    HasDerivAt X ((g * k ^ n) • modelField D r p n c (X t)) t := by
  obtain ⟨_, _, _, _, _, _, _, hX⟩ := h
  convert hX using 1
  funext i
  simp only [modelField, colonyField, deathRate, Pi.smul_apply, smul_eq_mul, ← mul_add, mul_pow]
  have hk : k ^ n = k ^ (n - i.2) * k ^ (i.2 : ℕ) := by
    rw [← pow_add, Nat.sub_add_cancel (Fin.is_le i.2)]
  rw [hk]
  ring

/-! ### The genotypes of a colony's offspring -/

private theorem transmit_toReal (g : Allele × Allele) (s : Allele) :
    (transmit g s).toReal = (if g.1 = s then 1 / 2 else 0) + (if g.2 = s then 1 / 2 else 0) := by
  rw [transmit_apply, ENNReal.toReal_add (by split_ifs <;> simp) (by split_ifs <;> simp)]
  split_ifs <;> simp

private theorem spermLaw_a (m : Fin (n + 1)) : (spermLaw n m .a).toReal = m / n := by
  have hm := Fin.is_le m
  simp only [spermLaw, PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply, Fintype.card_fin]
  rw [Finset.sum_congr rfl (g := fun j : Fin n => if j.val < m.val then (n : ℝ≥0∞)⁻¹ else 0)
    (fun j _ => by split_ifs <;> simp_all)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    Fin.card_filter_val_lt, min_eq_right hm, ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp [div_eq_mul_inv]

private theorem spermLaw_A (m : Fin (n + 1)) : (spermLaw n m .A).toReal = (n - m) / n := by
  have h := PMF.tsum_coe (spermLaw n m)
  rw [tsum_fintype, Allele.sum_eq] at h
  have hA : spermLaw n m .A = 1 - spermLaw n m .a := by
    rw [← h, ENNReal.add_sub_cancel_right (PMF.apply_ne_top _ _)]
  rw [hA, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top, spermLaw_a m]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp
  simp

private theorem daughterFraction_eq_sum (i : Colony n) (g : Genotype) :
    daughterFraction n i g = ∑ q, (transmit i.1.alleles q).toReal *
      ∑ s, if g = Genotype.ofAlleles (q, s) then (spermLaw n i.2 s).toReal else 0 := by
  simp only [daughterFraction, daughterLaw, PMF.bind_apply, tsum_fintype]
  rw [ENNReal.toReal_sum fun q _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [ENNReal.toReal_mul, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun s _ => by split_ifs <;> simp [PMF.apply_ne_top]]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

/-- **The daughters of an AA,m colony.** For $n \ge 1$ matings, a fraction $(n - m)/n$ of them
are $AA$, a fraction $m/n$ are $Aa$, and none are $aa$.

Source: J. W. Olejarz, B. Allen, C. Veller and M. A. Nowak, *The evolution of non-reproductive
workers in insect colonies with haplodiploid genetics*, eLife 4 (2015) e08918, Model and
Figure 1B: the queen produces $n - m$ type $AA$ females for every $m$ type $Aa$ females; the
proof is derived here from `daughterLaw`. -/
theorem daughterFraction_wildTypeQueen (m : Fin (n + 1)) :
    daughterFraction n (.AA, m) .AA = (n - m) / n ∧ daughterFraction n (.AA, m) .Aa = m / n ∧
      daughterFraction n (.AA, m) .aa = 0 := by
  simp only [daughterFraction_eq_sum, Allele.sum_eq, transmit_toReal, Genotype.alleles,
    spermLaw_a m, spermLaw_A m, Genotype.ofAlleles]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- **The daughters of an Aa,m colony.** For $n \ge 1$ matings, a fraction $(n - m)/(2n)$ of
them are $AA$, a fraction $1/2$ are $Aa$, and a fraction $m/(2n)$ are $aa$.

Source: J. W. Olejarz, B. Allen, C. Veller and M. A. Nowak, *The evolution of non-reproductive
workers in insect colonies with haplodiploid genetics*, eLife 4 (2015) e08918, Materials and
methods, "Reproductives with a recessive sterility allele": the queen produces $n - m$ type
$AA$ females, $n$ type $Aa$ females and $m$ type $aa$ females out of every $2n$ females; the
proof is derived here from `daughterLaw`. -/
theorem daughterFraction_heterozygousQueen (m : Fin (n + 1)) :
    daughterFraction n (.Aa, m) .AA = (n - m) / (2 * n) ∧
      daughterFraction n (.Aa, m) .Aa = 1 / 2 ∧
      daughterFraction n (.Aa, m) .aa = m / (2 * n) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp only [daughterFraction_eq_sum, Allele.sum_eq, transmit_toReal, Genotype.alleles,
    spermLaw_a m, spermLaw_A m, Genotype.ofAlleles]
  refine ⟨?_, ?_, ?_⟩
  · norm_num
    field_simp
  · norm_num
    field_simp
    ring
  · norm_num
    field_simp

/-- **The daughters of an aa,m colony.** For $n \ge 1$ matings, none of them are $AA$, a
fraction $(n - m)/n$ are $Aa$, and a fraction $m/n$ are $aa$.

Source: J. W. Olejarz, B. Allen, C. Veller and M. A. Nowak, *The evolution of non-reproductive
workers in insect colonies with haplodiploid genetics*, eLife 4 (2015) e08918, Model: the queen
of an $aam$ colony produces $n - m$ type $Aa$ females for every $m$ type $aa$ females; the proof
is derived here from `daughterLaw`. -/
theorem daughterFraction_mutantQueen (m : Fin (n + 1)) :
    daughterFraction n (.aa, m) .AA = 0 ∧ daughterFraction n (.aa, m) .Aa = (n - m) / n ∧
      daughterFraction n (.aa, m) .aa = m / n := by
  simp only [daughterFraction_eq_sum, Allele.sum_eq, transmit_toReal, Genotype.alleles,
    spermLaw_a m, spermLaw_A m, Genotype.ofAlleles]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-! ### Sterile workers -/

private theorem sterileFraction_eq (D : Dominance) (i : Colony n) :
    sterileFraction D n i = (if D.IsSterile .AA then daughterFraction n i .AA else 0) +
      (if D.IsSterile .Aa then daughterFraction n i .Aa else 0) +
      (if D.IsSterile .aa then daughterFraction n i .aa else 0) := by
  rw [sterileFraction, Finset.sum_filter, Genotype.sum_eq]

/-- **The sterile fraction under recessive sterility.** For $n \ge 1$ matings, $z = 0$ in $AA,m$
colonies, $z = m/(2n)$ in $Aa,m$ colonies and $z = m/n$ in $aa,m$ colonies.

Source: J. W. Olejarz, B. Allen, C. Veller and M. A. Nowak, *The evolution of non-reproductive
workers in insect colonies with haplodiploid genetics*, eLife 4 (2015) e08918, Materials and
methods, Eq. (9), where these fractions are the subscripts of the rates $r_0$, $r_{m/(2n)}$ and
$r_{m/n}$; the proof is derived here. -/
theorem sterileFraction_recessive (m : Fin (n + 1)) :
    sterileFraction .recessive n (.AA, m) = 0 ∧
      sterileFraction .recessive n (.Aa, m) = m / (2 * n) ∧
      sterileFraction .recessive n (.aa, m) = m / n := by
  simp only [sterileFraction_eq, Dominance.IsSterile, (daughterFraction_wildTypeQueen m).2.2,
    (daughterFraction_heterozygousQueen m).2.2, (daughterFraction_mutantQueen m).2.2]
  refine ⟨?_, ?_, ?_⟩ <;> simp

/-- **The sterile fraction under dominant sterility.** For $n \ge 1$ matings, only $AA$ workers
are reproductive, so $z = m/n$ in $AA,m$ colonies, $z = (n + m)/(2n)$ in $Aa,m$ colonies and
$z = 1$ in $aa,m$ colonies.

Source: J. W. Olejarz, B. Allen, C. Veller and M. A. Nowak, *The evolution of non-reproductive
workers in insect colonies with haplodiploid genetics*, eLife 4 (2015) e08918, Materials and
methods, Eq. (8), where these fractions are the subscripts of the rates $r_{m/n}$,
$r_{(m+n)/(2n)}$ and $r_1$; the proof is derived here. -/
theorem sterileFraction_dominant (m : Fin (n + 1)) :
    sterileFraction .dominant n (.AA, m) = m / n ∧
      sterileFraction .dominant n (.Aa, m) = (n + m) / (2 * n) ∧
      sterileFraction .dominant n (.aa, m) = 1 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp only [sterileFraction_eq, Dominance.IsSterile, (daughterFraction_wildTypeQueen m).2.1,
    (daughterFraction_wildTypeQueen m).2.2, (daughterFraction_heterozygousQueen m).2.1,
    (daughterFraction_heterozygousQueen m).2.2, (daughterFraction_mutantQueen m).2.1,
    (daughterFraction_mutantQueen m).2.2]
  refine ⟨by simp, ?_, ?_⟩
  · simp
    field_simp
  · simp only [ne_eq, not_true_eq_false, ↓reduceIte, reduceCtorEq, not_false_eq_true, zero_add]
    rw [← add_div, sub_add_cancel, div_self hn]

/-! ### Gynes and drones under recessive sterility -/

omit [NeZero n] in
private theorem sum_colony {M : Type*} [AddCommMonoid M] (f : Colony n → M) :
    ∑ i, f i = ∑ m : Fin (n + 1), (f (.AA, m) + f (.Aa, m) + f (.aa, m)) := by
  rw [Fintype.sum_prod_type, Genotype.sum_eq, Finset.sum_add_distrib, Finset.sum_add_distrib]

/-- **The numbers of gynes under recessive sterility.** For $n \ge 1$ matings, every rate $r$
and colony numbers $X$,

$$
x_{AA} = \sum_{m=0}^{n} \left(\frac{n - m}{n} r_0 X_{AA,m}
  + \frac{n - m}{2n} r_{m/(2n)} X_{Aa,m}\right),
$$

$$
x_{Aa} = \sum_{m=0}^{n} \left(\frac{m}{n} r_0 X_{AA,m} + \frac{1}{2} r_{m/(2n)} X_{Aa,m}
  + \frac{n - m}{n} r_{m/n} X_{aa,m}\right)
$$

and

$$
x_{aa} = \sum_{m=0}^{n} \left(\frac{m}{2n} r_{m/(2n)} X_{Aa,m}
  + \frac{m}{n} r_{m/n} X_{aa,m}\right).
$$

Source: J. W. Olejarz, B. Allen, C. Veller and M. A. Nowak, *The evolution of non-reproductive
workers in insect colonies with haplodiploid genetics*, eLife 4 (2015) e08918, Materials and
methods, Eq. (15), the rescaled numbers of gynes for a recessive sterility allele (Eq. (9) with
$g = 1$), stated there for numbers of colonies and a colony efficiency $r_z$ with $r_0 = 1$;
derived here, from `daughterLaw`, for every $r$ and every $X$. -/
theorem gyneNumber_recessive (r : ℝ → ℝ) (X : Colony n → ℝ) :
    gyneNumber .recessive r n X .AA = ∑ m : Fin (n + 1),
        ((n - m) / n * r 0 * X (.AA, m) + (n - m) / (2 * n) * r (m / (2 * n)) * X (.Aa, m)) ∧
      gyneNumber .recessive r n X .Aa = ∑ m : Fin (n + 1),
        (m / n * r 0 * X (.AA, m) + 1 / 2 * r (m / (2 * n)) * X (.Aa, m) +
          (n - m) / n * r (m / n) * X (.aa, m)) ∧
      gyneNumber .recessive r n X .aa = ∑ m : Fin (n + 1),
        (m / (2 * n) * r (m / (2 * n)) * X (.Aa, m) + m / n * r (m / n) * X (.aa, m)) := by
  simp only [gyneNumber, sum_colony]
  refine ⟨?_, ?_, ?_⟩ <;> refine Finset.sum_congr rfl fun m _ => ?_ <;>
    simp only [(daughterFraction_wildTypeQueen m).1, (daughterFraction_wildTypeQueen m).2.1,
      (daughterFraction_wildTypeQueen m).2.2, (daughterFraction_heterozygousQueen m).1,
      (daughterFraction_heterozygousQueen m).2.1, (daughterFraction_heterozygousQueen m).2.2,
      (daughterFraction_mutantQueen m).1, (daughterFraction_mutantQueen m).2.1,
      (daughterFraction_mutantQueen m).2.2, (sterileFraction_recessive m).1,
      (sterileFraction_recessive m).2.1, (sterileFraction_recessive m).2.2] <;> ring

private theorem workerSonFraction_eq (D : Dominance) (i : Colony n) (s : Allele) :
    workerSonFraction D n i s =
      ((if D.IsSterile .AA then 0 else daughterFraction n i .AA * (if s = .A then 1 else 0)) +
        (if D.IsSterile .Aa then 0 else daughterFraction n i .Aa * (1 / 2)) +
        (if D.IsSterile .aa then 0 else daughterFraction n i .aa * (if s = .a then 1 else 0))) /
      ((if D.IsSterile .AA then 0 else daughterFraction n i .AA) +
        (if D.IsSterile .Aa then 0 else daughterFraction n i .Aa) +
        (if D.IsSterile .aa then 0 else daughterFraction n i .aa)) := by
  rw [workerSonFraction, Finset.sum_filter, Finset.sum_filter, Genotype.sum_eq, Genotype.sum_eq]
  cases s <;> simp [transmit_toReal, Genotype.alleles] <;> norm_num

/-- **The sons of the reproductive workers under recessive sterility.** For $n \ge 1$ matings,
the fraction of $A$ among them is $(2n - m)/(2n)$ in $AA,m$ colonies, $(3n - 2m)/(2(2n - m))$
in $Aa,m$ colonies and, for $m < n$, $1/2$ in $aa,m$ colonies.

Source: J. W. Olejarz, B. Allen, C. Veller and M. A. Nowak, *The evolution of non-reproductive
workers in insect colonies with haplodiploid genetics*, eLife 4 (2015) e08918, Model and
Materials and methods, "Reproductives with a recessive sterility allele": workers produce a
fraction $(2n - m)/(2n)$, $(3n - 2m)/(4n - 2m)$ and $1/2$ of type $A$ males; the proof is
derived here. -/
theorem workerSonFraction_recessive (m : Fin (n + 1)) :
    workerSonFraction .recessive n (.AA, m) .A = (2 * n - m) / (2 * n) ∧
      workerSonFraction .recessive n (.Aa, m) .A = (3 * n - 2 * m) / (2 * (2 * n - m)) ∧
      ((m : ℕ) < n → workerSonFraction .recessive n (.aa, m) .A = 1 / 2) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast Fin.is_le m
  have h2 : (2 * n - m : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by positivity
    linarith
  simp only [workerSonFraction_eq, Dominance.IsSterile, (daughterFraction_wildTypeQueen m).1,
    (daughterFraction_wildTypeQueen m).2.1, (daughterFraction_wildTypeQueen m).2.2,
    (daughterFraction_heterozygousQueen m).1, (daughterFraction_heterozygousQueen m).2.1,
    (daughterFraction_heterozygousQueen m).2.2, (daughterFraction_mutantQueen m).1,
    (daughterFraction_mutantQueen m).2.1, (daughterFraction_mutantQueen m).2.2]
  refine ⟨?_, ?_, fun hm => ?_⟩
  · simp only [reduceCtorEq, ↓reduceIte, add_zero, mul_one]
    rw [← add_div, sub_add_cancel, div_self hn, div_one]
    field_simp
    ring
  · simp only [reduceCtorEq, ↓reduceIte, add_zero, mul_one]
    have hd : (n - m : ℝ) / (2 * n) + 1 / 2 = (2 * n - m) / (2 * n) := by
      field_simp
      ring
    rw [hd]
    field_simp
    ring
  · have hnm : (n - m : ℝ) ≠ 0 := by
      have : (m : ℝ) < n := by exact_mod_cast hm
      linarith
    simp
    field_simp

/-- **The drones under recessive sterility.** For $n \ge 1$ matings and every $p$, the fraction
of $A$ drones is $(2n - m + m p_0)/(2n)$ in $AA,m$ colonies,
$(n(3 - p) - m(2 - p))/(2(2n - m))$ with $p = p_{m/(2n)}$ in $Aa,m$ colonies, and, if
$p_1 = 1$, $(1 - p_{m/n})/2$ in $aa,m$ colonies.

Source: J. W. Olejarz, B. Allen, C. Veller and M. A. Nowak, *The evolution of non-reproductive
workers in insect colonies with haplodiploid genetics*, eLife 4 (2015) e08918, Materials and
methods, Eq. (15), where these fractions multiply $r_z X_{G,m}$ in $y_A$ (Eq. (9) with $k = 1$),
stated there for a fraction $p_z \in [0, 1]$ with $p_1 = 1$ (Model); derived here for every $p$,
with $p_1 = 1$ assumed only in $aa,m$ colonies. -/
theorem droneFraction_recessive (p : ℝ → ℝ) (m : Fin (n + 1)) :
    droneFraction .recessive p n (.AA, m) .A = (2 * n - m + m * p 0) / (2 * n) ∧
      droneFraction .recessive p n (.Aa, m) .A =
        (n * (3 - p (m / (2 * n))) - m * (2 - p (m / (2 * n)))) / (2 * (2 * n - m)) ∧
      (p 1 = 1 → droneFraction .recessive p n (.aa, m) .A = (1 - p (m / n)) / 2) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast Fin.is_le m
  have h2 : (2 * n - m : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by positivity
    linarith
  have hw := workerSonFraction_recessive m
  refine ⟨?_, ?_, fun hp => ?_⟩
  · rw [droneFraction, (sterileFraction_recessive m).1, hw.1, transmit_toReal]
    simp [Genotype.alleles]
    field_simp
    ring
  · rw [droneFraction, (sterileFraction_recessive m).2.1, hw.2.1, transmit_toReal]
    simp [Genotype.alleles]
    field_simp
    ring
  · rw [droneFraction, (sterileFraction_recessive m).2.2, transmit_toReal]
    simp only [Genotype.alleles]
    rcases (Fin.is_le m).lt_or_eq with hm | hm
    · rw [hw.2.2 hm]
      simp
      ring
    · have hm' : (m : ℝ) = n := by exact_mod_cast hm
      rw [hm', div_self hn, hp]
      simp

/-! ### Mating and the total number of colonies -/

omit [NeZero n] in
/-- **The founding of colonies is binomial.** If $y_A + y_a > 0$ and $q = y_a/(y_A + y_a)$ is
the fraction of drones that carry $a$, the rate $\binom{n}{m} x_G y_A^{n-m} y_a^m$ at which
gynes of genotype $G$ found $G,m$ colonies is $x_G (y_A + y_a)^n$ times the mass that the
binomial law $\mathrm{Bin}(n, q)$ (`binomialProbMeasure n q`) gives to $m$: that is,
`colonyField n c x y X (G, m)` equals $x_G (y_A + y_a)^n$ times that mass, minus
`deathRate n c x y * X (G, m)`.

Source: J. W. Olejarz, B. Allen, C. Veller and M. A. Nowak, *The evolution of non-reproductive
workers in insect colonies with haplodiploid genetics*, eLife 4 (2015) e08918, Materials and
methods, "Description of the model", Eq. (5) and the remark that the binomial coefficient
counts the orders in which a female can mate with $m$ males carrying $a$ out of $n$ matings,
stated there for numbers of gynes and drones; the binomial reading is derived here, for all real
$c$, $x$ and $X$ and drone numbers with $y_A + y_a > 0$ and $y_a/(y_A + y_a) \in [0, 1]$. -/
theorem colonyField_eq_binomialProbMeasure (c : ℝ) (x : Genotype → ℝ) (y : Allele → ℝ)
    (X : Colony n → ℝ) (i : Colony n) (hy : 0 < y .A + y .a) (q : unitInterval)
    (hq : (q : ℝ) = y .a / (y .A + y .a)) :
    colonyField n c x y X i = x i.1 * (y .A + y .a) ^ n *
      (binomialProbMeasure n q : Measure ℝ).real {((i.2 : ℕ) : ℝ)} - deathRate n c x y * X i := by
  have hm : (i.2 : ℕ) ≤ n := Fin.is_le i.2
  have hS : y .A + y .a ≠ 0 := hy.ne'
  have hmass : (binomialProbMeasure n q : Measure ℝ).real {((i.2 : ℕ) : ℝ)} =
      (n.choose i.2) * (q : ℝ) ^ (i.2 : ℕ) * (1 - (q : ℝ)) ^ (n - i.2) :=
    ProbabilityTheory.map_cast_binomial_real_singleton n i.2 q
  have h1q : 1 - (q : ℝ) = y .A / (y .A + y .a) := by
    rw [hq]
    field_simp
    ring
  rw [colonyField, hmass, h1q, hq, div_pow, div_pow]
  have hpow : (y .A + y .a) ^ n = (y .A + y .a) ^ (i.2 : ℕ) * (y .A + y .a) ^ (n - i.2) := by
    rw [← pow_add, Nat.add_sub_cancel' hm]
  rw [hpow]
  field_simp

omit [NeZero n] in
private theorem sum_colonyField (c : ℝ) (x : Genotype → ℝ) (y : Allele → ℝ) (X : Colony n → ℝ) :
    ∑ i, colonyField n c x y X i =
      (x .AA + x .Aa + x .aa) * (y .A + y .a) ^ n * (1 - (∑ i, X i) / c) := by
  have hbin : ∑ m : Fin (n + 1), (n.choose m : ℝ) * y .A ^ (n - m) * y .a ^ (m : ℕ) =
      (y .A + y .a) ^ n := by
    rw [add_comm (y .A), add_pow, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  simp only [colonyField, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_colony]
  have : ∀ m : Fin (n + 1),
      (n.choose m : ℝ) * x .AA * y .A ^ (n - m) * y .a ^ (m : ℕ) +
        (n.choose m : ℝ) * x .Aa * y .A ^ (n - m) * y .a ^ (m : ℕ) +
        (n.choose m : ℝ) * x .aa * y .A ^ (n - m) * y .a ^ (m : ℕ) =
      (x .AA + x .Aa + x .aa) * ((n.choose m : ℝ) * y .A ^ (n - m) * y .a ^ (m : ℕ)) := by
    intro m
    ring
  simp only [this, ← Finset.mul_sum, hbin, deathRate]
  ring

omit [NeZero n] in
/-- **The death rate keeps the total number of colonies at c.** If $c \ne 0$ and
$\sum_i X_i = c$, the colony vector field sums to $0$, for every $x$ and $y$.

Source: J. W. Olejarz, B. Allen, C. Veller and M. A. Nowak, *The evolution of non-reproductive
workers in insect colonies with haplodiploid genetics*, eLife 4 (2015) e08918, Materials and
methods, "Description of the model", Eqs. (5)–(7): $\phi$ is set to enforce the density
constraint $\sum X = c$, for numbers of colonies, gynes and drones and a total $c > 0$; derived
here for all real $x$, $y$ and $X$ and every $c \ne 0$. -/
theorem sum_colonyField_eq_zero {c : ℝ} (hc : c ≠ 0) (x : Genotype → ℝ) (y : Allele → ℝ)
    {X : Colony n → ℝ} (hX : ∑ i, X i = c) : ∑ i, colonyField n c x y X i = 0 := by
  rw [sum_colonyField, hX, div_self hc, sub_self, mul_zero]

/-- **The total number of colonies stays at c.** For $n \ge 1$ matings, either dominance $D$,
all $r$ and $p$, and $c \ne 0$: if `X : ℝ → Colony n → ℝ` solves $\dot X(t) = F(X(t))$ at all
times, where $F$ is `modelField D r p n c`, and $\sum_i X_i(t_0) = c$ at one time $t_0$, then
$\sum_i X_i(t) = c$ at every time $t$.

Source: J. W. Olejarz, B. Allen, C. Veller and M. A. Nowak, *The evolution of non-reproductive
workers in insect colonies with haplodiploid genetics*, eLife 4 (2015) e08918, Materials and
methods, "Description of the model", Eqs. (5)–(7): the total number of colonies is required to
be $c$ at all times, and $\phi$ is set to enforce it, for a total $c > 0$, a colony efficiency
$r_z$ with $r_0 = 1$ and a fraction $p_z \in [0, 1]$ with $p_1 = 1$; derived here for every $r$,
$p$ and $c \ne 0$, and every solution defined at all times. -/
theorem sum_eq_of_hasDerivAt_modelField (D : Dominance) (r p : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0)
    {X : ℝ → Colony n → ℝ} (hX : ∀ t, HasDerivAt X (modelField D r p n c (X t)) t) {t₀ : ℝ}
    (h₀ : ∑ i, X t₀ i = c) (t : ℝ) : ∑ i, X t i = c := by
  have hXc : Continuous X := continuous_iff_continuousAt.2 fun t => (hX t).continuousAt
  have hXi : ∀ i, Continuous fun t => X t i := fun i => (continuous_apply i).comp hXc
  -- the rate `a t = κ t / c` of the linear equation for `u = ∑ X - c`
  set a : ℝ → ℝ := fun t => (gyneNumber D r n (X t) .AA + gyneNumber D r n (X t) .Aa +
      gyneNumber D r n (X t) .aa) * (droneNumber D r p n (X t) .A +
      droneNumber D r p n (X t) .a) ^ n / c with ha_def
  have ha : Continuous a := by
    simp only [ha_def, gyneNumber, droneNumber]
    fun_prop
  set u : ℝ → ℝ := fun t => ∑ i, X t i - c with hu_def
  have hu : ∀ t, HasDerivAt u (-(a t * u t)) t := by
    intro t
    have hsum : HasDerivAt (fun t => ∑ i, X t i) (∑ i, modelField D r p n c (X t) i) t :=
      HasDerivAt.fun_sum fun i _ => hasDerivAt_pi.1 (hX t) i
    have hval : ∑ i, modelField D r p n c (X t) i = -(a t * u t) := by
      rw [modelField, sum_colonyField]
      simp only [ha_def, hu_def]
      field_simp
      ring
    rw [← hval]
    exact hsum.sub_const c
  -- the integrating factor `E t = exp (∫ a)` makes `u * E` constant
  set E : ℝ → ℝ := fun t => Real.exp (∫ s in t₀..t, a s) with hE_def
  have hE : ∀ t, HasDerivAt E (E t * a t) t := fun t =>
    (ha.integral_hasStrictDerivAt t₀ t).hasDerivAt.exp
  have hw : ∀ t, HasDerivAt (fun t => u t * E t) 0 t := by
    intro t
    have := (hu t).mul (hE t)
    convert this using 1
    ring
  have hconst := is_const_of_deriv_eq_zero (fun t => (hw t).differentiableAt)
    (fun t => (hw t).deriv) t t₀
  have hu₀ : u t₀ = 0 := by simp [hu_def, h₀]
  simp only [hu₀, zero_mul] at hconst
  have hEpos : E t ≠ 0 := (Real.exp_pos _).ne'
  have : u t = 0 := by
    rcases mul_eq_zero.1 hconst with h | h
    · exact h
    · exact absurd h hEpos
  simp only [hu_def] at this
  linarith

end Domains.Biology.PopulationGenetics.WorkerSterility
