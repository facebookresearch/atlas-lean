/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sym
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathlibExt.Analysis.ODE.InvariantRegions
import MathlibExt.Analysis.ODE.MaximalSolution

/-!
# Invasion condition for a homing gene drive

The deterministic model of a CRISPR homing gene drive of Noble, Olejarz, Esvelt, Church and
Nowak (2017, Materials and Methods): an infinite, randomly mating diploid population, one locus
with a finite set `α` of alleles, and genotypes the unordered pairs `g : Sym2 α`, with frequencies
`x g`. Genotype `g` has viability `f g` and produces a gamete carrying allele `c` with probability
`p g c`. Gametes carrying `c` are produced at the rate `F_c = ∑ g, p g c * f g * x g`
(`gameteRate`), all gametes at the rate `ψ = ∑ c, F_c`, and random union of gametes forms
zygotes of genotype `g` at the rate `Z_g = ∑ F_a * F_b` over the ordered pairs `(a, b)` with
`s(a, b) = g`, which is `F_a * F_a` for a homozygote `aa` and `2 * F_a * F_b` for a heterozygote
`ab` (`zygoteRate_mk`). The genotype frequencies evolve by `x' = field f p x`, that is
`x_g' = Z_g - ψ ^ 2 * x_g`, where `ψ ^ 2` is a density-dependent death rate: the total frequency
changes at the rate `ψ ^ 2 * (1 - ∑ g, x g)` (`sum_field`). `mendelian g c` is the Mendelian
gamete-production probability (the fraction of the two alleles of `g` that equal `c`), and for
genotype frequencies `x` (nonnegative, summing to `1`) `alleleFreq x c = ∑ g, mendelian g c * x g`
is the frequency of `c` among gene copies.

## Main result

`invasion_condition`: let `W ≠ D` be the wild-type and drive alleles, let the viabilities be
positive and each `p g` a probability vector on `α`, let every genotype that does not carry `D`,
and the drive homozygote `DD`, segregate in Mendelian fashion, and let `1 / 2 ≤ p_{WD,D}`; the
other drive heterozygotes `DA` may transmit their alleles with any probabilities. Write `x*` for
the drive-free state, in which every individual is `WW`, and
`λ = (2 * p_{WD,D} * f_{WD} - f_{WW}) * f_{WW}`. Then:

* `x*` is an equilibrium;
* `λ` is an eigenvalue of the derivative `L` of the vector field at `x*`, and the drive gamete
  rate `F_D` satisfies `F_D (L y) = λ * F_D y` for every `y`;
* along solutions that start in the nonnegative orthant and stay close to `x*`, the drive allele
  frequency grows at least at the exponential rate `λ - ε` from the initial drive gamete rate,
  and at most at the rate `λ + ε` from its initial value, for every `ε > 0` and up to a constant
  factor;
* if `2 * p_{WD,D} * f_{WD} > f_{WW}`, the drive-free state is unstable: there is `r > 0` such
  that from every population state within distance `r` of `x*` with a positive drive gamete rate
  starts a solution that leaves the closed ball of radius `r` about `x*`;
* if `2 * p_{WD,D} * f_{WD} < f_{WW}`, the drive allele frequency decays exponentially along
  solutions that start in the nonnegative orthant, as long as they stay close to `x*`.

The rate `λ` involves only `p_{WD,D}`, `f_{WD}` and `f_{WW}`. The hypotheses ask nothing of the
viabilities of genotypes carrying the other (resistant) alleles beyond positivity, nothing of the
drive heterozygotes other than `WD` beyond probability vectors, and nothing of how `WD` splits its
other gametes among `W` and the other alleles.

## Method

Under the hypotheses of `invasion_condition`, only drive carriers transmit the drive, and the
drive gamete rate then satisfies the exact identity `F_D' = G(x) * F_D` along solutions
(`gameteRate_field`), where
`G(x) = 2 * ∑ b, p_{Db,D} * f_{Db} * F_b - p_{DD,D} * f_{DD} * F_D - ψ ^ 2` (`driveGrowth`) is
continuous, with `G(x*) = λ` (`driveGrowth_driveFree`). For every `p` the drive allele frequency
`q` satisfies `q' = ψ * F_D - ψ ^ 2 * q` (`alleleFreq_field`). Solutions starting in the
nonnegative orthant stay there (`nonneg_of_solution`), and there `F_D ≤ 2 * M * q`, where `M` is
the greatest viability. Exponential bounds on `F_D` while the solution stays where `G` is close to
`λ` give the lower rate; for the upper rate, the positive part of `q - K * F_D` decays for a
suitable `K`, as `G + ψ ^ 2` is close to `λ + f_{WW} ^ 2 = 2 * p_{WD,D} * f_{WD} * f_{WW} > 0`.
The escape uses the maximal solutions of `ode_maximal_solution_exit_compact`
(`MathlibExt.Analysis.ODE.MaximalSolution`) and the boundedness of `F_D` near `x*`.
Differentiating the identity for `F_D` at `x*`, where `F_D` vanishes, gives the derivative
statement.

## Scope

The rate and decline statements bound solutions only while they stay within a fixed distance of
the drive-free state; whether they stay there, which also depends on the alleles other than `W`
and `D`, is not addressed. The stability of a resident drive against resistant alleles
(Noble et al., Eq. (2)) and the mechanistic model of the transmission probabilities are not
covered.

## References

* C. Noble, J. Olejarz, K. M. Esvelt, G. M. Church and M. A. Nowak, *Evolutionary dynamics of
  CRISPR gene drives*, Science Advances 3 (2017), e1601964, Results, Eq. (1), and Materials and
  Methods.
-/

@[expose] public noncomputable section

open Finset

namespace Domains.Biology.PopulationGenetics.HomingDrive

variable {α : Type*} [DecidableEq α]

/-- **Mendelian segregation in the homing-drive model.** `mendelian g c` is the probability that
an individual of genotype `g` transmits allele `c` under Mendelian segregation: the fraction of the
two alleles of `g` that equal `c`, that is
`mendelian s(a, b) c = ((if a = c then 1 else 0) + (if b = c then 1 else 0)) / 2`. -/
def mendelian (g : Sym2 α) (c : α) : ℝ :=
  Sym2.lift ⟨fun a b => ((if a = c then 1 else 0) + (if b = c then 1 else 0)) / 2,
    fun a b => by dsimp only; ring⟩ g

@[simp] theorem mendelian_mk (a b c : α) :
    mendelian s(a, b) c = ((if a = c then 1 else 0) + (if b = c then 1 else 0)) / 2 := rfl

theorem mendelian_diag (a c : α) : mendelian s(a, a) c = if a = c then 1 else 0 := by
  by_cases h : a = c <;> simp [h]

theorem mendelian_nonneg (g : Sym2 α) (c : α) : 0 ≤ mendelian g c := by
  induction g using Sym2.inductionOn with
  | hf a b => simp only [mendelian_mk]; positivity

theorem mendelian_eq_zero {g : Sym2 α} {c : α} (h : c ∉ g) : mendelian g c = 0 := by
  induction g using Sym2.inductionOn with
  | hf a b =>
    simp only [Sym2.mem_iff, not_or] at h
    simp [mendelian_mk, Ne.symm h.1, Ne.symm h.2]

theorem mendelian_het {a b : α} (h : a ≠ b) : mendelian s(a, b) b = 1 / 2 := by
  simp [mendelian_mk, h]

variable [Fintype α]

theorem sum_mendelian (g : Sym2 α) : ∑ c, mendelian g c = 1 := by
  induction g using Sym2.inductionOn with
  | hf a b =>
    simp only [mendelian_mk, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    norm_num

/-- **Gamete production rates of the homing-drive model.** For genotype viabilities `f`,
gamete-production probabilities `p` (`p g c` is the probability that an individual of genotype
`g` produces a gamete carrying allele `c`) and genotype frequencies `x`,
`gameteRate f p x c = ∑ g, p g c * f g * x g` is the rate `F_c` at which gametes carrying allele
`c` are produced (Noble et al. 2017, Materials and Methods). -/
def gameteRate (f : Sym2 α → ℝ) (p : Sym2 α → α → ℝ) (x : Sym2 α → ℝ) (c : α) : ℝ :=
  ∑ g, p g c * f g * x g

-- The total gamete production rate `ψ = ∑ c, F_c`.
def totalRate (f : Sym2 α → ℝ) (p : Sym2 α → α → ℝ) (x : Sym2 α → ℝ) : ℝ :=
  ∑ c, gameteRate f p x c

-- The rate at which random union of gametes produced at the rates `F` forms zygotes of genotype
-- `g`: the sum of `F a * F b` over the ordered pairs `(a, b)` of alleles with `s(a, b) = g`.
def zygoteRate (F : α → ℝ) (g : Sym2 α) : ℝ :=
  ∑ ab ∈ (univ : Finset (α × α)).filter (fun ab => s(ab.1, ab.2) = g), F ab.1 * F ab.2

/-- **Vector field of the homing-drive model.** The genotype frequencies `x : Sym2 α → ℝ` of the
model of Noble et al. (2017, Materials and Methods) evolve by `x' = field f p x`, where
`field f p x g = Z_g - ψ ^ 2 * x g`. Here `F = gameteRate f p x` gives the gamete production
rates, `ψ = ∑ c, F c` is the total gamete production rate, so that `ψ ^ 2` is a density-dependent
death rate, and `Z_g` is the sum of `F a * F b` over the ordered pairs `(a, b)` of alleles with
`s(a, b) = g`, the rate at which random union of gametes forms zygotes of genotype `g`. -/
def field (f : Sym2 α → ℝ) (p : Sym2 α → α → ℝ) (x : Sym2 α → ℝ) (g : Sym2 α) : ℝ :=
  zygoteRate (gameteRate f p x) g - totalRate f p x ^ 2 * x g

-- The drive-free state: every individual has genotype `WW`.
def driveFree (W : α) : Sym2 α → ℝ := Pi.single s(W, W) 1

/-- **Allele frequencies in the homing-drive model.** For genotype frequencies `x`,
`alleleFreq x c = ∑ g, mendelian g c * x g`: each genotype contributes its frequency times the
fraction of its two alleles that equal `c`. When `x` is nonnegative and sums to `1`, this is the
frequency of allele `c` among the gene copies of the population. -/
def alleleFreq (x : Sym2 α → ℝ) (c : α) : ℝ := ∑ g, mendelian g c * x g

-- The per-capita growth rate of drive gamete production (`gameteRate_field`).
def driveGrowth (f : Sym2 α → ℝ) (p : Sym2 α → α → ℝ) (D : α) (x : Sym2 α → ℝ) : ℝ :=
  2 * ∑ b, p s(D, b) D * f s(D, b) * gameteRate f p x b
    - p s(D, D) D * f s(D, D) * gameteRate f p x D - totalRate f p x ^ 2

-- Weighted sums of zygote rates are sums over ordered gamete pairs.
theorem sum_mul_zygoteRate (w : Sym2 α → ℝ) (F : α → ℝ) :
    ∑ g, w g * zygoteRate F g = ∑ a, ∑ b, w s(a, b) * (F a * F b) := by
  simp only [zygoteRate, Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  rw [← Finset.sum_fiberwise (univ : Finset (α × α)) (fun ab => s(ab.1, ab.2))
    (fun ab => w s(ab.1, ab.2) * (F ab.1 * F ab.2))]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun ab hab => ?_
  rw [(Finset.mem_filter.1 hab).2]

-- Zygotes form at the rate `F_a * F_a` for a homozygote and `2 * F_a * F_b` for a heterozygote.
theorem zygoteRate_mk (F : α → ℝ) (a b : α) :
    zygoteRate F s(a, b) = if a = b then F a * F b else 2 * (F a * F b) := by
  unfold zygoteRate
  have hfilter : (univ.filter fun cd : α × α => s(cd.1, cd.2) = s(a, b)) = {(a, b), (b, a)} := by
    ext ⟨c, d⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
  rw [hfilter]
  split_ifs with h
  · subst h
    simp
  · rw [Finset.sum_pair (by simp [h])]
    ring

-- If only drive carriers transmit the drive, the drive gamete rate changes at the rate
-- `driveGrowth f p D x * F_D` along the vector field.
theorem gameteRate_field (f : Sym2 α → ℝ) (p : Sym2 α → α → ℝ) {D : α}
    (hD : ∀ g, D ∉ g → p g D = 0) (x : Sym2 α → ℝ) :
    gameteRate f p (field f p x) D = driveGrowth f p D x * gameteRate f p x D := by
  set F := gameteRate f p x
  set w : Sym2 α → ℝ := fun g => p g D * f g
  -- only pairs of gametes with a drive allele form drive carriers
  have hw : ∀ a b, w s(a, b) = ((if a = D then 1 else 0) + (if b = D then 1 else 0)
      - (if a = D then 1 else 0) * (if b = D then 1 else 0)) * w s(a, b) := by
    intro a b
    by_cases ha : a = D <;> by_cases hb : b = D
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
    · have : D ∉ s(a, b) := by simp [Sym2.mem_iff, Ne.symm ha, Ne.symm hb]
      simp [w, hD _ this]
  have hsum : ∑ g, w g * zygoteRate F g = F D * (2 * ∑ b, w s(D, b) * F b - w s(D, D) * F D) := by
    rw [sum_mul_zygoteRate]
    have h1 : ∑ a, ∑ b, w s(a, b) * (F a * F b) = ∑ a, ∑ b,
        ((if a = D then 1 else 0) * (w s(a, b) * (F a * F b))
          + (if b = D then 1 else 0) * (w s(a, b) * (F a * F b))
          - (if a = D then 1 else 0) * ((if b = D then 1 else 0) * (w s(a, b) * (F a * F b)))) :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        conv_lhs => rw [hw a b]
        ring
    rw [h1]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [Finset.sum_comm
      (f := fun a b => (if a = D then (1 : ℝ) else 0) * (w s(a, b) * (F a * F b)))]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h3 : (∑ a, ∑ b, if a = D then (if b = D then w s(a, b) * (F a * F b) else 0) else 0)
        = w s(D, D) * (F D * F D) := by
      rw [Fintype.sum_eq_single D (fun a ha => by simp [ha])]
      simp
    rw [h3, ← Finset.sum_add_distrib, mul_sub, Finset.mul_sum]
    congr 1
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by
        rw [show s(b, D) = s(D, b) from Sym2.eq_swap]; ring
    · ring
  have hlin : ∑ g, p g D * f g * (totalRate f p x ^ 2 * x g) = totalRate f p x ^ 2 * F D := by
    simp only [F, gameteRate, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by ring
  have hmain : gameteRate f p (field f p x) D
      = ∑ g, w g * zygoteRate F g - totalRate f p x ^ 2 * F D := by
    rw [← hlin]
    simp only [gameteRate, field, mul_sub, Finset.sum_sub_distrib, w, F]
  rw [hmain, hsum, driveGrowth]
  simp only [w, F]
  ring

-- For every `p`, the drive allele frequency changes at the rate `ψ * F_D - ψ ^ 2 * q`.
theorem alleleFreq_field (f : Sym2 α → ℝ) (p : Sym2 α → α → ℝ) (x : Sym2 α → ℝ) (D : α) :
    alleleFreq (field f p x) D
      = totalRate f p x * gameteRate f p x D - totalRate f p x ^ 2 * alleleFreq x D := by
  have h1 : ∀ F : α → ℝ, ∑ g, mendelian g D * zygoteRate F g = F D * ∑ b, F b := by
    intro F
    rw [sum_mul_zygoteRate]
    have key : ∀ a b : α, mendelian s(a, b) D * (F a * F b)
        = (if a = D then F a * F b / 2 else 0) + (if b = D then F a * F b / 2 else 0) := by
      intro a b
      simp only [mendelian_mk]
      split_ifs <;> ring
    simp only [key, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hA : (∑ a, ∑ b, if a = D then F a * F b / 2 else 0) = ∑ b, F D * F b / 2 := by
      rw [Fintype.sum_eq_single D (fun a ha => by simp [ha])]
      simp
    rw [hA, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∑ g, mendelian g D * (totalRate f p x ^ 2 * x g)
      = totalRate f p x ^ 2 * ∑ g, mendelian g D * x g := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by ring
  simp only [alleleFreq, field, mul_sub, Finset.sum_sub_distrib]
  rw [h1, h2, totalRate]
  ring

/-! ### The drive-free state -/

theorem gameteRate_driveFree (f : Sym2 α → ℝ) (p : Sym2 α → α → ℝ) (W c : α) :
    gameteRate f p (driveFree W) c = p s(W, W) c * f s(W, W) := by
  simp [gameteRate, driveFree, Pi.single_apply]

theorem totalRate_driveFree (f : Sym2 α → ℝ) (p : Sym2 α → α → ℝ) (W : α)
    (hp1 : ∀ g, ∑ c, p g c = 1) : totalRate f p (driveFree W) = f s(W, W) := by
  simp [totalRate, gameteRate_driveFree, ← Finset.sum_mul, hp1]

theorem zygoteRate_ite (W : α) (v : ℝ) (g : Sym2 α) :
    zygoteRate (fun c => if W = c then v else 0) g = if s(W, W) = g then v ^ 2 else 0 := by
  unfold zygoteRate
  by_cases hg : s(W, W) = g
  · simp only [hg, ite_true]
    rw [Finset.sum_eq_single_of_mem (W, W) (by simp [hg])]
    · simp [sq]
    · rintro ⟨a, b⟩ _ hab
      by_cases ha : W = a
      · have hb : W ≠ b := fun hb => hab (by subst ha; subst hb; rfl)
        simp [hb]
      · simp [ha]
  · simp only [hg, ite_false]
    refine Finset.sum_eq_zero fun ab hab => ?_
    rcases ab with ⟨a, b⟩
    simp only [Finset.mem_filter] at hab
    by_cases ha : W = a
    · by_cases hb : W = b
      · subst ha; subst hb; exact absurd hab.2 hg
      · simp [hb]
    · simp [ha]

theorem field_driveFree (f : Sym2 α → ℝ) (p : Sym2 α → α → ℝ) (W : α)
    (hp1 : ∀ g, ∑ c, p g c = 1) (hWW : ∀ c, p s(W, W) c = mendelian s(W, W) c) :
    field f p (driveFree W) = 0 := by
  have hF : gameteRate f p (driveFree W) = fun c => if W = c then f s(W, W) else 0 := by
    funext c
    rw [gameteRate_driveFree, hWW, mendelian_diag]
    split_ifs <;> simp
  funext g
  simp only [field, hF, zygoteRate_ite, totalRate_driveFree f p W hp1, Pi.zero_apply]
  simp only [driveFree, Pi.single_apply]
  by_cases hg : g = s(W, W)
  · simp [hg]
  · simp [hg, Ne.symm hg]

theorem driveGrowth_driveFree (f : Sym2 α → ℝ) (p : Sym2 α → α → ℝ) {W D : α} (hWD : W ≠ D)
    (hp1 : ∀ g, ∑ c, p g c = 1) (hWW : ∀ c, p s(W, W) c = mendelian s(W, W) c) :
    driveGrowth f p D (driveFree W)
      = (2 * p s(W, D) D * f s(W, D) - f s(W, W)) * f s(W, W) := by
  simp only [driveGrowth, gameteRate_driveFree, hWW, mendelian_diag, totalRate_driveFree f p W hp1,
    hWD, ite_false]
  simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  rw [Sym2.eq_swap]
  ring

/-! ### Conservation and positivity -/

theorem sum_zygoteRate (F : α → ℝ) : ∑ g, zygoteRate F g = (∑ c, F c) ^ 2 := by
  have := sum_mul_zygoteRate (fun _ => (1 : ℝ)) F
  simp only [one_mul] at this
  rw [this, sq, Finset.sum_mul_sum]

theorem sum_field (f : Sym2 α → ℝ) (p : Sym2 α → α → ℝ) (x : Sym2 α → ℝ) :
    ∑ g, field f p x g = totalRate f p x ^ 2 * (1 - ∑ g, x g) := by
  simp only [field, Finset.sum_sub_distrib, sum_zygoteRate, ← Finset.mul_sum, totalRate]
  ring

omit [DecidableEq α] in
theorem gameteRate_nonneg {f : Sym2 α → ℝ} {p : Sym2 α → α → ℝ} (hf : ∀ g, 0 ≤ f g)
    (hp0 : ∀ g c, 0 ≤ p g c) {x : Sym2 α → ℝ} (hx : ∀ g, 0 ≤ x g) (c : α) :
    0 ≤ gameteRate f p x c :=
  Finset.sum_nonneg fun g _ => mul_nonneg (mul_nonneg (hp0 g c) (hf g)) (hx g)

theorem zygoteRate_nonneg {F : α → ℝ} (hF : ∀ c, 0 ≤ F c) (g : Sym2 α) : 0 ≤ zygoteRate F g :=
  Finset.sum_nonneg fun ab _ => mul_nonneg (hF ab.1) (hF ab.2)

theorem field_nonneg_of_eq_zero {f : Sym2 α → ℝ} {p : Sym2 α → α → ℝ} (hf : ∀ g, 0 ≤ f g)
    (hp0 : ∀ g c, 0 ≤ p g c) {y : Sym2 α → ℝ} (hy : ∀ g, 0 ≤ y g) {g : Sym2 α} (hg : y g = 0) :
    0 ≤ field f p y g := by
  simp only [field, hg, mul_zero, sub_zero]
  exact zygoteRate_nonneg (gameteRate_nonneg hf hp0 hy) g

/-! ### Smoothness -/

theorem contDiff_field (f : Sym2 α → ℝ) (p : Sym2 α → α → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (field f p) := by
  refine contDiff_pi.2 fun g => ?_
  unfold field zygoteRate totalRate gameteRate
  fun_prop

omit [DecidableEq α] in
theorem continuous_driveGrowth (f : Sym2 α → ℝ) (p : Sym2 α → α → ℝ) (D : α) :
    Continuous (driveGrowth f p D) := by
  unfold driveGrowth totalRate gameteRate
  fun_prop

omit [DecidableEq α] in
theorem hasDerivAt_gameteRate (f : Sym2 α → ℝ) (p : Sym2 α → α → ℝ) {x : ℝ → Sym2 α → ℝ}
    {x' : Sym2 α → ℝ} {t : ℝ} (hx : HasDerivAt x x' t) (c : α) :
    HasDerivAt (fun s => gameteRate f p (x s) c) (gameteRate f p x' c) t := by
  unfold gameteRate
  exact HasDerivAt.fun_sum fun g _ => (hasDerivAt_pi.1 hx g).const_mul _

omit [DecidableEq α] in
theorem continuous_totalRate (f : Sym2 α → ℝ) (p : Sym2 α → α → ℝ) :
    Continuous (totalRate f p) := by
  unfold totalRate gameteRate
  fun_prop

theorem hasDerivAt_alleleFreq {x : ℝ → Sym2 α → ℝ} {x' : Sym2 α → ℝ} {t : ℝ}
    (hx : HasDerivAt x x' t) (c : α) :
    HasDerivAt (fun s => alleleFreq (x s) c) (alleleFreq x' c) t := by
  unfold alleleFreq
  exact HasDerivAt.fun_sum fun g _ => (hasDerivAt_pi.1 hx g).const_mul _

theorem alleleFreq_nonneg {x : Sym2 α → ℝ} (hx : ∀ g, 0 ≤ x g) (c : α) : 0 ≤ alleleFreq x c :=
  Finset.sum_nonneg fun g _ => mul_nonneg (mendelian_nonneg g c) (hx g)

/-! ### Drive gamete production and the drive allele frequency -/

-- With viabilities in `[0, M]` and `p g D ≤ 2 * mendelian g D`, the drive gamete rate is at most
-- `2 * M` times the drive allele frequency on the nonnegative orthant.
theorem gameteRate_le_alleleFreq {f : Sym2 α → ℝ} {p : Sym2 α → α → ℝ} {D : α}
    {M : ℝ} (hM : ∀ g, f g ≤ M) (hf : ∀ g, 0 ≤ f g) (hp : ∀ g, p g D ≤ 2 * mendelian g D)
    {y : Sym2 α → ℝ} (hy : ∀ g, 0 ≤ y g) : gameteRate f p y D ≤ 2 * M * alleleFreq y D := by
  unfold alleleFreq gameteRate
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ => ?_
  calc p g D * f g * y g ≤ 2 * mendelian g D * M * y g :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (hp g) (hM g) (hf g) (by have := mendelian_nonneg g D; positivity)) (hy g)
    _ = 2 * M * (mendelian g D * y g) := by ring

/-! ### Along solutions -/

-- The drive gamete rate along a solution obeys `u' = G u`.
theorem hasDerivAt_gameteRate_drive {f : Sym2 α → ℝ} {p : Sym2 α → α → ℝ} {D : α}
    (hD : ∀ g, D ∉ g → p g D = 0) {x : ℝ → Sym2 α → ℝ} {t : ℝ}
    (hx : HasDerivAt x (field f p (x t)) t) :
    HasDerivAt (fun s => gameteRate f p (x s) D)
      (driveGrowth f p D (x t) * gameteRate f p (x t) D) t := by
  rw [← gameteRate_field f p hD]
  exact hasDerivAt_gameteRate f p hx D

-- Solutions starting in the nonnegative orthant stay there.
theorem nonneg_of_solution {f : Sym2 α → ℝ} {p : Sym2 α → α → ℝ} (hf : ∀ g, 0 ≤ f g)
    (hp0 : ∀ g c, 0 ≤ p g c) {x : ℝ → Sym2 α → ℝ} {T : ℝ}
    (hx : ∀ t ∈ Set.Icc 0 T, HasDerivAt x (field f p (x t)) t) (h0 : ∀ g, 0 ≤ x 0 g) :
    ∀ t ∈ Set.Icc 0 T, ∀ g, 0 ≤ x t g := by
  intro t ht g
  have hT : (0 : ℝ) ≤ T := ht.1.trans ht.2
  exact MetaMathlibExt.orthant_invariant_of_boundary_nonneg
    ((contDiff_field f p (n := 1)).locallyLipschitz)
    (fun y hy g hg => field_nonneg_of_eq_zero hf hp0 hy hg) (convex_Icc 0 T) hx
    ⟨le_rfl, hT⟩ h0 t ht ht.1 g

-- The total frequency is conserved along solutions starting with total `1`.
theorem sum_eq_one_of_solution (f : Sym2 α → ℝ) (p : Sym2 α → α → ℝ) {x : ℝ → Sym2 α → ℝ} {T : ℝ}
    (hx : ∀ t ∈ Set.Icc 0 T, HasDerivAt x (field f p (x t)) t) (h0 : ∑ g, x 0 g = 1) :
    ∀ t ∈ Set.Icc 0 T, ∑ g, x t g = 1 := by
  set z : ℝ → ℝ := fun t => (∑ g, x t g - 1) ^ 2
  have hz : ∀ t ∈ Set.Icc 0 T, HasDerivAt z
      (2 * (∑ g, x t g - 1) * (totalRate f p (x t) ^ 2 * (1 - ∑ g, x t g))) t := by
    intro t ht
    have hs : HasDerivAt (fun s => ∑ g, x s g) (∑ g, field f p (x t) g) t :=
      HasDerivAt.fun_sum fun g _ => hasDerivAt_pi.1 (hx t ht) g
    rw [sum_field] at hs
    have := (hs.sub_const 1).fun_pow 2
    simpa [z] using this
  have hanti : AntitoneOn z (Set.Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun t ht => (hz t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hz t (interior_subset ht)).hasDerivWithinAt) fun t _ => ?_
    nlinarith [sq_nonneg (totalRate f p (x t)), sq_nonneg (∑ g, x t g - 1),
      mul_nonneg (sq_nonneg (totalRate f p (x t))) (sq_nonneg (∑ g, x t g - 1))]
  intro t ht
  have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hle := hanti h0T ht ht.1
  have hz0 : z 0 = 0 := by simp [z, h0]
  have : (∑ g, x t g - 1) ^ 2 = 0 := le_antisymm (hz0 ▸ hle) (sq_nonneg _)
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith

-- `t ↦ u t * exp (-(a * t))` has derivative `(G - a) u exp (-(a t))` along a solution.
theorem hasDerivAt_gameteRate_mul_exp {f : Sym2 α → ℝ} {p : Sym2 α → α → ℝ} {D : α}
    (hD : ∀ g, D ∉ g → p g D = 0) {x : ℝ → Sym2 α → ℝ} {t : ℝ}
    (hx : HasDerivAt x (field f p (x t)) t) (a : ℝ) :
    HasDerivAt (fun s => gameteRate f p (x s) D * Real.exp (-(a * s)))
      ((driveGrowth f p D (x t) - a) * gameteRate f p (x t) D * Real.exp (-(a * t))) t := by
  have he : HasDerivAt (fun s => Real.exp (-(a * s))) (Real.exp (-(a * t)) * (-(a * 1))) t :=
    (((hasDerivAt_id t).const_mul a).neg).exp
  convert (hasDerivAt_gameteRate_drive hD hx).mul he using 1
  ring

-- Upper exponential bound for the drive gamete rate along a nonnegative solution.
theorem gameteRate_le_of_solution {f : Sym2 α → ℝ} {p : Sym2 α → α → ℝ} {D : α}
    (hf : ∀ g, 0 ≤ f g) (hp0 : ∀ g c, 0 ≤ p g c) (hD : ∀ g, D ∉ g → p g D = 0)
    {x : ℝ → Sym2 α → ℝ} {T : ℝ} (hx : ∀ t ∈ Set.Icc 0 T, HasDerivAt x (field f p (x t)) t)
    (h0 : ∀ g, 0 ≤ x 0 g) {b : ℝ} (hb : ∀ t ∈ Set.Icc 0 T, driveGrowth f p D (x t) ≤ b) :
    ∀ t ∈ Set.Icc 0 T, gameteRate f p (x t) D ≤ gameteRate f p (x 0) D * Real.exp (b * t) := by
  have hnn := nonneg_of_solution hf hp0 hx h0
  have hanti :
      AntitoneOn (fun s => gameteRate f p (x s) D * Real.exp (-(b * s))) (Set.Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun t ht => (hasDerivAt_gameteRate_mul_exp hD (hx t ht) b).continuousAt.continuousWithinAt)
      (fun t ht =>
        (hasDerivAt_gameteRate_mul_exp hD (hx t (interior_subset ht)) b).hasDerivWithinAt)
      fun t ht => ?_
    have ht' := interior_subset ht
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hb t ht'))
        (gameteRate_nonneg hf hp0 (hnn t ht') D)) (Real.exp_pos _).le
  intro t ht
  have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have := hanti h0T ht ht.1
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at this
  calc gameteRate f p (x t) D
      = gameteRate f p (x t) D * Real.exp (-(b * t)) * Real.exp (b * t) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ gameteRate f p (x 0) D * Real.exp (b * t) :=
        mul_le_mul_of_nonneg_right this (Real.exp_pos _).le

-- Lower exponential bound for the drive gamete rate along a nonnegative solution.
theorem le_gameteRate_of_solution {f : Sym2 α → ℝ} {p : Sym2 α → α → ℝ} {D : α}
    (hf : ∀ g, 0 ≤ f g) (hp0 : ∀ g c, 0 ≤ p g c) (hD : ∀ g, D ∉ g → p g D = 0)
    {x : ℝ → Sym2 α → ℝ} {T : ℝ} (hx : ∀ t ∈ Set.Icc 0 T, HasDerivAt x (field f p (x t)) t)
    (h0 : ∀ g, 0 ≤ x 0 g) {a : ℝ} (ha : ∀ t ∈ Set.Icc 0 T, a ≤ driveGrowth f p D (x t)) :
    ∀ t ∈ Set.Icc 0 T, gameteRate f p (x 0) D * Real.exp (a * t) ≤ gameteRate f p (x t) D := by
  have hnn := nonneg_of_solution hf hp0 hx h0
  have hmono :
      MonotoneOn (fun s => gameteRate f p (x s) D * Real.exp (-(a * s))) (Set.Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (fun t ht => (hasDerivAt_gameteRate_mul_exp hD (hx t ht) a).continuousAt.continuousWithinAt)
      (fun t ht =>
        (hasDerivAt_gameteRate_mul_exp hD (hx t (interior_subset ht)) a).hasDerivWithinAt)
      fun t ht => ?_
    have ht' := interior_subset ht
    exact mul_nonneg (mul_nonneg (sub_nonneg.2 (ha t ht'))
      (gameteRate_nonneg hf hp0 (hnn t ht') D)) (Real.exp_pos _).le
  intro t ht
  have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have := hmono h0T ht ht.1
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at this
  calc gameteRate f p (x 0) D * Real.exp (a * t)
      ≤ gameteRate f p (x t) D * Real.exp (-(a * t)) * Real.exp (a * t) :=
        mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    _ = gameteRate f p (x t) D := by rw [mul_assoc, ← Real.exp_add]; simp

-- `v ↦ max v 0 ^ 2` has derivative `2 * max v 0` at every `v`.
private theorem hasDerivAt_max_zero_sq (v : ℝ) :
    HasDerivAt (fun y : ℝ => max y 0 ^ 2) (2 * max v 0) v := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · have heq : (fun y : ℝ => max y 0 ^ 2) =ᶠ[nhds v] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hv] with y hy
      simp [max_eq_right (le_of_lt hy)]
    rw [max_eq_right hv.le, mul_zero]
    exact (hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq heq
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun h => ?_))
      |>.trans_isLittleO (Asymptotics.isLittleO_pow_id (n := 2) (by norm_num))
    rcases le_total h 0 with hh | hh
    · simp [max_eq_right hh, sq_nonneg]
    · simp [max_eq_left hh]
  · have heq : (fun y : ℝ => max y 0 ^ 2) =ᶠ[nhds v] fun y => y ^ 2 := by
      filter_upwards [Ioi_mem_nhds hv] with y hy
      rw [max_eq_left (le_of_lt hy)]
    rw [max_eq_left hv.le]
    exact ((hasDerivAt_pow 2 v).congr_of_eventuallyEq heq).congr_deriv (by norm_num)

-- Upper exponential bound for the drive allele frequency along a nonnegative solution. With
-- `q' = ψ * F_D - ψ ^ 2 * q` and `F_D' = G * F_D`, the positive part of `w = q - K * F_D`
-- decays at the rate `a` when `ψ ≤ K * (G + ψ ^ 2)` and `-a ≤ ψ ^ 2`, while `F_D` grows at most
-- at the rate `b ≥ a`.
theorem alleleFreq_le_of_solution {f : Sym2 α → ℝ} {p : Sym2 α → α → ℝ} {D : α}
    (hf : ∀ g, 0 ≤ f g) (hp0 : ∀ g c, 0 ≤ p g c) (hD : ∀ g, D ∉ g → p g D = 0)
    (hup : ∀ g, p g D ≤ 2 * mendelian g D) {M : ℝ} (hM : ∀ g, f g ≤ M)
    {x : ℝ → Sym2 α → ℝ} {T : ℝ} (hx : ∀ t ∈ Set.Icc 0 T, HasDerivAt x (field f p (x t)) t)
    (h0 : ∀ g, 0 ≤ x 0 g) {a b K : ℝ} (hK : 0 ≤ K) (hab : a ≤ b)
    (hψ : ∀ t ∈ Set.Icc 0 T, -a ≤ totalRate f p (x t) ^ 2)
    (hcoef : ∀ t ∈ Set.Icc 0 T,
      totalRate f p (x t) ≤ K * (driveGrowth f p D (x t) + totalRate f p (x t) ^ 2))
    (hb : ∀ t ∈ Set.Icc 0 T, driveGrowth f p D (x t) ≤ b) :
    ∀ t ∈ Set.Icc 0 T,
      alleleFreq (x t) D ≤ (1 + 2 * M * K) * alleleFreq (x 0) D * Real.exp (b * t) := by
  have hnn := nonneg_of_solution hf hp0 hx h0
  set u : ℝ → ℝ := fun s => gameteRate f p (x s) D with hu
  set q : ℝ → ℝ := fun s => alleleFreq (x s) D with hq
  set w : ℝ → ℝ := fun s => q s - K * u s with hw
  have hu' : ∀ s ∈ Set.Icc 0 T, HasDerivAt u (driveGrowth f p D (x s) * u s) s :=
    fun s hs => hasDerivAt_gameteRate_drive hD (hx s hs)
  have hq' : ∀ s ∈ Set.Icc 0 T, HasDerivAt q
      (totalRate f p (x s) * u s - totalRate f p (x s) ^ 2 * q s) s := by
    intro s hs
    have := hasDerivAt_alleleFreq (hx s hs) D
    rwa [alleleFreq_field] at this
  have hw' : ∀ s ∈ Set.Icc 0 T, HasDerivAt w
      (totalRate f p (x s) * u s - totalRate f p (x s) ^ 2 * q s
        - K * (driveGrowth f p D (x s) * u s)) s :=
    fun s hs => (hq' s hs).sub ((hu' s hs).const_mul K)
  set Φ : ℝ → ℝ := fun s => max (w s) 0 ^ 2 * Real.exp (-(2 * a * s)) with hΦ
  have hΦ' : ∀ s ∈ Set.Icc 0 T, HasDerivAt Φ
      (2 * max (w s) 0 * (totalRate f p (x s) * u s - totalRate f p (x s) ^ 2 * q s
          - K * (driveGrowth f p D (x s) * u s)) * Real.exp (-(2 * a * s))
        + max (w s) 0 ^ 2 * (Real.exp (-(2 * a * s)) * (-(2 * a * 1)))) s := by
    intro s hs
    have h1 := (hasDerivAt_max_zero_sq (w s)).comp s (hw' s hs)
    have h2 : HasDerivAt (fun s => Real.exp (-(2 * a * s)))
        (Real.exp (-(2 * a * s)) * (-(2 * a * 1))) s :=
      (((hasDerivAt_id s).const_mul (2 * a)).neg).exp
    exact h1.mul h2
  have hanti : AntitoneOn Φ (Set.Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun s hs => (hΦ' s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hΦ' s (interior_subset hs)).hasDerivWithinAt) fun s hs => ?_
    have hs' := interior_subset hs
    set P := max (w s) 0
    set ψ := totalRate f p (x s)
    set G := driveGrowth f p D (x s)
    have hP : 0 ≤ P := le_max_right _ _
    have hPw : P * w s = P ^ 2 := by
      rcases le_total (w s) 0 with h | h
      · simp [P, max_eq_right h]
      · simp [P, max_eq_left h, sq]
    have huS : 0 ≤ u s := gameteRate_nonneg hf hp0 (hnn s hs') D
    have hcoef' : ψ - K * (G + ψ ^ 2) ≤ 0 := by linarith [hcoef s hs']
    have hqw : q s = w s + K * u s := by simp only [w]; ring
    have key : P * (ψ * u s - ψ ^ 2 * q s - K * (G * u s))
        = -(ψ ^ 2) * P ^ 2 + P * ((ψ - K * (G + ψ ^ 2)) * u s) := by
      rw [hqw, ← hPw]; ring
    have hneg : P * ((ψ - K * (G + ψ ^ 2)) * u s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hP (mul_nonpos_of_nonpos_of_nonneg hcoef' huS)
    have hsq : -(ψ ^ 2) * P ^ 2 ≤ a * P ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [hψ s hs']) (sq_nonneg P)
    have hE := Real.exp_pos (-(2 * a * s))
    have : 2 * P * (ψ * u s - ψ ^ 2 * q s - K * (G * u s)) - 2 * a * P ^ 2 ≤ 0 := by
      nlinarith [key, hneg, hsq]
    nlinarith [this, hE]
  intro t ht
  have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hΦt := hanti h0T ht ht.1
  simp only [hΦ, mul_zero, neg_zero, Real.exp_zero, mul_one] at hΦt
  -- the positive part of `w` decays at the rate `a`
  have hw0 : max (w 0) 0 ≤ q 0 := by
    refine max_le ?_ (alleleFreq_nonneg h0 D)
    have : 0 ≤ K * u 0 := mul_nonneg hK (gameteRate_nonneg hf hp0 h0 D)
    simp only [w]; linarith
  have hwt : max (w t) 0 ≤ q 0 * Real.exp (a * t) := by
    have hE : Real.exp (-(2 * a * t)) * Real.exp (2 * a * t) = 1 := by
      rw [← Real.exp_add]; simp
    have h1 : max (w t) 0 ^ 2 ≤ max (w 0) 0 ^ 2 * Real.exp (2 * a * t) := by
      calc max (w t) 0 ^ 2 = max (w t) 0 ^ 2 * Real.exp (-(2 * a * t)) * Real.exp (2 * a * t) := by
            rw [mul_assoc, hE, mul_one]
        _ ≤ max (w 0) 0 ^ 2 * Real.exp (2 * a * t) :=
            mul_le_mul_of_nonneg_right hΦt (Real.exp_pos _).le
    have h2 : max (w 0) 0 ^ 2 * Real.exp (2 * a * t) = (max (w 0) 0 * Real.exp (a * t)) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    rw [h2] at h1
    have h3 := (pow_le_pow_iff_left₀ (le_max_right _ _)
      (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le) (by norm_num : (2 : ℕ) ≠ 0)).1 h1
    exact h3.trans (mul_le_mul_of_nonneg_right hw0 (Real.exp_pos _).le)
  have hut : u t ≤ u 0 * Real.exp (b * t) := gameteRate_le_of_solution hf hp0 hD hx h0 hb t ht
  have hu0 : u 0 ≤ 2 * M * q 0 := gameteRate_le_alleleFreq hM hf hup h0
  have hab' : Real.exp (a * t) ≤ Real.exp (b * t) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hab ht.1)
  have hq0 : 0 ≤ q 0 := alleleFreq_nonneg h0 D
  have hEb := (Real.exp_pos (b * t)).le
  calc alleleFreq (x t) D = w t + K * u t := by simp only [w, q]; ring
    _ ≤ max (w t) 0 + K * (u 0 * Real.exp (b * t)) :=
        add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left hut hK)
    _ ≤ q 0 * Real.exp (b * t) + K * (2 * M * q 0 * Real.exp (b * t)) :=
        add_le_add (hwt.trans (mul_le_mul_of_nonneg_left hab' hq0))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu0 hEb) hK)
    _ = (1 + 2 * M * K) * alleleFreq (x 0) D * Real.exp (b * t) := by simp only [q]; ring

/-! ### Escape from a neighbourhood of the drive-free state -/

omit [DecidableEq α] in
theorem continuous_gameteRate (f : Sym2 α → ℝ) (p : Sym2 α → α → ℝ) (c : α) :
    Continuous fun y => gameteRate f p y c := by
  unfold gameteRate
  fun_prop

-- The spacetime local Lipschitz hypothesis of `ode_maximal_solution_exit_compact` on `U = univ`.
theorem field_locallyLipschitz (f : Sym2 α → ℝ) (p : Sym2 α → α → ℝ) (q : ℝ × (Sym2 α → ℝ)) :
    ∃ C : NNReal, ∃ s ∈ nhds q, ∀ t : ℝ, ∀ x y : Sym2 α → ℝ,
      (t, x) ∈ s ∩ Set.univ → (t, y) ∈ s ∩ Set.univ →
        dist (Function.uncurry (fun _ : ℝ => field f p) (t, x))
          (Function.uncurry (fun _ : ℝ => field f p) (t, y)) ≤ C * dist x y := by
  obtain ⟨C, hC⟩ := ((contDiff_field f p (n := 1)).contDiffOn
    (s := Metric.closedBall q.2 1)).exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _)
    (isCompact_closedBall _ _)
  refine ⟨C, Set.univ ×ˢ Metric.closedBall q.2 1,
    prod_mem_nhds Filter.univ_mem (Metric.closedBall_mem_nhds _ one_pos), ?_⟩
  rintro t x y ⟨⟨-, hx⟩, -⟩ ⟨⟨-, hy⟩, -⟩
  exact hC.dist_le_mul x hx y hy

-- If the drive growth rate is at least `a > 0` on the closed ball of radius `r` about the
-- drive-free state, the solution from any nonnegative state producing drive gametes leaves it.
theorem exists_escape {f : Sym2 α → ℝ} {p : Sym2 α → α → ℝ} {W D : α} (hf : ∀ g, 0 ≤ f g)
    (hp0 : ∀ g c, 0 ≤ p g c) (hD : ∀ g, D ∉ g → p g D = 0) {r a : ℝ} (ha : 0 < a)
    (hG : ∀ y, ‖y - driveFree W‖ ≤ r → a ≤ driveGrowth f p D y)
    {x₀ : Sym2 α → ℝ} (hx₀ : ∀ g, 0 ≤ x₀ g) (hF₀ : 0 < gameteRate f p x₀ D) :
    ∃ T, 0 ≤ T ∧ ∃ x : ℝ → Sym2 α → ℝ, x 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 T, HasDerivAt x (field f p (x t)) t) ∧ r < ‖x T - driveFree W‖ := by
  obtain ⟨J, x, hx0, -, h0J, hJc, hxd, hexit⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact Set.univ
      (Function.uncurry (fun _ : ℝ => field f p)) 0 x₀ isOpen_univ trivial
      ((contDiff_field f p (n := 0)).continuous.comp continuous_snd).continuousOn
      fun q _ => field_locallyLipschitz f p q
  have hd : ∀ t ∈ J, HasDerivAt x (field f p (x t)) t := fun t ht => (hxd t ht).2
  have hsol : ∀ T ∈ J, 0 ≤ T → ∀ t ∈ Set.Icc 0 T, HasDerivAt x (field f p (x t)) t :=
    fun T hT _ t ht => hd t (hJc 0 h0J T hT ht)
  suffices h : ∃ T ∈ J, 0 ≤ T ∧ r < ‖x T - driveFree W‖ by
    obtain ⟨T, hTJ, hT0, hT⟩ := h
    exact ⟨T, hT0, x, hx0, hsol T hTJ hT0, hT⟩
  by_contra hcon
  push Not at hcon
  -- the drive gamete rate grows exponentially while the solution stays in the ball
  have hgrow : ∀ T ∈ J, 0 ≤ T →
      gameteRate f p x₀ D * Real.exp (a * T) ≤ gameteRate f p (x T) D := by
    intro T hTJ hT0
    have h := le_gameteRate_of_solution hf hp0 hD (hsol T hTJ hT0) (hx0 ▸ hx₀) (a := a)
      (fun t ht => hG _ (hcon t (hJc 0 h0J T hTJ ht) ht.1)) T ⟨hT0, le_rfl⟩
    rwa [hx0] at h
  -- but it is bounded on the ball
  obtain ⟨B, hB⟩ := (isCompact_closedBall (driveFree W) r).exists_bound_of_continuousOn
    (continuous_gameteRate f p D).continuousOn
  have hbound : ∀ T ∈ J, 0 ≤ T → gameteRate f p (x T) D ≤ B := by
    intro T hTJ hT0
    have hmem : x T ∈ Metric.closedBall (driveFree W) r := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hcon T hTJ hT0
    exact (le_abs_self _).trans (hB _ hmem)
  by_cases hglobal : Set.Ici 0 ⊆ J
  · set T := |B| / (gameteRate f p x₀ D * a) + 1
    have hT0 : 0 ≤ T := by positivity
    have h1 := (hgrow T (hglobal hT0) hT0).trans (hbound T (hglobal hT0) hT0)
    have h2 : gameteRate f p x₀ D * (a * T + 1) ≤ gameteRate f p x₀ D * Real.exp (a * T) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hF₀.le
    have h3 : gameteRate f p x₀ D * (a * T + 1) = |B| + gameteRate f p x₀ D * (a + 1) := by
      simp only [T]
      field_simp
      ring
    have h4 : 0 < gameteRate f p x₀ D * (a + 1) := by positivity
    linarith [le_abs_self B]
  · obtain ⟨T, hT0, hTJ⟩ := Set.not_subset.1 hglobal
    have hlt : ∀ t ∈ J, 0 ≤ t → t < T := by
      intro t ht ht0
      by_contra hle
      exact hTJ (hJc 0 h0J t ht ⟨hT0, not_lt.1 hle⟩)
    obtain ⟨⟨c, hcJ, hc⟩, -⟩ := hexit (Set.Icc 0 T ×ˢ Metric.closedBall (driveFree W) r)
      (isCompact_Icc.prod (isCompact_closedBall _ _)) (Set.subset_univ _)
    have htJ : max c 0 ∈ J := by rcases max_choice c 0 with h | h <;> rw [h] <;> assumption
    have ht0 : 0 ≤ max c 0 := le_max_right _ _
    refine hc (max c 0) htJ (le_max_left _ _) ⟨⟨ht0, (hlt _ htJ ht0).le⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hcon _ htJ ht0

/-! ### Linearization at the drive-free state -/

omit [DecidableEq α] in
theorem differentiable_driveGrowth (f : Sym2 α → ℝ) (p : Sym2 α → α → ℝ) (D : α) :
    Differentiable ℝ (driveGrowth f p D) := by
  unfold driveGrowth totalRate gameteRate
  fun_prop

-- The drive gamete rate `y ↦ ∑ g, p g D * f g * y g` as a continuous linear functional.
omit [DecidableEq α] in
theorem exists_clm_gameteRate (f : Sym2 α → ℝ) (p : Sym2 α → α → ℝ) (D : α) :
    ∃ φ : (Sym2 α → ℝ) →L[ℝ] ℝ, ∀ y, φ y = gameteRate f p y D := by
  refine ⟨∑ g, (p g D * f g) • ContinuousLinearMap.proj g, fun y => ?_⟩
  simp [gameteRate]

-- To first order at the drive-free state the drive gamete rate grows at the rate `G(x*)`.
theorem gameteRate_fderiv_field {f : Sym2 α → ℝ} {p : Sym2 α → α → ℝ} {W D : α}
    (hD : ∀ g, D ∉ g → p g D = 0) (hF : gameteRate f p (driveFree W) D = 0)
    (y : Sym2 α → ℝ) :
    gameteRate f p (fderiv ℝ (field f p) (driveFree W) y) D
      = driveGrowth f p D (driveFree W) * gameteRate f p y D := by
  obtain ⟨φ, hφ⟩ := exists_clm_gameteRate f p D
  have hfield : HasFDerivAt (field f p) (fderiv ℝ (field f p) (driveFree W)) (driveFree W) :=
    ((contDiff_field f p (n := 1)).differentiable one_ne_zero).differentiableAt.hasFDerivAt
  have h1 := φ.hasFDerivAt.comp (driveFree W) hfield
  have h2 := ((differentiable_driveGrowth f p D).differentiableAt (x := driveFree W)).hasFDerivAt
    |>.fun_mul φ.hasFDerivAt
  have heq : (φ ∘ field f p) = fun y => driveGrowth f p D y * φ y := by
    funext y
    simp only [Function.comp_apply, hφ, gameteRate_field f p hD]
  rw [heq] at h1
  have := congrArg (fun L => L y) (h1.unique h2)
  simpa [hφ, hF] using this

-- A linear map with a nonzero left eigenvector for `μ` has the eigenvalue `μ`.
omit [Fintype α] [DecidableEq α] in
private theorem hasEigenvalue_of_comp_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V]
    (L : Module.End ℝ V) (φ : V →ₗ[ℝ] ℝ) (μ : ℝ) (h : ∀ v, φ (L v) = μ * φ v) {y₀ : V}
    (hy₀ : φ y₀ ≠ 0) : L.HasEigenvalue μ := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, spectrum.mem_iff]
  rintro ⟨u, hu⟩
  have hy : y₀ = (algebraMap ℝ (Module.End ℝ V) μ - L) ((↑u⁻¹ : Module.End ℝ V) y₀) := by
    rw [← hu, ← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
  apply hy₀
  rw [hy]
  simp [h]

/-! ### Exponential rates near the drive-free state -/

omit [DecidableEq α] in
theorem exists_ball_driveGrowth (f : Sym2 α → ℝ) (p : Sym2 α → α → ℝ) (D : α) (x₀ : Sym2 α → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ y, ‖y - x₀‖ ≤ r → |driveGrowth f p D y - driveGrowth f p D x₀| ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 (continuous_driveGrowth f p D).continuousAt ε hε
  refine ⟨δ / 2, by positivity, fun y hy => ?_⟩
  have := h (x := y) (by rw [dist_eq_norm]; linarith)
  rw [Real.dist_eq] at this
  exact this.le

-- A continuous real function above `c` at `x₀` stays above `c` on a closed ball about `x₀`.
omit [Fintype α] [DecidableEq α] in
private theorem exists_ball_lt {E : Type*} [SeminormedAddCommGroup E] {h : E → ℝ}
    (hh : Continuous h) (x₀ : E) {c : ℝ} (hc : c < h x₀) :
    ∃ r > 0, ∀ y, ‖y - x₀‖ ≤ r → c < h y := by
  obtain ⟨δ, hδ, hδh⟩ := Metric.continuousAt_iff.1 hh.continuousAt (h x₀ - c) (by linarith)
  refine ⟨δ / 2, by positivity, fun y hy => ?_⟩
  have := hδh (x := y) (by rw [dist_eq_norm]; linarith)
  rw [Real.dist_eq, abs_lt] at this
  linarith [this.1]

-- Near the drive-free state the drive allele frequency changes at the exponential rate
-- `G(x*) ± ε`, up to a constant factor, starting from the drive gamete rate for the lower bound.
theorem exists_rate_bounds {f : Sym2 α → ℝ} {p : Sym2 α → α → ℝ} {W D : α} (hWD : W ≠ D)
    (hf : ∀ g, 0 < f g) (hp0 : ∀ g c, 0 ≤ p g c) (hp1 : ∀ g, ∑ c, p g c = 1)
    (hD : ∀ g, D ∉ g → p g D = 0) (hWW : ∀ c, p s(W, W) c = mendelian s(W, W) c)
    (hup : ∀ g, p g D ≤ 2 * mendelian g D) (hpWD : 0 < p s(W, D) D) :
    ∃ C > 0, ∀ ε > 0, ∃ r > 0, ∀ (T : ℝ) (x : ℝ → Sym2 α → ℝ),
      (∀ t ∈ Set.Icc 0 T, HasDerivAt x (field f p (x t)) t) → (∀ g, 0 ≤ x 0 g) →
      (∀ t ∈ Set.Icc 0 T, ‖x t - driveFree W‖ ≤ r) → ∀ t ∈ Set.Icc 0 T,
        gameteRate f p (x 0) D * Real.exp ((driveGrowth f p D (driveFree W) - ε) * t)
            ≤ C * alleleFreq (x t) D ∧
          alleleFreq (x t) D
            ≤ C * alleleFreq (x 0) D * Real.exp ((driveGrowth f p D (driveFree W) + ε) * t) := by
  have : Nonempty (Sym2 α) := ⟨s(W, W)⟩
  obtain ⟨g₂, hg₂⟩ := Finite.exists_max f
  set M := f g₂
  have hM : 0 < M := hf g₂
  have hf0 : ∀ g, 0 ≤ f g := fun g => (hf g).le
  set Gs := driveGrowth f p D (driveFree W) with hGs
  set ψs := totalRate f p (driveFree W) with hψs
  have hψs' : ψs = f s(W, W) := totalRate_driveFree f p W hp1
  have hGs' : Gs = (2 * p s(W, D) D * f s(W, D) - f s(W, W)) * f s(W, W) :=
    driveGrowth_driveFree f p hWD hp1 hWW
  have hψpos : 0 < ψs := hψs' ▸ hf _
  -- `G(x*) + ψ(x*) ^ 2 = 2 * p_{WD,D} * f_{WD} * f_{WW} > 0`
  have hκ : 0 < Gs + ψs ^ 2 := by
    rw [hGs', hψs']
    have := mul_pos (mul_pos hpWD (hf s(W, D))) (hf s(W, W))
    nlinarith
  set κ := Gs + ψs ^ 2
  set K := 2 * (ψs + 1) / κ
  have hK : 0 ≤ K := by positivity
  have hcψ : Continuous (totalRate f p) := continuous_totalRate f p
  have hcG : Continuous (driveGrowth f p D) := continuous_driveGrowth f p D
  obtain ⟨r₁, hr₁, h₁⟩ := exists_ball_lt (h := fun y => totalRate f p y ^ 2 + Gs) (by fun_prop)
    (driveFree W) (c := 0) (by linarith)
  obtain ⟨r₂, hr₂, h₂⟩ := exists_ball_lt
    (h := fun y => driveGrowth f p D y + totalRate f p y ^ 2) (by fun_prop) (driveFree W)
    (c := κ / 2) (by linarith)
  obtain ⟨r₃, hr₃, h₃⟩ := exists_ball_lt (h := fun y => -totalRate f p y) (by fun_prop)
    (driveFree W) (c := -(ψs + 1)) (by linarith)
  refine ⟨1 + 2 * M * (1 + K), by positivity, fun ε hε => ?_⟩
  obtain ⟨r₄, hr₄, h₄⟩ := exists_ball_driveGrowth f p D (driveFree W) hε
  refine ⟨min (min r₁ r₂) (min r₃ r₄), by positivity, fun T x hx h0 hxr t ht => ?_⟩
  have hb₁ : ∀ s ∈ Set.Icc 0 T, ‖x s - driveFree W‖ ≤ r₁ := fun s hs =>
    (hxr s hs).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hb₂ : ∀ s ∈ Set.Icc 0 T, ‖x s - driveFree W‖ ≤ r₂ := fun s hs =>
    (hxr s hs).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hb₃ : ∀ s ∈ Set.Icc 0 T, ‖x s - driveFree W‖ ≤ r₃ := fun s hs =>
    (hxr s hs).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hb₄ : ∀ s ∈ Set.Icc 0 T, ‖x s - driveFree W‖ ≤ r₄ := fun s hs =>
    (hxr s hs).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hnn := nonneg_of_solution hf0 hp0 hx h0
  have hG : ∀ s ∈ Set.Icc 0 T, Gs - ε ≤ driveGrowth f p D (x s) ∧
      driveGrowth f p D (x s) ≤ Gs + ε := by
    intro s hs
    have := abs_le.1 (h₄ _ (hb₄ s hs))
    constructor <;> linarith [this.1, this.2]
  have hL := le_gameteRate_of_solution hf0 hp0 hD hx h0 (fun s hs => (hG s hs).1) t ht
  have hU := alleleFreq_le_of_solution hf0 hp0 hD hup hg₂ hx h0 hK (a := Gs) (b := Gs + ε)
    (by linarith) (fun s hs => by have := h₁ _ (hb₁ s hs); linarith)
    (fun s hs => by
      have h2 := h₂ _ (hb₂ s hs)
      have h3 := h₃ _ (hb₃ s hs)
      have : K * (κ / 2) = ψs + 1 := by simp only [K]; field_simp
      nlinarith [mul_le_mul_of_nonneg_left h2.le hK])
    (fun s hs => (hG s hs).2) t ht
  have c3 := gameteRate_le_alleleFreq hg₂ hf0 hup (hnn t ht)
  have hqt := alleleFreq_nonneg (hnn t ht) D
  have hq0 := alleleFreq_nonneg h0 D
  have hC₁ : 2 * M ≤ 1 + 2 * M * (1 + K) := by nlinarith
  have hC₂ : 1 + 2 * M * K ≤ 1 + 2 * M * (1 + K) := by nlinarith
  constructor
  · calc gameteRate f p (x 0) D * Real.exp ((Gs - ε) * t) ≤ gameteRate f p (x t) D := hL
      _ ≤ 2 * M * alleleFreq (x t) D := c3
      _ ≤ (1 + 2 * M * (1 + K)) * alleleFreq (x t) D := mul_le_mul_of_nonneg_right hC₁ hqt
  · calc alleleFreq (x t) D ≤ (1 + 2 * M * K) * alleleFreq (x 0) D * Real.exp ((Gs + ε) * t) := hU
      _ ≤ (1 + 2 * M * (1 + K)) * alleleFreq (x 0) D * Real.exp ((Gs + ε) * t) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₂ hq0) (Real.exp_pos _).le

/-! ### The invasion condition -/

/-- **Invasion condition for a homing gene drive.** In the homing-drive model of Noble et al.
(2017, Materials and Methods), let `α` be a finite set of alleles containing the wild type `W` and
the drive `D ≠ W`. Let the viabilities be positive and each `p g` a probability vector
(`p g c ≥ 0` and `∑ c, p g c = 1`). Let every genotype that does not carry `D`, and the drive
homozygote `DD`, segregate in Mendelian fashion (`p g = mendelian g`), and let homing bias the
transmission of the wild-type heterozygote: `1 / 2 ≤ p_{WD,D}`. The other drive heterozygotes `DA`
may transmit their alleles with any probabilities, and the other gametes of `WD` may carry `W` or
the other alleles in any proportions. Write `p_{WD,D} = p s(W, D) D`, `f_{WD} = f s(W, D)`,
`f_{WW} = f s(W, W)`, `λ = (2 * p_{WD,D} * f_{WD} - f_{WW}) * f_{WW}`, `x* = driveFree W` for the
drive-free state, in which every individual is `WW`, `F_D x = gameteRate f p x D` for the drive
gamete rate and `q x = alleleFreq x D` for the drive allele frequency. A solution on `[0, T]` is a
curve `x` with derivative `field f p (x t)` at every `t ∈ [0, T]`, and distances are sup-norm
distances between genotype-frequency vectors. Then:

* `x*` is an equilibrium: `field f p x* = 0`.
* `λ` is an eigenvalue of the derivative `L = fderiv ℝ (field f p) x*` of the vector field at
  `x*`, and `F_D (L y) = λ * F_D y` for every `y`: to first order at `x*`, `F_D` changes at the
  rate `λ`.
* There is `C > 0` such that for every `ε > 0` there is `r > 0` such that every solution on
  `[0, T]` that starts in the nonnegative orthant and stays within distance `r` of `x*` satisfies
  `F_D (x 0) * exp ((λ - ε) * t) ≤ C * q (x t)` and `q (x t) ≤ C * q (x 0) * exp ((λ + ε) * t)`
  for every `t ∈ [0, T]`.
* If `2 * p_{WD,D} * f_{WD} > f_{WW}` (Noble et al., Eq. (1)), there is `r > 0` such that from
  every genotype-frequency vector `x₀` (nonnegative, summing to `1`) within distance `r` of `x*`
  with `F_D x₀ > 0` starts a solution on some `[0, T]`, `T > 0`, that stays nonnegative with
  total `1` and ends at distance more than `r` from `x*`.
* If `2 * p_{WD,D} * f_{WD} < f_{WW}`, there are `r, C, c > 0` such that every solution on
  `[0, T]` that starts in the nonnegative orthant and stays within distance `r` of `x*` satisfies
  `q (x t) ≤ C * q (x 0) * exp (-(c * t))` for every `t ∈ [0, T]`.

The hypotheses ask nothing of the viabilities of genotypes carrying alleles other than `W` and `D`
beyond positivity, nothing of the drive heterozygotes other than `WD` beyond probability vectors,
and nothing of how `WD` splits its other gametes or of the mechanism behind `p_{WD,D}`; `λ`
involves only `p_{WD,D}`, `f_{WD}` and `f_{WW}`. -/
theorem invasion_condition {W D : α} (hWD : W ≠ D) {f : Sym2 α → ℝ} {p : Sym2 α → α → ℝ}
    (hf : ∀ g, 0 < f g) (hp0 : ∀ g c, 0 ≤ p g c) (hp1 : ∀ g, ∑ c, p g c = 1)
    (hmendel : ∀ g, D ∉ g ∨ g = s(D, D) → ∀ c, p g c = mendelian g c)
    (hhom : 1 / 2 ≤ p s(W, D) D) :
    field f p (driveFree W) = 0 ∧
    (Module.End.HasEigenvalue
        ((fderiv ℝ (field f p) (driveFree W) : (Sym2 α → ℝ) →ₗ[ℝ] Sym2 α → ℝ))
        ((2 * p s(W, D) D * f s(W, D) - f s(W, W)) * f s(W, W)) ∧
      ∀ y, gameteRate f p (fderiv ℝ (field f p) (driveFree W) y) D
        = (2 * p s(W, D) D * f s(W, D) - f s(W, W)) * f s(W, W) * gameteRate f p y D) ∧
    (∃ C > 0, ∀ ε > 0, ∃ r > 0, ∀ (T : ℝ) (x : ℝ → Sym2 α → ℝ),
      (∀ t ∈ Set.Icc 0 T, HasDerivAt x (field f p (x t)) t) → (∀ g, 0 ≤ x 0 g) →
      (∀ t ∈ Set.Icc 0 T, ‖x t - driveFree W‖ ≤ r) → ∀ t ∈ Set.Icc 0 T,
        gameteRate f p (x 0) D *
            Real.exp (((2 * p s(W, D) D * f s(W, D) - f s(W, W)) * f s(W, W) - ε) * t)
            ≤ C * alleleFreq (x t) D ∧
          alleleFreq (x t) D ≤ C * alleleFreq (x 0) D *
            Real.exp (((2 * p s(W, D) D * f s(W, D) - f s(W, W)) * f s(W, W) + ε) * t)) ∧
    (f s(W, W) < 2 * p s(W, D) D * f s(W, D) →
      ∃ r > 0, ∀ x₀ : Sym2 α → ℝ, (∀ g, 0 ≤ x₀ g) → ∑ g, x₀ g = 1 →
        ‖x₀ - driveFree W‖ ≤ r → 0 < gameteRate f p x₀ D →
        ∃ T > 0, ∃ x : ℝ → Sym2 α → ℝ, x 0 = x₀ ∧
          (∀ t ∈ Set.Icc 0 T, HasDerivAt x (field f p (x t)) t ∧ (∀ g, 0 ≤ x t g) ∧
            ∑ g, x t g = 1) ∧ r < ‖x T - driveFree W‖) ∧
    (2 * p s(W, D) D * f s(W, D) < f s(W, W) →
      ∃ r > 0, ∃ C > 0, ∃ c > 0, ∀ (T : ℝ) (x : ℝ → Sym2 α → ℝ),
        (∀ t ∈ Set.Icc 0 T, HasDerivAt x (field f p (x t)) t) → (∀ g, 0 ≤ x 0 g) →
        (∀ t ∈ Set.Icc 0 T, ‖x t - driveFree W‖ ≤ r) → ∀ t ∈ Set.Icc 0 T,
          alleleFreq (x t) D ≤ C * alleleFreq (x 0) D * Real.exp (-(c * t))) := by
  -- the hypotheses the proofs use
  have hWW : ∀ c, p s(W, W) c = mendelian s(W, W) c :=
    hmendel _ (Or.inl (by simp [Sym2.mem_iff, Ne.symm hWD]))
  have hD : ∀ g, D ∉ g → p g D = 0 := fun g hg => by
    rw [hmendel g (Or.inl hg) D, mendelian_eq_zero hg]
  have hup : ∀ g, p g D ≤ 2 * mendelian g D := by
    intro g
    by_cases hg : D ∈ g
    · by_cases hDD : g = s(D, D)
      · rw [hmendel g (Or.inr hDD) D]; linarith [mendelian_nonneg g D]
      · obtain ⟨A, rfl⟩ := Sym2.mem_iff_exists.1 hg
        have hA : A ≠ D := fun h => hDD (by rw [h])
        have hle : p s(D, A) D ≤ 1 := by
          rw [← hp1 s(D, A)]
          exact Finset.single_le_sum (f := fun c => p s(D, A) c) (fun c _ => hp0 _ c)
            (Finset.mem_univ D)
        have hm : mendelian s(D, A) D = 1 / 2 := by simp [mendelian_mk, hA]
        rw [hm]; linarith
    · rw [hD g hg, mendelian_eq_zero hg]; simp
  have hpWD : 0 < p s(W, D) D := by linarith
  have hf0 : ∀ g, 0 ≤ f g := fun g => (hf g).le
  have hG := driveGrowth_driveFree f p hWD hp1 hWW
  set lam := (2 * p s(W, D) D * f s(W, D) - f s(W, W)) * f s(W, W) with hlam
  have hF0 : gameteRate f p (driveFree W) D = 0 := by
    rw [gameteRate_driveFree, hWW, mendelian_diag]
    simp [hWD]
  obtain ⟨C, hC, hrate⟩ := exists_rate_bounds hWD hf hp0 hp1 hD hWW hup hpWD
  refine ⟨field_driveFree f p W hp1 hWW, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · -- the drive gamete rate is a nonzero left eigenvector of the linearization
    obtain ⟨φ, hφ⟩ := exists_clm_gameteRate f p D
    refine hasEigenvalue_of_comp_eq _ (φ : (Sym2 α → ℝ) →ₗ[ℝ] ℝ) lam (fun v => ?_)
      (y₀ := Pi.single s(W, D) 1) ?_
    · simp only [ContinuousLinearMap.coe_coe, hφ]
      rw [gameteRate_fderiv_field hD hF0, hG]
    · simp only [ContinuousLinearMap.coe_coe, hφ, gameteRate, Pi.single_apply]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have := hf s(W, D)
      positivity
  · intro y
    rw [gameteRate_fderiv_field hD hF0, hG]
  · rw [← hG]
    exact ⟨C, hC, hrate⟩
  · intro hinv
    have hlam_pos : 0 < lam := mul_pos (by linarith) (hf _)
    obtain ⟨r, hr, hball⟩ := exists_ball_driveGrowth f p D (driveFree W) (half_pos hlam_pos)
    refine ⟨r, hr, fun x₀ hx₀ hsum₀ hr₀ hF₀ => ?_⟩
    have hGball : ∀ y, ‖y - driveFree W‖ ≤ r → lam / 2 ≤ driveGrowth f p D y := by
      intro y hy
      have := abs_le.1 (hball y hy)
      rw [hG] at this
      linarith [this.1]
    obtain ⟨T, hT0, x, hx0, hsol, hesc⟩ :=
      exists_escape hf0 hp0 hD (half_pos hlam_pos) hGball hx₀ hF₀
    have hTpos : 0 < T := by
      rcases hT0.lt_or_eq with h | h
      · exact h
      · rw [← h, hx0] at hesc; linarith
    have hnn := nonneg_of_solution hf0 hp0 hsol (hx0 ▸ hx₀)
    have hsum := sum_eq_one_of_solution f p hsol (hx0 ▸ hsum₀)
    exact ⟨T, hTpos, x, hx0, fun t ht => ⟨hsol t ht, hnn t ht, hsum t ht⟩, hesc⟩
  · intro hdec
    have hlam_neg : lam < 0 := mul_neg_of_neg_of_pos (by linarith) (hf _)
    obtain ⟨r, hr, h⟩ := hrate (-lam / 2) (by linarith)
    refine ⟨r, hr, C, hC, -lam / 2, by linarith, fun T x hx h0 hxr t ht => ?_⟩
    have := (h T x hx h0 hxr t ht).2
    rw [hG] at this
    convert this using 3
    ring

end Domains.Biology.PopulationGenetics.HomingDrive
