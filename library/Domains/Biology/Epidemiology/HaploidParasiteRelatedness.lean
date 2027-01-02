/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Expected IBD relatedness of haploid parasite genealogies

Malaria parasites are haploid: two parents fuse into a diploid zygote in the mosquito, and one
meiosis in the oocyst gives four haploid products, of which two carry each parent's allele copy
at a locus. Two parasites are identical by descent (IBD) at a locus when they carry the allele
copy of the same founder of their pedigree, and their relatedness is the expected fraction of
the genome they share IBD.

A `LocusModel ι α` describes one locus of a pedigree of parasites `ι` by finitely many equally
likely meiosis outcomes and, for each outcome, the founder in `α` whose allele copy each
parasite carries; `LocusModel.ibd M i j` is the probability that `i` and `j` are IBD. The
pedigree grows by `LocusModel.cross` (the one sampled product of an oocyst of two parasites,
which carries either parent's copy by a fair coin) and `LocusModel.meiosis` (two products of one
oocyst, under a balanced pattern of the four products, all six patterns equally likely), from
`LocusModel.founders`, in which every parasite carries its own copy. `pedigree` is the outcrossed
pedigree of the MalKinID study (Wong et al. 2025, Fig. 3a), with full or meiotic F1 siblings.

## Main definitions

* `LocusModel`, `LocusModel.ibd`: a single-locus pedigree model and its IBD probabilities.
* `LocusModel.cross`, `LocusModel.meiosis`, `LocusModel.founders`: building pedigrees.
* `expectedIBDFraction`: the expected fraction of a genome of `L` loci that two parasites share
  IBD, under a probability law `μ : PMF G` on finitely many genome-wide outcomes.
* `Parasite`, `F1Siblings`, `pedigree`: the outcrossed pedigree of the source.

## Main results

* `expected_ibd_relatedness`: for every number `L ≠ 0` of loci and every probability law on
  finitely many genome-wide outcomes under which the outcome at each locus has the law of the
  outcomes of one `LocusModel` `M`, the expected IBD fraction of the genome is `M.ibd`, whatever
  the dependence between loci. For parents `x`, `z` with `M.ibd x z = 0` and progeny distinct
  from them and from each other, a parent and its progeny by a cross or a meiosis have IBD
  probability `1/2`, the progeny of two crosses `1/2` and two products of one meiosis `1/3`. If
  `M.ibd w z = 0`, a progeny of `x` and `z` other than `w`, by a cross or as one of two distinct
  products of a meiosis, has IBD probability `M.ibd w x / 2` with `w`. In `pedigree`, the
  founders share nothing IBD, and the source's relationships have IBD probabilities
  `1/2, 1/2, 1/3, 1/4, 1/4, 1/8, 1/8` and, for full or meiotic F1 siblings, `1/4, 1/8` or
  `1/6, 1/12`.
* `single_oocyst_expected_relatedness`: for arbitrary balanced parental-origin patterns over a
  nonempty set of equally weighted loci, two independent uniform draws (with replacement) from
  the four products have expected IBD fraction `1/2`, and the conditional expectation over ordered
  distinct products is `1/3`.

## Supporting lemmas

* `LocusModel.ibd_cross`, `LocusModel.ibd_meiosis` (for `y₁ ≠ y₂`): every IBD probability after
  a cross or a meiosis, from those before it.
* `expectedIBDFraction_eq_ibd`: linearity over loci, under the hypotheses of
  `expected_ibd_relatedness`.

## References

* W. Wong, L. Wang, S. F. Schaffner, X. Li, I. Cheeseman, T. J. C. Anderson, A. Vaughan,
  M. Ferdig, S. K. Volkman, D. L. Hartl and D. F. Wirth, *MalKinID: A classification model for
  identifying malaria parasite genealogical relationships using identity-by-descent*, Genetics
  229 (2025), iyae197, <https://doi.org/10.1093/genetics/iyae197>.
* W. Wong, E. A. Wenger, D. L. Hartl and D. F. Wirth, *Modeling the genetic relatedness of
  Plasmodium falciparum parasites following meiotic recombination and cotransmission*, PLoS
  Computational Biology 14 (2018), e1005923,
  <https://doi.org/10.1371/journal.pcbi.1005923>.
-/

@[expose] public section

open Finset

namespace Domains.Biology.Epidemiology.HaploidParasiteRelatedness

/-- **Single-locus model of a haploid parasite pedigree.** A finite nonempty type `Outcome` of
meiosis outcomes, all equally likely, and for each outcome `ω` and parasite `i : ι` the founder
`label ω i : α` whose allele copy `i` carries at the locus. The founders' copies are distinct, so
two parasites carry the same copy exactly when their labels agree.

Source: W. Wong et al., *MalKinID*, Genetics 229 (2025), iyae197, Fig. 1a: a part of the
genome that two parasites share is IBD when they inherited it from the same recent common
ancestor. -/
structure LocusModel (ι α : Type) where
  /-- The meiosis outcomes, all equally likely. -/
  Outcome : Type
  [fintype : Fintype Outcome]
  [nonempty : Nonempty Outcome]
  /-- `label ω i`: the founder whose allele copy parasite `i` carries under the outcome `ω`. -/
  label : Outcome → ι → α

attribute [instance] LocusModel.fintype LocusModel.nonempty

/-- **Balanced patterns of the products of one meiosis.** For the four products $0, 1, 2, 3$ of
one meiosis, a balanced pattern is a set $t$ of exactly two products: the products that carry the
allele copy of the first parent, the other two carrying that of the second.

Source: as defined on the repository page `meiosis.md` in the folder
`genealogical-relatedness-of-malaria-parasites/` of
`graph/roadmap/Biology/epidemiology/parasite-relatedness-and-genomic-epidemiology/`, which credits
W. Wong et al., *MalKinID*, Genetics 229 (2025), iyae197 (Introduction: meiotic siblings are
distinct haploid products of meiosis in the same oocyst), and gives no full reference for it
(not read; unverified). -/
abbrev Tetrad : Type := {t : Finset (Fin 4) // t.card = 2}

instance : Nonempty Tetrad := ⟨⟨{0, 1}, by decide⟩⟩

-- There are `C(4, 2) = 6` balanced patterns.
theorem card_tetrad : Fintype.card Tetrad = 6 := by decide

namespace LocusModel

variable {ι α : Type}

/-- **IBD probability in a single-locus haploid pedigree model.** The fraction of the equally
likely meiosis outcomes of `M` under which the parasites `i` and `j` carry the allele copy of
the same founder, `#{ω | label ω i = label ω j} / #Outcome`.

Source: W. Wong et al., *MalKinID*, Genetics 229 (2025), iyae197, Fig. 1a: identity by descent
is inheritance from the same recent common ancestor. -/
noncomputable def ibd [DecidableEq α] (M : LocusModel ι α) (i j : ι) : ℝ :=
  (#{ω | M.label ω i = M.label ω j} : ℝ) / Fintype.card M.Outcome

/-- **Progeny of a cross in a single-locus haploid pedigree model.** The model `M` extended by
the parasite `y`, the one sampled product of an oocyst of the parents `x` and `z`: each outcome
of `M` is paired with a fair coin, and `y` carries the copy that `x` carries under that outcome
when the coin is `true` and the copy of `z` when it is `false`. Every other parasite keeps its
label, and the label `y` had in `M` is replaced.

Source: W. Wong et al., *MalKinID*, Genetics 229 (2025), iyae197, Introduction and Fig. 3a:
progeny of two parental strains from different oocysts, and outcrossing to unrelated
parasites. -/
def cross [DecidableEq ι] (M : LocusModel ι α) (y x z : ι) : LocusModel ι α where
  Outcome := M.Outcome × Bool
  label p := Function.update (M.label p.1) y (if p.2 then M.label p.1 x else M.label p.1 z)

/-- **Meiotic siblings in a single-locus haploid pedigree model.** The model `M` extended by the
parasites `y₁` and `y₂`, the products `0` and `1` of the four products `Fin 4` of one meiosis in
an oocyst of the parents `x` and `z`: each outcome of `M` is paired with a balanced pattern `t`,
a two-element set of products, all six equally likely, and product `k` carries the copy that
`x` carries under that outcome when `k ∈ t` and the copy of `z` otherwise. Every other parasite
keeps its label; when `y₁ = y₂` that parasite carries the copy of product `1`.

Source: W. Wong et al., *MalKinID*, Genetics 229 (2025), iyae197, Introduction: meiotic siblings
are distinct haploid products of meiosis in the same oocyst. -/
def meiosis [DecidableEq ι] (M : LocusModel ι α) (y₁ y₂ x z : ι) : LocusModel ι α where
  Outcome := M.Outcome × Tetrad
  label p := Function.update
    (Function.update (M.label p.1) y₁ (if 0 ∈ p.2.1 then M.label p.1 x else M.label p.1 z)) y₂
    (if 1 ∈ p.2.1 then M.label p.1 x else M.label p.1 z)

/-- **Founders of a single-locus haploid pedigree model.** The model with one outcome, under
which every parasite `i` carries its own allele copy, labelled `i`.

Source: W. Wong et al., *MalKinID*, Genetics 229 (2025), iyae197, Fig. 3a: the parental strains
are genetically unrelated to one another, and the parasites used for outcrossing are external
and genetically unrelated. -/
def founders (ι : Type) : LocusModel ι ι where
  Outcome := Unit
  label _ := id

private theorem card_pos (M : LocusModel ι α) : (0 : ℝ) < Fintype.card M.Outcome := by
  exact_mod_cast Fintype.card_pos

section ibd

variable [DecidableEq α]

-- The IBD probability as an average of indicators.
theorem ibd_eq_sum (M : LocusModel ι α) (i j : ι) :
    M.ibd i j =
      (∑ ω, if M.label ω i = M.label ω j then (1 : ℝ) else 0) / Fintype.card M.Outcome := by
  rw [ibd, Finset.card_filter]
  push_cast
  rfl

theorem ibd_self (M : LocusModel ι α) (i : ι) : M.ibd i i = 1 := by
  simp [ibd, (card_pos M).ne']

theorem ibd_comm (M : LocusModel ι α) (i j : ι) : M.ibd i j = M.ibd j i := by
  simp only [ibd, eq_comm]

end ibd

-- Distinct founders share nothing IBD.
theorem ibd_founders [DecidableEq ι] (i j : ι) :
    (founders ι).ibd i j = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h; exact ibd_self _ _
  · simp [ibd, founders, h]

variable [DecidableEq ι] [DecidableEq α]

private theorem ibd_cross_eq (M : LocusModel ι α) (y x z i j : ι) :
    (M.cross y x z).ibd i j =
      (∑ ω, ((if (M.cross y x z).label (ω, true) i = (M.cross y x z).label (ω, true) j
          then (1 : ℝ) else 0) +
        (if (M.cross y x z).label (ω, false) i = (M.cross y x z).label (ω, false) j
          then (1 : ℝ) else 0))) / (2 * Fintype.card M.Outcome) := by
  rw [ibd_eq_sum]
  congr 1
  · exact (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun ω _ => Fintype.sum_bool _)
  · change ((Fintype.card (M.Outcome × Bool) : ℕ) : ℝ) = _
    rw [Fintype.card_prod, Fintype.card_bool]
    push_cast
    ring

-- A cross at `y` leaves the IBD probabilities of the other parasites unchanged.
theorem ibd_cross_of_ne (M : LocusModel ι α) {y i j : ι} (hi : i ≠ y) (hj : j ≠ y) (x z : ι) :
    (M.cross y x z).ibd i j = M.ibd i j := by
  rw [ibd_cross_eq, ibd_eq_sum]
  simp only [cross, Function.update_of_ne hi, Function.update_of_ne hj, ← two_mul,
    ← Finset.mul_sum]
  field_simp

-- The progeny `y` of `x` and `z` shares with any other parasite the average of what its
-- parents share with it.
theorem ibd_cross_of_ne_left (M : LocusModel ι α) {w y : ι} (hw : w ≠ y) (x z : ι) :
    (M.cross y x z).ibd w y = (M.ibd w x + M.ibd w z) / 2 := by
  rw [ibd_cross_eq, ibd_eq_sum, ibd_eq_sum]
  simp only [cross, Function.update_of_ne hw, Function.update_self, ite_true, Bool.false_eq_true,
    ite_false, Finset.sum_add_distrib]
  field_simp

-- All IBD probabilities after a cross, in terms of those before it.
theorem ibd_cross (M : LocusModel ι α) (y x z i j : ι) :
    (M.cross y x z).ibd i j =
      if i = y then (if j = y then 1 else (M.ibd j x + M.ibd j z) / 2)
      else if j = y then (M.ibd i x + M.ibd i z) / 2 else M.ibd i j := by
  split_ifs with hi hj hj
  · subst hi; subst hj; exact ibd_self _ _
  · subst hi; rw [ibd_comm]; exact ibd_cross_of_ne_left M hj x z
  · subst hj; exact ibd_cross_of_ne_left M hi x z
  · exact ibd_cross_of_ne M hi hj x z

private theorem sum_tetrad_ite_mem (k : Fin 4) (u v : ℝ) :
    ∑ t : Tetrad, (if k ∈ t.1 then u else v) = 3 * u + 3 * v := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h1 : #{t : Tetrad | k ∈ t.1} = 3 := by revert k; decide
  have h2 : #{t : Tetrad | k ∉ t.1} = 3 := by revert k; decide
  rw [h1, h2]
  norm_num

private theorem sum_tetrad_ite_iff (u v : ℝ) :
    ∑ t : Tetrad, (if ((0 : Fin 4) ∈ t.1 ↔ (1 : Fin 4) ∈ t.1) then u else v) = 2 * u + 4 * v := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h1 : #{t : Tetrad | ((0 : Fin 4) ∈ t.1 ↔ (1 : Fin 4) ∈ t.1)} = 2 := by decide
  have h2 : #{t : Tetrad | ¬((0 : Fin 4) ∈ t.1 ↔ (1 : Fin 4) ∈ t.1)} = 4 := by decide
  rw [h1, h2]
  norm_num

private theorem sum_tetrad_const (u : ℝ) : ∑ _t : Tetrad, u = 6 * u := by
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_tetrad]
  norm_num

private theorem ibd_meiosis_eq (M : LocusModel ι α) (y₁ y₂ x z i j : ι) :
    (M.meiosis y₁ y₂ x z).ibd i j =
      (∑ ω, ∑ t : Tetrad, if (M.meiosis y₁ y₂ x z).label (ω, t) i =
        (M.meiosis y₁ y₂ x z).label (ω, t) j then (1 : ℝ) else 0) /
        (6 * Fintype.card M.Outcome) := by
  rw [ibd_eq_sum]
  congr 1
  · exact Fintype.sum_prod_type _
  · change ((Fintype.card (M.Outcome × Tetrad) : ℕ) : ℝ) = _
    rw [Fintype.card_prod, card_tetrad]
    push_cast
    ring

-- A meiosis at `y₁, y₂` leaves the IBD probabilities of the other parasites unchanged.
theorem ibd_meiosis_of_ne (M : LocusModel ι α) {y₁ y₂ i j : ι} (hi₁ : i ≠ y₁) (hi₂ : i ≠ y₂)
    (hj₁ : j ≠ y₁) (hj₂ : j ≠ y₂) (x z : ι) :
    (M.meiosis y₁ y₂ x z).ibd i j = M.ibd i j := by
  rw [ibd_meiosis_eq, ibd_eq_sum]
  simp only [meiosis, Function.update_of_ne hi₁, Function.update_of_ne hi₂,
    Function.update_of_ne hj₁, Function.update_of_ne hj₂, sum_tetrad_const, ← Finset.mul_sum]
  field_simp

-- Two products of one meiosis carry the same parent's copy for two of the six patterns.
theorem ibd_meiosis_pair (M : LocusModel ι α) {y₁ y₂ : ι} (hy : y₁ ≠ y₂) (x z : ι) :
    (M.meiosis y₁ y₂ x z).ibd y₁ y₂ = (1 + 2 * M.ibd x z) / 3 := by
  rw [ibd_meiosis_eq, ibd_eq_sum]
  have key : ∀ ω, (∑ t : Tetrad, if (M.meiosis y₁ y₂ x z).label (ω, t) y₁ =
      (M.meiosis y₁ y₂ x z).label (ω, t) y₂ then (1 : ℝ) else 0) =
      2 + 4 * (if M.label ω x = M.label ω z then 1 else 0) := by
    intro ω
    have h : ∀ t : Tetrad, (if (M.meiosis y₁ y₂ x z).label (ω, t) y₁ =
        (M.meiosis y₁ y₂ x z).label (ω, t) y₂ then (1 : ℝ) else 0) =
        if ((0 : Fin 4) ∈ t.1 ↔ (1 : Fin 4) ∈ t.1) then 1
        else (if M.label ω x = M.label ω z then 1 else 0) := by
      intro t
      simp only [meiosis, Function.update_self, Function.update_of_ne hy]
      by_cases h0 : (0 : Fin 4) ∈ t.1 <;> by_cases h1 : (1 : Fin 4) ∈ t.1 <;>
        simp [h0, h1, eq_comm]
    rw [Finset.sum_congr rfl fun t _ => h t, sum_tetrad_ite_iff]
    ring
  rw [Finset.sum_congr rfl fun ω _ => key ω, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- If, under every outcome `(ω, t)` of a meiosis of `x` and `z` producing `y₁, y₂`, the
parasite `y` carries the copy of product `k` (that of `x` when `k ∈ t`, that of `z`
otherwise), then any parasite `w` other than `y₁` and `y₂` shares with `y` the average of what
it shares with `x` and with `z`. -/
private theorem ibd_meiosis_product (M : LocusModel ι α) {y₁ y₂ x z w y : ι} (hw₁ : w ≠ y₁)
    (hw₂ : w ≠ y₂) (k : Fin 4)
    (hy : ∀ ω t, (M.meiosis y₁ y₂ x z).label (ω, t) y =
      if k ∈ t.1 then M.label ω x else M.label ω z) :
    (M.meiosis y₁ y₂ x z).ibd w y = (M.ibd w x + M.ibd w z) / 2 := by
  rw [ibd_meiosis_eq, ibd_eq_sum, ibd_eq_sum]
  have key : ∀ ω, (∑ t : Tetrad, if (M.meiosis y₁ y₂ x z).label (ω, t) w =
      (M.meiosis y₁ y₂ x z).label (ω, t) y then (1 : ℝ) else 0) =
      3 * (if M.label ω w = M.label ω x then 1 else 0) +
        3 * (if M.label ω w = M.label ω z then 1 else 0) := by
    intro ω
    have h : ∀ t : Tetrad, (if (M.meiosis y₁ y₂ x z).label (ω, t) w =
        (M.meiosis y₁ y₂ x z).label (ω, t) y then (1 : ℝ) else 0) =
        if k ∈ t.1 then (if M.label ω w = M.label ω x then 1 else 0)
        else (if M.label ω w = M.label ω z then 1 else 0) := by
      intro t
      rw [hy]
      simp only [meiosis, Function.update_of_ne hw₁, Function.update_of_ne hw₂]
      by_cases hk : k ∈ t.1 <;> simp [hk]
    rw [Finset.sum_congr rfl fun t _ => h t, sum_tetrad_ite_mem]
  rw [Finset.sum_congr rfl fun ω _ => key ω, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  field_simp
  ring

-- The first product of a meiosis versus any other parasite.
theorem ibd_meiosis_fst (M : LocusModel ι α) {y₁ y₂ w : ι} (hy : y₁ ≠ y₂) (hw₁ : w ≠ y₁)
    (hw₂ : w ≠ y₂) (x z : ι) :
    (M.meiosis y₁ y₂ x z).ibd w y₁ = (M.ibd w x + M.ibd w z) / 2 :=
  ibd_meiosis_product M hw₁ hw₂ 0 (fun ω t => by simp [meiosis, Function.update_of_ne hy])

-- The second product of a meiosis versus any other parasite.
theorem ibd_meiosis_snd (M : LocusModel ι α) {y₁ y₂ w : ι} (hw₁ : w ≠ y₁) (hw₂ : w ≠ y₂)
    (x z : ι) : (M.meiosis y₁ y₂ x z).ibd w y₂ = (M.ibd w x + M.ibd w z) / 2 :=
  ibd_meiosis_product M hw₁ hw₂ 1 (fun ω t => by simp [meiosis])

-- All IBD probabilities after a meiosis with `y₁ ≠ y₂`, in terms of those before it.
theorem ibd_meiosis (M : LocusModel ι α) {y₁ y₂ : ι} (hy : y₁ ≠ y₂) (x z i j : ι) :
    (M.meiosis y₁ y₂ x z).ibd i j =
      if i = j then 1
      else if i = y₁ ∧ j = y₂ ∨ i = y₂ ∧ j = y₁ then (1 + 2 * M.ibd x z) / 3
      else if i = y₁ then (M.ibd j x + M.ibd j z) / 2
      else if i = y₂ then (M.ibd j x + M.ibd j z) / 2
      else if j = y₁ then (M.ibd i x + M.ibd i z) / 2
      else if j = y₂ then (M.ibd i x + M.ibd i z) / 2
      else M.ibd i j := by
  split_ifs with hij hp h₁ h₂ h₃ h₄
  · subst hij; exact ibd_self _ _
  · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ibd_meiosis_pair M hy x z
    · rw [ibd_comm]; exact ibd_meiosis_pair M hy x z
  · subst h₁
    have hj₂ : j ≠ y₂ := fun h => hp (Or.inl ⟨rfl, h⟩)
    rw [ibd_comm]; exact ibd_meiosis_fst M hy (Ne.symm hij) hj₂ x z
  · subst h₂
    have hj₁ : j ≠ y₁ := fun h => hp (Or.inr ⟨rfl, h⟩)
    rw [ibd_comm]; exact ibd_meiosis_snd M hj₁ (Ne.symm hij) x z
  · subst h₃; exact ibd_meiosis_fst M hy hij h₂ x z
  · subst h₄; exact ibd_meiosis_snd M h₁ hij x z
  · exact ibd_meiosis_of_ne M h₁ h₂ h₃ h₄ x z

end LocusModel

-- Any two distinct products of one meiosis carry the same parent's copy with probability `1/3`.
theorem tetrad_same_copy {i j : Fin 4} (h : i ≠ j) :
    (#{t : Tetrad | (i ∈ t.1 ↔ j ∈ t.1)} : ℝ) / Fintype.card Tetrad = 1 / 3 := by
  have hc : #{t : Tetrad | (i ∈ t.1 ↔ j ∈ t.1)} = 2 := by revert i j; decide
  rw [hc, card_tetrad]
  norm_num

-- For a balanced pattern `t`, two products drawn without replacement, all six pairs `u` equally
-- likely, carry the same parent's copy with probability `C(2, 2) · 2 / C(4, 2) = 1/3`.
theorem drawn_pair_same_copy (t : Tetrad) :
    (#{u ∈ (univ : Finset (Fin 4)).powersetCard 2 | u ⊆ t.1 ∨ u ⊆ t.1ᶜ} : ℝ) /
      #((univ : Finset (Fin 4)).powersetCard 2) = 1 / 3 := by
  have hc : #{u ∈ (univ : Finset (Fin 4)).powersetCard 2 | u ⊆ t.1 ∨ u ⊆ t.1ᶜ} = 2 := by
    revert t; decide
  have hd : #((univ : Finset (Fin 4)).powersetCard 2) = 6 := by decide
  rw [hc, hd]
  norm_num

/-- **Relatedness of two sporozoites sampled from one outcrossed oocyst.** Let `L > 0` and,
for each locus `l ∈ {0, …, L - 1}`, let `T_l` (`t l`) be an arbitrary two-element subset of
`{0, 1, 2, 3}`: the products carrying the first parent's copy at `l`. Then

$$
\frac{1}{16}\sum_{(a,b)\in\{0,1,2,3\}^2}
  \frac{\#\{l : a \in T_l \Leftrightarrow b \in T_l\}}{L}=\frac12,
$$

and

$$
\frac{1}{12}\sum_{a \ne b}
  \frac{\#\{l : a \in T_l \Leftrightarrow b \in T_l\}}{L}=\frac13,
$$

where the second sum runs over the 12 ordered pairs `(a, b) ∈ {0, 1, 2, 3}²` with `a ≠ b`.
Because the two parents are unrelated, equality of parental copies is IBD. Thus these are the
expected IBD fractions over `L` equally weighted loci for two independent uniform product draws,
unconditionally and conditional on distinct products. Distinct products may nevertheless be
genetically identical; the source's `0.33` statement is for genetically distinct meiotic siblings.
The result is pointwise in the balanced parental-origin patterns, with no assumption on crossover
positions or dependence across the genome.

Source: W. Wong et al., *Modeling the genetic relatedness of Plasmodium falciparum parasites
following meiotic recombination and cotransmission*, PLoS Computational Biology 14 (2018),
e1005923. IBD relatedness is defined in Methods, "Quantifying relatedness in simulated genomes";
the four products in equal proportions and sporozoite sampling are in Results, "Transmission model
description", and Methods, "Model design: Modeling transmission"; mean `0.5` and modes `1.0` and
`0.33` are in Results, "Role of pedigree and kinship in determining genetic relatedness", Fig. 2
and S3 Fig.; the cotransmission mean `0.33` is in "Single oocyst simulations guarantee the
transmission of meiotic siblings or genetic clones", Fig. 4. The exact finite averages are derived
here. -/
theorem single_oocyst_expected_relatedness {L : ℕ} (hL : L ≠ 0) (t : Fin L → Tetrad) :
    ((∑ p : Fin 4 × Fin 4,
        (#{l | (p.1 ∈ (t l).1 ↔ p.2 ∈ (t l).1)} : ℝ)) / L) /
          Fintype.card (Fin 4 × Fin 4) = 1 / 2 ∧
      ((∑ p ∈ (univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 ≠ p.2),
        (#{l | (p.1 ∈ (t l).1 ↔ p.2 ∈ (t l).1)} : ℝ)) / L) /
          #((univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 ≠ p.2)) = 1 / 3 := by
  have hpair : ∀ a : Tetrad,
      #{p : Fin 4 × Fin 4 | (p.1 ∈ a.1 ↔ p.2 ∈ a.1)} = 8 := by decide
  have hdistinct : ∀ a : Tetrad,
      #{p ∈ (univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 ≠ p.2) |
        (p.1 ∈ a.1 ↔ p.2 ∈ a.1)} = 4 := by decide
  have hpairs : #((univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 ≠ p.2)) = 12 := by decide
  have hswap :
      (∑ p : Fin 4 × Fin 4, (#{l | (p.1 ∈ (t l).1 ↔ p.2 ∈ (t l).1)} : ℝ)) =
        ∑ l, (#{p : Fin 4 × Fin 4 | (p.1 ∈ (t l).1 ↔ p.2 ∈ (t l).1)} : ℝ) := by
    simp only [Finset.card_filter]
    push_cast
    rw [Finset.sum_comm]
  have hswap' :
      (∑ p ∈ (univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 ≠ p.2),
          (#{l | (p.1 ∈ (t l).1 ↔ p.2 ∈ (t l).1)} : ℝ)) =
        ∑ l, (#{p ∈ (univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 ≠ p.2) |
          (p.1 ∈ (t l).1 ↔ p.2 ∈ (t l).1)} : ℝ) := by
    simp only [Finset.card_filter]
    push_cast
    rw [Finset.sum_comm]
  constructor
  · rw [hswap, Finset.sum_congr rfl fun l _ => congrArg Nat.cast (hpair (t l)),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [hL]
  · rw [hswap', Finset.sum_congr rfl fun l _ =>
      congrArg Nat.cast (hdistinct (t l)), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hpairs]
    norm_num [hL]

section genome

variable {ι α : Type} [DecidableEq α]

/-- **Expected fraction of the genome two haploid parasites share IBD.** For a probability law
`μ` on finitely many genome-wide outcomes `g : G` and loci `Fin L`, where `lab g l i` is the
founder whose allele copy the parasite `i` carries at locus `l`, the expectation under `μ` of the
fraction `#{l | lab g l i = lab g l j} / L` of loci at which `i` and `j` carry the same founder's
copy, `∑ g, (μ g).toReal * (#{l | lab g l i = lab g l j} / L)` (`0` when `L = 0`).

Source: W. Wong et al., *MalKinID*, Genetics 229 (2025), iyae197, Introduction and Fig. 1a:
genetic relatedness is the proportion of the genome that two parasites share IBD. -/
noncomputable def expectedIBDFraction {G : Type} [Fintype G] (μ : PMF G) {L : ℕ}
    (lab : G → Fin L → ι → α) (i j : ι) : ℝ :=
  ∑ g, (μ g).toReal * ((#{l | lab g l i = lab g l j} : ℝ) / L)

-- Linearity over loci: if the outcome `f l g` at every locus `l` has, under `μ`, the law of the
-- outcomes of `M`, the expected IBD fraction is the single-locus IBD probability, whatever the
-- dependence between loci.
theorem expectedIBDFraction_eq_ibd (M : LocusModel ι α) {G : Type} [Fintype G] (μ : PMF G)
    {L : ℕ} (hL : L ≠ 0) (f : Fin L → G → M.Outcome)
    (hf : ∀ l (F : M.Outcome → ℝ),
      ∑ g, (μ g).toReal * F (f l g) = (∑ ω, F ω) / Fintype.card M.Outcome)
    (i j : ι) : expectedIBDFraction μ (fun g l => M.label (f l g)) i j = M.ibd i j := by
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL
  have hsum : (∑ g, (μ g).toReal * ((#{l | M.label (f l g) i = M.label (f l g) j} : ℝ) / L)) =
      (∑ l, ∑ g, (μ g).toReal *
        (if M.label (f l g) i = M.label (f l g) j then (1 : ℝ) else 0)) / L := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc, Finset.card_filter, Nat.cast_sum]
    push_cast
    rfl
  rw [expectedIBDFraction, hsum,
    Finset.sum_congr rfl fun l _ => hf l fun ω => if M.label ω i = M.label ω j then 1 else 0,
    ← LocusModel.ibd_eq_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end genome

section pedigree

/-- **Parasites of the MalKinID outcrossed pedigree.** The parental strains `P1`, `P2`, `P3`, the
outcrossing mates `O21`, `O22`, `O31` from outside the pedigree, and the progeny `F11`, `F12`,
`A11`, `F21`, `F22`, `F31`.

Source: W. Wong et al., *MalKinID*, Genetics 229 (2025), iyae197, Fig. 3a: the parasites `P1`,
`P2`, `P3`, `F11`, `F12`, `F21`, `F22`, `F31`, `A11`, and unlabelled external parasites used
for outcrossing. -/
inductive Parasite
  | P1 | P2 | P3 | O21 | O22 | O31 | F11 | F12 | A11 | F21 | F22 | F31
  deriving DecidableEq

/-- **F1 siblings of the MalKinID outcrossed pedigree.** Whether the F1 progeny `F11`, `F12` are
full siblings, from two oocysts (`full`), or meiotic siblings, from one oocyst (`meiotic`).

Source: W. Wong et al., *MalKinID*, Genetics 229 (2025), iyae197, Results and Fig. 3: the
parental F1 strains `F11`, `F12` of the full avuncular and full cousin relationships are full
siblings or meiotic siblings. -/
inductive F1Siblings
  | full | meiotic

open LocusModel

/-- **Outcrossed haploid parasite pedigree of the MalKinID study.** The single-locus model of
the pedigree on `Parasite`, labelled by founders in `Parasite`: starting from the founders, each
carrying its own allele copy, the F1 progeny `F11` and `F12` of `P1 × P2` come from two crosses
(`F1Siblings.full`, full siblings from two oocysts) or from one meiosis as its products `0` and
`1` (`F1Siblings.meiotic`, meiotic siblings); then `A11` is the progeny of `P2 × P3`, `F21` of
`F11 × O21`, `F22` of `F12 × O22` and `F31` of `F21 × O31`, each by a cross.

Source: W. Wong et al., *MalKinID*, Genetics 229 (2025), iyae197, Fig. 3a: the parental strains
`P1`, `P2`, `P3`, the F1 progeny `F11`, `F12`, the progeny `A11` of `P2` and `P3`, and the
progeny `F21`, `F22`, `F31`, each with an external unrelated parasite. -/
def pedigree (s : F1Siblings) : LocusModel Parasite Parasite :=
  let f1 : LocusModel Parasite Parasite := match s with
    | .full => ((founders Parasite).cross .F11 .P1 .P2).cross .F12 .P1 .P2
    | .meiotic => (founders Parasite).meiosis .F11 .F12 .P1 .P2
  (((f1.cross .A11 .P2 .P3).cross .F21 .F11 .O21).cross .F22 .F12 .O22).cross .F31 .F21 .O31

/-- **Expected IBD relatedness of haploid parasite genealogies.** In single-locus models
`M : LocusModel ι α` of haploid parasite pedigrees (`LocusModel.ibd` the IBD probability,
`LocusModel.cross` the one sampled product of an oocyst, `LocusModel.meiosis` two products of one
oocyst under a balanced pattern of its four products, all six equally likely):

0. **Genome.** If `L ≠ 0`, `μ : PMF G` is a probability law on finitely many genome-wide
   outcomes `g : G`, and the outcome `f l g` at every locus `l : Fin L` has under `μ` the law of
   the outcomes of `M` (every `F` has expectation `∑ g, (μ g).toReal * F (f l g)` equal to its
   average over the outcomes of `M`), then the expected fraction of the genome that `i` and `j`
   share IBD is `M.ibd i j`, whatever the dependence between loci.
1. **Parent–child.** If `y` is neither `x` nor `z` and `M.ibd x z = 0`, the progeny `y` of `x`
   and `z` has IBD probability `1/2` with each parent in `M.cross y x z`; if `y₁ ≠ y₂` and
   neither `x` nor `z` is `y₁` or `y₂`, and `M.ibd x z = 0`, each of the products `y₁`, `y₂` of
   one oocyst of `x` and `z` has IBD probability `1/2` with each parent in
   `M.meiosis y₁ y₂ x z`.
2. **Full siblings.** If `y₁ ≠ y₂`, `x ≠ y₁`, `z ≠ y₁` and `M.ibd x z = 0`, the progeny `y₁` and
   `y₂` of two crosses of `x` and `z` have IBD probability `1/2` in
   `(M.cross y₁ x z).cross y₂ x z`.
3. **Meiotic siblings.** With all six balanced patterns equally likely, any two distinct
   products `i ≠ j` of one meiosis carry the same parent's copy with probability `1/3`; for each
   balanced pattern, two products drawn without replacement, all six pairs equally likely,
   carry the same parent's copy with probability `1/3`; and if `y₁ ≠ y₂` and `M.ibd x z = 0`,
   the products `y₁`, `y₂` of one oocyst of `x` and `z` have IBD probability `1/3` in
   `M.meiosis y₁ y₂ x z`.
4. **Each further outcrossed meiosis halves the relatedness.** If `w ≠ y` and `M.ibd w z = 0`,
   the progeny `y` of `x` and `z` has IBD probability `M.ibd w x / 2` with `w` in
   `M.cross y x z`; if `y₁ ≠ y₂`, `w` is neither `y₁` nor `y₂`, and `M.ibd w z = 0`, each of the
   products `y₁`, `y₂` of one oocyst of `x` and `z` has IBD probability `M.ibd w x / 2` with `w`
   in `M.meiosis y₁ y₂ x z`.

In the source's pedigree (`pedigree s`, with full or meiotic F1 siblings `F11`, `F12` of
`P1 × P2`), the founders `P1`, `P2`, `P3`, `O21`, `O22`, `O31` share nothing IBD with one
another, and the IBD probabilities are: parent–child `P1`, `F11`: `1/2`; full siblings `F11`,
`F12`: `1/2`, meiotic siblings: `1/3`; grandparent–grandchild `P1`, `F21` and half siblings
`F12`, `A11`: `1/4`; great-grandparent–great-grandchild `P1`, `F31` and half avuncular `A11`,
`F21`: `1/8`; full avuncular `F12`, `F21` and full cousins `F21`, `F22`: `1/4` and `1/8` when
`F11`, `F12` are full siblings, `1/6` and `1/12` when they are meiotic siblings.

Source: W. Wong et al., *MalKinID*, Genetics 229 (2025), iyae197: relatedness as the proportion
of the genome shared IBD (Introduction, Fig. 1a), the expected relatedness `0.5` of full
siblings and `0.33` of meiotic siblings (Introduction), the outcrossed pedigree (Fig. 3a), and
decimal values of the expected relatedness of each of these relationships (Table 1). -/
theorem expected_ibd_relatedness :
    (∀ {ι α : Type} [DecidableEq α] (M : LocusModel ι α) {G : Type} [Fintype G] (μ : PMF G)
      {L : ℕ}, L ≠ 0 → ∀ f : Fin L → G → M.Outcome,
      (∀ l (F : M.Outcome → ℝ),
        ∑ g, (μ g).toReal * F (f l g) = (∑ ω, F ω) / Fintype.card M.Outcome) →
      ∀ i j, expectedIBDFraction μ (fun g l => M.label (f l g)) i j = M.ibd i j) ∧
    (∀ {ι α : Type} [DecidableEq ι] [DecidableEq α] (M : LocusModel ι α) (x y z : ι),
      y ≠ x → y ≠ z → M.ibd x z = 0 →
      (M.cross y x z).ibd x y = 1 / 2 ∧ (M.cross y x z).ibd z y = 1 / 2) ∧
    (∀ {ι α : Type} [DecidableEq ι] [DecidableEq α] (M : LocusModel ι α) (x z y₁ y₂ : ι),
      y₁ ≠ y₂ → x ≠ y₁ → x ≠ y₂ → z ≠ y₁ → z ≠ y₂ → M.ibd x z = 0 →
      (M.meiosis y₁ y₂ x z).ibd x y₁ = 1 / 2 ∧ (M.meiosis y₁ y₂ x z).ibd x y₂ = 1 / 2 ∧
      (M.meiosis y₁ y₂ x z).ibd z y₁ = 1 / 2 ∧ (M.meiosis y₁ y₂ x z).ibd z y₂ = 1 / 2) ∧
    (∀ {ι α : Type} [DecidableEq ι] [DecidableEq α] (M : LocusModel ι α) (x z y₁ y₂ : ι),
      y₁ ≠ y₂ → x ≠ y₁ → z ≠ y₁ → M.ibd x z = 0 →
      ((M.cross y₁ x z).cross y₂ x z).ibd y₁ y₂ = 1 / 2) ∧
    (∀ {i j : Fin 4}, i ≠ j →
      (#{t : Tetrad | (i ∈ t.1 ↔ j ∈ t.1)} : ℝ) / Fintype.card Tetrad = 1 / 3) ∧
    (∀ t : Tetrad, (#{u ∈ (univ : Finset (Fin 4)).powersetCard 2 | u ⊆ t.1 ∨ u ⊆ t.1ᶜ} : ℝ) /
      #((univ : Finset (Fin 4)).powersetCard 2) = 1 / 3) ∧
    (∀ {ι α : Type} [DecidableEq ι] [DecidableEq α] (M : LocusModel ι α) (x z y₁ y₂ : ι),
      y₁ ≠ y₂ → M.ibd x z = 0 → (M.meiosis y₁ y₂ x z).ibd y₁ y₂ = 1 / 3) ∧
    (∀ {ι α : Type} [DecidableEq ι] [DecidableEq α] (M : LocusModel ι α) (w y x z : ι),
      w ≠ y → M.ibd w z = 0 → (M.cross y x z).ibd w y = M.ibd w x / 2) ∧
    (∀ {ι α : Type} [DecidableEq ι] [DecidableEq α] (M : LocusModel ι α) (w x z y₁ y₂ : ι),
      y₁ ≠ y₂ → w ≠ y₁ → w ≠ y₂ → M.ibd w z = 0 →
      (M.meiosis y₁ y₂ x z).ibd w y₁ = M.ibd w x / 2 ∧
        (M.meiosis y₁ y₂ x z).ibd w y₂ = M.ibd w x / 2) ∧
    (∀ (s : F1Siblings) (i j : Parasite), i ∈ [.P1, .P2, .P3, .O21, .O22, .O31] →
      j ∈ [.P1, .P2, .P3, .O21, .O22, .O31] → i ≠ j → (pedigree s).ibd i j = 0) ∧
    (∀ s : F1Siblings, (pedigree s).ibd .P1 .F11 = 1 / 2) ∧
    (pedigree .full).ibd .F11 .F12 = 1 / 2 ∧ (pedigree .meiotic).ibd .F11 .F12 = 1 / 3 ∧
    (∀ s : F1Siblings, (pedigree s).ibd .P1 .F21 = 1 / 4 ∧ (pedigree s).ibd .F12 .A11 = 1 / 4 ∧
      (pedigree s).ibd .P1 .F31 = 1 / 8 ∧ (pedigree s).ibd .A11 .F21 = 1 / 8) ∧
    (pedigree .full).ibd .F12 .F21 = 1 / 4 ∧ (pedigree .full).ibd .F21 .F22 = 1 / 8 ∧
    (pedigree .meiotic).ibd .F12 .F21 = 1 / 6 ∧ (pedigree .meiotic).ibd .F21 .F22 = 1 / 12 := by
  refine ⟨fun M _ _ μ _ hL f hf i j => expectedIBDFraction_eq_ibd M μ hL f hf i j, ?_, ?_, ?_,
    fun h => tetrad_same_copy h, drawn_pair_same_copy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ι α _ _ M x y z hyx hyz hxz
    rw [ibd_cross_of_ne_left M (Ne.symm hyx), ibd_cross_of_ne_left M (Ne.symm hyz), ibd_self,
      ibd_self, ibd_comm M z x, hxz]
    norm_num
  · intro ι α _ _ M x z y₁ y₂ hy hx₁ hx₂ hz₁ hz₂ hxz
    rw [ibd_meiosis_fst M hy hx₁ hx₂, ibd_meiosis_snd M hx₁ hx₂, ibd_meiosis_fst M hy hz₁ hz₂,
      ibd_meiosis_snd M hz₁ hz₂, ibd_self, ibd_self, ibd_comm M z x, hxz]
    norm_num
  · intro ι α _ _ M x z y₁ y₂ hy hx hz hxz
    rw [ibd_cross_of_ne_left _ hy, ibd_comm _ y₁ x, ibd_comm _ y₁ z, ibd_cross_of_ne_left M hx,
      ibd_cross_of_ne_left M hz, ibd_self, ibd_self, ibd_comm M z x, hxz]
    norm_num
  · intro ι α _ _ M x z y₁ y₂ hy hxz
    rw [ibd_meiosis_pair M hy, hxz]
    norm_num
  · intro ι α _ _ M w y x z hw hwz
    rw [ibd_cross_of_ne_left M hw, hwz, add_zero]
  · intro ι α _ _ M w x z y₁ y₂ hy hw₁ hw₂ hwz
    rw [ibd_meiosis_fst M hy hw₁ hw₂, ibd_meiosis_snd M hw₁ hw₂, hwz, add_zero]
    exact ⟨rfl, rfl⟩
  · intro s i j hi hj hij
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
    cases s <;> rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all [pedigree, ibd_cross, ibd_meiosis, ibd_founders]
  · intro s
    cases s <;> simp [pedigree, ibd_cross, ibd_meiosis, ibd_founders]
  · refine ⟨?_, ?_, fun s => ?_, ?_, ?_, ?_, ?_⟩
    all_goals (try cases s) <;> simp [pedigree, ibd_cross, ibd_meiosis, ibd_founders] <;> norm_num

end pedigree

end Domains.Biology.Epidemiology.HaploidParasiteRelatedness
