/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.SynonymousConstraint
import Mathlib.Tactic.NormNum

/-!
# Tests for the likelihood ratio test for excess synonymous constraint

* The four cases of the Muse–Gaut rates, and a rate between codons that differ at two
  positions, on six codons of the standard genetic code: `AAA` and `AAG` (lysine), `AAC`
  (asparagine), `AGA` (arginine), `GGA` and `GGC` (glycine). The rates use the base frequency of
  the target codon's base at the changed position.
* The F3x4 frequencies are uniform for uniform base frequencies, and `0` when the base
  frequencies are.
* On a tree with one leaf the site likelihood is the F3x4 frequency of the leaf's codon, every
  admissible model with positive frequencies is a global fit, and the likelihood ratio statistic
  of every window is `0`.
* The null window model with nonsynonymous rate `1` is the global model.
* A window with estimated synonymous rate `1`, or tested with no windows counted, is not a
  synonymous constraint element.
-/

namespace DomainsTest.Biology.Phylogenetics.SynonymousConstraint

open Finset
open Domains.Biology.Phylogenetics.SynonymousConstraint
open MathlibExt.Biology.Phylogenetics.CodonModel (Codon diffPositions IsSingleChange
  IsTransitionChange)
open Cslib.Bioinformatics.Phylogenetics (BranchLengthTree)

/-! ### Six codons -/

/-- Amino acids of the example codons. -/
inductive AminoAcid
  | lys
  | asn
  | arg
  | gly
  deriving DecidableEq

-- The words `AAA`, `AAG`, `AAC`, `AGA`, `GGA`, `GGC`, with `A, C, G, T` as `0, 1, 2, 3`.
private def word : Fin 6 → Codon :=
  ![![0, 0, 0], ![0, 0, 2], ![0, 0, 1], ![0, 2, 0], ![2, 2, 0], ![2, 2, 1]]

-- Their amino acids in the standard genetic code.
private def aminoAcid : Fin 6 → AminoAcid := ![.lys, .lys, .asn, .arg, .gly, .gly]

-- `AAA → AAG`: a synonymous transition (`A → G` at the third position).
example (π : Fin 3 → Fin 4 → ℝ) (κ s r : ℝ) :
    mg94Rate π word aminoAcid κ s r 0 1 = κ * s * π 2 2 := by
  rw [mg94Rate_of_ne _ _ _ _ _ _ (by decide)]
  have h1 : IsSingleChange (word 0) (word 1) := by decide
  have h2 : IsTransitionChange (word 0) (word 1) := by decide
  have h3 : diffPositions (word 0) (word 1) = {2} := by decide
  have h4 : aminoAcid 0 = aminoAcid 1 := by decide
  simp only [mg94Jump, h1, h2, h3, h4, ↓reduceIte, sum_singleton]
  rfl

-- `GGA → GGC`: a synonymous transversion (`A → C` at the third position).
example (π : Fin 3 → Fin 4 → ℝ) (κ s r : ℝ) :
    mg94Rate π word aminoAcid κ s r 4 5 = s * π 2 1 := by
  rw [mg94Rate_of_ne _ _ _ _ _ _ (by decide)]
  have h1 : IsSingleChange (word 4) (word 5) := by decide
  have h2 : ¬IsTransitionChange (word 4) (word 5) := by decide
  have h3 : diffPositions (word 4) (word 5) = {2} := by decide
  have h4 : aminoAcid 4 = aminoAcid 5 := by decide
  simp only [mg94Jump, h1, h2, h3, h4, ↓reduceIte, sum_singleton, one_mul]
  rfl

-- `AAA → AGA`: a nonsynonymous transition (`A → G` at the second position, lysine to arginine).
example (π : Fin 3 → Fin 4 → ℝ) (κ s r : ℝ) :
    mg94Rate π word aminoAcid κ s r 0 3 = κ * r * π 1 2 := by
  rw [mg94Rate_of_ne _ _ _ _ _ _ (by decide)]
  have h1 : IsSingleChange (word 0) (word 3) := by decide
  have h2 : IsTransitionChange (word 0) (word 3) := by decide
  have h3 : diffPositions (word 0) (word 3) = {1} := by decide
  have h4 : aminoAcid 0 ≠ aminoAcid 3 := by decide
  simp only [mg94Jump, h1, h2, h3, h4, ↓reduceIte, sum_singleton]
  rfl

-- `AAA → AAC`: a nonsynonymous transversion (`A → C` at the third position, lysine to
-- asparagine).
example (π : Fin 3 → Fin 4 → ℝ) (κ s r : ℝ) :
    mg94Rate π word aminoAcid κ s r 0 2 = r * π 2 1 := by
  rw [mg94Rate_of_ne _ _ _ _ _ _ (by decide)]
  have h1 : IsSingleChange (word 0) (word 2) := by decide
  have h2 : ¬IsTransitionChange (word 0) (word 2) := by decide
  have h3 : diffPositions (word 0) (word 2) = {2} := by decide
  have h4 : aminoAcid 0 ≠ aminoAcid 2 := by decide
  simp only [mg94Jump, h1, h2, h3, h4, ↓reduceIte, sum_singleton, one_mul]
  rfl

-- The reverse change `AAG → AAA` uses the frequency of `A`, the base of the target codon.
example (π : Fin 3 → Fin 4 → ℝ) (κ s r : ℝ) :
    mg94Rate π word aminoAcid κ s r 1 0 = κ * s * π 2 0 := by
  rw [mg94Rate_of_ne _ _ _ _ _ _ (by decide)]
  have h1 : IsSingleChange (word 1) (word 0) := by decide
  have h2 : IsTransitionChange (word 1) (word 0) := by decide
  have h3 : diffPositions (word 1) (word 0) = {2} := by decide
  have h4 : aminoAcid 1 = aminoAcid 0 := by decide
  simp only [mg94Jump, h1, h2, h3, h4, ↓reduceIte, sum_singleton]
  rfl

-- `AAA → GGA`: the words differ at two positions, so the rate is `0`.
example (π : Fin 3 → Fin 4 → ℝ) (κ s r : ℝ) : mg94Rate π word aminoAcid κ s r 0 4 = 0 := by
  rw [mg94Rate_of_ne _ _ _ _ _ _ (by decide)]
  have h1 : ¬IsSingleChange (word 0) (word 4) := by decide
  simp only [mg94Jump, h1, ↓reduceIte]

/-! ### F3x4 frequencies -/

-- With every base frequency `1 / 4`, each of the six codons has frequency `1 / 6`.
example (i : Fin 6) : f3x4Freq (fun _ _ => 1 / 4) word i = 1 / 6 := by
  simp only [f3x4Freq, prod_const, card_univ, Fintype.card_fin, sum_const, nsmul_eq_mul]
  norm_num

-- With every base frequency `0`, every codon frequency is `0`.
example (i : Fin 6) : f3x4Freq (fun _ _ => 0) word i = 0 := by
  simp [f3x4Freq]

/-! ### A tree with one leaf -/

-- Codon model data on the tree with one leaf, uniform base frequencies and ratios `1`.
private noncomputable def leafData : MG94Data Unit (Fin 6) AminoAcid :=
  ⟨.leaf (), fun _ _ => 1 / 4, word, aminoAcid, 1, 1⟩

private theorem leafData_admissible : leafData.IsAdmissible := by
  refine ⟨trivial, fun _ _ => by norm_num [leafData], ?_, zero_le_one, zero_le_one⟩
  simp only [leafData, prod_const, card_univ, Fintype.card_fin, sum_const, nsmul_eq_mul]
  norm_num

-- On a tree with one leaf the site likelihood is the F3x4 frequency of the leaf's codon,
-- whatever the rates.
private theorem siteLik_leaf (D : MG94Data Unit (Fin 6) AminoAcid) (hD : D.tree = .leaf ())
    (s r : ℝ) (x : Unit → Fin 6) : D.siteLik s r x = f3x4Freq D.baseFreq D.nuc (x ()) := by
  rw [MG94Data.siteLik, hD, BranchLengthTree.columnLik,
    Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning.likelihood_eq_sum_prune]
  simp [BranchLengthTree.toTree, Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning.prune,
    Pi.single_apply]

private theorem siteLik_leafData_pos (s r : ℝ) (x : Unit → Fin 6) :
    0 < leafData.siteLik s r x := by
  rw [siteLik_leaf leafData rfl, show f3x4Freq leafData.baseFreq leafData.nuc (x ()) = 1 / 6 by
    simp only [leafData, f3x4Freq, prod_const, card_univ, Fintype.card_fin, sum_const,
      nsmul_eq_mul]
    norm_num]
  norm_num

-- Every admissible model on the tree with one leaf is a global fit: its log-likelihood does not
-- depend on the branch lengths or on `R`.
example (X : Fin 3 → Unit → Fin 6) : leafData.IsGlobalFit X := by
  refine ⟨leafData_admissible, fun h => siteLik_leafData_pos _ _ _, ?_⟩
  intro D' _ hshape hπ hnuc _ _ _
  have htree : D'.tree = .leaf () := by
    cases ht : D'.tree with
    | leaf l => rfl
    | node a l b r =>
      rw [ht] at hshape
      simp [leafData, shape] at hshape
  refine le_of_eq (sum_congr rfl fun h _ => ?_)
  rw [siteLik_leaf D' htree, siteLik_leaf leafData rfl, hπ, hnuc]

-- On the tree with one leaf the likelihood ratio statistic of every window is `0`.
example (X : Fin 3 → Unit → Fin 6) (W : Finset (Fin 3)) : leafData.windowStatistic X W = 0 := by
  have hconst : ∀ a b, leafData.windowLogLik X W a b = leafData.logLik X := by
    intro a b
    refine sum_congr rfl fun h _ => ?_
    simp only [MG94Data.windowSiteLik]
    split_ifs <;> simp only [siteLik_leaf leafData rfl]
  have hpos : ∀ a b h, 0 < leafData.windowSiteLik X W a b h := fun a b h => by
    unfold MG94Data.windowSiteLik
    split_ifs <;> exact siteLik_leafData_pos _ _ _
  have h0 : leafData.nullMaxLogLik X W = leafData.logLik X := by
    have hne : ({b | 0 ≤ b ∧ ∀ h, 0 < leafData.windowSiteLik X W 1 b h} : Set ℝ).Nonempty :=
      ⟨0, le_rfl, hpos 1 0⟩
    rw [MG94Data.nullMaxLogLik, show (fun b => leafData.windowLogLik X W 1 b) =
      fun _ => leafData.logLik X from funext fun b => hconst 1 b, hne.image_const, csSup_singleton]
  have h1 : leafData.altMaxLogLik X W = leafData.logLik X := by
    have hne : ({p | 0 < p.1 ∧ 0 ≤ p.2 ∧ ∀ h, 0 < leafData.windowSiteLik X W p.1 p.2 h} :
        Set (ℝ × ℝ)).Nonempty := ⟨(1, 0), one_pos, le_rfl, hpos 1 0⟩
    rw [MG94Data.altMaxLogLik, show (fun p : ℝ × ℝ => leafData.windowLogLik X W p.1 p.2) =
      fun _ => leafData.logLik X from funext fun p => hconst p.1 p.2, hne.image_const,
      csSup_singleton]
  rw [MG94Data.windowStatistic, h0, h1,
    MathlibExt.Probability.Statistics.NestedMixtureLRT.lrtStatistic, sub_self, mul_zero]

/-! ### The window models -/

-- The null window model with nonsynonymous rate `1` is the global model.
example {Lf : Type*} (D : MG94Data Lf (Fin 6) AminoAcid) {n : ℕ} (X : Fin n → Lf → Fin 6)
    (W : Finset (Fin n)) : D.windowLogLik X W 1 1 = D.logLik X := by
  refine sum_congr rfl fun h _ => ?_
  simp only [MG94Data.windowSiteLik, one_mul, ite_self]

-- A window whose estimated synonymous rate is `1` is not a synonymous constraint element.
example {Lf : Type*} (D : MG94Data Lf (Fin 6) AminoAcid) {n : ℕ} (X : Fin n → Lf → Fin 6)
    (W : Finset (Fin n)) (b level : ℝ) (m : ℕ) :
    ¬D.IsSynonymousConstraintElement X W 1 b level m :=
  fun h => lt_irrefl _ h.2.2.1

-- With no windows counted, the threshold is `0` and no window is a synonymous constraint
-- element.
example {Lf : Type*} (D : MG94Data Lf (Fin 6) AminoAcid) {n : ℕ} (X : Fin n → Lf → Fin 6)
    (W : Finset (Fin n)) (a b level : ℝ) : ¬D.IsSynonymousConstraintElement X W a b level 0 := by
  rintro ⟨-, -, -, h⟩
  rw [Nat.cast_zero, div_zero] at h
  exact absurd h (not_lt.2 ENNReal.toReal_nonneg)

end DomainsTest.Biology.Phylogenetics.SynonymousConstraint
