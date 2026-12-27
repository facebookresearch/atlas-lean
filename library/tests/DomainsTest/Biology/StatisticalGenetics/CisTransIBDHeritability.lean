/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.CisTransIBDHeritability
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.NormNum

/-! Tests for the cis and trans heritability analysis from local and genome-wide IBD: with a
single genome block the cis and trans components are not identifiable, the genome-wide IBD of
identical blocks is that block, and the cis proportion is undefined when the mean components
sum to zero. -/

namespace DomainsTest.Biology.StatisticalGenetics.CisTransIBDHeritability

open WantedExt.Biology.CisTransIBDHeritabilityWanted
open MathlibExt.Biology.StatisticalGenetics.LDScore (IsStandardized)

/-- With a single genome block, each gene's local IBD is the genome-wide IBD, so the cis and
trans components are not identifiable: the cis–trans covariance map is not injective. -/
example (N G : ℕ) (hN : 0 < N) (hG : 0 < G) (blocks : Fin 1 → Matrix (Fin N) (Fin N) ℝ)
    (geneBlock : Fin G → Fin 1) (hlocal : ∀ b s t, blocks b s t ∈ ({0, 1 / 2, 1} : Set ℝ))
    (hdiag : ∀ b s, blocks b s s = 1) (expression : Matrix (Fin N) (Fin G) ℝ)
    (hstd : IsStandardized expression) (g : Fin G) :
    ¬ Function.Injective
      ((cisTransIBDAnalysis N G 1 hN hG one_pos blocks geneBlock hlocal hdiag expression
        hstd).val.cisTransCov g) := by
  obtain ⟨h1, -, -, h4, -, -, -, -, -, -, -, -, -, -, -, -, -, h18⟩ :=
    (cisTransIBDAnalysis N G 1 hN hG one_pos blocks geneBlock hlocal hdiag expression hstd).2
  rw [h18, LinearIndependent.pair_iff]
  intro hli
  have hΓ : (cisTransIBDAnalysis N G 1 hN hG one_pos blocks geneBlock hlocal hdiag expression
      hstd).val.geneIBD g = (cisTransIBDAnalysis N G 1 hN hG one_pos blocks geneBlock hlocal hdiag
      expression hstd).val.genomeIBD := by
    ext s t
    rw [h4, h1, Fin.sum_univ_one, Nat.cast_one, div_one, Subsingleton.elim (geneBlock g) 0]
  have h := hli 1 (-1) (by rw [hΓ]; simp)
  norm_num at h

/-- The genome-wide IBD of `B` identical blocks is that block. -/
example (N G B : ℕ) (hN : 0 < N) (hG : 0 < G) (hB : 0 < B) (M : Matrix (Fin N) (Fin N) ℝ)
    (geneBlock : Fin G → Fin B) (hlocal : ∀ (_ : Fin B) s t, M s t ∈ ({0, 1 / 2, 1} : Set ℝ))
    (hdiag : ∀ (_ : Fin B) s, M s s = 1) (expression : Matrix (Fin N) (Fin G) ℝ)
    (hstd : IsStandardized expression) :
    (cisTransIBDAnalysis N G B hN hG hB (fun _ => M) geneBlock hlocal hdiag expression
      hstd).val.genomeIBD = M := by
  ext s t
  have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  rw [(cisTransIBDAnalysis N G B hN hG hB (fun _ => M) geneBlock hlocal hdiag expression
    hstd).2.1 s t]
  simp [hB']

/-- The cis proportion is undefined when the mean cis and trans components sum to zero. -/
example (N G B : ℕ) (hN : 0 < N) (hG : 0 < G) (hB : 0 < B)
    (blocks : Fin B → Matrix (Fin N) (Fin N) ℝ) (geneBlock : Fin G → Fin B)
    (hlocal : ∀ b s t, blocks b s t ∈ ({0, 1 / 2, 1} : Set ℝ))
    (hdiag : ∀ b s, blocks b s s = 1) (expression : Matrix (Fin N) (Fin G) ℝ)
    (hstd : IsStandardized expression) :
    (cisTransIBDAnalysis N G B hN hG hB blocks geneBlock hlocal hdiag expression
      hstd).val.cisProportion (fun _ => (1, -1)) = none := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h16, h17, -⟩ :=
    (cisTransIBDAnalysis N G B hN hG hB blocks geneBlock hlocal hdiag expression hstd).2
  rw [h17, h16]
  simp [← add_div]

end DomainsTest.Biology.StatisticalGenetics.CisTransIBDHeritability
