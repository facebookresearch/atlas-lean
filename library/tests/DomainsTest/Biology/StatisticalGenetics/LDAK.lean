/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.LDAK
public import Mathlib.Tactic.NormNum

open WantedExt.Biology.LDAKWanted

#check @ldakGRM

-- Unit weights recover the GREML matrix of the standardized genotypes.
example {N M : ℕ} (x : Matrix (Fin N) (Fin (M + 1)) ℝ) (p : Fin (M + 1) → ℝ)
    (hx : ∀ i k, x i k = 0 ∨ x i k = 1 ∨ x i k = 2) (hp : ∀ k, 0 < p k ∧ p k < 1) :
    (ldakGRM x p (fun _ => 1) hx hp (fun _ => zero_le_one) ⟨0, one_ne_zero⟩).1 =
      MathlibExt.Biology.StatisticalGenetics.GREML.grm
        (Domains.Biology.PopulationGenetics.LogitLinearMixedModel.standardizedGenotype x p) :=
  (ldakGRM x p (fun _ => 1) hx hp (fun _ => zero_le_one) ⟨0, one_ne_zero⟩).2.2 fun _ => rfl

-- The hypotheses are satisfiable: two individuals homozygous for the ancestral allele at one
-- SNP of frequency one half, with unit weight.
example : ∃ (x : Matrix (Fin 2) (Fin 1) ℝ) (p w : Fin 1 → ℝ),
    (∀ i k, x i k = 0 ∨ x i k = 1 ∨ x i k = 2) ∧ (∀ k, 0 < p k ∧ p k < 1) ∧
      (∀ k, 0 ≤ w k) ∧ ∃ k, w k ≠ 0 :=
  ⟨0, fun _ => 1 / 2, fun _ => 1, fun _ _ => Or.inl rfl, fun _ => by norm_num,
    fun _ => zero_le_one, ⟨0, one_ne_zero⟩⟩
