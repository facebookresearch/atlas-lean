/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.PopulationStructure.AdmixtureCrossValidation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Tests for cross-validation in the admixture model

Closed checks:

- the deviance at the three genotypes: $d(1, 1) = 0$, $d(0, 1) = d(2, 1) = 2 \ln 2$, and
  $d(1, 0) = \infty$, by `deviance_eq_zero_iff_and_eq_top_iff`;
- with no entry masked, the log-likelihood of one individual and one SNP with uniform parameters
  is its admixture log-likelihood, and its logarithm of the likelihood agrees with it;
- one entry with genotype $1$, two folds and one population: the frequency $1/2$ maximizes the
  likelihood of the fold that keeps the entry, and the number $1$ is a cross-validated choice;
- one entry with genotype $0$ in fold $0$ of two folds and the grid $\{1\}$: the likelihood
  $(1 - f)^2$ of the fold that keeps the entry is maximal only at $f = 0$, on the boundary, and
  `exists_isCrossValidatedChoice` gives fits and a cross-validated choice.

The definitions are real-valued and not executable.
-/

@[expose] public section

namespace Cslib.Bioinformatics.PopulationStructure.AdmixtureEM

open Real

/-! ## The deviance -/

example : deviance 1 1 = 0 :=
  ((deviance_eq_zero_iff_and_eq_top_iff 1 (by norm_num) (by norm_num)).1).2 (by norm_num)

example : (deviance 0 1).toReal = 2 * log 2 := by
  rw [(deviance_eq_zero_iff_and_eq_top_iff 0 (by norm_num) (by norm_num)).2.2
    (by norm_num) (by norm_num)]
  norm_num

example : (deviance 2 1).toReal = 2 * log 2 := by
  rw [(deviance_eq_zero_iff_and_eq_top_iff 2 (by norm_num) (by norm_num)).2.2
    (by norm_num) (by norm_num)]
  norm_num

example : deviance 1 0 = ⊤ :=
  ((deviance_eq_zero_iff_and_eq_top_iff 1 le_rfl (by norm_num)).2.1).2 (Or.inl ⟨rfl, by decide⟩)

/-! ## Uniform parameters -/

/-- One individual and one SNP, with ancestry $1/k$ from each of $k$ populations and reference
frequency $1/2$. -/
noncomputable def uniform (k : ℕ) (hk : 0 < k) : Params (Fin 1) (Fin 1) (Fin k) where
  Q _ _ := 1 / k
  F _ _ := 1 / 2
  Q_pos _ _ := by positivity
  Q_sum _ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  F_pos _ _ := by norm_num
  F_lt_one _ _ := by norm_num

example (g : Fin 1 → Fin 1 → Fin 3) :
    maskedLogLik g Finset.univ (uniform 2 two_pos).Q (uniform 2 two_pos).F =
      admixtureLogLik g (uniform 2 two_pos) :=
  maskedLogLik_univ g _

example (g : Fin 1 → Fin 1 → Fin 3) :
    Real.log (maskedLik g Finset.univ (uniform 2 two_pos).Q (uniform 2 two_pos).F) =
      maskedLogLik g Finset.univ (uniform 2 two_pos).Q (uniform 2 two_pos).F :=
  log_maskedLik g _ _ _ fun x _ => by
    constructor <;> norm_num [uniform, Fin.sum_univ_two]

/-! ## An interior maximizer -/

/-- The grid $\{1\}$ and, for each fold, the fit with ancestry $1$ and frequency $1/2$. -/
noncomputable def halfFit (v : ℕ) :
    (k : ({1} : Finset ℕ)) → Fin v → (Fin 1 → Fin k → ℝ) × (Fin k → Fin 1 → ℝ) :=
  fun _ _ => (fun _ _ => 1, fun _ _ => 1 / 2)

/-- One entry with genotype $1$ in fold $0$ of two folds: the number $1$ is a cross-validated
choice, with the fits of `halfFit`. The fold that keeps the entry has the likelihood
$p (1 - p) \le 1/4$, attained at $p = 1/2$. -/
example : IsCrossValidatedChoice (fun (_ : Fin 1) (_ : Fin 1) => (1 : Fin 3)) Finset.univ
    (fun _ => (0 : Fin 2)) {1} (halfFit 2) ⟨1, by simp⟩ := by
  refine ⟨fun k m => ?_, fun k => ?_⟩
  · obtain ⟨k, hk⟩ := k
    simp only [Finset.mem_singleton] at hk
    subst hk
    refine ⟨⟨fun _ _ => zero_le_one, fun _ => by simp [halfFit], fun _ _ => by
      norm_num [halfFit]⟩, fun θ _ => ?_⟩
    fin_cases m
    · simp [maskedLik]
    · simp only [maskedLik, halfFit, Fin.isValue, Fin.val_one, pow_one, Nat.reduceSub]
      rw [Finset.prod_filter, Finset.prod_filter]
      norm_num [Fintype.prod_prod_type]
      nlinarith [sq_nonneg (θ.1 0 0 * θ.2 0 0 - 1 / 2)]
  · obtain ⟨k, hk⟩ := k
    simp only [Finset.mem_singleton] at hk
    subst hk
    exact le_rfl

/-! ## A boundary maximizer -/

/-- One entry with genotype $0$ in fold $0$ of two folds and the grid $\{1\}$: a cross-validated
choice exists, although the likelihood $(1 - f)^2$ of the fold that keeps the entry is maximal only
at the boundary $f = 0$. -/
example : ∃ fit, ∃ k₀, IsCrossValidatedChoice (fun (_ : Fin 1) (_ : Fin 1) => (0 : Fin 3))
    Finset.univ (fun _ => (0 : Fin 2)) {1} fit k₀ := by
  obtain ⟨⟨fit, hfit⟩, hchoice⟩ := exists_isCrossValidatedChoice
    (fun (_ : Fin 1) (_ : Fin 1) => (0 : Fin 3)) Finset.univ (fun _ => (0 : Fin 2)) {1}
    (by simp) (by simp)
  exact ⟨fit, hchoice fit hfit⟩

end Cslib.Bioinformatics.PopulationStructure.AdmixtureEM
