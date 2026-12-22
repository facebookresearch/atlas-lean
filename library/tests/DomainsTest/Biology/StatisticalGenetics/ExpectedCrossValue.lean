/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.ExpectedCrossValue

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open Domains.Biology.StatisticalGenetics.ExpectedCrossValue

namespace DomainsTest.Biology.StatisticalGenetics.ExpectedCrossValue

/-! ### The recursion `φ` -/

-- The source's base cases `φ_1 = 0` and `φ_2 = r_1`, and one step of the recursion.
example (r : Fin 2 → ℝ) : phi r 0 = 0 ∧ phi r 1 = r 0 ∧ phi r 2 = r 1 + (1 - 2 * r 1) * r 0 := by
  refine ⟨phi_zero r, phi_one r, ?_⟩
  have h := phi_succ r 1
  rw [show (Fin.succ 1 : Fin 3) = 2 from rfl, show (Fin.castSucc 1 : Fin 3) = 1 from rfl,
    phi_one] at h
  exact h

-- Without recombination nothing switches: `φ_i(0) = 0` at every locus.
theorem phi_zero_vector {n : ℕ} (i : Fin (n + 1)) : phi (fun _ : Fin n => (0 : ℝ)) i = 0 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ k ih => rw [phi_succ, ih]; ring

/-! ### The inheritance distribution -/

-- On a single locus the inheritance distribution is the Bernoulli law with `P(J_0 = 0) = α₀`.
example (α₀ : I) :
    inheritanceDist (n := 0) Fin.elim0 α₀ (fun _ => 0) = ENNReal.ofReal α₀ ∧
      inheritanceDist (n := 0) Fin.elim0 α₀ (fun _ => 1) = ENNReal.ofReal (1 - α₀) := by
  simp [inheritanceDist_apply]

-- The defining conditions, Proposition 1 and Corollary 1 for the law itself (`J = id`).
example (r : Fin 2 → I) (α₀ : I) (k : Fin 2) :
    (inheritanceDist r α₀).toMeasure.real {j | j k.succ = j k.castSucc} = 1 - r k :=
  ((inheritanceDist_spec HasLaw.id).2.2 k).1

example (r : Fin 2 → I) (α₀ : I) (i : Fin 3) :
    (inheritanceDist r α₀).toMeasure.real {j | j i = 0} =
      α₀ + (1 - 2 * α₀) * phi (fun k => (r k : ℝ)) i :=
  (inheritanceDist_marginal HasLaw.id i).1

example (r : Fin 2 → I) {α₀ : I} (hα₀ : (α₀ : ℝ) = 1 / 2) (i : Fin 3) :
    ∫ j, (j i : ℝ) ∂(inheritanceDist r α₀).toMeasure = 1 / 2 :=
  (inheritanceDist_marginal_half hα₀ HasLaw.id i).2.2

-- Between two loci, `J_1 ≠ J_0` exactly when the chain switches once: probability `r_0`.
example (r : Fin 1 → I) (α₀ : I) :
    (inheritanceDist r α₀).toMeasure.real {j | j 1 ≠ j 0} = r 0 := by
  have h := inheritanceDist_ne_zero_coord (HasLaw.id (μ := (inheritanceDist r α₀).toMeasure)) 1
  rwa [phi_one] at h

-- With `α₀ = 1` and no recombination, every locus is copied from the first column.
example (r : Fin 2 → I) (hr : ∀ k, (r k : ℝ) = 0) (i : Fin 3) :
    (inheritanceDist r 1).toMeasure.real {j | j i = 0} = 1 := by
  have h : (inheritanceDist r 1).toMeasure.real {j | j i = 0} = _ :=
    (inheritanceDist_marginal HasLaw.id i).1
  rw [h, show (fun k => (r k : ℝ)) = fun _ => 0 from funext hr, phi_zero_vector]
  simp

/-! ### The hypotheses of `crossValues_of_iIndepFun` are satisfiable

On the product of three copies of the inheritance distribution, the three coordinates are
independent random vectors with that law. -/

section Witness

variable (r : Fin 1 → I) (α₀ : I)

theorem coordinates_iIndepFun :
    iIndepFun ![fun J : Fin 3 → Fin 2 → Fin 2 => J 0, fun J => J 1, fun J => J 2]
      (Measure.pi fun _ : Fin 3 => (inheritanceDist r α₀).toMeasure) := by
  have h := iIndepFun_pi (μ := fun _ : Fin 3 => (inheritanceDist r α₀).toMeasure)
    (X := fun _ (x : Fin 2 → Fin 2) => x) fun _ => aemeasurable_id
  convert h using 1
  funext k
  fin_cases k <;> rfl

theorem coordinate_hasLaw (k : Fin 3) :
    HasLaw (fun J : Fin 3 → Fin 2 → Fin 2 => J k) (inheritanceDist r α₀).toMeasure
      (Measure.pi fun _ : Fin 3 => (inheritanceDist r α₀).toMeasure) :=
  (measurePreserving_eval (fun _ : Fin 3 => (inheritanceDist r α₀).toMeasure) k).hasLaw

example (L₁ L₂ : GenotypeMatrix 2) :
    ∫ J, ∑ i, (crossGamete L₁ L₂ (J 0) (J 1) (J 2) i : ℝ)
        ∂(Measure.pi fun _ : Fin 3 => (inheritanceDist r α₀).toMeasure) =
      expectedCrossValue L₁ L₂ r α₀ :=
  (crossValues_of_iIndepFun L₁ L₂ (coordinate_hasLaw r α₀ 0) (coordinate_hasLaw r α₀ 1)
    (coordinate_hasLaw r α₀ 2) (coordinates_iIndepFun r α₀)).1

end Witness

/-! ### Expected and predicted cross values on examples -/

-- The gamete of the child copies the first parent where `J³_i = 0` and the second elsewhere.
example (L₁ L₂ : GenotypeMatrix 2) :
    crossGamete L₁ L₂ ![0, 1] ![1, 1] ![0, 1] = ![L₁ 0 0, L₂ 1 1] := by
  funext i
  fin_cases i <;> simp [crossGamete_apply]

-- Two loci under unbiased segregation: one quarter of the number of desirable alleles among the
-- eight parental alleles.
example (r : Fin 1 → I) {α₀ : I} (hα₀ : (α₀ : ℝ) = 1 / 2) :
    expectedCrossValue !![1, 0; 1, 1] !![0, 0; 1, 0] r α₀ = 1 := by
  rw [expectedCrossValue_half _ _ r hα₀]
  simp [Fin.sum_univ_two]
  norm_num

-- With `α₀ = 1` and no recombination, the expected cross value counts the desirable alleles of
-- the first parent's first column.
example (L₁ L₂ : GenotypeMatrix 3) (r : Fin 2 → I) (hr : ∀ k, (r k : ℝ) = 0) :
    expectedCrossValue L₁ L₂ r 1 = ∑ i, (L₁ i 0 : ℝ) := by
  rw [expectedCrossValue_eq, show (fun k => (r k : ℝ)) = fun _ => 0 from funext hr]
  simp [phi_zero_vector]

-- Parents with only desirable alleles always pass on an all-desirable gamete.
example (r : Fin 2 → I) (α₀ : I) :
    predictedCrossValue (Matrix.of fun _ _ => 1) (Matrix.of fun _ _ => 1) r α₀ = 1 := by
  have h : {J : Fin 3 → Fin 3 → Fin 2 | ∀ i,
      crossGamete (Matrix.of fun _ _ => 1) (Matrix.of fun _ _ => 1) (J 0) (J 1) (J 2) i = 1} =
      Set.univ := by
    ext J
    simp [crossGamete_apply]
  rw [predictedCrossValue, h, probReal_univ]

end DomainsTest.Biology.StatisticalGenetics.ExpectedCrossValue
