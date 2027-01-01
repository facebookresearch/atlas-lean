/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype
public import MathlibExt.Analysis.Fourier.BooleanCube
import MathlibExt.Combinatorics.Words.WordCounting
import MathlibExt.Complexity.VectorSignSumMoments
import Mathlib.Tactic

/-!
# First moments of sign sums

The scalar second moment controls the norm of a tuple seen through a single functional.
The vector first moment also decreases under deletion and contraction of coefficients.
-/

@[expose] public section

namespace MathlibExt.Analysis.TypeCotypeContinuumSubspacesAMR138Problem0008Wanted

/-- The Rademacher average `2⁻ⁿ ∑_ε ‖∑ᵢ εᵢ xᵢ‖` over all sign vectors `ε ∈ {-1, 1}ⁿ`. -/
noncomputable def rademacherAverage {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (x : Fin n → X) : ℝ :=
  (∑ ε : Fin n → Bool, ‖∑ i, (if ε i then (1 : ℝ) else -1) • x i‖) / 2 ^ n

/-- `X` has (Rademacher) type `p`: `2⁻ⁿ ∑_ε ‖∑ᵢ εᵢ xᵢ‖ ≤ C (∑ᵢ ‖xᵢ‖ᵖ)^{1/p}` for all finite
families `(xᵢ)`. -/
def HasType (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (p : ℝ) : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (x : Fin n → X), rademacherAverage x ≤ C * (∑ i, ‖x i‖ ^ p) ^ (1 / p)

/-- `X` has (Rademacher) cotype `q`: `(∑ᵢ ‖xᵢ‖^q)^{1/q} ≤ C 2⁻ⁿ ∑_ε ‖∑ᵢ εᵢ xᵢ‖` for all finite
families `(xᵢ)`. -/
def HasCotype (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (q : ℝ) : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (x : Fin n → X), (∑ i, ‖x i‖ ^ q) ^ (1 / q) ≤ C * rademacherAverage x

namespace SignBlocks

open Finset
open scoped BigOperators
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {n k : ℕ}

open BooleanCube (cubeVal)
open MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype

/-- The first moment as a uniform expectation, by `BooleanCube.expect_eq_sum_div_two_pow`. -/
theorem rad_eq (x : Fin n → X) :
    rademacherAverage x = 𝔼 ε : Fin n → Bool, ‖∑ i, cubeVal (ε i) • x i‖ := by
  rw [BooleanCube.expect_eq_sum_div_two_pow]
  have he (a : Bool) : (if a then (1 : ℝ) else -1) = cubeVal a := by cases a <;> rfl
  simp only [rademacherAverage, he]

/-- An arbitrary sign sum has nonnegative mean norm. -/
theorem rad_nonneg (x : Fin n → X) : 0 ≤ rademacherAverage x := by
  rw [rad_eq]
  exact expect_nonneg fun _ _ => norm_nonneg _

/-- A common scalar factors out of the first moment as its absolute value. -/
theorem rad_scale (x : Fin n → X) (t : ℝ) :
    rademacherAverage (fun i => t • x i) = |t| * rademacherAverage x := by
  rw [rad_eq, rad_eq, mul_expect]
  apply expect_congr rfl
  intro ε _
  simp_rw [smul_comm (cubeVal _) t, ← smul_sum, norm_smul, Real.norm_eq_abs]

/-- A uniform tuple over a finite nonempty alphabet stays uniform upon restriction to
any injectively indexed subtuple, by `MetaMathlibExt.WordCounting.expect_comp_embedding`. -/
theorem expect_restrict {I J A : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype A] [Nonempty A] (e : I ↪ J) (f : (I → A) → ℝ) :
    𝔼 ε : J → A, f (ε ∘ e) = 𝔼 δ, f δ := by
  let a := Fintype.equivFin I
  let b := Fintype.equivFin J
  let g := a.symm.toEmbedding.trans (e.trans b.toEmbedding)
  let F (x : Fin (Fintype.card I) → A) := f (x ∘ a)
  calc
    _ = 𝔼 y : Fin (Fintype.card J) → A, F (y ∘ g) := by
      apply Fintype.expect_equiv (Equiv.arrowCongr b (Equiv.refl A))
      intro y
      simp [F, g, Function.comp_def]
    _ = 𝔼 x, F x := MetaMathlibExt.WordCounting.expect_comp_embedding g F
    _ = _ := Fintype.expect_equiv (Equiv.arrowCongr a.symm (Equiv.refl A)) _ _ fun _ => rfl

/-- Each coordinate of a uniform tuple over a finite nonempty alphabet is uniform, by
`expect_restrict` with a singleton index set. -/
theorem expect_entry {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    (i : I) (f : A → ℝ) :
    𝔼 c : I → A, f (c i) = 𝔼 a, f a := by
  let e : Fin 1 ↪ I := ⟨fun _ => i, Function.injective_of_subsingleton _⟩
  exact (expect_restrict e (fun c => f (c 0))).trans
    (Fintype.expect_equiv (Equiv.funUnique (Fin 1) A) _ _ fun _ => rfl)

/-- A coordinatewise choice of bit flips preserves the uniform law. -/
theorem expect_flip {I : Type} [Fintype I] [DecidableEq I] (u : I → Bool) (f : (I → Bool) → ℝ) :
    𝔼 ε : I → Bool, f (fun i => ε i ^^ u i) = 𝔼 ε, f ε := by
  have h : Function.Involutive (fun ε : I → Bool => fun i => ε i ^^ u i) := by
    intro ε
    funext i
    simp
  exact Fintype.expect_equiv h.toPerm _ _ fun _ => rfl

/-- The mean norm of an injectively indexed sign subsum is at most the full first moment. -/
theorem rad_subsum {I : Type} [Fintype I] [DecidableEq I] (x : Fin n → X) (e : I ↪ Fin n) :
    𝔼 ε : I → Bool, ‖∑ i, cubeVal (ε i) • x (e i)‖ ≤ rademacherAverage x := by
  classical
  let u (j : Fin n) := decide (j ∉ Set.range e)
  let S (ε : Fin n → Bool) := ∑ i, cubeVal (ε i) • x i
  let P (ε : I → Bool) := ∑ i, cubeVal (ε i) • x (e i)
  have hadd (ε : Fin n → Bool) :
      (2 : ℝ) • P (ε ∘ e) = S ε + S (fun i => ε i ^^ u i) := by
    unfold P S
    rw [smul_sum, ← sum_add_distrib]
    apply Fintype.sum_of_injective e e.injective
    · intro i hi
      dsimp [u, cubeVal]
      cases ε i <;> simp [hi]
    · intro i
      simp [u, two_smul]
  rw [rad_eq]
  change (𝔼 δ, ‖P δ‖) ≤ 𝔼 ε, ‖S ε‖
  rw [← expect_restrict e (fun δ => ‖P δ‖)]
  have ht := expect_le_expect (s := univ) fun ε _ =>
    norm_add_le (S ε) (S (fun i => ε i ^^ u i))
  simp_rw [← hadd, norm_smul, Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] at ht
  rw [← mul_expect, expect_add_distrib, expect_flip u (fun ε => ‖S ε‖)] at ht
  change (𝔼 ε, ‖P (ε ∘ e)‖) ≤ 𝔼 ε, ‖S ε‖
  linarith

/-- Restriction to any subtuple decreases the first absolute moment by `rad_subsum`. -/
theorem rad_restrict (x : Fin n → X) (e : Fin k ↪ Fin n) :
    rademacherAverage (x ∘ e) ≤ rademacherAverage x := by
  rw [rad_eq]
  exact rad_subsum x e

/-- Each vector norm is bounded by the first moment of the sign sum. -/
theorem le_rad (x : Fin n → X) (i : Fin n) : ‖x i‖ ≤ rademacherAverage x := by
  let e : Fin 1 ↪ Fin n := ⟨fun _ => i, Function.injective_of_subsingleton _⟩
  refine le_trans (le_of_eq ?_) (rad_restrict x e)
  rw [rad_eq]
  have h (ε : Fin 1 → Bool) : ‖∑ j, cubeVal (ε j) • (x ∘ e) j‖ = ‖x i‖ := by
    simp only [Fin.sum_univ_one, Function.comp_apply]
    cases ε 0 <;> simp [e, cubeVal]
  rw [expect_congr rfl (fun ε _ => h ε), Fintype.expect_const]

/-- Multiplying by any family of scalar contractions decreases the first moment. -/
theorem rad_contract (x : Fin n → X) (a : Fin n → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    rademacherAverage (fun i => a i • x i) ≤ rademacherAverage x := by
  have hstep (y : Fin n → X) (i : Fin n) :
      rademacherAverage (fun j => if j = i then a i • y j else y j) ≤ rademacherAverage y := by
    let S (ε : Fin n → Bool) := ∑ j, cubeVal (ε j) • y j
    let u (j : Fin n) := decide (j = i)
    let p := (1 + a i) / 2
    let q := (1 - a i) / 2
    have hp : 0 ≤ p := by dsimp [p]; linarith [(abs_le.mp (ha i)).1]
    have hq : 0 ≤ q := by dsimp [q]; linarith [(abs_le.mp (ha i)).2]
    have he (ε : Fin n → Bool) :
        ∑ j, cubeVal (ε j) • (if j = i then a i • y j else y j) =
          p • S ε + q • S (fun j => ε j ^^ u j) := by
      unfold S
      rw [smul_sum, smul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        simp only [↓reduceIte, smul_smul, ← add_smul]
        congr 1
        cases ε i <;> norm_num [cubeVal, p, q, u] <;> ring
      · simp only [h, ↓reduceIte, u, decide_false, Bool.xor_false, ← add_smul]
        rw [show p + q = 1 by unfold p q; ring, one_smul]
    rw [rad_eq, rad_eq]
    simp_rw [he]
    refine (expect_le_expect fun ε _ => norm_add_le _ _).trans ?_
    simp_rw [norm_smul, Real.norm_of_nonneg hp, Real.norm_of_nonneg hq]
    rw [expect_add_distrib, ← mul_expect, ← mul_expect,
      expect_flip u (fun ε => ‖S ε‖), ← add_mul, show p + q = 1 by unfold p q; ring, one_mul]
  have aux (s : Finset (Fin n)) :
      rademacherAverage (fun i => if i ∈ s then a i • x i else x i) ≤ rademacherAverage x := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      refine le_trans (le_of_eq ?_) ((hstep (fun j => if j ∈ s then a j • x j else x j) i).trans ih)
      congr 1
      funext j
      by_cases h : j = i <;> simp [h, hi]
  simpa using aux univ

/-- A real linear functional of norm at most one takes any tuple into the Euclidean ball of
radius `√2` times its first moment, by `BooleanCube.vector_sign_sum_moments` and
`average_rademacher_sq_norm_eq`. -/
theorem dual_sq (x : Fin n → X) (φ : X →L[ℝ] ℝ) (hφ : ‖φ‖ ≤ 1) :
    ∑ i, (φ (x i)) ^ 2 ≤ 2 * rademacherAverage x ^ 2 := by
  have hv (ε : Fin n → Bool) (i : Fin n) : rademacherSign ℝ ε i = cubeVal (ε i) := by
    unfold rademacherSign
    cases ε i <;> simp
  have h₁ : (𝔼 ε : Fin n → Bool, ‖∑ i, cubeVal (ε i) • φ (x i)‖ ^ 2) = ∑ i, (φ (x i)) ^ 2 := by
    rw [Fintype.expect_eq_sum_div_card, card_sign_vectors, div_eq_inv_mul]
    push_cast
    simpa only [hv, Real.norm_eq_abs, sq_abs] using
      average_rademacher_sq_norm_eq (𝕜 := ℝ) n (fun i => φ (x i))
  rw [← h₁, rad_eq]
  refine (BooleanCube.vector_sign_sum_moments (fun i => φ (x i))).2.2.1.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pow_le_pow_left₀ (expect_nonneg fun _ _ => norm_nonneg _)
  apply expect_le_expect
  intro ε _
  have h₂ := (φ.le_opNorm (∑ i, cubeVal (ε i) • x i)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hφ)
  simpa only [map_sum, map_smul] using h₂

/-- The common null space of a finite family of functionals. -/
def nullSpace (K : Finset (X →L[ℝ] ℝ)) : Submodule ℝ X :=
  ⨅ φ ∈ K, LinearMap.ker φ.toLinearMap

end
end SignBlocks
end MathlibExt.Analysis.TypeCotypeContinuumSubspacesAMR138Problem0008Wanted
