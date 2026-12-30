/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.RegularSingularFullFaithful
import MathlibExt.AlgebraicGeometry.RegularSingularHorizontalMatrices

/-!
# Full faithfulness for regular singular connections: checks

* The only horizontal matrix that induces the identity of a solution sheaf is the identity matrix.
* The trivial connection of rank one is regular singular at every point of `ℂ` and at infinity, so
  the hypotheses of the theorem hold for it: every endomorphism of its solution sheaf is induced by
  a rational function with derivative zero.
-/

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.RegularSingularFullFaithful

open CategoryTheory Polynomial
open MathlibExt.AlgebraicGeometry.RegularSingularConnections
open WantedExt.AlgebraicGeometry.RegularSingularRiemannHilbertWanted

variable (δ : RationalDerivative) (S : Finset ℂ)

/-- The identity of a solution sheaf is induced by the identity matrix and by no other. -/
example {r : ℕ} {A : Matrix (Fin r) (Fin r) RationalFunctions} (hA : PolesWithin S A)
    (hAreg : ∀ a, RegularSingularAt δ A a) (hAinf : RegularSingularAtInfinity δ A)
    {G : Matrix (Fin r) (Fin r) RationalFunctions} (hG : PolesWithin S G)
    (hGA : HorizontalMatrix δ A A G) (hφ : InducedByMatrix S A A hA hA (𝟙 _) G hG) : G = 1 := by
  have hone : PolesWithin S (1 : Matrix (Fin r) (Fin r) RationalFunctions) := by
    intro z _ i j
    rcases eq_or_ne i j with rfl | h <;> simp [*]
  refine (regular_singular_full_faithful δ S r r A A hA hA hAreg hAreg hAinf hAinf (𝟙 _)).unique
    ⟨hG, hGA, hφ⟩ ⟨hone, fun i j ↦ ?_, fun U v ↦ ⟨v, fun z _ i ↦ ?_, rfl⟩⟩
  · rcases eq_or_ne i j with rfl | h <;> simp [*]
  · have h : evaluatedAt hone z = 1 := by
      ext i j
      rcases eq_or_ne i j with rfl | h <;> simp [evaluatedAt, evaluated, *]
    rw [h, Matrix.one_mulVec]

/-- If `τ δ` preserves the ring `O`, the constant vector `1` generates a stable full lattice of the
trivial connection of rank one. -/
theorem exists_lattice_trivial (O : Subring RationalFunctions) (τ : RationalFunctions)
    (h : ∀ f ∈ O, τ * δ.derivation f ∈ O) :
    ∃ Λ : Submodule O (Fin 1 → RationalFunctions), Λ.FG ∧
      Submodule.span RationalFunctions (Λ : Set (Fin 1 → RationalFunctions)) = ⊤ ∧
        ∀ v, v ∈ Λ → τ • connection δ (0 : Matrix (Fin 1) (Fin 1) RationalFunctions) v ∈ Λ := by
  refine ⟨Submodule.span O {1}, Submodule.fg_span_singleton _, eq_top_iff.2 fun v _ ↦ ?_,
    fun v hv ↦ ?_⟩
  · have hv : v = v 0 • (1 : Fin 1 → RationalFunctions) := by
      ext i
      simp [Subsingleton.elim i 0]
    rw [hv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Submodule.mem_span_singleton_self _))
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    exact Submodule.mem_span_singleton.2 ⟨⟨_, h c c.2⟩, by
      ext i; simp [connection, Subring.smul_def]⟩

/-- The trivial connection of rank one is regular singular at every point of `ℂ`. -/
theorem regularSingularAt_trivial (a : ℂ) :
    RegularSingularAt δ (0 : Matrix (Fin 1) (Fin 1) RationalFunctions) a := by
  refine exists_lattice_trivial δ _ _ fun f hf ↦ mul_mem (mem_finiteLocalRing_iff.2 ?_)
    (δ.hasDerivAt_eval hf).1
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub, RatFunc.denom_algebraMap]
  simp

/-- A fraction of polynomials whose degree is at most zero is regular at infinity. -/
theorem div_mem_infinityLocalRing {p q : ℂ[X]} (hq : q ≠ 0) (h : p.natDegree ≤ q.natDegree) :
    algebraMap ℂ[X] RationalFunctions p / algebraMap ℂ[X] RationalFunctions q ∈
      infinityLocalRing := by
  classical
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have hp' : algebraMap ℂ[X] RationalFunctions p ≠ 0 := RatFunc.algebraMap_ne_zero hp
  have hq' : algebraMap ℂ[X] RationalFunctions q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  have hv : RatFunc.inftyValuation ℂ
      (algebraMap ℂ[X] RationalFunctions p / algebraMap ℂ[X] RationalFunctions q) ≤ 1 := by
    rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_ne_zero ℂ (div_ne_zero hp' hq'),
      ← WithZero.exp_zero, WithZero.exp_le_exp, RatFunc.intDegree_div hp' hq',
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
    omega
  convert! hv

/-- The trivial connection of rank one is regular singular at infinity. -/
theorem regularSingularAtInfinity_trivial :
    RegularSingularAtInfinity δ (0 : Matrix (Fin 1) (Fin 1) RationalFunctions) := by
  classical
  refine exists_lattice_trivial δ _ _ fun f hf ↦ ?_
  have hdeg : f.num.natDegree ≤ f.denom.natDegree := by
    rcases eq_or_ne f 0 with rfl | hf₀
    · simp
    have hv : RatFunc.inftyValuation ℂ f ≤ 1 := by convert! hf
    rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_ne_zero ℂ hf₀,
      ← WithZero.exp_zero, WithZero.exp_le_exp, RatFunc.intDegree] at hv
    omega
  have hδ (p : ℂ[X]) : δ.derivation (algebraMap ℂ[X] RationalFunctions p) =
      algebraMap ℂ[X] RationalFunctions (derivative p) := by
    have h : δ.derivation.compAlgebraMap ℂ[X] = mkDerivation ℂ (1 : RationalFunctions) :=
      derivation_ext (by simp [δ.coordinate])
    simpa [mkDerivation_apply, Algebra.smul_def] using DFunLike.congr_fun h p
  have hX (p : ℂ[X]) : (X * derivative p).natDegree ≤ p.natDegree :=
    natDegree_le_iff_coeff_eq_zero.2 fun n hn ↦ by
      cases n with
      | zero => simp
      | succ n => simp [coeff_X_mul, coeff_derivative, coeff_eq_zero_of_natDegree_lt hn]
  have h : -RatFunc.X * δ.derivation f =
      algebraMap ℂ[X] RationalFunctions
        (f.num * (X * derivative f.denom) - X * derivative f.num * f.denom) /
          algebraMap ℂ[X] RationalFunctions (f.denom ^ 2) := by
    conv_lhs => rw [← f.num_div_denom]
    simp only [Derivation.leibniz_div, hδ, smul_eq_mul, map_sub, map_mul, map_pow,
      RatFunc.algebraMap_X]
    ring
  rw [h]
  refine div_mem_infinityLocalRing (pow_ne_zero 2 f.denom_ne_zero) ?_
  rw [natDegree_pow, two_mul]
  exact (natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans (add_le_add hdeg (hX _)))
    (natDegree_mul_le.trans (add_le_add ((hX _).trans hdeg) le_rfl)))

/-- Every endomorphism of the solution sheaf of the trivial connection of rank one is induced by a
rational function with derivative zero. -/
example (h₀ : PolesWithin S (0 : Matrix (Fin 1) (Fin 1) RationalFunctions))
    (φ : solutionSheaf S 0 h₀ ⟶ solutionSheaf S 0 h₀) :
    ∃ (G : Matrix (Fin 1) (Fin 1) RationalFunctions) (hG : PolesWithin S G),
      (∀ i j, δ.derivation (G i j) = 0) ∧ InducedByMatrix S 0 0 h₀ h₀ φ G hG := by
  obtain ⟨G, ⟨hG, hGh, hφ⟩, -⟩ := regular_singular_full_faithful δ S 1 1 0 0 h₀ h₀
    (regularSingularAt_trivial δ) (regularSingularAt_trivial δ)
    (regularSingularAtInfinity_trivial δ) (regularSingularAtInfinity_trivial δ) φ
  exact ⟨G, hG, fun i j ↦ by simpa using hGh i j, hφ⟩

end MathlibExtTest.AlgebraicGeometry.RegularSingularFullFaithful
