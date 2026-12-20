/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.EisensteinWeightTwoIndependence

#check @Module.End.coeff_eq_zero_of_sum_smul_mem
#check @Nat.exists_two_primes_natCast_eq
#check @DirichletCharacter.eq_and_heq_of_forall_prime_add_mul_eq
#check @ArithmeticFunction.exists_le_card_filter_sigma_le
#check @EisensteinSeries.sigmaChar
#check @EisensteinSeries.sigmaChar_zero
#check @EisensteinSeries.sigmaChar_prime
#check @EisensteinSeries.sigmaChar_one_one
#check @EisensteinSeries.isEigensystem_sigmaChar
#check @EisensteinSeries.CharacterTriple
#check @EisensteinSeries.linearIndependent_expand_sigmaChar
#check @EisensteinSeries.eq_zero_of_qExpansion_mem_span

open EisensteinSeries

-- With `V = ⊥` and injective eigenvalue systems, the joint-eigenvector lemma gives the linear
-- independence of nonzero joint eigenvectors.
example {K ι P M : Type*} [Field K] [AddCommGroup M] [Module K M] (T : P → M →ₗ[K] M)
    (e : ι → M) (lam : ι → P → K) (hT : ∀ i p, T p (e i) = lam i p • e i)
    (hlam : Function.Injective lam) (he : ∀ i, e i ≠ 0) (s : Finset ι) (g : ι → K)
    (h : ∑ i ∈ s, g i • e i = 0) : ∀ i ∈ s, g i = 0 := by
  refine Module.End.coeff_eq_zero_of_sum_smul_mem T e lam hT ⊥ (fun p x hx => ?_) ?_ s g ?_
  · rw [Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]
  · intro s' g' hs' hsum i hi
    have hsing : ∑ j ∈ s', g' j • e j = g' i • e i := by
      refine Finset.sum_eq_single i (fun j hj hji => ?_) (fun hi' => absurd hi hi')
      exact absurd (hlam (hs' j hj i hi)) hji
    rw [Submodule.mem_bot, hsing] at hsum
    exact (smul_eq_zero.mp hsum).resolve_right (he i)
  · rw [h]
    exact Submodule.zero_mem _

-- Two primes `≡ 3 (mod 4)`.
example : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧
    (p₁ : ZMod 4) = (3 : ℕ) ∧ (p₂ : ZMod 4) = (3 : ℕ) :=
  Nat.exists_two_primes_natCast_eq ((ZMod.isUnit_iff_coprime 3 4).mpr (by norm_num))

-- The density bound for `N = 1`.
example : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → X ≤ 8 * 1 * ((Finset.Ico X (2 * X)).filter
    (fun m => m % 1 = 1 % 1 ∧ 8 * ArithmeticFunction.sigma 1 m ≤ 15 * m)).card :=
  ArithmeticFunction.exists_le_card_filter_sigma_le 1 one_pos

-- With the trivial characters modulo `1`, `σ₁^{1,1}` is the divisor sum `σ₁`: `σ₁(2) = 3`.
example : sigmaChar 1 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) 2 = 3 := by
  rw [sigmaChar_one_one, ArithmeticFunction.sigma_one_apply, Nat.Prime.sum_divisors Nat.prime_two]
  norm_num

-- The value at a prime.
example (ψ : DirichletCharacter ℂ 4) (φ : DirichletCharacter ℂ 3) :
    sigmaChar 1 ψ φ 5 = ψ (5 : ℕ) + φ (5 : ℕ) * 5 := by
  rw [sigmaChar_prime 1 ψ φ Nat.prime_five, pow_one]
  norm_num

-- The normalisation `σ_k^{ψ,φ}(1) = 1` and the value `0` at `0`.
example (k : ℕ) {u v : ℕ} (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v) :
    sigmaChar k ψ φ 1 = 1 ∧ sigmaChar k ψ φ 0 = 0 :=
  ⟨(isEigensystem_sigmaChar k ψ φ).1, by simp⟩

-- The Hecke recursion at `ℓ = 2`, `n = 2`: `σ(4) + ψ(2) φ(2) 2 σ(1) = σ(2) ^ 2` for `k = 1`.
example {u v : ℕ} (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v) :
    sigmaChar 1 ψ φ 4 + ψ (2 : ℕ) * φ (2 : ℕ) * 2 * sigmaChar 1 ψ φ 1 =
      sigmaChar 1 ψ φ 2 * sigmaChar 1 ψ φ 2 := by
  have h := (isEigensystem_sigmaChar 1 ψ φ).2 2 Nat.prime_two 2
  norm_num at h
  exact h

/-- The triple of the trivial characters modulo `1` with `t = 1`, for the trivial character modulo
`N`. -/
private noncomputable def trivialTriple (N : ℕ) : CharacterTriple N 1 where
  u := 1
  v := 1
  ψ := 1
  φ := 1
  t := 1
  isPrimitive_ψ := DirichletCharacter.isPrimitive_one_level_one
  isPrimitive_φ := DirichletCharacter.isPrimitive_one_level_one
  u_dvd := one_dvd N
  v_dvd := one_dvd N
  t_ne_zero := one_ne_zero
  mul_mul_dvd := by simp
  changeLevel_mul_changeLevel := by simp [DirichletCharacter.changeLevel_one]

-- The series of the trivial triple is `∑ σ₁(n) qⁿ`.
example (N : ℕ) : PowerSeries.expand (trivialTriple N).t (trivialTriple N).t_ne_zero
    (PowerSeries.mk (sigmaChar 1 (trivialTriple N).ψ (trivialTriple N).φ)) =
      PowerSeries.mk fun n => (ArithmeticFunction.sigma 1 n : ℂ) := by
  ext n
  simp [trivialTriple, sigmaChar_one_one]

-- Each series of the family is nonzero.
example (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (T : CharacterTriple N χ) :
    PowerSeries.expand T.t T.t_ne_zero (PowerSeries.mk (sigmaChar 1 T.ψ T.φ)) ≠ 0 :=
  (linearIndependent_expand_sigmaChar N χ).ne_zero T

-- Two triples with the same eigenvalues at the primes `p ∤ N` have the same levels.
example (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (T T' : CharacterTriple N χ)
    (h : ∀ p : ℕ, p.Prime → ¬ p ∣ N → T.ψ (p : ZMod T.u) + T.φ (p : ZMod T.v) * p =
      T'.ψ (p : ZMod T'.u) + T'.φ (p : ZMod T'.v) * p) :
    T.u = T'.u ∧ T.v = T'.v :=
  have h' := DirichletCharacter.eq_and_heq_of_forall_prime_add_mul_eq T.ψ T.φ T'.ψ T'.φ T.u_dvd
    T.v_dvd T'.u_dvd T'.v_dvd T.isPrimitive_ψ T.isPrimitive_φ T'.isPrimitive_ψ T'.isPrimitive_φ h
  ⟨h'.1, h'.2.1⟩

-- A cusp form of weight two on `Γ₁(N)` whose `q`-expansion is a multiple of one series is zero.
example (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (T : CharacterTriple N χ)
    (g : CuspForm ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (c : ℂ) (h : UpperHalfPlane.qExpansion 1 g =
      c • PowerSeries.expand T.t T.t_ne_zero (PowerSeries.mk (sigmaChar 1 T.ψ T.φ))) :
    g = 0 :=
  eq_zero_of_qExpansion_mem_span N χ g
    (h ▸ Submodule.smul_mem _ c (Submodule.subset_span ⟨T, rfl⟩))
