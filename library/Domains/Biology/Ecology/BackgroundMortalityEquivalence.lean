/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.BoundaryESSStabilityTendstoOfPos
public import Domains.Biology.Ecology.InteractionRatesReplicator
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Equivalence of background mortality and post-reproductive survival

For frequency-dependent survival and no background fertility, continuous background mortality
and post-reproductive survival give the same stationary frequency points. Each density
nullcline annuls its density equation; evaluated at its own nullcline, the payoff-based
frequency field is `s_b` times the dynamics-based field; the juvenile survival factors satisfy
`J_dyn = J_pf / s_b`; and the dynamics-based nullcline has the stated expression in `s_b`.

## Main results

* `background_mortality_post_reproductive_survival_equivalence`:
  the equivalence above, with each frequency field evaluated at its own density nullcline.

## References

* K. Argasinski and M. Broom, "Interaction rates, vital rates, background fitness and
  replicator dynamics: how to embed evolutionary game structure into realistic population
  dynamics", Theory in Biosciences 137 (2018), 33–50, "Two distinct approaches to background
  fitness", Eqs. (9)–(11), and Appendix 2, Theorem 1, Eq. (31),
  https://doi.org/10.1007/s12064-017-0257-y.
-/

@[expose] public section

namespace Domains.Biology.Ecology.BackgroundMortalityEquivalence

open WantedExt.Biology.InteractionRatesReplicatorWanted (focalFertility)
open WantedExt.Biology.Ecology.BoundaryESSStabilityWanted (simplex replicatorField)

/-- The juvenile survival factor `1 - n / K` at the density nullcline
`n = (1 - c / Vbar) * K` equals `c / Vbar`, for nonzero `K`. -/
private theorem juvenile_of_nullcline (Vbar K c : ℝ) (hK : K ≠ 0) :
    1 - ((1 - c / Vbar) * K) / K = c / Vbar := by
  rw [mul_div_cancel_right₀ _ hK]
  ring

open scoped Matrix in
/-- A column-constant matrix sends a vector summing to one to its column. -/
private theorem mulVec_replicateCol_of_sum_eq_one {ι : Type*} [Fintype ι]
    (f : ι → ℝ) (x : ι → ℝ) (h : ∑ i, x i = 1) (i : ι) :
    ((Matrix.replicateCol ι f) *ᵥ x) i = f i := by
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [Matrix.replicateCol_apply]
  rw [← Finset.mul_sum, h, mul_one]

open scoped Matrix in
/-- The mean payoff against a column-constant matrix at a vector summing to one. -/
private theorem dotProduct_replicateCol_mulVec {ι : Type*} [Fintype ι]
    (f : ι → ℝ) (x : ι → ℝ) (h : ∑ i, x i = 1) :
    x ⬝ᵥ (Matrix.replicateCol ι f) *ᵥ x = ∑ i, x i * f i := by
  simp only [dotProduct, mulVec_replicateCol_of_sum_eq_one f x h]

/-- The replicator field of a column-constant matrix at a vector summing to one. -/
private theorem replicatorField_replicateCol {ι : Type*} [Fintype ι]
    (f : ι → ℝ) (x : ι → ℝ) (h : ∑ i, x i = 1) (i : ι) :
    replicatorField (Matrix.replicateCol ι f) x i = x i * (f i - ∑ k, x k * f k) := by
  rw [WantedExt.Biology.Ecology.BoundaryESSStabilityWanted.replicatorField_apply,
    mulVec_replicateCol_of_sum_eq_one f x h i, dotProduct_replicateCol_mulVec f x h]

/-- The mean of an affine fitness profile splits into fertility and survival parts. -/
private theorem sum_affine_mean {ι : Type*} [Fintype ι] (q V s : ι → ℝ) (J : ℝ) :
    ∑ k, q k * (V k * J + s k) = (∑ k, q k * V k) * J + ∑ k, q k * s k := by
  have hterm : ∀ k, q k * (V k * J + s k) = (q k * V k) * J + q k * s k := fun k => by ring
  simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]

/-- The mean of an affine fitness profile with survival scaled by a constant. -/
private theorem sum_affine_mean_scaled {ι : Type*} [Fintype ι] (q V s : ι → ℝ) (J c : ℝ) :
    ∑ k, q k * (V k * J + c * s k)
      = (∑ k, q k * V k) * J + c * ∑ k, q k * s k := by
  have hterm : ∀ k, q k * (V k * J + c * s k)
      = (q k * V k) * J + c * (q k * s k) := fun k => by ring
  simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

end Domains.Biology.Ecology.BackgroundMortalityEquivalence

namespace WantedExt.Biology.BackgroundMortalityEquivalenceWanted

open Domains.Biology.Ecology.BackgroundMortalityEquivalence
open WantedExt.Biology.InteractionRatesReplicatorWanted (focalFertility)
open WantedExt.Biology.Ecology.BoundaryESSStabilityWanted (simplex replicatorField)

/-- **Equivalence of background mortality and post-reproductive survival.**
For a finite nonempty strategy set, focal survival probabilities `s`, nonnegative offspring
matrix `W`, and no background fertility, compare continuous background mortality `Ψ` with
post-reproductive survival `s_b = 1 / (1 + Ψ)`. Focal fertility `V` already includes survival.
Assume nonnegative background mortality, positive carrying capacity, and positive mean focal
fertility at the frequency vector `q` in the simplex; boundary frequency vectors are allowed.

Evaluate each frequency field at its own displayed density nullcline, `n_dyn` or `n_pf`.
Both densities annul their respective density equations. The stationary frequency points
coincide, and the payoff-based frequency field is `s_b` times the dynamics-based field.
The nullcline juvenile survival factors satisfy `J_dyn = J_pf / s_b`, where `J = 1 - n / K`,
and the dynamics-based nullcline has the stated expression in terms of `s_b`.

Source: K. Argasinski and M. Broom, "Interaction rates, vital rates, background fitness and
replicator dynamics: how to embed evolutionary game structure into realistic population
dynamics", Theory in Biosciences 137 (2018), 33–50, "Two distinct approaches to background
fitness", Eqs. (9)–(11), and Appendix 2, Theorem 1, Eq. (31),
https://doi.org/10.1007/s12064-017-0257-y. -/
public theorem background_mortality_post_reproductive_survival_equivalence
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (s : (ι → ℝ) → ι → ℝ) (W : Matrix ι ι ℝ)
    (hs : ∀ q ∈ simplex ι, ∀ i, 0 ≤ s q i ∧ s q i ≤ 1)
    (hW : ∀ i j, 0 ≤ W i j)
    (K Ψ s_b : ℝ) (hK : 0 < K) (hΨ : 0 ≤ Ψ) (hs_b : s_b = 1 / (1 + Ψ))
    (q : ι → ℝ) (hq : q ∈ simplex ι)
    (hV : 0 < ∑ i, q i * focalFertility s W q i) :
    let V := focalFertility s W q
    let Vbar := ∑ i, q i * V i
    let sbar := ∑ i, q i * s q i
    let A_dyn := fun (n : ℝ) =>
      Matrix.replicateCol ι (fun i => V i * (1 - n / K) + s q i)
    let A_pf := fun (n : ℝ) =>
      Matrix.replicateCol ι (fun i => V i * (1 - n / K) + s_b * s q i)
    let G_dyn := fun (n : ℝ) => n * (Vbar * (1 - n / K) + sbar - 1 - Ψ)
    let G_pf := fun (n : ℝ) => n * (Vbar * (1 - n / K) + s_b * sbar - 1)
    let n_dyn := (1 - (Ψ + 1 - sbar) / Vbar) * K
    let n_pf := (1 - (1 - s_b * sbar) / Vbar) * K
    (G_dyn n_dyn = 0 ∧ G_pf n_pf = 0) ∧
    ((∀ i, replicatorField (A_dyn n_dyn) q i = 0) ↔
      (∀ i, replicatorField (A_pf n_pf) q i = 0)) ∧
    (∀ i, replicatorField (A_pf n_pf) q i =
      s_b * replicatorField (A_dyn n_dyn) q i) ∧
    (1 - n_dyn / K = (1 - n_pf / K) / s_b) ∧
    n_dyn = (1 - (1 - s_b * sbar) / (s_b * Vbar)) * K := by
  intro V Vbar sbar A_dyn A_pf G_dyn G_pf n_dyn n_pf
  obtain ⟨_, hq1⟩ := hq
  have hVne : Vbar ≠ 0 := ne_of_gt hV
  have hKne : K ≠ 0 := ne_of_gt hK
  have h1Ψ : (0 : ℝ) < 1 + Ψ := by linarith
  have hsb : s_b ≠ 0 := by
    rw [hs_b]
    exact div_ne_zero one_ne_zero (ne_of_gt h1Ψ)
  have hsb1 : s_b * (1 + Ψ) = 1 := by
    rw [hs_b]
    exact div_mul_cancel₀ _ (ne_of_gt h1Ψ)
  have hsb1' : (Ψ + 1 - sbar) * s_b = 1 - s_b * sbar := by linear_combination hsb1
  have hJdyn : 1 - n_dyn / K = (Ψ + 1 - sbar) / Vbar :=
    juvenile_of_nullcline Vbar K (Ψ + 1 - sbar) hKne
  have hJpf : 1 - n_pf / K = (1 - s_b * sbar) / Vbar :=
    juvenile_of_nullcline Vbar K (1 - s_b * sbar) hKne
  have hJ : 1 - n_dyn / K = (1 - n_pf / K) / s_b := by
    rw [hJdyn, hJpf, div_div, div_eq_div_iff hVne (mul_ne_zero hVne hsb)]
    linear_combination Vbar * hsb1'
  have hGdyn : G_dyn n_dyn = 0 := by
    have hmean : Vbar * (1 - n_dyn / K) + sbar - 1 - Ψ = 0 := by
      rw [hJdyn, mul_div_cancel₀ _ hVne]
      ring
    change n_dyn * (Vbar * (1 - n_dyn / K) + sbar - 1 - Ψ) = 0
    rw [hmean, mul_zero]
  have hGpf : G_pf n_pf = 0 := by
    have hmean : Vbar * (1 - n_pf / K) + s_b * sbar - 1 = 0 := by
      rw [hJpf, mul_div_cancel₀ _ hVne]
      ring
    change n_pf * (Vbar * (1 - n_pf / K) + s_b * sbar - 1) = 0
    rw [hmean, mul_zero]
  have hAdyn_eq : A_dyn n_dyn =
      Matrix.replicateCol ι (fun j => V j * (1 - n_dyn / K) + s q j) := rfl
  have hApf_eq : A_pf n_pf =
      Matrix.replicateCol ι (fun j => V j * (1 - n_pf / K) + s_b * s q j) := rfl
  have hJ' : 1 - n_pf / K = s_b * (1 - n_dyn / K) := by
    rw [hJ, mul_div_cancel₀ _ hsb]
  have hscale : ∀ i, replicatorField (A_pf n_pf) q i =
      s_b * replicatorField (A_dyn n_dyn) q i := by
    intro i
    rw [hApf_eq, hAdyn_eq, replicatorField_replicateCol _ _ hq1 i,
      replicatorField_replicateCol _ _ hq1 i, sum_affine_mean_scaled, sum_affine_mean, hJ']
    ring
  have hiff : (∀ i, replicatorField (A_dyn n_dyn) q i = 0) ↔
      (∀ i, replicatorField (A_pf n_pf) q i = 0) := by
    constructor
    · intro h i
      rw [hscale i, h i, mul_zero]
    · intro h i
      have hi := hscale i
      rw [h i] at hi
      exact (mul_eq_zero.mp hi.symm).resolve_left hsb
  have hn : n_dyn = (1 - (1 - s_b * sbar) / (s_b * Vbar)) * K := by
    have hfrac : (Ψ + 1 - sbar) / Vbar = (1 - s_b * sbar) / (s_b * Vbar) := by
      rw [div_eq_div_iff hVne (mul_ne_zero hsb hVne)]
      linear_combination Vbar * hsb1'
    change (1 - (Ψ + 1 - sbar) / Vbar) * K = (1 - (1 - s_b * sbar) / (s_b * Vbar)) * K
    rw [hfrac]
  exact ⟨⟨hGdyn, hGpf⟩, hiff, hscale, hJ, hn⟩

end WantedExt.Biology.BackgroundMortalityEquivalenceWanted
