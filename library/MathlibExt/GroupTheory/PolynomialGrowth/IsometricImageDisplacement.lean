/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Tactic.NoncommRing

/-!
# Displacement of linear isometries

For a linear isometry `g` of a real normed space `W`, its *displacement* is the operator norm
`‖g - 1‖` of `g - 1` in the normed algebra `W →L[ℝ] W`. It measures how far `g` is from the
identity. We prove the elementary estimates used in the lacunary-commutator argument of
T. Tao, "A proof of Gromov's theorem", What's new (blog), 2010, §4, and of Y. Shalom and T. Tao,
*A finitary version of Gromov's polynomial growth theorem*, Geom. Funct. Anal. 20 (2010),
1502–1547: the displacement is subadditive and invariant under inversion, the displacement of a
commutator is at most twice the product of the displacements, and small powers *escape*: if
`n * displacement g ≤ 1` then `displacement (g ^ n) ≥ n * displacement g / 2`.

## Main definitions

* `MathlibExt.GroupTheory.PolynomialGrowth.displacement`: the operator norm of `g - 1`.

## Main results

* `MathlibExt.GroupTheory.PolynomialGrowth.displacement_mul_le`,
  `MathlibExt.GroupTheory.PolynomialGrowth.displacement_inv`: subadditivity and symmetry.
* `MathlibExt.GroupTheory.PolynomialGrowth.displacement_commutatorElement_le`: the commutator
  estimate `displacement (g * h * g⁻¹ * h⁻¹) ≤ 2 * displacement g * displacement h`.
* `MathlibExt.GroupTheory.PolynomialGrowth.le_displacement_pow`: the escape estimate.
* `MathlibExt.GroupTheory.PolynomialGrowth.exists_finite_displacement_cover`: in finite
  dimension, every set of isometries is covered by finitely many displacement balls centred at
  its own points.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PolynomialGrowth

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The *displacement* of a linear isometry `g` of `W`: the operator norm of `g - 1`, where `g`
is viewed as a continuous linear map `W →L[ℝ] W`. -/
noncomputable def displacement (g : W ≃ₗᵢ[ℝ] W) : ℝ :=
  ‖(g : W →L[ℝ] W) - 1‖

/-- Linear isometries as elements of the algebra of continuous linear maps. -/
private noncomputable def toCLM : (W ≃ₗᵢ[ℝ] W) →* (W →L[ℝ] W) where
  toFun g := g
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

private theorem toCLM_apply (g : W ≃ₗᵢ[ℝ] W) : toCLM g = (g : W →L[ℝ] W) := rfl

private theorem norm_mul_toCLM (A : W →L[ℝ] W) (g : W ≃ₗᵢ[ℝ] W) :
    ‖A * (g : W →L[ℝ] W)‖ = ‖A‖ :=
  ContinuousLinearMap.opNorm_comp_linearIsometryEquiv A g

private theorem norm_toCLM_mul (A : W →L[ℝ] W) (g : W ≃ₗᵢ[ℝ] W) :
    ‖(g : W →L[ℝ] W) * A‖ = ‖A‖ :=
  ContinuousLinearMap.opNorm_linearIsometryEquiv_comp g A

/-- The displacement of a linear isometry is nonnegative. -/
theorem displacement_nonneg (g : W ≃ₗᵢ[ℝ] W) : 0 ≤ displacement g :=
  norm_nonneg _

/-- The identity has displacement `0`. -/
theorem displacement_one : displacement (1 : W ≃ₗᵢ[ℝ] W) = 0 := by
  simp [displacement]

/-- A linear isometry has displacement `0` if and only if it is the identity. -/
theorem displacement_eq_zero_iff {g : W ≃ₗᵢ[ℝ] W} : displacement g = 0 ↔ g = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ displacement_one⟩
  rw [displacement, norm_eq_zero, sub_eq_zero] at h
  ext x
  simpa using congrArg (fun A : W →L[ℝ] W => A x) h

/-- The displacement is subadditive: `displacement (g * h) ≤ displacement g + displacement h`.
-/
theorem displacement_mul_le (g h : W ≃ₗᵢ[ℝ] W) :
    displacement (g * h) ≤ displacement g + displacement h := by
  have e : ((g * h : W ≃ₗᵢ[ℝ] W) : W →L[ℝ] W) - 1 =
      (g : W →L[ℝ] W) * ((h : W →L[ℝ] W) - 1) + ((g : W →L[ℝ] W) - 1) := by
    rw [← toCLM_apply, map_mul, toCLM_apply, toCLM_apply]; noncomm_ring
  rw [displacement, e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_toCLM_mul, add_comm]
  rfl

/-- A linear isometry and its inverse have the same displacement. -/
theorem displacement_inv (g : W ≃ₗᵢ[ℝ] W) : displacement g⁻¹ = displacement g := by
  have e : ((g⁻¹ : W ≃ₗᵢ[ℝ] W) : W →L[ℝ] W) - 1 =
      ((g⁻¹ : W ≃ₗᵢ[ℝ] W) : W →L[ℝ] W) * -((g : W →L[ℝ] W) - 1) := by
    rw [mul_neg, mul_sub, ← toCLM_apply, ← toCLM_apply, ← map_mul, inv_mul_cancel, map_one]
    noncomm_ring
  rw [displacement, e, norm_toCLM_mul, norm_neg]
  rfl

/-- The displacement of `g ^ n` is at most `n * displacement g`. -/
theorem displacement_pow_le (g : W ≃ₗᵢ[ℝ] W) (n : ℕ) :
    displacement (g ^ n) ≤ n * displacement g := by
  induction n with
  | zero => simp [displacement_one]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (displacement_mul_le _ _).trans (by linarith)

/-- The displacement of `g⁻¹ * h` is the operator-norm distance between `h` and `g`. -/
theorem displacement_inv_mul (g h : W ≃ₗᵢ[ℝ] W) :
    displacement (g⁻¹ * h) = ‖(h : W →L[ℝ] W) - g‖ := by
  have e : toCLM (g⁻¹ * h) - 1 = toCLM g⁻¹ * (toCLM h - toCLM g) := by
    rw [mul_sub, ← map_mul, ← map_mul, inv_mul_cancel, map_one]
  change ‖toCLM (g⁻¹ * h) - 1‖ = ‖toCLM h - toCLM g‖
  rw [e, toCLM_apply g⁻¹, norm_toCLM_mul]

/-- **Commutator estimate.** The displacement of the commutator `g * h * g⁻¹ * h⁻¹` is at most
`2 * displacement g * displacement h`. -/
theorem displacement_commutatorElement_le (g h : W ≃ₗᵢ[ℝ] W) :
    displacement (g * h * g⁻¹ * h⁻¹) ≤ 2 * displacement g * displacement h := by
  set A : W →L[ℝ] W := toCLM g
  set B : W →L[ℝ] W := toCLM h
  have e : (toCLM (g * h * g⁻¹ * h⁻¹) - 1) * (B * A) =
      (A - 1) * (B - 1) - (B - 1) * (A - 1) := by
    have h1 : toCLM (g * h * g⁻¹ * h⁻¹) * (B * A) = A * B := by
      simp only [A, B, ← map_mul]
      congr 1
      group
    rw [sub_mul, h1]
    noncomm_ring
  have hBA : B * A = ((h * g : W ≃ₗᵢ[ℝ] W) : W →L[ℝ] W) := by
    simp only [A, B, ← map_mul]; rfl
  change ‖toCLM (g * h * g⁻¹ * h⁻¹) - 1‖ ≤ _
  rw [← norm_mul_toCLM _ (h * g), ← hBA, e]
  calc ‖(A - 1) * (B - 1) - (B - 1) * (A - 1)‖
      ≤ ‖(A - 1) * (B - 1)‖ + ‖(B - 1) * (A - 1)‖ := norm_sub_le _ _
    _ ≤ ‖A - 1‖ * ‖B - 1‖ + ‖B - 1‖ * ‖A - 1‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * displacement g * displacement h := by
        rw [show ‖A - 1‖ = displacement g from rfl, show ‖B - 1‖ = displacement h from rfl]
        ring

/-- **Escape of small powers.** If `n * displacement g ≤ 1`, then the displacement of `g ^ n` is
at least `n * displacement g / 2`. -/
theorem le_displacement_pow (g : W ≃ₗᵢ[ℝ] W) (n : ℕ) (hn : n * displacement g ≤ 1) :
    n * displacement g / 2 ≤ displacement (g ^ n) := by
  set A : W →L[ℝ] W := toCLM g
  set X : W →L[ℝ] W := A - 1
  set δ := displacement g
  have hδ : ‖X‖ = δ := rfl
  have hδ0 : 0 ≤ δ := displacement_nonneg g
  have hpow : ((g ^ n : W ≃ₗᵢ[ℝ] W) : W →L[ℝ] W) = A ^ n := by
    simp only [A, ← map_pow]; rfl
  -- `A ^ n - 1 = n • X + ∑_{k < n} (A ^ k - 1) * X`
  have hsum : A ^ n - 1 = (n : ℝ) • X + ∑ k ∈ Finset.range n, (A ^ k - 1) * X := by
    have hgeom : (∑ k ∈ Finset.range n, A ^ k) * X = A ^ n - 1 := geom_sum_mul A n
    rw [← hgeom, Finset.sum_mul]
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
    rw [Nat.cast_smul_eq_nsmul]
    abel
  have hk : ∀ k ∈ Finset.range n, ‖(A ^ k - 1) * X‖ ≤ k * δ * δ := by
    intro k _
    refine (norm_mul_le _ _).trans ?_
    rw [hδ]
    refine mul_le_mul_of_nonneg_right ?_ hδ0
    have := displacement_pow_le g k
    change ‖toCLM (g ^ k) - 1‖ ≤ k * δ at this
    rwa [map_pow] at this
  have htail : ‖∑ k ∈ Finset.range n, (A ^ k - 1) * X‖ ≤ (n * (n - 1) / 2 : ℝ) * δ * δ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hk).trans (le_of_eq ?_))
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    congr 2
    have h2 := Finset.sum_range_id_mul_two n
    have h2' : ((∑ k ∈ Finset.range n, k : ℕ) : ℝ) * 2 = n * (n - 1 : ℕ) := by exact_mod_cast h2
    push_cast at h2'
    rcases n with _ | n
    · simp
    · push_cast at h2' ⊢
      linarith
  have hmain : (n : ℝ) * δ - (n * (n - 1) / 2 : ℝ) * δ * δ ≤ displacement (g ^ n) := by
    rw [displacement, hpow, hsum]
    have h1 : ‖(n : ℝ) • X‖ = n * δ := by rw [norm_smul, hδ]; simp
    have := norm_sub_le ((n : ℝ) • X + ∑ k ∈ Finset.range n, (A ^ k - 1) * X)
      (∑ k ∈ Finset.range n, (A ^ k - 1) * X)
    rw [add_sub_cancel_right, h1] at this
    linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_nonneg hn0 hδ0, mul_nonneg (mul_nonneg hn0 hδ0) hδ0]

/-- **Finite covers by displacement balls.** In a finite-dimensional real normed space, for every
set `s` of linear isometries and every `ε > 0` there is a finite subset `t ⊆ s` such that every
`g ∈ s` satisfies `displacement (h⁻¹ * g) < ε` for some `h ∈ t`. -/
theorem exists_finite_displacement_cover [FiniteDimensional ℝ W] (s : Set (W ≃ₗᵢ[ℝ] W))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t ⊆ s, t.Finite ∧ ∀ g ∈ s, ∃ h ∈ t, displacement (h⁻¹ * g) < ε := by
  set u : Set (W →L[ℝ] W) := toCLM '' s
  have hb : Bornology.IsBounded u := by
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, ?_⟩
    rintro _ ⟨g, -, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, toCLM_apply]
    exact (g : W →L[ℝ] W).opNorm_le_bound zero_le_one (fun x => by simp)
  have htb : TotallyBounded u :=
    hb.isCompact_closure.totallyBounded.subset subset_closure
  obtain ⟨t', ht's, ht'fin, hcov⟩ := Metric.finite_approx_of_totallyBounded htb ε hε
  choose! f hfs hf using fun A (hA : A ∈ t') => ht's hA
  refine ⟨f '' t', ?_, ht'fin.image f, fun g hg => ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact hfs A hA
  · obtain ⟨A, hA, hgA⟩ := Set.mem_iUnion₂.1 (hcov ⟨g, hg, rfl⟩)
    refine ⟨f A, ⟨A, hA, rfl⟩, ?_⟩
    rw [displacement_inv_mul, ← toCLM_apply, ← toCLM_apply, hf A hA, ← dist_eq_norm]
    exact hgA

end MathlibExt.GroupTheory.PolynomialGrowth
