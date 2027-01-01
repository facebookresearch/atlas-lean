/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.LevinsNetwork
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Domains.Biology.Epidemiology.MultigroupAdaptiveSIS
import MathlibExt.Analysis.ODE.LaSalle
import MathlibExt.Analysis.ODE.RectangularInvariant
import MathlibExt.LinearAlgebra.Matrix.Irreducible
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The Lajmanovich–Yorke threshold for the multigroup SIS model

A population is divided into finitely many groups `ι`. With `I_i ∈ [0, 1]` the fraction of group
`i` that is infective, the multigroup SIS model [3.1] of Hethcote and Yorke (1984, p. 26), divided
by the group sizes, is the network Levins system of `Domains.Biology.Ecology.LevinsNetwork`,

  `I_i' = (1 - I_i) (C I)_i - e_i I_i`,

with a contact matrix `C ≥ 0` and recovery rates `e > 0` (`LevinsNetwork.field`,
`LevinsNetwork.IsSolution`) and persistence number `R₀ = ρ(C diag(e)⁻¹)`
(`LevinsNetwork.persistenceNumber`). Hethcote and Yorke (1984, p. 27) credit Lajmanovich and Yorke
(1976) with the well-posedness of the model and with its threshold theorem, Hethcote and Yorke's
Theorem 3.1. This module proves well-posedness apart from continuous dependence on the initial
state, and both halves of the threshold theorem.

## Main results

* `exists_unique_solution`: for `C ≥ 0` and `e > 0`, from every initial state in `[0, 1]ⁿ`
  there is a solution on `[0, ∞)`; it stays in `[0, 1]ⁿ`, and every solution with the same
  initial state agrees with it at every `t ≥ 0`.
* `tendsto_zero_of_persistenceNumber_le_one`: for `C ≥ 0` irreducible or a single group, `e > 0`
  and `R₀ ≤ 1`, every solution starting in `[0, 1]ⁿ` tends to `0`. The critical case `R₀ = 1` is
  included.
* `exists_endemic_of_one_lt_persistenceNumber`: for irreducible `C`, `e > 0` and `R₀ > 1`, the
  unique equilibrium in `(0, 1)ⁿ` attracts every solution from `[0, 1]ⁿ` except the zero state.

## Implementation notes

Existence is `LevinsNetwork.exists_isSolution_and_lipschitzOnWith`, which applies
`MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc` to the box `[0, 1]ⁿ`: the field is
polynomial, hence Lipschitz on the box, and points into it on its faces (`I_i' = (C I)_i ≥ 0` where
`I_i = 0`, and `I_i' = -e_i ≤ 0` where `I_i = 1`). Uniqueness is Mathlib's
`ODE_solution_unique_of_mem_Icc_right` on each interval `[0, T]`, with that Lipschitz constant,
since every solution starting in the box stays there (`LevinsNetwork.IsSolution.mem_Icc`).

For `R₀ < 1` the die-out is `LevinsNetwork.tendsto_zero_of_lt_one`. For `R₀ = 1` there is a
vector `w > 0` with `∑_j w_j C_ji ≤ e_i w_i` for every group `i`. Take `w > 0` and `r ≥ 0` with
`∑_j w_j C_ji = r e_i w_i`: for irreducible `C`, the Perron–Frobenius left vector of
`LevinsNetwork.exists_perron_left`; for a single group `i`, `w = 1` and `r = C_ii / e_i`. In both
cases the Collatz–Wielandt bound (`LevinsNetwork.ofReal_le_spectralRadius_of_le_sum`) gives
`r ≤ ρ(C diag(e)⁻¹) = 1`. Along the field, `L(I) = ∑_j w_j I_j` changes at the rate
`∑_k (∑_j w_j C_jk - e_k w_k) I_k - ∑_j w_j I_j (C I)_j`, which is at most `0` on the box, so
LaSalle's invariance principle (`MathlibExt.Analysis.ODE.tendsto_of_lasalle_invariant`) applies
on the box. Where the rate vanishes, every `I_j (C I)_j` vanishes. Along a solution defined for
all real times in that set, `(I_j² e^{2 e_j t})' = 2 (1 - I_j) I_j (C I)_j e^{2 e_j t} = 0`, so
`I_j(0)² = I_j(-T)² e^{-2 e_j T} ≤ e^{-2 e_j T}` for every `T`, and `I_j(0) = 0`. So the largest
invariant subset of that set is `{0}`, and every solution starting in the box tends to `0`.

For `R₀ > 1`, specialize the adaptive SIS equilibrium theorem to links that never break. To see
why every nonzero trajectory approaches the resulting equilibrium `E`, first note that at a
positive time any zero coordinate is a local minimum. Its derivative vanishes, so every group
feeding that coordinate must also be at zero. Irreducibility and continuity therefore give a time
when all coordinates are positive. From then on the trajectory stays above a small multiple of
`E`. On its compact ω-limit set take the coordinatewise minimum `l` and maximum `u`. Entire
trajectories attain the coordinate extrema, so at each contact the corresponding derivative
vanishes. This gives `field C e l ≤ 0 ≤ field C e u`. Comparing the largest coordinate ratio
against `E` gives `u ≤ E ≤ l`, so the only limit point is `E`.

## References

* Statement: [H. W. Hethcote and J. A. Yorke, *Gonorrhea Transmission Dynamics and Control*
  (§3.1, model 3.1 and Theorem 3.1, pp. 26–27 of the authors' scan)][hethcote1984gonorrhea].
* Original model and threshold result, as credited by Hethcote and Yorke:
  [A. Lajmanovich and J. A. Yorke, *A deterministic model for gonorrhea in a nonhomogeneous
  population*][lajmanovich1976deterministic].
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.MultigroupSISThreshold

open Filter Topology MathlibExt.Biology.Ecology
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Uniqueness on the box `[0, 1]ⁿ` -/

omit [DecidableEq ι] in
-- For `C ≥ 0` and `e ≥ 0`, two solutions from the same point of the box agree at every `t ≥ 0`.
private theorem eq_of_isSolution {C : Matrix ι ι ℝ} {e : ι → ℝ} (hC : ∀ i j, 0 ≤ C i j)
    (he : ∀ i, 0 ≤ e i) {I J : ℝ → ι → ℝ} (hI : LevinsNetwork.IsSolution C e I)
    (hJ : LevinsNetwork.IsSolution C e J) (h0 : J 0 = I 0)
    (hI₀ : ∀ i, I 0 i ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) : J t = I t := by
  obtain ⟨-, K, hK⟩ := LevinsNetwork.exists_isSolution_and_lipschitzOnWith hC he
  have hbox : ∀ {X : ℝ → ι → ℝ}, LevinsNetwork.IsSolution C e X →
      (∀ i, X 0 i ∈ Set.Icc (0 : ℝ) 1) → ∀ s, 0 ≤ s → X s ∈ Set.Icc (0 : ι → ℝ) 1 :=
    fun hX hX0 s hs => ⟨fun i => (hX.mem_Icc hC he hX0 hs i).1,
      fun i => (hX.mem_Icc hC he hX0 hs i).2⟩
  have hJ₀ : ∀ i, J 0 i ∈ Set.Icc (0 : ℝ) 1 := fun i => h0 ▸ hI₀ i
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => LevinsNetwork.field C e)
    (s := fun _ => Set.Icc (0 : ι → ℝ) 1) (fun _ _ => hK)
    (fun s hs => (hJ.hasDerivAt s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hJ.hasDerivAt s hs.1).hasDerivWithinAt) (fun s hs => hbox hJ hJ₀ s hs.1)
    (fun s hs => (hI.hasDerivAt s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hI.hasDerivAt s hs.1).hasDerivWithinAt) (fun s hs => hbox hI hI₀ s hs.1) h0
    ⟨ht, le_rfl⟩

/-! ### Global existence and uniqueness -/

omit [DecidableEq ι] in
/-- **Global existence and uniqueness.** Lajmanovich and Yorke (1976), as restated by Hethcote
and Yorke (1984, p. 27): on a finite index set `ι` of groups, let `C` be a contact matrix with
every `C_ij ≥ 0` and `e` recovery rates with every `e_i > 0` (for the multigroup SIS model,
`C_ij = λ_ij N_j / N_i` and `e_i = 1 / d_i`). For every initial state `I₀ ∈ [0, 1]ⁿ` there is a
solution `I` of `I' = LevinsNetwork.field C e I` on `[0, ∞)` (`LevinsNetwork.IsSolution C e I`)
with `I 0 = I₀`; it stays in `[0, 1]ⁿ`, and every solution `J` with `J 0 = I₀` agrees with `I`
for all `t ≥ 0`. This is the source's well-posedness without its continuous dependence on the
initial data, which is not stated here.

Source: H. W. Hethcote and J. A. Yorke, *Gonorrhea Transmission Dynamics and Control*, Lecture
Notes in Biomathematics 56, Springer (1984), p. 27 of the authors' public-domain scan of the typed
manuscript (the version read), which credits the well-posedness to Lajmanovich and Yorke (1976). -/
theorem exists_unique_solution (C : Matrix ι ι ℝ) (e : ι → ℝ)
    (hC : ∀ i j, 0 ≤ C i j) (he : ∀ i, 0 < e i)
    (I₀ : ι → ℝ) (hI₀ : ∀ i, I₀ i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ I : ℝ → ι → ℝ, I 0 = I₀ ∧ LevinsNetwork.IsSolution C e I ∧
      (∀ t, 0 ≤ t → ∀ i, I t i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ J : ℝ → ι → ℝ, J 0 = I₀ → LevinsNetwork.IsSolution C e J → ∀ t, 0 ≤ t → J t = I t := by
  have he' : ∀ i, 0 ≤ e i := fun i => (he i).le
  obtain ⟨I, hI, hI0⟩ := (LevinsNetwork.exists_isSolution_and_lipschitzOnWith hC he').1 I₀ hI₀
  have hI0' : ∀ i, I 0 i ∈ Set.Icc (0 : ℝ) 1 := hI0 ▸ hI₀
  refine ⟨I, hI0, hI, fun t ht i => hI.mem_Icc hC he' hI0' ht i, fun J hJ0 hJ t ht => ?_⟩
  exact eq_of_isSolution hC he' hI hJ (hJ0.trans hI0.symm) hI0' ht

/-! ### Die-out at `R₀ ≤ 1` -/

-- At `R₀ = 1`, for irreducible `C` or a single group, some `w > 0` has `∑_j w_j C_ji ≤ e_i w_i`
-- for every group `i`.
private theorem exists_subinvariant [Nonempty ι] {C : Matrix ι ι ℝ} {e : ι → ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hirr : C.IsIrreducible ∨ Subsingleton ι) (he : ∀ i, 0 < e i)
    (hR : LevinsNetwork.persistenceNumber C e = 1) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∀ i, ∑ j, w j * C j i ≤ e i * w i := by
  obtain ⟨r, w, hr, hw, hrel⟩ : ∃ r : ℝ, ∃ w : ι → ℝ, 0 ≤ r ∧ (∀ i, 0 < w i) ∧
      ∀ i, ∑ j, w j * C j i = r * e i * w i := by
    rcases hirr with hirr | hsub
    · obtain ⟨r, w, hRr, hw, hrel⟩ := LevinsNetwork.exists_perron_left hirr he
      exact ⟨r, w, by linarith, hw, hrel⟩
    · obtain ⟨i₀⟩ := ‹Nonempty ι›
      refine ⟨C i₀ i₀ / e i₀, fun _ => 1, div_nonneg (hC i₀ i₀) (he i₀).le, fun _ => one_pos,
        fun i => ?_⟩
      obtain rfl : i = i₀ := Subsingleton.elim i i₀
      rw [Fintype.sum_subsingleton _ i, div_mul_cancel₀ _ (he i).ne', one_mul, mul_one]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hρ := LevinsNetwork.ofReal_le_spectralRadius_of_le_sum hC he (fun i => (hw i).le)
    (fun h => (hw i₀).ne' (congrFun h i₀)) hr (fun i => (hrel i).ge)
  have hρ1 : spectralRadius ℂ ((C * (diagonal e)⁻¹).map (algebraMap ℝ ℂ)) = 1 :=
    (ENNReal.toReal_eq_one_iff _).1 hR
  rw [hρ1, ENNReal.ofReal_le_one] at hρ
  refine ⟨w, hw, fun i => ?_⟩
  rw [hrel i]
  nlinarith [mul_pos (he i) (hw i)]

omit [DecidableEq ι] in
-- For `w > 0` with `∑_j w_j C_ji ≤ e_i w_i` for every group `i`, and `x` in the box, the rate of
-- change `∑_j w_j f_j(x)` of `L = ∑_j w_j I_j` plus the nonnegative term `∑_j w_j x_j (C x)_j` is
-- at most `0`.
private theorem dotProduct_field_add_le {C : Matrix ι ι ℝ} {e w : ι → ℝ}
    (hwC : ∀ i, ∑ j, w j * C j i ≤ e i * w i) {x : ι → ℝ} (hx : x ∈ Set.Icc (0 : ι → ℝ) 1) :
    w ⬝ᵥ LevinsNetwork.field C e x + w ⬝ᵥ (fun j => x j * (C *ᵥ x) j) ≤ 0 := by
  classical
  rw [LevinsNetwork.field_eq_sub_mulVec, dotProduct_sub, dotProduct_mulVec, sub_add_cancel]
  refine Finset.sum_nonpos fun k _ => mul_nonpos_of_nonpos_of_nonneg ?_ (hx.1 k)
  rw [vecMul_sub, Pi.sub_apply, vecMul_diagonal, sub_nonpos, mul_comm]
  exact hwC k

omit [DecidableEq ι] in
-- For `C ≥ 0`, `w ≥ 0` and `x` in the box, `∑_j w_j x_j (C x)_j ≥ 0`.
private theorem dotProduct_crowding_nonneg {C : Matrix ι ι ℝ} {w : ι → ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hw : ∀ i, 0 ≤ w i) {x : ι → ℝ}
    (hx : x ∈ Set.Icc (0 : ι → ℝ) 1) : 0 ≤ w ⬝ᵥ (fun j => x j * (C *ᵥ x) j) :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hw j)
    (mul_nonneg (hx.1 j) (Finset.sum_nonneg fun l _ => mul_nonneg (hC j l) (hx.1 l)))

omit [DecidableEq ι] in
-- If some `w > 0` has `∑_j w_j C_ji ≤ e_i w_i` for every group `i`, every solution starting in the
-- box tends to `0`, by LaSalle's invariance principle for `L = ∑_j w_j I_j` on the box.
private theorem tendsto_zero_of_subinvariant {C : Matrix ι ι ℝ} {e : ι → ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (he : ∀ i, 0 < e i) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hwC : ∀ i, ∑ j, w j * C j i ≤ e i * w i) {I : ℝ → ι → ℝ}
    (hI : LevinsNetwork.IsSolution C e I) (hI₀ : ∀ i, I 0 i ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto I atTop (𝓝 0) := by
  have he' : ∀ i, 0 ≤ e i := fun i => (he i).le
  obtain ⟨hex, K, hK⟩ := LevinsNetwork.exists_isSolution_and_lipschitzOnWith hC he'
  -- the linear function `L(x) = ∑_j w_j x_j`
  set V : (ι → ℝ) →L[ℝ] ℝ := ∑ j, w j • ContinuousLinearMap.proj j with hV_def
  have hV : ∀ x, V x = w ⬝ᵥ x := fun x => by
    simp [hV_def, dotProduct]
  -- where the rate of change of `L` vanishes on the box, every `x_j (C x)_j` vanishes
  have hZ : ∀ x, x ∈ Set.Icc (0 : ι → ℝ) 1 → V (LevinsNetwork.field C e x) = 0 →
      ∀ j, x j * (C *ᵥ x) j = 0 := by
    intro x hx h0 j
    have h1 := dotProduct_field_add_le hwC hx
    rw [← hV, h0, zero_add] at h1
    have h2 := le_antisymm h1 (dotProduct_crowding_nonneg hC (fun i => (hw i).le) hx)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hw i).le
      (mul_nonneg (hx.1 i) (Finset.sum_nonneg fun l _ => mul_nonneg (hC i l) (hx.1 l)))).1 h2 j
      (Finset.mem_univ j)
    exact (mul_eq_zero.1 h3).resolve_left (hw j).ne'
  -- the largest invariant subset of that set is `{0}`
  have hM : MathlibExt.Analysis.ODE.largestInvariantSubset (LevinsNetwork.field C e)
      {x | x ∈ Set.Icc (0 : ι → ℝ) 1 ∧ (fun _ => V) x (LevinsNetwork.field C e x) = 0} ⊆
      {0} := by
    intro x hx
    obtain ⟨φ, hφ, hφ0, hφA⟩ := MathlibExt.Analysis.ODE.isInvariant_largestInvariantSubset x hx
    have hφZ := fun t => MathlibExt.Analysis.ODE.largestInvariantSubset_subset (hφA t)
    refine Set.mem_singleton_iff.2 (funext fun j => ?_)
    -- `φ_j(t)² e^{2 e_j t}` is constant
    have hderiv : ∀ t, HasDerivAt (fun s => φ s j * φ s j * Real.exp (2 * e j * s)) 0 t := by
      intro t
      have hφj : HasDerivAt (fun s => φ s j) (LevinsNetwork.field C e (φ t) j) t :=
        hasDerivAt_pi.1 (hφ t) j
      have hexp : HasDerivAt (fun s => Real.exp (2 * e j * s))
          (Real.exp (2 * e j * t) * (2 * e j * 1)) t :=
        ((hasDerivAt_id' t).const_mul (2 * e j)).exp
      refine ((hφj.mul hφj).mul hexp).congr_deriv ?_
      have hprod := hZ (φ t) (hφZ t).1 (hφZ t).2 j
      have hfj : LevinsNetwork.field C e (φ t) j =
          (1 - φ t j) * (C *ᵥ φ t) j - e j * φ t j := rfl
      rw [Pi.mul_apply, hfj]
      linear_combination (2 * (1 - φ t j) * Real.exp (2 * e j * t)) * hprod
    have hconst : ∀ t, φ t j * φ t j * Real.exp (2 * e j * t) =
        φ 0 j * φ 0 j * Real.exp (2 * e j * 0) :=
      fun t => is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
        (fun s => (hderiv s).deriv) t 0
    -- so `x_j² ≤ e^{-2 e_j T}` for every `T`
    have hbound : ∀ T : ℝ, x j * x j ≤ Real.exp (-(2 * e j * T)) := by
      intro T
      have h := hconst (-T)
      rw [hφ0, mul_zero, Real.exp_zero, mul_one] at h
      have hφT := (hφZ (-T)).1
      have h0 : 0 ≤ φ (-T) j := hφT.1 j
      have h1 : φ (-T) j ≤ 1 := hφT.2 j
      have hsq : φ (-T) j * φ (-T) j ≤ 1 := by nlinarith
      have he2 : Real.exp (2 * e j * -T) = Real.exp (-(2 * e j * T)) := by ring_nf
      rw [he2] at h
      rw [← h]
      exact mul_le_of_le_one_left (Real.exp_pos _).le hsq
    have hlim : Tendsto (fun T : ℝ => Real.exp (-(2 * e j * T))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (by linarith [he j] : 0 < 2 * e j))
    have hle : x j * x j ≤ 0 := ge_of_tendsto' hlim hbound
    exact mul_self_eq_zero.1 (le_antisymm hle (mul_self_nonneg _))
  -- LaSalle's invariance principle on the box
  refine MathlibExt.Analysis.ODE.tendsto_of_lasalle_invariant (V := fun x => V x)
    (V' := fun _ => V) isCompact_Icc hK ?_ (fun t ht => (hI.hasDerivAt t ht).hasDerivWithinAt)
    (fun t ht => ⟨fun i => (hI.mem_Icc hC he' hI₀ ht i).1, fun i => (hI.mem_Icc hC he' hI₀ ht i).2⟩)
    (fun x _ => V.hasFDerivAt) (fun x hx => ?_) hM
  · intro x hx
    obtain ⟨φ, hφ, hφ0⟩ := hex x fun i => ⟨hx.1 i, hx.2 i⟩
    have hφ0' : ∀ i, φ 0 i ∈ Set.Icc (0 : ℝ) 1 := fun i => hφ0 ▸ ⟨hx.1 i, hx.2 i⟩
    exact ⟨φ, fun t ht => (hφ.hasDerivAt t ht).hasDerivWithinAt, hφ0, fun t ht =>
      ⟨fun i => (hφ.mem_Icc hC he' hφ0' ht i).1, fun i => (hφ.mem_Icc hC he' hφ0' ht i).2⟩⟩
  · have h1 := dotProduct_field_add_le hwC hx
    have h2 := dotProduct_crowding_nonneg hC (fun i => (hw i).le) hx
    change V (LevinsNetwork.field C e x) ≤ 0
    rw [hV]
    linarith

/-- **Lajmanovich–Yorke theorem, die-out.** Theorem 3.1 of Hethcote and Yorke (1984), after
Lajmanovich and Yorke (1976): let the index set `ι` of groups be finite and nonempty, let `C` be a
contact matrix with every `C_ij ≥ 0` that is irreducible or has a single group, and let `e` be
recovery rates with every `e_i > 0`. If the persistence number satisfies
`R₀ = LevinsNetwork.persistenceNumber C e ≤ 1` (the critical case `R₀ = 1` included; equivalently
`s(A) ≤ 0` in Hethcote and Yorke's notation), then every solution `I` of
`LevinsNetwork.IsSolution C e I` with `I 0 ∈ [0, 1]ⁿ` tends to `0`. The source asks only that the
population cannot be split into two parts that do not contact each other. A single group cannot
be split even when `C = 0`, which `Matrix.IsIrreducible` excludes, since it asks for a path of
positive length from each group to itself.

Source: H. W. Hethcote and J. A. Yorke, *Gonorrhea Transmission Dynamics and Control*, Lecture
Notes in Biomathematics 56, Springer (1984), Theorem 3.1 (p. 27 of the authors' public-domain scan
of the typed manuscript, the version read), which they credit to Lajmanovich and Yorke (1976). -/
theorem tendsto_zero_of_persistenceNumber_le_one [Nonempty ι] (C : Matrix ι ι ℝ)
    (e : ι → ℝ) (hC : ∀ i j, 0 ≤ C i j) (hirr : C.IsIrreducible ∨ Subsingleton ι)
    (he : ∀ i, 0 < e i)
    (hR : LevinsNetwork.persistenceNumber C e ≤ 1) (I : ℝ → ι → ℝ)
    (hI : LevinsNetwork.IsSolution C e I) (hI₀ : ∀ i, I 0 i ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto I atTop (𝓝 0) := by
  rcases hR.lt_or_eq with hlt | heq
  · exact LevinsNetwork.tendsto_zero_of_lt_one hC he hlt hI hI₀
  · obtain ⟨w, hw, hwC⟩ := exists_subinvariant hC hirr he heq
    exact tendsto_zero_of_subinvariant hC he hw hwC hI hI₀

end Domains.Biology.Epidemiology.MultigroupSISThreshold

end

namespace WantedExt.Biology.Epidemiology.MultigroupSISThresholdWanted

open Filter Topology Matrix Set MathlibExt.Biology.Ecology
open MathlibExt.Analysis.ODE

variable {ι : Type*} [Fintype ι] {C : Matrix ι ι ℝ} {e : ι → ℝ}

-- With no link breaking and unit creation, the adaptive model has all links present at equilibrium.
private theorem exists_positive_equilibrium [DecidableEq ι] [Nonempty ι]
    (hirr : C.IsIrreducible) (he : ∀ i, 0 < e i) (hR : 1 < LevinsNetwork.persistenceNumber C e) :
    ∃ E : ι → ℝ, (∀ i, E i ∈ Ioo (0 : ℝ) 1) ∧ LevinsNetwork.field C e E = 0 := by
  let p : Domains.Biology.Epidemiology.MultigroupAdaptiveSIS.Params ι := {
    δ := e, β := C, ζ := fun _ _ => 1, ξ := fun _ _ => 1
    fbr := fun _ _ _ => 0, fcr := fun _ _ _ => 1
    δ_pos := he, β_irreducible := hirr
    ζ_pos := fun _ _ => one_pos, ξ_pos := fun _ _ => one_pos
    fbr_nonneg := fun _ _ _ _ => le_rfl, fcr_nonneg := fun _ _ _ _ => zero_le_one
    rate_pos := fun _ _ => by norm_num }
  have hM : p.infectionMatrix = C := by
    ext i j
    change C i j * p.zDFE i j = C i j
    rw [p.zDFE_eq_one_of_fbr_zero (fun _ _ => rfl), mul_one]
  have hR' : 1 < p.R0 := by
    unfold Domains.Biology.Epidemiology.MultigroupAdaptiveSIS.Params.R0
    rwa [hM]
  obtain ⟨E, z, ⟨hbox, hprev, hlink⟩, hpos⟩ := p.exists_endemic_of_one_lt_R0
    (fun _ _ => ⟨continuousOn_const, continuousOn_const⟩) (fun _ _ _ _ => one_pos) hR'
  have hz (i j : ι) : z i j = 1 := by
    have h := hlink i j
    change -(1 * z i j * 0) + 1 * (1 - z i j) * 1 = 0 at h
    linarith
  have hf (i : ι) : LevinsNetwork.field C e E i = 0 := by
    have h := hprev i
    change -(e i * E i) + (1 - E i) * ∑ j, C i j * E j * z i j = 0 at h
    simpa only [hz, mul_one, LevinsNetwork.field, mulVec, dotProduct, sub_eq_neg_add] using h
  refine ⟨E, fun i => ⟨hpos i, lt_of_le_of_ne (hbox.1 i).2 ?_⟩, funext hf⟩
  intro hi
  have h := hf i
  simp [LevinsNetwork.field, hi, (he i).ne'] at h

-- At a coordinate where two ordered states agree, the field preserves their order.
private theorem field_le_at_contact (hC : ∀ i j, 0 ≤ C i j) {x y : ι → ℝ} (hxy : x ≤ y)
    {i : ι} (hi : x i = y i) (hx : x i ≤ 1) :
    LevinsNetwork.field C e x i ≤ LevinsNetwork.field C e y i := by
  have hsum : (C *ᵥ x) i ≤ (C *ᵥ y) i := dotProduct_le_dotProduct_of_nonneg_left hxy (hC i)
  simp only [LevinsNetwork.field, ← hi]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left hsum (sub_nonneg.2 hx)) _

-- A subsolution in the box lies below any strictly positive supersolution. Otherwise the
-- largest coordinate ratio r exceeds one, but the field at the contact with r • y is negative.
private theorem le_of_field_signs [Nonempty ι] (hC : ∀ i j, 0 ≤ C i j) (he : ∀ i, 0 < e i)
    {x y : ι → ℝ} (hx : x ≤ 1) (hy : ∀ i, 0 < y i) (hfx : 0 ≤ LevinsNetwork.field C e x)
    (hfy : LevinsNetwork.field C e y ≤ 0) : x ≤ y := by
  obtain ⟨i, hmax⟩ := Finite.exists_max fun k => x k / y k
  let r := x i / y i
  have hxy : x ≤ r • y := fun k => (div_le_iff₀ (hy k)).1 (hmax k)
  have hi : x i = r * y i := (div_eq_iff (hy i).ne').1 rfl
  suffices hr : r ≤ 1 by
    exact fun j => (hxy j).trans (mul_le_of_le_one_left (hy j).le hr)
  by_contra! hr
  have hr0 := one_pos.trans hr
  have hf := (hfx i).trans (field_le_at_contact hC hxy hi (hx i))
  change 0 ≤ (1 - r * y i) * (C *ᵥ (r • y)) i - e i * (r * y i) at hf
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul] at hf
  have ha : 0 < (1 - r * y i) * (r * (C *ᵥ y) i) := by
    linarith [mul_pos (he i) (mul_pos hr0 (hy i))]
  have hCy := pos_of_mul_pos_right (pos_of_mul_pos_right ha (sub_nonneg.2 (hi ▸ hx i))) hr0.le
  have hfi := hfy i
  change (1 - y i) * (C *ᵥ y) i - e i * y i ≤ 0 at hfi
  have hs := mul_nonpos_of_nonneg_of_nonpos hr0.le hfi
  nlinarith only [hf, hs, mul_pos (mul_pos (mul_pos hr0 (sub_pos.2 hr)) (hy i)) hCy]

-- At positive time, a zero coordinate attains a local minimum, so its derivative vanishes.
-- Irreducibility then rules out a cut between the zero and the positive coordinates.
private theorem exists_time_pos (hirr : C.IsIrreducible) {I : ℝ → ι → ℝ}
    (hI : LevinsNetwork.IsSolution C e I) (hbox : ∀ t, 0 ≤ t → 0 ≤ I t) (hne : I 0 ≠ 0) :
    ∃ t > 0, ∀ i, 0 < I t i := by
  obtain ⟨j, hj⟩ : ∃ j, 0 < I 0 j := by
    by_contra! hall
    exact hne (funext fun j => le_antisymm (hall j) (hbox 0 le_rfl j))
  have hc := (hasDerivAt_pi.1 (hI.hasDerivAt 0 le_rfl) j).continuousAt
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi 0 ∧ 0 < I t j := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (hc.tendsto.eventually (lt_mem_nhds hj))] with t ht hp using ⟨ht, hp⟩
  obtain ⟨t, ht, htj⟩ := hnear.exists
  refine ⟨t, ht, fun i => ?_⟩
  by_contra hi
  obtain ⟨k, hk, m, hm, hkm⟩ := (MetaMathlibExt.Matrix.isSupportIrreducible_iff_cut C).1
    hirr.isSupportIrreducible {j | 0 < I t j} ⟨j, htj⟩ ⟨i, hi⟩
  have hk0 : I t k = 0 := le_antisymm (not_lt.1 hk) (hbox t ht.le k)
  have hmin : IsLocalMin (fun s => I s k) t := by
    filter_upwards [le_mem_nhds ht] with s hs
    exact hk0 ▸ hbox s hs k
  have hf := hmin.hasDerivAt_eq_zero (hasDerivAt_pi.1 (hI.hasDerivAt t ht.le) k)
  have hz : (C *ᵥ I t) k = 0 := by simpa [LevinsNetwork.field, hk0] using hf
  have hsum : C k m * I t m ≤ (C *ᵥ I t) k :=
    Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) =>
      mul_nonneg (hirr.nonneg k l) (hbox t ht.le l)) (Finset.mem_univ m)
  exact (mul_pos (lt_of_le_of_ne (hirr.nonneg k m) hkm.symm) hm).not_ge (hz ▸ hsum)

-- Once I(T) is positive, the trajectory stays above a positive multiple of E. The field
-- points into the box [a • E, 1]: on its lower faces use F(aE) ≥ a F(E) = 0.
private theorem eventually_mem_positive_box [Nonempty ι] (hirr : C.IsIrreducible)
    (he : ∀ i, 0 < e i) {E : ι → ℝ} (hE : ∀ i, E i ∈ Ioo (0 : ℝ) 1)
    (hfE : LevinsNetwork.field C e E = 0) {I : ℝ → ι → ℝ} (hI : LevinsNetwork.IsSolution C e I)
    (hbox : ∀ t, 0 ≤ t → I t ∈ Icc (0 : ι → ℝ) 1) (hne : I 0 ≠ 0) :
    ∃ lo : ι → ℝ, (∀ i, 0 < lo i) ∧ ∀ᶠ t in atTop, I t ∈ Icc lo 1 := by
  obtain ⟨T, hT, hpos⟩ := exists_time_pos hirr hI (fun t ht => (hbox t ht).1) hne
  obtain ⟨k, hk⟩ := Finite.exists_min (I T)
  let a := I T k
  have ha : 0 < a := hpos k
  have ha1 : a ≤ 1 := (hbox T hT.le).2 k
  have hlo : a • E ≤ I T := fun i =>
    (mul_le_of_le_one_right ha.le (hE i).2.le).trans (hk i)
  have hlow (i : ι) : 0 ≤ LevinsNetwork.field C e (a • E) i := by
    have hsum : 0 ≤ (C *ᵥ E) i := dotProduct_nonneg_of_nonneg
      (hirr.nonneg i) (fun j => (hE j).1.le)
    have hzero := congrFun hfE i
    change (1 - E i) * (C *ᵥ E) i - e i * E i = 0 at hzero
    simp only [LevinsNetwork.field, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg ha.le (sub_nonneg.2 ha1)) (hE i).1.le) hsum,
      congrArg (a * ·) hzero]
  have hdiff : ContDiff ℝ 1 (LevinsNetwork.field C e) := by
    refine contDiff_pi.2 fun i => ?_
    simp only [LevinsNetwork.field, mulVec, dotProduct]
    fun_prop
  refine ⟨a • E, fun i => mul_pos ha (hE i).1, eventually_atTop.2 ⟨T, fun t ht => ?_⟩⟩
  refine mapsTo_Icc_of_inward (hlo.trans (hbox T hT.le).2) hdiff.locallyLipschitz ?_
    (fun s hs => (hI.hasDerivAt s (hT.le.trans hs.1)).hasDerivWithinAt)
    ⟨hlo, (hbox T hT.le).2⟩ (right_mem_Icc.2 ht)
  intro x hx i
  constructor
  · intro hi
    exact (hlow i).trans (field_le_at_contact hirr.nonneg hx.1 hi.symm (hi ▸ hx.2 i))
  · intro hi
    simpa [LevinsNetwork.field, hi] using (he i).le

-- The coordinate extrema on a compact invariant set are attained on entire trajectories.
-- Their derivatives vanish there, even when different coordinates attain their extrema at
-- different points. Thus the upper and lower envelopes have opposite field signs.
private theorem invariant_subset_equilibrium [Nonempty ι] (hC : ∀ i j, 0 ≤ C i j)
    (he : ∀ i, 0 < e i) {A : Set (ι → ℝ)} (hc : IsCompact A) (hne : A.Nonempty)
    (hinv : IsInvariant (LevinsNetwork.field C e) A)
    (hbox : ∀ x ∈ A, ∀ i, x i ∈ Ioc (0 : ℝ) 1) {E : ι → ℝ} (hE : ∀ i, E i ∈ Ioo (0 : ℝ) 1)
    (hfE : LevinsNetwork.field C e E = 0) : A ⊆ {E} := by
  have hext {x : ι → ℝ} (hx : x ∈ A) (i : ι) (hi : IsExtrOn (fun z => z i) A x) :
      LevinsNetwork.field C e x i = 0 := by
    obtain ⟨φ, hd, rfl, hφ⟩ := hinv x hx
    have hloc : IsLocalExtr (fun t => φ t i) 0 :=
      hi.comp_of_tendsto (tendsto_principal.2 (.of_forall hφ))
    exact hloc.hasDerivAt_eq_zero (hasDerivAt_pi.1 (hd 0) i)
  choose p hp hmin using fun i : ι => hc.exists_isMinOn hne (continuous_apply i).continuousOn
  choose q hq hmax using fun i : ι => hc.exists_isMaxOn hne (continuous_apply i).continuousOn
  let l := fun i => p i i
  let u := fun i => q i i
  have hl {x} (hx : x ∈ A) : l ≤ x := fun i => isMinOn_iff.1 (hmin i) x hx
  have hu {x} (hx : x ∈ A) : x ≤ u := fun i => isMaxOn_iff.1 (hmax i) x hx
  have hfl : LevinsNetwork.field C e l ≤ 0 := fun i =>
    (field_le_at_contact hC (hl (hp i)) rfl (hbox _ (hp i) i).2).trans_eq
      (hext (hp i) i (hmin i).isExtrOn)
  have hfu : 0 ≤ LevinsNetwork.field C e u := fun i =>
    (hext (hq i) i (hmax i).isExtrOn).symm.trans_le
      (field_le_at_contact hC (hu (hq i)) rfl (hbox _ (hq i) i).2)
  have huE := le_of_field_signs hC he (fun i => (hbox _ (hq i) i).2) (fun i => (hE i).1) hfu hfE.le
  have hEl := le_of_field_signs hC he (fun i => (hE i).2.le) (fun i => (hbox _ (hp i) i).1)
    hfE.ge hfl
  exact fun _ hx => le_antisymm ((hu hx).trans huE) (hEl.trans (hl hx))

variable [DecidableEq ι]

public section

/-- **Lajmanovich–Yorke theorem, endemic case** (Theorem 3.1 of Hethcote and Yorke 1984, after
Lajmanovich and Yorke 1976): let the index set `ι` of groups be finite and nonempty, let `C` be an
irreducible contact matrix, and let `e` be recovery rates with every `e_i > 0`. If
`1 < LevinsNetwork.persistenceNumber C e` (equivalently `s(A) > 0`), there is a unique equilibrium
`E` (`LevinsNetwork.field C e E = 0`) with every coordinate in `(0, 1)`, and every solution `I` of
`LevinsNetwork.IsSolution C e I` with `I 0 ∈ [0, 1]ⁿ` and `I 0 ≠ 0` tends to `E`. -/
theorem exists_endemic_of_one_lt_persistenceNumber [Nonempty ι] (C : Matrix ι ι ℝ)
    (e : ι → ℝ) (hirr : C.IsIrreducible) (he : ∀ i, 0 < e i)
    (hR : 1 < LevinsNetwork.persistenceNumber C e) :
    ∃ E : ι → ℝ, (∀ i, E i ∈ Set.Ioo (0 : ℝ) 1) ∧ LevinsNetwork.field C e E = 0 ∧
      (∀ E' : ι → ℝ, (∀ i, E' i ∈ Set.Ioo (0 : ℝ) 1) → LevinsNetwork.field C e E' = 0 →
        E' = E) ∧
      ∀ I : ℝ → ι → ℝ, LevinsNetwork.IsSolution C e I → (∀ i, I 0 i ∈ Set.Icc (0 : ℝ) 1) →
        I 0 ≠ 0 → Tendsto I atTop (𝓝 E) := by
  obtain ⟨E, hE, hfE⟩ := exists_positive_equilibrium hirr he hR
  refine ⟨E, hE, hfE, fun E' hE' hfE' => ?_, fun I hI h0 hne => ?_⟩
  · exact le_antisymm
      (le_of_field_signs hirr.nonneg he (fun i => (hE' i).2.le) (fun i => (hE i).1) hfE'.ge hfE.le)
      (le_of_field_signs hirr.nonneg he (fun i => (hE i).2.le) (fun i => (hE' i).1) hfE.ge hfE'.le)
  · let K := Icc (0 : ι → ℝ) 1
    have hmem {J : ℝ → ι → ℝ} (hJ : LevinsNetwork.IsSolution C e J) (hJ0 : J 0 ∈ K)
        (t : ℝ) (ht : 0 ≤ t) : J t ∈ K := by
      have h := hJ.mem_Icc hirr.nonneg (fun i => (he i).le) (fun i => ⟨hJ0.1 i, hJ0.2 i⟩) ht
      exact ⟨fun i => (h i).1, fun i => (h i).2⟩
    have hbox := hmem hI ⟨fun i => (h0 i).1, fun i => (h0 i).2⟩
    obtain ⟨hex, L, hL⟩ := LevinsNetwork.exists_isSolution_and_lipschitzOnWith hirr.nonneg
      (fun i => (he i).le)
    have hinv : IsForwardInvariant (LevinsNetwork.field C e) K := by
      intro x hx
      obtain ⟨J, hJ, hJ0⟩ := hex x fun i => ⟨hx.1 i, hx.2 i⟩
      exact ⟨J, fun t ht => (hJ.hasDerivAt t ht).hasDerivWithinAt, hJ0, hmem hJ (hJ0 ▸ hx)⟩
    obtain ⟨lo, hlo, hev⟩ := eventually_mem_positive_box hirr he hE hfE hI hbox hne
    let Ω := {x | MapClusterPt x atTop I}
    have hΩ : Ω ⊆ Icc lo 1 := fun _ hx => mem_of_mapClusterPt_of_eventually_mem hx isClosed_Icc hev
    have hc : IsCompact Ω := isCompact_Icc.of_isClosed_subset isClosed_setOfPred_clusterPt hΩ
    have hi := isInvariant_setOf_mapClusterPt isCompact_Icc hL hinv
      (fun t ht => (hI.hasDerivAt t ht).hasDerivWithinAt) hbox
    have hs := invariant_subset_equilibrium hirr.nonneg he hc (nonempty_setOf_mapClusterPt
      isCompact_Icc hbox) hi (fun x hx i => ⟨(hlo i).trans_le ((hΩ hx).1 i), (hΩ hx).2 i⟩) hE hfE
    exact tendsto_nhds.2 fun U hU hEU => eventually_mem_of_setOf_mapClusterPt_subset
      isCompact_Icc hbox hs hU (singleton_subset_iff.2 hEU)

end

end WantedExt.Biology.Epidemiology.MultigroupSISThresholdWanted
