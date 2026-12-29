/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Norms of bounded linear functionals on Hilbert spaces

Through the Riesz representation a bounded linear functional on a Hilbert space behaves like a
vector. Two consequences:

* every functional on a nonzero Hilbert space attains its norm on some nonzero vector, while on
  $\ell^1$ the functional $f\mapsto\sum_k(1-1/(k+2))f_k$ never does;
* if $\|\varphi+\psi\|=\|\varphi\|+\|\psi\|$, one functional is a scalar multiple of the other.
  This holds on every inner product space, complete or not: extend both functionals to the
  completion.

The second statement fails in the Banach space $\mathbb R^2$ with the max norm.
-/

public section

open InnerProductSpace RCLike

namespace HilbertDualNorms

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- The weights `1 - 1 / (k + 2)` of a functional on `ℓ¹` that does not attain its norm. -/
private noncomputable def wt (k : ℕ) : ℝ := 1 - 1 / ((k : ℝ) + 2)

private theorem wt_pos (k : ℕ) : 0 < wt k := by
  have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [k.cast_nonneg (α := ℝ)])
  unfold wt; linarith

private theorem wt_lt_one (k : ℕ) : wt k < 1 := by
  have : 0 < 1 / ((k : ℝ) + 2) := by positivity
  unfold wt; linarith

private theorem summable_norm_l1 (f : lp (fun _ : ℕ ↦ ℝ) 1) : Summable fun k ↦ ‖f k‖ := by
  have := (memℓp_gen_iff (p := 1) (by norm_num)).mp (lp.memℓp f)
  simpa using this

private theorem norm_l1 (f : lp (fun _ : ℕ ↦ ℝ) 1) : ‖f‖ = ∑' k, ‖f k‖ := by
  simpa using lp.norm_eq_tsum_rpow (p := 1) (by norm_num) f

private theorem summable_wt_mul (f : lp (fun _ : ℕ ↦ ℝ) 1) : Summable fun k ↦ wt k * f k :=
  Summable.of_norm_bounded (summable_norm_l1 f) fun k ↦ by
    rw [norm_mul, Real.norm_of_nonneg (wt_pos k).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (wt_lt_one k).le

/-- The functional `f ↦ ∑ (1 - 1 / (k + 2)) f k` on `ℓ¹`, of norm at most one. -/
private noncomputable def wtFunctional : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∑' k, wt k * f k
      map_add' := fun f g ↦ by
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
        exact (summable_wt_mul f).tsum_add (summable_wt_mul g)
      map_smul' := fun c f ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_left_comm _ c, tsum_mul_left] }
    1 fun f ↦ by
      rw [one_mul, norm_l1]
      refine (norm_tsum_le_tsum_norm (summable_wt_mul f).norm).trans
        ((summable_wt_mul f).norm.tsum_le_tsum (fun k ↦ ?_) (summable_norm_l1 f))
      rw [norm_mul, Real.norm_of_nonneg (wt_pos k).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (wt_lt_one k).le

private theorem wtFunctional_apply (f : lp (fun _ : ℕ ↦ ℝ) 1) :
    wtFunctional f = ∑' k, wt k * f k := rfl

private theorem norm_wtFunctional : ‖wtFunctional‖ = 1 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  have hk : ∀ k : ℕ, wt k ≤ ‖wtFunctional‖ := fun k ↦ by
    have h := wtFunctional.le_opNorm (lp.single 1 k (1 : ℝ))
    rw [lp.norm_single (by norm_num), norm_one, mul_one, wtFunctional_apply] at h
    have hs : (∑' j, wt j * (lp.single 1 k (1 : ℝ) : ℕ → ℝ) j) = wt k := by
      rw [tsum_eq_single k fun j hj ↦ by rw [lp.single_apply_ne 1 k _ hj, mul_zero]]
      rw [lp.single_apply_self, mul_one]
    rw [hs, Real.norm_of_nonneg (wt_pos k).le] at h
    exact h
  have hlim : Filter.Tendsto wt Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
      refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp
        (Filter.tendsto_add_atTop_nat 1)).congr fun k ↦ ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    rw [sub_zero] at h1
    exact h1
  exact le_of_tendsto' hlim hk

/-- **A functional on $\ell^1$ that does not attain its norm.** On the Banach space $\ell^1$ of
real summable sequences there is a bounded linear functional $\varphi$ such that
$|\varphi(f)|<\|\varphi\|\,\|f\|$ for every nonzero $f$.

Source: posed as Exercise 23(a) in Section 8B of Sheldon Axler, *Measure, Integration & Real
Analysis*, GTM 282, 2020 edition, p. 236 (not read; unverified). The proof is derived here. The
particular example (the weights `1 - 1/(k+2)` on `ℓ¹`) is chosen here. -/
theorem exists_l1_functional_norm_apply_lt :
    ∃ φ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1), ∀ f, f ≠ 0 → ‖φ f‖ < ‖φ‖ * ‖f‖ := by
  refine ⟨wtFunctional, fun f hf ↦ ?_⟩
  rw [norm_wtFunctional, one_mul, norm_l1, wtFunctional_apply]
  obtain ⟨i, hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (lp.ext (funext h))
  refine (norm_tsum_le_tsum_norm (summable_wt_mul f).norm).trans_lt
    ((summable_wt_mul f).norm.tsum_lt_tsum (i := i) (fun k ↦ ?_) ?_ (summable_norm_l1 f))
  · rw [norm_mul, Real.norm_of_nonneg (wt_pos k).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (wt_lt_one k).le
  · dsimp only
    rw [norm_mul, Real.norm_of_nonneg (wt_pos i).le]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hi) (wt_lt_one i)

/-- **A functional on a nonzero Hilbert space attains its norm.** Let $V$ be a nonzero
Hilbert space over $\mathbb R$ or $\mathbb C$ and $\varphi$ a bounded linear functional on $V$.
Then it is not the case that $|\varphi(f)|<\|\varphi\|\,\|f\|$ for every nonzero $f\in V$.

Source: posed as Exercise 23(b) in Section 8B of Sheldon Axler, *Measure, Integration & Real
Analysis*, GTM 282, 2020 edition, p. 236 (not read; unverified). The proof is derived here. -/
theorem not_forall_norm_apply_lt [Nontrivial V] (φ : StrongDual 𝕜 V) :
    ¬ ∀ f : V, f ≠ 0 → ‖φ f‖ < ‖φ‖ * ‖f‖ := by
  intro h
  by_cases hφ : φ = 0
  · obtain ⟨f, hf⟩ := exists_ne (0 : V)
    simpa [hφ] using h f hf
  set g := (toDual 𝕜 V).symm φ with hg
  have hg0 : g ≠ 0 := by
    intro h0
    apply hφ
    rw [← (toDual 𝕜 V).apply_symm_apply φ, ← hg, h0, map_zero]
  have hgn : ‖g‖ = ‖φ‖ := by rw [hg, LinearIsometryEquiv.norm_map]
  have hval : φ g = ⟪g, g⟫ := by rw [← toDual_symm_apply, ← hg]
  have := h g hg0
  rw [hval, inner_self_eq_norm_sq_to_K, norm_pow, norm_ofReal, abs_norm, hgn] at this
  nlinarith [this]

omit [CompleteSpace V] in
/-- Equality in the triangle inequality forces a vector to be a nonnegative multiple. -/
private theorem norm_smul_eq_of_norm_add_eq {x y : V} (h : ‖x + y‖ = ‖x‖ + ‖y‖) :
    (‖y‖ : 𝕜) • x = (‖x‖ : 𝕜) • y := by
  let := InnerProductSpace.rclikeToReal 𝕜 V
  exact norm_add_eq_iff_real.mp h

omit [CompleteSpace V] in
/-- **Equality in the triangle inequality for functionals on an inner product space.** Let $V$ be
an inner product space over $\mathbb R$ or $\mathbb C$, not necessarily complete, and
$\varphi,\psi$ bounded linear functionals on $V$ with $\|\varphi+\psi\|=\|\varphi\|+\|\psi\|$.
Then one of $\varphi,\psi$ is a scalar multiple of the other.

Source: posed as Exercise 24(a) in Section 8B of Sheldon Axler, *Measure, Integration & Real
Analysis*, GTM 282, 2020 edition, p. 236 (not read; unverified). The proof is derived here. -/
theorem exists_smul_of_norm_add_eq {φ ψ : StrongDual 𝕜 V} (h : ‖φ + ψ‖ = ‖φ‖ + ‖ψ‖) :
    (∃ c : 𝕜, φ = c • ψ) ∨ ∃ c : 𝕜, ψ = c • φ := by
  let ι : V →L[𝕜] UniformSpace.Completion V := UniformSpace.Completion.toComplL
  have hd : DenseRange ι := UniformSpace.Completion.denseRange_coe
  have hu : IsUniformInducing ι := UniformSpace.Completion.isUniformInducing_coe V
  let E : StrongDual 𝕜 V → StrongDual 𝕜 (UniformSpace.Completion V) := fun f => f.extend ι
  have hE : ∀ f x, E f (ι x) = f x := fun f x => ContinuousLinearMap.extend_eq f hd hu x
  have hext : ∀ L₁ L₂ : StrongDual 𝕜 (UniformSpace.Completion V),
      (∀ x, L₁ (ι x) = L₂ (ι x)) → L₁ = L₂ :=
    fun L₁ L₂ hL => ContinuousLinearMap.coeFn_injective
      (hd.equalizer L₁.continuous L₂.continuous (funext hL))
  have hnorm : ∀ f, ‖E f‖ = ‖f‖ := by
    intro f
    refine le_antisymm ?_ ?_
    · simpa using ContinuousLinearMap.opNorm_extend_le f (N := 1) hd
        (fun x => by simp [ι, UniformSpace.Completion.norm_coe])
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
      rw [← hE f x]
      simpa [ι, UniformSpace.Completion.norm_coe] using (E f).le_opNorm (ι x)
  have hadd : E (φ + ψ) = E φ + E ψ :=
    hext _ _ fun x => by simp only [hE, add_apply]
  have h' : ‖E φ + E ψ‖ = ‖E φ‖ + ‖E ψ‖ := by rw [← hadd, hnorm, hnorm, hnorm, h]
  have hres : ∀ (f g : StrongDual 𝕜 V) (c : 𝕜), E f = c • E g → f = c • g := by
    intro f g c hfg
    ext x
    have := congrArg (fun L : StrongDual 𝕜 (UniformSpace.Completion V) => L (ι x)) hfg
    simpa [hE] using this
  suffices key : (∃ c : 𝕜, E φ = c • E ψ) ∨ ∃ c : 𝕜, E ψ = c • E φ by
    rcases key with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact Or.inl ⟨c, hres _ _ c hc⟩
    · exact Or.inr ⟨c, hres _ _ c hc⟩
  -- The complete case, on the completion, through the Riesz representation.
  set x := (toDual 𝕜 (UniformSpace.Completion V)).symm (E φ) with hx
  set y := (toDual 𝕜 (UniformSpace.Completion V)).symm (E ψ) with hy
  have hxy : ‖x + y‖ = ‖x‖ + ‖y‖ := by
    rw [hx, hy, ← map_add, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map, h']
  have hsm := norm_smul_eq_of_norm_add_eq (𝕜 := 𝕜) hxy
  rcases eq_or_ne x 0 with hx0 | hx0
  · left
    have hφ0 : E φ = 0 := by
      rw [← (toDual 𝕜 (UniformSpace.Completion V)).apply_symm_apply (E φ), ← hx, hx0, map_zero]
    exact ⟨0, by rw [hφ0]; exact (zero_smul 𝕜 (E ψ)).symm⟩
  · right
    have hxn : (‖x‖ : 𝕜) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx0)
    refine ⟨((‖y‖ / ‖x‖ : ℝ) : 𝕜), ?_⟩
    have hyx : y = ((‖y‖ / ‖x‖ : ℝ) : 𝕜) • x := by
      rw [ofReal_div, div_eq_mul_inv, mul_comm, mul_smul, hsm, smul_smul, inv_mul_cancel₀ hxn,
        one_smul]
    have hdy : (toDual 𝕜 (UniformSpace.Completion V)) y =
        ((‖y‖ / ‖x‖ : ℝ) : 𝕜) • (toDual 𝕜 (UniformSpace.Completion V)) x := by
      conv_lhs => rw [hyx]
      rw [LinearIsometryEquiv.map_smulₛₗ, RCLike.conj_ofReal]
    have eψ : E ψ = (toDual 𝕜 (UniformSpace.Completion V)) y := by
      rw [hy, LinearIsometryEquiv.apply_symm_apply]
    have eφ : E φ = (toDual 𝕜 (UniformSpace.Completion V)) x := by
      rw [hx, LinearIsometryEquiv.apply_symm_apply]
    rw [eψ, hdy, ← eφ]

/-- **For the max norm, triangle equality does not align two functionals.**
On the Banach space $\mathbb R^2$ with $\|(x,y)\|=\max\{|x|,|y|\}$ there are bounded
linear functionals $\varphi,\psi$ with $\|\varphi+\psi\|=\|\varphi\|+\|\psi\|$ such that
neither is a scalar multiple of the other.

Source: posed as Exercise 24(b) in Section 8B of Sheldon Axler, *Measure, Integration & Real
Analysis*, GTM 282, 2020 edition, p. 236 (not read; unverified). The proof is derived here. The
particular example (the coordinate functionals on `(ℝ², max)`) is chosen here. -/
theorem exists_norm_add_eq_not_smul :
    ∃ φ ψ : StrongDual ℝ (ℝ × ℝ), ‖φ + ψ‖ = ‖φ‖ + ‖ψ‖ ∧ (¬ ∃ c : ℝ, φ = c • ψ) ∧
      ¬ ∃ c : ℝ, ψ = c • φ := by
  set φ := ContinuousLinearMap.fst ℝ ℝ ℝ
  set ψ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h11 : ‖((1 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have hφ : ‖φ‖ = 1 := by simp [φ]
  have hψ : ‖ψ‖ = 1 := by simp [ψ]
  refine ⟨φ, ψ, le_antisymm ((norm_add_le _ _).trans_eq rfl) ?_, ?_, ?_⟩
  · have := (φ + ψ).le_opNorm ((1 : ℝ), (1 : ℝ))
    rw [hφ, hψ]
    norm_num [φ, ψ, h11] at this ⊢
    linarith
  · rintro ⟨c, hc⟩
    have := congrArg (fun L : StrongDual ℝ (ℝ × ℝ) ↦ L ((1 : ℝ), (0 : ℝ))) hc
    norm_num [φ, ψ] at this
  · rintro ⟨c, hc⟩
    have := congrArg (fun L : StrongDual ℝ (ℝ × ℝ) ↦ L ((0 : ℝ), (1 : ℝ))) hc
    norm_num [φ, ψ] at this

end HilbertDualNorms
