/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.RockPaperScissorsStability
import Domains.Biology.Dynamics.ReplicatorUniqueness
import MathlibExt.Analysis.Convex.ConstrainedOptimization
import MathlibExt.Analysis.ODE.RayReturn
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rock–paper–scissors: closed orbits when `det A = 0`

For losses `aᵢ > 0` and wins `bᵢ > 0`, let `A = rpsMatrix a b` and let `z` be the interior rest
point of the replicator equation `xᵢ' = xᵢ ((A x)ᵢ - xᵀ A x)` on the simplex `S₃`. After Zeeman
(1980), Hofbauer and Sigmund (2003, Theorem 2) state that if `det A = 0`, all orbits in the interior
of `S₃` are closed orbits around `z`. This module proves that for `det A = 0` every solution on
`[0, ∞)` of the library's replicator equation starting in the interior of `S₃` is periodic.

## Main results

* `periodic_of_det_eq_zero`: for `aᵢ, bᵢ > 0` and `det A = 0`, every solution on `[0, ∞)` starting
  in the interior of `S₃` is periodic: there is `T > 0` with `x(t + T) = x(t)` for every `t ≥ 0`.

## Implementation notes

For `aᵢ, bᵢ > 0`, the gradient of the function `V = lyapunovFunction a b` of
`Domains.Biology.Ecology.RockPaperScissorsStability` at a point `y` with every `yᵢ > 0` is
`∂ᵢ V(y) = (1 / uᵢ) / ∑ⱼ yⱼ / uⱼ - T(n)ᵢ / yᵢ`, and Lagrange's identity gives
`(y - z) ⬝ᵥ ∇V(y) > 0` at every interior point `y ≠ z` of `S₃`, so `V` increases strictly along each
ray from `z`. For `det A = 0`, `V` is constant along interior solutions
(`hasDerivAt_lyapunovFunction`), so a solution starting at an interior point `x(0) ≠ z` stays on the
level set of `V` through `x(0)` in the interior of `S₃`, which is compact and avoids `z`. There the
replicator field `F` (`replicatorField A`) is tangent to the level set (`F(y) ⬝ᵥ ∇V(y) = 0`, from
`hasDerivAt_lyapunovFunction` along the solution through `y`) and nonzero (`z` is the only interior
rest point), while `y - z` is not tangent to it; so the cross product of `y - z` and `F(y)` in the
plane of `S₃` is nonzero there, and by compactness bounded away from `0`. Hence `x(t) - z` turns at
an angular speed bounded away from zero and comes back to the ray through `x(0) - z` at some time
`T > 0` (`MathlibExt.Analysis.ODE.exists_pos_mul_eq_of_le_abs_im_div`); as `V` is strictly monotone
along that ray, `x(T) = x(0)`, and uniqueness of solutions
(`Domains.Biology.Dynamics.Replicator.eq_of_initial`) gives `x(t + T) = x(t)` for every `t ≥ 0`. A
solution starting at `z` is constant, by the same uniqueness. Hofbauer and Sigmund (2003) state the
theorem without proof, citing Zeeman (1980), which was not read; this proof is derived here.

## References

* E. C. Zeeman, *Population dynamics from game theory*, in *Global Theory of Dynamical Systems*,
  Lecture Notes in Math. 819, Springer (1980).
* J. Hofbauer and K. Sigmund, *Evolutionary game dynamics*, Bull. Amer. Math. Soc. (N.S.) 40
  (2003), 479–519, doi:10.1090/S0273-0979-03-00988-1, §2.4 and Theorem 2.
-/

@[expose] public section

namespace Domains.Biology.Ecology.RockPaperScissors

open Matrix Set
open MathlibExt.Biology.Dynamics
open WantedExt.Biology.Ecology.BoundaryESSStabilityWanted (replicatorField replicatorField_apply)

variable {a b : Fin 3 → ℝ}

-- For all real `a`, `b` and `y`, the vector with coordinates `(1 / uᵢ) / ∑ⱼ yⱼ / uⱼ - T(n)ᵢ / yᵢ`;
-- for `aᵢ, bᵢ > 0` and every `yᵢ > 0` it is the gradient of `V = lyapunovFunction a b` at `y`
-- (`hasDerivAt_lyapunovFunction_comp`).
private noncomputable def lyapunovGradient (a b y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => (lyapunovWeight a b i)⁻¹ / (∑ j, y j / lyapunovWeight a b j) -
    lyapunovPoint a b (restWeight a b) i / y i

-- For `aᵢ, bᵢ > 0`, along a curve `γ` through the positive orthant at `s`, `V(γ)` has derivative
-- `γ'(s) ⬝ᵥ ∇V(γ(s))` at `s`.
private lemma hasDerivAt_lyapunovFunction_comp (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {γ : ℝ → Fin 3 → ℝ} {γ' : Fin 3 → ℝ} {s : ℝ}
    (hγ : ∀ i, HasDerivAt (fun r => γ r i) (γ' i) s) (hpos : ∀ i, 0 < γ s i) :
    HasDerivAt (fun r => lyapunovFunction a b (γ r)) (γ' ⬝ᵥ lyapunovGradient a b (γ s)) s := by
  have hu := lyapunovWeight_pos ha hb
  set u := lyapunovWeight a b with hu_def
  set w := lyapunovPoint a b (restWeight a b) with hw_def
  have hS : HasDerivAt (fun r => ∑ j, γ r j / u j) (∑ j, γ' j / u j) s :=
    HasDerivAt.fun_sum fun j _ => (hγ j).div_const (u j)
  have hSpos : 0 < ∑ j, γ s j / u j := sum_div_lyapunovWeight_pos ha hb hpos
  have hT : ∀ i, HasDerivAt (fun r => γ r i / u i / ∑ j, γ r j / u j)
      ((γ' i / u i * (∑ j, γ s j / u j) - γ s i / u i * ∑ j, γ' j / u j) /
        (∑ j, γ s j / u j) ^ 2) s :=
    fun i => ((hγ i).div_const (u i)).div hS hSpos.ne'
  have hTne : ∀ i, γ s i / u i / ∑ j, γ s j / u j ≠ 0 := fun i =>
    (div_pos (div_pos (hpos i) (hu i)) hSpos).ne'
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (((hT i).log (hTne i)).const_sub (Real.log (w i))).const_mul (w i)
  refine hsum.congr_deriv ?_
  have hw1 : ∑ i, w i = 1 := sum_lyapunovPoint_restWeight ha hb
  have hDi : ∀ i, w i * -(((γ' i / u i * (∑ j, γ s j / u j) - γ s i / u i * ∑ j, γ' j / u j) /
        (∑ j, γ s j / u j) ^ 2) / (γ s i / u i / ∑ j, γ s j / u j)) =
      γ' i * lyapunovGradient a b (γ s) i + w i * ((∑ j, γ' j / u j) / ∑ j, γ s j / u j) -
        γ' i / u i / ∑ j, γ s j / u j := by
    intro i
    have hγi := (hpos i).ne'
    have hui := (hu i).ne'
    simp only [lyapunovGradient, ← hu_def, ← hw_def]
    field_simp
    ring
  simp only [hDi, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul,
    dotProduct]
  rw [← Finset.sum_div]
  ring

-- For nonzero reals `yᵢ`, `uᵢ`, `S_y = ∑ yᵢ / uᵢ ≠ 0` and `S_z = ∑ zᵢ / uᵢ ≠ 0`:
-- `∑ᵢ (yᵢ - zᵢ) ((1 / uᵢ) / S_y - (zᵢ / uᵢ / S_z) / yᵢ) =
--   (∑_{i < j} (zᵢ yⱼ - zⱼ yᵢ)² / (uᵢ uⱼ yᵢ yⱼ)) / (S_z S_y)` (Lagrange's identity).
private lemma ray_identity {y₀ y₁ y₂ z₀ z₁ z₂ u₀ u₁ u₂ Sy Sz : ℝ} (hy₀ : y₀ ≠ 0) (hy₁ : y₁ ≠ 0)
    (hy₂ : y₂ ≠ 0) (hu₀ : u₀ ≠ 0) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hSy : Sy ≠ 0) (hSz : Sz ≠ 0)
    (hSy_def : Sy = y₀ / u₀ + y₁ / u₁ + y₂ / u₂) (hSz_def : Sz = z₀ / u₀ + z₁ / u₁ + z₂ / u₂) :
    (y₀ - z₀) * (u₀⁻¹ / Sy - z₀ / u₀ / Sz / y₀) + (y₁ - z₁) * (u₁⁻¹ / Sy - z₁ / u₁ / Sz / y₁) +
        (y₂ - z₂) * (u₂⁻¹ / Sy - z₂ / u₂ / Sz / y₂) =
      ((z₀ * y₁ - z₁ * y₀) ^ 2 / (u₀ * u₁ * y₀ * y₁) +
          (z₀ * y₂ - z₂ * y₀) ^ 2 / (u₀ * u₂ * y₀ * y₂) +
          (z₁ * y₂ - z₂ * y₁) ^ 2 / (u₁ * u₂ * y₁ * y₂)) / (Sz * Sy) := by
  field_simp
  rw [hSy_def, hSz_def]
  field_simp
  ring

-- For `aᵢ, bᵢ > 0`, at every interior point `y ≠ z` of `S₃`, where `z = n / ∑ⱼ nⱼ` is the interior
-- rest point, the derivative of `V` in the direction `y - z` is positive: `(y - z) ⬝ᵥ ∇V(y) > 0`.
private lemma sub_dotProduct_lyapunovGradient_pos (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {y : Fin 3 → ℝ} (hy : ∀ i, 0 < y i) (hy1 : ∑ i, y i = 1)
    (hne : y ≠ fun i => restWeight a b i / ∑ j, restWeight a b j) :
    0 < (y - fun i => restWeight a b i / ∑ j, restWeight a b j) ⬝ᵥ lyapunovGradient a b y := by
  set z : Fin 3 → ℝ := fun i => restWeight a b i / ∑ j, restWeight a b j with hz_def
  have hn := restWeight_pos ha hb
  have hs : 0 < ∑ j, restWeight a b j := Finset.sum_pos (fun j _ => hn j) Finset.univ_nonempty
  have hz : ∀ i, 0 < z i := fun i => div_pos (hn i) hs
  have hz1 : ∑ i, z i = 1 := by
    simp only [hz_def, ← Finset.sum_div, div_self hs.ne']
  have hu := lyapunovWeight_pos ha hb
  have hu₀ := hu 0
  have hu₁ := hu 1
  have hu₂ := hu 2
  have hy₀ := hy 0
  have hy₁ := hy 1
  have hy₂ := hy 2
  have hSy := sum_div_lyapunovWeight_pos ha hb hy
  have hSz := sum_div_lyapunovWeight_pos ha hb hz
  -- `T(n) = T(z)`.
  have hw : lyapunovPoint a b (restWeight a b) = lyapunovPoint a b z :=
    (lyapunovPoint_div _ hs.ne').symm
  simp only [Fin.sum_univ_three] at hy1 hz1 hSy hSz
  simp only [dotProduct, lyapunovGradient]
  rw [hw]
  simp only [lyapunovPoint, Fin.sum_univ_three, Pi.sub_apply]
  rw [ray_identity (hy 0).ne' (hy 1).ne' (hy 2).ne' (hu 0).ne' (hu 1).ne' (hu 2).ne' hSy.ne'
    hSz.ne' rfl rfl]
  refine div_pos ?_ (mul_pos hSz hSy)
  have h01 : 0 ≤ (z 0 * y 1 - z 1 * y 0) ^ 2 / (lyapunovWeight a b 0 * lyapunovWeight a b 1 *
      y 0 * y 1) := by positivity
  have h02 : 0 ≤ (z 0 * y 2 - z 2 * y 0) ^ 2 / (lyapunovWeight a b 0 * lyapunovWeight a b 2 *
      y 0 * y 2) := by positivity
  have h12 : 0 ≤ (z 1 * y 2 - z 2 * y 1) ^ 2 / (lyapunovWeight a b 1 * lyapunovWeight a b 2 *
      y 1 * y 2) := by positivity
  by_contra hle
  push Not at hle
  -- All three cross terms vanish, so `y` is proportional to `z`, hence equal to it.
  have hzero : ∀ {c d : ℝ}, 0 < d → c ^ 2 / d = 0 → c = 0 := fun hd h => by
    rw [div_eq_zero_iff] at h
    exact pow_eq_zero_iff two_ne_zero |>.1 (h.resolve_right hd.ne')
  have e01 := hzero (by positivity)
    (by linarith : (z 0 * y 1 - z 1 * y 0) ^ 2 / (lyapunovWeight a b 0 * lyapunovWeight a b 1 *
      y 0 * y 1) = 0)
  have e02 := hzero (by positivity)
    (by linarith : (z 0 * y 2 - z 2 * y 0) ^ 2 / (lyapunovWeight a b 0 * lyapunovWeight a b 2 *
      y 0 * y 2) = 0)
  have e12 := hzero (by positivity)
    (by linarith : (z 1 * y 2 - z 2 * y 1) ^ 2 / (lyapunovWeight a b 1 * lyapunovWeight a b 2 *
      y 1 * y 2) = 0)
  apply hne
  funext i
  fin_cases i
  · change y 0 = z 0
    linear_combination (-y 0) * hz1 + z 0 * hy1 - e01 - e02
  · change y 1 = z 1
    linear_combination (-y 1) * hz1 + z 1 * hy1 + e01 - e12
  · change y 2 = z 2
    linear_combination (-y 2) * hz1 + z 2 * hy1 + e02 + e12

-- For `aᵢ, bᵢ > 0` and `det A = 0`, the replicator field `F = replicatorField A`, with
-- `F(y)ᵢ = yᵢ ((A y)ᵢ - yᵀ A y)`, is tangent to the level sets of `V` at every interior point `y`
-- of `S₃`: `F(y) ⬝ᵥ ∇V(y) = 0`.
private lemma replicatorField_dotProduct_lyapunovGradient (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) (hdet : (rpsMatrix a b).det = 0) {y : Fin 3 → ℝ} (hy : ∀ i, 0 < y i)
    (hy1 : ∑ i, y i = 1) : replicatorField (rpsMatrix a b) y ⬝ᵥ lyapunovGradient a b y = 0 := by
  obtain ⟨x, hx0, hx⟩ :=
    Replicator.exists_isSolution_mulVec (rpsMatrix a b) ⟨fun i => (hy i).le, hy1⟩
  subst hx0
  have h1 := hasDerivAt_lyapunovFunction ha hb hx le_rfl hy
  have h2 := hasDerivAt_lyapunovFunction_comp ha hb (fun i => hx.hasDerivAt i 0 le_rfl) hy
  refine (h2.unique h1).trans ?_
  rw [hdet]
  ring

-- For `aᵢ, bᵢ > 0` and `det A = 0`, at every interior point `y ≠ z` of `S₃` the replicator field
-- `F = replicatorField A` is not parallel to `y - z`: the cross product of `(y₀ - z₀, y₁ - z₁)`
-- and `(F(y)₀, F(y)₁)` is nonzero.
private lemma cross_ne_zero (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hdet : (rpsMatrix a b).det = 0) {y : Fin 3 → ℝ} (hy : ∀ i, 0 < y i) (hy1 : ∑ i, y i = 1)
    (hne : y ≠ fun i => restWeight a b i / ∑ j, restWeight a b j) :
    (y 0 - restWeight a b 0 / ∑ j, restWeight a b j) * replicatorField (rpsMatrix a b) y 1 -
      (y 1 - restWeight a b 1 / ∑ j, restWeight a b j) * replicatorField (rpsMatrix a b) y 0 ≠
        0 := by
  have hn := restWeight_pos ha hb
  have hs : 0 < ∑ j, restWeight a b j := Finset.sum_pos (fun j _ => hn j) Finset.univ_nonempty
  have hz1 : ∑ i, restWeight a b i / ∑ j, restWeight a b j = 1 := by
    simp only [← Finset.sum_div, div_self hs.ne']
  have hG := replicatorField_dotProduct_lyapunovGradient ha hb hdet hy hy1
  have hGp := sub_dotProduct_lyapunovGradient_pos ha hb hy hy1 hne
  set N := ∑ j, restWeight a b j with hN_def
  set z : Fin 3 → ℝ := fun i => restWeight a b i / N with hz_def
  -- The field is tangent to `S₃`: `∑ F(y)ᵢ = 0`.
  have hF1 : ∑ i, replicatorField (rpsMatrix a b) y i = 0 := by
    simp only [replicatorField_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hy1,
      one_mul, dotProduct, sub_self]
  intro hC
  set v := replicatorField (rpsMatrix a b) y with hv_def
  set g := lyapunovGradient a b y
  simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply] at hG hGp
  simp only [Fin.sum_univ_three] at hF1 hy1 hz1
  -- With `p = y - z`: `(p ⬝ᵥ g) vᵢ = pᵢ (v ⬝ᵥ g) + (multiples of the cross product and the sums)`.
  have hv0 : ((y 0 - z 0) * g 0 + (y 1 - z 1) * g 1 + (y 2 - z 2) * g 2) * v 0 = 0 := by
    linear_combination (y 0 - z 0) * hG - (g 1 - g 2) * hC + g 2 * v 0 * hy1 -
      g 2 * v 0 * hz1 - g 2 * (y 0 - z 0) * hF1
  have hv1 : ((y 0 - z 0) * g 0 + (y 1 - z 1) * g 1 + (y 2 - z 2) * g 2) * v 1 = 0 := by
    linear_combination (y 1 - z 1) * hG + (g 0 - g 2) * hC + g 2 * v 1 * hy1 -
      g 2 * v 1 * hz1 - g 2 * (y 1 - z 1) * hF1
  have h0 := (mul_eq_zero.1 hv0).resolve_left hGp.ne'
  have h1 := (mul_eq_zero.1 hv1).resolve_left hGp.ne'
  have h2 : v 2 = 0 := by linarith
  -- So `y` is an interior rest point, hence `y = z`.
  apply hne
  refine eq_restWeight_div_of_isRestPoint ha hb ⟨hy, by simpa [Fin.sum_univ_three] using hy1⟩
    fun i => ?_
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

-- For `aᵢ, bᵢ > 0` and every real `c`, the interior points of `S₃` with `V ≤ c` stay away from the
-- boundary: some `δ > 0` bounds all their coordinates from below.
private lemma exists_pos_le_of_lyapunovFunction_le (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (c : ℝ) : ∃ δ > 0, ∀ y : Fin 3 → ℝ, (∀ i, 0 < y i) → ∑ i, y i = 1 →
      lyapunovFunction a b y ≤ c → ∀ i, δ ≤ y i := by
  have hu := lyapunovWeight_pos ha hb
  have hw := lyapunovPoint_restWeight_pos ha hb
  set w := lyapunovPoint a b (restWeight a b) with hw_def
  set E := ∑ j, w j * Real.log (w j) with hE_def
  set U := ∑ j, lyapunovWeight a b j with hU_def
  have hU : 0 < U := Finset.sum_pos (fun j _ => hu j) Finset.univ_nonempty
  set d : Fin 3 → ℝ := fun i => Real.exp ((E - c) / w i) * lyapunovWeight a b i / U with hd_def
  refine ⟨Finset.univ.inf' Finset.univ_nonempty d,
    (Finset.lt_inf'_iff _).2 fun i _ => by have := hu i; positivity,
    fun y hy hy1 hV i => (Finset.inf'_le _ (Finset.mem_univ i)).trans ?_⟩
  have hSpos := sum_div_lyapunovWeight_pos ha hb hy
  have hT : ∀ i, 0 < lyapunovPoint a b y i := fun i =>
    div_pos (div_pos (hy i) (lyapunovWeight_pos ha hb i)) hSpos
  have hT1 := sum_lyapunovPoint (a := a) (b := b) hSpos.ne'
  have hlog : ∀ j, Real.log (lyapunovPoint a b y j) ≤ 0 := fun j =>
    Real.log_nonpos (hT j).le
      (hT1 ▸ Finset.single_le_sum (fun k _ => (hT k).le) (Finset.mem_univ j))
  -- `V(y) = E - ∑ⱼ wⱼ log T(y)ⱼ` and every term `wⱼ log T(y)ⱼ` is `≤ 0`, so
  -- `log T(y)ᵢ ≥ (E - c) / wᵢ`.
  have hVeq : lyapunovFunction a b y = E - ∑ j, w j * Real.log (lyapunovPoint a b y j) := by
    simp only [lyapunovFunction, Replicator.relEntropy, mul_sub, Finset.sum_sub_distrib, ← hw_def,
      hE_def]
  have hsum_le : ∑ j, w j * Real.log (lyapunovPoint a b y j) ≤
      w i * Real.log (lyapunovPoint a b y i) := by
    have h0 := mul_nonpos_of_nonneg_of_nonpos (hw 0).le (hlog 0)
    have h1 := mul_nonpos_of_nonneg_of_nonpos (hw 1).le (hlog 1)
    have h2 := mul_nonpos_of_nonneg_of_nonpos (hw 2).le (hlog 2)
    rw [Fin.sum_univ_three]
    fin_cases i <;> simp <;> linarith
  have hTi : Real.exp ((E - c) / w i) ≤ lyapunovPoint a b y i := by
    rw [← Real.exp_log (hT i)]
    refine Real.exp_le_exp.2 ((div_le_iff₀ (hw i)).2 ?_)
    rw [hVeq] at hV
    linarith
  -- `∑ⱼ yⱼ / uⱼ ≥ ∑ⱼ yⱼ / U = 1 / U`, and `yᵢ = T(y)ᵢ uᵢ ∑ⱼ yⱼ / uⱼ`.
  have hS : 1 / U ≤ ∑ j, y j / lyapunovWeight a b j := by
    rw [← hy1, Finset.sum_div]
    exact Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_left (hy j).le (hu j)
      (Finset.single_le_sum (fun k _ => (hu k).le) (Finset.mem_univ j))
  have hyi : y i = lyapunovPoint a b y i * lyapunovWeight a b i *
      ∑ j, y j / lyapunovWeight a b j := by
    have := (hu i).ne'
    simp only [lyapunovPoint]
    field_simp
  rw [hyi, hd_def]
  calc Real.exp ((E - c) / w i) * lyapunovWeight a b i / U
      = Real.exp ((E - c) / w i) * lyapunovWeight a b i * (1 / U) := by ring
    _ ≤ lyapunovPoint a b y i * lyapunovWeight a b i * ∑ j, y j / lyapunovWeight a b j := by
      have := hu i
      have := hT i
      gcongr

-- For `aᵢ, bᵢ > 0`, `V` is strictly increasing along each ray from the interior rest point `z`
-- within the positive orthant: if `x₀ ≠ z` is an interior point of `S₃`, `r > 0` and
-- `z + r (x₀ - z)` is in the positive orthant with the same value of `V` as `x₀`, then `r = 1`.
private lemma eq_one_of_lyapunovFunction_eq (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {x₀ : Fin 3 → ℝ} (hx₀ : ∀ i, 0 < x₀ i) (hx₀1 : ∑ i, x₀ i = 1)
    (hne : x₀ ≠ fun i => restWeight a b i / ∑ j, restWeight a b j) {r : ℝ} (hr : 0 < r)
    (hpos : ∀ i, 0 < restWeight a b i / ∑ j, restWeight a b j +
      r * (x₀ i - restWeight a b i / ∑ j, restWeight a b j))
    (hV : lyapunovFunction a b (fun i => restWeight a b i / ∑ j, restWeight a b j +
      r * (x₀ i - restWeight a b i / ∑ j, restWeight a b j)) = lyapunovFunction a b x₀) :
    r = 1 := by
  have hn := restWeight_pos ha hb
  have hs : 0 < ∑ j, restWeight a b j := Finset.sum_pos (fun j _ => hn j) Finset.univ_nonempty
  have hz1 : ∑ i, restWeight a b i / ∑ j, restWeight a b j = 1 := by
    simp only [← Finset.sum_div, div_self hs.ne']
  set z : Fin 3 → ℝ := fun i => restWeight a b i / ∑ j, restWeight a b j with hz_def
  have hz : ∀ i, 0 < z i := fun i => div_pos (hn i) hs
  set γ : ℝ → Fin 3 → ℝ := fun s i => z i + s * (x₀ i - z i) with hγ_def
  set D : Set ℝ := {s | 0 < s ∧ ∀ i, 0 < γ s i} with hD_def
  have hDconv : Convex ℝ D := by
    intro s₁ hs₁ s₂ hs₂ c₁ c₂ hc₁ hc₂ hc
    have hγc : ∀ i, γ (c₁ • s₁ + c₂ • s₂) i = c₁ * γ s₁ i + c₂ * γ s₂ i := fun i => by
      simp only [hγ_def, smul_eq_mul]
      linear_combination (z i) * hc.symm
    refine ⟨?_, fun i => ?_⟩
    · rcases hc₁.eq_or_lt with h | h
      · rw [← h, zero_add] at hc
        simp only [← h, hc, zero_smul, one_smul, zero_add]
        exact hs₂.1
      · simp only [smul_eq_mul]
        nlinarith [hs₁.1, hs₂.1]
    · rw [hγc]
      rcases hc₁.eq_or_lt with h | h
      · rw [← h, zero_add] at hc
        rw [← h, hc, zero_mul, one_mul, zero_add]
        exact hs₂.2 i
      · nlinarith [hs₁.2 i, hs₂.2 i]
  have hγd : ∀ s i, HasDerivAt (fun r => γ r i) ((x₀ - z) i) s := fun s i => by
    have h := ((hasDerivAt_id s).mul_const (x₀ i - z i)).const_add (z i)
    simp only [id, one_mul] at h
    exact h
  -- On `D`, `V ∘ γ` has the positive derivative `(x₀ - z) ⬝ᵥ ∇V(γ s)`.
  have hderiv_pos : ∀ s ∈ D, 0 < (x₀ - z) ⬝ᵥ lyapunovGradient a b (γ s) := by
    intro s hsD
    have hγ1 : ∑ i, γ s i = 1 := by
      simp only [hγ_def, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hx₀1,
        hz1, sub_self, mul_zero, add_zero]
    have hγne : γ s ≠ z := fun h => by
      apply hne
      funext i
      have hi : z i + s * (x₀ i - z i) = z i := congrFun h i
      have : s * (x₀ i - z i) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left hsD.1.ne'
      linarith
    have hpos' := sub_dotProduct_lyapunovGradient_pos ha hb hsD.2 hγ1 hγne
    have hsub : γ s - z = s • (x₀ - z) := by
      funext i
      simp only [hγ_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsub, smul_dotProduct, smul_eq_mul] at hpos'
    exact pos_of_mul_pos_right hpos' hsD.1.le
  have hmono : StrictMonoOn (fun s => lyapunovFunction a b (γ s)) D := by
    refine strictMonoOn_of_hasDerivWithinAt_pos hDconv
      ((continuousOn_lyapunovFunction ha hb).comp (by fun_prop) fun s hs => hs.2)
      (fun s hs => (hasDerivAt_lyapunovFunction_comp ha hb (hγd s)
        (interior_subset hs).2).hasDerivWithinAt) fun s hs => hderiv_pos s (interior_subset hs)
  have h1D : (1 : ℝ) ∈ D := ⟨one_pos, fun i => by simp only [hγ_def, one_mul]; linarith [hx₀ i]⟩
  have hγ1 : γ 1 = x₀ := by
    funext i
    simp only [hγ_def]
    ring
  exact (hmono.injOn h1D ⟨hr, hpos⟩ (by simp only [hγ1]; exact hV.symm)).symm

/-- **Closed orbits when `det A = 0`.** Let `aᵢ > 0`, `bᵢ > 0` with `det A = 0`. Then every
solution on `[0, ∞)` with `x(0)` in the interior of `S₃` is periodic: there is `T > 0` with
`x(t + T) = x(t)` for every `t ≥ 0`.

Sources: Zeeman (1980); Hofbauer and Sigmund (2003), Theorem 2; the proof, by the function
`lyapunovFunction a b`, is derived here. -/
theorem periodic_of_det_eq_zero (a b : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) (hdet : (rpsMatrix a b).det = 0) (x : ℝ → Fin 3 → ℝ)
    (hx : Replicator.IsSolution (fun y => rpsMatrix a b *ᵥ y) x) (hx₀ : InInterior (x 0)) :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, 0 ≤ t → x (t + T) = x t := by
  have hn := restWeight_pos ha hb
  have hs : 0 < ∑ j, restWeight a b j := Finset.sum_pos (fun j _ => hn j) Finset.univ_nonempty
  have hz1 : ∑ i, restWeight a b i / ∑ j, restWeight a b j = 1 := by
    simp only [← Finset.sum_div, div_self hs.ne']
  have hVz := lyapunovFunction_restWeight_div ha hb
  set z : Fin 3 → ℝ := fun i => restWeight a b i / ∑ j, restWeight a b j with hz_def
  have hz : ∀ i, 0 < z i := fun i => div_pos (hn i) hs
  have hf := Replicator.continuous_mulVec_fitness (rpsMatrix a b)
  have hfd : ContDiff ℝ 1 fun y => rpsMatrix a b *ᵥ y :=
    Domains.Biology.Dynamics.Replicator.contDiff_mulVec_fitness _
  -- A return to the initial state gives a period, by uniqueness of solutions.
  have hperiod : ∀ T, 0 < T → x T = x 0 →
      ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, 0 ≤ t → x (t + T) = x t := by
    intro T hT hxT
    refine ⟨T, hT, fun t ht => ?_⟩
    have hy : Replicator.IsSolution (fun y => rpsMatrix a b *ᵥ y) fun t => x (t + T) :=
      ⟨fun i t ht => HasDerivAt.comp_add_const t T (hx.hasDerivAt i (t + T) (by linarith))⟩
    exact Domains.Biology.Dynamics.Replicator.eq_of_initial hfd hy hx (by simpa using hxT) ht
  by_cases hxz : x 0 = z
  · -- At the rest point the solution is constant.
    obtain ⟨z', ⟨hz'i, hz'r⟩, -⟩ := existsUnique_interiorRestPoint a b ha hb
    have hrest : Replicator.IsRestPoint (fun y => rpsMatrix a b *ᵥ y) z := by
      rw [eq_restWeight_div_of_isRestPoint ha hb hz'i hz'r] at hz'r
      exact hz'r
    exact hperiod 1 one_pos ((Domains.Biology.Dynamics.Replicator.eq_of_initial hfd hx
      (Replicator.isSolution_const hrest) hxz zero_le_one).trans hxz.symm)
  have hpos : ∀ t, 0 ≤ t → ∀ i, 0 < x t i := fun t ht i => hx.pos_of_pos hf (hx₀.1 i) ht
  have hsum : ∀ t, 0 ≤ t → ∑ i, x t i = 1 := fun t ht => hx.sum_eq_one hf hx₀.2 ht
  -- `V` is constant along the solution.
  have hVd : ∀ t, 0 ≤ t → HasDerivAt (fun s => lyapunovFunction a b (x s)) 0 t := fun t ht => by
    have h := hasDerivAt_lyapunovFunction ha hb hx ht (hpos t ht)
    rw [hdet, zero_div, zero_mul, zero_mul, neg_zero] at h
    exact h
  have hV : ∀ t, 0 ≤ t → lyapunovFunction a b (x t) = lyapunovFunction a b (x 0) := fun t ht =>
    constant_of_has_deriv_right_zero (fun s hs => (hVd s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hVd s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  set c := lyapunovFunction a b (x 0) with hc_def
  have hc : 0 < c := lyapunovFunction_pos ha hb hx₀.1 hx₀.2 hxz
  have hne : ∀ t, 0 ≤ t → x t ≠ z := fun t ht h => by
    have := hV t ht
    rw [h, hVz] at this
    linarith
  -- The points of the interior of `S₃` with `V = c` have every coordinate at least `δ`; they lie in
  -- the compact set `K` of points of `S₃` with every coordinate at least `δ` and `V = c`, which
  -- avoids `z`.
  obtain ⟨δ, hδ, hδy⟩ := exists_pos_le_of_lyapunovFunction_le ha hb c
  set K : Set (Fin 3 → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1} ∩
    ({y | ∀ i, δ ≤ y i} ∩ lyapunovFunction a b ⁻¹' {c}) with hK_def
  have hKc : IsCompact K := by
    refine (MathlibExt.Analysis.Convex.ConstrainedOptimization.isCompact_simplex 3).inter_right ?_
    refine ((continuousOn_lyapunovFunction ha hb).mono
      (show {y : Fin 3 → ℝ | ∀ i, δ ≤ y i} ⊆ {y | ∀ i, 0 < y i} from fun y hy i =>
        hδ.trans_le (hy i))).preimage_isClosed_of_isClosed ?_ isClosed_singleton
    rw [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have hxK : ∀ t, 0 ≤ t → x t ∈ K := fun t ht =>
    ⟨⟨fun i => (hpos t ht i).le, hsum t ht⟩, hδy (x t) (hpos t ht) (hsum t ht) (hV t ht).le,
      hV t ht⟩
  -- On `K`, the cross product `C` of `y - z` and the field `F(y)` is bounded away from `0`.
  have hFc : Continuous (replicatorField (rpsMatrix a b)) := continuous_pi fun i => by
    simp only [replicatorField_apply, Matrix.mulVec, dotProduct]
    fun_prop
  set C : (Fin 3 → ℝ) → ℝ := fun y =>
    (y 0 - z 0) * replicatorField (rpsMatrix a b) y 1 -
      (y 1 - z 1) * replicatorField (rpsMatrix a b) y 0 with hC_def
  have hCc : Continuous C := by
    simp only [hC_def]
    fun_prop
  obtain ⟨m, hm, hmK⟩ := hKc.exists_forall_le' (continuous_abs.comp hCc).continuousOn
    fun y hy => by
      refine abs_pos.2 (cross_ne_zero ha hb hdet (fun i => hδ.trans_le (hy.2.1 i)) hy.1.2
        fun h => ?_)
      have hyc : lyapunovFunction a b y = c := hy.2.2
      rw [h, hVz] at hyc
      linarith
  -- The offset `q(t) = (x₀(t) - z₀) + (x₁(t) - z₁) i` turns at angular speed at least `m / 2`.
  set q : ℝ → ℂ := fun t => ((x t 0 - z 0 : ℝ) : ℂ) + ((x t 1 - z 1 : ℝ) : ℂ) * Complex.I
    with hq_def
  set q' : ℝ → ℂ := fun t =>
    ((replicatorField (rpsMatrix a b) (x t) 0 : ℝ) : ℂ) +
      ((replicatorField (rpsMatrix a b) (x t) 1 : ℝ) : ℂ) * Complex.I with hq'_def
  have hqd : ∀ t, 0 ≤ t → HasDerivAt q (q' t) t := fun t ht =>
    (((hx.hasDerivAt 0 t ht).sub_const (z 0)).ofReal_comp).add
      ((((hx.hasDerivAt 1 t ht).sub_const (z 1)).ofReal_comp).mul_const Complex.I)
  have hxc : ContinuousOn x (Ici 0) := fun t ht =>
    (continuousAt_pi.2 fun i => (hx.hasDerivAt i t ht).continuousAt).continuousWithinAt
  have hq'c : ContinuousOn q' (Ici 0) := by
    have hFx := hFc.comp_continuousOn hxc
    have h0 := Complex.continuous_ofReal.comp_continuousOn
      ((continuous_apply 0).comp_continuousOn hFx)
    have h1 := Complex.continuous_ofReal.comp_continuousOn
      ((continuous_apply 1).comp_continuousOn hFx)
    exact h0.add (h1.mul continuousOn_const)
  have hq0 : ∀ t, 0 ≤ t → q t ≠ 0 := fun t ht hq => by
    have h0 : x t 0 - z 0 = 0 := by simpa [hq_def] using congrArg Complex.re hq
    have h1 : x t 1 - z 1 = 0 := by simpa [hq_def] using congrArg Complex.im hq
    have h2 := hsum t ht
    simp only [Fin.sum_univ_three] at h2 hz1
    apply hne t ht
    funext i
    fin_cases i
    · change x t 0 = z 0
      linarith
    · change x t 1 = z 1
      linarith
    · change x t 2 = z 2
      linarith
  have hspeed : ∀ t, 0 ≤ t → m / 2 ≤ |(q' t / q t).im| := by
    intro t ht
    have hN : Complex.normSq (q t) = (x t 0 - z 0) ^ 2 + (x t 1 - z 1) ^ 2 := by
      simp [hq_def, Complex.normSq_apply, sq]
    have hNpos : 0 < (x t 0 - z 0) ^ 2 + (x t 1 - z 1) ^ 2 :=
      hN ▸ Complex.normSq_pos.2 (hq0 t ht)
    have him : (q' t / q t).im = C (x t) / ((x t 0 - z 0) ^ 2 + (x t 1 - z 1) ^ 2) := by
      rw [Complex.div_im, hN]
      simp only [hq_def, hq'_def, hC_def, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      ring
    -- `|xᵢ(t) - zᵢ| ≤ 1`, so the squared norm is at most `2`.
    have hxle : ∀ i, x t i ≤ 1 := fun i => hsum t ht ▸
      Finset.single_le_sum (fun j _ => (hpos t ht j).le) (Finset.mem_univ i)
    have hzle : ∀ i, z i ≤ 1 := fun i => hz1 ▸
      Finset.single_le_sum (fun j _ => (hz j).le) (Finset.mem_univ i)
    have hN2 : (x t 0 - z 0) ^ 2 + (x t 1 - z 1) ^ 2 ≤ 2 := by
      nlinarith [hpos t ht 0, hpos t ht 1, hz 0, hz 1, hxle 0, hxle 1, hzle 0, hzle 1]
    have hCm : m ≤ |C (x t)| := hmK (x t) (hxK t ht)
    rw [him, abs_div, abs_of_pos hNpos, le_div_iff₀ hNpos]
    nlinarith
  obtain ⟨T, hT, -, r, hr, hqT⟩ := MathlibExt.Analysis.ODE.exists_pos_mul_eq_of_le_abs_im_div
    (fun t ht => (hqd t ht).hasDerivWithinAt) hq'c (half_pos hm) hspeed
  -- So `x(T) = z + r (x(0) - z)`, and `V(x(T)) = V(x(0))` forces `r = 1`.
  have hT0 : x T 0 - z 0 = r * (x 0 0 - z 0) := by
    simpa [hq_def] using congrArg Complex.re hqT
  have hT1 : x T 1 - z 1 = r * (x 0 1 - z 1) := by
    simpa [hq_def] using congrArg Complex.im hqT
  have hxT : x T = fun i => z i + r * (x 0 i - z i) := by
    have hsT := hsum T hT.le
    have hs0 := hsum 0 le_rfl
    simp only [Fin.sum_univ_three] at hsT hs0 hz1
    funext i
    fin_cases i
    · change x T 0 = z 0 + r * (x 0 0 - z 0)
      linarith
    · change x T 1 = z 1 + r * (x 0 1 - z 1)
      linarith
    · change x T 2 = z 2 + r * (x 0 2 - z 2)
      linear_combination hsT - r * hs0 + (r - 1) * hz1 - hT0 - hT1
  have hr1 : r = 1 := eq_one_of_lyapunovFunction_eq ha hb hx₀.1 hx₀.2 hxz hr
    (fun i => by simpa only [hxT] using hpos T hT.le i) (by rw [← hxT]; exact hV T hT.le)
  refine hperiod T hT ?_
  rw [hxT, hr1]
  funext i
  ring

end Domains.Biology.Ecology.RockPaperScissors
