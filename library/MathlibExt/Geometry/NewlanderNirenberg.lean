/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Newlander–Nirenberg theorem

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Geometry.NewlanderNirenberg` —
newlander_nirenberg (manifest `manifests/problems/newlander_nirenberg.toml`, rev 1, submitter Kim
Morrison, status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.Geometry.NewlanderNirenbergWanted` namespace.
Mathematical
statements are unchanged. Source: A. Newlander and L. Nirenberg,
`Complex analytic coordinates in almost complex manifolds`, Annals of Math, 65 (3) 1957, 391-404.

Promotion changes: proved `newlander_nirenberg` as a `theorem`, removed the `ProofWanted`
import, and moved the module into `MathlibExt.Geometry.NewlanderNirenberg`; the mathematical
statement and definitions are unchanged.
-/

module

public import Mathlib
import MathlibExt.Analysis.Complex.SeveralVariables.Analytic
import MathlibExt.LinearAlgebra.AlmostComplexStructure

/-!
# The Newlander–Nirenberg theorem

An almost complex structure on an open subset of `ℝ^{2n}` whose Nijenhuis tensor vanishes is
integrable: near every point there are smooth coordinates with values in `ℂⁿ` whose differential
is complex linear.

## Main definitions

* `MathlibExt.Geometry.NewlanderNirenbergWanted.Geometry.NewlanderNirenberg.E`: the model space
  `ℝ^{2n}`.
* `MathlibExt.Geometry.NewlanderNirenbergWanted.Geometry.NewlanderNirenberg.nijenhuis`: the
  Nijenhuis tensor of a field of endomorphisms.
* `MathlibExt.Geometry.NewlanderNirenbergWanted.Geometry.NewlanderNirenberg.IsAlmostComplexOn`:
  smooth almost complex structures on a set.
* `MathlibExt.Geometry.NewlanderNirenbergWanted.Geometry.NewlanderNirenberg.NijenhuisVanishesOn`:
  vanishing of the Nijenhuis tensor on a set.

## Main results

* `MathlibExt.Geometry.NewlanderNirenbergWanted.Geometry.NewlanderNirenberg.newlander_nirenberg`:
  the Newlander–Nirenberg theorem.

## Proof outline

Instead of solving for coordinates, we solve for the inverse of a chart: a map `z` from a cube
times a torus, with coordinates `ζ = s + iθ`, that satisfies `∂z/∂s_k + J(εz) ∂z/∂θ_k = 0` for
every `k` and is close to `exp ζ - exp ζ₀`.

* The unknown lies in a space of Fourier series in `θ` with continuous coefficients in `s` and
  summable weighted norms. This is a Banach algebra on which smooth functions act by composition,
  through Fourier inversion and a polynomial bound for exponentials of imaginary elements.
* For one Fourier mode, `∂/∂s_k + i ∂/∂θ_k` has an explicit solution operator that gains one
  angular derivative. Composing these operators with boundary operators turns the overdetermined
  system into a fixed point equation, which is solved by contraction for small `ε`.
* The fixed point satisfies the original system up to defects. A homotopy formula and the
  vanishing of the Nijenhuis tensor show that each defect is the image of itself under an operator
  of small norm, once the previous defects vanish, so all defects are zero.
* Prolonging the system by the angular derivatives gives charts of every finite class. Transition
  maps between charts are holomorphic, hence smooth, so a single chart is smooth.

Source: A. Newlander and L. Nirenberg, `Complex analytic coordinates in almost complex
manifolds`, Annals of Math, 65 (3) 1957, 391-404.
-/

namespace MathlibExt.Geometry.WienerCharts

open Set Filter Topology MeasureTheory
open scoped ContDiff

/-! ### Weighted Wiener spaces on the cube times the torus -/

section

/-- The unit cube. -/
private abbrev Kub (n : ℕ) := Fin n → unitInterval

/-- Continuous complex functions on the unit cube. -/
private abbrev CK (n : ℕ) := C(Kub n, ℂ)

/-- A symmetric submultiplicative weight on `ℤⁿ` with values at least one. -/
private structure Wt (n : ℕ) where
  /-- The values of the weight. -/
  val : (Fin n → ℤ) → ℝ
  one_le : ∀ m, 1 ≤ val m
  mul_le : ∀ p q, val (p + q) ≤ val p * val q
  neg : ∀ m, val (-m) = val m

variable {n : ℕ}

private theorem Wt.pos (w : Wt n) (m : Fin n → ℤ) : 0 < w.val m := by
  exact lt_of_lt_of_le one_pos (w.one_le m)

/-- The weighted Wiener space, stored as an `ℓ¹` family rescaled by the weight. -/
private def WA (_w : Wt n) : Type := lp (fun _ : Fin n → ℤ => CK n) 1

private noncomputable instance instWAGroup (w : Wt n) : NormedAddCommGroup (WA w) :=
  inferInstanceAs (NormedAddCommGroup (lp (fun _ : Fin n → ℤ => CK n) 1))

private noncomputable instance instWASpace (w : Wt n) : NormedSpace ℂ (WA w) :=
  inferInstanceAs (NormedSpace ℂ (lp (fun _ : Fin n → ℤ => CK n) 1))

private instance instWAComplete (w : Wt n) : CompleteSpace (WA w) :=
  inferInstanceAs (CompleteSpace (lp (fun _ : Fin n → ℤ => CK n) 1))

variable {w w₁ w₂ w₃ : Wt n}

/-- The stored family of an element. -/
private def raw (f : WA w) : (Fin n → ℤ) → CK n :=
  ((show lp (fun _ : Fin n → ℤ => CK n) 1 from f) : ∀ _, CK n)

/-- The coefficients of an element of the Wiener space. -/
private noncomputable def cf (f : WA w) (m : Fin n → ℤ) : CK n := ((w.val m : ℂ))⁻¹ • raw f m

private theorem cf_add (f g : WA w) (m : Fin n → ℤ) : cf (f + g) m = cf f m + cf g m := by
  exact smul_add ((w.val m : ℂ))⁻¹ (raw f m) (raw g m)

private theorem cf_smul (c : ℂ) (f : WA w) (m : Fin n → ℤ) : cf (c • f) m = c • cf f m := by
  exact smul_comm ((w.val m : ℂ))⁻¹ c (raw f m)

private theorem cf_zero (m : Fin n → ℤ) : cf (0 : WA w) m = 0 := by
  exact smul_zero (A := CK n) ((w.val m : ℂ))⁻¹

private theorem raw_eq (f : WA w) (m : Fin n → ℤ) : raw f m = (w.val m : ℂ) • cf f m := by
  have h : (w.val m : ℂ) ≠ 0 := by exact_mod_cast (w.pos m).ne'
  rw [cf, smul_smul, mul_inv_cancel₀ h, one_smul]

private theorem cf_ext {f g : WA w} (h : ∀ m, cf f m = cf g m) : f = g := by
  refine lp.ext (funext fun m => ?_)
  change raw f m = raw g m
  rw [raw_eq, raw_eq, h m]

private theorem norm_raw (f : WA w) (m : Fin n → ℤ) : ‖raw f m‖ = w.val m * ‖cf f m‖ := by
  rw [raw_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (w.pos m).le]

private theorem hasSum_norm (f : WA w) : HasSum (fun m => w.val m * ‖cf f m‖) ‖f‖ := by
  have h := lp.hasSum_norm (p := 1) (by simp) (show lp (fun _ : Fin n → ℤ => CK n) 1 from f)
  simp only [ENNReal.toReal_one, Real.rpow_one] at h
  refine h.congr_fun fun m => ?_
  exact (norm_raw f m).symm

private theorem norm_eq_tsum (f : WA w) : ‖f‖ = ∑' m, w.val m * ‖cf f m‖ := by
  exact (hasSum_norm f).tsum_eq.symm

private theorem weight_norm_cf_le (f : WA w) (m : Fin n → ℤ) : w.val m * ‖cf f m‖ ≤ ‖f‖ := by
  exact le_hasSum (hasSum_norm f) m fun j _ => mul_nonneg (w.pos j).le (norm_nonneg _)

private theorem summable_norm_cf (f : WA w) : Summable fun m => ‖cf f m‖ := by
  refine (hasSum_norm f).summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
  exact le_mul_of_one_le_left (norm_nonneg _) (w.one_le m)

private theorem tsum_norm_cf_le (f : WA w) : ∑' m, ‖cf f m‖ ≤ ‖f‖ := by
  rw [norm_eq_tsum]
  exact (summable_norm_cf f).tsum_le_tsum
    (fun m => le_mul_of_one_le_left (norm_nonneg _) (w.one_le m)) (hasSum_norm f).summable

/-- The element with prescribed coefficients. -/
private noncomputable def mk (a : (Fin n → ℤ) → CK n) (h : Summable fun m => w.val m * ‖a m‖) :
    WA w :=
  (⟨fun m => (w.val m : ℂ) • a m, by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_one, Real.rpow_one]
    refine h.congr fun m => ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (w.pos m).le]⟩ :
      lp (fun _ : Fin n → ℤ => CK n) 1)

private theorem cf_mk (a : (Fin n → ℤ) → CK n) (h : Summable fun m => w.val m * ‖a m‖)
    (m : Fin n → ℤ) : cf (mk a h) m = a m := by
  have h0 : (w.val m : ℂ) ≠ 0 := by exact_mod_cast (w.pos m).ne'
  change ((w.val m : ℂ))⁻¹ • ((w.val m : ℂ) • a m) = a m
  rw [smul_smul, inv_mul_cancel₀ h0, one_smul]

private theorem cf_mk' {a : (Fin n → ℤ) → CK n} (h : Summable fun m => w.val m * ‖a m‖)
    {f : WA w} (hf : f = mk a h) (m : Fin n → ℤ) : cf f m = a m := by
  rw [hf, cf_mk]

private theorem norm_le_of_dom {f : WA w} {C : ℝ} {b : (Fin n → ℤ) → ℝ} (hb : HasSum b C)
    (hab : ∀ m, w.val m * ‖cf f m‖ ≤ b m) : ‖f‖ ≤ C := by
  exact hasSum_le hab (hasSum_norm f) hb

/-- The diagonal operator given by a family of operators on the coefficients, as a linear map. -/
private noncomputable def diagL (w w₁ : Wt n) (A : (Fin n → ℤ) → CK n →L[ℂ] CK n) (C : ℝ)
    (h : ∀ m a, w₁.val m * ‖A m a‖ ≤ C * (w.val m * ‖a‖)) : WA w →ₗ[ℂ] WA w₁ where
  toFun f := mk (fun m => A m (cf f m)) (((hasSum_norm f).summable.mul_left C).of_nonneg_of_le
    (fun m => mul_nonneg (w₁.pos m).le (norm_nonneg _)) fun m => h m _)
  map_add' f g := cf_ext fun m => by simp only [cf_mk, cf_add, map_add]
  map_smul' c f := cf_ext fun m => by simp only [cf_mk, cf_smul, map_smul, RingHom.id_apply]

private theorem summable_diag {A : (Fin n → ℤ) → CK n →L[ℂ] CK n} {C : ℝ}
    (h : ∀ m a, w₁.val m * ‖A m a‖ ≤ C * (w.val m * ‖a‖)) (f : WA w) :
    Summable fun m => w₁.val m * ‖A m (cf f m)‖ := by
  exact ((hasSum_norm f).summable.mul_left C).of_nonneg_of_le
    (fun m => mul_nonneg (w₁.pos m).le (norm_nonneg _)) fun m => h m _

/-- The diagonal operator given by a family of operators on the coefficients. -/
private noncomputable def diag (w w₁ : Wt n) (A : (Fin n → ℤ) → CK n →L[ℂ] CK n) (C : ℝ)
    (h : ∀ m a, w₁.val m * ‖A m a‖ ≤ C * (w.val m * ‖a‖)) : WA w →L[ℂ] WA w₁ :=
  LinearMap.mkContinuous (diagL w w₁ A C h) C fun f =>
    norm_le_of_dom ((hasSum_norm f).mul_left C) fun m => by
      rw [cf_mk' (summable_diag h f) (f := diagL w w₁ A C h f) rfl m]
      exact h m _

private theorem cf_diag {A : (Fin n → ℤ) → CK n →L[ℂ] CK n} {C : ℝ}
    {h : ∀ m a, w₁.val m * ‖A m a‖ ≤ C * (w.val m * ‖a‖)} (f : WA w) (m : Fin n → ℤ) :
    cf (diag w w₁ A C h f) m = A m (cf f m) := by
  exact cf_mk' (summable_diag h f) rfl m

private theorem norm_diag_le {A : (Fin n → ℤ) → CK n →L[ℂ] CK n} {C : ℝ}
    {h : ∀ m a, w₁.val m * ‖A m a‖ ≤ C * (w.val m * ‖a‖)} (f : WA w) :
    ‖diag w w₁ A C h f‖ ≤ C * ‖f‖ := by
  refine norm_le_of_dom ((hasSum_norm f).mul_left C) fun m => ?_
  rw [cf_diag]
  exact h m _

section conv

variable {B : (Fin n → ℤ) → (Fin n → ℤ) → CK n →L[ℂ] CK n} {C : ℝ}

private theorem shd_term_le
    (h : ∀ p q a, w₂.val (p + q) * ‖B p q a‖ ≤ C * (w.val p * w₁.val q) * ‖a‖)
    (hC : 0 ≤ C) (p : Fin n → ℤ) (a : CK n) (g : WA w₁) (m : Fin n → ℤ) :
    w₂.val m * ‖B p (m - p) (a * cf g (m - p))‖ ≤
      C * (w.val p * ‖a‖) * (w₁.val (m - p) * ‖cf g (m - p)‖) := by
  have h1 := h p (m - p) (a * cf g (m - p))
  rw [add_sub_cancel] at h1
  refine h1.trans ?_
  have h2 : ‖a * cf g (m - p)‖ ≤ ‖a‖ * ‖cf g (m - p)‖ := norm_mul_le _ _
  have h3 : 0 ≤ C * (w.val p * w₁.val (m - p)) :=
    mul_nonneg hC (mul_nonneg (w.pos p).le (w₁.pos _).le)
  calc _ ≤ C * (w.val p * w₁.val (m - p)) * (‖a‖ * ‖cf g (m - p)‖) := by gcongr
    _ = _ := by ring

private theorem hasSum_shd_bound (w : Wt n) (C : ℝ) (p : Fin n → ℤ) (a : CK n) (g : WA w₁) :
    HasSum (fun m => C * (w.val p * ‖a‖) * (w₁.val (m - p) * ‖cf g (m - p)‖))
      (C * (w.val p * ‖a‖) * ‖g‖) := by
  exact ((Equiv.subRight p).hasSum_iff.mpr (hasSum_norm g)).mul_left _

private theorem summable_shdL
    (h : ∀ p q a, w₂.val (p + q) * ‖B p q a‖ ≤ C * (w.val p * w₁.val q) * ‖a‖)
    (hC : 0 ≤ C) (p : Fin n → ℤ) (a : CK n) (g : WA w₁) :
    Summable fun m => w₂.val m * ‖B p (m - p) (a * cf g (m - p))‖ := by
  exact (hasSum_shd_bound w C p a g).summable.of_nonneg_of_le
    (fun m => mul_nonneg (w₂.pos m).le (norm_nonneg _)) (shd_term_le h hC p a g)

/-- One term of the generalised convolution, as a linear map. -/
private noncomputable def shdL (w w₁ w₂ : Wt n) (B : (Fin n → ℤ) → (Fin n → ℤ) → CK n →L[ℂ] CK n)
    (C : ℝ) (h : ∀ p q a, w₂.val (p + q) * ‖B p q a‖ ≤ C * (w.val p * w₁.val q) * ‖a‖)
    (hC : 0 ≤ C) (p : Fin n → ℤ) (a : CK n) : WA w₁ →ₗ[ℂ] WA w₂ where
  toFun g := mk (fun m => B p (m - p) (a * cf g (m - p)))
    ((hasSum_shd_bound w C p a g).summable.of_nonneg_of_le
      (fun m => mul_nonneg (w₂.pos m).le (norm_nonneg _)) (shd_term_le h hC p a g))
  map_add' f g := cf_ext fun m => by simp only [cf_mk, cf_add, mul_add, map_add]
  map_smul' c f := cf_ext fun m => by
    simp only [cf_mk, cf_smul, mul_smul_comm, map_smul, RingHom.id_apply]

/-- One term of the generalised convolution. -/
private noncomputable def shd (w w₁ w₂ : Wt n) (B : (Fin n → ℤ) → (Fin n → ℤ) → CK n →L[ℂ] CK n)
    (C : ℝ) (h : ∀ p q a, w₂.val (p + q) * ‖B p q a‖ ≤ C * (w.val p * w₁.val q) * ‖a‖)
    (hC : 0 ≤ C) (p : Fin n → ℤ) (a : CK n) : WA w₁ →L[ℂ] WA w₂ :=
  LinearMap.mkContinuous (shdL w w₁ w₂ B C h hC p a) (C * (w.val p * ‖a‖)) fun g =>
    norm_le_of_dom (hasSum_shd_bound w C p a g) fun m => by
      rw [cf_mk' (summable_shdL h hC p a g) (f := shdL w w₁ w₂ B C h hC p a g) rfl m]
      exact shd_term_le h hC p a g m

variable {h : ∀ p q a, w₂.val (p + q) * ‖B p q a‖ ≤ C * (w.val p * w₁.val q) * ‖a‖}
  {hC : 0 ≤ C}

private theorem cf_shd (p : Fin n → ℤ) (a : CK n) (g : WA w₁) (m : Fin n → ℤ) :
    cf (shd w w₁ w₂ B C h hC p a g) m = B p (m - p) (a * cf g (m - p)) := by
  exact cf_mk' (summable_shdL h hC p a g) rfl m

private theorem norm_shd_le (p : Fin n → ℤ) (a : CK n) (g : WA w₁) :
    ‖shd w w₁ w₂ B C h hC p a g‖ ≤ C * (w.val p * ‖a‖) * ‖g‖ := by
  refine norm_le_of_dom (hasSum_shd_bound w C p a g) fun m => ?_
  rw [cf_shd]
  exact shd_term_le h hC p a g m

private theorem summable_shd (f : WA w) (g : WA w₁) :
    Summable fun p => ‖shd w w₁ w₂ B C h hC p (cf f p) g‖ := by
  refine (((hasSum_norm f).summable.mul_left C).mul_right ‖g‖).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun p => ?_
  exact norm_shd_le p _ g

/-- The generalised convolution of two elements, a bounded bilinear map. -/
private noncomputable def bil (w w₁ w₂ : Wt n) (B : (Fin n → ℤ) → (Fin n → ℤ) → CK n →L[ℂ] CK n)
    (C : ℝ)
    (h : ∀ p q a, w₂.val (p + q) * ‖B p q a‖ ≤ C * (w.val p * w₁.val q) * ‖a‖) (hC : 0 ≤ C) :
    WA w →L[ℂ] WA w₁ →L[ℂ] WA w₂ :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℂ
    (fun f g => ∑' p, shd w w₁ w₂ B C h hC p (cf f p) g)
    (fun f f' g => by
      rw [← ((summable_shd f g).of_norm).tsum_add (summable_shd f' g).of_norm]
      refine tsum_congr fun p => cf_ext fun m => ?_
      simp only [cf_shd, cf_add, add_mul, map_add])
    (fun c f g => by
      rw [← tsum_const_smul'']
      refine tsum_congr fun p => cf_ext fun m => ?_
      simp only [cf_shd, cf_smul, smul_mul_assoc, map_smul])
    (fun f g g' => by
      rw [← ((summable_shd f g).of_norm).tsum_add (summable_shd f g').of_norm]
      simp only [map_add])
    (fun c f g => by
      rw [← tsum_const_smul'']
      simp only [map_smul])) C
    (fun f g => by
      simp only [LinearMap.mk₂_apply]
      have h1 : HasSum (fun p => C * (w.val p * ‖cf f p‖) * ‖g‖) (C * ‖f‖ * ‖g‖) :=
        ((hasSum_norm f).mul_left C).mul_right ‖g‖
      refine tsum_of_norm_bounded h1 fun p => ?_
      exact norm_shd_le p _ g)

private theorem bil_apply (f : WA w) (g : WA w₁) :
    bil w w₁ w₂ B C h hC f g = ∑' p, shd w w₁ w₂ B C h hC p (cf f p) g := by
  rfl

private theorem norm_bil_le (f : WA w) (g : WA w₁) :
    ‖bil w w₁ w₂ B C h hC f g‖ ≤ C * ‖f‖ * ‖g‖ := by
  rw [bil_apply]
  have h1 : HasSum (fun p => C * (w.val p * ‖cf f p‖) * ‖g‖) (C * ‖f‖ * ‖g‖) :=
    ((hasSum_norm f).mul_left C).mul_right ‖g‖
  refine tsum_of_norm_bounded h1 fun p => ?_
  exact norm_shd_le p _ g

private theorem map_bil {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (Λ : WA w₂ →L[ℂ] F)
    (f : WA w) (g : WA w₁) :
    Λ (bil w w₁ w₂ B C h hC f g) = ∑' p, Λ (shd w w₁ w₂ B C h hC p (cf f p) g) := by
  rw [bil_apply]
  exact Λ.map_tsum (summable_shd f g).of_norm

end conv

/-- The character `θ ↦ exp (i m · θ)`. -/
private noncomputable def chr (m : Fin n → ℤ) (θ : Fin n → ℝ) : ℂ :=
  Complex.exp (Complex.I * ∑ j, (m j : ℂ) * (θ j : ℂ))

private theorem norm_chr (m : Fin n → ℤ) (θ : Fin n → ℝ) : ‖chr m θ‖ = 1 := by
  have h : Complex.I * ∑ j, (m j : ℂ) * (θ j : ℂ) =
      ((∑ j, (m j : ℝ) * θ j : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [chr, h, Complex.norm_exp_ofReal_mul_I]

private theorem chr_add (p q : Fin n → ℤ) (θ : Fin n → ℝ) : chr (p + q) θ = chr p θ * chr q θ := by
  rw [chr, chr, chr, ← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, mul_add]

private theorem chr_neg (p : Fin n → ℤ) (θ : Fin n → ℝ) :
    chr (-p) θ = (starRingEnd ℂ) (chr p θ) := by
  rw [chr, chr, ← Complex.exp_conj]
  congr 1
  simp only [Pi.neg_apply, map_mul, map_sum, Complex.conj_I, Complex.conj_ofReal, map_intCast,
    Int.cast_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]

private theorem norm_cf_apply_le (f : WA w) (m : Fin n → ℤ) (s : Kub n) :
    ‖cf f m s‖ ≤ ‖cf f m‖ := by
  exact (cf f m).norm_coe_le_norm s

private theorem summable_ev (f : WA w) (s : Kub n) (θ : Fin n → ℝ) :
    Summable fun m => ‖cf f m s * chr m θ‖ := by
  refine (summable_norm_cf f).of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
  rw [norm_mul, norm_chr, mul_one]
  exact norm_cf_apply_le f m s

/-- Evaluation of an element as a function on the cube times the torus. -/
private noncomputable def ev (s : Kub n) (θ : Fin n → ℝ) : WA w →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∑' m, cf f m s * chr m θ
      map_add' := fun f g => by
        rw [← (summable_ev f s θ).of_norm.tsum_add (summable_ev g s θ).of_norm]
        simp only [cf_add, ContinuousMap.add_apply, add_mul]
      map_smul' := fun c f => by
        simp only [cf_smul, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left,
          RingHom.id_apply] } 1 fun f => by
    rw [one_mul]
    change ‖∑' m, cf f m s * chr m θ‖ ≤ ‖f‖
    refine le_trans (tsum_of_norm_bounded (summable_norm_cf f).hasSum fun m => ?_)
      (tsum_norm_cf_le f)
    rw [norm_mul, norm_chr, mul_one]
    exact norm_cf_apply_le f m s

private theorem ev_apply (f : WA w) (s : Kub n) (θ : Fin n → ℝ) :
    ev s θ f = ∑' m, cf f m s * chr m θ := by
  rfl

private theorem norm_ev_le (f : WA w) (s : Kub n) (θ : Fin n → ℝ) : ‖ev s θ f‖ ≤ ‖f‖ := by
  rw [ev_apply]
  refine le_trans (tsum_of_norm_bounded (summable_norm_cf f).hasSum fun m => ?_)
    (tsum_norm_cf_le f)
  rw [norm_mul, norm_chr, mul_one]
  exact norm_cf_apply_le f m s

/-- The normalised Haar measure of the torus. -/
private noncomputable abbrev haarT (n : ℕ) : Measure (UnitAddTorus (Fin n)) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

private theorem integral_mFourier (k : Fin n → ℤ) :
    ∫ t, UnitAddTorus.mFourier k t ∂haarT n = if k = 0 then 1 else 0 := by
  have h := orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin n)) 0 k
  simp only [UnitAddTorus.mFourierLp, ContinuousMap.inner_toLp,
    UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, map_one, mul_one] at h
  refine Eq.trans h ?_
  simp only [eq_comm]

private theorem mFourier_coe (m : Fin n → ℤ) (θ : Fin n → ℝ) :
    UnitAddTorus.mFourier m (fun i => ((θ i : ℝ) : UnitAddCircle)) =
      chr m (fun i => 2 * Real.pi * θ i) := by
  change ∏ i, fourier (m i) ((θ i : ℝ) : UnitAddCircle) = _
  simp only [fourier_coe_apply]
  rw [← Complex.exp_sum, chr, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

/-- A coefficient is bounded by the supremum of the function. -/
private theorem norm_cf_le_of_ev_le {f : WA w} {C : ℝ} (hC : ∀ s θ, ‖ev s θ f‖ ≤ C)
    (m : Fin n → ℤ) :
    ‖cf f m‖ ≤ C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
  refine (ContinuousMap.norm_le _ hC0).mpr fun s => ?_
  have hsum : Summable fun k => ‖cf f k s‖ :=
    (summable_norm_cf f).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => norm_cf_apply_le f k s
  have key : ∑' k, ∫ t, UnitAddTorus.mFourier (-m) t *
      (cf f k s * UnitAddTorus.mFourier k t) ∂haarT n = cf f m s := by
    have h1 : ∀ k, ∫ t, UnitAddTorus.mFourier (-m) t *
        (cf f k s * UnitAddTorus.mFourier k t) ∂haarT n =
          if k = m then cf f m s else 0 := fun k => by
      have h2 : ∀ t : UnitAddTorus (Fin n), UnitAddTorus.mFourier (-m) t *
          (cf f k s * UnitAddTorus.mFourier k t) =
          cf f k s * UnitAddTorus.mFourier (-m + k) t := fun t => by
        rw [UnitAddTorus.mFourier_add]
        ring
      simp only [h2]
      rw [integral_const_mul, integral_mFourier]
      by_cases hk : k = m
      · subst hk
        simp
      · have : -m + k ≠ 0 := fun h => hk (by rw [neg_add_eq_zero] at h; exact h.symm)
        rw [ite_eq_right this, ite_eq_right hk, mul_zero]
    simp only [h1]
    exact tsum_ite_eq m _
  have hn : ∀ k (t : UnitAddTorus (Fin n)), ‖UnitAddTorus.mFourier k t‖ ≤ 1 := fun k t =>
    (ContinuousMap.norm_coe_le_norm _ t).trans UnitAddTorus.mFourier_norm.le
  have hb : ∀ k (t : UnitAddTorus (Fin n)), ‖UnitAddTorus.mFourier (-m) t *
      (cf f k s * UnitAddTorus.mFourier k t)‖ ≤ ‖cf f k s‖ := fun k t => by
    rw [norm_mul, norm_mul]
    have h1 := hn (-m) t
    have h2 := hn k t
    calc _ ≤ 1 * (‖cf f k s‖ * 1) := by gcongr
      _ = _ := by ring
  have hint : ∀ k, Integrable (fun t : UnitAddTorus (Fin n) => UnitAddTorus.mFourier (-m) t *
      (cf f k s * UnitAddTorus.mFourier k t)) (haarT n) := fun k => by
    refine Integrable.mono' (integrable_const ‖cf f k s‖) ?_ (ae_of_all _ (hb k))
    exact Continuous.aestronglyMeasurable (by fun_prop)
  rw [← key, integral_tsum_of_summable_integral_norm hint]
  · refine (norm_integral_le_of_norm_le_const (C := C) (ae_of_all _ fun t => ?_)).trans ?_
    · obtain ⟨θ, rfl⟩ : ∃ θ : Fin n → ℝ, (fun i => ((θ i : ℝ) : UnitAddCircle)) = t := by
        choose θ hθ using fun i => QuotientAddGroup.mk_surjective (t i)
        exact ⟨θ, funext hθ⟩
      rw [tsum_mul_left, norm_mul]
      have h1 : ∑' k, cf f k s * UnitAddTorus.mFourier k (fun i => ((θ i : ℝ) : UnitAddCircle)) =
          ev s (fun i => 2 * Real.pi * θ i) f := by
        rw [ev_apply]
        exact tsum_congr fun k => by rw [mFourier_coe]
      rw [h1]
      calc _ ≤ 1 * C := mul_le_mul (hn _ _) (hC _ _) (norm_nonneg _) zero_le_one
        _ = C := one_mul C
    · rw [probReal_univ, mul_one]
  · refine hsum.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) fun k => ?_
    calc _ ≤ ∫ _ : UnitAddTorus (Fin n), ‖cf f k s‖ ∂haarT n :=
          integral_mono (hint k).norm (integrable_const _) (hb k)
      _ = _ := by rw [integral_const, probReal_univ, one_smul]

private theorem ev_ext {f g : WA w} (h : ∀ s θ, ev s θ f = ev s θ g) : f = g := by
  refine cf_ext fun m => ?_
  have h1 : ‖cf (f - g) m‖ ≤ 0 := norm_cf_le_of_ev_le (fun s θ => by simp [h s θ]) m
  have h2 : cf (f - g) m = 0 := norm_le_zero_iff.mp h1
  have h3 : cf f m = cf (f - g) m + cf g m := by rw [← cf_add, sub_add_cancel]
  rw [h3, h2, zero_add]

end

/-! ### The algebra structure, exponentials, conjugation and polynomial weights -/

section

variable {n : ℕ} {w w₁ w₂ : Wt n}

/-- Pointwise multiplication on the Wiener space, as a bounded bilinear map. -/
private noncomputable def mulB (w : Wt n) : WA w →L[ℂ] WA w →L[ℂ] WA w :=
  bil w w w (fun _ _ => ContinuousLinearMap.id ℂ _) 1 (fun p q a => by
    simpa using mul_le_mul_of_nonneg_right (w.mul_le p q) (norm_nonneg a)) zero_le_one

private theorem ev_mulB (f g : WA w) (s : Kub n) (θ : Fin n → ℝ) :
    ev s θ (mulB w f g) = ev s θ f * ev s θ g := by
  rw [mulB, map_bil, ev_apply f, ← tsum_mul_right]
  refine tsum_congr fun p => ?_
  rw [ev_apply, ev_apply g, ← tsum_mul_left]
  refine Eq.trans (tsum_congr fun m => ?_)
    ((Equiv.subRight p).tsum_eq fun m => cf f p s * chr p θ * (cf g m s * chr m θ))
  rw [cf_shd]
  have h : chr m θ = chr p θ * chr (m - p) θ := by rw [← chr_add, add_sub_cancel]
  simp only [ContinuousLinearMap.id_apply, ContinuousMap.mul_apply, Equiv.subRight_apply, h]
  ring

private noncomputable instance instWAMul (w : Wt n) : Mul (WA w) := ⟨fun f g => mulB w f g⟩

private theorem summable_one (w : Wt n) :
    Summable fun m => w.val m * ‖(if m = 0 then (1 : CK n) else 0)‖ := by
  refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
  rw [ite_eq_right (by simpa using hm), norm_zero, mul_zero]

private noncomputable instance instWAOne (w : Wt n) : One (WA w) :=
  ⟨mk (fun m => if m = 0 then 1 else 0) (summable_one w)⟩

private theorem ev_mul (f g : WA w) (s : Kub n) (θ : Fin n → ℝ) :
    ev s θ (f * g) = ev s θ f * ev s θ g := by
  exact ev_mulB f g s θ

private theorem chr_zero (θ : Fin n → ℝ) : chr (0 : Fin n → ℤ) θ = 1 := by
  simp [chr]

private theorem ev_one (s : Kub n) (θ : Fin n → ℝ) : ev s θ (1 : WA w) = 1 := by
  rw [ev_apply, tsum_eq_single 0]
  · rw [show (1 : WA w) = mk (fun m => if m = 0 then 1 else 0) (summable_one w) from rfl, cf_mk,
      ite_eq_left rfl, chr_zero]
    simp
  · intro m hm
    rw [show (1 : WA w) = mk (fun m => if m = 0 then 1 else 0) (summable_one w) from rfl, cf_mk,
      ite_eq_right hm]
    simp

private noncomputable instance instWARing (w : Wt n) : NormedCommRing (WA w) :=
  { instWAGroup w, instWAMul w, instWAOne w with
    left_distrib := fun f g h => ev_ext fun s θ => by simp only [ev_mul, map_add, mul_add]
    right_distrib := fun f g h => ev_ext fun s θ => by simp only [ev_mul, map_add, add_mul]
    zero_mul := fun f => ev_ext fun s θ => by simp only [ev_mul, map_zero, zero_mul]
    mul_zero := fun f => ev_ext fun s θ => by simp only [ev_mul, map_zero, mul_zero]
    mul_assoc := fun f g h => ev_ext fun s θ => by simp only [ev_mul, mul_assoc]
    one_mul := fun f => ev_ext fun s θ => by simp only [ev_mul, ev_one, one_mul]
    mul_one := fun f => ev_ext fun s θ => by simp only [ev_mul, ev_one, mul_one]
    mul_comm := fun f g => ev_ext fun s θ => by simp only [ev_mul, mul_comm]
    norm_mul_le := fun f g => by
      have h := norm_bil_le (C := 1) (B := fun _ _ => ContinuousLinearMap.id ℂ (CK n))
        (h := fun p q a => by
          simpa using mul_le_mul_of_nonneg_right (w.mul_le p q) (norm_nonneg a))
        (hC := zero_le_one) f g
      rw [one_mul] at h
      exact h }

private noncomputable instance instWAAlg (w : Wt n) : NormedAlgebra ℂ (WA w) :=
  { Algebra.ofModule (R := ℂ) (A := WA w)
      (fun c f g => ev_ext fun s θ => by simp only [ev_mul, map_smul, smul_eq_mul, mul_assoc])
      (fun c f g => ev_ext fun s θ => by
        simp only [ev_mul, map_smul, smul_eq_mul]; ring) with
    norm_smul_le := fun c f => norm_smul_le c f }

/-- Evaluation as a ring homomorphism. -/
private noncomputable def evR (s : Kub n) (θ : Fin n → ℝ) : WA w →+* ℂ where
  toFun := ev s θ
  map_one' := ev_one s θ
  map_mul' f g := ev_mul f g s θ
  map_zero' := map_zero _
  map_add' := map_add _

private theorem ev_exp (f : WA w) (s : Kub n) (θ : Fin n → ℝ) :
    ev s θ (NormedSpace.exp f) = Complex.exp (ev s θ f) := by
  let instLocalAuto1 : NormedAlgebra ℚ (WA w) := NormedAlgebra.restrictScalars ℚ ℂ (WA w)
  have h := NormedSpace.map_exp (evR (w := w) s θ) (ev (w := w) s θ).continuous f
  rw [Complex.exp_eq_exp_ℂ]
  exact h

private theorem norm_starK (a : CK n) : ‖star a‖ = ‖a‖ := by
  simp only [ContinuousMap.norm_eq_iSup_norm, ContinuousMap.star_apply, norm_star]

private theorem hasSum_cj (f : WA w) : HasSum (fun m => w.val m * ‖star (cf f (-m))‖) ‖f‖ := by
  refine ((Equiv.neg _).hasSum_iff.mpr (hasSum_norm f)).congr_fun fun m => ?_
  simp only [Function.comp_apply, Equiv.neg_apply, w.neg, norm_starK]

/-- Pointwise complex conjugation. -/
private noncomputable def cj (w : Wt n) : WA w →L[ℝ] WA w :=
  LinearMap.mkContinuous
    { toFun := fun f => mk (fun m => star (cf f (-m))) (hasSum_cj f).summable
      map_add' := fun f g => cf_ext fun m => by simp only [cf_mk, cf_add, star_add]
      map_smul' := fun c f => cf_ext fun m => by
        have h (g : WA w) : c • g = (c : ℂ) • g := rfl
        simp only [cf_mk, h, cf_smul, RingHom.id_apply]
        ext s
        simp } 1 fun f => by
    rw [one_mul]
    refine norm_le_of_dom (hasSum_cj f) fun m => ?_
    exact (congrArg (fun a => w.val m * ‖a‖) (cf_mk _ (hasSum_cj f).summable m)).le

private theorem cf_cj (f : WA w) (m : Fin n → ℤ) : cf (cj w f) m = star (cf f (-m)) := by
  exact cf_mk _ (hasSum_cj f).summable m

private theorem ev_cj (f : WA w) (s : Kub n) (θ : Fin n → ℝ) :
    ev s θ (cj w f) = (starRingEnd ℂ) (ev s θ f) := by
  rw [ev_apply, ev_apply, ← Complex.conjCLE_apply, Complex.conjCLE.map_tsum]
  refine Eq.trans ((Equiv.neg _).tsum_eq fun m => cf (cj w f) m s * chr m θ).symm
    (tsum_congr fun m => ?_)
  rw [Equiv.neg_apply, cf_cj, neg_neg, chr_neg]
  simp

/-- The product weight with the given exponents. -/
private noncomputable def we (e : Fin n → ℕ) : Wt n where
  val m := ∏ i, (1 + |(m i : ℝ)|) ^ e i
  one_le m := Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
    (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun i _ =>
      one_le_pow₀ (by linarith [abs_nonneg (m i : ℝ)])
  mul_le p q := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h := abs_add_le (p i : ℝ) (q i)
    have h1 := mul_nonneg (abs_nonneg (p i : ℝ)) (abs_nonneg (q i : ℝ))
    push_cast [Pi.add_apply]
    nlinarith
  neg m := by simp

/-- Raise one exponent. -/
private abbrev up (e : Fin n → ℕ) (j : Fin n) : Fin n → ℕ := e + Pi.single j 1

private theorem we_up (e : Fin n → ℕ) (j : Fin n) (m : Fin n → ℤ) :
    (we (up e j)).val m = (1 + |(m j : ℝ)|) * (we e).val m := by
  change ∏ i, (1 + |(m i : ℝ)|) ^ (e i + (Pi.single j 1 : Fin n → ℕ) i) =
    _ * ∏ i, (1 + |(m i : ℝ)|) ^ e i
  simp only [pow_add]
  rw [Finset.prod_mul_distrib, mul_comm, Finset.prod_eq_single j]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

private theorem we_mono {e e' : Fin n → ℕ} (h : e ≤ e') (m : Fin n → ℤ) :
    (we e).val m ≤ (we e').val m := by
  change ∏ i, (1 + |(m i : ℝ)|) ^ e i ≤ ∏ i, (1 + |(m i : ℝ)|) ^ e' i
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
  exact pow_le_pow_right₀ (by linarith [abs_nonneg (m i : ℝ)]) (h i)

/-- The inclusion of a space with larger exponents. -/
private noncomputable def inc {e e' : Fin n → ℕ} (h : e ≤ e') : WA (we e') →L[ℂ] WA (we e) :=
  diag _ _ (fun _ => ContinuousLinearMap.id ℂ _) 1 fun m a => by
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (we_mono h m) (norm_nonneg _)

private theorem cf_inc {e e' : Fin n → ℕ} (h : e ≤ e') (f : WA (we e')) (m : Fin n → ℤ) :
    cf (inc h f) m = cf f m := by
  exact cf_diag f m

private theorem ev_inc {e e' : Fin n → ℕ} (h : e ≤ e') (f : WA (we e')) (s : Kub n)
    (θ : Fin n → ℝ) :
    ev s θ (inc h f) = ev s θ f := by
  simp only [ev_apply, cf_inc]

/-- The derivative in one angular variable. -/
private noncomputable def dt (e : Fin n → ℕ) (j : Fin n) : WA (we (up e j)) →L[ℂ] WA (we e) :=
  diag _ _ (fun m => (Complex.I * (m j : ℂ)) • ContinuousLinearMap.id ℂ _) 1 fun m a => by
    rw [one_mul, we_up, smul_apply, norm_smul, ContinuousLinearMap.id_apply,
      norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    have h := ((we e).pos m).le
    have h2 := mul_nonneg h (norm_nonneg a)
    nlinarith

private theorem cf_dt {e : Fin n → ℕ} {j : Fin n} (f : WA (we (up e j))) (m : Fin n → ℤ) :
    cf (dt e j f) m = (Complex.I * (m j : ℂ)) • cf f m := by
  exact cf_diag f m

/-- The norm with one exponent raised splits into two norms. -/
private theorem norm_up {e : Fin n → ℕ} {j : Fin n} (f : WA (we (up e j))) :
    ‖f‖ = ‖inc (fun _ => Nat.le_add_right _ _) f‖ + ‖dt e j f‖ := by
  refine (hasSum_norm f).unique ?_
  refine ((hasSum_norm _).add (hasSum_norm _)).congr_fun fun m => ?_
  rw [cf_inc, cf_dt, we_up, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
  ring

private theorem hasDerivAt_chr (m : Fin n → ℤ) (θ : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    HasDerivAt (fun t => chr m (Function.update θ j t))
      (Complex.I * (m j : ℂ) * chr m (Function.update θ j t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => ∑ i, (m i : ℂ) * ((Function.update θ j t i : ℝ) : ℂ))
      (∑ i, (m i : ℂ) * (if i = j then 1 else 0)) t := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul _ ?_
    by_cases hi : i = j
    · subst hi
      simpa using (hasDerivAt_id t).ofReal_comp
    · simpa [hi] using hasDerivAt_const t ((θ i : ℝ) : ℂ)
  have h2 := (h1.const_mul Complex.I).cexp
  refine h2.congr_deriv ?_
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [chr]
  ring

private theorem hasDerivAt_ev {e : Fin n → ℕ} {j : Fin n} (f : WA (we (up e j))) (s : Kub n)
    (θ : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun t => ev s (Function.update θ j t) f)
      (ev s (Function.update θ j t) (dt e j f)) t := by
  simp only [ev_apply, cf_dt]
  refine hasDerivAt_tsum (summable_norm_cf (dt e j f))
    (g := fun m t => cf f m s * chr m (Function.update θ j t))
    (g' := fun m t => ((Complex.I * (m j : ℂ)) • cf f m) s * chr m (Function.update θ j t))
    (fun m t => ?_) (fun m t => ?_) (y₀ := t) ?_ t
  · refine ((hasDerivAt_chr m θ j t).const_mul (cf f m s)).congr_deriv ?_
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    ring
  · rw [norm_mul, norm_chr, mul_one, ← cf_dt]
    exact norm_cf_apply_le _ _ _
  · exact (summable_ev f s _).of_norm

end

/-! ### The solution operator and the boundary operator of one Fourier mode -/

section

variable {n : ℕ}

/-- Replace one coordinate of a point of the cube, after clipping to the unit interval. -/
private noncomputable def pj (s : Kub n) (j : Fin n) (t : ℝ) : Kub n :=
  Function.update s j (projIcc 0 1 zero_le_one t)

private theorem continuous_pj (j : Fin n) : Continuous fun p : Kub n × ℝ => pj p.1 j p.2 := by
  exact continuous_fst.update j (continuous_projIcc.comp continuous_snd)

private theorem pj_self (s : Kub n) (j : Fin n) : pj s j (s j) = s := by
  rw [pj, projIcc_val, Function.update_eq_self]

private theorem pj_same {s : Kub n} {j : Fin n} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((pj s j t j : unitInterval) : ℝ) = t := by
  rw [pj, Function.update_self, projIcc_of_mem _ ht]

private theorem pj_ne {s : Kub n} {j k : Fin n} (h : k ≠ j) (t : ℝ) : pj s j t k = s k := by
  rw [pj, Function.update_of_ne h]

private theorem pj_pj (s : Kub n) (j : Fin n) (t u : ℝ) : pj (pj s j t) j u = pj s j u := by
  rw [pj, pj, pj, Function.update_idem]

private theorem pj_comm {j k : Fin n} (h : k ≠ j) (s : Kub n) (t u : ℝ) :
    pj (pj s j t) k u = pj (pj s k u) j t := by
  rw [pj, pj, pj, pj, Function.update_comm h.symm]

/-- The end of the unit interval from which a mode is integrated. -/
private noncomputable def en (μ : ℤ) : ℝ := if μ ≤ 0 then 0 else 1

private theorem en_mem (μ : ℤ) : en μ ∈ Icc (0 : ℝ) 1 := by
  rw [en]
  split_ifs <;> simp

private theorem mul_sub_en_nonpos (μ : ℤ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (μ : ℝ) *
    (t - en μ) ≤ 0 := by
  rw [en]
  split_ifs with h
  · have h1 : (μ : ℝ) ≤ 0 := by exact_mod_cast h
    exact mul_nonpos_of_nonpos_of_nonneg h1 (by linarith [ht.1])
  · have h1 : (0 : ℝ) ≤ μ := by exact_mod_cast (not_le.mp h).le
    exact mul_nonpos_of_nonneg_of_nonpos h1 (by linarith [ht.2])

/-- The exponential factor of a mode. -/
private noncomputable def ex (μ : ℤ) (t : ℝ) : ℂ := ((Real.exp (μ * t) : ℝ) : ℂ)

private theorem continuous_ex (μ : ℤ) : Continuous (ex μ) := by
  exact Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))

private theorem norm_ex (μ : ℤ) (t : ℝ) : ‖ex μ t‖ = Real.exp (μ * t) := by
  rw [ex, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

private theorem ex_zero_right (μ : ℤ) : ex μ 0 = 1 := by
  simp [ex]

private theorem ex_zero_left (t : ℝ) : ex 0 t = 1 := by
  simp [ex]

private theorem ex_add (μ : ℤ) (t u : ℝ) : ex μ (t + u) = ex μ t * ex μ u := by
  rw [ex, ex, ex, mul_add, Real.exp_add, Complex.ofReal_mul]

private theorem hasDerivAt_ex (μ : ℤ) (t : ℝ) : HasDerivAt (ex μ) (μ * ex μ t) t := by
  have h : HasDerivAt (fun t : ℝ => Real.exp (μ * t)) (Real.exp (μ * t) * (μ * 1)) t :=
    ((hasDerivAt_id t).const_mul (μ : ℝ)).exp
  refine h.ofReal_comp.congr_deriv ?_
  rw [ex]
  push_cast
  ring

/-- The weight integral that controls the solution operator. -/
private theorem norm_mode_integral_le (μ : ℤ) {t M : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {f : ℝ → ℂ}
    (hf : ∀ σ, ‖f σ‖ ≤ M) :
    (1 + |(μ : ℝ)|) * ‖∫ σ in en μ..t, ex μ (t - σ) * f σ‖ ≤ 2 * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hf 0)
  have h0 : (0 : ℝ) ≤ 1 + |(μ : ℝ)| := by positivity
  have hc : Continuous fun σ : ℝ => Real.exp (μ * (t - σ)) := by fun_prop
  have hd (σ : ℝ) : HasDerivAt (fun σ : ℝ => Real.exp (μ * (t - σ)))
      (-(μ * Real.exp (μ * (t - σ)))) σ := by
    refine (((hasDerivAt_id σ).const_sub t).const_mul (μ : ℝ)).exp.congr_deriv ?_
    simp only [id_eq]
    ring
  rw [← Real.norm_of_nonneg h0, ← Complex.norm_real, ← norm_mul,
    ← intervalIntegral.integral_const_mul]
  have key (a b : ℝ) (hab : a ≤ b) (H : ℝ → ℝ) (hH : ∀ σ, HasDerivAt H
      (1 + |(μ : ℝ)| * Real.exp (μ * (t - σ))) σ) (hle : ∀ σ ∈ Ioc a b, μ * (t - σ) ≤ 0)
      (hH2 : H b - H a ≤ 2) :
      ‖∫ σ in a..b, ((1 + |(μ : ℝ)| : ℝ) : ℂ) * (ex μ (t - σ) * f σ)‖ ≤ 2 * M := by
    have hint : IntervalIntegrable (fun σ => M * (1 + |(μ : ℝ)| * Real.exp (μ * (t - σ))))
        volume a b :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    refine (intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ fun σ hσ => ?_)
      hint).trans ?_
    · rw [norm_mul, norm_mul, norm_ex, Complex.norm_real, Real.norm_of_nonneg h0]
      have h1 : Real.exp (μ * (t - σ)) ≤ 1 := Real.exp_le_one_iff.mpr (hle σ hσ)
      have h2 := (Real.exp_pos (μ * (t - σ))).le
      calc _ ≤ (1 + |(μ : ℝ)|) * (Real.exp (μ * (t - σ)) * M) := by gcongr; exact hf σ
        _ = M * (Real.exp (μ * (t - σ)) + |(μ : ℝ)| * Real.exp (μ * (t - σ))) := by ring
        _ ≤ _ := by gcongr
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun σ _ => hH σ) (Continuous.intervalIntegrable (by fun_prop) _ _), mul_comm]
      exact mul_le_mul_of_nonneg_right hH2 hM
  by_cases h : μ ≤ 0
  · have h1 : (μ : ℝ) ≤ 0 := by exact_mod_cast h
    rw [en, ite_eq_left h]
    refine key 0 t ht.1 (fun σ => σ + Real.exp (μ * (t - σ))) (fun σ => ?_) (fun σ hσ => ?_) ?_
    · refine ((hasDerivAt_id σ).add (hd σ)).congr_deriv ?_
      rw [abs_of_nonpos h1]
      ring
    · exact mul_nonpos_of_nonpos_of_nonneg h1 (by linarith [hσ.2])
    · have := Real.exp_pos (μ * (t - 0))
      simp only [sub_self, mul_zero, Real.exp_zero]
      linarith [ht.2]
  · have h1 : (0 : ℝ) ≤ μ := by exact_mod_cast (not_le.mp h).le
    rw [en, ite_eq_right h, intervalIntegral.integral_symm, norm_neg]
    refine key t 1 ht.2 (fun σ => σ - Real.exp (μ * (t - σ))) (fun σ => ?_) (fun σ hσ => ?_) ?_
    · refine ((hasDerivAt_id σ).sub (hd σ)).congr_deriv ?_
      rw [abs_of_nonneg h1]
      ring
    · exact mul_nonpos_of_nonneg_of_nonpos h1 (by linarith [hσ.1])
    · have := Real.exp_pos (μ * (t - 1))
      simp only [sub_self, mul_zero, Real.exp_zero]
      linarith [ht.1]

private theorem continuous_line (a : CK n) (s : Kub n) (j : Fin n) : Continuous fun t => a
    (pj s j t) := by
  exact a.continuous.comp ((continuous_pj j).comp (continuous_const.prodMk continuous_id))

private theorem continuous_mode (a : CK n) (s : Kub n) (j : Fin n) (μ : ℤ) (t : ℝ) :
    Continuous fun σ => ex μ (t - σ) * a (pj s j σ) := by
  exact ((continuous_ex μ).comp (continuous_const.sub continuous_id)).mul (continuous_line a s j)

/-- The solution operator of one mode, as a continuous function. -/
private noncomputable def TKf (j : Fin n) (μ : ℤ) (a : CK n) : CK n where
  toFun s := 2 * ∫ σ in en μ..(s j : ℝ), ex μ ((s j : ℝ) - σ) * a (pj s j σ)
  continuous_toFun := by
    refine continuous_const.mul ?_
    have hs : Continuous fun s : Kub n => (s j : ℝ) :=
      continuous_subtype_val.comp (continuous_apply j)
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (s : Kub n) (σ : ℝ) => ex μ ((s j : ℝ) - σ) * a (pj s j σ)) ?_ hs
    exact ((continuous_ex μ).comp ((hs.comp continuous_fst).sub continuous_snd)).mul
      (a.continuous.comp (continuous_pj j))

private theorem norm_TKf_le (j : Fin n) (μ : ℤ) (a : CK n) :
    (1 + |(μ : ℝ)|) * ‖TKf j μ a‖ ≤ 4 * ‖a‖ := by
  have h0 : (0 : ℝ) < 1 + |(μ : ℝ)| := by positivity
  rw [mul_comm, ← le_div_iff₀ h0]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun s => ?_
  rw [le_div_iff₀ h0, mul_comm]
  change _ * ‖2 * ∫ σ in en μ..(s j : ℝ), ex μ ((s j : ℝ) - σ) * a (pj s j σ)‖ ≤ _
  have h := norm_mode_integral_le μ (t := (s j : ℝ)) (s j).2 (f := fun σ => a (pj s j σ))
    (M := ‖a‖) fun σ => a.norm_coe_le_norm _
  rw [norm_mul, Complex.norm_ofNat]
  linarith

/-- The solution operator of one mode. -/
private noncomputable def TK (j : Fin n) (μ : ℤ) : CK n →L[ℂ] CK n :=
  LinearMap.mkContinuous
    { toFun := TKf j μ
      map_add' := fun a b => by
        ext s
        change 2 * ∫ σ in _..(s j : ℝ), _ * (a _ + b _) =
          2 * (∫ σ in _..(s j : ℝ), _) + 2 * ∫ σ in _..(s j : ℝ), _
        simp only [mul_add]
        rw [intervalIntegral.integral_add ((continuous_mode a s j μ _).intervalIntegrable _ _)
          ((continuous_mode b s j μ _).intervalIntegrable _ _), mul_add]
      map_smul' := fun c a => by
        ext s
        change 2 * ∫ σ in _..(s j : ℝ), _ * (c * a _) = c * (2 * ∫ σ in _..(s j : ℝ), _)
        simp only [mul_left_comm _ c]
        rw [intervalIntegral.integral_const_mul]
        ring } 4 fun a => by
    refine le_trans ?_ (norm_TKf_le j μ a)
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [abs_nonneg (μ : ℝ)])

private theorem TK_apply (j : Fin n) (μ : ℤ) (a : CK n) (s : Kub n) :
    TK j μ a s = 2 * ∫ σ in en μ..(s j : ℝ), ex μ ((s j : ℝ) - σ) * a (pj s j σ) := by
  rfl

private theorem norm_TK_le (j : Fin n) (μ : ℤ) (a : CK n) :
    (1 + |(μ : ℝ)|) * ‖TK j μ a‖ ≤ 4 * ‖a‖ := by
  exact norm_TKf_le j μ a

/-- The boundary operator of one mode. -/
private noncomputable def SK (j : Fin n) (μ : ℤ) : CK n →L[ℂ] CK n :=
  LinearMap.mkContinuous
    { toFun := fun a =>
        { toFun := fun s => ex μ ((s j : ℝ) - en μ) * a (pj s j (en μ))
          continuous_toFun := by
            have hs : Continuous fun s : Kub n => (s j : ℝ) :=
              continuous_subtype_val.comp (continuous_apply j)
            exact ((continuous_ex μ).comp (hs.sub continuous_const)).mul (a.continuous.comp
              ((continuous_pj j).comp (continuous_id.prodMk continuous_const))) }
      map_add' := fun a b => by
        ext s
        exact mul_add _ _ _
      map_smul' := fun c a => by
        ext s
        exact mul_left_comm _ _ _ } 1 fun a => by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun s => ?_
    change ‖ex μ ((s j : ℝ) - en μ) * a (pj s j (en μ))‖ ≤ _
    rw [norm_mul, norm_ex]
    exact mul_le_mul (Real.exp_le_one_iff.mpr (mul_sub_en_nonpos μ (s j).2))
      (a.norm_coe_le_norm _) (norm_nonneg _) zero_le_one

private theorem SK_apply (j : Fin n) (μ : ℤ) (a : CK n) (s : Kub n) :
    SK j μ a s = ex μ ((s j : ℝ) - en μ) * a (pj s j (en μ)) := by
  rfl

private theorem norm_SK_le (j : Fin n) (μ : ℤ) (a : CK n) : ‖SK j μ a‖ ≤ ‖a‖ := by
  simpa using (SK j μ).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) a

end

/-! ### Derivative relations for the operators of one mode -/

section

variable {n : ℕ}

/-- `v` is the derivative of `a` in the variable `j`. -/
private def DK (j : Fin n) (a v : CK n) : Prop :=
  ∀ s, ∀ t ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun t => a (pj s j t)) (v (pj s j t)) (Icc 0 1) t

private theorem integral_of_deriv {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (g t) (Icc 0 1) t) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) : ∫ t in a..b, g t = f b - f a := by
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right hf.continuousOn (fun t ht => ?_)
    (hg.intervalIntegrable _ _)
  have h1 : t ∈ Ioo (0 : ℝ) 1 := ⟨(le_min ha.1 hb.1).trans_lt ht.1,
    ht.2.trans_le (max_le ha.2 hb.2)⟩
  exact ((h t (Ioo_subset_Icc_self h1)).hasDerivAt (Icc_mem_nhds h1.1 h1.2)).hasDerivWithinAt

/-- The homotopy formula for one mode. -/
private theorem TK_deriv {j : Fin n} {a v : CK n} (h : DK j a v) (μ : ℤ) :
    TK j μ ((1 / 2 : ℂ) • (v - (μ : ℂ) • a)) = a - SK j μ a := by
  ext s
  rw [TK_apply, ContinuousMap.sub_apply, SK_apply]
  have h1 (σ : ℝ) : ex μ ((s j : ℝ) - σ) * ((1 / 2 : ℂ) • (v - (μ : ℂ) • a)) (pj s j σ) =
      (1 / 2 : ℂ) * (-(μ * ex μ ((s j : ℝ) - σ)) * a (pj s j σ) +
        ex μ ((s j : ℝ) - σ) * v (pj s j σ)) := by
    simp only [ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul]
    ring
  simp only [h1]
  have hx : Continuous fun σ : ℝ => ex μ ((s j : ℝ) - σ) :=
    (continuous_ex μ).comp (continuous_const.sub continuous_id)
  have hg : Continuous fun σ : ℝ => -((μ : ℂ) * ex μ ((s j : ℝ) - σ)) * a (pj s j σ) +
      ex μ ((s j : ℝ) - σ) * v (pj s j σ) :=
    ((continuous_const.mul hx).neg.mul (continuous_line a s j)).add
      (hx.mul (continuous_line v s j))
  have hI := integral_of_deriv (f := fun σ => ex μ ((s j : ℝ) - σ) * a (pj s j σ))
    (continuous_mode a s j μ _) hg (fun t ht => ?_) (en_mem μ) (s j).2
  · rw [intervalIntegral.integral_const_mul, hI, sub_self, ex_zero_right, pj_self]
    ring
  · refine HasDerivWithinAt.mul (HasDerivAt.hasDerivWithinAt ?_) (h s t ht)
    refine ((hasDerivAt_ex μ ((s j : ℝ) - t)).scomp t
      ((hasDerivAt_id t).const_sub _)).congr_deriv ?_
    simp

/-- The integral form of a derivative relation. -/
private theorem DK_iff {j : Fin n} {a v : CK n} : DK j a v ↔ a = SK j 0 a +
    (1 / 2 : ℂ) • TK j 0 v := by
  constructor
  · intro h
    have h1 := TK_deriv h 0
    have h0 : ((0 : ℤ) : ℂ) • a = 0 := by
      ext s
      simp
    rw [h0, sub_zero, map_smul] at h1
    rw [h1]
    abel
  · intro h s t ht
    have h1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        a (pj s j t) = a (pj s j 0) + ∫ σ in (0 : ℝ)..t, v (pj s j σ) := by
      have h2 := congrArg (fun c : CK n => c (pj s j t)) h
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, SK_apply, TK_apply,
        ex_zero_left, one_mul, pj_pj, pj_same ht, smul_eq_mul] at h2
      rw [h2, show en 0 = 0 by simp [en]]
      ring
    have h3 := (intervalIntegral.integral_hasDerivAt_right
      ((continuous_line v s j).intervalIntegrable 0 t)
      ((continuous_line v s j).stronglyMeasurableAtFilter _ _)
      (continuous_line v s j).continuousAt).const_add (a (pj s j 0))
    exact h3.hasDerivWithinAt.congr h1 (h1 t ht)

private theorem DK_TK (j : Fin n) (μ : ℤ) (a : CK n) :
    DK j (TK j μ a) ((2 : ℂ) • a + (μ : ℂ) • TK j μ a) := by
  intro s t ht
  have hx : Continuous fun σ : ℝ => ex μ (-σ) * a (pj s j σ) :=
    ((continuous_ex μ).comp continuous_neg).mul (continuous_line a s j)
  have h1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : TK j μ a (pj s j t) =
      2 * (ex μ t * ∫ σ in en μ..t, ex μ (-σ) * a (pj s j σ)) := by
    rw [TK_apply, pj_same ht]
    simp only [pj_pj, sub_eq_add_neg, ex_add, mul_assoc]
    rw [intervalIntegral.integral_const_mul]
  have h3 := ((hasDerivAt_ex μ t).mul (intervalIntegral.integral_hasDerivAt_right
      (hx.intervalIntegrable (en μ) t) (hx.stronglyMeasurableAtFilter _ _)
        hx.continuousAt)).const_mul (2 : ℂ)
  refine (h3.hasDerivWithinAt.congr h1 (h1 t ht)).congr_deriv ?_
  have h4 : ex μ t * ex μ (-t) = 1 := by rw [← ex_add, add_neg_cancel, ex_zero_right]
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, h1 t ht]
  linear_combination (2 * a (pj s j t)) * h4

private theorem DK_SK (j : Fin n) (μ : ℤ) (a : CK n) : DK j (SK j μ a) ((μ : ℂ) • SK j μ a) := by
  intro s t ht
  have h1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : SK j μ a (pj s j t) =
      ex μ (t - en μ) * a (pj s j (en μ)) := by
    rw [SK_apply, pj_same ht, pj_pj]
  have h3 := ((hasDerivAt_ex μ (t - en μ)).scomp t ((hasDerivAt_id t).sub_const _)).mul_const
    (a (pj s j (en μ)))
  refine (h3.hasDerivWithinAt.congr h1 (h1 t ht)).congr_deriv ?_
  simp only [ContinuousMap.smul_apply, smul_eq_mul, h1 t ht]
  simp
  ring

private theorem SK_SK_self (j : Fin n) (μ : ℤ) (a : CK n) : SK j μ (SK j μ a) = SK j μ a := by
  ext s
  rw [SK_apply, SK_apply, pj_pj, pj_same (en_mem μ), sub_self, ex_zero_right, one_mul, SK_apply]

private theorem SK_TK_self (j : Fin n) (μ : ℤ) (a : CK n) : SK j μ (TK j μ a) = 0 := by
  ext s
  rw [SK_apply, TK_apply, pj_same (en_mem μ), intervalIntegral.integral_same]
  simp

private theorem SK_SK_comm {j k : Fin n} (h : k ≠ j) (μ ν : ℤ) (a : CK n) :
    SK k ν (SK j μ a) = SK j μ (SK k ν a) := by
  ext s
  simp only [SK_apply, pj_ne h, pj_ne h.symm, pj_comm h]
  ring

private theorem SK_TK_comm {j k : Fin n} (h : k ≠ j) (μ ν : ℤ) (a : CK n) :
    SK k ν (TK j μ a) = TK j μ (SK k ν a) := by
  ext s
  simp only [SK_apply, TK_apply, pj_ne h, pj_ne h.symm, pj_comm h.symm]
  rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
  simp only [mul_left_comm]

private theorem TK_TK_comm {j k : Fin n} (h : k ≠ j) (μ ν : ℤ) (a : CK n) :
    TK k ν (TK j μ a) = TK j μ (TK k ν a) := by
  ext s
  simp only [TK_apply, pj_ne h, pj_ne h.symm, ← intervalIntegral.integral_const_mul]
  rw [intervalIntegral_intervalIntegral_swap]
  · simp only [pj_comm h.symm, mul_left_comm]
  · refine (ContinuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
      (Continuous.continuousOn ?_)).mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
    have h1 : Continuous fun p : ℝ × ℝ => a (pj (pj s k p.1) j p.2) :=
      a.continuous.comp ((continuous_pj j).comp (((continuous_pj k).comp
        (continuous_const.prodMk continuous_fst)).prodMk continuous_snd))
    exact continuous_const.mul (((continuous_ex ν).comp (continuous_const.sub continuous_fst)).mul
      (continuous_const.mul (((continuous_ex μ).comp
        (continuous_const.sub continuous_snd)).mul h1)))

/-- A derivative in another variable passes through the solution operator. -/
private theorem DK_TK_of_ne {j k : Fin n} (h : k ≠ j) (μ : ℤ) {a v : CK n} (ha : DK k a v) :
    DK k (TK j μ a) (TK j μ v) := by
  rw [DK_iff] at ha ⊢
  rw [SK_TK_comm h, TK_TK_comm h, ← map_smul, ← map_add, ← ha]

/-- A derivative in another variable passes through the boundary operator. -/
private theorem DK_SK_of_ne {j k : Fin n} (h : k ≠ j) (μ : ℤ) {a v : CK n} (ha : DK k a v) :
    DK k (SK j μ a) (SK j μ v) := by
  rw [DK_iff] at ha ⊢
  rw [SK_SK_comm h, ← SK_TK_comm h.symm, ← map_smul, ← map_add, ← ha]

end

/-! ### Polynomial growth of exponentials of imaginary elements -/

section

variable {n : ℕ} {w : Wt n}

private theorem inc_mul {e e' : Fin n → ℕ} (h : e ≤ e') (f g : WA (we e')) :
    inc h (f * g) = inc h f * inc h g := by
  exact ev_ext fun s θ => by simp only [ev_inc, ev_mul]

private theorem inc_exp {e e' : Fin n → ℕ} (h : e ≤ e') (f : WA (we e')) :
    inc h (NormedSpace.exp f) = NormedSpace.exp (inc h f) := by
  exact ev_ext fun s θ => by simp only [ev_inc, ev_exp]

/-- Raising an exponent gives a larger exponent function. -/
private theorem le_up (e : Fin n → ℕ) (j : Fin n) : e ≤ up e j := by
  exact fun _ => Nat.le_add_right _ _

private theorem dt_unique {e : Fin n → ℕ} {j : Fin n} {f : WA (we (up e j))} {g : WA (we e)}
    (h : ∀ s θ, HasDerivAt (fun t => ev s (Function.update θ j t) f) (ev s θ g) (θ j)) :
    dt e j f = g := by
  refine ev_ext fun s θ => ?_
  have h1 := hasDerivAt_ev f s θ (θ j)
  rw [Function.update_eq_self] at h1
  exact h1.unique (h s θ)

private theorem hasDerivAt_ev' {e : Fin n → ℕ} {j : Fin n} (f : WA (we (up e j))) (s : Kub n)
    (θ : Fin n → ℝ) :
    HasDerivAt (fun t => ev s (Function.update θ j t) f) (ev s θ (dt e j f)) (θ j) := by
  have h1 := hasDerivAt_ev f s θ (θ j)
  rwa [Function.update_eq_self] at h1

private theorem dt_mul {e : Fin n → ℕ} {j : Fin n} (f g : WA (we (up e j))) :
    dt e j (f * g) = dt e j f * inc (le_up e j) g + inc (le_up e j) f * dt e j g := by
  refine dt_unique fun s θ => ?_
  simp only [ev_mul, map_add, ev_inc]
  have h := (hasDerivAt_ev' f s θ).mul (hasDerivAt_ev' g s θ)
  rwa [Function.update_eq_self] at h

private theorem dt_exp {e : Fin n → ℕ} {j : Fin n} (f : WA (we (up e j))) :
    dt e j (NormedSpace.exp f) = dt e j f * NormedSpace.exp (inc (le_up e j) f) := by
  refine dt_unique fun s θ => ?_
  simp only [ev_mul, ev_exp, ev_inc]
  have h := (hasDerivAt_ev' f s θ).cexp
  rw [Function.update_eq_self, mul_comm] at h
  exact h

/-- The exponents that count the entries of a list. -/
private def el : List (Fin n) → Fin n → ℕ
  | [] => 0
  | j :: L => up (el L) j

/-- An element whose values are purely imaginary. -/
private def Imag (y : WA w) : Prop := ∀ s θ, (ev s θ y).re = 0

private theorem Imag.inc {e e' : Fin n → ℕ} (h : e ≤ e') {f : WA (we e')} (hf : Imag f) :
    Imag (inc h f) := by
  intro s θ
  rw [ev_inc]
  exact hf s θ

private theorem we_zero (m : Fin n → ℤ) : (we (0 : Fin n → ℕ)).val m = 1 := by
  change ∏ i, (1 + |(m i : ℝ)|) ^ 0 = 1
  simp

/-- The induction step of the coefficient bound. -/
private theorem weight_step {e : Fin n → ℕ} {j : Fin n} {l : ℕ}
    (ih : ∀ a y : WA (we e), Imag y → ∀ m,
      (we e).val m * ‖cf (a * NormedSpace.exp y) m‖ ≤ ‖a‖ * (1 + ‖y‖) ^ l)
    (a y : WA (we (up e j))) (hy : Imag y) (m : Fin n → ℤ) :
    (we (up e j)).val m * ‖cf (a * NormedSpace.exp y) m‖ ≤ ‖a‖ * (1 + ‖y‖) ^ (l + 1) := by
  have hle := le_up e j
  have h1 : cf (a * NormedSpace.exp y) m =
      cf (inc hle a * NormedSpace.exp (inc hle y)) m := by
    rw [← inc_exp, ← inc_mul, cf_inc]
  have h2 : (Complex.I * (m j : ℂ)) • cf (a * NormedSpace.exp y) m =
      cf ((dt e j a + inc hle a * dt e j y) * NormedSpace.exp (inc hle y)) m := by
    rw [← cf_dt, dt_mul, dt_exp, inc_exp]
    congr 1
    ring
  have h3 := ih (inc hle a) (inc hle y) (hy.inc hle) m
  have h4 := ih (dt e j a + inc hle a * dt e j y) (inc hle y) (hy.inc hle) m
  rw [← h1] at h3
  rw [← h2, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast] at h4
  have hna : ‖a‖ = ‖inc hle a‖ + ‖dt e j a‖ := norm_up a
  have hny : ‖y‖ = ‖inc hle y‖ + ‖dt e j y‖ := norm_up y
  have h5 : ‖dt e j a + inc hle a * dt e j y‖ ≤
      ‖dt e j a‖ + ‖inc hle a‖ * ‖dt e j y‖ :=
    (norm_add_le _ _).trans (by gcongr; exact norm_mul_le _ _)
  have p1 := norm_nonneg (inc hle a)
  have p2 := norm_nonneg (dt e j a)
  have p3 := norm_nonneg (inc hle y)
  have p4 := norm_nonneg (dt e j y)
  calc _ = (we e).val m * ‖cf (a * NormedSpace.exp y) m‖ +
        (we e).val m * (|(m j : ℝ)| * ‖cf (a * NormedSpace.exp y) m‖) := by
        rw [we_up]
        ring
    _ ≤ (‖inc hle a‖ + (‖dt e j a‖ + ‖inc hle a‖ * ‖dt e j y‖)) *
        (1 + ‖inc hle y‖) ^ l := by
        rw [add_mul]
        exact add_le_add h3 (h4.trans (by gcongr))
    _ ≤ (‖a‖ * (1 + ‖y‖)) * (1 + ‖y‖) ^ l := by
        have h6 : 1 + ‖inc hle y‖ ≤ 1 + ‖y‖ := by linarith
        gcongr
        rw [hna, hny]
        nlinarith [mul_nonneg p1 p3, mul_nonneg p2 p3, mul_nonneg p2 p4]
    _ = _ := by
        rw [pow_succ]
        ring

/-- Coefficient bound for an element times the exponential of an imaginary element. -/
private theorem weight_cf_mul_exp_le (L : List (Fin n)) : ∀ (a y : WA (we (el L))), Imag y →
    ∀ m : Fin n → ℤ,
    (we (el L)).val m * ‖cf (a * NormedSpace.exp y) m‖ ≤ ‖a‖ * (1 + ‖y‖) ^ L.length := by
  induction L with
  | nil =>
    intro a y hy m
    have h : (we (el ([] : List (Fin n)))).val m = 1 := we_zero m
    rw [h, one_mul, List.length_nil, pow_zero, mul_one]
    refine norm_cf_le_of_ev_le (fun s θ => ?_) m
    rw [ev_mul, norm_mul, ev_exp, Complex.norm_exp, hy s θ, Real.exp_zero, mul_one]
    exact norm_ev_le a s θ
  | cons j L ih => exact weight_step ih

/-- The induction step of the exponential bound. -/
private theorem norm_exp_step {e : Fin n → ℕ} {j : Fin n} {l : ℕ}
    (ih : ∀ (h0 : (0 : Fin n → ℕ) ≤ e) (y : WA (we e)),
      ‖NormedSpace.exp y‖ ≤ ‖NormedSpace.exp (inc h0 y)‖ * (1 + ‖y‖) ^ l)
    (h0 : (0 : Fin n → ℕ) ≤ up e j) (y : WA (we (up e j))) :
    ‖NormedSpace.exp y‖ ≤ ‖NormedSpace.exp (inc h0 y)‖ * (1 + ‖y‖) ^ (l + 1) := by
  have hle := le_up e j
  have h00 : (0 : Fin n → ℕ) ≤ e := fun _ => Nat.zero_le _
  have h3 := ih h00 (inc hle y)
  have hny : ‖y‖ = ‖inc hle y‖ + ‖dt e j y‖ := norm_up y
  have hn : ‖NormedSpace.exp y‖ = ‖NormedSpace.exp (inc hle y)‖ +
      ‖dt e j y * NormedSpace.exp (inc hle y)‖ := by
    have h := norm_up (NormedSpace.exp y)
    rwa [inc_exp, dt_exp] at h
  have h5 : inc h00 (inc hle y) = inc h0 y := ev_ext fun s θ => by simp only [ev_inc]
  rw [h5] at h3
  have p3 := norm_nonneg (inc hle y)
  have p4 := norm_nonneg (dt e j y)
  have p5 := norm_nonneg (NormedSpace.exp (inc h0 y))
  rw [hn, pow_succ]
  calc _ ≤ ‖NormedSpace.exp (inc hle y)‖ * (1 + ‖dt e j y‖) := by
        have := norm_mul_le (dt e j y) (NormedSpace.exp (inc hle y))
        linarith
    _ ≤ (‖NormedSpace.exp (inc h0 y)‖ * (1 + ‖inc hle y‖) ^ l) * (1 + ‖dt e j y‖) := by gcongr
    _ ≤ (‖NormedSpace.exp (inc h0 y)‖ * (1 + ‖y‖) ^ l) * (1 + ‖y‖) := by
        gcongr <;> linarith
    _ = _ := by ring

/-- Raising the exponents costs a polynomial factor for an exponential. -/
private theorem norm_exp_le (L : List (Fin n)) : ∀ (h0 : (0 : Fin n → ℕ) ≤ el L)
    (y : WA (we (el L))),
    ‖NormedSpace.exp y‖ ≤ ‖NormedSpace.exp (inc h0 y)‖ * (1 + ‖y‖) ^ L.length := by
  induction L with
  | nil =>
    intro h0 y
    have h : inc (e := el []) h0 y = y := ev_ext fun s θ => ev_inc h0 y s θ
    rw [List.length_nil, pow_zero, mul_one]
    exact (congrArg (fun z : WA (we (el [])) => ‖NormedSpace.exp z‖) h).ge
  | cons j L ih => exact norm_exp_step ih

private theorem summable_int_weight : Summable fun k : ℤ => ((1 + |(k : ℝ)|) ^ 2)⁻¹ := by
  have h1 : Summable fun k : ℤ => 1 / (k : ℝ) ^ 2 :=
    Real.summable_one_div_int_pow.mpr one_lt_two
  have h2 : Summable fun k : ℤ => if k = 0 then (1 : ℝ) else 0 :=
    (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  refine (h1.add h2).of_nonneg_of_le (fun k => by positivity) fun k => ?_
  by_cases hk : k = 0
  · subst hk
    simp
  · have h3 : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
    rw [ite_eq_right hk, add_zero, one_div, ← sq_abs (k : ℝ)]
    gcongr
    linarith

private theorem summable_prod_fin {f : ℤ → ℝ} (h0 : ∀ k, 0 ≤ f k) (hf : Summable f) (n : ℕ) :
    Summable fun m : Fin n → ℤ => ∏ i, f (m i) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    refine (Fin.consEquiv fun _ => ℤ).summable_iff.mp ?_
    refine (hf.mul_of_nonneg ih h0 fun m => Finset.prod_nonneg fun i _ => h0 _).congr fun p => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

private theorem summable_inv_weight {e : Fin n → ℕ} (he : ∀ i, 2 ≤ e i) :
    Summable fun m : Fin n → ℤ => ((we e).val m)⁻¹ := by
  refine (summable_prod_fin (fun k => by positivity) summable_int_weight n).of_nonneg_of_le
    (fun m => inv_nonneg.mpr ((we e).pos m).le) fun m => ?_
  rw [Finset.prod_inv_distrib]
  exact inv_anti₀ (Finset.prod_pos fun i _ => by positivity) (we_mono (e := fun _ => 2) he m)

/-- The exponential of an imaginary element grows at most polynomially. -/
private theorem exp_bound (L : List (Fin n)) (he : ∀ i, 2 ≤ el L i) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : WA (we (el L)), Imag y →
      ‖NormedSpace.exp y‖ ≤ K * (1 + ‖y‖) ^ (2 * L.length) := by
  have hs := summable_inv_weight he
  refine ⟨‖(1 : WA (we (el L)))‖ * ∑' m, ((we (el L)).val m)⁻¹, mul_nonneg (norm_nonneg _)
    (tsum_nonneg fun m => inv_nonneg.mpr ((we (el L)).pos m).le), fun y hy => ?_⟩
  have h0 : (0 : Fin n → ℕ) ≤ el L := fun _ => Nat.zero_le _
  have h1 : ‖NormedSpace.exp (inc h0 y)‖ ≤
      ‖(1 : WA (we (el L)))‖ * (1 + ‖y‖) ^ L.length * ∑' m, ((we (el L)).val m)⁻¹ := by
    refine norm_le_of_dom (hs.hasSum.mul_left _) fun m => ?_
    have h2 := weight_cf_mul_exp_le L 1 y hy m
    rw [we_zero, one_mul, ← inc_exp, cf_inc, ← div_eq_mul_inv, le_div_iff₀ ((we (el L)).pos m),
      mul_comm]
    rwa [one_mul] at h2
  refine (norm_exp_le L h0 y).trans ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_)
  rw [two_mul, pow_add]
  ring

end

/-! ### Composition with Schwartz functions -/

section

open scoped FourierTransform SchwartzMap

variable {n N : ℕ} {L : List (Fin n)} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- An element whose values are real. -/
private def Rl {w : Wt n} (y : WA w) : Prop := ∀ s θ, (ev s θ y).im = 0

/-- The phase `2πi ⟨ξ, ρ z⟩`, linear in `z`. -/
private noncomputable def ph {w : Wt n} (ρ : Fin N → Z →L[ℝ] WA w) (ξ : EuclideanSpace ℝ (Fin N)) :
    Z →L[ℝ] WA w :=
  ∑ c, ((2 * Real.pi * ξ c : ℝ) * Complex.I : ℂ) • ρ c

private theorem ev_ph {w : Wt n} (ρ : Fin N → Z →L[ℝ] WA w) (ξ : EuclideanSpace ℝ (Fin N)) (z : Z)
    (s : Kub n) (θ : Fin n → ℝ) :
    ev s θ (ph ρ ξ z) = ∑ c, ((2 * Real.pi * ξ c : ℝ) * Complex.I : ℂ) * ev s θ (ρ c z) := by
  simp only [ph, sum_apply, smul_apply, map_sum, map_smul,
    smul_eq_mul]

private theorem imag_ph {w : Wt n} {ρ : Fin N → Z →L[ℝ] WA w} (hρ : ∀ c z, Rl (ρ c z))
    (ξ : EuclideanSpace ℝ (Fin N)) (z : Z) : Imag (ph ρ ξ z) := by
  intro s θ
  rw [ev_ph, Complex.re_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  have h := hρ c z s θ
  simp [Complex.mul_re, h]

private theorem norm_ph_le {w : Wt n} (ρ : Fin N → Z →L[ℝ] WA w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : EuclideanSpace ℝ (Fin N), ‖ph ρ ξ‖ ≤ C * ‖ξ‖ := by
  refine ⟨∑ c, 2 * Real.pi * ‖ρ c‖, Finset.sum_nonneg fun c _ => by positivity, fun ξ => ?_⟩
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_mul,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have h := PiLp.norm_apply_le ξ c
  calc _ ≤ 2 * Real.pi * ‖ξ‖ * ‖ρ c‖ := by gcongr
    _ = _ := by ring

private theorem continuous_ph {w : Wt n} (ρ : Fin N → Z →L[ℝ] WA w) : Continuous (ph ρ) := by
  have h (c : Fin N) : Continuous fun ξ : EuclideanSpace ℝ (Fin N) =>
      ((2 * Real.pi * ξ c : ℝ) * Complex.I : ℂ) • ρ c := by
    have h1 : Continuous fun ξ : EuclideanSpace ℝ (Fin N) =>
        ((2 * Real.pi * ξ c : ℝ) * Complex.I : ℂ) := by fun_prop
    exact h1.smul continuous_const
  exact continuous_finsetSum _ fun c _ => h c

/-- Composition of a Schwartz function with real elements, through Fourier inversion. -/
private noncomputable def Nh (ρ : Fin N → Z →L[ℝ] WA (we (el L)))
    (h : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (z : Z) : WA (we (el L)) :=
  ∫ ξ, (𝓕 h) ξ • NormedSpace.exp (ph ρ ξ z)

/-- The integrand of the derivative of the composition. -/
private noncomputable def Nd (ρ : Fin N → Z →L[ℝ] WA (we (el L)))
    (h : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (z : Z) (ξ : EuclideanSpace ℝ (Fin N)) :
    Z →L[ℝ] WA (we (el L)) :=
  (𝓕 h) ξ • ((ContinuousLinearMap.mul ℝ (WA (we (el L)))) (NormedSpace.exp (ph ρ ξ z)) ∘L ph ρ ξ)

private theorem hasFDerivAt_expR {w : Wt n} (x : WA w) :
    HasFDerivAt (NormedSpace.exp : WA w → WA w)
      ((ContinuousLinearMap.mul ℝ (WA w)) (NormedSpace.exp x)) x := by
  refine ((hasFDerivAt_exp (𝕂 := ℂ) (x := x)).restrictScalars ℝ).congr_fderiv ?_
  ext y
  simp

private theorem continuous_expA {w : Wt n} : Continuous (NormedSpace.exp : WA w → WA w) := by
  exact continuous_iff_continuousAt.mpr fun x => (hasFDerivAt_expR x).continuousAt

private theorem hasFDerivAt_integrand (ρ : Fin N → Z →L[ℝ] WA (we (el L)))
    (h : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (z : Z) (ξ : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (fun z => (𝓕 h) ξ • NormedSpace.exp (ph ρ ξ z)) (Nd ρ h z ξ) z := by
  exact ((hasFDerivAt_expR _).comp z (ph ρ ξ).hasFDerivAt).const_smul ((𝓕 h) ξ)

private theorem integrable_poly (h : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (k : ℕ) (C : ℝ) :
    Integrable fun ξ => C * ((1 + ‖ξ‖) ^ k * ‖(𝓕 h) ξ‖) := by
  refine Integrable.const_mul ?_ C
  have h1 := ((𝓕 h).integrable_pow_mul volume 0).add ((𝓕 h).integrable_pow_mul volume k)
  refine (h1.const_mul (2 ^ (k - 1))).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h2 := add_pow_le zero_le_one (norm_nonneg ξ) k
  calc _ ≤ (2 ^ (k - 1) * (1 ^ k + ‖ξ‖ ^ k)) * ‖(𝓕 h) ξ‖ := by gcongr
    _ = _ := by
      simp only [Pi.add_apply, one_pow, pow_zero]
      ring

/-- The integrands are dominated on balls. -/
private theorem integrand_bound (he : ∀ i, 2 ≤ el L i) {ρ : Fin N → Z →L[ℝ] WA (we (el L))}
    (hρ : ∀ c z, Rl (ρ c z)) (h : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (R : ℝ) :
    ∃ (C : ℝ) (k : ℕ), ∀ z : Z, ‖z‖ ≤ R → ∀ ξ : EuclideanSpace ℝ (Fin N),
      ‖(𝓕 h) ξ • NormedSpace.exp (ph ρ ξ z)‖ ≤ C * ((1 + ‖ξ‖) ^ k * ‖(𝓕 h) ξ‖) ∧
      ‖Nd ρ h z ξ‖ ≤ C * ((1 + ‖ξ‖) ^ k * ‖(𝓕 h) ξ‖) := by
  obtain ⟨K, hK, hexp⟩ := exp_bound L he
  obtain ⟨C, hC, hph⟩ := norm_ph_le ρ
  refine ⟨K * (1 + C * |R|) ^ (2 * L.length) * (1 + C), 2 * L.length + 1, fun z hz ξ => ?_⟩
  have h1 : ‖ph ρ ξ z‖ ≤ C * |R| * ‖ξ‖ := by
    refine ((ph ρ ξ).le_of_opNorm_le (hph ξ) z).trans ?_
    have h2 : ‖z‖ ≤ |R| := hz.trans (le_abs_self R)
    calc _ ≤ C * ‖ξ‖ * |R| := by gcongr
      _ = _ := by ring
  have hx : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  have h3 : ‖NormedSpace.exp (ph ρ ξ z)‖ ≤
      K * (1 + C * |R|) ^ (2 * L.length) * (1 + ‖ξ‖) ^ (2 * L.length) := by
    refine (hexp _ (imag_ph hρ ξ z)).trans ?_
    rw [mul_assoc, ← mul_pow]
    gcongr
    have := norm_nonneg ξ
    have := mul_nonneg hC (abs_nonneg R)
    nlinarith
  have h4 : 0 ≤ K * (1 + C * |R|) ^ (2 * L.length) := by positivity
  constructor
  · rw [norm_smul, mul_comm]
    calc _ ≤ (K * (1 + C * |R|) ^ (2 * L.length) * (1 + ‖ξ‖) ^ (2 * L.length)) * ‖(𝓕 h) ξ‖ := by
          gcongr
      _ ≤ (K * (1 + C * |R|) ^ (2 * L.length) * (1 + C) * (1 + ‖ξ‖) ^ (2 * L.length + 1)) *
          ‖(𝓕 h) ξ‖ := by
          have h6 : (1 : ℝ) ≤ 1 + C := by linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul (le_mul_of_one_le_right h4 h6)
            (pow_le_pow_right₀ hx (Nat.le_succ _)) (by positivity) (by positivity)) (norm_nonneg _)
      _ = _ := by ring
  · rw [Nd, norm_smul, mul_comm]
    have h5 : ‖(ContinuousLinearMap.mul ℝ (WA (we (el L)))) (NormedSpace.exp (ph ρ ξ z)) ∘L
        ph ρ ξ‖ ≤ ‖NormedSpace.exp (ph ρ ξ z)‖ * (C * ‖ξ‖) := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      gcongr
      · exact ContinuousLinearMap.opNorm_mul_apply_le ℝ _ _
      · exact hph ξ
    calc _ ≤ (K * (1 + C * |R|) ^ (2 * L.length) * (1 + ‖ξ‖) ^ (2 * L.length) *
          ((1 + C) * (1 + ‖ξ‖))) * ‖(𝓕 h) ξ‖ := by
          gcongr
          refine h5.trans ?_
          gcongr <;> linarith
      _ = _ := by ring

private theorem measurable_integrand (ρ : Fin N → Z →L[ℝ] WA (we (el L)))
    (h : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (z : Z) :
    AEStronglyMeasurable (fun ξ => (𝓕 h) ξ • NormedSpace.exp (ph ρ ξ z)) volume := by
  refine Continuous.aestronglyMeasurable ((𝓕 h).continuous.smul (continuous_expA.comp ?_))
  exact (continuous_ph ρ).clm_apply continuous_const

private theorem measurable_Nd (ρ : Fin N → Z →L[ℝ] WA (we (el L)))
    (h : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (z : Z) :
    AEStronglyMeasurable (Nd ρ h z) volume := by
  refine Continuous.aestronglyMeasurable ((𝓕 h).continuous.smul (Continuous.clm_comp ?_
    (continuous_ph ρ)))
  exact (ContinuousLinearMap.continuous _).comp
    (continuous_expA.comp ((continuous_ph ρ).clm_apply continuous_const))

private theorem integrable_integrand (he : ∀ i, 2 ≤ el L i) {ρ : Fin N → Z →L[ℝ] WA (we (el L))}
    (hρ : ∀ c z, Rl (ρ c z)) (h : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (z : Z) :
    Integrable (fun ξ => (𝓕 h) ξ • NormedSpace.exp (ph ρ ξ z)) volume := by
  obtain ⟨C, k, hb⟩ := integrand_bound he hρ h ‖z‖
  exact (integrable_poly h k C).mono' (measurable_integrand ρ h z)
    (ae_of_all _ fun ξ => (hb z le_rfl ξ).1)

/-- Composition with a Schwartz function is continuously differentiable on the Wiener space. -/
private theorem contDiff_Nh (he : ∀ i, 2 ≤ el L i) {ρ : Fin N → Z →L[ℝ] WA (we (el L))}
    (hρ : ∀ c z, Rl (ρ c z)) (h : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) : ContDiff ℝ 1 (Nh ρ h) := by
  refine contDiff_one_iff_hasFDerivAt.mpr ⟨fun z => ∫ ξ, Nd ρ h z ξ, ?_, fun z => ?_⟩
  · refine continuous_iff_continuousAt.mpr fun z => ?_
    obtain ⟨C, k, hb⟩ := integrand_bound he hρ h (‖z‖ + 1)
    refine continuousAt_of_dominated (Eventually.of_forall fun y => measurable_Nd ρ h y)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds z one_pos) fun y hy =>
        ae_of_all _ fun ξ => (hb y ?_ ξ).2) (integrable_poly h k C) (ae_of_all _ fun ξ => ?_)
    · have h1 := norm_sub_norm_le y z
      have h2 := mem_ball_iff_norm.mp hy
      linarith
    · have h1 : Continuous fun y : Z =>
          (ContinuousLinearMap.mul ℝ (WA (we (el L)))) (NormedSpace.exp (ph ρ ξ y)) :=
        (ContinuousLinearMap.mul ℝ (WA (we (el L)))).continuous.comp
          (continuous_expA.comp (ph ρ ξ).continuous)
      have h2 : Continuous fun y : Z => Nd ρ h y ξ :=
        Continuous.const_smul (h1.clm_comp (continuous_const (y := ph ρ ξ))) ((𝓕 h) ξ)
      exact h2.continuousAt
  · obtain ⟨C, k, hb⟩ := integrand_bound he hρ h (‖z‖ + 1)
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds z one_pos)
      (Eventually.of_forall fun y => measurable_integrand ρ h y) (integrable_integrand he hρ h z)
      (measurable_Nd ρ h z) (ae_of_all _ fun ξ y hy => (hb y ?_ ξ).2) (integrable_poly h k C)
      (ae_of_all _ fun ξ y _ => hasFDerivAt_integrand ρ h y ξ)
    have h1 := norm_sub_norm_le y z
    have h2 := mem_ball_iff_norm.mp hy
    linarith

/-- The values of the composition. -/
private theorem ev_Nh (he : ∀ i, 2 ≤ el L i) {ρ : Fin N → Z →L[ℝ] WA (we (el L))}
    (hρ : ∀ c z, Rl (ρ c z)) (h : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (z : Z) (s : Kub n)
    (θ : Fin n → ℝ) :
    ev s θ (Nh ρ h z) = h (WithLp.toLp 2 fun c => (ev s θ (ρ c z)).re) := by
  rw [Nh, ← ContinuousLinearMap.integral_comp_comm _ (integrable_integrand he hρ h z)]
  have h1 := congrFun (h.continuous.fourierInv_fourier_eq h.integrable
    (by simpa using (𝓕 h).integrable)) (WithLp.toLp 2 fun c => (ev s θ (ρ c z)).re)
  rw [← h1, Real.fourierInv_eq']
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [map_smul, ev_exp, ev_ph, smul_eq_mul]
  rw [mul_comm]
  congr 2
  rw [PiLp.inner_apply]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h2 : ev s θ (ρ c z) = ((ev s θ (ρ c z)).re : ℂ) := by
    apply Complex.ext <;> simp [hρ c z s θ]
  conv_lhs => rw [h2]
  simp
  ring

end

/-! ### The solution and boundary operators on the Wiener spaces -/

section

variable {n : ℕ} {w w' : Wt n} {e e' : Fin n → ℕ}

/-- The solution operator, which gains one angular derivative. -/
private noncomputable def Tt (e : Fin n → ℕ) (j : Fin n) : WA (we e) →L[ℂ] WA (we (up e j)) :=
  diag _ _ (fun m => TK j (m j)) 4 fun m a => by
    rw [we_up]
    have h := norm_TK_le j (m j) a
    have h1 := ((we e).pos m).le
    calc _ = (we e).val m * ((1 + |((m j : ℤ) : ℝ)|) * ‖TK j (m j) a‖) := by ring
      _ ≤ (we e).val m * (4 * ‖a‖) := by gcongr
      _ = _ := by ring

/-- The boundary operator. -/
private noncomputable def Ss (w : Wt n) (j : Fin n) : WA w →L[ℂ] WA w :=
  diag _ _ (fun m => SK j (m j)) 1 fun m a => by
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left (norm_SK_le j (m j) a) (w.pos m).le

private theorem cf_Tt (j : Fin n) (f : WA (we e)) (m : Fin n → ℤ) :
    cf (Tt e j f) m = TK j (m j) (cf f m) := by
  exact cf_diag f m

private theorem cf_Ss (j : Fin n) (f : WA w) (m : Fin n → ℤ) : cf (Ss w j f) m = SK j (m j)
    (cf f m) := by
  exact cf_diag f m

/-- `v` is the derivative of `f` in the variable `s k`. -/
private def DA (k : Fin n) (f : WA w) (v : WA w') : Prop := ∀ m, DK k (cf f m) (cf v m)

/-- The derivative relation is closed. -/
private theorem isClosed_DA (k : Fin n) : IsClosed {p : WA w × WA w' | DA k p.1 p.2} := by
  have hc (w : Wt n) (m : Fin n → ℤ) : Continuous fun f : WA w => cf f m := by
    have hl : IsLinearMap ℂ fun f : WA w => cf f m :=
      ⟨fun f g => cf_add f g m, fun c f => cf_smul c f m⟩
    refine (LinearMap.mkContinuous hl.mk' 1 fun f => ?_).continuous
    rw [one_mul]
    exact (le_mul_of_one_le_left (norm_nonneg _) (w.one_le m)).trans (weight_norm_cf_le f m)
  simp only [DA, DK_iff, ofPred_forall]
  refine isClosed_iInter fun m => isClosed_eq ((hc w m).comp continuous_fst) ?_
  have h1 : Continuous fun x : WA w × WA w' => SK k 0 (cf x.1 m) :=
    (SK k 0).continuous.comp ((hc w m).comp continuous_fst)
  have h2 : Continuous fun x : WA w × WA w' => TK k 0 (cf x.2 m) :=
    (TK k 0).continuous.comp ((hc w' m).comp continuous_snd)
  exact Continuous.add h1 (Continuous.const_smul h2 (1 / 2 : ℂ))

private theorem continuous_ev (f : WA w) : Continuous fun p : Kub n ×
    (Fin n → ℝ) => ev p.1 p.2 f := by
  simp only [ev_apply]
  refine continuous_tsum (fun m => ?_) (summable_norm_cf f) fun m p => ?_
  · refine ((cf f m).continuous.comp continuous_fst).mul ?_
    unfold chr
    fun_prop
  · rw [norm_mul, norm_chr, mul_one]
    exact norm_cf_apply_le f m p.1

private theorem continuous_ev_line (f : WA w) (s : Kub n) (k : Fin n) (θ : Fin n → ℝ) :
    Continuous fun t => ev (pj s k t) θ f := by
  exact (continuous_ev f).comp (((continuous_pj k).comp
    (continuous_const.prodMk continuous_id)).prodMk continuous_const)

private theorem hasSum_integral_ev (v : WA w) (s : Kub n) (k : Fin n) (θ : Fin n → ℝ) (t : ℝ) :
    HasSum (fun m => ∫ σ in (0 : ℝ)..t, cf v m (pj s k σ) * chr m θ)
      (∫ σ in (0 : ℝ)..t, ev (pj s k σ) θ v) := by
  refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun m _ => ‖cf v m‖)
    (fun m => ((continuous_line (cf v m) s k).mul continuous_const).aestronglyMeasurable)
    (fun m => ae_of_all _ fun σ _ => ?_) (ae_of_all _ fun σ _ => summable_norm_cf v)
    intervalIntegrable_const (ae_of_all _ fun σ _ => (summable_ev v _ θ).of_norm.hasSum)
  rw [norm_mul, norm_chr, mul_one]
  exact norm_cf_apply_le v m _

private theorem DK_integral {k : Fin n} {a v : CK n} (h : DK k a v) (s : Kub n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : a (pj s k t) = a (pj s k 0) + ∫ σ in (0 : ℝ)..t, v (pj s k σ) := by
  rw [integral_of_deriv (continuous_line a s k) (continuous_line v s k) (h s)
    (left_mem_Icc.mpr zero_le_one) ht]
  ring

/-- The derivative relation gives pointwise derivatives. -/
private theorem DA.hasDeriv {k : Fin n} {f : WA w} {v : WA w'} (h : DA k f v) (s : Kub n)
    (θ : Fin n → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t => ev (pj s k t) θ f) (ev (pj s k t) θ v) (Icc 0 1) t := by
  have h1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ev (pj s k t) θ f =
      ev (pj s k 0) θ f + ∫ σ in (0 : ℝ)..t, ev (pj s k σ) θ v := by
    rw [ev_apply, ev_apply]
    refine (((summable_ev f (pj s k 0) θ).of_norm.hasSum.add
      (hasSum_integral_ev v s k θ t)).congr_fun fun m => ?_).tsum_eq
    rw [DK_integral (h m) s ht, intervalIntegral.integral_mul_const]
    ring
  have hc := continuous_ev_line v s k θ
  have h3 := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add (ev (pj s k 0) θ f)
  exact h3.hasDerivWithinAt.congr h1 (h1 t ht)

/-- Pointwise derivatives give the derivative relation. -/
private theorem DA_of_hasDeriv {k : Fin n} {f : WA (we e)} {v : WA (we e')}
    (h : ∀ s θ, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t => ev (pj s k t) θ f) (ev (pj s k t) θ v) (Icc 0 1) t) :
    DA k f v := by
  intro m
  have h0 (e : Fin n → ℕ) : (0 : Fin n → ℕ) ≤ e := fun _ => Nat.zero_le _
  have hs : Summable fun m => (we (0 : Fin n → ℕ)).val m *
      ‖SK k 0 (cf f m) + (1 / 2 : ℂ) • TK k 0 (cf v m)‖ := by
    refine ((summable_norm_cf f).add ((summable_norm_cf v).mul_left 2)).of_nonneg_of_le
      (fun m => mul_nonneg ((we 0).pos m).le (norm_nonneg _)) fun m => ?_
    rw [we_zero, one_mul]
    have h1 := norm_TK_le k 0 (cf v m)
    simp only [Int.cast_zero, abs_zero, add_zero, one_mul] at h1
    refine (norm_add_le _ _).trans (add_le_add (norm_SK_le k 0 _) ?_)
    rw [norm_smul]
    norm_num
    linarith
  have key : inc (h0 e) f = mk _ hs := by
    refine ev_ext fun s θ => ?_
    rw [ev_inc]
    have hs0 : pj s k (s k) = s := pj_self s k
    have h2 := integral_of_deriv (continuous_ev_line f s k θ) (continuous_ev_line v s k θ) (h s θ)
      (left_mem_Icc.mpr zero_le_one) (s k).2
    rw [hs0] at h2
    rw [ev_apply (mk _ hs)]
    refine (sub_add_cancel (ev s θ f) (ev (pj s k 0) θ f)).symm.trans ?_
    rw [← h2, add_comm]
    refine (((summable_ev f (pj s k 0) θ).of_norm.hasSum.add
      (hasSum_integral_ev v s k θ (s k))).congr_fun fun m => ?_).tsum_eq.symm
    rw [cf_mk, ContinuousMap.add_apply, ContinuousMap.smul_apply, SK_apply, TK_apply,
      intervalIntegral.integral_mul_const]
    simp only [ex_zero_left, one_mul, smul_eq_mul, show en 0 = 0 by simp [en]]
    ring
  rw [DK_iff]
  have h3 := congrArg (fun g => cf g m) key
  simp only [cf_inc, cf_mk] at h3
  exact h3

/-- The homotopy formula for the solution operator. -/
private theorem Tt_deriv {j : Fin n} {f : WA (we (up e j))} {v : WA (we e)} (h : DA j f v) :
    Tt e j ((1 / 2 : ℂ) • (v + Complex.I • dt e j f)) = f - Ss _ j f := by
  refine cf_ext fun m => ?_
  have h1 (f g : WA (we (up e j))) : cf (f - g) m = cf f m - cf g m := by
    have := cf_add (f - g) g m
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  have h2 : cf v m - (m j : ℂ) • cf f m = cf v m + (-(m j : ℂ)) • cf f m := by
    ext s
    simp [sub_eq_add_neg]
  rw [cf_Tt, h1, cf_Ss, ← TK_deriv (h m) (m j), h2, cf_smul, cf_add, cf_smul, cf_dt, smul_smul,
    ← mul_assoc, Complex.I_mul_I, neg_mul, one_mul]

private theorem DA_Tt (j : Fin n) (f : WA (we e)) :
    DA j (Tt e j f) ((2 : ℂ) • f - Complex.I • dt e j (Tt e j f)) := by
  intro m
  have h1 : cf ((2 : ℂ) • f - Complex.I • dt e j (Tt e j f)) m =
      (2 : ℂ) • cf f m + (m j : ℂ) • TK j (m j) (cf f m) := by
    rw [sub_eq_add_neg, ← neg_smul, cf_add, cf_smul, cf_smul, cf_dt, cf_Tt, smul_smul, ← mul_assoc,
      neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  rw [h1, cf_Tt]
  exact DK_TK j (m j) (cf f m)

private theorem DA_Ss (j : Fin n) (f : WA (we (up e j))) :
    DA j (Ss _ j f) (-(Complex.I • dt e j (Ss _ j f))) := by
  intro m
  have h1 : cf (-(Complex.I • dt e j (Ss _ j f))) m = (m j : ℂ) • SK j (m j) (cf f m) := by
    rw [← neg_smul, cf_smul, cf_dt, cf_Ss, smul_smul, ← mul_assoc, neg_mul, Complex.I_mul_I,
      neg_neg, one_mul]
  rw [h1, cf_Ss]
  exact DK_SK j (m j) (cf f m)

private theorem DA_Tt_of_ne {j k : Fin n} (h : k ≠ j) {f : WA (we e)} {v : WA (we e')}
    (hf : DA k f v) :
    DA k (Tt e j f) (Tt e' j v) := by
  intro m
  rw [cf_Tt, cf_Tt]
  exact DK_TK_of_ne h (m j) (hf m)

private theorem DA_Ss_of_ne {j k : Fin n} (h : k ≠ j) {f : WA w} {v : WA w'} (hf : DA k f v) :
    DA k (Ss w j f) (Ss w' j v) := by
  intro m
  rw [cf_Ss, cf_Ss]
  exact DK_SK_of_ne h (m j) (hf m)

private theorem Ss_Ss_self (j : Fin n) (f : WA w) : Ss w j (Ss w j f) = Ss w j f := by
  exact cf_ext fun m => by rw [cf_Ss, cf_Ss, SK_SK_self]

private theorem Ss_Tt_self (j : Fin n) (f : WA (we e)) : Ss _ j (Tt e j f) = 0 := by
  exact cf_ext fun m => by rw [cf_Ss, cf_Tt, SK_TK_self, cf_zero]

private theorem Ss_comm (j k : Fin n) (f : WA w) : Ss w k (Ss w j f) = Ss w j (Ss w k f) := by
  by_cases h : k = j
  · rw [h]
  · exact cf_ext fun m => by simp only [cf_Ss, SK_SK_comm h]

private theorem Ss_Tt_comm {j k : Fin n} (h : k ≠ j) (f : WA (we e)) :
    Ss _ k (Tt e j f) = Tt e j (Ss _ k f) := by
  exact cf_ext fun m => by simp only [cf_Ss, cf_Tt, SK_TK_comm h]

end

/-! ### Iterated operators and the homotopy formula -/

section

variable {n : ℕ} {w w' : Wt n} {e e' : Fin n → ℕ}

/-- Lower one exponent. -/
private def mj (e : Fin n → ℕ) (j : Fin n) : Fin n → ℕ := fun i => e i -
    (Pi.single j 1 : Fin n → ℕ) i

private theorem up_mj {e : Fin n → ℕ} {j : Fin n} (h : 1 ≤ e j) : up (mj e j) j = e := by
  funext i
  change e i - (Pi.single j 1 : Fin n → ℕ) i + (Pi.single j 1 : Fin n → ℕ) i = e i
  by_cases hi : i = j
  · subst hi
    rw [Pi.single_eq_same]
    omega
  · rw [Pi.single_eq_of_ne hi]
    omega

/-- The angular derivative on the space with exponents `e`. -/
private noncomputable def dd {e : Fin n → ℕ} (h : ∀ i, 1 ≤ e i) (j : Fin n) :
    WA (we e) →L[ℂ] WA (we (mj e j)) :=
  dt (mj e j) j ∘L inc (up_mj (h j)).le

/-- The solution operator into the space with exponents `e`. -/
private noncomputable def TT {e : Fin n → ℕ} (h : ∀ i, 1 ≤ e i) (j : Fin n) :
    WA (we (mj e j)) →L[ℂ] WA (we e) :=
  inc (up_mj (h j)).ge ∘L Tt (mj e j) j

private theorem hasDerivAt_dd (h : ∀ i, 1 ≤ e i) (j : Fin n) (f : WA (we e)) (s : Kub n)
    (θ : Fin n → ℝ) :
    HasDerivAt (fun t => ev s (Function.update θ j t) f) (ev s θ (dd h j f)) (θ j) := by
  have h1 := hasDerivAt_ev' (inc (up_mj (h j)).le f) s θ
  simp only [ev_inc] at h1
  exact h1

private theorem cf_dd (h : ∀ i, 1 ≤ e i) (j : Fin n) (f : WA (we e)) (m : Fin n → ℤ) :
    cf (dd h j f) m = (Complex.I * (m j : ℂ)) • cf f m := by
  rw [dd, ContinuousLinearMap.comp_apply, cf_dt, cf_inc]

private theorem cf_TT (h : ∀ i, 1 ≤ e i) (j : Fin n) (f : WA (we (mj e j))) (m : Fin n → ℤ) :
    cf (TT h j f) m = TK j (m j) (cf f m) := by
  rw [TT, ContinuousLinearMap.comp_apply, cf_inc, cf_Tt]

/-- The iterated boundary operator in the first `m` variables. -/
private noncomputable def Sn (w : Wt n) : ℕ → WA w →L[ℂ] WA w
  | 0 => ContinuousLinearMap.id ℂ _
  | m + 1 => if h : m < n then Ss w ⟨m, h⟩ ∘L Sn w m else Sn w m

private theorem Sn_zero (f : WA w) : Sn w 0 f = f := by
  rfl

private theorem Sn_succ {m : ℕ} (h : m < n) (f : WA w) : Sn w (m + 1) f = Ss w ⟨m, h⟩
    (Sn w m f) := by
  rw [Sn, dite_eq_left h, ContinuousLinearMap.comp_apply]

/-- The value of the iterated boundary operator depends only on the coefficients. -/
private theorem cf_Sn_congr {f : WA w} {g : WA w'} (h : ∀ m, cf f m = cf g m) :
    ∀ (k : ℕ), k ≤ n → ∀ m, cf (Sn w k f) m = cf (Sn w' k g) m := by
  intro k
  induction k with
  | zero => exact fun _ m => h m
  | succ k ih =>
    intro hk m
    rw [Sn_succ hk, Sn_succ hk, cf_Ss, cf_Ss, ih (by omega)]

private theorem Ss_Sn_comm (j : Fin n) (f : WA w) : ∀ k, k ≤ n → Ss w j (Sn w k f) = Sn w k
    (Ss w j f) := by
  intro k
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro hk
    rw [Sn_succ hk, Sn_succ hk, Ss_comm, ih (by omega)]

private theorem Ss_Sn_of_lt {j : Fin n} (f : WA w) : ∀ k, k ≤ n → (j : ℕ) < k →
    Ss w j (Sn w k f) = Sn w k f := by
  intro k
  induction k with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro hk hj
    rw [Sn_succ hk]
    by_cases h : (j : ℕ) = k
    · have h1 : j = ⟨k, hk⟩ := Fin.ext h
      rw [h1, Ss_Ss_self]
    · rw [Ss_comm, ih (by omega) (by omega)]

private theorem Sn_Sn (f : WA w) : ∀ k l, k ≤ l → l ≤ n → Sn w k (Sn w l f) = Sn w l f := by
  intro k
  induction k with
  | zero => exact fun _ _ _ => rfl
  | succ k ih =>
    intro l hk hl
    rw [Sn_succ (by omega), ih l (by omega) hl, Ss_Sn_of_lt (j := ⟨k, by omega⟩) f l hl hk]

private theorem DA_Sn {k : Fin n} {f : WA w} {v : WA w'} (h : DA k f v) :
    ∀ m, m ≤ (k : ℕ) → DA k (Sn w m f) (Sn w' m v) := by
  intro m
  induction m with
  | zero => exact fun _ => h
  | succ m ih =>
    intro hm
    have hn : m < n := by omega
    rw [Sn_succ hn, Sn_succ hn]
    exact DA_Ss_of_ne (fun h => by rw [h] at hm; simp at hm) (ih (by omega))

private theorem DA_congr {k : Fin n} {w₁ w₁' : Wt n} {f : WA w} {v : WA w'} {f₁ : WA w₁}
    {v₁ : WA w₁'}
    (h : DA k f v) (hf : ∀ m, cf f₁ m = cf f m) (hv : ∀ m, cf v₁ m = cf v m) : DA k f₁ v₁ := by
  intro m
  rw [hf, hv]
  exact h m

private theorem DA.add {k : Fin n} {f g : WA w} {v u : WA w'} (h : DA k f v) (h' : DA k g u) :
    DA k (f + g) (v + u) := by
  intro m s t ht
  rw [cf_add, cf_add]
  exact (h m s t ht).add (h' m s t ht)

private theorem DA.smul {k : Fin n} {f : WA w} {v : WA w'} (h : DA k f v) (c : ℂ) :
    DA k (c • f) (c • v) := by
  intro m s t ht
  rw [cf_smul, cf_smul]
  exact (h m s t ht).const_smul c

private theorem DA_zero (k : Fin n) : DA k (0 : WA w) (0 : WA w') := by
  intro m s t _
  rw [cf_zero, cf_zero]
  exact hasDerivWithinAt_const t _ (0 : ℂ)

private theorem DA.sum {ι : Type*} {k : Fin n} {t : Finset ι} {f : ι → WA w} {v : ι → WA w'}
    (h : ∀ i ∈ t, DA k (f i) (v i)) : DA k (∑ i ∈ t, f i) (∑ i ∈ t, v i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact DA_zero k
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i t)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A boundary term has its derivative determined by the angular derivative. -/
private theorem DA_Sn_of_lt (h : ∀ i, 1 ≤ e i) {k : Fin n} (f : WA (we e)) {m : ℕ} (hm : m ≤ n)
    (hk : (k : ℕ) < m) : DA k (Sn _ m f) (-(Complex.I • dd h k (Sn _ m f))) := by
  have h1 := DA_Ss k (inc (up_mj (h k)).le (Sn _ m f))
  have h2 (p : Fin n → ℤ) : cf (Sn _ m f) p =
      cf (Ss _ k (inc (up_mj (h k)).le (Sn _ m f))) p := by
    rw [cf_Ss, cf_inc, ← cf_Ss, Ss_Sn_of_lt f m hm hk]
  refine DA_congr h1 h2 fun p => ?_
  rw [← neg_smul, ← neg_smul, cf_smul, cf_smul, cf_dd, cf_dt, h2]

/-- The operators `U j`. -/
private noncomputable def UU {e : Fin n → ℕ} (h : ∀ i, 1 ≤ e i) (j : Fin n) :
    WA (we (mj e j)) →L[ℂ] WA (we e) :=
  TT h j ∘L Sn _ j

private theorem UU_apply (h : ∀ i, 1 ≤ e i) (j : Fin n) (f : WA (we (mj e j))) :
    UU h j f = TT h j (Sn _ j f) := by
  rfl

private theorem Ss_TT_comm (h : ∀ i, 1 ≤ e i) {j k : Fin n} (hk : k ≠ j) (f : WA (we (mj e j))) :
    Ss _ k (TT h j f) = TT h j (Ss _ k f) := by
  exact cf_ext fun m => by rw [cf_Ss, cf_TT, SK_TK_comm hk, cf_TT, cf_Ss]

private theorem Ss_TT_self (h : ∀ i, 1 ≤ e i) (j : Fin n) (f : WA (we (mj e j))) :
    Ss _ j (TT h j f) = 0 := by
  exact cf_ext fun m => by rw [cf_Ss, cf_TT, SK_TK_self, cf_zero]

/-- The operator `U j` is fixed by the boundary operators in the variables before `j`. -/
private theorem Sn_UU_of_le (h : ∀ i, 1 ≤ e i) (j : Fin n) (f : WA (we (mj e j))) :
    ∀ m, m ≤ (j : ℕ) → Sn _ m (UU h j f) = UU h j f := by
  intro m
  induction m with
  | zero => exact fun _ => rfl
  | succ m ih =>
    intro hm
    have hn : m < n := by omega
    rw [Sn_succ hn, ih (by omega), UU_apply,
        Ss_TT_comm h (fun hh => by rw [← hh] at hm; simp at hm),
      Ss_Sn_of_lt (j := ⟨m, hn⟩) f j j.2.le hm]

private theorem Sn_UU_of_lt (h : ∀ i, 1 ≤ e i) (j : Fin n) (f : WA (we (mj e j))) :
    ∀ m, m ≤ n → (j : ℕ) < m → Sn _ m (UU h j f) = 0 := by
  intro m
  induction m with
  | zero => exact fun _ hj => absurd hj (Nat.not_lt_zero _)
  | succ m ih =>
    intro hm hj
    rw [Sn_succ hm]
    by_cases hjm : (j : ℕ) = m
    · rw [Sn_UU_of_le h j f m hjm.ge, UU_apply, show (⟨m, hm⟩ : Fin n) = j from Fin.ext hjm.symm,
        Ss_TT_self]
    · rw [ih (by omega) (by omega), map_zero]

/-- One step of the homotopy formula. -/
private theorem TT_deriv (h : ∀ i, 1 ≤ e i) {j : Fin n} {f : WA (we e)} {v : WA (we (mj e j))}
    (hf : DA j f v) : TT h j ((1 / 2 : ℂ) • (v + Complex.I • dd h j f)) = f - Ss _ j f := by
  have h1 := Tt_deriv (f := inc (up_mj (h j)).le f) (v := v)
    (DA_congr hf (fun m => cf_inc _ f m) fun _ => rfl)
  refine ev_ext fun s θ => ?_
  have h2 := congrArg (ev s θ) h1
  rw [TT, ContinuousLinearMap.comp_apply, ev_inc]
  refine h2.trans ?_
  rw [map_sub, map_sub, ev_inc]
  congr 1
  simp only [ev_apply, cf_Ss, cf_inc]

/-- The homotopy formula in the first `m` variables. -/
private theorem homotopy (h : ∀ i, 1 ≤ e i) {f : WA (we e)} {v : (j : Fin n) → WA (we (mj e j))} :
    ∀ m, m ≤ n → (∀ j : Fin n, (j : ℕ) < m → DA j f (v j)) →
    f - Sn _ m f = ∑ j : Fin n, if (j : ℕ) < m then
      UU h j ((1 / 2 : ℂ) • (v j + Complex.I • dd h j f)) else 0 := by
  intro m
  induction m with
  | zero =>
    intro _ _
    simp [Sn_zero]
  | succ m ih =>
    intro hm hv
    have h1 := ih (by omega) fun j hj => hv j (by omega)
    have h2 := TT_deriv h (DA_Sn (hv ⟨m, hm⟩ (Nat.lt_succ_self m)) m le_rfl)
    have h3 : Sn _ m ((1 / 2 : ℂ) • (v ⟨m, hm⟩ + Complex.I • dd h ⟨m, hm⟩ f)) =
        (1 / 2 : ℂ) • (Sn _ m (v ⟨m, hm⟩) + Complex.I • dd h ⟨m, hm⟩ (Sn _ m f)) := by
      rw [map_smul, map_add, map_smul]
      congr 3
      have hc : ∀ k, k ≤ m → Sn _ k (dd h ⟨m, hm⟩ f) = dd h ⟨m, hm⟩ (Sn _ k f) := by
        intro k
        induction k with
        | zero => exact fun _ => rfl
        | succ k ihk =>
          intro hk
          have hkn : k < n := by omega
          rw [Sn_succ hkn, Sn_succ hkn, ihk (by omega)]
          refine cf_ext fun p => ?_
          rw [cf_Ss, cf_dd, cf_dd, cf_Ss, map_smul]
      exact hc m le_rfl
    have h4 : f - Sn _ (m + 1) f =
        (f - Sn _ m f) + UU h ⟨m, hm⟩ ((1 / 2 : ℂ) • (v ⟨m, hm⟩ + Complex.I • dd h ⟨m, hm⟩ f)) := by
      rw [UU_apply, h3, h2, Sn_succ hm]
      abel
    rw [h4, h1]
    have h5 (j : Fin n) (g : (j : Fin n) → WA (we e)) : (if (j : ℕ) < m + 1 then g j else 0) =
        (if (j : ℕ) < m then g j else 0) + if j = ⟨m, hm⟩ then g j else 0 := by
      by_cases h6 : j = ⟨m, hm⟩
      · subst h6
        simp
      · have h7 : (j : ℕ) ≠ m := fun h => h6 (Fin.ext h)
        have h8 : (j : ℕ) < m + 1 ↔ (j : ℕ) < m := by omega
        simp [h6, h8]
    simp only [h5 _ fun j => UU h j ((1 / 2 : ℂ) • (v j + Complex.I • dd h j f)),
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end

/-! ### A parametrised contraction -/

section

/-- A parametrised contraction that vanishes at parameter zero has fixed points in a closed
invariant set for small parameters. -/
private theorem exists_fixed {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {Ψ : ℝ × Y → Y} (hΨ : ContDiff ℝ 1 Ψ) (h0 : ∀ y, Ψ (0, y) = 0) {C : Set Y} (hC : IsClosed C)
    {y₀ : Y} (hy₀ : y₀ ∈ C) (hinv : ∀ ε, ∀ y ∈ C, y₀ + Ψ (ε, y) ∈ C) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∃ y ∈ C, y₀ + Ψ (ε, y) = y ∧ ‖y - y₀‖ ≤ δ := by
  have hs := hΨ.contDiffAt.hasStrictFDerivAt_fderiv (x := ((0 : ℝ), y₀)) one_ne_zero
  set D := fderiv ℝ Ψ ((0 : ℝ), y₀) with hD
  have hD0 (v : Y) : D (0, v) = 0 := by
    have h1 := (hs.hasFDerivAt.comp y₀ (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) y₀))
    have h2 : HasFDerivAt (Ψ ∘ fun y => ((0 : ℝ), y)) (0 : Y →L[ℝ] Y) y₀ := by
      refine (hasFDerivAt_const (0 : Y) y₀).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      exact h0 y
    have h3 := congrArg (fun A : Y →L[ℝ] Y => A v) (h1.unique h2)
    simpa using h3
  have hev := hs.isLittleO.def (c := 1 / 2) (by norm_num)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  set r' := min δ (r / 2) with hr'
  have hr0 : 0 < r' := lt_min hδ (by linarith)
  have hrr : r' < r := (min_le_right _ _).trans_lt (by linarith)
  have hcont : Continuous fun ε : ℝ => ‖Ψ (ε, y₀)‖ :=
    (hΨ.continuous.comp (continuous_id.prodMk continuous_const)).norm
  have hsm : ∀ᶠ ε in 𝓝 (0 : ℝ), ‖Ψ (ε, y₀)‖ < r' / 2 := by
    refine hcont.continuousAt.eventually_lt continuousAt_const ?_
    rw [h0, norm_zero]
    linarith
  filter_upwards [hsm, Metric.ball_mem_nhds (0 : ℝ) hr] with ε hε hεr
  have hlip : ∀ y ∈ Metric.closedBall y₀ r', ∀ y' ∈ Metric.closedBall y₀ r',
      ‖Ψ (ε, y) - Ψ (ε, y')‖ ≤ 1 / 2 * ‖y - y'‖ := by
    intro y hy y' hy'
    have h1 := hball ((ε, y), (ε, y')) (by
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
      exact max_lt (max_lt hεr ((Metric.mem_closedBall.mp hy).trans_lt hrr))
        (max_lt hεr ((Metric.mem_closedBall.mp hy').trans_lt hrr)))
    simp only [Prod.mk_sub_mk, sub_self, hD0, sub_zero] at h1
    refine h1.trans_eq ?_
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
  have hmaps : MapsTo (fun y => y₀ + Ψ (ε, y)) (C ∩ Metric.closedBall y₀ r')
      (C ∩ Metric.closedBall y₀ r') := by
    rintro y ⟨hy, hyb⟩
    refine ⟨hinv ε y hy, ?_⟩
    rw [mem_closedBall_iff_norm, add_sub_cancel_left]
    have h1 := hlip y hyb y₀ (Metric.mem_closedBall_self hr0.le)
    have h2 := mem_closedBall_iff_norm.mp hyb
    have h3 := norm_le_norm_sub_add (Ψ (ε, y)) (Ψ (ε, y₀))
    linarith
  have hcontr : ContractingWith (1 / 2) (hmaps.restrict (fun y => y₀ + Ψ (ε, y)) _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun y y' => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have h1 := hlip y y.2.2 y' y'.2.2
    simpa using h1
  obtain ⟨y, hy, hfix, -⟩ := ContractingWith.exists_fixedPoint'
    (hC.inter Metric.isClosed_closedBall).isComplete hmaps hcontr (x := y₀)
    ⟨hy₀, Metric.mem_closedBall_self hr0.le⟩ (edist_ne_top _ _)
  exact ⟨y, hy.1, hfix, (mem_closedBall_iff_norm.mp hy.2).trans (min_le_left _ _)⟩

end

/-! ### Real coordinates, product rule and chain rule -/

section

open scoped FourierTransform SchwartzMap

variable {n N : ℕ} {w w' : Wt n}

/-- The real coordinates of a tuple of complex elements. -/
private noncomputable def rr (w : Wt n) (κ : Fin N → Fin n → ℂ) (c : Fin N) :
    (Fin n → WA w) →L[ℝ] WA w :=
  ∑ b, ((ContinuousLinearMap.id ℝ (WA w) + cj w) ∘L
    ((κ c b • ContinuousLinearMap.id ℂ (WA w)).restrictScalars ℝ)) ∘L
      ContinuousLinearMap.proj (R := ℝ) b

private theorem rr_apply (κ : Fin N → Fin n → ℂ) (c : Fin N) (z : Fin n → WA w) :
    rr w κ c z = ∑ b, (κ c b • z b + cj w (κ c b • z b)) := by
  simp [rr]

private theorem ev_rr (κ : Fin N → Fin n → ℂ) (c : Fin N) (z : Fin n → WA w) (s : Kub n)
    (θ : Fin n → ℝ) : ev s θ (rr w κ c z) = ((2 * ∑ b, (κ c b * ev s θ (z b)).re : ℝ) : ℂ) := by
  rw [rr_apply, map_sum]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_add, ev_cj, map_smul, smul_eq_mul, Complex.add_conj]
  push_cast
  ring

private theorem Rl_rr (κ : Fin N → Fin n → ℂ) (c : Fin N) (z : Fin n → WA w) : Rl (rr w κ c z) := by
  intro s θ
  rw [ev_rr, Complex.ofReal_im]

private theorem cf_sum {ι : Type*} (t : Finset ι) (f : ι → WA w) (m : Fin n → ℤ) :
    cf (∑ i ∈ t, f i) m = ∑ i ∈ t, cf (f i) m := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [cf_zero]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, cf_add, ih]

private theorem cf_rr (κ : Fin N → Fin n → ℂ) (c : Fin N) (z : Fin n → WA w) (m : Fin n → ℤ) :
    cf (rr w κ c z) m = ∑ b, (κ c b • cf (z b) m + star (κ c b • cf (z b) (-m))) := by
  rw [rr_apply, cf_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [cf_add, cf_smul, cf_cj, cf_smul]

private theorem DA_rr (κ : Fin N → Fin n → ℂ) (c : Fin N) {k : Fin n} {z : Fin n → WA w}
    {v : Fin n → WA w'} (h : ∀ b, DA k (z b) (v b)) : DA k (rr w κ c z) (rr w' κ c v) := by
  intro m s t ht
  rw [cf_rr, cf_rr]
  simp only [ContinuousMap.sum_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.star_apply, smul_eq_mul]
  refine HasDerivWithinAt.fun_sum fun b _ => ?_
  have h1 := (h b m s t ht).const_mul (κ c b)
  have h2 := ((h b (-m) s t ht).const_mul (κ c b)).star
  exact h1.add h2

private theorem DA_dd {e e' : Fin n → ℕ} (h : ∀ i, 1 ≤ e i) (h' : ∀ i, 1 ≤ e' i) {j k : Fin n}
    {f : WA (we e)} {v : WA (we e')} (hf : DA k f v) : DA k (dd h j f) (dd h' j v) := by
  intro m s t ht
  rw [cf_dd, cf_dd]
  exact (hf m s t ht).const_smul (Complex.I * (m j : ℂ))

private theorem DA_TT_of_ne {e e' : Fin n → ℕ} (h : ∀ i, 1 ≤ e i) (h' : ∀ i, 1 ≤ e' i) {j k : Fin n}
    (hk : k ≠ j) {f : WA (we (mj e j))} {v : WA (we (mj e' j))} (hf : DA k f v) :
    DA k (TT h j f) (TT h' j v) := by
  intro m
  rw [cf_TT, cf_TT]
  exact DK_TK_of_ne hk (m j) (hf m)

private theorem DA_UU_of_lt {e e' : Fin n → ℕ} (h : ∀ i, 1 ≤ e i) (h' : ∀ i, 1 ≤ e' i) {j k : Fin n}
    (hk : j < k) {f : WA (we (mj e j))} {v : WA (we (mj e' j))} (hf : DA k f v) :
    DA k (UU h j f) (UU h' j v) := by
  exact DA_TT_of_ne h h' hk.ne' (DA_Sn hf j hk.le)

private theorem DA_UU_self {e : Fin n → ℕ} (h : ∀ i, 1 ≤ e i) (k : Fin n) (f : WA (we (mj e k))) :
    DA k (UU h k f) ((2 : ℂ) • Sn _ k f - Complex.I • dd h k (UU h k f)) := by
  refine DA_congr (DA_Tt k (Sn _ k f)) (fun m => ?_) fun m => ?_
  · rw [UU_apply, cf_TT, cf_Tt]
  · rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_smul, ← neg_smul, cf_add, cf_add, cf_smul, cf_smul,
      cf_smul, cf_dd, cf_dt, UU_apply, cf_TT, cf_Tt]

private theorem DA_UU_of_gt {e : Fin n → ℕ} (h : ∀ i, 1 ≤ e i) {j k : Fin n} (hk : k < j)
    (f : WA (we (mj e j))) : DA k (UU h j f) (-(Complex.I • dd h k (UU h j f))) := by
  have h1 := DA_Sn_of_lt h (k := k) (UU h j f) (m := (k : ℕ) + 1) k.2 (Nat.lt_succ_self _)
  rwa [Sn_UU_of_le h j f _ hk] at h1

private theorem DA.mul {k : Fin n} {e e' : Fin n → ℕ} (h : e' ≤ e) {f g : WA (we e)}
    {v u : WA (we e')}
    (hf : DA k f v) (hg : DA k g u) : DA k (f * g) (v * inc h g + inc h f * u) := by
  refine DA_of_hasDeriv fun s θ t ht => ?_
  simp only [ev_mul, map_add, ev_inc]
  exact (hf.hasDeriv s θ ht).mul (hg.hasDeriv s θ ht)

/-- The chain rule for the composition operator. -/
private theorem DA_Nh {L : List (Fin n)} (he : ∀ i, 2 ≤ el L i) (κ : Fin N → Fin n → ℂ)
    {h : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)} {dh : Fin N → 𝓢(EuclideanSpace ℝ (Fin N), ℂ)}
    (hd : ∀ x, HasFDerivAt h
      (∑ c, (EuclideanSpace.proj c : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).smulRight
      (dh c x)) x) {k : Fin n} {e' : Fin n → ℕ} (hle : e' ≤ el L) {z : Fin n → WA (we (el L))}
    {v : Fin n → WA (we e')} (hz : ∀ b, DA k (z b) (v b)) :
    DA k (Nh (rr _ κ) h z) (∑ c, inc hle (Nh (rr _ κ) (dh c) z) * rr _ κ c v) := by
  refine DA_of_hasDeriv fun s θ t ht => ?_
  simp only [map_sum, ev_mul, ev_inc, ev_Nh he (Rl_rr κ)]
  have h1 (c : Fin N) : HasDerivWithinAt (fun t => (ev (pj s k t) θ (rr _ κ c z)).re)
      (ev (pj s k t) θ (rr _ κ c v)).re (Icc 0 1) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t ((DA_rr κ c hz).hasDeriv s θ ht)
  have h2 : HasDerivWithinAt (fun t => (WithLp.toLp 2 fun c =>
      (ev (pj s k t) θ (rr _ κ c z)).re : EuclideanSpace ℝ (Fin N)))
      (WithLp.toLp 2 fun c => (ev (pj s k t) θ (rr _ κ c v)).re) (Icc 0 1) t :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin N => ℝ).symm.hasFDerivAt.comp_hasDerivWithinAt t
      (hasDerivWithinAt_pi.mpr h1)
  refine ((hd _).comp_hasDerivWithinAt t h2).congr_deriv ?_
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h3 : ev (pj s k t) θ (rr _ κ c v) = ((ev (pj s k t) θ (rr _ κ c v)).re : ℂ) := by
    apply Complex.ext <;> simp [Rl_rr κ c v (pj s k t) θ]
  conv_rhs => rw [h3]
  simp [mul_comm]

end

/-! ### The integrated system and its solutions for small parameters -/

section

open scoped FourierTransform SchwartzMap

variable {n N : ℕ} {L : List (Fin n)}

/-- Lower every exponent. -/
private def m1 (e : Fin n → ℕ) : Fin n → ℕ := fun i => e i - 1

private theorem mj_le (e : Fin n → ℕ) (j : Fin n) : mj e j ≤ e := fun _ => Nat.sub_le _ _

private theorem m1_le (e : Fin n → ℕ) : m1 e ≤ e := fun _ => Nat.sub_le _ _

private theorem m1_le_mj (e : Fin n → ℕ) (j : Fin n) : m1 e ≤ mj e j := by
  intro i
  refine Nat.sub_le_sub_left ?_ _
  by_cases h : i = j
  · rw [h, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h]
    exact Nat.zero_le _

private theorem mj_mono {e e' : Fin n → ℕ} (h : e ≤ e') (j : Fin n) : mj e j ≤ mj e' j :=
  fun i => Nat.sub_le_sub_right (h i) _

private theorem one_le_of {e : Fin n → ℕ} (he : ∀ i, 2 ≤ e i) (i : Fin n) : 1 ≤ e i := by
  have := he i
  omega

private theorem one_le_m1 {e : Fin n → ℕ} (he : ∀ i, 2 ≤ e i) (i : Fin n) : 1 ≤ m1 e i := by
  have := he i
  change 1 ≤ e i - 1
  omega

/-- The right side of the `j`-th equation. -/
private noncomputable def FF (he : ∀ i, 2 ≤ el L i) (κ : Fin N → Fin n → ℂ)
    (R : Fin n → Fin N → 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (ε : ℝ) (z : Fin n → WA (we (el L)))
    (j a : Fin n) : WA (we (mj (el L) j)) :=
  (-(1 / 2) : ℂ) • ∑ c, inc (mj_le _ j) (Nh (rr _ κ) (R a c) (ε • z)) *
    dd (one_le_of he) j (rr _ κ c z)

/-- The derivative of the right side of the `j`-th equation in a radial variable. -/
private noncomputable def GG (he : ∀ i, 2 ≤ el L i) (κ : Fin N → Fin n → ℂ)
    (R : Fin n → Fin N → 𝓢(EuclideanSpace ℝ (Fin N), ℂ))
    (dR : Fin n → Fin N → Fin N → 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (ε : ℝ)
    (z : Fin n → WA (we (el L))) (v : Fin n → WA (we (m1 (el L)))) (j a : Fin n) :
    WA (we (mj (m1 (el L)) j)) :=
  (-(1 / 2) : ℂ) • ∑ c, (inc (mj_le _ j) (∑ c', inc (m1_le _) (Nh (rr _ κ) (dR a c c') (ε • z)) *
      rr _ κ c' (ε • v)) * inc (mj_mono (m1_le _) j) (dd (one_le_of he) j (rr _ κ c z)) +
    inc (mj_mono (m1_le _) j) (inc (mj_le _ j) (Nh (rr _ κ) (R a c) (ε • z))) *
      dd (one_le_m1 he) j (rr _ κ c v))

private theorem DA.smulR {w w' : Wt n} {k : Fin n} {f : WA w} {v : WA w'} (h : DA k f v) (c : ℝ) :
    DA k (c • f) (c • v) := by
  exact h.smul (c : ℂ)

/-- The derivatives of the coefficient functions. -/
private def IsD (R : Fin n → Fin N → 𝓢(EuclideanSpace ℝ (Fin N), ℂ))
    (dR : Fin n → Fin N → Fin N → 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) : Prop :=
  ∀ a c x, HasFDerivAt (R a c) (∑ c', (EuclideanSpace.proj c' :
    EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).smulRight (dR a c c' x)) x

variable {he : ∀ i, 2 ≤ el L i} {κ : Fin N → Fin n → ℂ}
  {R : Fin n → Fin N → 𝓢(EuclideanSpace ℝ (Fin N), ℂ)}
  {dR : Fin n → Fin N → Fin N → 𝓢(EuclideanSpace ℝ (Fin N), ℂ)}

private theorem DA_FF (hd : IsD R dR) (ε : ℝ) {k : Fin n} {z : Fin n → WA (we (el L))}
    {v : Fin n → WA (we (m1 (el L)))} (hz : ∀ b, DA k (z b) (v b)) (j a : Fin n) :
    DA k (FF he κ R ε z j a) (GG he κ R dR ε z v j a) := by
  refine DA.smul (DA.sum fun c _ => ?_) _
  refine DA.mul (mj_mono (m1_le _) j) ?_ (DA_dd _ _ (DA_rr κ c hz))
  have h1 := DA_Nh he κ (hd a c) (m1_le (el L)) (z := ε • z) (v := ε • v)
    fun b => (hz b).smulR ε
  exact DA_congr h1 (cf_inc _ _) (cf_inc _ _)

/-- The radial derivative of one summand of the fixed point equation. -/
private noncomputable def VV (he : ∀ i, 2 ≤ el L i) (κ : Fin N → Fin n → ℂ)
    (R : Fin n → Fin N → 𝓢(EuclideanSpace ℝ (Fin N), ℂ))
    (dR : Fin n → Fin N → Fin N → 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (ε : ℝ)
    (z : Fin n → WA (we (el L))) (v : Fin n → WA (we (m1 (el L)))) (k j a : Fin n) :
    WA (we (m1 (el L))) :=
  if j < k then UU (one_le_m1 he) j (GG he κ R dR ε z v j a)
  else if j = k then inc (m1_le_mj _ j) ((2 : ℂ) • Sn _ j (FF he κ R ε z j a) -
    Complex.I • dd (one_le_of he) j (UU (one_le_of he) j (FF he κ R ε z j a)))
  else inc (m1_le_mj _ k) (-(Complex.I • dd (one_le_of he) k
    (UU (one_le_of he) j (FF he κ R ε z j a))))

private theorem DA_VV (hd : IsD R dR) (ε : ℝ) {k : Fin n} {z : Fin n → WA (we (el L))}
    {v : Fin n → WA (we (m1 (el L)))} (hz : ∀ b, DA k (z b) (v b)) (j a : Fin n) :
    DA k (UU (one_le_of he) j (FF he κ R ε z j a)) (VV he κ R dR ε z v k j a) := by
  rw [VV]
  split_ifs with h1 h2
  · exact DA_UU_of_lt _ _ h1 (DA_FF hd ε hz j a)
  · subst h2
    exact DA_congr (DA_UU_self (one_le_of he) j _) (fun _ => rfl) (cf_inc _ _)
  · have h3 : k < j := lt_of_le_of_ne (not_lt.mp h1) fun h => h2 h.symm
    exact DA_congr (DA_UU_of_gt (one_le_of he) h3 _) (fun _ => rfl) (cf_inc _ _)

/-- The centre of the cube. -/
private noncomputable def ctr (n : ℕ) : Kub n := fun _ => ⟨1 / 2, by norm_num, by norm_num⟩

/-- Subtract the value at the centre. -/
private noncomputable def nz (w : Wt n) : WA w →L[ℂ] WA w :=
  ContinuousLinearMap.id ℂ _ - (ev (ctr n) 0).smulRight (1 : WA w)

private theorem nz_apply {w : Wt n} (f : WA w) : nz w f = f + (-(ev (ctr n) 0 f)) • (1 : WA w) := by
  rw [neg_smul, ← sub_eq_add_neg]
  rfl

private theorem ev_nz {w : Wt n} (f : WA w) : ev (ctr n) 0 (nz w f) = 0 := by
  rw [nz_apply, map_add, map_smul, ev_one, smul_eq_mul, mul_one, add_neg_cancel]

private theorem DA_nz {e e' : Fin n → ℕ} {k : Fin n} {f : WA (we e)} {v : WA (we e')}
    (h : DA k f v) :
    DA k (nz _ f) v := by
  have h1 : DA k (1 : WA (we e)) (0 : WA (we e')) := DA_of_hasDeriv fun s θ t _ => by
    simp only [ev_one, map_zero]
    exact hasDerivWithinAt_const _ _ _
  have h2 := h.add (h1.smul (-(ev (ctr n) 0 f)))
  rwa [smul_zero, add_zero, ← nz_apply] at h2

private theorem dd_nz {e : Fin n → ℕ} (h : ∀ i, 1 ≤ e i) (k : Fin n) (f : WA (we e)) :
    dd h k (nz _ f) = dd h k f := by
  have h1 : dd h k (1 : WA (we e)) = 0 := by
    refine cf_ext fun m => ?_
    have h2 : cf (1 : WA (we e)) m = if m = 0 then 1 else 0 := cf_mk _ (summable_one (we e)) m
    rw [cf_dd, cf_zero, h2]
    split_ifs with hm
    · rw [hm, Pi.zero_apply, Int.cast_zero, mul_zero]
      ext s
      simp
    · ext s
      simp
  rw [nz_apply, map_add, map_smul, h1, smul_zero, add_zero]

/-- The space of unknowns: the solution and its radial derivatives. -/
private abbrev YY (L : List (Fin n)) : Type :=
  (Fin n → WA (we (el L))) × (Fin n → Fin n → WA (we (m1 (el L))))

/-- The nonlinear part of the fixed point equation. -/
private noncomputable def Psi (he : ∀ i, 2 ≤ el L i) (κ : Fin N → Fin n → ℂ)
    (R : Fin n → Fin N → 𝓢(EuclideanSpace ℝ (Fin N), ℂ))
    (dR : Fin n → Fin N → Fin N → 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (p : ℝ × YY L) : YY L :=
  (fun a => nz _ (∑ j, UU (one_le_of he) j (FF he κ R p.1 p.2.1 j a)),
    fun k a => ∑ j, VV he κ R dR p.1 p.2.1 (p.2.2 k) k j a)

private theorem cdL {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z] (A : Y →L[ℂ] Z) {f : X → Y}
    (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 fun x => A (f x) := by
  exact (A.restrictScalars ℝ).contDiff.comp hf

private theorem contDiff_FF (j a : Fin n) :
    ContDiff ℝ 1 fun p : ℝ × YY L => FF he κ R p.1 p.2.1 j a := by
  have hz : ContDiff ℝ 1 fun p : ℝ × YY L => p.2.1 := contDiff_fst.comp contDiff_snd
  refine ContDiff.const_smul _ (ContDiff.sum fun c _ => ContDiff.mul (cdL _ ?_) (cdL _ ?_))
  · exact (contDiff_Nh he (Rl_rr κ) (R a c)).comp (contDiff_fst.smul hz)
  · exact (rr _ κ c).contDiff.comp hz

private theorem contDiff_GG (k j a : Fin n) :
    ContDiff ℝ 1 fun p : ℝ × YY L => GG he κ R dR p.1 p.2.1 (p.2.2 k) j a := by
  have hz : ContDiff ℝ 1 fun p : ℝ × YY L => p.2.1 := contDiff_fst.comp contDiff_snd
  have hv : ContDiff ℝ 1 fun p : ℝ × YY L => p.2.2 k :=
    (contDiff_apply ℝ _ k).comp (contDiff_snd.comp contDiff_snd)
  refine ContDiff.const_smul _ (ContDiff.sum fun c _ => ContDiff.add (ContDiff.mul (cdL _
    (ContDiff.sum fun c' _ => ContDiff.mul (cdL _ ?_) ?_)) (cdL _ (cdL _ ?_)))
    (ContDiff.mul (cdL _ (cdL _ ?_)) (cdL _ ?_)))
  · exact (contDiff_Nh he (Rl_rr κ) (dR a c c')).comp (contDiff_fst.smul hz)
  · exact (rr _ κ c').contDiff.comp (contDiff_fst.smul hv)
  · exact (rr _ κ c).contDiff.comp hz
  · exact (contDiff_Nh he (Rl_rr κ) (R a c)).comp (contDiff_fst.smul hz)
  · exact (rr _ κ c).contDiff.comp hv

private theorem contDiff_Psi : ContDiff ℝ 1 (Psi he κ R dR) := by
  refine ContDiff.prodMk (contDiff_pi.mpr fun a => cdL _ (ContDiff.sum fun j _ =>
    cdL _ (contDiff_FF j a))) (contDiff_pi.mpr fun k => contDiff_pi.mpr fun a =>
      ContDiff.sum fun j _ => ?_)
  unfold VV
  split_ifs
  · exact cdL _ (contDiff_GG k j a)
  · exact cdL _ (((cdL _ (contDiff_FF j a)).const_smul _).sub
      ((cdL _ (cdL _ (contDiff_FF j a))).const_smul _))
  · exact cdL _ ((cdL _ (cdL _ (contDiff_FF j a))).const_smul _).neg

private theorem Nh_zero (he : ∀ i, 2 ≤ el L i) (κ : Fin N → Fin n → ℂ)
    {h : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)} (h0 : h 0 = 0) : Nh (rr (we (el L)) κ) h 0 = 0 := by
  refine ev_ext fun s θ => ?_
  rw [ev_Nh he (Rl_rr κ)]
  simp only [map_zero, Complex.zero_re]
  exact h0

private theorem Psi_zero (hR : ∀ a c, R a c 0 = 0) (y : YY L) : Psi he κ R dR (0, y) = 0 := by
  have h1 (j a : Fin n) : FF he κ R 0 y.1 j a = 0 := by
    simp only [FF, zero_smul, Nh_zero he κ (hR a _), map_zero, zero_mul, Finset.sum_const_zero,
      smul_zero]
  have h2 (k j a : Fin n) : GG he κ R dR 0 y.1 (y.2 k) j a = 0 := by
    simp only [GG, zero_smul, Nh_zero he κ (hR a _), map_zero, zero_mul, mul_zero,
      Finset.sum_const_zero, smul_zero, add_zero]
  have h3 (k j a : Fin n) : VV he κ R dR 0 y.1 (y.2 k) k j a = 0 := by
    simp only [VV, h1, h2, map_zero, smul_zero, sub_zero, neg_zero, ite_self]
  simp only [Psi, h1, h3, map_zero, Finset.sum_const_zero]
  rfl

/-- The integrated system has solutions near the unperturbed one for small parameters. -/
private theorem exists_sol (hR : ∀ a c, R a c 0 = 0) (hd : IsD R dR) {z₀ : Fin n → WA (we (el L))}
    {v₀ : Fin n → Fin n → WA (we (m1 (el L)))} (h₀ : ∀ k a, DA k (z₀ a) (v₀ k a)) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ ε in 𝓝 (0 : ℝ), ∃ (z : Fin n → WA (we (el L)))
      (v : Fin n → Fin n → WA (we (m1 (el L)))), (∀ k a, DA k (z a) (v k a)) ∧
      (∀ a, z₀ a + nz _ (∑ j, UU (one_le_of he) j (FF he κ R ε z j a)) = z a) ∧
      (∀ k a, v₀ k a + ∑ j, VV he κ R dR ε z (v k) k j a = v k a) ∧ ‖z - z₀‖ ≤ δ ∧
      ‖v - v₀‖ ≤ δ := by
  have hC : IsClosed {y : YY L | ∀ k a, DA k (y.1 a) (y.2 k a)} := by
    simp only [ofPred_forall]
    refine isClosed_iInter fun k => isClosed_iInter fun a => ?_
    have h1 : Continuous fun y : YY L => (y.1 a, y.2 k a) := by fun_prop
    exact (isClosed_DA k).preimage h1
  have h := exists_fixed (contDiff_Psi (he := he) (κ := κ) (R := R) (dR := dR)) (Psi_zero hR) hC
    (y₀ := (z₀, v₀)) h₀ (fun ε y hy k a => ?_) hδ
  · filter_upwards [h] with ε hε
    obtain ⟨y, hy, hfix, hn⟩ := hε
    exact ⟨y.1, y.2, hy, fun a => congrFun (congrArg Prod.fst hfix) a,
      fun k a => congrFun (congrFun (congrArg Prod.snd hfix) k) a,
      (norm_fst_le (y - (z₀, v₀))).trans hn, (norm_snd_le (y - (z₀, v₀))).trans hn⟩
  · exact (h₀ k a).add (DA_nz (DA.sum fun j _ => DA_VV hd ε (hy k) j a))

end

/-! ### The defects of the equations and their commutators -/

section

open scoped FourierTransform SchwartzMap

variable {n N : ℕ} {L : List (Fin n)} {w w' : Wt n}

private theorem cf_Sn_smul {f : WA w} {g : WA w'} (c : (Fin n → ℤ) → ℂ)
    (h : ∀ m, cf g m = c m • cf f m) :
    ∀ k, k ≤ n → ∀ m, cf (Sn w' k g) m = c m • cf (Sn w k f) m := by
  intro k
  induction k with
  | zero => exact fun _ m => h m
  | succ k ih =>
    intro hk m
    rw [Sn_succ hk, Sn_succ hk, cf_Ss, cf_Ss, ih (by omega), map_smul]

private theorem cf_UU {e : Fin n → ℕ} (h : ∀ i, 1 ≤ e i) (j : Fin n) (f : WA (we (mj e j)))
    (m : Fin n → ℤ) : cf (UU h j f) m = TK j (m j) (cf (Sn _ j f) m) := by
  rw [UU_apply, cf_TT]

private theorem cf_neg (f : WA w) (m : Fin n → ℤ) : cf (-f) m = -cf f m := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← cf_add, neg_add_cancel, cf_zero]

private theorem cf_sub (f g : WA w) (m : Fin n → ℤ) : cf (f - g) m = cf f m - cf g m := by
  rw [sub_eq_add_neg, cf_add, cf_neg, sub_eq_add_neg]

/-- Twice lowered exponents. -/
private abbrev m2 (e : Fin n → ℕ) : Fin n → ℕ := m1 (m1 e)

private theorem m2_le (e : Fin n → ℕ) : m2 e ≤ e := (m1_le _).trans (m1_le _)

private theorem m2_le_mj (e : Fin n → ℕ) (j : Fin n) : m2 e ≤ mj e j := (m1_le _).trans
    (m1_le_mj _ _)

private theorem m2_le_mj1 (e : Fin n → ℕ) (j : Fin n) : m2 e ≤ mj (m1 e) j := m1_le_mj _ _

private theorem mj_m2_le (e : Fin n → ℕ) (j k : Fin n) : mj (m2 e) j ≤ mj (mj e j) k := by
  intro i
  change e i - 1 - 1 - (Pi.single j 1 : Fin n → ℕ) i ≤
    e i - (Pi.single j 1 : Fin n → ℕ) i - (Pi.single k 1 : Fin n → ℕ) i
  have h : (Pi.single k 1 : Fin n → ℕ) i ≤ 1 := by
    by_cases h : i = k
    · rw [h, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h]
      exact Nat.zero_le _
  omega

private theorem two_of {e : Fin n → ℕ} (h : ∀ i, 3 ≤ e i) (i : Fin n) : 2 ≤ e i := by
  have := h i
  omega

private theorem two_m1 {e : Fin n → ℕ} (h : ∀ i, 3 ≤ e i) (i : Fin n) : 2 ≤ m1 e i := by
  have := h i
  change 2 ≤ e i - 1
  omega

private theorem one_mj {e : Fin n → ℕ} (h : ∀ i, 3 ≤ e i) (j i : Fin n) : 1 ≤ mj e j i := by
  have := h i
  have h2 : m1 e i ≤ mj e j i := m1_le_mj e j i
  have h4 : m1 e i = e i - 1 := rfl
  omega

variable (h3 : ∀ i, 3 ≤ el L i) (κ : Fin N → Fin n → ℂ)
  (R : Fin n → Fin N → 𝓢(EuclideanSpace ℝ (Fin N), ℂ))
  (dR : Fin n → Fin N → Fin N → 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (ε : ℝ)
  (z : Fin n → WA (we (el L))) (v : Fin n → Fin n → WA (we (m1 (el L))))

/-- The defect of the `k`-th equation. -/
private noncomputable def EE (k a : Fin n) : WA (we (m2 (el L))) :=
  inc (m1_le _) (v k a) + Complex.I • inc (m2_le_mj _ k) (dd (one_le_of (two_of h3)) k (z a)) -
    (2 : ℂ) • inc (m2_le_mj _ k) (FF (two_of h3) κ R ε z k a)

/-- The commutator term of two equations. -/
private noncomputable def KK (k j a : Fin n) : WA (we (mj (m2 (el L)) j)) :=
  inc (mj_mono (m1_le _) j) (GG (two_of h3) κ R dR ε z (v k) j a) +
    Complex.I • inc (mj_m2_le _ j k) (dd (one_mj h3 j) k (FF (two_of h3) κ R ε z j a)) -
    (inc ((mj_le _ _).trans (m2_le_mj1 _ k)) (GG (two_of h3) κ R dR ε z (v j) k a) +
      Complex.I • dd (one_le_m1 (two_m1 h3)) j (inc (m2_le_mj _ k) (FF (two_of h3) κ R ε z k a)))

variable {h3 κ R dR ε z v}

/-- One summand of the defect. -/
private theorem summand (k j a : Fin n) :
    inc (m1_le _) (VV (two_of h3) κ R dR ε z (v k) k j a) +
      Complex.I • inc (m2_le_mj _ k) (dd (one_le_of (two_of h3)) k
        (UU (one_le_of (two_of h3)) j (FF (two_of h3) κ R ε z j a))) =
    (if j < k then UU (one_le_m1 (two_m1 h3)) j
      (inc (mj_mono (m1_le _) j) (GG (two_of h3) κ R dR ε z (v k) j a) +
        Complex.I • inc (mj_m2_le _ j k) (dd (one_mj h3 j) k (FF (two_of h3) κ R ε z j a)))
      else 0) +
    if j = k then (2 : ℂ) • Sn _ k (inc (m2_le_mj _ k) (FF (two_of h3) κ R ε z k a)) else 0 := by
  refine cf_ext fun m => ?_
  rw [VV]
  by_cases h1 : j < k
  · have h2 : j ≠ k := h1.ne
    simp only [ite_eq_left h1, ite_eq_right h2, add_zero, map_add, map_smul, cf_add, cf_smul,
      cf_inc, cf_dd,
      cf_UU]
    congr 1
    · rw [cf_Sn_congr (fun m => cf_inc (mj_mono (m1_le _) j) _ m) j j.2.le]
    · rw [cf_Sn_smul (w := we (mj (el L) j)) (f := FF (two_of h3) κ R ε z j a)
        (g := inc (mj_m2_le _ j k) (dd (one_mj h3 j) k (FF (two_of h3) κ R ε z j a)))
        (fun m => Complex.I * (m k : ℂ)) (fun m => by rw [cf_inc, cf_dd]) j j.2.le, map_smul]
  · by_cases h2 : j = k
    · subst h2
      simp only [lt_irrefl, ite_false, ite_true, zero_add, cf_add, cf_smul, cf_inc, cf_sub]
      rw [cf_Sn_congr (fun m => cf_inc (m2_le_mj (el L) j) _ m) j j.2.le, sub_add_cancel]
    · simp only [ite_eq_right h1, ite_eq_right h2, add_zero, cf_add, cf_smul, cf_inc, cf_neg,
        cf_zero,
        neg_add_cancel]

/-- The defect of an equation in terms of the commutators with the previous ones. -/
private theorem EE_eq (hd : IsD R dR) (hz : ∀ k a, DA k (z a) (v k a)) {z₀ : Fin n → WA (we (el L))}
    {v₀ : Fin n → Fin n → WA (we (m1 (el L)))}
    (h₀ : ∀ k a, v₀ k a =
      -(Complex.I • inc (m1_le_mj _ k) (dd (one_le_of (two_of h3)) k (z₀ a))))
    (h1 : ∀ a, z₀ a + nz _ (∑ j, UU (one_le_of (two_of h3)) j (FF (two_of h3) κ R ε z j a)) = z a)
    (h2 : ∀ k a, v₀ k a + ∑ j, VV (two_of h3) κ R dR ε z (v k) k j a = v k a) (k a : Fin n) :
    EE h3 κ R ε z v k a = ∑ j, if j < k then
      UU (one_le_m1 (two_m1 h3)) j (KK h3 κ R dR ε z v k j a) else 0 := by
  have hh := homotopy (one_le_m1 (two_m1 h3)) (f := inc (m2_le_mj _ k) (FF (two_of h3) κ R ε z k a))
    (v := fun j => inc ((mj_le _ _).trans (m2_le_mj1 _ k)) (GG (two_of h3) κ R dR ε z (v j) k a))
    k k.2.le fun j _ => DA_congr (DA_FF hd ε (hz j) k a) (cf_inc _ _) (cf_inc _ _)
  have h4 : inc (m1_le _) (v₀ k a) + Complex.I • inc (m2_le_mj _ k)
      (dd (one_le_of (two_of h3)) k (z₀ a)) = 0 := by
    refine cf_ext fun m => ?_
    rw [h₀]
    simp only [cf_add, cf_inc, cf_neg, cf_smul, neg_add_cancel, cf_zero]
  have h5 : inc (m1_le _) (v k a) + Complex.I • inc (m2_le_mj _ k)
      (dd (one_le_of (two_of h3)) k (z a)) =
      ∑ j, (inc (m1_le _) (VV (two_of h3) κ R dR ε z (v k) k j a) +
      Complex.I • inc (m2_le_mj _ k) (dd (one_le_of (two_of h3)) k
        (UU (one_le_of (two_of h3)) j (FF (two_of h3) κ R ε z j a)))) := by
    have h1' : dd (one_le_of (two_of h3)) k (z a) = dd (one_le_of (two_of h3)) k (z₀ a) +
        ∑ j, dd (one_le_of (two_of h3)) k
          (UU (one_le_of (two_of h3)) j (FF (two_of h3) κ R ε z j a)) := by
      rw [← h1 a, map_add, dd_nz, map_sum]
    rw [← h2 k a, h1', Finset.sum_add_distrib, ← Finset.smul_sum]
    simp only [map_add, map_sum, smul_add]
    rw [add_add_add_comm, h4, zero_add]
  rw [EE, h5, Finset.sum_congr rfl fun j _ => summand (h3 := h3) k j a, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [add_sub_assoc, ← smul_sub, ← neg_sub, hh, smul_neg, Finset.smul_sum, ← sub_eq_add_neg,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j < k
  · have hj' : (j : ℕ) < k := hj
    rw [ite_eq_left hj, ite_eq_left hj', ite_eq_left hj, map_smul, smul_smul, KK, map_sub]
    norm_num
  · have hj' : ¬(j : ℕ) < k := hj
    rw [ite_eq_right hj, ite_eq_right hj', ite_eq_right hj, smul_zero, sub_zero]

end

/-! ### The local geometric data and pointwise formulas -/

section

open scoped FourierTransform SchwartzMap

variable {n N : ℕ} {L : List (Fin n)} {w w' : Wt n}

/-- The real vector with the given complex coordinates. -/
private noncomputable def Vk (κ : Fin N → Fin n → ℂ) : (Fin n → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 fun c => 2 * ∑ b, (κ c b * z b).re
      map_add' := fun z z' => by
        ext c
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r z => by
        ext c
        simp only [Pi.smul_apply, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Complex.real_smul,
          mul_left_comm _ (r : ℂ), Complex.re_ofReal_mul, ← Finset.mul_sum]
        ring }

private theorem Vk_apply (κ : Fin N → Fin n → ℂ) (z : Fin n → ℂ) (c : Fin N) :
    Vk κ z c = 2 * ∑ b, (κ c b * z b).re := by
  rfl

private theorem ev_rr' (κ : Fin N → Fin n → ℂ) (c : Fin N) (z : Fin n → WA w) (s : Kub n)
    (θ : Fin n → ℝ) : ev s θ (rr w κ c z) = ((Vk κ (fun b => ev s θ (z b)) c : ℝ) : ℂ) := by
  rw [ev_rr, Vk_apply]

private theorem dd_rr {e : Fin n → ℕ} (h : ∀ i, 1 ≤ e i) (κ : Fin N → Fin n → ℂ) (c : Fin N)
    (j : Fin n)
    (z : Fin n → WA (we e)) : dd h j (rr _ κ c z) = rr _ κ c fun b => dd h j (z b) := by
  refine cf_ext fun m => ?_
  rw [cf_dd, cf_rr, cf_rr, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ext s
  simp [cf_dd]
  ring

/-- The local data: an almost complex structure with vanishing torsion near the origin, and the
coefficient functions it defines. -/
private structure Geo (κ : Fin N → Fin n → ℂ) (R : Fin n → Fin N → 𝓢(EuclideanSpace ℝ (Fin N), ℂ))
    (dR : Fin n → Fin N → Fin N → 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) where
  /-- The structure. -/
  J : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)
  /-- Its derivative. -/
  dJ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →L[ℝ]
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)
  /-- The structure at the origin. -/
  J0 : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)
  /-- The complex coordinates. -/
  Φ : Fin n → EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ
  /-- The radius of validity. -/
  r : ℝ
  r_pos : 0 < r
  hJ : ∀ x, ‖x‖ < r → HasFDerivAt J (dJ x) x
  sq : ∀ x, ‖x‖ < r → ∀ y, J x (J x y) = -y
  tor : ∀ x, ‖x‖ < r → ∀ y y', dJ x (J x y) y' - dJ x (J x y') y + J x (dJ x y' y) -
    J x (dJ x y y') = 0
  hR : ∀ x, ‖x‖ < r → ∀ a (y : EuclideanSpace ℝ (Fin N)),
    ∑ c, R a c x * ((y c : ℝ) : ℂ) = Φ a (J x y - J0 y)
  hdR : ∀ x, ‖x‖ < r → ∀ a (y y' : EuclideanSpace ℝ (Fin N)),
    ∑ c, (∑ c', dR a c c' x * ((y' c' : ℝ) : ℂ)) * ((y c : ℝ) : ℂ) = Φ a (dJ x y' y)
  hΦ : ∀ a y, Φ a (J0 y) = Complex.I * Φ a y
  left : ∀ (z : Fin n → ℂ) a, Φ a (Vk κ z) = z a
  right : ∀ y, Vk κ (fun a => Φ a y) = y

/-- The product rule for a matrix valued function along curves. -/
private theorem hasDerivAt_app {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : E → E →L[ℝ] E}
    {D : E →L[ℝ] E →L[ℝ] E} {x : E} (h : HasFDerivAt J D x) {X Y : ℝ → E} {X' Y' : E} {t : ℝ}
    (hx : X t = x) (hX : HasDerivAt X X' t) (hY : HasDerivAt Y Y' t) :
    HasDerivAt (fun t => J (X t) (Y t)) (D X' (Y t) + J x Y') t := by
  subst hx
  exact (h.comp_hasDerivAt t hX).clm_apply hY

/-- The product rule along coordinate lines. -/
private theorem Geo.hasDerivAt {κ : Fin N → Fin n → ℂ}
    {R : Fin n → Fin N → 𝓢(EuclideanSpace ℝ (Fin N), ℂ)}
    {dR : Fin n → Fin N → Fin N → 𝓢(EuclideanSpace ℝ (Fin N), ℂ)} (G : Geo κ R dR) {ε : ℝ}
    {k : Fin n} {θ : Fin n → ℝ} (X Y : (Fin n → ℝ) → EuclideanSpace ℝ (Fin N))
    {X' Y' : EuclideanSpace ℝ (Fin N)} (hsm : ‖ε • X θ‖ < G.r)
    (hX : HasDerivAt (fun t => X (Function.update θ k t)) X' (θ k))
    (hY : HasDerivAt (fun t => Y (Function.update θ k t)) Y' (θ k)) :
    HasDerivAt (fun t => G.J (ε • X (Function.update θ k t)) (Y (Function.update θ k t)))
      (G.dJ (ε • X θ) (ε • X') (Y θ) + G.J (ε • X θ) Y') (θ k) := by
  have h1 := hasDerivAt_app (G.hJ _ hsm) (X := fun t => ε • X (Function.update θ k t))
    (Y := fun t => Y (Function.update θ k t)) (by rw [Function.update_eq_self])
    (hX.const_smul ε) hY
  rwa [Function.update_eq_self] at h1

variable (h3 : ∀ i, 3 ≤ el L i) {κ : Fin N → Fin n → ℂ}
  {R : Fin n → Fin N → 𝓢(EuclideanSpace ℝ (Fin N), ℂ)}
  {dR : Fin n → Fin N → Fin N → 𝓢(EuclideanSpace ℝ (Fin N), ℂ)} {ε : ℝ}
  {z : Fin n → WA (we (el L))} {v : Fin n → Fin n → WA (we (m1 (el L)))}

/-- The linearised right side, applied to a defect. -/
private noncomputable def HH (κ : Fin N → Fin n → ℂ)
    (R : Fin n → Fin N → 𝓢(EuclideanSpace ℝ (Fin N), ℂ))
    (dR : Fin n → Fin N → Fin N → 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (ε : ℝ)
    (z : Fin n → WA (we (el L))) (E : Fin n → WA (we (m2 (el L)))) (j a : Fin n) :
    WA (we (mj (m2 (el L)) j)) :=
  (-(1 / 2) : ℂ) • ∑ c, (inc ((mj_le _ j).trans (m2_le _)) (Nh (rr _ κ) (R a c) (ε • z)) *
      dd (one_le_m1 (two_m1 h3)) j (rr _ κ c E) +
    inc (mj_le _ j) (∑ c', inc (m2_le _) (Nh (rr _ κ) (dR a c c') (ε • z)) *
      rr _ κ c' (ε • E)) * inc (mj_mono (m2_le _) j) (dd (one_le_of (two_of h3)) j (rr _ κ c z)))

private theorem hasDerivAt_Vk (κ : Fin N → Fin n → ℂ) {e : Fin n → ℕ} (h : ∀ i, 1 ≤ e i) (j : Fin n)
    (z : Fin n → WA (we e)) (s : Kub n) (θ : Fin n → ℝ) :
    HasDerivAt (fun t => Vk κ fun b => ev s (Function.update θ j t) (z b))
      (Vk κ fun b => ev s θ (dd h j (z b))) (θ j) := by
  exact (Vk κ).hasFDerivAt.comp_hasDerivAt (θ j)
    (hasDerivAt_pi.mpr fun b => hasDerivAt_dd h j (z b) s θ)

private theorem dd_unique {e : Fin n → ℕ} (h : ∀ i, 1 ≤ e i) {j : Fin n} {f : WA (we e)} {s : Kub n}
    {θ : Fin n → ℝ} {c : ℂ} (hf : HasDerivAt (fun t => ev s (Function.update θ j t) f) c (θ j)) :
    ev s θ (dd h j f) = c := by
  exact (hasDerivAt_dd h j f s θ).unique hf

private theorem ev_smulR (r : ℝ) (f : WA w) (s : Kub n) (θ : Fin n → ℝ) :
    ev s θ (r • f) = (r : ℂ) * ev s θ f := by
  exact (ev s θ).map_smul (r : ℂ) f

section pointwise

variable (G : Geo κ R dR) (hsm : ∀ s θ, ‖ε • Vk κ fun b => ev s θ (z b)‖ < G.r)

include h3 hsm

omit hsm in
private theorem ev_Nh' (h : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (s : Kub n) (θ : Fin n → ℝ) :
    ev s θ (Nh (rr _ κ) h (ε • z)) = h (ε • Vk κ fun b => ev s θ (z b)) := by
  rw [ev_Nh (two_of h3) (Rl_rr κ)]
  congr 1
  ext c
  change (ev s θ (rr _ κ c (ε • z))).re = _
  rw [map_smul, ev_smulR, ev_rr']
  simp

private theorem ev_FF (j a : Fin n) (s : Kub n) (θ : Fin n → ℝ) :
    ev s θ (FF (two_of h3) κ R ε z j a) = (-(1 / 2) : ℂ) *
      G.Φ a (G.J (ε • Vk κ fun b => ev s θ (z b))
        (Vk κ fun b => ev s θ (dd (one_le_of (two_of h3)) j (z b))) -
        G.J0 (Vk κ fun b => ev s θ (dd (one_le_of (two_of h3)) j (z b)))) := by
  rw [FF, map_smul, smul_eq_mul, map_sum, ← G.hR _ (hsm s θ)]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ev_mul, ev_inc, ev_Nh' h3, dd_rr, ev_rr']

private theorem ev_GG (V : Fin n → WA (we (m1 (el L)))) (j a : Fin n) (s : Kub n) (θ : Fin n → ℝ) :
    ev s θ (GG (two_of h3) κ R dR ε z V j a) = (-(1 / 2) : ℂ) *
      (G.Φ a (G.dJ (ε • Vk κ fun b => ev s θ (z b)) (ε • Vk κ fun b => ev s θ (V b))
        (Vk κ fun b => ev s θ (dd (one_le_of (two_of h3)) j (z b)))) +
      G.Φ a (G.J (ε • Vk κ fun b => ev s θ (z b))
        (Vk κ fun b => ev s θ (dd (one_le_m1 (two_of h3)) j (V b))) -
        G.J0 (Vk κ fun b => ev s θ (dd (one_le_m1 (two_of h3)) j (V b))))) := by
  rw [GG, map_smul, smul_eq_mul, map_sum, ← G.hR _ (hsm s θ), ← G.hdR _ (hsm s θ),
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [map_add, ev_mul, ev_inc, ev_Nh' h3, dd_rr, ev_rr', map_sum, map_smul,
    ev_smulR]
  simp

private theorem ev_HH (E : Fin n → WA (we (m2 (el L)))) (j a : Fin n) (s : Kub n) (θ : Fin n → ℝ) :
    ev s θ (HH h3 κ R dR ε z E j a) = (-(1 / 2) : ℂ) *
      (G.Φ a (G.J (ε • Vk κ fun b => ev s θ (z b))
        (Vk κ fun b => ev s θ (dd (one_le_m1 (two_m1 h3)) j (E b))) -
        G.J0 (Vk κ fun b => ev s θ (dd (one_le_m1 (two_m1 h3)) j (E b)))) +
      G.Φ a (G.dJ (ε • Vk κ fun b => ev s θ (z b)) (ε • Vk κ fun b => ev s θ (E b))
        (Vk κ fun b => ev s θ (dd (one_le_of (two_of h3)) j (z b))))) := by
  rw [HH, map_smul, smul_eq_mul, map_sum, ← G.hR _ (hsm s θ), ← G.hdR _ (hsm s θ),
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [map_add, ev_mul, ev_inc, ev_Nh' h3, dd_rr, ev_rr', map_sum, map_smul,
    ev_smulR]
  simp

private theorem ev_EE (k a : Fin n) (s : Kub n) (θ : Fin n → ℝ) :
    ev s θ (EE h3 κ R ε z v k a) = G.Φ a ((Vk κ fun b => ev s θ (v k b)) +
      G.J (ε • Vk κ fun b => ev s θ (z b))
        (Vk κ fun b => ev s θ (dd (one_le_of (two_of h3)) k (z b)))) := by
  simp only [EE, map_sub, map_add, map_smul, ev_inc, ev_FF h3 G hsm, smul_eq_mul, G.hΦ, G.left]
  ring

/-- The angular derivative of the right side of an equation. -/
private theorem ev_dd_FF (j k a : Fin n) (s : Kub n) (θ : Fin n → ℝ) :
    ev s θ (dd (one_mj h3 j) k (FF (two_of h3) κ R ε z j a)) = (-(1 / 2) : ℂ) *
      G.Φ a (G.dJ (ε • Vk κ fun b => ev s θ (z b))
        (ε • Vk κ fun b => ev s θ (dd (one_le_of (two_of h3)) k (z b)))
        (Vk κ fun b => ev s θ (dd (one_le_of (two_of h3)) j (z b))) +
      (G.J (ε • Vk κ fun b => ev s θ (z b)) (Vk κ fun b => ev s θ
          (dd (one_mj h3 j) k (dd (one_le_of (two_of h3)) j (z b)))) -
        G.J0 (Vk κ fun b => ev s θ
          (dd (one_mj h3 j) k (dd (one_le_of (two_of h3)) j (z b)))))) := by
  refine dd_unique _ ?_
  simp only [ev_FF h3 G hsm]
  refine HasDerivAt.const_mul _ ((G.Φ a).hasFDerivAt.comp_hasDerivAt (θ k) ?_)
  have h1 := hasDerivAt_Vk κ (one_le_of (two_of h3)) k z s θ
  have h2 := hasDerivAt_Vk κ (one_mj h3 j) k (fun b => dd (one_le_of (two_of h3)) j (z b)) s θ
  have h4 := G.hasDerivAt (fun θ => Vk κ fun b => ev s θ (z b))
    (fun θ => Vk κ fun b => ev s θ (dd (one_le_of (two_of h3)) j (z b))) (hsm s θ) h1 h2
  exact (h4.sub (G.J0.hasFDerivAt.comp_hasDerivAt (θ k) h2)).congr_deriv (add_sub_assoc _ _ _)

end pointwise

end

/-! ### Vanishing torsion makes the defects vanish -/

section

open scoped FourierTransform SchwartzMap

variable {n N : ℕ} {L : List (Fin n)} (h3 : ∀ i, 3 ≤ el L i) {κ : Fin N → Fin n → ℂ}
  {R : Fin n → Fin N → 𝓢(EuclideanSpace ℝ (Fin N), ℂ)}
  {dR : Fin n → Fin N → Fin N → 𝓢(EuclideanSpace ℝ (Fin N), ℂ)} {ε : ℝ}
  {z : Fin n → WA (we (el L))} {v : Fin n → Fin n → WA (we (m1 (el L)))}

private theorem ev_congr {w w' : Wt n} {f : WA w} {g : WA w'} (h : ∀ m, cf f m = cf g m) (s : Kub n)
    (θ : Fin n → ℝ) : ev s θ f = ev s θ g := by
  simp only [ev_apply, h]

/-- The commutator with a solved equation is the linearised right side of the defect. -/
private theorem KK_eq (G : Geo κ R dR) (hsm : ∀ s θ, ‖ε • Vk κ fun b => ev s θ (z b)‖ < G.r)
    {j k : Fin n}
    (hj : ∀ a, EE h3 κ R ε z v j a = 0) (a : Fin n) :
    KK h3 κ R dR ε z v k j a = HH h3 κ R dR ε z (EE h3 κ R ε z v k) j a := by
  refine ev_ext fun s θ => ?_
  have hE (i : Fin n) (s : Kub n) (θ : Fin n → ℝ) :
      (Vk κ fun b => ev s θ (EE h3 κ R ε z v i b)) = (Vk κ fun b => ev s θ (v i b)) +
        G.J (ε • Vk κ fun b => ev s θ (z b))
          (Vk κ fun b => ev s θ (dd (one_le_of (two_of h3)) i (z b))) := by
    simp only [ev_EE h3 G hsm]
    exact G.right _
  have hq (θ : Fin n → ℝ) : (Vk κ fun b => ev s θ (v j b)) =
      -(G.J (ε • Vk κ fun b => ev s θ (z b))
        (Vk κ fun b => ev s θ (dd (one_le_of (two_of h3)) j (z b)))) := by
    refine eq_neg_of_add_eq_zero_left ?_
    rw [← hE j s θ]
    simp only [hj, map_zero]
    exact (Vk κ).map_zero
  have hder (i l : Fin n) : HasDerivAt (fun t => G.J (ε • Vk κ fun b =>
      ev s (Function.update θ i t) (z b)) (Vk κ fun b => ev s (Function.update θ i t)
        (dd (one_le_of (two_of h3)) l (z b))))
      (G.dJ (ε • Vk κ fun b => ev s θ (z b))
        (ε • Vk κ fun b => ev s θ (dd (one_le_of (two_of h3)) i (z b)))
        (Vk κ fun b => ev s θ (dd (one_le_of (two_of h3)) l (z b))) +
      G.J (ε • Vk κ fun b => ev s θ (z b)) (Vk κ fun b => ev s θ
        (dd (one_mj h3 l) i (dd (one_le_of (two_of h3)) l (z b))))) (θ i) := by
    exact G.hasDerivAt (fun θ => Vk κ fun b => ev s θ (z b))
      (fun θ => Vk κ fun b => ev s θ (dd (one_le_of (two_of h3)) l (z b))) (hsm s θ)
      (hasDerivAt_Vk κ (one_le_of (two_of h3)) i z s θ)
      (hasDerivAt_Vk κ (one_mj h3 l) i (fun b => dd (one_le_of (two_of h3)) l (z b)) s θ)
  have hsymm : (Vk κ fun b => ev s θ (dd (one_mj h3 k) j (dd (one_le_of (two_of h3)) k (z b)))) =
      Vk κ fun b => ev s θ (dd (one_mj h3 j) k (dd (one_le_of (two_of h3)) j (z b))) := by
    congr 1
    funext b
    refine ev_congr (fun m => ?_) s θ
    simp only [cf_dd, smul_smul]
    congr 1
    ring
  have hqk := hasDerivAt_Vk κ (one_le_m1 (two_of h3)) k (v j) s θ
  simp only [hq] at hqk
  replace hqk := hqk.unique (hder k j).neg
  have hEj := hasDerivAt_Vk κ (one_le_m1 (two_m1 h3)) j (EE h3 κ R ε z v k) s θ
  simp only [hE] at hEj
  replace hEj := hEj.unique
    ((hasDerivAt_Vk κ (one_le_m1 (two_of h3)) j (v k) s θ).add (hder j k))
  have hFF : ev s θ (dd (one_le_m1 (two_m1 h3)) j (inc (m2_le_mj _ k)
      (FF (two_of h3) κ R ε z k a))) =
      ev s θ (dd (one_mj h3 k) j (FF (two_of h3) κ R ε z k a)) :=
    ev_congr (fun m => by simp only [cf_dd, cf_inc]) s θ
  have ht := congrArg (G.Φ a) (G.tor _ (hsm s θ)
    (Vk κ fun b => ev s θ (dd (one_le_of (two_of h3)) j (z b)))
    (Vk κ fun b => ev s θ (dd (one_le_of (two_of h3)) k (z b))))
  simp only [KK, map_add, map_sub, map_smul, ev_inc, hFF, ev_GG h3 G hsm, ev_dd_FF h3 G hsm,
    ev_HH h3 G hsm, smul_eq_mul]
  rw [hqk, hEj, hq, hE k s θ, hsymm]
  simp only [map_add, map_sub, map_neg, map_smul, map_zero, add_apply,
    smul_apply, neg_apply, smul_add, smul_neg,
    Complex.real_smul, G.hΦ] at ht ⊢
  linear_combination (-(1 / 2) * (ε : ℂ)) * ht

/-- A bound for the linearised right side with small coefficients. -/
private theorem norm_HH_le (κ : Fin N → Fin n → ℂ)
    (R : Fin n → Fin N → 𝓢(EuclideanSpace ℝ (Fin N), ℂ))
    (dR : Fin n → Fin N → Fin N → 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (η ε : ℝ) (z : Fin n → WA (we (el L))), ‖z‖ ≤ M → |ε| ≤ η →
      (∀ a c, ‖Nh (rr _ κ) (R a c) (ε • z)‖ ≤ η) →
      (∀ a c c', ‖Nh (rr _ κ) (dR a c c') (ε • z)‖ ≤ M) →
      ∀ (E : Fin n → WA (we (m2 (el L)))) (j a : Fin n),
        ‖UU (one_le_m1 (two_m1 h3)) j (HH h3 κ R dR ε z E j a)‖ ≤ C * η * ‖E‖ := by
  let U : Fin n → ℝ := fun j => ‖UU (one_le_m1 (two_m1 h3)) j‖
  let A : Fin n → ℝ := fun j => ‖inc ((mj_le (m2 (el L)) j).trans (m2_le (el L)))‖
  let B : Fin n → ℝ := fun j => ‖dd (one_le_m1 (two_m1 h3)) j‖
  let P : Fin N → ℝ := fun c => ‖rr (we (m2 (el L))) κ c‖
  let Q : Fin N → ℝ := fun c => ‖rr (we (el L)) κ c‖
  let I1 : Fin n → ℝ := fun j => ‖inc (mj_le (m2 (el L)) j)‖
  let I2 : ℝ := ‖inc (m2_le (el L))‖
  let I3 : Fin n → ℝ := fun j => ‖inc (mj_mono (m2_le (el L)) j)‖
  let D : Fin n → ℝ := fun j => ‖dd (one_le_of (two_of h3)) j‖
  let T : Fin n → ℝ := fun j => U j * (1 / 2 * ∑ c, (A j * (B j * P c) +
    I1 j * (∑ c', I2 * |M| * P c') * (I3 j * (D j * (Q c * |M|)))))
  have hT (j : Fin n) : 0 ≤ T j := by positivity
  refine ⟨∑ j, T j, Finset.sum_nonneg fun j _ => hT j,
    fun η ε z hz hε h1 h2 E j a => ?_⟩
  have hη : 0 ≤ η := (abs_nonneg ε).trans hε
  have hz' : ‖z‖ ≤ |M| := hz.trans (le_abs_self M)
  have key : ‖HH h3 κ R dR ε z E j a‖ ≤ (1 / 2 * ∑ c, (A j * (B j * P c) +
      I1 j * (∑ c', I2 * |M| * P c') * (I3 j * (D j * (Q c * |M|))))) * (η * ‖E‖) := by
    rw [HH, norm_smul, mul_assoc, Finset.sum_mul]
    have h5 : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by norm_num
    rw [h5]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_))
      (by norm_num)
    refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
    have g1 : ‖inc ((mj_le (m2 (el L)) j).trans (m2_le (el L))) (Nh (rr _ κ) (R a c) (ε • z))‖ ≤
        A j * η := (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact h1 a c)
    have g2 : ‖dd (one_le_m1 (two_m1 h3)) j (rr _ κ c E)‖ ≤ B j * (P c * ‖E‖) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact ContinuousLinearMap.le_opNorm _ _)
    have g3 : ‖inc (mj_le (m2 (el L)) j) (∑ c', inc (m2_le (el L))
        (Nh (rr _ κ) (dR a c c') (ε • z)) * rr _ κ c' (ε • E))‖ ≤
        I1 j * ∑ c', (I2 * |M|) * (P c' * (η * ‖E‖)) := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      gcongr
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c' _ => (norm_mul_le _ _).trans ?_)
      gcongr
      · exact (ContinuousLinearMap.le_opNorm _ _).trans
          (by gcongr; exact (h2 a c c').trans (le_abs_self M))
      · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
    have g4 : ‖inc (mj_mono (m2_le (el L)) j) (dd (one_le_of (two_of h3)) j (rr _ κ c z))‖ ≤
        I3 j * (D j * (Q c * |M|)) := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      gcongr
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      gcongr
      exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
    refine (add_le_add (mul_le_mul g1 g2 (norm_nonneg _) (by positivity))
      (mul_le_mul g3 g4 (norm_nonneg _) (by positivity))).trans_eq ?_
    have g5 : ∑ c', (I2 * |M|) * (P c' * (η * ‖E‖)) = (∑ c', I2 * |M| * P c') * (η * ‖E‖) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun c' _ => by ring
    rw [g5]
    ring
  calc _ ≤ U j * ((1 / 2 * ∑ c, (A j * (B j * P c) +
      I1 j * (∑ c', I2 * |M| * P c') * (I3 j * (D j * (Q c * |M|))))) * (η * ‖E‖)) :=
        (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
    _ = T j * (η * ‖E‖) := by ring
    _ ≤ (∑ j, T j) * (η * ‖E‖) := by
        gcongr
        exact Finset.single_le_sum (fun i _ => hT i) (Finset.mem_univ j)
    _ = _ := by ring

/-- All defects vanish when the linearised right sides are small. -/
private theorem EE_zero (G : Geo κ R dR) (hsm : ∀ s θ, ‖ε • Vk κ fun b => ev s θ (z b)‖ < G.r)
    (hEE : ∀ k a, EE h3 κ R ε z v k a = ∑ j, if j < k then
      UU (one_le_m1 (two_m1 h3)) j (KK h3 κ R dR ε z v k j a) else 0)
    {q : ℝ} (hq : n * q ≤ 1 / 2) (hq0 : 0 ≤ q)
    (hb : ∀ (E : Fin n → WA (we (m2 (el L)))) (j a : Fin n),
      ‖UU (one_le_m1 (two_m1 h3)) j (HH h3 κ R dR ε z E j a)‖ ≤ q * ‖E‖) (k : Fin n) :
    ∀ a, EE h3 κ R ε z v k a = 0 := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    have h1 : ‖fun a => EE h3 κ R ε z v k a‖ ≤ 1 / 2 * ‖fun a => EE h3 κ R ε z v k a‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
      change ‖EE h3 κ R ε z v k a‖ ≤ _
      rw [hEE k a]
      refine (norm_sum_le _ _).trans ?_
      have h2 (j : Fin n) : ‖if j < k then UU (one_le_m1 (two_m1 h3)) j
          (KK h3 κ R dR ε z v k j a) else 0‖ ≤ q * ‖fun a => EE h3 κ R ε z v k a‖ := by
        split_ifs with hj
        · rw [KK_eq h3 G hsm (ih j hj) a]
          exact hb _ j a
        · rw [norm_zero]
          positivity
      refine (Finset.sum_le_sum fun j _ => h2 j).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      gcongr
    have h2 := norm_nonneg fun a => EE h3 κ R ε z v k a
    have h4 : (fun a => EE h3 κ R ε z v k a) = 0 := norm_eq_zero.mp (by linarith)
    exact fun a => congrFun h4 a

end

/-! ### Joint regularity by prolongation -/

section

section partials

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Continuous partial derivatives on an open set give the derivative. -/
private theorem hasFDerivAt_of_partials : ∀ {m : ℕ} {g : (Fin m → ℝ) → F}
    {g' : Fin m → (Fin m → ℝ) → F}
    {O : Set (Fin m → ℝ)}, IsOpen O →
    (∀ y ∈ O, ∀ j, HasDerivAt (fun t => g (Function.update y j t)) (g' j y) (y j)) →
    (∀ j, ContinuousOn (g' j) O) → ∀ x ∈ O,
    HasFDerivAt g (∑ j, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).smulRight
      (g' j x)) x := by
  intro m
  induction m with
  | zero =>
    intro g g' O _ _ _ x _
    have h : (∑ j, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 0 => ℝ) j).smulRight
      (g' j x)) = 0 := by simp
    rw [h]
    exact hasFDerivAt_of_subsingleton g x
  | succ m ih =>
    intro g g' O hO hd hc x hx
    have hcons : Continuous fun p : ℝ × (Fin m → ℝ) => (Fin.cons p.1 p.2 : Fin (m + 1) → ℝ) := by
      refine continuous_pi fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using continuous_fst
      · exact (continuous_apply j).comp continuous_snd
    set O' : Set (ℝ × (Fin m → ℝ)) := (fun p => (Fin.cons p.1 p.2 : Fin (m + 1) → ℝ)) ⁻¹' O with hO'
    have hO'o : IsOpen O' := hO.preimage hcons
    have hx' : (Fin.cons (x 0) (Fin.tail x) : Fin (m + 1) → ℝ) = x := Fin.cons_self_tail x
    have hxO : ((x 0, Fin.tail x) : ℝ × (Fin m → ℝ)) ∈ O' := by
      change (Fin.cons (x 0) (Fin.tail x) : Fin (m + 1) → ℝ) ∈ O
      rwa [hx']
    let f : ℝ → (Fin m → ℝ) → F := fun a b => g (Fin.cons a b)
    let f₁ : ℝ → (Fin m → ℝ) → ℝ →L[ℝ] F := fun a b =>
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g' 0 (Fin.cons a b))
    let f₂ : ℝ → (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] F := fun a b =>
      ∑ j, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).smulRight
        (g' j.succ (Fin.cons a b))
    have hcg (j : Fin (m + 1)) : ContinuousAt
        (fun p : ℝ × (Fin m → ℝ) => g' j (Fin.cons p.1 p.2)) (x 0, Fin.tail x) := by
      have h1 : ContinuousAt (g' j) (Fin.cons (x 0) (Fin.tail x) : Fin (m + 1) → ℝ) :=
        (hc j).continuousAt (hO.mem_nhds hxO)
      exact ContinuousAt.comp (f := fun p : ℝ × (Fin m → ℝ) => (Fin.cons p.1 p.2 : Fin (m + 1) → ℝ))
        h1 hcons.continuousAt
    have h4 : ContinuousAt (fun p : ℝ × (Fin m → ℝ) =>
        ∑ j, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).smulRight
          (g' j.succ (Fin.cons p.1 p.2))) (x 0, Fin.tail x) :=
      tendsto_finsetSum _ fun j _ => (ContinuousLinearMap.smulRightL ℝ (Fin m → ℝ) F
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin m => ℝ) j)).continuous.continuousAt.comp (hcg j.succ)
    have key := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (x 0, Fin.tail x)) (f := f)
      (f₁ := f₁) (f₂ := f₂)
      (by
        filter_upwards [hO'o.mem_nhds hxO] with v hv
        have h1 := hd _ hv 0
        simp only [Fin.update_cons_zero, Fin.cons_zero] at h1
        exact h1.hasFDerivAt)
      (by
        filter_upwards [hO'o.mem_nhds hxO] with v hv
        refine ih (g := fun b => g (Fin.cons v.1 b)) (g' := fun j b => g' j.succ (Fin.cons v.1 b))
          (O := {b | (Fin.cons v.1 b : Fin (m + 1) → ℝ) ∈ O})
          (hO.preimage (hcons.comp (continuous_const.prodMk continuous_id))) (fun y hy j => ?_)
          (fun j => (hc j.succ).comp
            (hcons.comp (continuous_const.prodMk continuous_id)).continuousOn fun _ h => h) v.2 hv
        have h1 := hd _ hy j.succ
        simp only [← Fin.cons_update, Fin.cons_succ] at h1
        exact h1)
      (by
        have h1 := hcg 0
        exact (ContinuousLinearMap.smulRightL ℝ ℝ F (1 : ℝ →L[ℝ] ℝ)).continuous.continuousAt.comp
          h1)
      h4
    let P : (Fin (m + 1) → ℝ) →L[ℝ] ℝ × (Fin m → ℝ) :=
      (ContinuousLinearMap.proj 0).prod
        (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.succ)
    have h2 := HasFDerivAt.comp (f := P) (f' := P) x key.hasFDerivAt P.hasFDerivAt
    have h3 : Function.HasUncurry.uncurry f ∘ P = g := by
      funext y
      exact congrArg g (Fin.cons_self_tail y)
    rw [h3] at h2
    refine h2.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
      Fin.sum_univ_succ]
    change v 0 • g' 0 (Fin.cons (x 0) (Fin.tail x)) + (∑ j, (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin m => ℝ) j).smulRight (g' j.succ (Fin.cons (x 0) (Fin.tail x))))
        (fun j => v j.succ) = _
    rw [hx', sum_apply, add_apply,
      sum_apply]
    rfl

variable {n : ℕ}

/-- The derivative assembled from the partial derivatives in two groups of variables. -/
private noncomputable def asm (a b : Fin n → F) : (Fin n → ℝ) × (Fin n → ℝ) →L[ℝ] F :=
  (∑ j, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).smulRight (a j)).coprod
    (∑ j, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).smulRight (b j))

private theorem asm_apply (a b : Fin n → F) (σ τ : Fin n → ℝ) :
    asm a b (σ, τ) = ∑ j, σ j • a j + ∑ j, τ j • b j := by
  simp [asm]

private theorem asm_eq (a b : Fin n → F) : asm a b =
    ∑ j, (ContinuousLinearMap.smulRightL ℝ _ F ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin n => ℝ) j).comp (ContinuousLinearMap.fst ℝ _ _)) (a j) +
      ContinuousLinearMap.smulRightL ℝ _ F ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin n => ℝ) j).comp (ContinuousLinearMap.snd ℝ _ _)) (b j)) := by
  refine ContinuousLinearMap.ext fun p => ?_
  obtain ⟨σ, τ⟩ := p
  rw [asm_apply, sum_apply, ← Finset.sum_add_distrib]
  rfl

private theorem hasFDerivAt_of_partials₂ {g : (Fin n → ℝ) × (Fin n → ℝ) → F}
    {a b : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → F} {O : Set ((Fin n → ℝ) × (Fin n → ℝ))}
    (hO : IsOpen O)
    (h1 : ∀ p ∈ O, ∀ j, HasDerivAt (fun t => g (Function.update p.1 j t, p.2)) (a j p) (p.1 j))
    (h2 : ∀ p ∈ O, ∀ j, HasDerivAt (fun t => g (p.1, Function.update p.2 j t)) (b j p) (p.2 j))
    (ha : ∀ j, ContinuousOn (a j) O) (hb : ∀ j, ContinuousOn (b j) O) {p} (hp : p ∈ O) :
    HasFDerivAt g (asm (fun j => a j p) fun j => b j p) p := by
  have hL (j : Fin n) := (ContinuousLinearMap.smulRightL ℝ (Fin n → ℝ) F
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j)).continuous
  exact (hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := p) (f := fun s θ => g (s, θ))
    (f₁ := fun s θ => ∑ j, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).smulRight
      (a j (s, θ)))
    (f₂ := fun s θ => ∑ j, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).smulRight
      (b j (s, θ)))
    (by
      filter_upwards [hO.mem_nhds hp] with v hv
      exact hasFDerivAt_of_partials (g := fun s => g (s, v.2)) (g' := fun j s => a j (s, v.2))
        (O := {s | (s, v.2) ∈ O}) (hO.preimage (by fun_prop)) (fun y hy j => h1 _ hy j)
        (fun j => (ha j).comp (by fun_prop) fun _ h => h) v.1 hv)
    (by
      filter_upwards [hO.mem_nhds hp] with v hv
      exact hasFDerivAt_of_partials (g := fun s => g (v.1, s)) (g' := fun j s => b j (v.1, s))
        (O := {s | (v.1, s) ∈ O}) (hO.preimage (by fun_prop)) (fun y hy j => h2 _ hy j)
        (fun j => (hb j).comp (by fun_prop) fun _ h => h) v.2 hv)
    (tendsto_finsetSum _ fun j _ => (hL j).continuousAt.comp
      ((ha j).continuousAt (hO.mem_nhds hp)))
    (tendsto_finsetSum _ fun j _ => (hL j).continuousAt.comp
      ((hb j).continuousAt (hO.mem_nhds hp)))).hasFDerivAt

private theorem contDiffOn_succ_of_partials {g : (Fin n → ℝ) × (Fin n → ℝ) → F}
    {a b : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → F} {O : Set ((Fin n → ℝ) × (Fin n → ℝ))} {k : ℕ}
    (hO : IsOpen O)
    (h1 : ∀ p ∈ O, ∀ j, HasDerivAt (fun t => g (Function.update p.1 j t, p.2)) (a j p) (p.1 j))
    (h2 : ∀ p ∈ O, ∀ j, HasDerivAt (fun t => g (p.1, Function.update p.2 j t)) (b j p) (p.2 j))
    (ha : ∀ j, ContDiffOn ℝ k (a j) O) (hb : ∀ j, ContDiffOn ℝ k (b j) O) :
    ContDiffOn ℝ (k + 1 : ℕ) g O := by
  have h (p) (hp : p ∈ O) := hasFDerivAt_of_partials₂ hO h1 h2 (fun j => (ha j).continuousOn)
    (fun j => (hb j).continuousOn) hp
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hO]
  refine ⟨fun p hp => (h p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have h3 : ContDiffOn ℝ k (fun p => asm (fun j => a j p) fun j => b j p) O := by
    simp only [asm_eq]
    exact ContDiffOn.sum fun j _ => ((ContinuousLinearMap.contDiff _).comp_contDiffOn (ha j)).add
      ((ContinuousLinearMap.contDiff _).comp_contDiffOn (hb j))
  exact h3.congr fun p hp => (h p hp).fderiv

end partials

variable {n : ℕ} {w w' : Wt n}

/-- Clip a real vector to the cube. -/
private noncomputable def cl (s : Fin n → ℝ) : Kub n := fun i => projIcc 0 1 zero_le_one (s i)

private theorem continuous_cl : Continuous (cl : (Fin n → ℝ) → Kub n) :=
  continuous_pi fun i => continuous_projIcc.comp (continuous_apply i)

private theorem cl_update (s : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    cl (Function.update s j t) = pj (cl s) j t := by
  funext i
  by_cases h : i = j
  · subst h
    simp [cl, pj]
  · simp [cl, pj, h]

/-- An element as a function of real variables. -/
private noncomputable def fn (f : WA w) (p : (Fin n → ℝ) × (Fin n → ℝ)) : ℂ := ev (cl p.1) p.2 f

private theorem continuous_fn (f : WA w) : Continuous (fn f) :=
  (continuous_ev f).comp ((continuous_cl.comp continuous_fst).prodMk continuous_snd)

/-- The open cube times the angular variables. -/
private def Om (n : ℕ) : Set ((Fin n → ℝ) × (Fin n → ℝ)) := {p | ∀ i, p.1 i ∈ Ioo (0 : ℝ) 1}

private theorem isOpen_Om (n : ℕ) : IsOpen (Om n) := by
  simp only [Om, ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage ((continuous_apply i).comp continuous_fst)

private theorem hasDerivAt_fn_fst {f : WA w} {v : WA w'} {j : Fin n} (h : DA j f v)
    {p : (Fin n → ℝ) × (Fin n → ℝ)} (hp : p ∈ Om n) :
    HasDerivAt (fun t => fn f (Function.update p.1 j t, p.2)) (fn v p) (p.1 j) := by
  have hj := hp j
  have h1 := (h.hasDeriv (cl p.1) p.2 (Ioo_subset_Icc_self hj)).hasDerivAt
    (Icc_mem_nhds hj.1 hj.2)
  simp only [← cl_update, Function.update_eq_self] at h1
  exact h1

private theorem hasDerivAt_fn_snd {e : Fin n → ℕ} (h : ∀ i, 1 ≤ e i) (j : Fin n) (f : WA (we e))
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    HasDerivAt (fun t => fn f (p.1, Function.update p.2 j t)) (fn (dd h j f) p) (p.2 j) :=
  hasDerivAt_dd h j f (cl p.1) p.2

private theorem one_of_add {e : Fin n → ℕ} {k : ℕ} (h : ∀ i, k + 2 ≤ e i) (i : Fin n) :
    1 ≤ e i := by
  have := h i
  omega

/-- Joint regularity by prolongation: solutions of a first order system that is solved for the
radial derivatives are as regular as their angular weights allow. -/
private theorem reg (k : ℕ) : ∀ {ι : Type} [Fintype ι] {e : Fin n → ℕ} (he : ∀ i, k + 2 ≤ e i)
    (z : ι → WA (we e)) (v : Fin n → ι → WA (we (m1 e))) (_ : ∀ j b, DA j (z b) (v j b))
    (H : Fin n → (ι → ℂ) × (ι → ℂ) → ι → ℂ) (_ : ∀ j, ContDiff ℝ ∞ (H j))
    (_ : ∀ j b s θ, ev s θ (v j b) =
      H j (fun b => ev s θ (z b), fun b => ev s θ (dd (one_of_add he) j (z b))) b),
    ∀ b, ContDiffOn ℝ k (fn (z b)) (Om n) := by
  induction k with
  | zero =>
    intro ι _ e he z v hz H hH hv b
    exact contDiffOn_zero.mpr (continuous_fn _).continuousOn
  | succ k ih =>
    intro ι _ e he z v hz H hH hv b
    have he1 : ∀ i, k + 2 ≤ m1 e i := fun i => by
      have := he i
      change k + 2 ≤ e i - 1
      omega
    have he3 : ∀ j i, 1 ≤ mj e j i := fun j i => by
      have h1 := he1 i
      have h2 : m1 e i ≤ mj e j i := m1_le_mj e j i
      omega
    let Z : Option (Fin n) × ι → WA (we (m1 e)) := fun q => match q.1 with
      | none => inc (m1_le e) (z q.2)
      | some i => inc (m1_le_mj e i) (dd (one_of_add he) i (z q.2))
    let V : Fin n → Option (Fin n) × ι → WA (we (m1 (m1 e))) := fun j q => match q.1 with
      | none => inc (m1_le _) (v j q.2)
      | some i => inc (m1_le_mj _ i) (dd (one_of_add he1) i (v j q.2))
    let H' : Fin n → (Option (Fin n) × ι → ℂ) × (Option (Fin n) × ι → ℂ) →
        Option (Fin n) × ι → ℂ := fun j ZP q => match q.1 with
      | none => H j (fun b => ZP.1 (none, b), fun b => ZP.2 (none, b)) q.2
      | some i => fderiv ℝ (H j) (fun b => ZP.1 (none, b), fun b => ZP.2 (none, b))
          (fun b => ZP.1 (some i, b), fun b => ZP.2 (some i, b)) q.2
    have hpr (o : Option (Fin n)) : ContDiff ℝ ∞ fun ZP : (Option (Fin n) × ι → ℂ) ×
        (Option (Fin n) × ι → ℂ) => ((fun b => ZP.1 (o, b), fun b => ZP.2 (o, b)) :
          (ι → ℂ) × (ι → ℂ)) := by fun_prop
    have hreg := ih he1 Z V (fun j q => ?_) H' (fun j => contDiff_pi.mpr fun q => ?_)
      (fun j q s θ => ?_)
    · have hz0 (b : ι) : ContDiffOn ℝ k (fn (z b)) (Om n) :=
        (hreg (none, b)).congr fun p _ => (ev_inc _ _ _ _).symm
      have hz1 (i : Fin n) (b : ι) : ContDiffOn ℝ k (fn (dd (one_of_add he) i (z b))) (Om n) :=
        (hreg (some i, b)).congr fun p _ => (ev_inc _ _ _ _).symm
      refine contDiffOn_succ_of_partials (isOpen_Om n)
        (a := fun j => fn (v j b)) (b := fun j => fn (dd (one_of_add he) j (z b)))
        (fun p hp j => hasDerivAt_fn_fst (hz j b) hp) (fun p _ j => hasDerivAt_fn_snd _ j _ p)
        (fun j => ?_) (fun j => hz1 j b)
      have h1 : ContDiffOn ℝ k (fun p => H j (fun b => fn (z b) p,
          fun b => fn (dd (one_of_add he) j (z b)) p) b) (Om n) :=
        contDiffOn_pi.mp (((hH j).of_le (by exact_mod_cast le_top)).comp_contDiffOn
          ((contDiffOn_pi.mpr hz0).prodMk (contDiffOn_pi.mpr (hz1 j)))) b
      exact h1.congr fun p _ => hv j b _ _
    · obtain ⟨_ | i, b⟩ := q
      · exact DA_congr (hz j b) (cf_inc _ _) (cf_inc _ _)
      · exact DA_congr (DA_dd (one_of_add he) (one_of_add he1) (j := i) (hz j b)) (cf_inc _ _)
          (cf_inc _ _)
    · obtain ⟨_ | i, b⟩ := q
      · exact contDiff_pi.mp ((hH j).comp (hpr none)) b
      · exact contDiff_pi.mp ((((hH j).fderiv_right (m := ∞) (by simp)).comp
          (hpr none)).clm_apply (hpr (some i))) b
    · obtain ⟨_ | i, b⟩ := q
      · change ev s θ (inc _ (v j b)) = H j (fun b => ev s θ (inc _ (z b)),
          fun b => ev s θ (dd _ j (inc _ (z b)))) b
        rw [ev_inc, hv]
        congr 3
        · funext b
          rw [ev_inc]
        · funext b
          exact ev_congr (fun m => by simp only [cf_dd, cf_inc]) s θ
      · change ev s θ (inc _ (dd _ i (v j b))) = fderiv ℝ (H j) (fun b => ev s θ (inc _ (z b)),
          fun b => ev s θ (dd _ j (inc _ (z b)))) (fun b => ev s θ (inc _ (dd _ i (z b))),
          fun b => ev s θ (dd _ j (inc _ (dd _ i (z b))))) b
        rw [ev_inc]
        refine dd_unique _ ?_
        simp only [hv]
        have h1 : HasDerivAt (fun t => ((fun b => ev s (Function.update θ i t) (z b),
            fun b => ev s (Function.update θ i t) (dd (one_of_add he) j (z b))) :
              (ι → ℂ) × (ι → ℂ)))
            (fun b => ev s θ (dd (one_of_add he) i (z b)),
              fun b => ev s θ (dd (he3 j) i (dd (one_of_add he) j (z b)))) (θ i) :=
          (hasDerivAt_pi.mpr fun b => hasDerivAt_dd _ i (z b) s θ).prodMk
            (hasDerivAt_pi.mpr fun b => hasDerivAt_dd (he3 j) i _ s θ)
        have h2 : HasFDerivAt (H j) (fderiv ℝ (H j) (fun b => ev s θ (z b),
            fun b => ev s θ (dd (one_of_add he) j (z b))))
            ((fun t => ((fun b => ev s (Function.update θ i t) (z b),
              fun b => ev s (Function.update θ i t) (dd (one_of_add he) j (z b))) :
              (ι → ℂ) × (ι → ℂ))) (θ i)) := by
          simp only [Function.update_eq_self]
          exact ((hH j).differentiable (by simp) _).hasFDerivAt
        have h3 := hasDerivAt_pi.mp (h2.comp_hasDerivAt (θ i) h1) b
        refine h3.congr_deriv ?_
        have e1 : (fun b => ev s θ (inc (m1_le e) (z b))) = fun b => ev s θ (z b) := by
          funext b
          rw [ev_inc]
        have e2 : (fun b => ev s θ (dd (one_of_add he1) j (inc (m1_le e) (z b)))) =
            fun b => ev s θ (dd (one_of_add he) j (z b)) := by
          funext b
          exact ev_congr (fun m => by simp only [cf_dd, cf_inc]) s θ
        have e3 : (fun b => ev s θ (inc (m1_le_mj e i) (dd (one_of_add he) i (z b)))) =
            fun b => ev s θ (dd (one_of_add he) i (z b)) := by
          funext b
          rw [ev_inc]
        have e4 : (fun b => ev s θ (dd (one_of_add he1) j
            (inc (m1_le_mj e i) (dd (one_of_add he) i (z b))))) =
            fun b => ev s θ (dd (he3 j) i (dd (one_of_add he) j (z b))) := by
          funext b
          refine ev_congr (fun m => ?_) s θ
          simp only [cf_dd, cf_inc, smul_smul]
          congr 1
          ring
        rw [e1, e2, e3, e4]

end

/-! ### Pseudoholomorphic maps with values near the origin -/

section

open scoped FourierTransform SchwartzMap

variable {n N : ℕ}

private theorem el_append (L L' : List (Fin n)) (i : Fin n) : el
    (L ++ L') i = el L i + el L' i := by
  induction L with
  | nil => exact (Nat.zero_add _).symm
  | cons j L ih =>
    change el (L ++ L') i + (Pi.single j 1 : Fin n → ℕ) i =
      el L i + (Pi.single j 1 : Fin n → ℕ) i + el L' i
    rw [ih]
    omega

private theorem one_le_el {i : Fin n} (L : List (Fin n)) (h : i ∈ L) : 1 ≤ el L i := by
  induction L with
  | nil => exact absurd h List.not_mem_nil
  | cons j L ih =>
    change 1 ≤ el L i + (Pi.single j 1 : Fin n → ℕ) i
    rcases List.mem_cons.mp h with rfl | h
    · rw [Pi.single_eq_same]
      omega
    · have := ih h
      omega

private theorem exists_list (n m : ℕ) : ∃ L : List (Fin n), ∀ i, m ≤ el L i := by
  induction m with
  | zero => exact ⟨[], fun _ => Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨L, hL⟩ := ih
    refine ⟨List.finRange n ++ L, fun i => ?_⟩
    have h1 := one_le_el _ (List.mem_finRange i)
    have h2 := hL i
    rw [el_append]
    omega

variable {w : Wt n}

private theorem summable_mode (w : Wt n) (m₀ : Fin n → ℤ) (f : CK n) :
    Summable fun m => w.val m * ‖(if m = m₀ then f else 0)‖ :=
  summable_of_ne_finset_zero (s := {m₀}) fun m hm => by
    rw [ite_eq_right (by simpa using hm), norm_zero, mul_zero]

/-- The element with one nonzero coefficient. -/
private noncomputable def mode (w : Wt n) (m₀ : Fin n → ℤ) (f : CK n) : WA w :=
  mk _ (summable_mode w m₀ f)

private theorem cf_mode (m₀ : Fin n → ℤ) (f : CK n) (m : Fin n → ℤ) :
    cf (mode w m₀ f) m = if m = m₀ then f else 0 := cf_mk _ (summable_mode w m₀ f) m

private theorem ev_mode (m₀ : Fin n → ℤ) (f : CK n) (s : Kub n) (θ : Fin n → ℝ) :
    ev s θ (mode w m₀ f) = f s * chr m₀ θ := by
  rw [ev_apply, tsum_eq_single m₀]
  · rw [cf_mode, ite_eq_left rfl]
  · intro m hm
    rw [cf_mode, ite_eq_right hm, ContinuousMap.zero_apply, zero_mul]

/-- The exponential of one radial variable. -/
private noncomputable def exf (a : Fin n) : CK n where
  toFun s := ((Real.exp (s a : ℝ) : ℝ) : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_subtype_val.comp (continuous_apply a)))

/-- The unperturbed solution. -/
private noncomputable def z00 (w : Wt n) (a : Fin n) : WA w := nz w (mode w (Pi.single a 1) (exf a))

private theorem DK_exf (k a : Fin n) :
    DK k (exf a) ((((Pi.single a 1 : Fin n → ℤ) k : ℤ) : ℂ) • exf a) := by
  intro s t ht
  by_cases h : k = a
  · subst h
    rw [Pi.single_eq_same, Int.cast_one, one_smul]
    have h1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : exf k (pj s k t) = ((Real.exp t : ℝ) : ℂ) := by
      change ((Real.exp (pj s k t k : ℝ) : ℝ) : ℂ) = _
      rw [pj_same ht]
    rw [h1 t ht]
    exact ((Real.hasDerivAt_exp t).ofReal_comp.hasDerivWithinAt).congr h1 (h1 t ht)
  · have h1 (t : ℝ) : exf a (pj s k t) = exf a s := by
      change ((Real.exp (pj s k t a : ℝ) : ℝ) : ℂ) = _
      rw [pj_ne (Ne.symm h)]
      rfl
    simp only [h1]
    refine (hasDerivWithinAt_const t _ (exf a s)).congr_deriv ?_
    rw [Pi.single_eq_of_ne h]
    simp

private theorem dd_z00 {e : Fin n → ℕ} (h : ∀ i, 1 ≤ e i) (k a : Fin n) :
    dd h k (z00 (we e) a) = mode _ (Pi.single a 1)
      ((Complex.I * (((Pi.single a 1 : Fin n → ℤ) k : ℤ) : ℂ)) • exf a) := by
  rw [z00, dd_nz]
  refine cf_ext fun m => ?_
  rw [cf_dd, cf_mode, cf_mode]
  split_ifs with hm
  · rw [hm]
  · ext s
    simp

private theorem DA_z00 {e : Fin n → ℕ} (h : ∀ i, 1 ≤ e i) (k a : Fin n) :
    DA k (z00 (we e) a) (-(Complex.I • inc (m1_le_mj e k) (dd h k (z00 (we e) a)))) := by
  refine DA_nz fun m => ?_
  rw [dd_z00, cf_neg, cf_smul, cf_inc, cf_mode, cf_mode]
  split_ifs with hm
  · have h1 := DK_exf k a
    have h2 : -(Complex.I • (Complex.I * (((Pi.single a 1 : Fin n → ℤ) k : ℤ) : ℂ)) • exf a) =
        (((Pi.single a 1 : Fin n → ℤ) k : ℤ) : ℂ) • exf a := by
      rw [smul_smul, ← mul_assoc, Complex.I_mul_I]
      ext s
      simp
    rwa [h2]
  · intro s t _
    exact (hasDerivWithinAt_const t _ (0 : ℂ)).congr_deriv (by simp)

/-- The centre in real coordinates. -/
private noncomputable def cc (n : ℕ) : (Fin n → ℝ) × (Fin n → ℝ) := (fun _ => 1 / 2, 0)

private theorem cl_cc : cl (cc n).1 = ctr n := by
  funext i
  refine Subtype.ext ?_
  change ((projIcc 0 1 zero_le_one (1 / 2 : ℝ) : unitInterval) : ℝ) = 1 / 2
  rw [projIcc_of_mem _ (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1)]

private theorem cc_mem : cc n ∈ Om n := fun _ => ⟨by norm_num [cc], by norm_num [cc]⟩

private theorem fn_dd_z00 {e : Fin n → ℕ} (h : ∀ i, 1 ≤ e i) (k a : Fin n) :
    fn (dd h k (z00 (we e) a)) (cc n) =
      if k = a then Complex.I * ((Real.exp (1 / 2) : ℝ) : ℂ) else 0 := by
  have h1 : chr (Pi.single a 1 : Fin n → ℤ) (cc n).2 = 1 := by simp [chr, cc]
  have h2 : exf a (ctr n) = ((Real.exp (1 / 2) : ℝ) : ℂ) := rfl
  rw [fn, dd_z00, ev_mode, cl_cc, h1, mul_one, ContinuousMap.smul_apply, h2, smul_eq_mul]
  split_ifs with hk
  · rw [hk, Pi.single_eq_same, Int.cast_one, mul_one]
  · rw [Pi.single_eq_of_ne hk, Int.cast_zero, mul_zero, zero_mul]

/-- A small perturbation of a scaled complex identity is injective. -/
private theorem inj_aux {A B : Fin n → Fin n → ℂ} {e q : ℝ} (he : 1 ≤ e) (hq : n * (q + q) ≤ 1 / 2)
    (hA : ∀ j a, ‖A j a - if j = a then (e : ℂ) else 0‖ ≤ q)
    (hB : ∀ j a, ‖B j a - if j = a then Complex.I * (e : ℂ) else 0‖ ≤ q) {σ τ : Fin n → ℝ}
    (h : ∀ a, ∑ j, (σ j : ℂ) * A j a + ∑ j, (τ j : ℂ) * B j a = 0) : (σ, τ) = 0 := by
  set m := ‖(σ, τ)‖ with hm
  have hm0 : 0 ≤ m := norm_nonneg _
  have hσ (j : Fin n) : |σ j| ≤ m := (norm_le_pi_norm σ j).trans (norm_fst_le (σ, τ))
  have hτ (j : Fin n) : |τ j| ≤ m := (norm_le_pi_norm τ j).trans (norm_snd_le (σ, τ))
  have key (a : Fin n) : ‖(σ a : ℂ) + Complex.I * τ a‖ ≤ 1 / 2 * m := by
    have h1 : (e : ℂ) * ((σ a : ℂ) + Complex.I * τ a) =
        -∑ j, ((σ j : ℂ) * (A j a - if j = a then (e : ℂ) else 0) +
          (τ j : ℂ) * (B j a - if j = a then Complex.I * (e : ℂ) else 0)) := by
      simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      linear_combination h a
    have h2 : ‖(e : ℂ) * ((σ a : ℂ) + Complex.I * τ a)‖ ≤ 1 / 2 * m := by
      rw [h1, norm_neg]
      refine (norm_sum_le _ _).trans ?_
      have h3 (j : Fin n) : ‖(σ j : ℂ) * (A j a - if j = a then (e : ℂ) else 0) +
          (τ j : ℂ) * (B j a - if j = a then Complex.I * (e : ℂ) else 0)‖ ≤ m * (q + q) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, mul_add]
        exact add_le_add (mul_le_mul (hσ j) (hA j a) (norm_nonneg _) hm0)
          (mul_le_mul (hτ j) (hB j a) (norm_nonneg _) hm0)
      refine (Finset.sum_le_sum fun j _ => h3 j).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      nlinarith
    refine le_trans ?_ h2
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact le_mul_of_one_le_left (norm_nonneg _) he
  have hfin : m ≤ 1 / 2 * m := by
    refine max_le ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_)
      ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_)
    · refine le_trans ?_ (key a)
      simpa using Complex.abs_re_le_norm ((σ a : ℂ) + Complex.I * τ a)
    · refine le_trans ?_ (key a)
      simpa using Complex.abs_im_le_norm ((σ a : ℂ) + Complex.I * τ a)
  exact norm_eq_zero.mp (by linarith)

/-- The pseudoholomorphic map with values near the origin. -/
private theorem exists_map {κ : Fin N → Fin n → ℂ}
    {R : Fin n → Fin N → 𝓢(EuclideanSpace ℝ (Fin N), ℂ)}
    {dR : Fin n → Fin N → Fin N → 𝓢(EuclideanSpace ℝ (Fin N), ℂ)} (G : Geo κ R dR)
    (hR : ∀ a c, R a c 0 = 0) (hd : IsD R dR) (k : ℕ) :
    ∃ u : (Fin n → ℝ) × (Fin n → ℝ) → EuclideanSpace ℝ (Fin N), ContDiffOn ℝ k u (Om n) ∧
      u (cc n) = 0 ∧ (∀ p, ‖u p‖ < G.r) ∧
      (∀ p ∈ Om n, ∀ D : (Fin n → ℝ) × (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N),
        HasFDerivAt u D p → ∀ σ τ, D (-τ, σ) = G.J (u p) (D (σ, τ))) ∧
      ∀ D : (Fin n → ℝ) × (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N),
        HasFDerivAt u D (cc n) → Function.Injective D := by
  obtain ⟨L, hL⟩ := exists_list n (k + 3)
  have h3 : ∀ i, 3 ≤ el L i := fun i => by
    have := hL i
    omega
  have hk2 : ∀ i, k + 2 ≤ el L i := fun i => by
    have := hL i
    omega
  let z₀ : Fin n → WA (we (el L)) := fun a => z00 _ a
  let v₀ : Fin n → Fin n → WA (we (m1 (el L))) := fun j a =>
    -(Complex.I • inc (m1_le_mj _ j) (dd (one_le_of (two_of h3)) j (z₀ a)))
  have h₀ (j a : Fin n) : DA j (z₀ a) (v₀ j a) := DA_z00 _ j a
  -- the constants
  set K : ℝ := ∑ j, ‖dd (one_le_of (two_of h3)) j‖ with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set δ : ℝ := 1 / (4 * (n + 1) * (K + 1)) with hδ
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    nlinarith [mul_nonneg hn0 hK0]
  have hδq : (K + 1) * δ = 1 / (4 * (n + 1)) := by
    rw [hδ]
    field_simp
  set M : ℝ := ‖z₀‖ + 1 + ∑ a, ∑ c, ∑ c', ‖Nh (rr (we (el L)) κ) (dR a c c') 0‖ with hM
  have hMs (a c c') : ‖Nh (rr (we (el L)) κ) (dR a c c') 0‖ < M := by
    have h1 : ‖Nh (rr (we (el L)) κ) (dR a c c') 0‖ ≤
        ∑ a, ∑ c, ∑ c', ‖Nh (rr (we (el L)) κ) (dR a c c') 0‖ :=
      (Finset.single_le_sum (f := fun c' => ‖Nh (rr (we (el L)) κ) (dR a c c') 0‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ c')).trans
      ((Finset.single_le_sum (f := fun c => ∑ c', ‖Nh (rr (we (el L)) κ) (dR a c c') 0‖)
        (fun _ _ => by positivity) (Finset.mem_univ c)).trans
      (Finset.single_le_sum (f := fun a => ∑ c, ∑ c', ‖Nh (rr (we (el L)) κ) (dR a c c') 0‖)
        (fun _ _ => by positivity) (Finset.mem_univ a)))
    have h2 := norm_nonneg z₀
    linarith
  have hzM : ‖z₀‖ + 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hzM
  obtain ⟨C, hC0, hC⟩ := norm_HH_le h3 κ R dR M
  set η : ℝ := 1 / (2 * (n * C + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hnη : n * (C * η) ≤ 1 / 2 := by
    rw [hη, ← mul_assoc, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg hn0 hC0]
  have hnear : ∀ᶠ y in 𝓝 (0 : Fin n → WA (we (el L))),
      (∀ a c, ‖Nh (rr _ κ) (R a c) y‖ < η) ∧ ∀ a c c', ‖Nh (rr _ κ) (dR a c c') y‖ < M := by
    refine Filter.Eventually.and (eventually_all.mpr fun a => eventually_all.mpr fun c => ?_)
      (eventually_all.mpr fun a => eventually_all.mpr fun c => eventually_all.mpr fun c' => ?_)
    · refine (contDiff_Nh (two_of h3) (Rl_rr κ) (R a c)).continuous.norm.continuousAt.eventually_lt
        continuousAt_const ?_
      rw [Nh_zero (two_of h3) κ (hR a c), norm_zero]
      exact hη0
    · exact (contDiff_Nh (two_of h3) (Rl_rr κ)
        (dR a c c')).continuous.norm.continuousAt.eventually_lt continuousAt_const (hMs a c c')
  obtain ⟨ρ, hρ0, hρ⟩ := Metric.eventually_nhds_iff.mp hnear
  have hlin (c b : ℝ) (hb : 0 < b) : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| * c < b := by
    have h1 : Continuous fun ε : ℝ => |ε| * c := by fun_prop
    refine h1.continuousAt.eventually_lt continuousAt_const ?_
    rwa [abs_zero, zero_mul]
  have hev := (exists_sol (he := two_of h3) (κ := κ) hR hd h₀ hδ0).and
    ((hlin M ρ hρ0).and ((hlin (‖Vk κ‖ * M) G.r G.r_pos).and (hlin 1 η hη0)))
  obtain ⟨ε, ⟨⟨z, v, hz, hfix, hvfix, hzδ, hvδ⟩, hε1, hε2, hε3⟩, hε0⟩ :=
    ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  rw [mul_one] at hε3
  have hε0' : ε ≠ 0 := ne_of_gt hε0
  have hzM' : ‖z‖ ≤ M := by
    have h1 := norm_le_norm_sub_add z z₀
    linarith
  have hεz : ‖ε • z‖ < ρ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hzM' (abs_nonneg _)).trans_lt hε1
  have hN := hρ (y := ε • z) (by rwa [dist_zero_right])
  have hsm (s : Kub n) (θ : Fin n → ℝ) : ‖ε • Vk κ fun b => ev s θ (z b)‖ < G.r := by
    refine lt_of_le_of_lt ?_ hε2
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans ?_) (abs_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (pi_norm_le_iff_of_nonneg hM0.le).mpr fun b =>
      (norm_ev_le _ _ _).trans ((norm_le_pi_norm z b).trans hzM')
  have hE := EE_zero h3 G hsm (EE_eq hd hz (fun _ _ => rfl) hfix hvfix) hnη (by positivity)
    (hC η ε z hzM' hε3.le (fun a c => (hN.1 a c).le) fun a c c' => (hN.2 a c c').le)
  -- the first order system in pointwise form
  have hq (j : Fin n) (s : Kub n) (θ : Fin n → ℝ) : (Vk κ fun b => ev s θ (v j b)) =
      -(G.J (ε • Vk κ fun b => ev s θ (z b))
        (Vk κ fun b => ev s θ (dd (one_le_of (two_of h3)) j (z b)))) := by
    refine eq_neg_of_add_eq_zero_left ?_
    have h1 : ∀ a, G.Φ a ((Vk κ fun b => ev s θ (v j b)) + G.J (ε • Vk κ fun b => ev s θ (z b))
        (Vk κ fun b => ev s θ (dd (one_le_of (two_of h3)) j (z b)))) = 0 := fun a => by
      rw [← ev_EE h3 G hsm, hE j a, map_zero]
    rw [← G.right (_ + _)]
    simp only [h1]
    exact (Vk κ).map_zero
  let H : Fin n → (Fin n → ℂ) × (Fin n → ℂ) → Fin n → ℂ := fun _ ZP a =>
    -(Complex.I * ZP.2 a) - ∑ c, R a c (ε • Vk κ ZP.1) * ((Vk κ ZP.2 c : ℝ) : ℂ)
  have hreg := reg k hk2 z v hz H (fun j => contDiff_pi.mpr fun a => ?_) (fun j a s θ => ?_)
  rotate_left
  · refine ContDiff.sub (contDiff_const.mul (contDiff_pi.mp contDiff_snd a)).neg
      (ContDiff.sum fun c _ => ContDiff.mul ?_ ?_)
    · exact ((R a c).smooth ⊤).comp (((Vk κ).contDiff.comp contDiff_fst).const_smul ε)
    · exact Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) c).contDiff.comp
        ((Vk κ).contDiff.comp contDiff_snd))
  · have h1 := congrArg (ev s θ) (hE j a)
    simp only [EE, FF, map_sub, map_add, map_smul, ev_inc, map_sum, ev_mul, ev_Nh' h3, dd_rr,
      ev_rr', smul_eq_mul, map_zero] at h1
    change ev s θ (v j a) = -(Complex.I * _) - ∑ c, _
    linear_combination h1
  have hder (p) (hp : p ∈ Om n) := hasFDerivAt_of_partials₂ (isOpen_Om n)
    (g := fun p => ε • Vk κ fun b => fn (z b) p) (a := fun j p => ε • Vk κ fun b => fn (v j b) p)
    (b := fun j p => ε • Vk κ fun b => fn (dd (one_le_of (two_of h3)) j (z b)) p)
    (fun p hp j => ((Vk κ).hasFDerivAt.comp_hasDerivAt (p.1 j)
      (hasDerivAt_pi.mpr fun b => hasDerivAt_fn_fst (hz j b) hp)).const_smul ε)
    (fun p _ j => ((Vk κ).hasFDerivAt.comp_hasDerivAt (p.2 j)
      (hasDerivAt_pi.mpr fun b => hasDerivAt_fn_snd _ j (z b) p)).const_smul ε)
    (fun j => (((Vk κ).continuous.comp (continuous_pi fun b =>
      continuous_fn (v j b))).const_smul ε).continuousOn)
    (fun j => (((Vk κ).continuous.comp (continuous_pi fun b =>
      continuous_fn (dd (one_le_of (two_of h3)) j (z b)))).const_smul ε).continuousOn) hp
  refine ⟨fun p => ε • Vk κ fun b => fn (z b) p, ?_, ?_, fun p => hsm _ _, fun p hp D hD σ τ => ?_,
    fun D hD => ?_⟩
  · exact ((Vk κ).contDiff.comp_contDiffOn (contDiffOn_pi.mpr hreg)).const_smul ε
  · have h1 (b : Fin n) : fn (z b) (cc n) = 0 := by
      rw [fn, cl_cc, ← hfix b]
      change ev (ctr n) 0 _ = 0
      rw [map_add, ev_nz, add_zero]
      exact ev_nz _
    simp only [h1]
    exact (congrArg (ε • ·) (Vk κ).map_zero).trans (smul_zero ε)
  · rw [hD.unique (hder p hp), asm_apply, asm_apply]
    have h1 (j : Fin n) : (Vk κ fun b => fn (v j b) p) = -(G.J (ε • Vk κ fun b => fn (z b) p)
        (Vk κ fun b => fn (dd (one_le_of (two_of h3)) j (z b)) p)) := hq j _ _
    have h2 : ∀ y, G.J (ε • Vk κ fun b => fn (z b) p) (G.J (ε • Vk κ fun b => fn (z b) p) y) =
        -y := G.sq _ (hsm (cl p.1) p.2)
    simp only [h1, map_add, map_sum, map_smul, map_neg, h2, smul_neg, neg_neg, Pi.neg_apply,
      neg_smul]
    exact add_comm _ _
  · rw [hD.unique (hder _ cc_mem)]
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    obtain ⟨σ, τ⟩ := p
    rw [asm_apply] at hp
    have hexp : (1 : ℝ) ≤ Real.exp (1 / 2) := Real.one_le_exp (by norm_num)
    refine inj_aux (A := fun j a => fn (v j a) (cc n))
      (B := fun j a => fn (dd (one_le_of (two_of h3)) j (z a)) (cc n))
      (e := Real.exp (1 / 2)) (q := (K + 1) * δ) hexp ?_ (fun j a => ?_) (fun j a => ?_)
      fun a => ?_
    · rw [hδq, ← two_mul, ← mul_assoc, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    · have h1 : (if j = a then ((Real.exp (1 / 2) : ℝ) : ℂ) else 0) = fn (v₀ j a) (cc n) := by
        change _ = ev _ _ (-(Complex.I • inc _ (dd _ j (z00 _ a))))
        rw [map_neg, map_smul, ev_inc]
        change _ = -(Complex.I • fn (dd _ j (z00 _ a)) (cc n))
        rw [fn_dd_z00]
        split_ifs
        · rw [smul_eq_mul, ← mul_assoc, Complex.I_mul_I]
          ring
        · rw [smul_zero, neg_zero]
      rw [h1, fn, fn, ← map_sub]
      refine (norm_ev_le _ _ _).trans ?_
      have h2 : ‖v j a - v₀ j a‖ ≤ ‖v - v₀‖ :=
        (norm_le_pi_norm (v j - v₀ j) a).trans (norm_le_pi_norm (v - v₀) j)
      nlinarith
    · rw [← fn_dd_z00 (one_le_of (two_of h3)) j a, fn, fn, ← map_sub, ← map_sub]
      refine (norm_ev_le _ _ _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
      have h2 : ‖z a - z00 _ a‖ ≤ δ := (norm_le_pi_norm (z - z₀) a).trans hzδ
      have h4 : ‖dd (one_le_of (two_of h3)) j‖ ≤ K :=
        Finset.single_le_sum (f := fun j => ‖dd (one_le_of (two_of h3)) j‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      exact mul_le_mul (h4.trans (by linarith)) h2 (norm_nonneg _) (by positivity)
    · have h1 := congrArg (G.Φ a) hp
      simp only [map_add, map_sum, map_smul, map_zero, G.left, Complex.real_smul] at h1
      have h2 : (ε : ℂ) * (∑ j, (σ j : ℂ) * fn (v j a) (cc n) +
          ∑ j, (τ j : ℂ) * fn (dd (one_le_of (two_of h3)) j (z a)) (cc n)) = 0 := by
        rw [← h1, mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
      exact (mul_eq_zero.mp h2).resolve_left (by exact_mod_cast hε0')

end

/-! ### Coordinates and cutoffs for an almost complex structure -/

section

open scoped FourierTransform SchwartzMap

variable {n : ℕ}

/-- Complex linear coordinates for a linear complex structure. -/
private theorem exists_coord
    (J : EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n)))
    (hJ : ∀ y, J (J y) = -y) :
    ∃ A : EuclideanSpace ℝ (Fin (2 * n)) ≃L[ℝ] (Fin n → ℂ), ∀ y, A (J y) = Complex.I • A y := by
  let K : AlmostComplexStructure (EuclideanSpace ℝ (Fin (2 * n))) := ⟨J, hJ⟩
  let instLocalAuto2 := K.complexModule
  have := K.isScalarTower
  have h1 := K.finrank_eq_two_mul
  rw [finrank_euclideanSpace, Fintype.card_fin] at h1
  have : Module.Finite ℂ (EuclideanSpace ℝ (Fin (2 * n))) := Module.Finite.right ℝ ℂ _
  have h2 : Module.finrank ℂ (EuclideanSpace ℝ (Fin (2 * n))) = Module.finrank ℂ (Fin n → ℂ) := by
    rw [Module.finrank_fin_fun]
    omega
  let B := LinearEquiv.ofFinrankEq _ _ h2
  refine ⟨(B.restrictScalars ℝ).toContinuousLinearEquiv, fun y => ?_⟩
  have h3 : B (Complex.I • y) = Complex.I • B y := B.map_smul _ _
  rw [K.complexModule_I_smul y] at h3
  exact h3

/-- Every real linear map from complex coordinates has the form used for the system. -/
private theorem exists_kappa {N : ℕ} (T : (Fin n → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    ∃ κ : Fin N → Fin n → ℂ, Vk κ = T := by
  refine ⟨fun c b => (1 / 2 : ℂ) * ((T (Pi.single b 1) c : ℝ) -
    (T (Pi.single b Complex.I) c : ℝ) * Complex.I), ?_⟩
  refine ContinuousLinearMap.ext fun z => ?_
  ext c
  rw [Vk_apply]
  have h1 : z = ∑ b, ((z b).re • (Pi.single b (1 : ℂ) : Fin n → ℂ) +
      (z b).im • (Pi.single b Complex.I : Fin n → ℂ)) := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne' hb]
    · simp
  conv_rhs => rw [h1]
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_add, map_smul, map_smul]
  simp
  ring

private theorem exists_geo {U : Set (EuclideanSpace ℝ (Fin (2 * n)))} (hU : IsOpen U)
    {J : EuclideanSpace ℝ (Fin (2 * n)) →
      EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n))}
    (hJ : ContDiffOn ℝ ∞ J U) (hsq : ∀ x ∈ U, ∀ y, J x (J x y) = -y)
    (htor : ∀ x ∈ U, ∀ y y', fderiv ℝ J x (J x y) y' - fderiv ℝ J x (J x y') y +
      J x (fderiv ℝ J x y' y) - J x (fderiv ℝ J x y y') = 0)
    {x : EuclideanSpace ℝ (Fin (2 * n))} (hx : x ∈ U) :
    ∃ (κ : Fin (2 * n) → Fin n → ℂ)
      (R : Fin n → Fin (2 * n) → 𝓢(EuclideanSpace ℝ (Fin (2 * n)), ℂ))
      (dR : Fin n → Fin (2 * n) → Fin (2 * n) → 𝓢(EuclideanSpace ℝ (Fin (2 * n)), ℂ))
      (G : Geo κ R dR), (∀ a c, R a c 0 = 0) ∧ IsD R dR ∧ (∀ y, ‖y‖ < G.r → x + y ∈ U) ∧
        ∀ y, G.J y = J (x + y) := by
  obtain ⟨A, hA⟩ := exists_coord (J x) (hsq x hx)
  obtain ⟨κ, hκ⟩ := exists_kappa (A.symm : (Fin n → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n)))
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp hU x hx
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (2 * n))) :=
    ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  have hmem (y : EuclideanSpace ℝ (Fin (2 * n))) (hy : ‖y‖ < ρ) : x + y ∈ U := by
    refine hρU ?_
    rwa [mem_ball_iff_norm, add_sub_cancel_left]
  let Φ : Fin n → EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℂ := fun a =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) a).comp
      (A : EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] (Fin n → ℂ))
  let bs : Fin (2 * n) → EuclideanSpace ℝ (Fin (2 * n)) := fun c => EuclideanSpace.single c 1
  let S : Fin n → Fin (2 * n) → EuclideanSpace ℝ (Fin (2 * n)) → ℂ := fun a c y =>
    χ y • Φ a (J (x + y) (bs c) - J x (bs c))
  have hSs (a : Fin n) (c : Fin (2 * n)) : HasCompactSupport (S a c) := by
    exact χ.hasCompactSupport.smul_right
  have hSc (a : Fin n) (c : Fin (2 * n)) : ContDiff ℝ ∞ (S a c) := by
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases hy : ‖y‖ < ρ
    · refine χ.contDiff.contDiffAt.smul ((Φ a).contDiff.contDiffAt.comp y ?_)
      refine ContDiffAt.sub (ContDiffAt.clm_apply ?_ contDiffAt_const) contDiffAt_const
      exact ContDiffAt.comp y (hJ.contDiffAt (hU.mem_nhds (hmem y hy)))
        (contDiffAt_const.add contDiffAt_id)
    · have h1 : y ∉ tsupport (S a c) := by
        intro h
        have h2 := (closure_mono (Function.support_smul_subset_left (χ : _ → ℝ) _)) h
        have h3 : y ∈ tsupport (χ : EuclideanSpace ℝ (Fin (2 * n)) → ℝ) := h2
        rw [χ.tsupport_eq, mem_closedBall_zero_iff] at h3
        change ‖y‖ ≤ ρ / 2 at h3
        linarith
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp h1)
  let R : Fin n → Fin (2 * n) → 𝓢(EuclideanSpace ℝ (Fin (2 * n)), ℂ) := fun a c =>
    (hSs a c).toSchwartzMap (hSc a c)
  let dR : Fin n → Fin (2 * n) → Fin (2 * n) → 𝓢(EuclideanSpace ℝ (Fin (2 * n)), ℂ) :=
    fun a c c' => ((hSs a c).fderiv_apply (𝕜 := ℝ) (bs c')).toSchwartzMap
      (((hSc a c).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  have hRa (a c y) : R a c y = S a c y := rfl
  have hdRa (a c c' y) : dR a c c' y = fderiv ℝ (S a c) y (bs c') := rfl
  have hexp (y : EuclideanSpace ℝ (Fin (2 * n))) : ∑ c, y c • bs c = y := by
    ext i
    simp [bs, WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
  have hJd (y) (hy : ‖y‖ < ρ) : HasFDerivAt (fun y => J (x + y)) (fderiv ℝ J (x + y)) y := by
    have h1 : HasFDerivAt J (fderiv ℝ J (x + y)) (x + y) :=
      ((hJ.contDiffAt (hU.mem_nhds (hmem y hy))).differentiableAt (by simp)).hasFDerivAt
    have h2 := h1.comp y ((hasFDerivAt_id y).const_add x)
    rwa [ContinuousLinearMap.comp_id] at h2
  have hone (y : EuclideanSpace ℝ (Fin (2 * n))) (hy : ‖y‖ < ρ / 4) : ∀ᶠ y' in 𝓝 y, χ y' = 1 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy)] with y' hy'
    exact χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy')
  have hSd (a c y) (hy : ‖y‖ < ρ / 4) (v : EuclideanSpace ℝ (Fin (2 * n))) :
      fderiv ℝ (S a c) y v = Φ a (fderiv ℝ J (x + y) v (bs c)) := by
    have h1 : HasFDerivAt (fun y => Φ a (J (x + y) (bs c) - J x (bs c)))
        ((Φ a).comp ((ContinuousLinearMap.apply ℝ _ (bs c)).comp (fderiv ℝ J (x + y)))) y :=
      (Φ a).hasFDerivAt.comp y (((ContinuousLinearMap.apply ℝ _ (bs c)).hasFDerivAt.comp y
        (hJd y (by linarith))).sub_const _)
    have h2 := h1.congr_of_eventuallyEq (f₁ := S a c) (by
      filter_upwards [hone y hy] with y' hy'
      change χ y' • _ = _
      rw [hy', one_smul])
    rw [h2.fderiv]
    rfl
  refine ⟨κ, R, dR, ⟨fun y => J (x + y), fun y => fderiv ℝ J (x + y), J x, Φ, ρ / 4,
    by positivity, fun y hy => hJd y (by linarith), fun y hy => hsq _ (hmem y (by linarith)),
    fun y hy => htor _ (hmem y (by linarith)), fun y hy a v => ?_, fun y hy a v v' => ?_,
    fun a y => ?_, fun z a => ?_, fun y => ?_⟩, fun a c => ?_, fun a c y => ?_,
    fun y hy => hmem y ?_, fun y => rfl⟩
  · simp only [hRa, S, (hone y hy).self_of_nhds, one_smul]
    conv_rhs => rw [← hexp v]
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, map_smul, ← smul_sub, map_smul, Complex.real_smul, mul_comm]
  · conv_rhs => rw [← hexp v, ← hexp v']
    simp only [hdRa, hSd _ _ _ hy, map_sum, sum_apply, map_smul,
      smul_apply, Complex.real_smul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
    ring
  · change A (J x y) a = _
    rw [hA]
    rfl
  · change A (Vk κ z) a = z a
    rw [hκ]
    exact congrFun (A.apply_symm_apply z) a
  · change Vk κ (A y) = y
    rw [hκ]
    exact A.symm_apply_apply y
  · change χ 0 • Φ a (J (x + 0) (bs c) - J x (bs c)) = 0
    rw [add_zero, sub_self, map_zero, smul_zero]
  · have h1 : HasFDerivAt (S a c) (fderiv ℝ (S a c) y) y :=
      ((hSc a c).differentiable (by simp) y).hasFDerivAt
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    conv_lhs => rw [← hexp v]
    rw [map_sum, sum_apply]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [map_smul]
    rfl
  · change ‖y‖ < ρ / 4 at hy
    linarith

end

/-! ### Charts of finite class and their smoothness -/

section

variable {n : ℕ}

/-- The model of the source of a chart. -/
private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin (2 * n))

/-- The model of the target of a chart. -/
private abbrev Cn (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- A holomorphic chart of class `k` for the structure `J`. -/
private def Ch (J : Rn n → Rn n →L[ℝ] Rn n) (U : Set (Rn n)) (k : ℕ)
    (φ : OpenPartialHomeomorph (Rn n) (Cn n)) : Prop :=
  φ.source ⊆ U ∧ ContDiffOn ℝ k φ φ.source ∧
    ∀ y ∈ φ.source, ∃ f' : Rn n ≃L[ℝ] Cn n, HasFDerivAt φ (f' : Rn n →L[ℝ] Cn n) y ∧
      ∀ v, f' (J y v) = Complex.I • f' v

/-- Real and imaginary parts. -/
private noncomputable def ri (n : ℕ) : Cn n ≃L[ℝ] (Fin n → ℝ) × (Fin n → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w => (fun i => (w i).re, fun i => (w i).im)
      invFun := fun p => WithLp.toLp 2 fun i => ⟨p.1 i, p.2 i⟩
      map_add' := fun w w' => by
        ext i <;> simp
      map_smul' := fun r w => by
        ext i <;> simp
      left_inv := fun w => by
        ext i
        rfl
      right_inv := fun p => rfl }

private theorem ri_I (w : Cn n) : ri n (Complex.I • w) = (-(ri n w).2, (ri n w).1) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change (Complex.I * w i).re = -(w i).im
    simp
  · change (Complex.I * w i).im = (w i).re
    simp

/-- A pseudoholomorphic local parametrisation gives a chart. -/
private theorem chart_of_map {k : ℕ} (hk : 1 ≤ k) {J : Rn n → Rn n →L[ℝ] Rn n} {U : Set (Rn n)}
    {x : Rn n} {u : (Fin n → ℝ) × (Fin n → ℝ) → Rn n} {O : Set ((Fin n → ℝ) × (Fin n → ℝ))}
    (hO : IsOpen O) {c : (Fin n → ℝ) × (Fin n → ℝ)} (hc : c ∈ O) (hu : ContDiffOn ℝ k u O)
    (hx : u c = x) (hU : ∀ p ∈ O, u p ∈ U)
    (hD : ∀ p ∈ O, ∀ D : (Fin n → ℝ) × (Fin n → ℝ) →L[ℝ] Rn n, HasFDerivAt u D p →
      ∀ σ τ, D (-τ, σ) = J (u p) (D (σ, τ)))
    (hinj : ∀ D : (Fin n → ℝ) × (Fin n → ℝ) →L[ℝ] Rn n, HasFDerivAt u D c →
      Function.Injective D) :
    ∃ φ : OpenPartialHomeomorph (Rn n) (Cn n), x ∈ φ.source ∧ Ch J U k φ := by
  have hk0 : ((k : ℕ) : WithTop ℕ∞) ≠ 0 := by
    have : k ≠ 0 := by omega
    exact_mod_cast this
  have hk1 : (1 : WithTop ℕ∞) ≤ ((k : ℕ) : WithTop ℕ∞) := by exact_mod_cast hk
  set F : Cn n → Rn n := fun w => u (ri n w) with hF
  set O' : Set (Cn n) := ri n ⁻¹' O with hO'
  have hO'o : IsOpen O' := hO.preimage (ri n).continuous
  set a : Cn n := (ri n).symm c with ha
  have hac : ri n a = c := (ri n).apply_symm_apply c
  have haO : a ∈ O' := by
    change ri n a ∈ O
    rwa [hac]
  have hFk : ContDiffOn ℝ k F O' := hu.comp (ri n).contDiff.contDiffOn fun _ h => h
  have hFd (w) (hw : w ∈ O') : HasFDerivAt F (fderiv ℝ F w) w :=
    ((hFk.contDiffAt (hO'o.mem_nhds hw)).differentiableAt hk0).hasFDerivAt
  have hud (p) (hp : p ∈ O) : HasFDerivAt u (fderiv ℝ u p) p :=
    ((hu.contDiffAt (hO.mem_nhds hp)).differentiableAt hk0).hasFDerivAt
  have hFu (w) (hw : w ∈ O') : fderiv ℝ F w = (fderiv ℝ u (ri n w)).comp
      (ri n : Cn n →L[ℝ] (Fin n → ℝ) × (Fin n → ℝ)) :=
    ((hud _ hw).comp w (ri n).hasFDerivAt).fderiv
  have hFJ (w) (hw : w ∈ O') (v : Cn n) :
      fderiv ℝ F w (Complex.I • v) = J (F w) (fderiv ℝ F w v) := by
    rw [hFu w hw]
    change fderiv ℝ u (ri n w) (ri n (Complex.I • v)) = J (F w) (fderiv ℝ u (ri n w) (ri n v))
    rw [ri_I]
    exact hD _ hw _ (hud _ hw) _ _
  have hinj' : Function.Injective (fderiv ℝ F a) := by
    rw [hFu a haO, hac]
    exact (hinj _ (hud c hc)).comp (ri n).injective
  have hfr : Module.finrank ℝ (Cn n) = Module.finrank ℝ (Rn n) := by
    rw [(ri n).toLinearEquiv.finrank_eq]
    simp [two_mul]
  let A : Cn n ≃L[ℝ] Rn n := (LinearEquiv.ofInjectiveOfFinrankEq
    (fderiv ℝ F a : Cn n →ₗ[ℝ] Rn n) hinj' hfr).toContinuousLinearEquiv
  have hA : (A : Cn n →L[ℝ] Rn n) = fderiv ℝ F a := by
    ext v
    rfl
  have hFa : ContDiffAt ℝ k F a := hFk.contDiffAt (hO'o.mem_nhds haO)
  have hFA : HasFDerivAt F (A : Cn n →L[ℝ] Rn n) a := hA ▸ hFd a haO
  let e := hFa.toOpenPartialHomeomorph F hFA hk0
  have hae : a ∈ e.source := hFa.mem_toOpenPartialHomeomorph_source hFA hk0
  have heF : (e : Cn n → Rn n) = F := hFa.toOpenPartialHomeomorph_coe hFA hk0
  have hcont : ContinuousAt (fderiv ℝ F) a :=
    (hFa.fderiv_right (m := 0) (by simpa using hk1)).continuousAt
  have hnb : ∀ᶠ w in 𝓝 a, fderiv ℝ F w ∈ range ((↑) : (Cn n ≃L[ℝ] Rn n) → Cn n →L[ℝ] Rn n) :=
    hcont.eventually (by rw [← hA]; exact A.nhds)
  obtain ⟨W, hWs, hWo, haW⟩ := mem_nhds_iff.mp (hnb.and (hO'o.mem_nhds haO))
  let ψ := e.restrOpen W hWo
  have hψs : ψ.source = e.source ∩ W := e.restrOpen_source W hWo
  have hψF : (ψ : Cn n → Rn n) = F := heF
  have haψ : a ∈ ψ.source := by
    rw [hψs]
    exact ⟨hae, haW⟩
  have hFax : F a = x := by
    change u (ri n a) = x
    rw [hac, hx]
  have hpt (y) (hy : y ∈ ψ.target) : ψ.symm y ∈ O' ∧ F (ψ.symm y) = y ∧
      ∃ f' : Cn n ≃L[ℝ] Rn n, (f' : Cn n →L[ℝ] Rn n) = fderiv ℝ F (ψ.symm y) := by
    have h1 : ψ.symm y ∈ ψ.source := ψ.map_target hy
    have h2 := h1
    rw [hψs] at h2
    refine ⟨(hWs h2.2).2, ?_, (hWs h2.2).1⟩
    rw [← hψF]
    exact ψ.right_inv hy
  refine ⟨ψ.symm, ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · change x ∈ ψ.target
    rw [← hFax, ← hψF]
    exact ψ.map_source haψ
  · obtain ⟨h1, h2, -⟩ := hpt y hy
    rw [← h2]
    exact hU _ h1
  · obtain ⟨h1, h2, f', hf'⟩ := hpt y hy
    refine (ψ.contDiffAt_symm (f₀' := f') hy ?_ ?_).contDiffWithinAt
    · rw [hψF, hf']
      exact hFd _ h1
    · rw [hψF]
      exact hFk.contDiffAt (hO'o.mem_nhds h1)
  · obtain ⟨h1, h2, f', hf'⟩ := hpt y hy
    refine ⟨f'.symm, ψ.hasFDerivAt_symm hy ?_, fun v => ?_⟩
    · rw [hψF, hf']
      exact hFd _ h1
    · have h3 := hFJ _ h1 (f'.symm v)
      rw [← hf', h2] at h3
      apply f'.injective
      rw [f'.apply_symm_apply]
      refine Eq.trans ?_ h3.symm
      change J y v = J y (f' (f'.symm v))
      rw [f'.apply_symm_apply]

/-- A chart of class one is of every class when charts of every class exist. -/
private theorem Ch.smooth {J : Rn n → Rn n →L[ℝ] Rn n} {U : Set (Rn n)}
    (hU : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ U, ∃ φ : OpenPartialHomeomorph (Rn n) (Cn n),
      x ∈ φ.source ∧ Ch J U k φ)
    {φ : OpenPartialHomeomorph (Rn n) (Cn n)} (h : Ch J U 1 φ) : ContDiffOn ℝ ∞ φ φ.source := by
  refine contDiffOn_infty.mpr fun k y hy => ?_
  obtain ⟨ψ, hyψ, hψU, hψk, hψ⟩ := hU (k + 1) (by omega) y (h.1 hy)
  set O : Set (Cn n) := ψ.target ∩ ψ.symm ⁻¹' φ.source with hO
  have hOo : IsOpen O := ψ.symm.isOpen_inter_preimage φ.open_source
  have hτ : DifferentiableOn ℂ (φ ∘ ψ.symm) O := by
    intro w hw
    obtain ⟨g', hg, hgJ⟩ := hψ _ (ψ.map_target hw.1)
    obtain ⟨f', hf, hfJ⟩ := h.2.2 _ hw.2
    have h1 : HasFDerivAt ψ.symm (g'.symm : Cn n →L[ℝ] Rn n) w := ψ.hasFDerivAt_symm hw.1 hg
    have h2 := HasFDerivAt.comp w hf h1
    let B : Cn n →ₗ[ℂ] Cn n :=
      { toFun := fun v => f' (g'.symm v)
        map_add' := fun v v' => by rw [map_add, map_add]
        map_smul' := fun c v => by
          have h3 (v : Cn n) : f' (g'.symm (Complex.I • v)) = Complex.I • f' (g'.symm v) := by
            rw [← hfJ]
            congr 1
            rw [g'.symm_apply_eq, hgJ, g'.apply_symm_apply]
          have h4 (r : ℝ) (v : Cn n) : (r : ℂ) • v = r • v := by
            ext i
            simp
          have h5 (v : Cn n) : c • v = c.re • v + c.im • (Complex.I • v) := by
            conv_lhs => rw [← Complex.re_add_im c]
            rw [add_smul, mul_smul, h4, h4]
          rw [RingHom.id_apply, h5, h5 (f' _), map_add, map_add, map_smul, map_smul, map_smul,
            map_smul, h3] }
    exact (hasFDerivAt_of_restrictScalars ℝ (f' := B.toContinuousLinearMap) h2
      (by ext v; rfl)).differentiableAt.differentiableWithinAt
  have hτk : ContDiffOn ℝ k (φ ∘ ψ.symm) O :=
    (MathlibExt.SeveralComplexVariables.contDiffOn_of_differentiableOn_of_isOpen hOo hτ
      (n := (k : ℕ))).restrict_scalars ℝ
  have hyO : ψ y ∈ O := ⟨ψ.map_source hyψ, by
    change ψ.symm (ψ y) ∈ φ.source
    rwa [ψ.left_inv hyψ]⟩
  have h6 : ContDiffAt ℝ k ((φ ∘ ψ.symm) ∘ ψ) y :=
    (hτk.contDiffAt (hOo.mem_nhds hyO)).comp y ((hψk.contDiffAt
      (ψ.open_source.mem_nhds hyψ)).of_le (by exact_mod_cast Nat.le_succ k))
  refine (h6.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [ψ.open_source.mem_nhds hyψ] with y' hy'
  change φ y' = φ (ψ.symm (ψ y'))
  rw [ψ.left_inv hy']

/-- The local integrability statement assembled from charts of every finite class. -/
private theorem final_of_charts {J : Rn n → Rn n →L[ℝ] Rn n} {U : Set (Rn n)}
    (hU : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ U, ∃ φ : OpenPartialHomeomorph (Rn n) (Cn n),
      x ∈ φ.source ∧ Ch J U k φ) {x : Rn n} (hx : x ∈ U) :
    ∃ φ : OpenPartialHomeomorph (Rn n) (Cn n), x ∈ φ.source ∧ φ.source ⊆ U ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      ∀ y ∈ φ.source, ∀ v, fderiv ℝ φ y (J y v) = Complex.I • fderiv ℝ φ y v := by
  obtain ⟨φ, hxφ, h⟩ := hU 1 le_rfl x hx
  have hs := h.smooth hU
  refine ⟨φ, hxφ, h.1, hs, fun w hw => ?_, fun y hy v => ?_⟩
  · have hy := φ.map_target hw
    obtain ⟨f', hf, -⟩ := h.2.2 _ hy
    exact (φ.contDiffAt_symm hw hf (hs.contDiffAt (φ.open_source.mem_nhds hy))).contDiffWithinAt
  · obtain ⟨f', hf, hJ⟩ := h.2.2 y hy
    rw [hf.fderiv]
    exact hJ v

end

/-! ### Charts from vanishing torsion -/

section

variable {n : ℕ}

/-- The torsion identity for constant vector fields. -/
private theorem tor_of_bracket {J : Rn n → Rn n →L[ℝ] Rn n} {x : Rn n} (hd : DifferentiableAt ℝ J x)
    (y y' : Rn n) (h : VectorField.lieBracket ℝ (fun z => J z y) (fun z => J z y') x -
      J x (VectorField.lieBracket ℝ (fun z => J z y) (fun _ => y') x) -
      J x (VectorField.lieBracket ℝ (fun _ => y) (fun z => J z y') x) -
      VectorField.lieBracket ℝ (fun _ => y) (fun _ => y') x = 0) :
    fderiv ℝ J x (J x y) y' - fderiv ℝ J x (J x y') y + J x (fderiv ℝ J x y' y) -
      J x (fderiv ℝ J x y y') = 0 := by
  have h1 (y : Rn n) : fderiv ℝ (fun z => J z y) x =
      (ContinuousLinearMap.apply ℝ (Rn n) y).comp (fderiv ℝ J x) :=
    ((ContinuousLinearMap.apply ℝ (Rn n) y).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  simp only [VectorField.lieBracket, h1, fderiv_const_apply, zero_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, zero_sub, sub_zero,
    map_neg, sub_neg_eq_add] at h
  exact h

/-- Pseudoholomorphic charts of every finite class. -/
private theorem exists_chart {U : Set (Rn n)} (hU : IsOpen U) {J : Rn n → Rn n →L[ℝ] Rn n}
    (hJ : ContDiffOn ℝ ∞ J U) (hsq : ∀ x ∈ U, ∀ y, J x (J x y) = -y)
    (htor : ∀ x ∈ U, ∀ y y', fderiv ℝ J x (J x y) y' - fderiv ℝ J x (J x y') y +
      J x (fderiv ℝ J x y' y) - J x (fderiv ℝ J x y y') = 0) (k : ℕ) (hk : 1 ≤ k) {x : Rn n}
    (hx : x ∈ U) : ∃ φ : OpenPartialHomeomorph (Rn n) (Cn n), x ∈ φ.source ∧ Ch J U k φ := by
  obtain ⟨κ, R, dR, G, hR, hd, hG, hGJ⟩ := exists_geo hU hJ hsq htor hx
  obtain ⟨u, hu, hu0, hur, huD, hui⟩ := exists_map G hR hd k
  have h1 (p) (D : (Fin n → ℝ) × (Fin n → ℝ) →L[ℝ] Rn n)
      (h : HasFDerivAt (fun p => x + u p) D p) : HasFDerivAt u D p := by
    simpa using h.const_add (-x)
  refine chart_of_map hk (u := fun p => x + u p) (isOpen_Om n) cc_mem (contDiffOn_const.add hu)
    (by simp only [hu0, add_zero]) (fun p _ => hG _ (hur p)) (fun p hp D hD σ τ => ?_)
    fun D hD => hui D (h1 _ D hD)
  rw [huD p hp D (h1 p D hD) σ τ, hGJ]

end

end MathlibExt.Geometry.WienerCharts

@[expose] public section

namespace MathlibExt.Geometry.NewlanderNirenbergWanted
namespace Geometry
namespace NewlanderNirenberg

open Set
open scoped ContDiff

set_option linter.dupNamespace false in
/-- **Model space $\mathbb{R}^{2n}$ for the Newlander–Nirenberg theorem.** For a natural number
$n$, $E_n$ is the Euclidean space $\mathbb{R}^{2n}$, the model space carrying the almost complex
structure. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (2 * n))

set_option linter.dupNamespace false in
/-- **Nijenhuis tensor.** Let $n$ be a natural number, let $J$ assign to each point
$y \in \mathbb{R}^{2n}$ a real linear map $J(y) : \mathbb{R}^{2n} \to \mathbb{R}^{2n}$, and let
$V, W : \mathbb{R}^{2n} \to \mathbb{R}^{2n}$ be vector fields. Write $JV$ for the vector field
$y \mapsto J(y)V(y)$ and $[V, W]$ for the Lie bracket of vector fields. The Nijenhuis tensor of
$J$ at a point $x \in \mathbb{R}^{2n}$ is
$$N(V, W)(x) = [JV, JW](x) - J(x)[JV, W](x) - J(x)[V, JW](x) - [V, W](x).$$

For an almost complex structure the last term is $J^2[V, W]$, so this is the usual torsion of
$J$. When $J$ is an almost complex structure on an open set $U \subseteq \mathbb{R}^{2n}$, the
expression is $C^\infty(U)$-bilinear in $V$ and $W$ on $U$: the terms involving the derivatives
of $V$ and $W$ cancel using $J^2 = -1$, so the value at a point $x$ of $U$ depends only on
$V(x)$, $W(x)$ and the derivative of $J$ there. -/
noncomputable def nijenhuis {n : ℕ} (J : E n → E n →L[ℝ] E n)
    (V W : E n → E n) (x : E n) : E n :=
  VectorField.lieBracket ℝ (fun y ↦ J y (V y)) (fun y ↦ J y (W y)) x
    - J x (VectorField.lieBracket ℝ (fun y ↦ J y (V y)) W x)
    - J x (VectorField.lieBracket ℝ V (fun y ↦ J y (W y)) x)
    - VectorField.lieBracket ℝ V W x

set_option linter.dupNamespace false in
/-- **Almost complex structure on a subset of $\mathbb{R}^{2n}$.** Let $n$ be a natural number,
let $U \subseteq \mathbb{R}^{2n}$ and let $J$ assign to each point $y \in \mathbb{R}^{2n}$ a real
linear map $J(y) : \mathbb{R}^{2n} \to \mathbb{R}^{2n}$. Then $J$ is an almost complex structure
on $U$ if $J$ is $C^\infty$ on $U$ and $J(x)(J(x)v) = -v$ for every $x \in U$ and every
$v \in \mathbb{R}^{2n}$. -/
def IsAlmostComplexOn {n : ℕ} (J : E n → E n →L[ℝ] E n) (U : Set (E n)) : Prop :=
  ContDiffOn ℝ ∞ J U ∧ ∀ x ∈ U, ∀ v : E n, J x (J x v) = -v

set_option linter.dupNamespace false in
/-- **Vanishing of the Nijenhuis tensor on a set.** Let $n$ be a natural number, let
$U \subseteq \mathbb{R}^{2n}$, let $J$ assign to each point $y \in \mathbb{R}^{2n}$ a real linear
map $J(y) : \mathbb{R}^{2n} \to \mathbb{R}^{2n}$, and write $N$ for the Nijenhuis tensor of $J$.
The Nijenhuis tensor of $J$ vanishes on $U$ if $N(V, W)(x) = 0$ for all $C^\infty$ vector fields
$V, W : \mathbb{R}^{2n} \to \mathbb{R}^{2n}$ and every $x \in U$.

The vector fields range over globally smooth fields, which is the textbook hypothesis. Whenever
$U$ is open and $J$ is an almost complex structure on $U$ this is equivalent to the pointwise
condition: the tensor is bilinear over functions, and constant vector fields already realize
every pair of tangent vectors. -/
def NijenhuisVanishesOn {n : ℕ} (J : E n → E n →L[ℝ] E n) (U : Set (E n)) : Prop :=
  ∀ V W : E n → E n, ContDiff ℝ ∞ V → ContDiff ℝ ∞ W →
    ∀ x ∈ U, nijenhuis J V W x = 0

set_option linter.dupNamespace false in
/-- **Newlander–Nirenberg theorem.** Let $n$ be a natural number, let $U \subseteq \mathbb{R}^{2n}$
be open and let $J$ be an almost complex structure on $U$ whose Nijenhuis tensor vanishes on $U$.
Then every $x \in U$ has holomorphic coordinates for $J$: there are open sets
$S \subseteq \mathbb{R}^{2n}$ and $T \subseteq \mathbb{C}^n$ with $x \in S \subseteq U$ and a
homeomorphism $\varphi : S \to T$ such that $\varphi$ is $C^\infty$ on $S$, $\varphi^{-1}$ is
$C^\infty$ on $T$ (both as maps of real vector spaces), and for every $y \in S$ and every
$v \in \mathbb{R}^{2n}$ the real derivative of $\varphi$ satisfies
$D\varphi(y)(J(y)v) = i \, D\varphi(y)v$.

Source: A. Newlander and L. Nirenberg,
`Complex analytic coordinates in almost complex manifolds`, Annals of Math, 65 (3) 1957, 391-404.
Via leanprover/lean-eval@38361be, problem `newlander_nirenberg`. -/
public theorem newlander_nirenberg {n : ℕ} {U : Set (E n)} (_hU : IsOpen U)
    (J : E n → E n →L[ℝ] E n) (_hJ : IsAlmostComplexOn J U)
    (_hN : NijenhuisVanishesOn J U) {x : E n} (_hx : x ∈ U) :
    ∃ φ : OpenPartialHomeomorph (E n) (EuclideanSpace ℂ (Fin n)),
      x ∈ φ.source ∧ φ.source ⊆ U ∧
      ContDiffOn ℝ ∞ (φ : E n → EuclideanSpace ℂ (Fin n)) φ.source ∧
      ContDiffOn ℝ ∞ (φ.symm : EuclideanSpace ℂ (Fin n) → E n) φ.target ∧
      ∀ y ∈ φ.source, ∀ v : E n,
        fderiv ℝ (φ : E n → EuclideanSpace ℂ (Fin n)) y (J y v)
          = Complex.I • fderiv ℝ (φ : E n → EuclideanSpace ℂ (Fin n)) y v := by
  refine WienerCharts.final_of_charts (fun k hk y hy => WienerCharts.exists_chart _hU _hJ.1 _hJ.2
    (fun z hz v w => ?_) k hk hy) _hx
  exact WienerCharts.tor_of_bracket ((_hJ.1.contDiffAt (_hU.mem_nhds hz)).differentiableAt
    (by simp)) v w (_hN (fun _ => v) (fun _ => w) contDiff_const contDiff_const z hz)

end NewlanderNirenberg
end Geometry

end MathlibExt.Geometry.NewlanderNirenbergWanted
