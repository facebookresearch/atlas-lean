/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.IteratedCoordinatePartials
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ExtendFrom

/-!
# Characteristic profiles of a wave on a half-line

Let $c > 0$. A classical solution of the wave equation $u_{tt} = c^2 u_{xx}$ in the open quadrant
$x > 0$, $t > 0$ is a sum $u(x, t) = F(x + ct) + G(x - ct)$ of two profiles. Normalized by
$F(0^+) = G(0)$, the initial displacement $g$ and velocity $h$ determine both profiles at positive
arguments,

$$F(s) = \frac{g(s)}{2} + \frac{1}{2c}\int_0^s h, \qquad
G(s) = \frac{g(s)}{2} - \frac{1}{2c}\int_0^s h \qquad (s > 0),$$

but they do not determine $G$ at negative arguments, which the solution uses where $0 < x < ct$.

## Main definitions

* `MathlibExt.Analysis.PDE.HalfLineWave.openQuadrant`: the open quadrant $x > 0$, $t > 0$.
* `MathlibExt.Analysis.PDE.HalfLineWave.IsHalfLineWaveSolution`: a classical solution of the wave
  equation in the quadrant, with initial displacement and velocity as traces at $t = 0$.
* `MathlibExt.Analysis.PDE.HalfLineWave.IsNormalizedProfilePair`: profiles $F, G$ with
  $u(x, t) = F(x + ct) + G(x - ct)$ in the quadrant and $F(0^+) = G(0)$.

## Main results

Every result below assumes $c > 0$.

* `MathlibExt.Analysis.PDE.HalfLineWave.exists_profiles`: a classical solution of the wave
  equation in the quadrant is a sum of a function of $x + ct$ and a function of $x - ct$.
* `MathlibExt.Analysis.PDE.HalfLineWave.IsHalfLineWaveSolution.exists_isNormalizedProfilePair`,
  `MathlibExt.Analysis.PDE.HalfLineWave.IsNormalizedProfilePair.profiles_eq` and
  `MathlibExt.Analysis.PDE.HalfLineWave.IsHalfLineWaveSolution.exists_ne_profile_of_neg`: the
  normalized profiles exist, the initial data determine them at positive arguments, and the
  initial data do not determine $G$ at negative arguments.
* `MathlibExt.Analysis.PDE.HalfLineWave.initialData_determine_positive_profiles`: the three
  statements together.

## Conventions

* A point $(x, t)$ is `p : Fin 2 → ℝ` with $x = p_0$, $t = p_1$; $u_x$ and $u_t$ are
  `MetaMathlibExt.partialDeriv u 0` and `MetaMathlibExt.partialDeriv u 1`.
* Extending continuously to the closure of the quadrant: having a limit within the open quadrant
  at every point of its closure.
* The initial data $g(x)$, $h(x)$ for $x \ge 0$: the limits of $u$, $u_t$ at $(x, 0)$ within the
  open quadrant.
* $F(0^+)$: the limit of $F$ at $0$ from the right.

## References

* [V. Ivrii, *Partial Differential Equations* (not read; unverified)][ivrii2021pde]
-/

public section

open Filter Topology Set MetaMathlibExt
open scoped ContDiff

namespace MathlibExt.Analysis.PDE.HalfLineWave

/-- **Open quadrant.** The open quadrant is the set of the points $p = (x, t)$ of the plane, written
as functions `p : Fin 2 → ℝ` with $x = p_0$ and $t = p_1$, such that $x > 0$ and $t > 0$.

Source: introduced here. -/
def openQuadrant : Set (Fin 2 → ℝ) :=
  {p | 0 < p 0 ∧ 0 < p 1}

/-- **The open quadrant is open.** The set of the points $(x, t)$ of the plane with $x > 0$ and
$t > 0$ is an open set.

Source: derived here. -/
theorem isOpen_openQuadrant : IsOpen openQuadrant := by
  -- `isOpen_lt` for the two coordinates, combined by `IsOpen.inter`.
  simp only [openQuadrant, ofPred_and]
  exact (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt continuous_const (continuous_apply 1))

/-- **Classical solution of the half-line wave equation with initial data.** Let $c \in \mathbb{R}$,
let $u : \mathbb{R}^2 \to \mathbb{R}$ be a function of $(x, t)$, and let
$g, h : \mathbb{R} \to \mathbb{R}$. The function $u$ is a classical solution of the wave equation
$u_{tt} = c^2 u_{xx}$ in the open quadrant $x > 0$, $t > 0$ with initial displacement $g$ and
initial velocity $h$ when

- $u$ is twice continuously differentiable on the open quadrant and satisfies
  $u_{tt} = c^2 u_{xx}$ there;
- $u$, $u_x$ and $u_t$ extend continuously to the closed quadrant $x \ge 0$, $t \ge 0$: they have
  limits within the open quadrant at every point of its closure;
- for every $x \ge 0$, corner included, $g(x) = u(x, 0)$ and $h(x) = u_t(x, 0)$ in this sense of
  traces: $g(x)$ and $h(x)$ are the limits of $u$ and of $u_t$ at $(x, 0)$ within the open
  quadrant.

The definition does not require $c > 0$.

Source: [V. Ivrii, *Partial Differential Equations* (§2.6.1, (2.6.1)–(2.6.7) and the discussion
after (2.6.7), pp. 67–68) (not read; unverified)][ivrii2021pde]. -/
structure IsHalfLineWaveSolution (c : ℝ) (u : (Fin 2 → ℝ) → ℝ) (g h : ℝ → ℝ) : Prop where
  /-- The function is twice continuously differentiable on the open quadrant. -/
  contDiffOn : ContDiffOn ℝ 2 u openQuadrant
  /-- The function satisfies the wave equation $u_{tt} = c^2 u_{xx}$ on the open quadrant. -/
  wave : ∀ p ∈ openQuadrant,
    partialDeriv (partialDeriv u 1) 1 p = c ^ 2 * partialDeriv (partialDeriv u 0) 0 p
  /-- The function and its partial derivatives $u_x$ and $u_t$ have limits within the open
  quadrant at every point of its closure. -/
  extends_closure : ∀ q ∈ closure openQuadrant,
    (∃ y, Tendsto u (𝓝[openQuadrant] q) (𝓝 y)) ∧
      (∃ y, Tendsto (partialDeriv u 0) (𝓝[openQuadrant] q) (𝓝 y)) ∧
      ∃ y, Tendsto (partialDeriv u 1) (𝓝[openQuadrant] q) (𝓝 y)
  /-- For every $x \ge 0$ the initial displacement $g(x)$ is the limit of $u$ at $(x, 0)$ within
  the open quadrant. -/
  tendsto_displacement : ∀ x, 0 ≤ x → Tendsto u (𝓝[openQuadrant] ![x, 0]) (𝓝 (g x))
  /-- For every $x \ge 0$ the initial velocity $h(x)$ is the limit of $u_t$ at $(x, 0)$ within the
  open quadrant. -/
  tendsto_velocity : ∀ x, 0 ≤ x →
    Tendsto (partialDeriv u 1) (𝓝[openQuadrant] ![x, 0]) (𝓝 (h x))

/-- **Normalized characteristic profiles.** Let $c \in \mathbb{R}$ and let $u : \mathbb{R}^2 \to
\mathbb{R}$ be a function of $(x, t)$. Two functions $F, G : \mathbb{R} \to \mathbb{R}$ form a
normalized pair of characteristic profiles of $u$ when $u(x, t) = F(x + ct) + G(x - ct)$ at every
point $(x, t)$ of the open quadrant $x > 0$, $t > 0$, and $F(0) = G(0)$, where $F(0)$ is the limit
of $F(s)$ as $s \to 0^+$.

The definition does not require $c > 0$.

Source: [V. Ivrii, *Partial Differential Equations* (§2.6.1, (2.6.1)–(2.6.7) and the discussion
after (2.6.7), pp. 67–68) (not read; unverified)][ivrii2021pde]. -/
def IsNormalizedProfilePair (c : ℝ) (u : (Fin 2 → ℝ) → ℝ) (F G : ℝ → ℝ) : Prop :=
  (∀ p ∈ openQuadrant, u p = F (p 0 + c * p 1) + G (p 0 - c * p 1)) ∧
    Tendsto F (𝓝[>] 0) (𝓝 (G 0))

/-! ### Characteristic coordinates -/

-- The point with characteristic coordinates `ξ = x + c t` and `η = x - c t`.
private noncomputable def charPoint (c ξ η : ℝ) : Fin 2 → ℝ :=
  ![(ξ + η) / 2, (ξ - η) / (2 * c)]

-- The directions of increasing `ξ` and of increasing `η`.
private noncomputable def vPlus (c : ℝ) : Fin 2 → ℝ := ![1 / 2, 1 / (2 * c)]

private noncomputable def vMinus (c : ℝ) : Fin 2 → ℝ := ![1 / 2, -(1 / (2 * c))]

private theorem charPoint_mem {c ξ η : ℝ} (hc : 0 < c) (h1 : 0 < ξ + η) (h2 : 0 < ξ - η) :
    charPoint c ξ η ∈ openQuadrant := by
  refine ⟨?_, ?_⟩
  · simp only [charPoint, Matrix.cons_val_zero]
    linarith
  · simp only [charPoint, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact div_pos h2 (by positivity)

private theorem charPoint_add {c ξ η : ℝ} (hc : 0 < c) :
    charPoint c ξ η 0 + c * charPoint c ξ η 1 = ξ := by
  simp [charPoint]
  field_simp
  ring

private theorem charPoint_sub {c ξ η : ℝ} (hc : 0 < c) :
    charPoint c ξ η 0 - c * charPoint c ξ η 1 = η := by
  simp [charPoint]
  field_simp
  ring

private theorem charPoint_eq {c : ℝ} (hc : 0 < c) (p : Fin 2 → ℝ) :
    charPoint c (p 0 + c * p 1) (p 0 - c * p 1) = p := by
  ext i
  fin_cases i
  · simp [charPoint]
  · simp [charPoint]
    field_simp
    ring

private theorem hasDerivAt_charPoint_left (c ξ η : ℝ) :
    HasDerivAt (fun ξ => charPoint c ξ η) (vPlus c) ξ := by
  have h : (fun ξ => charPoint c ξ η) = fun ξ => ξ • vPlus c + η • vMinus c := by
    ext ξ i
    fin_cases i <;> simp [charPoint, vPlus, vMinus] <;> ring
  rw [h]
  simpa using ((hasDerivAt_id ξ).smul_const (vPlus c)).add_const (η • vMinus c)

private theorem hasDerivAt_charPoint_right (c ξ η : ℝ) :
    HasDerivAt (fun η => charPoint c ξ η) (vMinus c) η := by
  have h : (fun η => charPoint c ξ η) = fun η => ξ • vPlus c + η • vMinus c := by
    ext η i
    fin_cases i <;> simp [charPoint, vPlus, vMinus] <;> ring
  rw [h]
  simpa using ((hasDerivAt_id η).smul_const (vMinus c)).const_add (ξ • vPlus c)

/-! ### The representation by profiles -/

section Representation

variable {c : ℝ} {u : (Fin 2 → ℝ) → ℝ}

-- Derivative of `u` along the direction of increasing `ξ`.
private theorem hasDerivAt_comp_charPoint_left (hu : ContDiffOn ℝ 2 u openQuadrant) {ξ η : ℝ}
    (hP : charPoint c ξ η ∈ openQuadrant) :
    HasDerivAt (fun ξ => u (charPoint c ξ η)) (fderiv ℝ u (charPoint c ξ η) (vPlus c)) ξ :=
  ((hu.contDiffAt (isOpen_openQuadrant.mem_nhds hP)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt ξ (hasDerivAt_charPoint_left c ξ η)

-- Derivative of `u` along the direction of increasing `η`.
private theorem hasDerivAt_comp_charPoint_right (hu : ContDiffOn ℝ 2 u openQuadrant) {ξ η : ℝ}
    (hP : charPoint c ξ η ∈ openQuadrant) :
    HasDerivAt (fun η => u (charPoint c ξ η)) (fderiv ℝ u (charPoint c ξ η) (vMinus c)) η :=
  ((hu.contDiffAt (isOpen_openQuadrant.mem_nhds hP)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt η (hasDerivAt_charPoint_right c ξ η)

-- Derivative of the derivative of `u` in the direction `vPlus` along the direction `vMinus`.
private theorem hasDerivAt_fderiv_vPlus (hu : ContDiffOn ℝ 2 u openQuadrant) {ξ η : ℝ}
    (hP : charPoint c ξ η ∈ openQuadrant) :
    HasDerivAt (fun η => fderiv ℝ u (charPoint c ξ η) (vPlus c))
      (fderiv ℝ (fderiv ℝ u) (charPoint c ξ η) (vMinus c) (vPlus c)) η := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) (charPoint c ξ η) :=
    ((hu.contDiffAt (isOpen_openQuadrant.mem_nhds hP)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
  have h := (hfd.hasFDerivAt.comp_hasDerivAt η (hasDerivAt_charPoint_right c ξ η)).clm_apply
    (hasDerivAt_const η (vPlus c))
  simpa using h

-- The mixed second derivative in characteristic directions vanishes by the wave equation.
private theorem fderiv_fderiv_vMinus_vPlus (hc : 0 < c) (hu : ContDiffOn ℝ 2 u openQuadrant)
    (hwave : ∀ p ∈ openQuadrant,
      partialDeriv (partialDeriv u 1) 1 p = c ^ 2 * partialDeriv (partialDeriv u 0) 0 p)
    {p : Fin 2 → ℝ} (hp : p ∈ openQuadrant) :
    fderiv ℝ (fderiv ℝ u) p (vMinus c) (vPlus c) = 0 := by
  have hw := hwave p hp
  rw [two_partials isOpen_openQuadrant hu 1 1 hp, two_partials isOpen_openQuadrant hu 0 0 hp] at hw
  have hs := ((hu.contDiffAt (isOpen_openQuadrant.mem_nhds hp)).isSymmSndFDerivAt
    (by simp)).eq (Pi.single 0 1) (Pi.single 1 1)
  have hvec : ∀ a b : ℝ, (![a, b] : Fin 2 → ℝ) = a • Pi.single 0 1 + b • Pi.single 1 1 := by
    intro a b
    ext i
    fin_cases i <;> simp
  simp only [vMinus, vPlus, hvec, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [hw, hs]
  field_simp
  ring

-- Along `ξ = const`, the derivative of `u` in the direction `vPlus` does not depend on `η`.
private theorem fderiv_vPlus_eq (hc : 0 < c) (hu : ContDiffOn ℝ 2 u openQuadrant)
    (hwave : ∀ p ∈ openQuadrant,
      partialDeriv (partialDeriv u 1) 1 p = c ^ 2 * partialDeriv (partialDeriv u 0) 0 p)
    {ξ η : ℝ} (hη : |η| < ξ) :
    fderiv ℝ u (charPoint c ξ η) (vPlus c) = fderiv ℝ u (charPoint c ξ 0) (vPlus c) := by
  have hmem : ∀ η' ∈ Ioo (-ξ) ξ, charPoint c ξ η' ∈ openQuadrant := fun η' h' =>
    charPoint_mem hc (by linarith [h'.1]) (by linarith [h'.2])
  refine isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun η' h' => (hasDerivAt_fderiv_vPlus hu (hmem η' h')).differentiableAt.differentiableWithinAt)
    (fun η' h' => ?_) ⟨by linarith [neg_abs_le η], by linarith [le_abs_self η]⟩
    ⟨by linarith [abs_nonneg η], by linarith [abs_nonneg η]⟩
  rw [(hasDerivAt_fderiv_vPlus hu (hmem η' h')).deriv,
    fderiv_fderiv_vMinus_vPlus hc hu hwave (hmem η' h')]
  rfl

-- Along `η = const`, `u` differs from its values on the diagonal `η = 0` by a constant.
private theorem comp_charPoint_sub_eq (hc : 0 < c) (hu : ContDiffOn ℝ 2 u openQuadrant)
    (hwave : ∀ p ∈ openQuadrant,
      partialDeriv (partialDeriv u 1) 1 p = c ^ 2 * partialDeriv (partialDeriv u 0) 0 p)
    {ξ ξ' η : ℝ} (hξ : |η| < ξ) (hξ' : |η| < ξ') :
    u (charPoint c ξ η) - u (charPoint c ξ 0) = u (charPoint c ξ' η) - u (charPoint c ξ' 0) := by
  have hmem : ∀ σ ∈ Ioi |η|, charPoint c σ η ∈ openQuadrant ∧ charPoint c σ 0 ∈ openQuadrant :=
    fun σ hσ => ⟨charPoint_mem hc (by linarith [neg_abs_le η, mem_Ioi.1 hσ])
        (by linarith [le_abs_self η, mem_Ioi.1 hσ]),
      charPoint_mem hc (by linarith [abs_nonneg η, mem_Ioi.1 hσ])
        (by linarith [abs_nonneg η, mem_Ioi.1 hσ])⟩
  have hd : ∀ σ ∈ Ioi |η|, HasDerivAt (fun σ => u (charPoint c σ η) - u (charPoint c σ 0))
      (fderiv ℝ u (charPoint c σ η) (vPlus c) - fderiv ℝ u (charPoint c σ 0) (vPlus c)) σ :=
    fun σ hσ => (hasDerivAt_comp_charPoint_left hu (hmem σ hσ).1).sub
      (hasDerivAt_comp_charPoint_left hu (hmem σ hσ).2)
  refine isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun σ hσ => (hd σ hσ).differentiableAt.differentiableWithinAt) (fun σ hσ => ?_) hξ hξ'
  rw [(hd σ hσ).deriv, fderiv_vPlus_eq hc hu hwave hσ, sub_self]
  rfl

/-- **Profiles of a solution of the wave equation in the quadrant.** Let $c > 0$ and let
$u : \mathbb{R}^2 \to \mathbb{R}$, a function of $(x, t)$, be twice continuously differentiable on
the open quadrant $x > 0$, $t > 0$ and satisfy the wave equation $u_{tt} = c^2 u_{xx}$ there. Then
there are functions $F, G : \mathbb{R} \to \mathbb{R}$ with $u(x, t) = F(x + ct) + G(x - ct)$ at
every point $(x, t)$ of the open quadrant.

Source: [V. Ivrii, *Partial Differential Equations* (§2.4.1, Proposition 2.4.1, (2.4.1)–(2.4.4),
pp. 53–54) (not read; unverified)][ivrii2021pde]. -/
theorem exists_profiles (hc : 0 < c) (hu : ContDiffOn ℝ 2 u openQuadrant)
    (hwave : ∀ p ∈ openQuadrant,
      partialDeriv (partialDeriv u 1) 1 p = c ^ 2 * partialDeriv (partialDeriv u 0) 0 p) :
    ∃ F G : ℝ → ℝ, ∀ p ∈ openQuadrant, u p = F (p 0 + c * p 1) + G (p 0 - c * p 1) := by
  refine ⟨fun ξ => u (charPoint c ξ 0),
    fun η => u (charPoint c (|η| + 1) η) - u (charPoint c (|η| + 1) 0), fun p hp => ?_⟩
  have hξ : |p 0 - c * p 1| < p 0 + c * p 1 := by
    rw [abs_lt]
    constructor <;> nlinarith [hp.1, hp.2]
  have h := comp_charPoint_sub_eq hc hu hwave hξ (lt_add_one |p 0 - c * p 1|)
  rw [charPoint_eq hc] at h
  linarith

end Representation

/-! ### Traces at `t = 0` -/

private theorem mem_closure_bottom {x : ℝ} (hx : 0 ≤ x) : ![x, 0] ∈ closure openQuadrant := by
  have ht : Tendsto (fun t : ℝ => ![x + t, t]) (𝓝[>] 0) (𝓝 ![x, 0]) := by
    have hc : Continuous (fun t : ℝ => ![x + t, t]) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with t (htp : 0 < t)
  exact ⟨by simp; linarith, by simpa using htp⟩

private theorem tendsto_vertical {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun t : ℝ => ![σ, t]) (𝓝[>] 0) (𝓝[openQuadrant] ![σ, 0]) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hc : Continuous (fun t : ℝ => ![σ, t]) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t (htp : 0 < t)
    exact ⟨by simpa using hσ, by simpa using htp⟩

private theorem tendsto_diagonal {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ξ : ℝ => charPoint c ξ 0) (𝓝[>] 0) (𝓝[openQuadrant] ![0, 0]) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h := ((hasDerivAt_charPoint_left c 0 0).continuousAt.tendsto).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    have h0 : charPoint c 0 0 = ![0, 0] := by
      ext i
      fin_cases i <;> simp [charPoint]
    rwa [h0] at h
  · filter_upwards [self_mem_nhdsWithin] with ξ (hξ : 0 < ξ)
    exact charPoint_mem hc (by simpa using hξ) (by simpa using hξ)

-- A trace along `t = 0` of a function with limits there is continuous on `[0, ∞)`.
private theorem continuousOn_trace {k : ℝ → ℝ} {f : (Fin 2 → ℝ) → ℝ}
    (hk : ∀ x, 0 ≤ x → Tendsto f (𝓝[openQuadrant] ![x, 0]) (𝓝 (k x))) :
    ContinuousOn k (Ici 0) := by
  set A := (fun x : ℝ => (![x, 0] : Fin 2 → ℝ)) '' Ici 0
  have hA : A ⊆ closure openQuadrant := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_closure_bottom hx
  have hcont : ContinuousOn (extendFrom openQuadrant f) A :=
    continuousOn_extendFrom hA (by rintro _ ⟨x, hx, rfl⟩; exact ⟨k x, hk x hx⟩)
  have heq : EqOn k (extendFrom openQuadrant f ∘ fun x : ℝ => (![x, 0] : Fin 2 → ℝ)) (Ici 0) :=
    fun x hx => (extendFrom_eq (mem_closure_bottom hx) (hk x hx)).symm
  refine ContinuousOn.congr ?_ heq
  exact hcont.comp (by fun_prop) (fun x hx => ⟨x, hx, rfl⟩)

/-! ### Profiles at positive arguments -/

section Profiles

variable {c : ℝ} {u : (Fin 2 → ℝ) → ℝ} {F G : ℝ → ℝ}

private theorem profile_left_eq (hc : 0 < c)
    (hrep : ∀ p ∈ openQuadrant, u p = F (p 0 + c * p 1) + G (p 0 - c * p 1))
    {ξ : ℝ} (hξ : 0 < ξ) : F ξ = u (charPoint c ξ 0) - G 0 := by
  have h := hrep _ (charPoint_mem hc (by linarith) (by linarith) : charPoint c ξ 0 ∈ _)
  rw [charPoint_add hc, charPoint_sub hc] at h
  linarith

private theorem profile_right_eq (hc : 0 < c)
    (hrep : ∀ p ∈ openQuadrant, u p = F (p 0 + c * p 1) + G (p 0 - c * p 1))
    {ξ η : ℝ} (hη : |η| < ξ) : G η = u (charPoint c ξ η) - F ξ := by
  have h := hrep _ (charPoint_mem hc (by linarith [neg_abs_le η]) (by linarith [le_abs_self η]) :
    charPoint c ξ η ∈ _)
  rw [charPoint_add hc, charPoint_sub hc] at h
  linarith

private theorem hasDerivAt_profile_left (hc : 0 < c) (hu : ContDiffOn ℝ 2 u openQuadrant)
    (hrep : ∀ p ∈ openQuadrant, u p = F (p 0 + c * p 1) + G (p 0 - c * p 1))
    {ξ : ℝ} (hξ : 0 < ξ) : HasDerivAt F (fderiv ℝ u (charPoint c ξ 0) (vPlus c)) ξ := by
  refine ((hasDerivAt_comp_charPoint_left hu
    (charPoint_mem hc (by linarith) (by linarith))).sub_const (G 0)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hξ] with ξ' hξ'
  exact profile_left_eq hc hrep hξ'

private theorem hasDerivAt_profile_right (hc : 0 < c) (hu : ContDiffOn ℝ 2 u openQuadrant)
    (hrep : ∀ p ∈ openQuadrant, u p = F (p 0 + c * p 1) + G (p 0 - c * p 1))
    {ξ η : ℝ} (hη : |η| < ξ) : HasDerivAt G (fderiv ℝ u (charPoint c ξ η) (vMinus c)) η := by
  refine ((hasDerivAt_comp_charPoint_right hu (charPoint_mem hc (by linarith [neg_abs_le η])
    (by linarith [le_abs_self η]))).sub_const (F ξ)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hη] with η' hη'
  exact profile_right_eq hc hrep hη'

private theorem continuousAt_deriv_profile_left (hc : 0 < c) (hu : ContDiffOn ℝ 2 u openQuadrant)
    (hrep : ∀ p ∈ openQuadrant, u p = F (p 0 + c * p 1) + G (p 0 - c * p 1))
    {σ : ℝ} (hσ : 0 < σ) : ContinuousAt (deriv F) σ := by
  have heq : (fun ξ => fderiv ℝ u (charPoint c ξ 0) (vPlus c)) =ᶠ[𝓝 σ] deriv F := by
    filter_upwards [Ioi_mem_nhds hσ] with ξ hξ using
      (hasDerivAt_profile_left hc hu hrep hξ).deriv.symm
  refine ContinuousAt.congr ?_ heq
  have hP : charPoint c σ 0 ∈ openQuadrant := charPoint_mem hc (by linarith) (by linarith)
  exact (ContinuousAt.comp (f := fun ξ => charPoint c ξ 0) (x := σ)
    ((hu.contDiffAt (isOpen_openQuadrant.mem_nhds hP)).continuousAt_fderiv (by norm_num))
    (hasDerivAt_charPoint_left c σ 0).continuousAt).clm_apply continuousAt_const

private theorem continuousAt_deriv_profile_right (hc : 0 < c) (hu : ContDiffOn ℝ 2 u openQuadrant)
    (hrep : ∀ p ∈ openQuadrant, u p = F (p 0 + c * p 1) + G (p 0 - c * p 1))
    (σ : ℝ) : ContinuousAt (deriv G) σ := by
  have heq : (fun η => fderiv ℝ u (charPoint c (|σ| + 1) η) (vMinus c)) =ᶠ[𝓝 σ] deriv G := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (lt_add_one |σ|)]
      with η hη using (hasDerivAt_profile_right hc hu hrep hη).deriv.symm
  refine ContinuousAt.congr ?_ heq
  have hP : charPoint c (|σ| + 1) σ ∈ openQuadrant :=
    charPoint_mem hc (by linarith [neg_abs_le σ]) (by linarith [le_abs_self σ])
  exact (ContinuousAt.comp (f := fun η => charPoint c (|σ| + 1) η) (x := σ)
    ((hu.contDiffAt (isOpen_openQuadrant.mem_nhds hP)).continuousAt_fderiv (by norm_num))
    (hasDerivAt_charPoint_right c (|σ| + 1) σ).continuousAt).clm_apply continuousAt_const

-- The time derivative of `u` in terms of the derivatives of the profiles.
private theorem partialDeriv_one_eq (hc : 0 < c) (hu : ContDiffOn ℝ 2 u openQuadrant)
    (hrep : ∀ p ∈ openQuadrant, u p = F (p 0 + c * p 1) + G (p 0 - c * p 1))
    {p : Fin 2 → ℝ} (hp : p ∈ openQuadrant) :
    partialDeriv u 1 p = c * deriv F (p 0 + c * p 1) - c * deriv G (p 0 - c * p 1) := by
  have hξ : 0 < p 0 + c * p 1 := by nlinarith [hp.1, hp.2]
  have hF : HasDerivAt F (deriv F (p 0 + c * p 1)) (p 0 + c * p 1) :=
    (hasDerivAt_profile_left hc hu hrep hξ).differentiableAt.hasDerivAt
  have hG : HasDerivAt G (deriv G (p 0 - c * p 1)) (p 0 - c * p 1) :=
    (hasDerivAt_profile_right hc hu hrep (lt_add_one |p 0 - c * p 1|)).differentiableAt.hasDerivAt
  have h1 : HasDerivAt (fun τ : ℝ => p 0 + c * (p 1 + τ)) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p 1)).const_mul c |>.const_add (p 0)
  have h2 : HasDerivAt (fun τ : ℝ => p 0 - c * (p 1 + τ)) (-c) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add (p 1)).const_mul c).const_sub (p 0)
  have hsum := (hF.comp_of_eq 0 h1 (by simp)).add (hG.comp_of_eq 0 h2 (by simp))
  rw [partialDeriv]
  rw [Filter.EventuallyEq.deriv_eq (f := (F ∘ fun τ => p 0 + c * (p 1 + τ)) +
    G ∘ fun τ => p 0 - c * (p 1 + τ)), hsum.deriv]
  · ring
  · have hpos : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < p 1 + τ := by
      have : Tendsto (fun τ : ℝ => p 1 + τ) (𝓝 0) (𝓝 (p 1)) := by
        have hc : Continuous (fun τ : ℝ => p 1 + τ) := by fun_prop
        simpa using hc.tendsto (0 : ℝ)
      exact this.eventually (Ioi_mem_nhds hp.2)
    filter_upwards [hpos] with τ hτ
    have hmem : p + τ • Pi.single 1 (1 : ℝ) ∈ openQuadrant :=
      ⟨by simpa using hp.1, by simpa using hτ⟩
    rw [hrep _ hmem]
    simp

-- The displacement trace is the sum of the profiles.
private theorem trace_displacement_eq (hc : 0 < c) (hu : ContDiffOn ℝ 2 u openQuadrant)
    (hrep : ∀ p ∈ openQuadrant, u p = F (p 0 + c * p 1) + G (p 0 - c * p 1)) {g : ℝ → ℝ}
    (hg : ∀ x, 0 ≤ x → Tendsto u (𝓝[openQuadrant] ![x, 0]) (𝓝 (g x)))
    {σ : ℝ} (hσ : 0 < σ) : g σ = F σ + G σ := by
  have h1 := (hg σ hσ.le).comp (tendsto_vertical hσ)
  have hF1 : ContinuousAt (fun t : ℝ => F (σ + c * t)) 0 := by
    have hin : ContinuousAt (fun t : ℝ => σ + c * t) 0 := by fun_prop
    have hout : ContinuousAt F (σ + c * 0) := by
      simpa using (hasDerivAt_profile_left hc hu hrep hσ).continuousAt
    exact ContinuousAt.comp (f := fun t : ℝ => σ + c * t) (x := 0) hout hin
  have hG1 : ContinuousAt (fun t : ℝ => G (σ - c * t)) 0 := by
    have hin : ContinuousAt (fun t : ℝ => σ - c * t) 0 := by fun_prop
    have hout : ContinuousAt G (σ - c * 0) :=
      (hasDerivAt_profile_right hc hu hrep (lt_add_one |σ - c * 0|)).continuousAt
    exact ContinuousAt.comp (f := fun t : ℝ => σ - c * t) (x := 0) hout hin
  have hcont : ContinuousAt (fun t : ℝ => F (σ + c * t) + G (σ - c * t)) 0 := hF1.add hG1
  have h2 : Tendsto (fun t : ℝ => F (σ + c * t) + G (σ - c * t)) (𝓝[>] 0)
      (𝓝 (F σ + G σ)) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hmem : (![σ, t] : Fin 2 → ℝ) ∈ openQuadrant := ⟨by simpa using hσ, by simpa using ht⟩
  simp [Function.comp, hrep _ hmem]

-- The velocity trace is `c` times the difference of the derivatives of the profiles.
private theorem trace_velocity_eq (hc : 0 < c) (hu : ContDiffOn ℝ 2 u openQuadrant)
    (hrep : ∀ p ∈ openQuadrant, u p = F (p 0 + c * p 1) + G (p 0 - c * p 1)) {h : ℝ → ℝ}
    (hh : ∀ x, 0 ≤ x → Tendsto (partialDeriv u 1) (𝓝[openQuadrant] ![x, 0]) (𝓝 (h x)))
    {σ : ℝ} (hσ : 0 < σ) : h σ = c * deriv F σ - c * deriv G σ := by
  have h1 := (hh σ hσ.le).comp (tendsto_vertical hσ)
  have hF1 : ContinuousAt (fun t : ℝ => deriv F (σ + c * t)) 0 := by
    have hin : ContinuousAt (fun t : ℝ => σ + c * t) 0 := by fun_prop
    have hout : ContinuousAt (deriv F) (σ + c * 0) := by
      simpa using continuousAt_deriv_profile_left hc hu hrep hσ
    exact ContinuousAt.comp (f := fun t : ℝ => σ + c * t) (x := 0) hout hin
  have hG1 : ContinuousAt (fun t : ℝ => deriv G (σ - c * t)) 0 := by
    have hin : ContinuousAt (fun t : ℝ => σ - c * t) 0 := by fun_prop
    have hout : ContinuousAt (deriv G) (σ - c * 0) := continuousAt_deriv_profile_right hc hu hrep _
    exact ContinuousAt.comp (f := fun t : ℝ => σ - c * t) (x := 0) hout hin
  have hcont : ContinuousAt (fun t : ℝ => c * deriv F (σ + c * t) - c * deriv G (σ - c * t)) 0 :=
    (continuousAt_const.mul hF1).sub (continuousAt_const.mul hG1)
  have h2 : Tendsto (fun t : ℝ => c * deriv F (σ + c * t) - c * deriv G (σ - c * t)) (𝓝[>] 0)
      (𝓝 (c * deriv F σ - c * deriv G σ)) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hmem : (![σ, t] : Fin 2 → ℝ) ∈ openQuadrant := ⟨by simpa using hσ, by simpa using ht⟩
  simp [Function.comp, partialDeriv_one_eq hc hu hrep hmem]

/-- **The initial data determine the profiles at positive arguments.** Let $c > 0$, let
$u : \mathbb{R}^2 \to \mathbb{R}$, a function of $(x, t)$, be twice continuously differentiable on
the open quadrant $x > 0$, $t > 0$, and let $g, h : \mathbb{R} \to \mathbb{R}$ be the traces of
$u$ and $u_t$ at $t = 0$: for every $x \ge 0$, $g(x)$ and $h(x)$ are the limits of $u$ and of $u_t$
at $(x, 0)$ within the open quadrant. Let $F, G$ be a normalized pair of characteristic profiles
of $u$: $u(x, t) = F(x + ct) + G(x - ct)$ in the open quadrant and $F(s) \to G(0)$ as
$s \to 0^+$. Then for every $s > 0$,

$$F(s) = \frac{g(s)}{2} + \frac{1}{2c}\int_0^s h(y)\,dy, \qquad
G(s) = \frac{g(s)}{2} - \frac{1}{2c}\int_0^s h(y)\,dy.$$

No PDE hypothesis is required.

Source: [V. Ivrii, *Partial Differential Equations* (§2.6.1, (2.6.1)–(2.6.7) and the discussion
after (2.6.7), pp. 67–68) (not read; unverified)][ivrii2021pde]. -/
theorem IsNormalizedProfilePair.profiles_eq (hc : 0 < c) (hu : ContDiffOn ℝ 2 u openQuadrant)
    (hFG : IsNormalizedProfilePair c u F G) {g h : ℝ → ℝ}
    (hg : ∀ x, 0 ≤ x → Tendsto u (𝓝[openQuadrant] ![x, 0]) (𝓝 (g x)))
    (hh : ∀ x, 0 ≤ x → Tendsto (partialDeriv u 1) (𝓝[openQuadrant] ![x, 0]) (𝓝 (h x)))
    {s : ℝ} (hs : 0 < s) :
    F s = g s / 2 + 1 / (2 * c) * ∫ y in (0 : ℝ)..s, h y ∧
      G s = g s / 2 - 1 / (2 * c) * ∫ y in (0 : ℝ)..s, h y := by
  obtain ⟨hrep, hnorm⟩ := hFG
  have hhc : ContinuousOn h (Ici 0) := continuousOn_trace hh
  set I : ℝ → ℝ := fun σ => ∫ y in (0 : ℝ)..σ, h y with hI
  have hIderiv : ∀ σ, 0 < σ → HasDerivAt I (h σ) σ := fun σ hσ =>
    intervalIntegral.integral_hasDerivAt_right
      ((hhc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hσ.le)
      ((hhc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi σ hσ)
      (hhc.continuousAt (Ici_mem_nhds hσ))
  -- `F - G - I / c` has zero derivative on `(0, ∞)`.
  set Φ : ℝ → ℝ := fun σ => F σ - G σ - I σ / c with hΦ
  have hΦderiv : ∀ σ ∈ Ioi (0 : ℝ), HasDerivAt Φ 0 σ := by
    intro σ hσ
    have hd := ((hasDerivAt_profile_left hc hu hrep hσ).differentiableAt.hasDerivAt.sub
      (hasDerivAt_profile_right hc hu hrep (lt_add_one |σ|)).differentiableAt.hasDerivAt).sub
      ((hIderiv σ hσ).div_const c)
    rw [trace_velocity_eq hc hu hrep hh hσ] at hd
    convert hd using 1
    field_simp
    ring
  have hconst : ∀ σ ∈ Ioi (0 : ℝ), Φ σ = Φ s := fun σ hσ =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx => (hΦderiv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hΦderiv x hx).deriv) hσ hs
  -- `F - G - I / c` tends to `0` at `0⁺`.
  have hIlim : Tendsto I (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousOn I (uIcc 0 1) :=
      intervalIntegral.continuousOn_primitive_interval
        ((hhc.mono (by simp [Icc_subset_Ici_self])).integrableOn_compact isCompact_uIcc)
    have h0 : Tendsto I (𝓝[uIcc 0 1] 0) (𝓝 (I 0)) := hcont 0 (by simp)
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[uIcc 0 1] 0 := by
      rw [uIcc_of_le zero_le_one]
      exact (nhdsWithin_mono _ Ioi_subset_Ici_self).trans
        (nhdsWithin_le_of_mem (Icc_mem_nhdsGE zero_lt_one))
    simpa [hI] using h0.mono_left hle
  have hGc : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) :=
    (hasDerivAt_profile_right hc hu hrep (lt_add_one |(0 : ℝ)|)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hΦlim : Tendsto Φ (𝓝[>] 0) (𝓝 0) := by
    simpa using (hnorm.sub hGc).sub (hIlim.div_const c)
  have hΦs : Φ s = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hΦlim
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (hconst σ hσ).symm
  have hgs := trace_displacement_eq hc hu hrep hg hs
  have e1 : F s - G s = I s / c := by
    have : F s - G s - I s / c = 0 := hΦs
    linarith
  have e2 : 1 / (2 * c) * I s = I s / c / 2 := by
    field_simp
  rw [e2]
  constructor <;> linarith

end Profiles

/-! ### Existence of normalized profiles and the profile at negative arguments -/

namespace IsHalfLineWaveSolution

variable {c : ℝ} {u : (Fin 2 → ℝ) → ℝ} {g h : ℝ → ℝ}

/-- **Normalized profiles exist.** Let $c > 0$ and let $u$ be a classical solution of the wave
equation $u_{tt} = c^2 u_{xx}$ in the open quadrant $x > 0$, $t > 0$: twice continuously
differentiable there, with $u$, $u_x$ and $u_t$ extending continuously to the closed quadrant, and
with traces $g$ and $h$ of $u$ and $u_t$ at $t = 0$. Then there are functions
$F, G : \mathbb{R} \to \mathbb{R}$ with $u(x, t) = F(x + ct) + G(x - ct)$ at every point of the
open quadrant and $F(s) \to G(0)$ as $s \to 0^+$.

Source: [V. Ivrii, *Partial Differential Equations* (§2.6.1, (2.6.1)–(2.6.7) and the discussion
after (2.6.7), pp. 67–68) (not read; unverified)][ivrii2021pde]. -/
theorem exists_isNormalizedProfilePair (hc : 0 < c) (hu : IsHalfLineWaveSolution c u g h) :
    ∃ F G : ℝ → ℝ, IsNormalizedProfilePair c u F G := by
  obtain ⟨F, G, hrep⟩ := exists_profiles hc hu.contDiffOn hu.wave
  have hF : Tendsto F (𝓝[>] 0) (𝓝 (g 0 - G 0)) := by
    refine (((hu.tendsto_displacement 0 le_rfl).comp (tendsto_diagonal hc)).sub_const
      (G 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ξ (hξ : 0 < ξ)
    exact (profile_left_eq hc hrep hξ).symm
  set a := (g 0 - 2 * G 0) / 2
  refine ⟨fun ξ => F ξ - a, fun η => G η + a, fun p hp => ?_, ?_⟩
  · rw [hrep p hp]
    ring
  · convert hF.sub_const a using 2
    simp only [a]
    ring

/-- **The initial data do not determine the profile $G$ at negative arguments.** Let $c > 0$ and
let $u$ be a classical solution of the wave equation $u_{tt} = c^2 u_{xx}$ in the open quadrant
$x > 0$, $t > 0$ with initial displacement $g$ and initial velocity $h$ as traces at $t = 0$, $u$,
$u_x$ and $u_t$ extending continuously to the closed quadrant. Then there is another such solution
$u'$ with the same initial data $g$ and $h$ such that, for all normalized pairs of characteristic
profiles $(F, G)$ of $u$ and $(F', G')$ of $u'$, $G'(\eta) \ne G(\eta)$ for every $\eta < 0$.

Source: [V. Ivrii, *Partial Differential Equations* (§2.6.1, (2.6.1)–(2.6.7) and the discussion
after (2.6.7), pp. 67–68) (not read; unverified)][ivrii2021pde]. -/
theorem exists_ne_profile_of_neg (hc : 0 < c) (hu : IsHalfLineWaveSolution c u g h) :
    ∃ u' : (Fin 2 → ℝ) → ℝ, IsHalfLineWaveSolution c u' g h ∧
      ∀ F G F' G' : ℝ → ℝ, IsNormalizedProfilePair c u F G →
        IsNormalizedProfilePair c u' F' G' → ∀ η, η < 0 → G' η ≠ G η := by
  -- The bump `Φ η = expNegInvGlue (-η)`: smooth, zero on `[0, ∞)`, positive on `(-∞, 0)`.
  set Φ : ℝ → ℝ := fun η => expNegInvGlue (-η) with hΦ
  have hΦs : ContDiff ℝ ∞ Φ := expNegInvGlue.contDiff.comp contDiff_neg
  have hΦ0 : ∀ η, 0 ≤ η → Φ η = 0 := fun η hη => expNegInvGlue.zero_of_nonpos (by linarith)
  have hΦd : Differentiable ℝ Φ := hΦs.differentiable (by simp)
  have hΦ'd : Differentiable ℝ (deriv Φ) :=
    (contDiff_infty_iff_deriv.1 hΦs).2.differentiable (by simp)
  have hΦ'0 : ∀ η, 0 ≤ η → deriv Φ η = 0 := by
    have hpos : ∀ η, 0 < η → deriv Φ η = 0 := fun η hη => by
      have hev : Φ =ᶠ[𝓝 η] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds hη] with y hy using hΦ0 y (le_of_lt hy)
      rw [hev.deriv_eq]
      simp
    intro η hη
    rcases hη.lt_or_eq with hη | rfl
    · exact hpos η hη
    · refine tendsto_nhds_unique ((hΦ'd 0).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))) (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with y hy using (hpos y hy).symm
  -- Partial derivatives of a function of `x - c t`.
  have hpd : ∀ ψ : ℝ → ℝ, Differentiable ℝ ψ → ∀ q : Fin 2 → ℝ,
      partialDeriv (fun q => ψ (q 0 - c * q 1)) 0 q = deriv ψ (q 0 - c * q 1) ∧
        partialDeriv (fun q => ψ (q 0 - c * q 1)) 1 q = -c * deriv ψ (q 0 - c * q 1) := by
    intro ψ hψ q
    constructor
    · have h1 : HasDerivAt (fun τ : ℝ => q 0 + τ - c * q 1) 1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (q 0)).sub_const (c * q 1)
      have h2 := (hψ (q 0 - c * q 1)).hasDerivAt.comp_of_eq 0 h1 (by simp)
      have hfun : (fun τ : ℝ => ψ ((q + τ • (Pi.single 0 1 : Fin 2 → ℝ)) 0 -
          c * (q + τ • (Pi.single 0 1 : Fin 2 → ℝ)) 1)) = ψ ∘ fun τ => q 0 + τ - c * q 1 := by
        ext τ
        simp
      change deriv (fun τ : ℝ => ψ ((q + τ • (Pi.single 0 1 : Fin 2 → ℝ)) 0 -
        c * (q + τ • (Pi.single 0 1 : Fin 2 → ℝ)) 1)) 0 = _
      rw [hfun, h2.deriv, mul_one]
    · have h1 : HasDerivAt (fun τ : ℝ => q 0 - c * (q 1 + τ)) (-c) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_add (q 1)).const_mul c).const_sub (q 0)
      have h2 := (hψ (q 0 - c * q 1)).hasDerivAt.comp_of_eq 0 h1 (by simp)
      have hfun : (fun τ : ℝ => ψ ((q + τ • (Pi.single 1 1 : Fin 2 → ℝ)) 0 -
          c * (q + τ • (Pi.single 1 1 : Fin 2 → ℝ)) 1)) = ψ ∘ fun τ => q 0 - c * (q 1 + τ) := by
        ext τ
        simp
      change deriv (fun τ : ℝ => ψ ((q + τ • (Pi.single 1 1 : Fin 2 → ℝ)) 0 -
        c * (q + τ • (Pi.single 1 1 : Fin 2 → ℝ)) 1)) 0 = _
      rw [hfun, h2.deriv]
      ring
  set v : (Fin 2 → ℝ) → ℝ := fun q => Φ (q 0 - c * q 1) with hv
  have hv0 : partialDeriv v 0 = fun q => deriv Φ (q 0 - c * q 1) :=
    funext fun q => (hpd Φ hΦd q).1
  have hv1 : partialDeriv v 1 = fun q => -c * deriv Φ (q 0 - c * q 1) :=
    funext fun q => (hpd Φ hΦd q).2
  have hv00 : ∀ q, partialDeriv (partialDeriv v 0) 0 q = deriv (deriv Φ) (q 0 - c * q 1) :=
    fun q => by rw [hv0]; exact (hpd (deriv Φ) hΦ'd q).1
  have hv11 : ∀ q, partialDeriv (partialDeriv v 1) 1 q =
      c ^ 2 * deriv (deriv Φ) (q 0 - c * q 1) := by
    intro q
    rw [hv1]
    have h := (hpd (fun η => -c * deriv Φ η) (hΦ'd.const_mul _) q).2
    rw [h, deriv_const_mul _ (hΦ'd _)]
    ring
  have hlin : ContDiff ℝ ∞ fun q : Fin 2 → ℝ => q 0 - c * q 1 := by
    fun_prop
  have hvs : ContDiff ℝ ∞ v := hΦs.comp hlin
  have hvd : ∀ q, DifferentiableAt ℝ v q := fun q => hvs.differentiable (by simp) q
  have hvc : Continuous v := hvs.continuous
  have hv0c : Continuous (partialDeriv v 0) := by
    rw [hv0]
    exact hΦ'd.continuous.comp hlin.continuous
  have hv1c : Continuous (partialDeriv v 1) := by
    rw [hv1]
    exact continuous_const.mul (hΦ'd.continuous.comp hlin.continuous)
  -- Additivity of partial derivatives at points where both functions are differentiable.
  have hadd : ∀ (f₁ f₂ : (Fin 2 → ℝ) → ℝ) (i : Fin 2) (q : Fin 2 → ℝ),
      DifferentiableAt ℝ f₁ q → DifferentiableAt ℝ f₂ q →
        partialDeriv (f₁ + f₂) i q = partialDeriv f₁ i q + partialDeriv f₂ i q := by
    intro f₁ f₂ i q h₁ h₂
    rw [partialDeriv_eq_fderiv_apply _ i q (h₁.add h₂), partialDeriv_eq_fderiv_apply _ i q h₁,
      partialDeriv_eq_fderiv_apply _ i q h₂, fderiv_add h₁ h₂]
    rfl
  have hud : ∀ q ∈ openQuadrant, DifferentiableAt ℝ u q := fun q hq =>
    (hu.contDiffOn.contDiffAt (isOpen_openQuadrant.mem_nhds hq)).differentiableAt (by norm_num)
  have hpu' : ∀ i, EqOn (partialDeriv (u + v) i) (partialDeriv u i + partialDeriv v i)
      openQuadrant := fun i q hq => hadd u v i q (hud q hq) (hvd q)
  have hpud : ∀ i, ∀ q ∈ openQuadrant, DifferentiableAt ℝ (partialDeriv u i) q := by
    intro i q hq
    have hcd := hu.contDiffOn.contDiffAt (isOpen_openQuadrant.mem_nhds hq)
    have hfd : DifferentiableAt ℝ (fun q => fderiv ℝ u q (Pi.single i 1)) q :=
      ((hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
        (differentiableAt_const _)
    refine hfd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_openQuadrant.mem_nhds hq] with y hy
    exact partialDeriv_eq_fderiv_apply u i y (hud y hy)
  have hpvd : ∀ i q, DifferentiableAt ℝ (partialDeriv v i) q := by
    refine Fin.forall_fin_two.2 ⟨fun q => ?_, fun q => ?_⟩
    · rw [hv0]
      exact (hΦ'd _).comp q (hlin.differentiable (by simp) q)
    · rw [hv1]
      exact ((hΦ'd _).comp q (hlin.differentiable (by simp) q)).const_mul _
  have hpu'' : ∀ i, ∀ q ∈ openQuadrant, partialDeriv (partialDeriv (u + v) i) i q =
      partialDeriv (partialDeriv u i) i q + partialDeriv (partialDeriv v i) i q := by
    intro i q hq
    rw [show partialDeriv (partialDeriv (u + v) i) i q =
        partialDeriv (partialDeriv u i + partialDeriv v i) i q from
      ((hpu' i).eventuallyEq_of_mem (isOpen_openQuadrant.mem_nhds hq)).lineDeriv_eq (𝕜 := ℝ)
        (v := Pi.single i 1)]
    exact hadd _ _ i q (hpud i q hq) (hpvd i q)
  refine ⟨u + v, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hu.contDiffOn.add (hvs.of_le (by simp)).contDiffOn
  · intro p hp
    rw [hpu'' 1 p hp, hpu'' 0 p hp, hu.wave p hp, hv11, hv00]
    ring
  · intro q hq
    obtain ⟨⟨y₀, hy₀⟩, ⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ := hu.extends_closure q hq
    refine ⟨⟨y₀ + v q, hy₀.add (hvc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)⟩,
      ⟨y₁ + partialDeriv v 0 q, ?_⟩, ⟨y₂ + partialDeriv v 1 q, ?_⟩⟩
    · refine (hy₁.add (hv0c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy using (hpu' 0 hy).symm
    · refine (hy₂.add (hv1c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy using (hpu' 1 hy).symm
  · intro x hx
    have h := (hu.tendsto_displacement x hx).add
      ((hvc.continuousAt (x := ![x, 0])).tendsto.mono_left (nhdsWithin_le_nhds (s := openQuadrant)))
    have hv0x : v ![x, 0] = 0 := by simpa [hv] using hΦ0 x hx
    rw [hv0x, add_zero] at h
    exact h
  · intro x hx
    have h := ((hu.tendsto_velocity x hx).add
      ((hv1c.continuousAt (x := ![x, 0])).tendsto.mono_left
        (nhdsWithin_le_nhds (s := openQuadrant)))).congr' (by
          filter_upwards [self_mem_nhdsWithin] with y hy using (hpu' 1 hy).symm)
    have hv1x : partialDeriv v 1 ![x, 0] = 0 := by
      rw [hv1]
      simp [hΦ'0 x hx]
    simpa [hv1x] using h
  · intro F G F' G' hFG hFG' η hη
    obtain ⟨hrep, hnorm⟩ := hFG
    obtain ⟨hrep', hnorm'⟩ := hFG'
    -- The profiles of `u + v` are those of `u` shifted, with `Φ` added to `G`.
    have hsum : ∀ ξ η, |η| < ξ → F' ξ + G' η = F ξ + G η + Φ η := by
      intro ξ η hξ
      have hP : charPoint c ξ η ∈ openQuadrant :=
        charPoint_mem hc (by linarith [neg_abs_le η]) (by linarith [le_abs_self η])
      have h1 := hrep _ hP
      have h2 := hrep' _ hP
      rw [charPoint_add hc, charPoint_sub hc] at h1 h2
      have h3 : (u + v) (charPoint c ξ η) = u (charPoint c ξ η) + Φ η := by
        simp only [Pi.add_apply, hv, charPoint_sub hc]
      linarith
    have hF' : ∀ ξ ∈ Ioi (0 : ℝ), F' ξ = F ξ + (G 0 - G' 0) := by
      intro ξ hξ
      have h := hsum ξ 0 (by simpa using hξ)
      rw [hΦ0 0 le_rfl] at h
      linarith
    have hlim : Tendsto F' (𝓝[>] 0) (𝓝 (G 0 + (G 0 - G' 0))) := by
      refine (hnorm.add_const (G 0 - G' 0)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ξ hξ using (hF' ξ hξ).symm
    have hG'0 : G' 0 = G 0 := by
      have := tendsto_nhds_unique hnorm' hlim
      linarith
    have h := hsum (|η| + 1) η (lt_add_one _)
    have h' := hF' (|η| + 1) (mem_Ioi.2 (by positivity))
    have hpos : 0 < Φ η := expNegInvGlue.pos_of_pos (by linarith)
    intro hEq
    rw [hG'0, sub_self, add_zero] at h'
    linarith

end IsHalfLineWaveSolution

/-- **Characteristic profiles determined by initial data for a half-line wave.** Let $c > 0$ and
let $u$ be a classical solution of the wave equation $u_{tt} = c^2 u_{xx}$ for $x > 0$, $t > 0$,
with initial displacement $g(x) = u(x, 0)$ and velocity $h(x) = u_t(x, 0)$: $u$ is twice
continuously differentiable in the open quadrant, $u$, $u_x$ and $u_t$ extend continuously to its
closure, and the initial data are traces in this sense, the corner values included. Then:

- $u$ has a representation $u(x, t) = F(x + ct) + G(x - ct)$ in the open quadrant whose
  profiles are normalized by $F(0) = G(0)$, where $F(0)$ is the limit of $F$ at $0$ from the right;
- for every such normalized representation and every $s > 0$,
  $F(s) = \frac{g(s)}{2} + \frac{1}{2c}\int_0^s h(y)\,dy$ and
  $G(s) = \frac{g(s)}{2} - \frac{1}{2c}\int_0^s h(y)\,dy$;
- the initial data do not determine $G$ at negative arguments, which the representation uses in
  the region $0 < x < ct$: there is another such solution $u'$ with the same initial data whose
  normalized profile $G'$ differs from $G$ at every negative argument.

For $x > ct$ both arguments $x + ct$ and $x - ct$ are positive.

Source: [V. Ivrii, *Partial Differential Equations* (§2.6.1, (2.6.1)–(2.6.7) and the discussion
after (2.6.7), pp. 67–68; §2.4.1, Proposition 2.4.1, (2.4.1)–(2.4.4),
pp. 53–54) (not read; unverified)][ivrii2021pde]. -/
theorem initialData_determine_positive_profiles {c : ℝ} (hc : 0 < c) {u : (Fin 2 → ℝ) → ℝ}
    {g h : ℝ → ℝ} (hu : IsHalfLineWaveSolution c u g h) :
    (∃ F G : ℝ → ℝ, IsNormalizedProfilePair c u F G) ∧
      (∀ F G : ℝ → ℝ, IsNormalizedProfilePair c u F G → ∀ s, 0 < s →
        F s = g s / 2 + 1 / (2 * c) * ∫ y in (0 : ℝ)..s, h y ∧
          G s = g s / 2 - 1 / (2 * c) * ∫ y in (0 : ℝ)..s, h y) ∧
      ∃ u' : (Fin 2 → ℝ) → ℝ, IsHalfLineWaveSolution c u' g h ∧
        ∀ F G F' G' : ℝ → ℝ, IsNormalizedProfilePair c u F G →
          IsNormalizedProfilePair c u' F' G' → ∀ η, η < 0 → G' η ≠ G η :=
  -- `IsHalfLineWaveSolution.exists_isNormalizedProfilePair`,
  -- `IsNormalizedProfilePair.profiles_eq` and `IsHalfLineWaveSolution.exists_ne_profile_of_neg`.
  ⟨hu.exists_isNormalizedProfilePair hc,
    fun _ _ hFG _ hs => hFG.profiles_eq hc hu.contDiffOn hu.tendsto_displacement
      hu.tendsto_velocity hs,
    hu.exists_ne_profile_of_neg hc⟩

end MathlibExt.Analysis.PDE.HalfLineWave
