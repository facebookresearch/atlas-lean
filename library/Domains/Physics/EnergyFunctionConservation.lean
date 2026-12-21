/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Conservation of the energy function of a Lagrangian

Let `L (t, x, v)` be a `C²` Lagrangian on `I × U × E`, with `I ⊆ ℝ` and `U ⊆ E` open and `E` a
real normed space, and let `q` be a `C²` solution of the Euler–Lagrange equations on `I` with
values in `U`. Along `q`, the energy function `h = ∂ᵥL (q') - L` changes at the rate `-∂ₜL`;
on an interval, `h` is therefore constant when `∂ₜL` vanishes along `q`. For a natural
Lagrangian `L = vᵀ G(x) v / 2 - V(x)` on `ℝⁿ`, `h = vᵀ G(x) v / 2 + V(x)`, for every square
matrix `G(x)`, symmetric or not.

## Main results

* `Domains.Physics.EnergyFunctionConservation.hasDerivAt_energyFunction`: the rate of change of
  the energy function along a solution, at a time where the Euler–Lagrange equation holds.
* `Domains.Physics.EnergyFunctionConservation.energyFunction_eq_of_deriv_eq_zero`: the energy
  function is constant along a solution on an open interval along which `∂ₜL` vanishes.
* `Domains.Physics.EnergyFunctionConservation.energyFunction_naturalLagrangian`: the energy
  function of a natural Lagrangian.
* `WantedExt.Physics.energy_function_derivative`: the three statements in the setting of the
  configuration space `ℝⁿ`.

## Implementation notes

Write `F (t, x, v) = L t x v`. On the open set `I × U × E`, the three partial derivatives of `L`
are `fderiv ℝ F` composed with the inclusions of the three factors, and `fderiv ℝ F` is
differentiable because `F` is `C²`. With `A s = ∂ᵥL (s, q s, q' s)`, the product rule gives
`d/ds (A s (q' s)) = A' (q') + A (q'')`, the Euler–Lagrange equation replaces `A'` by `∂ₓL`, and
the chain rule gives `d/ds L (s, q s, q' s) = ∂ₜL + ∂ₓL (q') + ∂ᵥL (q'')`; the difference is
`-∂ₜL`. For the natural Lagrangian, the derivative of `w ↦ wᵀ M w` at `v` in the direction `v`
is the derivative of `s ↦ s² vᵀ M v` at `s = 1`, which is `2 vᵀ M v` for every square matrix `M`.
-/

@[expose] public section

open Set Matrix Filter

namespace Domains.Physics.EnergyFunctionConservation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Rate of change of the energy function along a solution.** Let $E$ be a real normed space,
let $I \subseteq \mathbb{R}$ and $U \subseteq E$ be open sets, and let $L(s, x, v) \in \mathbb{R}$,
for $s \in \mathbb{R}$ and $x, v \in E$, be of class $C^2$ as a function of $(s, x, v)$ on
$I \times U \times E$. Write $\partial_v L(s, x, v)$ and $\partial_x L(s, x, v)$ for the
derivatives of $w \mapsto L(s, x, w)$ at $v$ and of $y \mapsto L(s, y, v)$ at $x$, which are
continuous linear forms on $E$, and $\partial_s L(s, x, v)$ for the derivative of
$r \mapsto L(r, x, v)$ at $s$. Let $q : \mathbb{R} \to E$ be of class $C^2$ on $I$, with
$q(s) \in U$ for every $s \in I$ and derivative $\dot q$, and let $t \in I$ be a time at which
$q$ satisfies the Euler–Lagrange equation: the derivative at $s = t$ of
$s \mapsto \partial_v L(s, q(s), \dot q(s))$ equals $\partial_x L(t, q(t), \dot q(t))$, as linear
forms. Then the energy function along $q$,
$s \mapsto \partial_v L(s, q(s), \dot q(s))\,\dot q(s) - L(s, q(s), \dot q(s))$, has derivative
$-\partial_s L(t, q(t), \dot q(t))$ at $t$.

Source: derived here. -/
theorem hasDerivAt_energyFunction {I : Set ℝ} {U : Set E} (hI : IsOpen I) (hU : IsOpen U)
    {L : ℝ → E → E → ℝ}
    (hL : ContDiffOn ℝ 2 (fun p : ℝ × E × E => L p.1 p.2.1 p.2.2) (I ×ˢ U ×ˢ univ))
    {q : ℝ → E} (hq : ContDiffOn ℝ 2 q I) (hqU : ∀ s ∈ I, q s ∈ U) {t : ℝ} (ht : t ∈ I)
    (hEL : deriv (fun s => fderiv ℝ (fun w => L s (q s) w) (deriv q s)) t =
      fderiv ℝ (fun y => L t y (deriv q t)) (q t)) :
    HasDerivAt
      (fun s => fderiv ℝ (fun w => L s (q s) w) (deriv q s) (deriv q s) - L s (q s) (deriv q s))
      (-deriv (fun s => L s (q t) (deriv q t)) t) t := by
  let F : ℝ × E × E → ℝ := fun p => L p.1 p.2.1 p.2.2
  have hS : IsOpen (I ×ˢ U ×ˢ (univ : Set E)) := hI.prod (hU.prod isOpen_univ)
  -- `F` and `fderiv ℝ F` are differentiable on the open set `I × U × E`.
  have hF : ∀ p ∈ I ×ˢ U ×ˢ (univ : Set E), HasFDerivAt F (fderiv ℝ F p) p := fun p hp =>
    ((hL.differentiableOn (by norm_num)).differentiableAt (hS.mem_nhds hp)).hasFDerivAt
  have hF' : ∀ p ∈ I ×ˢ U ×ˢ (univ : Set E), DifferentiableAt ℝ (fderiv ℝ F) p := fun p hp =>
    ((hL.fderiv_of_isOpen (m := 1) hS (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt (hS.mem_nhds hp)
  -- `q` and its derivative are differentiable on the open set `I`.
  have hq₁ : ∀ s ∈ I, DifferentiableAt ℝ q s := fun s hs =>
    (hq.differentiableOn (by norm_num)).differentiableAt (hI.mem_nhds hs)
  have hq₂ : ∀ s ∈ I, DifferentiableAt ℝ (deriv q) s := fun s hs =>
    ((hq.deriv_of_isOpen (m := 1) hI (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt (hI.mem_nhds hs)
  have hmem : ∀ s ∈ I, ((s, q s, deriv q s) : ℝ × E × E) ∈ I ×ˢ U ×ˢ (univ : Set E) :=
    fun s hs => ⟨hs, hqU s hs, trivial⟩
  -- The partial derivatives in `x` and `v` are `fderiv ℝ F` composed with the inclusions.
  let Jx : E →L[ℝ] ℝ × E × E :=
    (0 : E →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E))
  let Jv : E →L[ℝ] ℝ × E × E :=
    (0 : E →L[ℝ] ℝ).prod ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E))
  have hx : ∀ s x v, ((s, x, v) : ℝ × E × E) ∈ I ×ˢ U ×ˢ (univ : Set E) →
      fderiv ℝ (fun y => L s y v) x = (fderiv ℝ F (s, x, v)).comp Jx := by
    intro s x v hp
    have h₀ : HasFDerivAt (fun y : E => ((s, y, v) : ℝ × E × E)) Jx x :=
      (hasFDerivAt_const s x).prodMk ((hasFDerivAt_id x).prodMk (hasFDerivAt_const v x))
    have hc := (hF _ hp).comp x h₀
    exact hc.fderiv
  have hv : ∀ s x v, ((s, x, v) : ℝ × E × E) ∈ I ×ˢ U ×ˢ (univ : Set E) →
      fderiv ℝ (fun w => L s x w) v = (fderiv ℝ F (s, x, v)).comp Jv := by
    intro s x v hp
    have h₀ : HasFDerivAt (fun w : E => ((s, x, w) : ℝ × E × E)) Jv v :=
      (hasFDerivAt_const s v).prodMk ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v))
    have hc := (hF _ hp).comp v h₀
    exact hc.fderiv
  -- The time derivative is `fderiv ℝ F` applied to `(1, 0, 0)`.
  have hT : deriv (fun s => L s (q t) (deriv q t)) t =
      fderiv ℝ F (t, q t, deriv q t) (1, 0, 0) := by
    have h₀ : HasDerivAt (fun s : ℝ => ((s, q t, deriv q t) : ℝ × E × E)) (1, 0, 0) t :=
      (hasDerivAt_id' t).prodMk ((hasDerivAt_const t (q t)).prodMk (hasDerivAt_const t (deriv q t)))
    have hc := (hF _ (hmem t ht)).comp_hasDerivAt t h₀
    exact hc.deriv
  -- The curve `s ↦ (s, q s, q' s)` and its derivative at `t`.
  have hφ : HasDerivAt (fun s => ((s, q s, deriv q s) : ℝ × E × E))
      (1, deriv q t, deriv (deriv q) t) t :=
    (hasDerivAt_id' t).prodMk ((hq₁ t ht).hasDerivAt.prodMk (hq₂ t ht).hasDerivAt)
  -- The momentum `A s = ∂ᵥL (s, q s, q' s)` is differentiable at `t`.
  have hA : DifferentiableAt ℝ (fun s => fderiv ℝ (fun w => L s (q s) w) (deriv q s)) t := by
    have hd : DifferentiableAt ℝ
        (fun s => (fderiv ℝ F ((s, q s, deriv q s) : ℝ × E × E)).comp Jv) t :=
      ((hF' _ (hmem t ht)).comp t hφ.differentiableAt).clm_comp (differentiableAt_const Jv)
    refine hd.congr_of_eventuallyEq (eventually_of_mem (hI.mem_nhds ht) fun s hs => ?_)
    exact hv s (q s) (deriv q s) (hmem s hs)
  have hP := hA.hasDerivAt.clm_apply (hq₂ t ht).hasDerivAt
  have hL' := (hF _ (hmem t ht)).comp_hasDerivAt t hφ
  refine (hP.sub hL').congr_deriv ?_
  rw [hEL, hx t (q t) (deriv q t) (hmem t ht), hv t (q t) (deriv q t) (hmem t ht), hT]
  have hsplit : ((1 : ℝ), deriv q t, deriv (deriv q) t) =
      (1, 0, 0) + (Jx (deriv q t) + Jv (deriv (deriv q) t)) := by
    simp [Jx, Jv]
  rw [hsplit, map_add, map_add]
  simp only [ContinuousLinearMap.comp_apply]
  abel

/-- **Conservation of the energy function.** Let $E$ be a real normed space, let
$I \subseteq \mathbb{R}$ be an open set that contains every point between two of its points (an
open interval, possibly empty or unbounded), let $U \subseteq E$ be open, and let
$L(s, x, v) \in \mathbb{R}$, for $s \in \mathbb{R}$ and $x, v \in E$, be of class $C^2$ as a
function of $(s, x, v)$ on $I \times U \times E$. Write $\partial_v L(s, x, v)$ and
$\partial_x L(s, x, v)$ for the derivatives of $w \mapsto L(s, x, w)$ at $v$ and of
$y \mapsto L(s, y, v)$ at $x$, which are continuous linear forms on $E$, and
$\partial_s L(s, x, v)$ for the derivative of $r \mapsto L(r, x, v)$ at $s$. Let
$q : \mathbb{R} \to E$ be of class $C^2$ on $I$, with $q(s) \in U$ for every $s \in I$ and
derivative $\dot q$, satisfying the Euler–Lagrange equation at every $s \in I$: the derivative of
$r \mapsto \partial_v L(r, q(r), \dot q(r))$ at $s$ equals $\partial_x L(s, q(s), \dot q(s))$, as
linear forms. If $\partial_s L(s, q(s), \dot q(s)) = 0$ for every $s \in I$, then the energy
function $\partial_v L(s, q(s), \dot q(s))\,\dot q(s) - L(s, q(s), \dot q(s))$ takes the same
value at any two points $s, t \in I$.

Source: derived here. -/
theorem energyFunction_eq_of_deriv_eq_zero {I : Set ℝ} {U : Set E} (hI : IsOpen I)
    (hI' : I.OrdConnected) (hU : IsOpen U) {L : ℝ → E → E → ℝ}
    (hL : ContDiffOn ℝ 2 (fun p : ℝ × E × E => L p.1 p.2.1 p.2.2) (I ×ˢ U ×ˢ univ))
    {q : ℝ → E} (hq : ContDiffOn ℝ 2 q I) (hqU : ∀ s ∈ I, q s ∈ U)
    (hEL : ∀ t ∈ I, deriv (fun s => fderiv ℝ (fun w => L s (q s) w) (deriv q s)) t =
      fderiv ℝ (fun y => L t y (deriv q t)) (q t))
    (hLt : ∀ t ∈ I, deriv (fun s => L s (q t) (deriv q t)) t = 0) {s t : ℝ} (hs : s ∈ I)
    (ht : t ∈ I) :
    fderiv ℝ (fun w => L s (q s) w) (deriv q s) (deriv q s) - L s (q s) (deriv q s) =
      fderiv ℝ (fun w => L t (q t) w) (deriv q t) (deriv q t) - L t (q t) (deriv q t) := by
  have hd := fun r (hr : r ∈ I) => hasDerivAt_energyFunction hI hU hL hq hqU hr (hEL r hr)
  exact hI.is_const_of_deriv_eq_zero (f := fun r =>
      fderiv ℝ (fun w => L r (q r) w) (deriv q r) (deriv q r) - L r (q r) (deriv q r))
    hI'.isPreconnected (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => by rw [(hd r hr).deriv, hLt r hr, neg_zero]; rfl) hs ht

/-- **Energy function of a natural Lagrangian.** Let $\iota$ be a finite type, and for every
$x \in \mathbb{R}^\iota$ let $G(x)$ be a real $\iota \times \iota$ matrix, not necessarily
symmetric, and $V(x)$ a real number. Let $L(x, v) = \tfrac12 v^{\mathsf T} G(x) v - V(x)$ for
$x, v \in \mathbb{R}^\iota$, and write $\partial_v L(x, v)$ for the derivative of
$w \mapsto L(x, w)$ at $v$. Then the energy function $\partial_v L(x, v)\,v - L(x, v)$ equals
$\tfrac12 v^{\mathsf T} G(x) v + V(x)$.

Source: derived here. -/
theorem energyFunction_naturalLagrangian {ι : Type*} [Fintype ι] (G : (ι → ℝ) → Matrix ι ι ℝ)
    (V : (ι → ℝ) → ℝ) (x v : ι → ℝ) :
    fderiv ℝ (fun w => 1 / 2 * (w ⬝ᵥ G x *ᵥ w) - V x) v v - (1 / 2 * (v ⬝ᵥ G x *ᵥ v) - V x) =
      1 / 2 * (v ⬝ᵥ G x *ᵥ v) + V x := by
  have hf : Differentiable ℝ (fun w : ι → ℝ => 1 / 2 * (w ⬝ᵥ G x *ᵥ w) - V x) := by
    simp only [dotProduct, mulVec]
    fun_prop
  -- The derivative in the direction `v` is the derivative along `s ↦ s • v` at `s = 1`.
  have h₁ : HasDerivAt (fun s : ℝ => 1 / 2 * ((s • v) ⬝ᵥ G x *ᵥ (s • v)) - V x)
      (fderiv ℝ (fun w => 1 / 2 * (w ⬝ᵥ G x *ᵥ w) - V x) v v) 1 := by
    have hγ : HasDerivAt (fun s : ℝ => s • v) v 1 := by
      simpa using (hasDerivAt_id' (1 : ℝ)).smul_const v
    have := (hf ((1 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 1 hγ
    simpa only [one_smul, Function.comp_def] using this
  have h₂ : HasDerivAt (fun s : ℝ => 1 / 2 * ((s • v) ⬝ᵥ G x *ᵥ (s • v)) - V x)
      (v ⬝ᵥ G x *ᵥ v) 1 := by
    have hfun : (fun s : ℝ => 1 / 2 * ((s • v) ⬝ᵥ G x *ᵥ (s • v)) - V x) =
        fun s => 1 / 2 * (v ⬝ᵥ G x *ᵥ v) * s ^ 2 - V x := by
      ext s
      simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [hfun]
    convert ((hasDerivAt_pow 2 (1 : ℝ)).const_mul (1 / 2 * (v ⬝ᵥ G x *ᵥ v))).sub_const (V x)
      using 1
    ring
  rw [h₁.unique h₂]
  ring

end Domains.Physics.EnergyFunctionConservation

namespace WantedExt.Physics

open Domains.Physics.EnergyFunctionConservation

/-- Take the configuration space `ℝⁿ`, written `Fin n → ℝ`, an open interval `I ⊆ ℝ`, an open set
`U ⊆ ℝⁿ`, and a Lagrangian `L : ℝ → ℝⁿ → ℝⁿ → ℝ` of arguments `(t, x, v)` that is `C²` on
`I × U × ℝⁿ`. Write `∂ᵥL t x v` for the derivative `fderiv ℝ (fun w => L t x w) v` in `v`,
`∂ₓL t x v` for the derivative `fderiv ℝ (fun y => L t y v) x` in `x`, and `∂ₜL t x v` for
`deriv (fun s => L s x v) t`, and let the energy function be `h t x v = ∂ᵥL t x v v - L t x v`.
A solution is a `C²` curve `q` on `I` with values in `U` that satisfies the Euler–Lagrange equations
`d/dt ∂ᵥL t (q t) (q' t) = ∂ₓL t (q t) (q' t)` at every `t ∈ I`, as equalities of linear forms,
with `q' = deriv q`. Then:

1. along every solution, `t ↦ h t (q t) (q' t)` has derivative `-∂ₜL t (q t) (q' t)` at every
   `t ∈ I`;
2. if `∂ₜL = 0` on `I × U × ℝⁿ`, then `h t (q t) (q' t)` is the same for all `t ∈ I`;
3. for a natural Lagrangian `L t x v = (1 / 2) * v ⬝ᵥ (G x *ᵥ v) - V x`, with `G x` a
   symmetric matrix for every `x`, `h t x v = (1 / 2) * v ⬝ᵥ (G x *ᵥ v) + V x`, kinetic plus
   potential energy.

Source: V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd edition, Springer, 1989,
Chapter 4; E. Noether, "Invariant variation problems", English translation by M. A. Tavel,
Transport Theory and Statistical Physics 1 (1971), 186–207. -/
public theorem energy_function_derivative {n : ℕ}
    (I : Set ℝ) (U : Set (Fin n → ℝ)) (hI : IsOpen I ∧ I.OrdConnected ∧ I.Nonempty)
    (hU : IsOpen U) (L : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hL : ContDiffOn ℝ 2 (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => L p.1 p.2.1 p.2.2)
      (I ×ˢ U ×ˢ univ)) (q : ℝ → Fin n → ℝ) (hq : ContDiffOn ℝ 2 q I) (hqU : ∀ t ∈ I, q t ∈ U)
    (hEL : ∀ t ∈ I,
      deriv (fun s => fderiv ℝ (fun w => L s (q s) w) (deriv q s)) t =
        fderiv ℝ (fun y => L t y (deriv q t)) (q t)) :
    let h : (ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) → ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ :=
      fun L t x v => fderiv ℝ (fun w => L t x w) v v - L t x v
    (∀ t ∈ I, HasDerivAt (fun s => h L s (q s) (deriv q s))
      (-deriv (fun s => L s (q t) (deriv q t)) t) t) ∧
    ((∀ t ∈ I, ∀ x ∈ U, ∀ v, deriv (fun s => L s x v) t = 0) →
      ∀ s ∈ I, ∀ t ∈ I, h L s (q s) (deriv q s) = h L t (q t) (deriv q t)) ∧
    ∀ (G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (V : (Fin n → ℝ) → ℝ),
      (∀ x, (G x).IsSymm) →
      ∀ (t : ℝ) (x v : Fin n → ℝ),
        h (fun _ x v => 1 / 2 * (v ⬝ᵥ G x *ᵥ v) - V x) t x v = 1 / 2 * (v ⬝ᵥ G x *ᵥ v) + V x := by
  intro h
  exact ⟨fun t ht => hasDerivAt_energyFunction hI.1 hU hL hq hqU ht (hEL t ht),
    fun hLt s hs t ht => energyFunction_eq_of_deriv_eq_zero hI.1 hI.2.1 hU hL hq hqU hEL
      (fun r hr => hLt r hr (q r) (hqU r hr) (deriv q r)) hs ht,
    fun G V _ _ x v => energyFunction_naturalLagrangian G V x v⟩

end WantedExt.Physics
