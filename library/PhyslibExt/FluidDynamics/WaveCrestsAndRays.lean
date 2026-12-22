/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Calculus.HigherPartials
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathlibExt.Analysis.Calculus.IteratedCoordinatePartials
import MathlibExt.Analysis.SpecialFunctions.ArtanhBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Wave crests and dispersive rays

A phase satisfying a local dispersion law gives a wavenumber transport equation and ray equations.

## i. Overview

The coordinates of a phase are position and time. A dispersion branch has an additional
first coordinate for wavenumber. This separates differentiating frequency as a field from
varying position with wavenumber held fixed. We lift a given ray, without assuming global
smoothness, asserting existence of a ray or estimating the accuracy of geometrical optics.

## ii. Key results

* `FluidDynamics.waveCrest_conservation`: crest conservation and wavenumber transport.
* `FluidDynamics.dispersiveRay_equations`: the Hamiltonian pair and the frequency along a ray.
* `FluidDynamics.surfaceGravityRay_equations`: a fixed depth profile and a varying current.

## iii. Table of contents

* A. Derivatives along curves
* B. Conservation of wave crests
* C. Dispersive ray equations
* D. Gravity waves in a current

## iv. References

* [T. Halsne et al., *Ocean wave tracing v.1: a numerical solver of the wave ray equations
  for ocean waves on variable currents at arbitrary depths* (§2.1,
  pp. 6516–6517)][halsne2023tracing] (not read; unverified).
* [V. Ivrii, *Partial Differential Equations* (§2.2.2, pp. 42–44)][ivrii2021partial]
  (not read; unverified).
* Mathlib, `ContDiffAt.isSymmSndFDerivAt` in `Analysis/Calculus/FDeriv/Symmetric.lean`.

## A. Derivatives along curves
-/

public section

namespace FluidDynamics

open MetaMathlibExt Real Set Filter
open scoped Topology

private lemma along₂ {f : (Fin 2 → ℝ) → ℝ} {u v : ℝ → ℝ} {a b s : ℝ}
    (hu : HasDerivAt u a s) (hv : HasDerivAt v b s)
    (hf : DifferentiableAt ℝ f ![u s, v s]) :
    HasDerivAt (fun r => f ![u r, v r])
      (partialDeriv f 0 ![u s, v s] * a + partialDeriv f 1 ![u s, v s] * b) s := by
  have hp : HasDerivAt (fun r => ![u r, v r]) ![a, b] s := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hu
    · exact hv
  have he : ![a, b] = a • (Pi.single 0 1 : Fin 2 → ℝ) + b • Pi.single 1 1 := by
    ext i
    fin_cases i <;> simp
  have hd := hf.hasFDerivAt.comp_hasDerivAt_of_eq s hp rfl
  rw [he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hd
  rw [partialDeriv_eq_fderiv_apply _ 0 _ hf, partialDeriv_eq_fderiv_apply _ 1 _ hf,
    mul_comm _ a, mul_comm _ b]
  exact hd

private lemma along₃ {f : (Fin 3 → ℝ) → ℝ} {u v w : ℝ → ℝ} {a b c s : ℝ}
    (hu : HasDerivAt u a s) (hv : HasDerivAt v b s) (hw : HasDerivAt w c s)
    (hf : DifferentiableAt ℝ f ![u s, v s, w s]) :
    let z := ![u s, v s, w s]
    HasDerivAt (fun r => f ![u r, v r, w r])
      (partialDeriv f 0 z * a + partialDeriv f 1 z * b + partialDeriv f 2 z * c) s := by
  intro z
  have hp : HasDerivAt (fun r => ![u r, v r, w r]) ![a, b, c] s := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hu
    · exact hv
    · exact hw
  have he : ![a, b, c] = a • (Pi.single 0 1 : Fin 3 → ℝ) + b • Pi.single 1 1 +
      c • Pi.single 2 1 := by
    ext i
    fin_cases i <;> simp
  have hd := hf.hasFDerivAt.comp_hasDerivAt_of_eq s hp rfl
  rw [he, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul] at hd
  rw [partialDeriv_eq_fderiv_apply _ 0 _ hf, partialDeriv_eq_fderiv_apply _ 1 _ hf,
    partialDeriv_eq_fderiv_apply _ 2 _ hf, mul_comm _ a, mul_comm _ b, mul_comm _ c]
  exact hd

/-! ## B. Conservation of wave crests -/

/-- **Conservation of wave crests and transport of wavenumber.** On an open region `S` in
coordinates `(x,t)` let the real phase `θ` be C². Its wavenumber `k = θₓ` and absolute angular
frequency `ω = -θₜ` satisfy `kₜ + ωₓ = 0`. If `k` is positive and `ω = Ω(k,x,t)` throughout
`S`, with `Ω(q,x,t)` of class C¹ near the graph, then `kₜ + Ω_q kₓ = -Ω_x`. The velocity
`Ω_q` is measured in the laboratory frame and `Ω_x` holds `q` fixed; both are evaluated at
`q = k(x,t)`. The positivity restriction selects the branch, not a step of the chain rule.
`partialDeriv` uses the classical coordinate derivative, zero by convention if absent;
the regularity here ensures the derivatives exist.

Source: [T. Halsne et al., *Ocean wave tracing v.1: a numerical solver of the wave ray
equations for ocean waves on variable currents at arbitrary depths* (§2.1, after (3) and
(4)–(8), pp. 6516–6517)][halsne2023tracing] (not read; unverified).

The mixed partials commute locally by `MetaMathlibExt.coordinatePartials_perm`, which uses
Mathlib's `ContDiffAt.isSymmSndFDerivAt`. -/
theorem waveCrest_conservation {S : Set (Fin 2 → ℝ)} (hS : IsOpen S)
    {θ : (Fin 2 → ℝ) → ℝ} (hθ : ContDiffOn ℝ 2 θ S) {z : Fin 2 → ℝ} (hz : z ∈ S) :
    let k := partialDeriv θ 0
    let ω := fun y => -partialDeriv θ 1 y
    partialDeriv k 1 z + partialDeriv ω 0 z = 0 ∧
      ((∀ y ∈ S, 0 < k y) → ∀ Ω : (Fin 3 → ℝ) → ℝ,
        (∀ y ∈ S, ContDiffAt ℝ 1 Ω ![k y, y 0, y 1]) →
        (∀ y ∈ S, ω y = Ω ![k y, y 0, y 1]) →
        let p := ![k z, z 0, z 1]
        partialDeriv k 1 z + partialDeriv Ω 0 p * partialDeriv k 0 z = -partialDeriv Ω 1 p) := by
  intro k ω
  have mixed : partialDeriv k 1 z = partialDeriv (partialDeriv θ 1) 0 z :=
    coordinatePartials_perm hS (List.Perm.swap 0 1 []) hθ hz
  have ht : HasDerivAt (fun r : ℝ => partialDeriv θ 1 (z + r • Pi.single 0 1))
      (partialDeriv (partialDeriv θ 1) 0 z) 0 :=
    hasDerivAt_coordinatePartials_axis hS [1] 0 hθ hz
  have balance : partialDeriv k 1 z + partialDeriv ω 0 z = 0 := by
    rw [mixed, show partialDeriv ω 0 z = -partialDeriv (partialDeriv θ 1) 0 z from ht.neg.deriv]
    exact add_neg_cancel _
  refine ⟨balance, ?_⟩
  intro _hk Ω hΩ he p
  let line := fun r : ℝ => z + r • Pi.single 0 (1 : ℝ)
  have hline : line 0 = z := by simp [line]
  have hd : HasDerivAt (fun r => k (line r)) (partialDeriv k 0 z) 0 :=
    hasDerivAt_coordinatePartials_axis hS [0] 0 hθ hz
  have hx : HasDerivAt (fun r => line r 0) 1 0 := by
    simpa [line] using (hasDerivAt_id' (0 : ℝ)).const_add (z 0)
  have hc : HasDerivAt (fun r => line r 1) 0 0 := by
    simpa [line, Pi.single_apply] using hasDerivAt_const (0 : ℝ) (z 1)
  have hcomp := along₃ (f := Ω) hd hx hc (by
    rw [hline]
    exact (hΩ z hz).differentiableAt one_ne_zero)
  have hmem : ∀ᶠ r in 𝓝 (0 : ℝ), line r ∈ S :=
    (show ContinuousAt line 0 by unfold line; fun_prop).tendsto
      (hS.mem_nhds (by rw [hline]; exact hz))
  have heq : (fun r => ω (line r)) =ᶠ[𝓝 0] fun r => Ω ![k (line r), line r 0, line r 1] :=
    hmem.mono fun r hr => he (line r) hr
  have hw : partialDeriv ω 0 z = partialDeriv Ω 0 p * partialDeriv k 0 z +
      partialDeriv Ω 1 p := by
    change deriv (fun r => ω (line r)) 0 = _
    simpa only [hline, mul_one, mul_zero, add_zero, p] using (hcomp.congr_of_eventuallyEq heq).deriv
  rw [hw, ← add_assoc] at balance
  exact eq_neg_of_add_eq_zero_left balance

/-! ## C. Dispersive ray equations -/

/-- **Ray tracing for a dispersive eikonal in a current.** Let `I, J` be open real intervals.
For a real C² phase `θ(x,t)` on `I × J`, write `k = θₓ > 0` and `ω = -θₜ`. Assume the eikonal
`ω(x,t) = Ω(k(x,t),x,t)` for a branch `Ω(q,x,t)` of class C¹ near the graph. For a C¹ curve
`X : L → I` on an open subinterval of `J`, set `K(t) = k(X(t),t)` and `W(t) = ω(X(t),t)`.
Take all branch partials at `(K(t),X(t),t)`, holding the other arguments fixed.

If `X' = Ω_q`, then `K' = -Ω_x` and `W' = Ω_t`. The derivative of `(K,X)` is the Hamiltonian
vector `(-Ω_x, Ω_q)` in momentum–position order. If the branch has no explicit time dependence,
so `Ω(q,x,t) = Ω(q,x,s)` for all `q` and `x ∈ I`, `t,s ∈ J`, then `W` is constant on `L`.
Only `L` needs connectedness for the proof; `I` and `J` are intervals as in the model.
`partialDeriv` and `deriv` return zero for absent derivatives; the regularity hypotheses give
classical derivatives here.

Source: [V. Ivrii, *Partial Differential Equations* (7 June 2021 snapshot, §2.2.2,
(2.2.2), (2.2.5)–(2.2.8) and Remark 2.2.3, (2.2.10)–(2.2.11),
pp. 42–44)][ivrii2021partial] (not read; unverified).

Source: [T. Halsne et al., *Ocean wave tracing v.1: a numerical solver of the wave ray
equations for ocean waves on variable currents at arbitrary depths* (§2.1,
(2)–(10), pp. 6516–6517)][halsne2023tracing] (not read; unverified). -/
theorem dispersiveRay_equations {I J L : Set ℝ} (hI : IsOpen I) (_hIc : IsPreconnected I)
    (hJ : IsOpen J) (_hJc : IsPreconnected J) (hL : IsOpen L) (hLc : IsPreconnected L)
    (hLJ : L ⊆ J) {θ : (Fin 2 → ℝ) → ℝ} {Ω : (Fin 3 → ℝ) → ℝ}
    (hθ : ContDiffOn ℝ 2 θ {z | z 0 ∈ I ∧ z 1 ∈ J})
    (hk : ∀ z : Fin 2 → ℝ, z 0 ∈ I → z 1 ∈ J → 0 < partialDeriv θ 0 z)
    (hΩ : ∀ z : Fin 2 → ℝ, z 0 ∈ I → z 1 ∈ J → ContDiffAt ℝ 1 Ω ![partialDeriv θ 0 z, z 0, z 1])
    (he : ∀ z : Fin 2 → ℝ, z 0 ∈ I → z 1 ∈ J →
      -partialDeriv θ 1 z = Ω ![partialDeriv θ 0 z, z 0, z 1])
    {X : ℝ → ℝ} (hX : ContDiffOn ℝ 1 X L) (hXI : MapsTo X L I) :
    let K := fun t => partialDeriv θ 0 ![X t, t]
    let W := fun t => -partialDeriv θ 1 ![X t, t]
    let p := fun t => ![K t, X t, t]
    (∀ t ∈ L, deriv X t = partialDeriv Ω 0 (p t)) →
      (∀ t ∈ L, HasDerivAt X (partialDeriv Ω 0 (p t)) t ∧
        HasDerivAt K (-partialDeriv Ω 1 (p t)) t ∧ HasDerivAt W (partialDeriv Ω 2 (p t)) t ∧
        HasDerivAt (fun s => (K s, X s)) (-partialDeriv Ω 1 (p t), partialDeriv Ω 0 (p t)) t) ∧
      ((∀ q : ℝ, ∀ x ∈ I, ∀ t ∈ J, ∀ s ∈ J, Ω ![q, x, t] = Ω ![q, x, s]) →
        ∀ t ∈ L, ∀ s ∈ L, W t = W s) := by
  intro K W p hvel
  let S := {z : Fin 2 → ℝ | z 0 ∈ I ∧ z 1 ∈ J}
  have hS : IsOpen S := (hI.preimage (continuous_apply 0)).inter (hJ.preimage (continuous_apply 1))
  have hm (t : ℝ) (ht : t ∈ L) : ![X t, t] ∈ S := ⟨hXI ht, hLJ ht⟩
  have hbranch (t : ℝ) (ht : t ∈ L) : DifferentiableAt ℝ Ω (p t) :=
    (hΩ ![X t, t] (hXI ht) (hLJ ht)).differentiableAt one_ne_zero
  have dx (t : ℝ) (ht : t ∈ L) : HasDerivAt X (partialDeriv Ω 0 (p t)) t := by
    rw [← hvel t ht]
    exact ((hX.contDiffAt (hL.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
  have dk (t : ℝ) (ht : t ∈ L) : HasDerivAt K (-partialDeriv Ω 1 (p t)) t := by
    have hreg : ContDiffOn ℝ 1 (partialDeriv θ 0) S := contDiffOn_coordinatePartials hS [0] 1 hθ
    have hd := (hreg.contDiffAt (hS.mem_nhds (hm t ht))).differentiableAt one_ne_zero
    have htr := (waveCrest_conservation hS hθ (hm t ht)).2 (fun z hz => hk z hz.1 hz.2) Ω
      (fun z hz => hΩ z hz.1 hz.2) (fun z hz => he z hz.1 hz.2)
    have hchain := along₂ (dx t ht) (hasDerivAt_id' t) hd
    rw [mul_one, add_comm, mul_comm (partialDeriv (partialDeriv θ 0) 0 _)] at hchain
    exact htr ▸ hchain
  have dw (t : ℝ) (ht : t ∈ L) : HasDerivAt W (partialDeriv Ω 2 (p t)) t := by
    have hchain := along₃ (dk t ht) (dx t ht) (hasDerivAt_id' t) (hbranch t ht)
    have heq : W =ᶠ[𝓝 t] fun s => Ω ![K s, X s, s] :=
      (eventually_mem_set.mpr (hL.mem_nhds ht)).mono fun s hs => he ![X s, s] (hXI hs) (hLJ hs)
    have cancel (a b c : ℝ) : a * -b + b * a + c * 1 = c := by ring
    simpa only [p, cancel] using hchain.congr_of_eventuallyEq heq
  refine ⟨fun t ht => ⟨dx t ht, dk t ht, dw t ht, (dk t ht).prodMk (dx t ht)⟩, ?_⟩
  intro hsteady t ht s hs
  refine hL.is_const_of_deriv_eq_zero hLc
    (fun r hr => (dw r hr).differentiableAt.differentiableWithinAt) ?_ ht hs
  intro r hr
  have hc := along₃ (hasDerivAt_const r (K r)) (hasDerivAt_const r (X r))
    (hasDerivAt_id' r) (hbranch r hr)
  have hlocal : ∀ᶠ u in 𝓝 r, Ω ![K r, X r, u] = Ω (p r) :=
    (eventually_mem_set.mpr (hJ.mem_nhds (hLJ hr))).mono fun u hu =>
      hsteady (K r) (X r) (hXI hr) u hu r (hLJ hr)
  have hz := hc.unique ((hasDerivAt_const r (Ω (p r))).congr_of_eventuallyEq hlocal)
  rw [(dw r hr).deriv]
  simpa [p] using hz

/-! ## D. Gravity waves in a current -/

-- Differentiate the Doppler term with q, x and t independent, before lifting to the ray.
private lemma current_branch {σ U : (Fin 2 → ℝ) → ℝ} {q x t : ℝ}
    (hσ : ContDiffAt ℝ 1 σ ![q, x]) (hU : ContDiffAt ℝ 1 U ![x, t]) :
    let Ω := fun y : Fin 3 → ℝ => σ ![y 0, y 1] + y 0 * U ![y 1, y 2]
    let p := ![q, x, t]
    ContDiffAt ℝ 1 Ω p ∧
      partialDeriv Ω 0 p = partialDeriv σ 0 ![q, x] + U ![x, t] ∧
      partialDeriv Ω 1 p = partialDeriv σ 1 ![q, x] + q * partialDeriv U 0 ![x, t] ∧
      partialDeriv Ω 2 p = q * partialDeriv U 1 ![x, t] := by
  intro Ω p
  have hp (i j : Fin 3) : ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ => ![y i, y j]) p := by
    apply contDiffAt_pi.mpr
    intro r
    fin_cases r
    · exact contDiffAt_apply ℝ (fun _ => ℝ) i p
    · exact contDiffAt_apply ℝ (fun _ => ℝ) j p
  have dq : ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ => y 0) p := by fun_prop
  refine ⟨(hσ.comp p (hp 0 1)).add (dq.mul (hU.comp p (hp 1 2))), ?_⟩
  have hd (i : Fin 3) :
      let e := (Pi.single i 1 : Fin 3 → ℝ)
      partialDeriv Ω i p =
        (partialDeriv σ 0 ![q, x] * e 0 + partialDeriv σ 1 ![q, x] * e 1) +
        (e 0 * U ![x, t] + q *
          (partialDeriv U 0 ![x, t] * e 1 + partialDeriv U 1 ![x, t] * e 2)) := by
    intro e
    let line := fun r : ℝ => p + r • e
    have h0 : line 0 = p := by simp [line]
    have hl : HasDerivAt line e 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add p
    have hc := hasDerivAt_pi.mp hl
    have ds := along₂ (f := σ) (hc 0) (hc 1) (by rw [h0]; exact hσ.differentiableAt one_ne_zero)
    have du := along₂ (f := U) (hc 1) (hc 2) (by rw [h0]; exact hU.differentiableAt one_ne_zero)
    have h := (ds.add ((hc 0).mul du)).deriv
    rw [h0] at h
    exact h
  exact ⟨by simpa [Pi.single_apply] using hd 0, by simpa [Pi.single_apply] using hd 1,
    by simpa [Pi.single_apply] using hd 2⟩

/-- **Surface-gravity rays in a current.** Let `I, J` be open position and time intervals.
For fixed positive gravity `g`, a positive C¹ depth profile `h(x)` and a C¹ current `U(x,t)`,
use the intrinsic frequency and laboratory dispersion branch for `q > 0`:

$$
\sigma(q,x) = \sqrt{gq\tanh(qh(x))}, \qquad \Omega(q,x,t) = \sigma(q,x) + qU(x,t).
$$

On `I × J` take a C² phase `θ` with `k = θₓ > 0` and `ω = -θₜ = Ω(k,x,t)`. On an open
subinterval `L` of `J` suppose the C¹ ray `X` in `I` follows `X' = Ω_q(K,X,t)`, where
`K(t) = k(X(t),t)` and `W(t) = ω(X(t),t)`. Then

$$
X' = \sigma_q + U, \qquad K' = -\sigma_x - K U_x, \qquad W' = K U_t,
$$

with intrinsic partials at `(K,X)` and the current and its partials at `(X,t)`.
The square root is totalised to zero for negative input and absent derivatives to zero.
Here the radicand is positive near the lifted ray and all derivatives are classical.

The momentum equation uses `K' = -(σ_x + K U_x)`: differentiate at fixed `q` before
setting `q = K`.

Source: [T. Halsne et al., *Ocean wave tracing v.1: a numerical solver of the wave ray
equations for ocean waves on variable currents at arbitrary depths* (§2.1, dispersion law
(3) and ray equations including (8), pp. 6516–6517)][halsne2023tracing] (not read; unverified).

Source: [V. Ivrii, *Partial Differential Equations* (7 June 2021 snapshot, §2.2.2,
(2.2.2), (2.2.5)–(2.2.8) and Remark 2.2.3, (2.2.10)–(2.2.11),
pp. 42–44)][ivrii2021partial] (not read; unverified). -/
theorem surfaceGravityRay_equations {I J L : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    (hJ : IsOpen J) (hJc : IsPreconnected J) (hL : IsOpen L) (hLc : IsPreconnected L)
    (hLJ : L ⊆ J) {θ U : (Fin 2 → ℝ) → ℝ} {h : ℝ → ℝ} {g : ℝ} (hg : 0 < g)
    (hh : ContDiffOn ℝ 1 h I) (hhp : ∀ x ∈ I, 0 < h x)
    (hU : ContDiffOn ℝ 1 U {z | z 0 ∈ I ∧ z 1 ∈ J})
    (hθ : ContDiffOn ℝ 2 θ {z | z 0 ∈ I ∧ z 1 ∈ J})
    (hk : ∀ z : Fin 2 → ℝ, z 0 ∈ I → z 1 ∈ J → 0 < partialDeriv θ 0 z)
    {X : ℝ → ℝ} (hX : ContDiffOn ℝ 1 X L) (hXI : MapsTo X L I) :
    let σ := fun y : Fin 2 → ℝ => √(g * y 0 * tanh (y 0 * h (y 1)))
    let Ω := fun y : Fin 3 → ℝ => σ ![y 0, y 1] + y 0 * U ![y 1, y 2]
    let K := fun t => partialDeriv θ 0 ![X t, t]
    let W := fun t => -partialDeriv θ 1 ![X t, t]
    (∀ z : Fin 2 → ℝ, z 0 ∈ I → z 1 ∈ J → -partialDeriv θ 1 z = Ω ![partialDeriv θ 0 z, z 0, z 1]) →
    (∀ t ∈ L, deriv X t = partialDeriv Ω 0 ![K t, X t, t]) →
    ∀ t ∈ L, HasDerivAt X (partialDeriv σ 0 ![K t, X t] + U ![X t, t]) t ∧
      HasDerivAt K (-partialDeriv σ 1 ![K t, X t] - K t * partialDeriv U 0 ![X t, t]) t ∧
      HasDerivAt W (K t * partialDeriv U 1 ![X t, t]) t := by
  intro σ Ω K W he hvel t ht
  have hS : IsOpen {z : Fin 2 → ℝ | z 0 ∈ I ∧ z 1 ∈ J} :=
    (hI.preimage (continuous_apply 0)).inter (hJ.preimage (continuous_apply 1))
  have hs (q x : ℝ) (hq : 0 < q) (hx : x ∈ I) : ContDiffAt ℝ 1 σ ![q, x] := by
    have hdepth := hhp x hx
    have hpos : 0 < g * q * tanh (q * h x) := by
      rw [tanh_eq_sinh_div_cosh]
      exact mul_pos (mul_pos hg hq) (div_pos (sinh_pos_iff.mpr (mul_pos hq hdepth)) (cosh_pos _))
    have dq : ContDiffAt ℝ 1 (fun y : Fin 2 → ℝ => y 0) ![q, x] := by fun_prop
    have dx : ContDiffAt ℝ 1 (fun y : Fin 2 → ℝ => y 1) ![q, x] := by fun_prop
    have dh : ContDiffAt ℝ 1 (fun y : Fin 2 → ℝ => h (y 1)) ![q, x] :=
      (hh.contDiffAt (hI.mem_nhds hx)).comp ![q, x] dx
    have dT := contDiff_tanh.contDiffAt.comp ![q, x] (dq.mul dh)
    exact (((contDiffAt_const (c := g)).mul dq).mul dT).sqrt hpos.ne'
  have hu (x s : ℝ) (hx : x ∈ I) (hs : s ∈ J) : ContDiffAt ℝ 1 U ![x, s] :=
    hU.contDiffAt (hS.mem_nhds ⟨hx, hs⟩)
  have hΩ (z : Fin 2 → ℝ) (hx : z 0 ∈ I) (hs' : z 1 ∈ J) :
      ContDiffAt ℝ 1 Ω ![partialDeriv θ 0 z, z 0, z 1] :=
    (current_branch (hs _ _ (hk z hx hs') hx) (hu _ _ hx hs')).1
  obtain ⟨dx, dk, dw, _⟩ :=
    (dispersiveRay_equations hI hIc hJ hJc hL hLc hLJ hθ hk hΩ he hX hXI hvel).1 t ht
  obtain ⟨_, hq, hx, hs'⟩ := current_branch
    (hs (K t) (X t) (hk ![X t, t] (hXI ht) (hLJ ht)) (hXI ht))
    (hu _ _ (hXI ht) (hLJ ht))
  rw [hq] at dx
  rw [hx] at dk
  rw [hs'] at dw
  refine ⟨dx, ?_, dw⟩
  convert dk using 1
  ring

end FluidDynamics
