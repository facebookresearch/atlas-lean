/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Return time to a transversal hypersurface

`ReturnTime.sectionTime` constructs a smooth branch of hitting times near a specified hit
of a local flow. It gives a local Poincaré map at a periodic return, without requiring the
period to be minimal.
-/

public section

namespace ReturnTime

open Set Filter
open scoped Topology ContDiff

local notation "Space" n:max => EuclideanSpace ℝ (Fin n)

private lemma scalar (L : ℝ →L[ℝ] ℝ) (h : L 1 ≠ 0) : L.IsInvertible := by
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ h), ?_⟩
  apply ContinuousLinearMap.ext_ring
  simp

/-- **Return time to a transversal hypersurface.** Let `k ≥ 1` be finite and `f` a $C^k$
vector field on an open set `M` in Euclidean space. Write `Φ (y, t)` for the local flow at
time `t` from `y`. It is jointly $C^k$ on an open domain `D`. For each `y ∈ M`, its time
slice is an interval containing zero, on which the trajectory starts at `y`, stays in `M`
and solves the autonomous equation with field `f`.

On an open subset `U` of `M`, let `S` be $C^k$ with $DS(z)[f(z)]$ nonzero at every point
of its zero set $\Sigma$ in `U`. If the trajectory from `x ∈ M` hits $\Sigma$ at a time `T`
in its domain, there is a $C^k$ function `τ` on an open neighborhood `V` of `x` in `M`
with `τ x = T`. For every `y ∈ V`, the flow is defined at `(y, τ y)` and hits $\Sigma$
there. This is a local choice near `T`, not necessarily the first positive hit.

If `Φ (x, T) = x`, in particular at a period, the local Poincaré map sends each point `y`
of $V\cap\Sigma$ to `Φ (y, τ y)` in $\Sigma$. The $C^k$ extension to `V` fixing `x` is
derived here. Only the local differential equation and regularity near the hit are needed
from the flow, not a global flow law.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (AMS Graduate
Studies in Mathematics 140, author's preliminary version, §6.4, p. 197, (6.23)–(6.25) and
Lemma 6.9; §6.2, p. 188, standing hypotheses following
(6.7))][teschl2012ode] (not read; unverified). -/
theorem sectionTime {n k : ℕ} (hk : 1 ≤ k) {M U : Set (Space n)} (hm : IsOpen M)
    (hu : IsOpen U) (_sub : U ⊆ M) (f : Space n → Space n) (_hf : ContDiffOn ℝ k f M)
    {D : Set (Space n × ℝ)} (op : IsOpen D) (Φ : Space n × ℝ → Space n)
    (reg : ContDiffOn ℝ k Φ D)
    (flow : ∀ y ∈ M, (y, 0) ∈ D ∧ Φ (y, 0) = y ∧ {t | (y, t) ∈ D}.OrdConnected ∧
      MapsTo (fun t => Φ (y, t)) {t | (y, t) ∈ D} M ∧
      IsIntegralCurveOn (fun t => Φ (y, t)) (fun _ => f) {t | (y, t) ∈ D})
    (S : Space n → ℝ) (cs : ContDiffOn ℝ k S U)
    (trans : ∀ z ∈ U, S z = 0 → fderiv ℝ S z (f z) ≠ 0)
    (x : Space n) (T : ℝ) (hx : x ∈ M) (hd : (x, T) ∈ D)
    (hit : Φ (x, T) ∈ U) (zero : S (Φ (x, T)) = 0) :
    let sectionSet := {z | z ∈ U ∧ S z = 0}
    ∃ V : Set (Space n), IsOpen V ∧ x ∈ V ∧ V ⊆ M ∧ ∃ τ : Space n → ℝ,
      ContDiffOn ℝ k τ V ∧ τ x = T ∧ (∀ y ∈ V, (y, τ y) ∈ D ∧ Φ (y, τ y) ∈ sectionSet) ∧
      (Φ (x, T) = x → ∃ P : Space n → Space n, ContDiffOn ℝ k P V ∧ P x = x ∧
        MapsTo P (V ∩ sectionSet) sectionSet ∧ ∀ y ∈ V ∩ sectionSet, P y = Φ (y, τ y)) := by
  intro sectionSet
  have pn : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  have gp := reg.contDiffAt (op.mem_nhds hd)
  have ss := cs.contDiffAt (hu.mem_nhds hit)
  let F := S ∘ Φ
  have cg : ContDiffAt ℝ k F (x, T) := ss.comp _ gp
  have path : HasDerivAt (fun t => (x, t)) (0, 1) T :=
    (hasDerivAt_const T x).prodMk (hasDerivAt_id' T)
  have dom : {t | (x, t) ∈ D} ∈ 𝓝 T := path.continuousAt (op.mem_nhds hd)
  have vel := ((flow x hx).2.2.2.2.isIntegralCurveAt dom).hasDerivAt
  have eq : fderiv ℝ F (x, T) (0, 1) = fderiv ℝ S (Φ (x, T)) (f (Φ (x, T))) :=
    ((cg.differentiableAt pn).hasFDerivAt.comp_hasDerivAt T path).unique
      ((ss.differentiableAt pn).hasFDerivAt.comp_hasDerivAt T vel)
  have inv : (fderiv ℝ F (x, T) ∘L ContinuousLinearMap.inr ℝ (Space n) ℝ).IsInvertible :=
    scalar _ (eq.trans_ne (trans _ hit zero))
  let τ := cg.implicitFunction pn inv
  have te : τ x = T := cg.implicitFunction_apply_self pn inv
  have ct : ContDiffAt ℝ k τ x := cg.contDiffAt_implicitFunction pn inv
  let g (y : Space n) := (y, τ y)
  have gt : Tendsto g (𝓝 x) (𝓝 (x, T)) := by
    rw [← te]
    exact tendsto_id.prodMk_nhds ct.continuousAt
  have ev : ∀ᶠ y in 𝓝 x, y ∈ M ∧ ContDiffAt ℝ k τ y ∧ g y ∈ D ∧ Φ (g y) ∈ sectionSet := by
    filter_upwards [hm.mem_nhds hx, ct.eventually (by simp), gt.eventually (op.eventually_mem hd),
      (gp.continuousAt.tendsto.comp gt).eventually (hu.eventually_mem hit),
      cg.eventually_apply_implicitFunction pn inv] with y hy ty dy uy fy
    exact ⟨hy, ty, dy, uy, fy.trans zero⟩
  obtain ⟨V, vs, vo, vx⟩ := eventually_nhds_iff.mp ev
  have t : ContDiffOn ℝ k τ V := fun y hy => (vs y hy).2.1.contDiffWithinAt
  refine ⟨V, vo, vx, fun y hy => (vs y hy).1, τ, t, te, fun y hy => (vs y hy).2.2, ?_⟩
  intro periodic
  exact ⟨Φ ∘ g, reg.comp (contDiffOn_id.prodMk t) (fun y hy => (vs y hy).2.2.1),
    by simp [g, te, periodic], fun y hy => (vs y hy.1).2.2.2, fun _ _ => rfl⟩

end ReturnTime
