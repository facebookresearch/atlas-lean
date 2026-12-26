/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.CoordinateConnection
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# The coordinate connection on vector fields

The Koszul identity characterizes the pairing of the connection with
another field. In the curvature expression the derivatives of the
directions cancel against their Lie bracket.
-/

namespace MathlibExt.Geometry.TorusCollapse.SmoothMetric

local notation "∞" => ((⊤ : ENat) : WithTop ENat)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (G : SmoothMetric V) {A B C : V → V} {x : V}

/-- The coordinate covariant derivative of the field `B` along `A`. -/
@[expose] public noncomputable def connection (A B : V → V) (x : V) :=
  fderiv ℝ B x (A x) + G.gamma x (A x) (B x)

/-- At a point of smoothness of both fields, their covariant derivative is smooth. -/
public theorem smooth_connection (ha : ContDiffAt ℝ ∞ A x) (hb : ContDiffAt ℝ ∞ B x) :
    ContDiffAt ℝ ∞ (G.connection A B) x :=
  ((hb.fderiv_right (m := ∞) (by simp)).clm_apply ha).add
    ((G.smooth_gamma.contDiffAt.clm_apply ha).clm_apply hb)

private theorem pairingAt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : V → V →L[ℝ] V →L[ℝ] W} (hg : ContDiff ℝ ∞ g)
    (ha : ContDiffAt ℝ ∞ A x) (hb : ContDiffAt ℝ ∞ B x) (u : V) :
    fderiv ℝ (fun y => g y (A y) (B y)) x u =
      g x (A x) (fderiv ℝ B x u) + (g x (fderiv ℝ A x u) (B x) +
        fderiv ℝ g x u (A x) (B x)) := by
  have h := (hg.differentiable (by simp) x).hasFDerivAt
  have h' := (h.clm_apply (ha.differentiableAt (by simp)).hasFDerivAt).clm_apply
    (hb.differentiableAt (by simp)).hasFDerivAt
  exact congrArg (fun L : V →L[ℝ] W => L u) h'.fderiv

/-- The Koszul identity for three vector fields smooth at the given point. -/
public theorem koszul (ha : ContDiffAt ℝ ∞ A x) (hb : ContDiffAt ℝ ∞ B x)
    (hc : ContDiffAt ℝ ∞ C x) :
    G.g x (G.connection A B x) (C x) =
      (fderiv ℝ (fun y => G.g y (B y) (C y)) x (A x) +
        fderiv ℝ (fun y => G.g y (C y) (A y)) x (B x) -
        fderiv ℝ (fun y => G.g y (A y) (B y)) x (C x) -
        G.g x (B x) (fderiv ℝ C x (A x) - fderiv ℝ A x (C x)) -
        G.g x (C x) (fderiv ℝ A x (B x) - fderiv ℝ B x (A x)) +
        G.g x (A x) (fderiv ℝ B x (C x) - fderiv ℝ C x (B x))) / 2 := by
  rw [pairingAt G.smooth hb hc, pairingAt G.smooth hc ha, pairingAt G.smooth ha hb]
  simp only [connection, G.compatible, map_sub, map_add, add_apply,
    G.torsion x, G.symm x]
  ring

private theorem iterate (ha : ContDiffAt ℝ ∞ A x) (hb : ContDiffAt ℝ ∞ B x) (u : V) :
    fderiv ℝ (G.connection A B) x u =
      fderiv ℝ B x (fderiv ℝ A x u) + fderiv ℝ (fderiv ℝ B) x u (A x) +
      (G.gamma x (A x) (fderiv ℝ B x u) + (G.gamma x (fderiv ℝ A x u) (B x) +
        fderiv ℝ G.gamma x u (A x) (B x))) := by
  have h := ((hb.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h' := h.clm_apply (ha.differentiableAt (by simp)).hasFDerivAt
  have h'' := ((G.smooth_gamma.contDiffAt.clm_apply ha).clm_apply hb).differentiableAt (by simp)
  unfold connection
  rw [fderiv_fun_add h'.differentiableAt h'', add_apply,
    pairingAt G.smooth_gamma ha hb, h'.fderiv]
  rfl

/-- For three fields smooth at the point, subtracting the covariant derivative
in the bracket direction from the commutator gives the coordinate curvature. -/
public theorem connection_commutator (ha : ContDiffAt ℝ ∞ A x) (hb : ContDiffAt ℝ ∞ B x)
    (hc : ContDiffAt ℝ ∞ C x) :
    G.connection A (G.connection B C) x - G.connection B (G.connection A C) x -
      G.connection (fun y => fderiv ℝ B y (A y) - fderiv ℝ A y (B y)) C x =
      G.curvature x (A x) (B x) (C x) := by
  conv_lhs => lhs; rhs; rw [connection]
  rw [connection, iterate G hb hc, iterate G ha hc,
    hc.isSymmSndFDerivAt (by simp) (A x) (B x)]
  simp only [connection, curvature, map_add, map_sub, sub_apply]
  abel

end MathlibExt.Geometry.TorusCollapse.SmoothMetric
