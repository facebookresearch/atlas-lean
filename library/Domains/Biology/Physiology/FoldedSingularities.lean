/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Folded singularities of a three-variable cardiac action-potential model

This module proves `WantedExt.Biology.FoldedSingularitiesWanted.folded_singularities`.
-/

@[expose] public section

noncomputable section

namespace WantedExt.Biology.FoldedSingularitiesWanted

/-- Capacitance, gate time constants, conductances, reversal potentials, and sigmoid parameters.
The admissibility conditions are hypotheses of `folded_singularities`. -/
structure Parameters where
  Cm : ℝ
  τf : ℝ
  τx : ℝ
  GCa : ℝ
  GK : ℝ
  ECa : ℝ
  EK : ℝ
  VTd : ℝ
  VTf : ℝ
  VTx : ℝ
  kd : ℝ
  kf : ℝ
  kx : ℝ

/-- Coordinates in the order `(V, f, x)`. -/
abbrev State := Fin 3 → ℝ

/-- Critical-manifold chart coordinates in the order `(V, x)`. -/
abbrev Chart := Fin 2 → ℝ

/-- The steady-state gate function `1 / (1 + exp ((V - VT) / k))` with threshold `VT` and slope `k`,
as in the steady-state functions of Kügler, Erhardt and Bulelzai (2018, p. 4). -/
def gate (VT k V : ℝ) : ℝ :=
  1 / (1 + Real.exp ((V - VT) / k))

/-- The current balance `h(V, f, x) = -G_Ca d_inf(V) f (V - E_Ca) - G_K x (V - E_K)`, with `d_inf =
gate V_Td k_d`, so that `C_m dV/dt = h` (Kügler, Erhardt and Bulelzai 2018, Eq. (1)). -/
def current (P : Parameters) (s : State) : ℝ :=
  -P.GCa * gate P.VTd P.kd (s 0) * s 1 * (s 0 - P.ECa) -
    P.GK * s 2 * (s 0 - P.EK)

/-- The slow inactivation rate `g₁(V, f, x) = (f_inf(V) - f) / τ_f`, with `f_inf = gate V_Tf k_f`
(Kügler, Erhardt and Bulelzai 2018, Eq. (1)). -/
def slowF (P : Parameters) (s : State) : ℝ :=
  (gate P.VTf P.kf (s 0) - s 1) / P.τf

/-- The slow activation rate `g₂(V, f, x) = (x_inf(V) - x) / τ_x`, with `x_inf = gate V_Tx k_x`
(Kügler, Erhardt and Bulelzai 2018, Eq. (1)). -/
def slowX (P : Parameters) (s : State) : ℝ :=
  (gate P.VTx P.kx (s 0) - s 2) / P.τx

/-- The full vector field `(h / C_m, g₁, g₂)` of the model in physical time `t` (Kügler, Erhardt and
Bulelzai 2018, Eq. (1)). -/
def fullField (P : Parameters) (s : State) : State :=
  ![current P s / P.Cm, slowF P s, slowX P s]

/-- The vector field `(h, ε g₁, ε g₂)` of the model in fast time `τ = t / C_m`, where `ε` stands for
the capacitance `C_m`; at `ε = 0` it is the layer problem (Kügler, Erhardt and Bulelzai 2018, Eq.
(3)). -/
def fastField (P : Parameters) (ε : ℝ) (s : State) : State :=
  ![current P s, ε * slowF P s, ε * slowX P s]

/-- The singular layer problem `(h, 0, 0)`: `dV/dτ = h(V, f, x)` with both gates frozen (`df/dτ =
dx/dτ = 0`) (Kügler, Erhardt and Bulelzai 2018, Eq. (3)). -/
def layerField (P : Parameters) (s : State) : State :=
  fastField P 0 s

/-- The equilibrium set of the layer problem. -/
def criticalManifold (P : Parameters) : Set State :=
  {s | current P s = 0}

/-- The graph `f = φ(V, x) = -G_K x (V - E_K) / (G_Ca d_inf(V) (V - E_Ca))` of the critical
manifold, valid when `G_Ca > 0` and `V ≠ E_Ca` (Kügler, Erhardt and Bulelzai 2018, Eq. (11)). -/
def criticalGraph (P : Parameters) (q : Chart) : ℝ :=
  -(P.GK * q 1 * (q 0 - P.EK)) /
    (P.GCa * gate P.VTd P.kd (q 0) * (q 0 - P.ECa))

/-- Substitution of the critical-manifold graph into the three-variable state. -/
def graphPoint (P : Parameters) (q : Chart) : State :=
  ![q 0, criticalGraph P q, q 1]

/-- The partial derivative `h_V`, holding both gates fixed. -/
def hV (P : Parameters) (s : State) : ℝ :=
  deriv (fun V => current P ![V, s 1, s 2]) (s 0)

/-- The second partial derivative `h_VV`, holding both gates fixed. -/
def hVV (P : Parameters) (s : State) : ℝ :=
  deriv (fun V => hV P ![V, s 1, s 2]) (s 0)

/-- The partial derivative `h_f`, holding voltage and activation fixed. -/
def hF (P : Parameters) (s : State) : ℝ :=
  deriv (fun f => current P ![s 0, f, s 2]) (s 1)

/-- The partial derivative `h_x`, holding voltage and inactivation fixed. -/
def hX (P : Parameters) (s : State) : ℝ :=
  deriv (fun x => current P ![s 0, s 1, x]) (s 2)

/-- The attracting part `{s ∈ C_0 | h_V(s) < 0}` of the critical manifold, the union of the sheets
`S_a^+` and `S_a^-` (Kügler, Erhardt and Bulelzai 2018, p. 5). -/
def attractingPart (P : Parameters) : Set State :=
  {s | s ∈ criticalManifold P ∧ hV P s < 0}

/-- The repelling part `S_r = {s ∈ C_0 | h_V(s) > 0}` of the critical manifold (Kügler, Erhardt and
Bulelzai 2018, p. 5). -/
def repellingPart (P : Parameters) : Set State :=
  {s | s ∈ criticalManifold P ∧ 0 < hV P s}

/-- The fold set `F = {s ∈ C_0 | h_V(s) = 0, h_VV(s) ≠ 0}`: points of the critical manifold where
`h_V` vanishes, with nonzero second voltage derivative (Kügler, Erhardt and Bulelzai 2018, Eq. (7)).
-/
def foldSet (P : Parameters) : Set State :=
  {s | s ∈ criticalManifold P ∧ hV P s = 0 ∧ hVV P s ≠ 0}

/-- The numerator `h_f g₁ + h_x g₂`, evaluated on the graph. -/
def numerator (P : Parameters) (q : Chart) : ℝ :=
  let s := graphPoint P q
  hF P s * slowF P s + hX P s * slowX P s

/-- The desingularized chart field `(h_f g₁ + h_x g₂, -h_V g₂)` evaluated on the graph `f = φ(V,
x)`, defined at fold points too (Kügler, Erhardt and Bulelzai 2018, Eqs. (9) and (14)). -/
def desingularizedField (P : Parameters) (q : Chart) : Chart :=
  ![numerator P q, -hV P (graphPoint P q) * slowX P (graphPoint P q)]

/-- The Jacobian of the chart field, extended from real to complex coefficients.
Differentiation includes the dependence of `criticalGraph` on both chart coordinates. -/
def chartJacobian (P : Parameters) (q : Chart) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => ((fderiv ℝ (desingularizedField P) q (Pi.single j 1)) i : ℂ)

/-- Both eigenvalues, counted with algebraic multiplicity, of a two-dimensional Jacobian. -/
def IsEigenvaluePair (J : Matrix (Fin 2) (Fin 2) ℂ) (l₁ l₂ : ℂ) : Prop :=
  J.charpoly = (Polynomial.X - Polynomial.C l₁) * (Polynomial.X - Polynomial.C l₂)

/-- Ordinary singularities in the graph chart: chart points `(V, x)` with `V ≠ E_Ca` at which `h`,
`g₁` and `g₂` all vanish at `(V, φ(V, x), x)`, i.e. equilibria of the full model (Kügler, Erhardt
and Bulelzai 2018, p. 7). -/
def IsOrdinary (P : Parameters) (q : Chart) : Prop :=
  q 0 ≠ P.ECa ∧ current P (graphPoint P q) = 0 ∧
    slowF P (graphPoint P q) = 0 ∧ slowX P (graphPoint P q) = 0

/-- Folded singularities in the graph chart: chart points `(V, x)` with `V ≠ E_Ca` whose lift `(V,
φ(V, x), x)` lies in the fold set and satisfies `h_f g₁ + h_x g₂ = 0` (Kügler, Erhardt and Bulelzai
2018, Eq. (10)). -/
def IsFolded (P : Parameters) (q : Chart) : Prop :=
  q 0 ≠ P.ECa ∧ graphPoint P q ∈ foldSet P ∧ numerator P q = 0

/-- A folded node has two real eigenvalues with positive product. -/
def IsFoldedNode (P : Parameters) (q : Chart) : Prop :=
  IsFolded P q ∧ ∃ l₁ l₂ : ℝ,
    IsEigenvaluePair (chartJacobian P q) l₁ l₂ ∧ 0 < l₁ * l₂

/-- A folded saddle has two real eigenvalues with negative product. -/
def IsFoldedSaddle (P : Parameters) (q : Chart) : Prop :=
  IsFolded P q ∧ ∃ l₁ l₂ : ℝ,
    IsEigenvaluePair (chartJacobian P q) l₁ l₂ ∧ l₁ * l₂ < 0

/-- A folded focus has nonreal complex-conjugate eigenvalues. -/
def IsFoldedFocus (P : Parameters) (q : Chart) : Prop :=
  IsFolded P q ∧ ∃ z : ℂ,
    IsEigenvaluePair (chartJacobian P q) z (star z) ∧ z.im ≠ 0

section Helpers

open scoped ContDiff

private def calcium (P : Parameters) (V : ℝ) : ℝ :=
  P.GCa * gate P.VTd P.kd V * (V - P.ECa)

private def potassium (P : Parameters) (V : ℝ) : ℝ :=
  P.GK * (V - P.EK)

private lemma gate_pos (VT k V : ℝ) : 0 < gate VT k V := by
  exact one_div_pos.mpr (by linarith [Real.exp_pos ((V - VT) / k)])

private lemma gate_smooth (VT k : ℝ) (hk : k ≠ 0) : ContDiff ℝ ∞ (gate VT k) := by
  unfold gate
  apply ContDiff.div contDiff_const
    (contDiff_const.add ((contDiff_id.sub contDiff_const).div contDiff_const
      (fun _ => hk)).exp)
  intro V
  change 1 + Real.exp ((V - VT) / k) ≠ 0
  exact ne_of_gt (by linarith [Real.exp_pos ((V - VT) / k)])

private lemma calcium_smooth (P : Parameters) (hkd : P.kd ≠ 0) : ContDiff ℝ ∞ (calcium P) := by
  exact (contDiff_const.mul (gate_smooth P.VTd P.kd hkd)).mul
    (contDiff_id.sub contDiff_const)

private lemma calcium_ne (P : Parameters) (hGCa : 0 < P.GCa) (V : ℝ)
    (hV : V ≠ P.ECa) : calcium P V ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero hGCa.ne' (gate_pos _ _ _).ne') (sub_ne_zero.mpr hV)

private lemma current_eq (P : Parameters) (s : State) :
    current P s = -calcium P (s 0) * s 1 - potassium P (s 0) * s 2 := by
  dsimp [current, calcium, potassium]
  ring

private lemma graph_eq (P : Parameters) (q : Chart) :
    criticalGraph P q = -(potassium P (q 0) * q 1) / calcium P (q 0) := by
  dsimp [criticalGraph, calcium, potassium]
  congr 1
  ring

private lemma graph_smooth (P : Parameters) (hkd : P.kd ≠ 0) (q : Chart) (hGCa : 0 < P.GCa)
    (hq : q 0 ≠ P.ECa) : ContDiffAt ℝ ∞ (criticalGraph P) q := by
  have he : criticalGraph P = fun r => -(potassium P (r 0) * r 1) / calcium P (r 0) :=
    funext (graph_eq P)
  rw [he]
  apply ContDiffAt.div
  · unfold potassium
    fun_prop
  · exact (calcium_smooth P hkd).contDiffAt.comp q
      (by fun_prop : ContDiffAt ℝ ∞ (fun r : Chart => r 0) q)
  · exact calcium_ne P hGCa _ hq

private lemma partials (P : Parameters) (hkd : P.kd ≠ 0) (s : State) :
    hV P s = -deriv (calcium P) (s 0) * s 1 - P.GK * s 2 ∧
    hF P s = -calcium P (s 0) ∧ hX P s = -potassium P (s 0) := by
  have hc := ((calcium_smooth P hkd).differentiable (by simp) (s 0)).hasDerivAt
  have hk : HasDerivAt (potassium P) P.GK (s 0) := by
    change HasDerivAt (fun V : ℝ => P.GK * (V - P.EK)) P.GK (s 0)
    convert! ((hasDerivAt_id (s 0)).sub_const P.EK).const_mul P.GK using 1
    simp
  constructor
  · unfold hV
    simp_rw [current_eq]
    convert! ((hc.neg.mul_const (s 1)).sub (hk.mul_const (s 2))).deriv using 1
  constructor
  · unfold hF
    simp_rw [current_eq]
    simp
  · unfold hX
    simp_rw [current_eq]
    simp

private lemma graph_current (P : Parameters) (hGCa : 0 < P.GCa) (q : Chart)
    (hq : q 0 ≠ P.ECa) : current P (graphPoint P q) = 0 := by
  rw [current_eq]
  simp only [graphPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, graph_eq]
  field_simp [calcium_ne P hGCa _ hq]
  ring

private lemma graph_derivative (P : Parameters) (hkd : P.kd ≠ 0) (hGCa : 0 < P.GCa)
    (q : ℝ → Chart) (v : Chart) (t d : ℝ) (hne : q t 0 ≠ P.ECa)
    (hq : HasDerivAt q v t) (hd : HasDerivAt (fun u => criticalGraph P (q u)) d t) :
    hV P (graphPoint P (q t)) * v 0 + hF P (graphPoint P (q t)) * d +
      hX P (graphPoint P (q t)) * v 1 = 0 := by
  have hv := (hasDerivAt_pi.mp hq) 0
  have hx := (hasDerivAt_pi.mp hq) 1
  have hc := (((calcium_smooth P hkd).differentiable (by simp) (q t 0)).hasDerivAt).comp t hv
  have hk := ((hv.sub_const P.EK).const_mul P.GK)
  have hh := (hc.neg.mul hd).sub (hk.mul hx)
  have he : (fun u => current P (graphPoint P (q u))) =ᶠ[nhds t] (fun _ => 0) := by
    have hn := hv.continuousAt.eventually_ne hne
    filter_upwards [hn] with u hu
    exact graph_current P hGCa (q u) hu
  have hzero := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq he
  have hh' : HasDerivAt (fun u => current P (graphPoint P (q u)))
      ((-deriv (calcium P) (q t 0) * v 0 * criticalGraph P (q t) +
        -calcium P (q t 0) * d) - (P.GK * v 0 * q t 1 + potassium P (q t 0) * v 1)) t := by
    convert! hh using 1
    · ext u
      simp [current_eq, graphPoint, potassium]
    · simp [potassium]
  have hd0 := hh'.unique hzero
  rw [(partials P hkd _).1, (partials P hkd _).2.1, (partials P hkd _).2.2]
  simp only [graphPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  nlinarith [hd0]

private lemma field_smooth (P : Parameters) (hτf : 0 < P.τf) (hτx : 0 < P.τx)
    (hkd : P.kd ≠ 0) (hkf : P.kf ≠ 0) (hkx : P.kx ≠ 0)
    (q : Chart) (hGCa : 0 < P.GCa) (hq : q 0 ≠ P.ECa) :
    DifferentiableAt ℝ (desingularizedField P) q := by
  have hg := graph_smooth P hkd q hGCa hq
  have hcal := calcium_smooth P hkd
  have hc : ContDiff ℝ ∞ (deriv (calcium P)) :=
    (calcium_smooth P hkd).deriv' (n := ∞)
  have hgf := (gate_smooth P.VTf P.kf hkf).contDiffAt.comp q
    (by fun_prop : ContDiffAt ℝ ∞ (fun r : Chart => r 0) q)
  have hgx := (gate_smooth P.VTx P.kx hkx).contDiffAt.comp q
    (by fun_prop : ContDiffAt ℝ ∞ (fun r : Chart => r 0) q)
  have hsf : ContDiffAt ℝ ∞ (fun r : Chart =>
      (gate P.VTf P.kf (r 0) - criticalGraph P r) / P.τf) q :=
    (hgf.sub hg).div contDiffAt_const hτf.ne'
  have hsx : ContDiffAt ℝ ∞ (fun r : Chart =>
      (gate P.VTx P.kx (r 0) - r 1) / P.τx) q :=
    (hgx.sub (by fun_prop : ContDiffAt ℝ ∞ (fun r : Chart => r 1) q)).div contDiffAt_const hτx.ne'
  have hs : ContDiffAt ℝ ∞ (desingularizedField P) q := by
    apply contDiffAt_pi.mpr
    intro i
    simp only [desingularizedField, numerator]
    simp_rw [(partials P hkd _).1, (partials P hkd _).2.1, (partials P hkd _).2.2]
    simp only [slowF, slowX, graphPoint, potassium]
    fin_cases i
    · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul,
        Matrix.cons_val, neg_sub, sub_neg_eq_add, Fin.zero_eta]
      fun_prop
    · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul,
        Matrix.cons_val, neg_sub, sub_neg_eq_add, Fin.mk_one, Matrix.cons_val_fin_one]
      fun_prop
  exact hs.differentiableAt (by simp)

private lemma pair_product (J : Matrix (Fin 2) (Fin 2) ℂ) (a b c d : ℝ)
    (hab : IsEigenvaluePair J a b) (hcd : IsEigenvaluePair J c d) : a * b = c * d := by
  have h := congrArg (fun p : Polynomial ℂ => p.eval 0) (hab.symm.trans hcd)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, zero_sub, neg_mul_neg] at h
  exact_mod_cast h

private lemma pair_nonreal (J : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℝ) (z : ℂ)
    (hab : IsEigenvaluePair J a b) (hz : IsEigenvaluePair J z (star z)) : z.im = 0 := by
  have h := congrArg (fun p : Polynomial ℂ => p.eval z) (hab.symm.trans hz)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul] at h
  rcases mul_eq_zero.mp h with h | h
  · have he := congrArg Complex.im (sub_eq_zero.mp h)
    simpa using he
  · have he := congrArg Complex.im (sub_eq_zero.mp h)
    simpa using he

end Helpers

/-- The `(1, 2)` fast–slow analysis of the three-variable cardiac action-potential model:
the layer equilibria and graph chart, attracting and repelling parts, nondegenerate folds,
the differentiated reduced equations, the desingularized field, ordinary and folded
singularities, and the folded node, saddle and focus definitions.

The model family requires `C_m, τ_f, τ_x > 0` and `k_d, k_f, k_x ≠ 0`. The graph analysis
additionally requires `G_Ca > 0` and uses only `V ≠ E_Ca`; no sign restriction on `G_K`
or gate-range restriction is imposed. Partial derivatives hold the other original state
coordinates fixed, whereas the Jacobian differentiates the substituted chart field.
Eigenvalue pairs are specified by the full characteristic polynomial, so multiplicities
are retained. The focus eigenvalues must be nonreal, making the three classes disjoint.
Degenerate equilibria are not exhaustively classified. The reduced equations are stated
for differentiable chart curves, with the gate derivatives in physical time.

Source: P. Kügler, A. H. Erhardt and M. A. K. Bulelzai, "Early afterdepolarizations in
cardiac action potentials as mixed mode oscillations due to a folded node singularity",
PLOS ONE 13(12) (2018), e0209498, https://doi.org/10.1371/journal.pone.0209498;
Eq. (1), steady-state functions, Eqs. (3)–(11), pp. 3–8. -/
public theorem folded_singularities (P : Parameters)
    (hCm : 0 < P.Cm) (hτf : 0 < P.τf) (hτx : 0 < P.τx)
    (hkd : P.kd ≠ 0) (hkf : P.kf ≠ 0) (hkx : P.kx ≠ 0) (hGCa : 0 < P.GCa) :
    (∀ s : State, P.Cm • fullField P s = fastField P P.Cm s) ∧
    (∀ s : State,
      Filter.Tendsto (fun ε : ℝ => fastField P ε s) (nhds 0) (nhds (layerField P s))) ∧
    (∀ s : State, layerField P s = ![current P s, 0, 0] ∧
      (layerField P s = 0 ↔ s ∈ criticalManifold P)) ∧
    (∀ (V f x : ℝ), V ≠ P.ECa →
      (current P ![V, f, x] = 0 ↔ f = criticalGraph P ![V, x])) ∧
    (∀ s : State,
      (s ∈ attractingPart P ↔ current P s = 0 ∧ hV P s < 0) ∧
      (s ∈ repellingPart P ↔ current P s = 0 ∧ 0 < hV P s) ∧
      (s ∈ foldSet P ↔ current P s = 0 ∧ hV P s = 0 ∧ hVV P s ≠ 0)) ∧
    (∀ (q : ℝ → Chart) (v : Chart) (t : ℝ),
      q t 0 ≠ P.ECa → HasDerivAt q v t →
      ((HasDerivAt (fun u => criticalGraph P (q u)) (slowF P (graphPoint P (q t))) t ∧
          v 1 = slowX P (graphPoint P (q t))) ↔
        (-hV P (graphPoint P (q t)) * v 0 = numerator P (q t) ∧
          v 1 = slowX P (graphPoint P (q t))))) ∧
    (∀ q : Chart, q 0 ≠ P.ECa →
      DifferentiableAt ℝ (desingularizedField P) q ∧
      desingularizedField P q =
        ![hF P (graphPoint P q) * slowF P (graphPoint P q) +
            hX P (graphPoint P q) * slowX P (graphPoint P q),
          -hV P (graphPoint P q) * slowX P (graphPoint P q)]) ∧
    (∀ q : Chart, q 0 ≠ P.ECa →
      (IsOrdinary P q ↔ current P (graphPoint P q) = 0 ∧
        slowF P (graphPoint P q) = 0 ∧ slowX P (graphPoint P q) = 0) ∧
      (IsOrdinary P q ↔ fullField P (graphPoint P q) = 0) ∧
      (IsOrdinary P q → desingularizedField P q = 0) ∧
      (IsFolded P q ↔ graphPoint P q ∈ foldSet P ∧ numerator P q = 0) ∧
      (IsFolded P q → desingularizedField P q = 0)) ∧
    (∀ q : Chart,
      (IsFoldedNode P q ↔ IsFolded P q ∧ ∃ l₁ l₂ : ℝ,
        IsEigenvaluePair (chartJacobian P q) l₁ l₂ ∧ 0 < l₁ * l₂) ∧
      (IsFoldedSaddle P q ↔ IsFolded P q ∧ ∃ l₁ l₂ : ℝ,
        IsEigenvaluePair (chartJacobian P q) l₁ l₂ ∧ l₁ * l₂ < 0) ∧
      (IsFoldedFocus P q ↔ IsFolded P q ∧ ∃ z : ℂ,
        IsEigenvaluePair (chartJacobian P q) z (star z) ∧ z.im ≠ 0) ∧
      ¬ (IsFoldedNode P q ∧ IsFoldedSaddle P q) ∧
      ¬ (IsFoldedNode P q ∧ IsFoldedFocus P q) ∧
      ¬ (IsFoldedSaddle P q ∧ IsFoldedFocus P q))
    := by
  have hcm : P.Cm ≠ 0 := hCm.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    ext i
    fin_cases i
    · simpa [fullField, fastField] using mul_div_cancel₀ (current P s) hcm
    · simp [fullField, fastField]
    · simp [fullField, fastField]
  · intro s
    have hc : Continuous (fun ε : ℝ => fastField P ε s) := by
      apply continuous_pi
      intro i
      fin_cases i <;> dsimp [fastField] <;> fun_prop
    exact hc.continuousAt.tendsto
  · intro s
    constructor
    · simp [layerField, fastField]
    · simp only [layerField, fastField, zero_mul, criticalManifold, Set.mem_ofPred_eq]
      constructor
      · intro h
        have := congrFun h 0
        simpa using this
      · intro h
        ext i
        fin_cases i <;> simp [h]
  · intro V f x hV
    have hn := calcium_ne P hGCa V hV
    rw [current_eq, graph_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [eq_div_iff hn]
    constructor <;> intro h <;> nlinarith
  · intro s
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  · intro q v t hne hq
    have hg := ((graph_smooth P hkd (q t) hGCa hne).differentiableAt (by simp)).hasFDerivAt
    have hd := hg.comp_hasDerivAt t hq
    let d := fderiv ℝ (criticalGraph P) (q t) v
    have hconstraint := graph_derivative P hkd hGCa q v t d hne hq hd
    have hn : hF P (graphPoint P (q t)) ≠ 0 := by
      rw [(partials P hkd _).2.1]
      exact neg_ne_zero.mpr (calcium_ne P hGCa _ hne)
    constructor
    · rintro ⟨hf, hx⟩
      have he : d = slowF P (graphPoint P (q t)) := hd.unique hf
      refine ⟨?_, hx⟩
      dsimp [numerator]
      rw [he, hx] at hconstraint
      linarith
    · rintro ⟨hf, hx⟩
      have he : d = slowF P (graphPoint P (q t)) := by
        dsimp [numerator] at hf
        rw [hx] at hconstraint
        have hm : hF P (graphPoint P (q t)) * (d - slowF P (graphPoint P (q t))) = 0 := by
          nlinarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hn)
      exact ⟨he ▸ hd, hx⟩
  · intro q hq
    exact ⟨field_smooth P hτf hτx hkd hkf hkx q hGCa hq, rfl⟩
  · intro q hq
    have ho : IsOrdinary P q ↔ current P (graphPoint P q) = 0 ∧
        slowF P (graphPoint P q) = 0 ∧ slowX P (graphPoint P q) = 0 := by
      simp [IsOrdinary, hq]
    refine ⟨ho, ?_, ?_, ?_, ?_⟩
    · rw [ho]
      constructor
      · rintro ⟨hh, hf, hx⟩
        ext i
        fin_cases i <;> simp [fullField, hh, hf, hx]
      · intro h
        have hh := congrFun h 0
        have hf := congrFun h 1
        have hx := congrFun h 2
        exact ⟨(div_eq_zero_iff.mp (by simpa [fullField] using hh)).resolve_right hcm,
          by simpa [fullField] using hf, by simpa [fullField] using hx⟩
    · intro h
      obtain ⟨_, hf, hx⟩ := ho.mp h
      ext i
      fin_cases i <;> simp [desingularizedField, numerator, hf, hx]
    · simp [IsFolded, hq]
    · rintro ⟨_, ⟨_, hv, _⟩, hn⟩
      ext i
      fin_cases i <;> simp [desingularizedField, hn, hv]
  · intro q
    refine ⟨Iff.rfl, Iff.rfl, Iff.rfl, ?_, ?_, ?_⟩
    · rintro ⟨⟨_, a, b, hab, hp⟩, ⟨_, c, d, hcd, hn⟩⟩
      have he := pair_product _ a b c d hab hcd
      linarith
    · rintro ⟨⟨_, a, b, hab, _⟩, ⟨_, z, hz, hn⟩⟩
      exact hn (pair_nonreal _ a b z hab hz)
    · rintro ⟨⟨_, a, b, hab, _⟩, ⟨_, z, hz, hn⟩⟩
      exact hn (pair_nonreal _ a b z hab hz)


end WantedExt.Biology.FoldedSingularitiesWanted
