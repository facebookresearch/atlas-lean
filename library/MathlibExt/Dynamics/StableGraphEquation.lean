/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import MathlibExt.Analysis.ODE.LinearFlow
public import MathlibExt.Dynamics.StableUnstableManifolds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Half-line integral equation for a stable graph

The stable projection prescribes only one component of the initial state. The other is the
negative of the integral over the entire future. The spectral split uses the real parts of
the eigenvalues of the generator, not their distances from zero.
-/

open MeasureTheory Set
open MathlibExt.Analysis.ODE.LinearFlow
open MathlibExt.Dynamics.StableUnstableManifoldsWanted.Dynamics.StableUnstableManifoldsProblem

namespace StableGraphEquation

variable {n m : ℕ}

/-- Regard a real Euclidean vector as a complex vector by including each coordinate in $ℂ$. -/
@[expose] public def embed (x : E n) : Fin n → ℂ := fun i ↦ x i

/-- The sum of the maximal generalized eigenspaces of $A$ for the scalars whose real parts
satisfy `test`. This uses `Module.End.maxGenEigenspace`, with the empty sum equal to zero. -/
@[expose] public noncomputable def side (A : Module.End ℂ (Fin n → ℂ)) (test : ℝ → Prop) :
    Submodule ℂ (Fin n → ℂ) :=
  ⨆ μ : {μ : ℂ // test μ.re}, A.maxGenEigenspace μ.val

/-- Data for the stable graph equation in $ℝ^n$, indexed by a nonempty set $D ⊆ ℝ^m$ with
$n,m \ge 1$. For each parameter, the real generator $B$ has no eigenvalue on the imaginary
axis. Its stable projection $S$ fixes the real subspace for negative real parts and has kernel
the real subspace for positive real parts. Both subspaces use the generalized eigenspaces of
the complex extension. The datum $b$ belongs to the image of $S$.

The remainder $G$ is continuous on the product of the nonnegative half-line and the closed
ball of radius $δ > 0$ about zero, and vanishes at the zero vector for all nonnegative times.
No continuity in the parameter is required.

Source: [Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems* (author's
preliminary version, §9.1, (9.2), p. 253; §9.2, (9.11)–(9.15), pp. 256–257, and proof of
Theorem 9.3, p. 258; §12.3, (12.13)–(12.15) and proof of Theorem 12.8, pp. 319–320;
§9.2, (9.28)–(9.29), p. 260)][teschl2012ode] (not read; unverified). -/
public structure Family (n m : ℕ) where
  /-- Positive state dimension. -/
  nPos : 1 ≤ n
  /-- Positive parameter dimension. -/
  mPos : 1 ≤ m
  /-- Parameter set. -/
  D : Set (E m)
  /-- There is at least one parameter. -/
  nonempty : D.Nonempty
  /-- Radius of the state ball. -/
  δ : ℝ
  /-- The ball has positive radius. -/
  radius : 0 < δ
  /-- The real generator at each parameter. -/
  B : D → E n →L[ℝ] E n
  /-- Every complex eigenvalue has nonzero real part. -/
  hyp : ∀ p, ∀ μ ∈ complexEigenvalues (B p), μ.re ≠ 0
  /-- The complex-linear extension of the generator. -/
  A : D → Module.End ℂ (Fin n → ℂ)
  /-- The extension agrees with the real generator on all real vectors. -/
  extension : ∀ p x, A p (embed x) = embed (B p x)
  /-- Projection onto the stable subspace along the unstable subspace. -/
  S : D → E n →L[ℝ] E n
  /-- The projection is idempotent. -/
  proj : ∀ p x, S p (S p x) = S p x
  /-- The fixed vectors are exactly the real vectors in the negative spectral sum. -/
  stable : ∀ p x, S p x = x ↔ embed x ∈ side (A p) (fun a ↦ a < 0)
  /-- The kernel consists of the real vectors in the positive spectral sum. -/
  unstable : ∀ p x, S p x = 0 ↔ embed x ∈ side (A p) (fun a ↦ 0 < a)
  /-- Prescribed stable component of the initial state. -/
  b : D → E n
  /-- For an idempotent, being fixed is equivalent to membership in the image. -/
  prescribed : ∀ p, S p (b p) = b p
  /-- Remainder, extended arbitrarily outside the time and state domain. -/
  G : D → ℝ → E n → E n
  /-- Joint continuity in time and state on the given domain. -/
  cont : ∀ p, ContinuousOn (fun y : ℝ × E n ↦ G p y.1 y.2) (Ici 0 ×ˢ Metric.closedBall 0 δ)
  /-- The remainder vanishes at the origin. -/
  zero : ∀ p, ∀ t ≥ 0, G p t 0 = 0

variable (d : Family n m) (p : d.D) (z : ℝ → E n)

/-- The past integrand $e^{(t-s)B_p}S_p G_p(s,z(s))$ for $0 \le s \le t$, with $z(s)$ in
the closed state ball. `linearFlow` applies the exponential of the scaled generator.

Source: [Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems* (author's
preliminary version, §9.2, (9.11)–(9.15), pp. 256–257; §12.3, (12.13)–(12.15) and proof of
Theorem 12.8, pp. 319–320)][teschl2012ode] (not read; unverified). -/
@[expose] public noncomputable def past (t s : ℝ) : E n :=
  linearFlow (d.B p) (t - s) (d.S p (d.G p s (z s)))

/-- The future integrand $e^{(t-s)B_p}(I-S_p)G_p(s,z(s))$ for $0 \le t \le s$, with $z(s)$
in the closed state ball. The time argument of `linearFlow` is nonpositive here.

Source: [Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems* (author's
preliminary version, §9.2, (9.11)–(9.15), pp. 256–257; §12.3, (12.13)–(12.15) and proof of
Theorem 12.8, pp. 319–320)][teschl2012ode] (not read; unverified). -/
@[expose] public noncomputable def future (t s : ℝ) : E n :=
  linearFlow (d.B p) (t - s) (d.G p s (z s) - d.S p (d.G p s (z s)))

/-- At $t \ge 0$ the graph map is $e^{tB_p}b_p$ plus the integral of `past` from zero to $t$
minus the integral of `future` over $[t,\infty)$. Both are Lebesgue integrals. The domain and
convergence conditions are imposed by `solution`.

Source: [Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems* (author's
preliminary version, §9.2, (9.11)–(9.15), pp. 256–257; §12.3, (12.13)–(12.15) and proof of
Theorem 12.8, pp. 319–320)][teschl2012ode] (not read; unverified). -/
@[expose] public noncomputable def graphMap (t : ℝ) : E n :=
  linearFlow (d.B p) t (d.b p) + (∫ s in (0 : ℝ)..t, past d p z t s) -
    ∫ s in Ici t, future d p z t s

/-- Fix a `Family` and a parameter $p ∈ D$. The generator $B_p$ has no eigenvalues on the
imaginary axis, and $S_p$ projects onto its negative-real-part spectral subspace along the
positive-real-part subspace. The datum $b_p$ lies in the image of $S_p$.

A solution is a continuous curve on $[0,\infty)$ in the closed ball of radius $δ > 0$ about
zero. For every $t \ge 0$ it satisfies

$$z(t)=e^{tB_p}b_p+\int_0^t e^{(t-s)B_p} S_p G_p(s,z(s))\,ds
-\int_t^\infty e^{(t-s)B_p}(I-S_p)G_p(s,z(s))\,ds.$$

The past integrand must be interval integrable and the future integrand absolutely integrable
on the whole tail (`IntegrableOn`). Values of the curve at negative times are unrestricted.

Source: [Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems* (author's
preliminary version, §9.1, (9.2), p. 253; §9.2, (9.11)–(9.15), pp. 256–257, and definition of
the graph function in the proof of Theorem 9.3, p. 258; §12.3, (12.13)–(12.15) and proof of
Theorem 12.8, pp. 319–320; §9.2, (9.28)–(9.29), p. 260)][teschl2012ode] (not read; unverified). -/
@[expose] public def solution : Prop :=
  ContinuousOn z (Ici 0) ∧ MapsTo z (Ici 0) (Metric.closedBall 0 d.δ) ∧
  ∀ t ≥ 0, IntervalIntegrable (past d p z t) volume 0 t ∧
    IntegrableOn (future d p z t) (Ici t) ∧ z t = graphMap d p z t

/-- The graph correction at parameter $p$ is the complementary component $(I-S_p)z(0)$.

Source: [Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems* (author's
preliminary version, §9.2, definition of the graph function in the proof of Theorem 9.3,
p. 258; (9.28)–(9.29), p. 260)][teschl2012ode] (not read; unverified). -/
@[expose] public noncomputable def correction : E n := z 0 - d.S p (z 0)

private theorem invariant (A : Module.End ℂ (Fin n → ℂ)) (test : ℝ → Prop) (x : Fin n → ℂ)
    (hx : x ∈ side A test) : A x ∈ side A test := by
  have h : side A test ≤ (side A test).comap A := by
    refine iSup_le fun μ y hy ↦ ?_
    apply Submodule.mem_comap.mpr
    exact Submodule.mem_iSup_of_mem μ
      (Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl A) μ.val hy)
  exact h hx

/-- For a solution of the half-line equation, $S_p$ commutes with the generator $B_p$, and
at every nonnegative time the tail is absolutely integrable and the graph map returns $z(t)$.
The stable component of $z(0)$ is $b_p$. Its correction is the negative integral of `future`
at $t=0$ over $[0,\infty)$, belongs to the kernel of $S_p$, and adds to $b_p$ to give $z(0)$.

These consequences use `Module.End.mapsTo_maxGenEigenspace_of_comm`, `Commute.exp_right`,
`ContinuousLinearMap.integral_comp_comm`, `linearFlow_zero` and `intervalIntegral.integral_same`.

Source: [Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems* (author's
preliminary version, §9.2, (9.11)–(9.15), pp. 256–257, and definition of the graph function in
the proof of Theorem 9.3, p. 258; §12.3, (12.13)–(12.15) and proof of Theorem 12.8,
pp. 319–320; §9.2, (9.28)–(9.29), p. 260)][teschl2012ode] (not read; unverified). -/
public theorem rules (h : solution d p z) :
    Commute (d.S p) (d.B p) ∧
    (∀ t ≥ 0, IntegrableOn (future d p z t) (Ici t) ∧ z t = graphMap d p z t) ∧
    d.S p (z 0) = d.b p ∧ correction d p z = -(∫ s in Ici 0, future d p z 0 s) ∧
    d.S p (correction d p z) = 0 ∧ z 0 = d.b p + correction d p z := by
  have comm : Commute (d.S p) (d.B p) := by
    change d.S p * d.B p = d.B p * d.S p
    apply ContinuousLinearMap.ext
    intro y
    have left : d.S p (d.B p (d.S p y)) = d.B p (d.S p y) := by
      rw [d.stable, ← d.extension]
      exact invariant _ _ _ ((d.stable p _).mp (d.proj p y))
    have right : d.S p (d.B p (y - d.S p y)) = 0 := by
      rw [d.unstable, ← d.extension]
      exact invariant _ _ _ ((d.unstable p _).mp (by rw [map_sub, d.proj, sub_self]))
    rw [map_sub, map_sub, left] at right
    exact sub_eq_zero.mp right
  obtain ⟨_, hint, hzero⟩ := h.2.2 0 le_rfl
  have vanish : d.S p (∫ s in Ici 0, future d p z 0 s) = 0 := by
    rw [← (d.S p).integral_comp_comm hint]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro s _
    have scaled : Commute (d.S p) (((0 : ℝ) - s) • d.B p) := by
      change d.S p * _ = _ * d.S p
      apply ContinuousLinearMap.ext
      intro w
      have hw : d.S p (d.B p w) = d.B p (d.S p w) := DFunLike.congr_fun comm.eq w
      change d.S p (((0 : ℝ) - s) • d.B p w) = ((0 : ℝ) - s) • d.B p (d.S p w)
      rw [map_smul, hw]
    unfold future linearFlow
    rw [← mul_apply_eq_comp, scaled.exp_right.eq, mul_apply_eq_comp, map_sub, d.proj,
      sub_self, map_zero]
  rw [graphMap, linearFlow_zero, intervalIntegral.integral_same, add_zero] at hzero
  have fixed : d.S p (z 0) = d.b p := by rw [hzero, map_sub, d.prescribed, vanish, sub_zero]
  refine ⟨comm, fun t ht ↦ (h.2.2 t ht).2, fixed, ?_, ?_, ?_⟩
  · rw [correction, fixed, hzero, sub_eq_add_neg (d.b p), add_sub_cancel_left]
  · rw [correction, map_sub, d.proj, sub_self]
  · rw [correction, fixed, add_comm, sub_add_cancel]

end StableGraphEquation
