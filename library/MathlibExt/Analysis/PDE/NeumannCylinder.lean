/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import MathlibExt.Analysis.PDE.PoissonDirichlet

/-!
# Weak derivatives on space-time cylinders with homogeneous Neumann data

Function-level encodings of the regularity used for parabolic systems with homogeneous Neumann
boundary conditions on a cylinder `Q = Ω × (0, T)` over a domain `Ω ⊆ ℝⁿ`
(`ℝⁿ = EuclideanSpace ℝ (Fin n)`, in applications `n = 3`). Every condition is an integrability
condition or an integration-by-parts identity against test functions. Test functions on `ℝⁿ`,
weak partial derivatives on `Ω` and `H¹(Ω)` are those of `MathlibExt.Analysis.PDE.PoissonDirichlet`
(`IsTestFunctionOn`, `IsWeakPartialDerivOn`, `MemH1On`).

* `IsSmoothBoundedDomain Ω`: `Ω` is nonempty, connected and bounded, and `Ω = {ρ < 0}` for a
  smooth `ρ` with `Dρ ≠ 0` on `{ρ = 0}`.
* `MemNeumannH2 Ω f`: `f ∈ L²(Ω)` has weak partial derivatives `Dᵢf ∈ L²(Ω)` and there is
  `L ∈ L²(Ω)` with `∫_Ω L v = -∫_Ω ∑ᵢ Dᵢf ∂ᵢv` for every test function `v` on `ℝⁿ`.
* `cylinder Ω T`, `IsSpaceTimeTestFunction S ψ` (`ψ` smooth with compact support in
  `S ⊆ ℝⁿ × ℝ`), and the space-time conditions `HasWeakSpatialPartials` (spatial weak partial
  derivatives in `L²(Q)`), `HasNeumannLaplacian` (the Neumann identity on `Q`),
  `HasWeakTimeDerivInitial` and `HasWeakTimeDerivTerminal` (a time derivative in `L²(Q)` with an
  initial or a terminal value in `L²(Ω)`).

## Conventions

* `ℝⁿ × ℝ` carries the product measure `volume`; `t` is the second coordinate. For a test function
  `ψ` on `ℝⁿ × ℝ`, `Dψ(z)(eᵢ, 0)` is its `i`-th spatial partial derivative and `Dψ(z)(0, 1)` its
  time derivative, with `eᵢ = EuclideanSpace.single i 1`.
* Test functions are `C^∞` (`ContDiff ℝ ∞`) with compact support, as in `IsTestFunctionOn`.
* The Neumann identities use test functions whose support need not lie in `Ω`, so they do not
  vanish on `∂Ω`.
* The initial-value identity uses test functions supported in `ℝⁿ × (-∞, T)`:
  `∫_Q f ∂ₜψ + ∫_Q g ψ = -∫_Ω f₀ ψ(·, 0)`. The terminal identity uses test functions supported in
  `ℝⁿ × (0, ∞)`: `∫_Q f ∂ₜψ + ∫_Q g ψ = ∫_Ω f_T ψ(·, T)`.
* Integrals are Lebesgue integrals, `0` for a non-integrable integrand.

## References

* P. Colli, A. Signori and J. Sprekels, "Second-order analysis of an optimal control problem in
  a phase field tumor growth model with singular potentials and chemotaxis", arXiv:2009.07574,
  Section 2, (2.1) (the spaces `H = L²(Ω)`, `V = H¹(Ω)` and `W₀`), (2.2) (the space
  `Z = H¹(0, T; H) ∩ L^∞(0, T; V) ∩ L²(0, T; W₀)`), Definition 2.1 (weak formulations with the
  forms `∫_Ω ∇μ · ∇v` for the Neumann conditions) and Theorem 2.3 (strong solutions with equations
  holding almost everywhere in `Q`).
-/

open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)

@[expose] public section

namespace MathlibExt.Analysis.PDE.NeumannCylinder

/-- **Smooth bounded domain.** A set `Ω` of a real inner product space `V` is a smooth bounded
domain if it is nonempty, connected and bounded, and there is a `C^∞` function `ρ : V → ℝ` with
`Ω = {x | ρ x < 0}` and `Dρ(x) ≠ 0` at every `x` with `ρ x = 0`.

Source: P. Colli, A. Signori and J. Sprekels, "Second-order analysis of an optimal control
problem in a phase field tumor growth model with singular potentials and chemotaxis",
arXiv:2009.07574, Section 1 (`Ω ⊂ ℝ³` an "open and bounded domain having a smooth boundary"). -/
structure IsSmoothBoundedDomain {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (Ω : Set V) : Prop where
  /-- `Ω` is nonempty and connected. -/
  isConnected : IsConnected Ω
  /-- `Ω` is bounded. -/
  isBounded : Bornology.IsBounded Ω
  /-- `Ω = {ρ < 0}` for a `C^∞` function `ρ` whose derivative does not vanish on `{ρ = 0}`. -/
  exists_definingFunction : ∃ ρ : V → ℝ, ContDiff ℝ ∞ ρ ∧ Ω = {x | ρ x < 0} ∧
    ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0

variable {n : ℕ}

/-- **Neumann-`H²` regularity on a domain.** `f : ℝⁿ → ℝ` satisfies `MemNeumannH2 Ω f` if
`f ∈ L²(Ω)`, there are weak partial derivatives `Dᵢf ∈ L²(Ω)` of `f` on `Ω`
(`IsWeakPartialDerivOn`, `i < n`), and there is `L ∈ L²(Ω)` with
`∫_Ω L(x) v(x) dx = -∫_Ω ∑ᵢ Dᵢf(x) ∂ᵢv(x) dx`
for every test function `v` on `ℝⁿ` (`IsTestFunctionOn univ`), whose support need not lie in `Ω`.
The source's space is `W₀ = {v ∈ H²(Ω) : ∂ₙv = 0 on ∂Ω}` of (2.1); this identity is the form in
which it enters here.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 2, (2.1) (the space
`W₀`). -/
def MemNeumannH2 (Ω : Set (E n)) (f : E n → ℝ) : Prop :=
  MemLp f 2 (volume.restrict Ω) ∧ ∃ Df : Fin n → E n → ℝ, ∃ L : E n → ℝ,
    (∀ i, MemLp (Df i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i f (Df i)) ∧
    MemLp L 2 (volume.restrict Ω) ∧
    ∀ v : E n → ℝ, IsTestFunctionOn univ v →
      ∫ x in Ω, L x * v x = -∫ x in Ω, ∑ i, Df i x * partialDeriv i v x

/-- **Space-time cylinder.** For `Ω ⊆ ℝⁿ` and `T : ℝ`, the cylinder `Q = Ω × (0, T) ⊆ ℝⁿ × ℝ`
(empty when `T ≤ 0`).

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 1 (`Q = Ω × (0, T)`). -/
def cylinder (Ω : Set (E n)) (T : ℝ) : Set (E n × ℝ) := Ω ×ˢ Ioo 0 T

/-- **Space-time test function.** `ψ : ℝⁿ × ℝ → ℝ` is a space-time test function supported in
`S ⊆ ℝⁿ × ℝ` if it is `C^∞` (`ContDiff ℝ ∞`), has compact support, and `tsupport ψ ⊆ S`: the
space-time counterpart of `IsTestFunctionOn`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Definition 2.1 (the variational
equalities (2.8) and (2.10), tested here in space and time). -/
def IsSpaceTimeTestFunction (S : Set (E n × ℝ)) (ψ : E n × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ S

/-- **Weak spatial partial derivatives on a cylinder.** `Df : Fin n → ℝⁿ × ℝ → ℝ` are weak spatial
partial derivatives of `f : ℝⁿ × ℝ → ℝ` on `Q = Ω × (0, T)` if `f ∈ L²(Q)`, every `Dᵢf ∈ L²(Q)`,
and for every `i < n` and every space-time test function `ψ` supported in `Q`,
`∫_Q f(z) Dψ(z)(eᵢ, 0) dz = -∫_Q Dᵢf(z) ψ(z) dz`, with `eᵢ = EuclideanSpace.single i 1`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 2, (2.2) (the factor
`L^∞(0, T; V)` of `Z`) and Definition 2.1 (the gradients in (2.8) and (2.10)). -/
def HasWeakSpatialPartials (Ω : Set (E n)) (T : ℝ) (f : E n × ℝ → ℝ)
    (Df : Fin n → E n × ℝ → ℝ) : Prop :=
  MemLp f 2 (volume.restrict (cylinder Ω T)) ∧
    (∀ i, MemLp (Df i) 2 (volume.restrict (cylinder Ω T))) ∧
    ∀ ψ : E n × ℝ → ℝ, IsSpaceTimeTestFunction (cylinder Ω T) ψ → ∀ i,
      ∫ z in cylinder Ω T, f z * fderiv ℝ ψ z (EuclideanSpace.single i 1, 0) =
        -∫ z in cylinder Ω T, Df i z * ψ z

/-- **Neumann Laplacian on a cylinder.** `f : ℝⁿ × ℝ → ℝ` has weak spatial partial derivatives
`Df` and Neumann Laplacian `L` on `Q = Ω × (0, T)` if `HasWeakSpatialPartials Ω T f Df`,
`L ∈ L²(Q)`, and for every space-time test function `v` (`IsSpaceTimeTestFunction univ`), whose
support need not lie in `Q`,
`∫_Q L(z) v(z) dz = -∫_Q ∑ᵢ Dᵢf(z) Dv(z)(eᵢ, 0) dz`, with `eᵢ = EuclideanSpace.single i 1`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 2, (2.1)–(2.2) (the
factor `L²(0, T; W₀)` of `Z`) and Definition 2.1 (the forms `∫_Ω ∇μ · ∇v`). -/
def HasNeumannLaplacian (Ω : Set (E n)) (T : ℝ) (f : E n × ℝ → ℝ) (Df : Fin n → E n × ℝ → ℝ)
    (L : E n × ℝ → ℝ) : Prop :=
  HasWeakSpatialPartials Ω T f Df ∧ MemLp L 2 (volume.restrict (cylinder Ω T)) ∧
    ∀ v : E n × ℝ → ℝ, IsSpaceTimeTestFunction univ v →
      ∫ z in cylinder Ω T, L z * v z =
        -∫ z in cylinder Ω T, ∑ i, Df i z * fderiv ℝ v z (EuclideanSpace.single i 1, 0)

/-- **Weak time derivative with an initial value.** `HasWeakTimeDerivInitial Ω T f g f₀` holds if
`f, g ∈ L²(Q)` with `Q = Ω × (0, T)`, `f₀ ∈ L²(Ω)`, and for every space-time test function `ψ`
supported in `ℝⁿ × (-∞, T)`,
`∫_Q f(z) Dψ(z)(0, 1) dz + ∫_Q g(z) ψ(z) dz = -∫_Ω f₀(x) ψ(x, 0) dx`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, (1.6) (initial conditions), (2.2)
(the factor `H¹(0, T; H)` of `Z`) and Definition 2.1, (2.11). -/
def HasWeakTimeDerivInitial (Ω : Set (E n)) (T : ℝ) (f g : E n × ℝ → ℝ) (f₀ : E n → ℝ) :
    Prop :=
  MemLp f 2 (volume.restrict (cylinder Ω T)) ∧ MemLp g 2 (volume.restrict (cylinder Ω T)) ∧
    MemLp f₀ 2 (volume.restrict Ω) ∧
    ∀ ψ : E n × ℝ → ℝ, IsSpaceTimeTestFunction (univ ×ˢ Iio T) ψ →
      (∫ z in cylinder Ω T, f z * fderiv ℝ ψ z (0, 1)) + ∫ z in cylinder Ω T, g z * ψ z =
        -∫ x in Ω, f₀ x * ψ (x, 0)

/-- **Weak time derivative with a terminal value.** `HasWeakTimeDerivTerminal Ω T f g f_T` holds
if `f, g ∈ L²(Q)` with `Q = Ω × (0, T)`, `f_T ∈ L²(Ω)`, and for every space-time test function `ψ`
supported in `ℝⁿ × (0, ∞)`,
`∫_Q f(z) Dψ(z)(0, 1) dz + ∫_Q g(z) ψ(z) dz = ∫_Ω f_T(x) ψ(x, T) dx`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 5, (5.8) (terminal
conditions of the adjoint system) and Theorem 5.2 (adjoint states in `H¹(0, T; H)`). -/
def HasWeakTimeDerivTerminal (Ω : Set (E n)) (T : ℝ) (f g : E n × ℝ → ℝ) (fT : E n → ℝ) :
    Prop :=
  MemLp f 2 (volume.restrict (cylinder Ω T)) ∧ MemLp g 2 (volume.restrict (cylinder Ω T)) ∧
    MemLp fT 2 (volume.restrict Ω) ∧
    ∀ ψ : E n × ℝ → ℝ, IsSpaceTimeTestFunction (univ ×ˢ Ioi 0) ψ →
      (∫ z in cylinder Ω T, f z * fderiv ℝ ψ z (0, 1)) + ∫ z in cylinder Ω T, g z * ψ z =
        ∫ x in Ω, fT x * ψ (x, T)

/-- **The zero function satisfies the Neumann-`H²` condition.** For every `Ω ⊆ ℝⁿ`,
`MemNeumannH2 Ω 0`, with zero partial derivatives and zero Laplacian.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 2, (2.1). -/
theorem memNeumannH2_zero (Ω : Set (E n)) : MemNeumannH2 Ω (0 : E n → ℝ) :=
  ⟨MemLp.zero, fun _ => 0, 0, fun _ => ⟨MemLp.zero, fun φ _ => by simp⟩, MemLp.zero,
    fun v _ => by simp⟩

/-- **The zero function has zero Neumann Laplacian.** On every cylinder,
`HasNeumannLaplacian Ω T 0 0 0`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 2, (2.1)–(2.2). -/
theorem hasNeumannLaplacian_zero (Ω : Set (E n)) (T : ℝ) :
    HasNeumannLaplacian Ω T (0 : E n × ℝ → ℝ) (fun _ => 0) 0 :=
  ⟨⟨MemLp.zero, fun _ => MemLp.zero, fun ψ _ i => by simp⟩, MemLp.zero, fun v _ => by simp⟩

/-- **The zero function has zero time derivative and zero initial value.** On every cylinder,
`HasWeakTimeDerivInitial Ω T 0 0 0`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, (1.6) and (2.2). -/
theorem hasWeakTimeDerivInitial_zero (Ω : Set (E n)) (T : ℝ) :
    HasWeakTimeDerivInitial Ω T (0 : E n × ℝ → ℝ) 0 0 :=
  ⟨MemLp.zero, MemLp.zero, MemLp.zero, fun ψ _ => by simp⟩

/-- **The zero function has zero time derivative and zero terminal value.** On every cylinder,
`HasWeakTimeDerivTerminal Ω T 0 0 0`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, (5.8). -/
theorem hasWeakTimeDerivTerminal_zero (Ω : Set (E n)) (T : ℝ) :
    HasWeakTimeDerivTerminal Ω T (0 : E n × ℝ → ℝ) 0 0 :=
  ⟨MemLp.zero, MemLp.zero, MemLp.zero, fun ψ _ => by simp⟩

/-- **Bounded cylinders have finite measure.** If `Ω ⊆ ℝⁿ` is bounded, then `Q = Ω × (0, T)` has
finite Lebesgue measure.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 1 (`Ω` bounded,
`Q = Ω × (0, T)`). -/
theorem volume_cylinder_lt_top {Ω : Set (E n)} (hΩ : Bornology.IsBounded Ω) (T : ℝ) :
    volume (cylinder Ω T) < ⊤ :=
  (hΩ.prod (Metric.isBounded_Ioo 0 T)).measure_lt_top

/-- **The open unit ball is a smooth bounded domain.** In a nontrivial real inner product space,
`ball 0 1` satisfies `IsSmoothBoundedDomain`, with defining function `ρ(x) = ‖x‖² - 1`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 1 (the standing
assumption that `Ω` is a bounded domain with smooth boundary). -/
theorem isSmoothBoundedDomain_ball {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Nontrivial V] : IsSmoothBoundedDomain (Metric.ball (0 : V) 1) := by
  refine ⟨(convex_ball 0 1).isConnected (Metric.nonempty_ball.2 one_pos), Metric.isBounded_ball,
    fun x => ‖x‖ ^ 2 - 1, (contDiff_norm_sq ℝ).sub contDiff_const, ?_, ?_⟩
  · ext x
    simp only [mem_ball_zero_iff, mem_ofPred_eq, sub_neg]
    constructor
    · intro h
      nlinarith [norm_nonneg x]
    · intro h
      nlinarith [norm_nonneg x]
  · intro x hx
    have hd : HasFDerivAt (fun x : V => ‖x‖ ^ 2 - 1) (2 • innerSL ℝ x) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1
    rw [hd.fderiv]
    intro h0
    have h1 : (2 • innerSL ℝ x : V →L[ℝ] ℝ) x = (0 : V →L[ℝ] ℝ) x := by rw [h0]
    have h2 : (2 • innerSL ℝ x : V →L[ℝ] ℝ) x = 2 * ‖x‖ ^ 2 := by
      simp
    have hx1 : ‖x‖ ^ 2 = 1 := by linarith
    rw [h2, hx1] at h1
    norm_num at h1

end MathlibExt.Analysis.PDE.NeumannCylinder
