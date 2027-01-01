/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.CylinderSobolev
public import MathlibExt.Analysis.PDE.NeumannCylinder

/-!
# Weak SEIR equations with heterogeneous diffusion

The coordinates are susceptible, exposed, infectious and recovered, in that order. We use the
existing cylinder Sobolev classes. The weak equations integrate by parts in time; the spatial
traces of tests are unrestricted, so zero normal flux is the natural boundary condition.

Source: P. Colli, G. Gilardi and G. Marinoschi, *Global Solution and Optimal Control of an
Epidemic Propagation with a Heterogeneous Diffusion*, Applied Mathematics & Optimization 89
(2024), 28, arXiv:2308.08251v2, §§1–2 and 4.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff
open MathlibExt.Analysis.PDE.CylinderSobolev
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

namespace Domains.Biology.Epidemiology.HeterogeneousDiffusionSEIR

/-- Space-time coordinates, with time first. -/
abbrev TimePoint (d : ℕ) := ℝ × E d

/-- The four compartments, in the order susceptible, exposed, infectious, recovered. -/
abbrev Compartment := Fin 4

/-- Representatives of the four state fields. -/
abbrev State (d : ℕ) := Compartment → ℝ → E d → ℝ

/-- Representatives of the four spatial weak gradients, by coordinate. -/
abbrev Gradients (d : ℕ) := Compartment → Fin d → ℝ → E d → ℝ

/-- The spatial domain and terminal time. -/
structure Region (d : ℕ) where
  /-- The spatial domain. -/
  space : Set (E d)
  /-- The terminal time. -/
  finalTime : ℝ

/-- The space-time cylinder `(0, T) × Ω`. -/
def Region.box {d : ℕ} (D : Region d) : Set (TimePoint d) := cylinder D.finalTime D.space

/-- The source's smooth bounded domain in dimension one, two or three and `T > 0`.
The spatial domain `Ω` is nonempty, connected and bounded; it is `{ρ < 0}` for a smooth
function `ρ` whose derivative is nonzero on `{ρ = 0}`. -/
def Region.Admissible {d : ℕ} (D : Region d) : Prop :=
  1 ≤ d ∧ d ≤ 3 ∧ 0 < D.finalTime ∧
    MathlibExt.Analysis.PDE.NeumannCylinder.IsSmoothBoundedDomain D.space

/-- A.e. measurable at fixed density and continuous in density for almost every space-time point. -/
def IsCaratheodory {d : ℕ} (D : Region d) (f : TimePoint d → ℝ → ℝ) : Prop :=
  (∀ n, AEMeasurable (fun q => f q n) (volume.restrict D.box)) ∧
    ∀ᵐ q ∂volume.restrict D.box, Continuous (f q)

/-- Constant incubation and recovery rates. -/
structure Rates where
  /-- Progression from exposure to infectiousness. -/
  incubation : ℝ
  /-- Recovery in the exposed compartment. -/
  recoverExposed : ℝ
  /-- Recovery in the infectious compartment. -/
  recoverInfectious : ℝ

/-- The three constant rates are positive. -/
def Rates.Admissible (r : Rates) : Prop :=
  0 < r.incubation ∧ 0 < r.recoverExposed ∧ 0 < r.recoverInfectious

/-- Bounds for the diffusion coefficients and the variable rates, as in §2; `Bounds.Admissible` says
that they are positive and ordered. -/
structure Bounds where
  /-- Lower diffusion bound, positive when the bounds are admissible. -/
  diffusionMin : ℝ
  /-- Upper diffusion bound. -/
  diffusionMax : ℝ
  /-- Upper transmission-rate bound. -/
  transmissionMax : ℝ
  /-- Upper immunity-loss rate bound. -/
  immunityLossMax : ℝ

/-- Positivity and consistent ordering of the bounds. -/
def Bounds.Admissible (b : Bounds) : Prop :=
  0 < b.diffusionMin ∧ b.diffusionMin ≤ b.diffusionMax ∧
    0 < b.transmissionMax ∧ 0 < b.immunityLossMax

/-- The transmission coefficients and the time-dependent loss of immunity. -/
structure Reactions (d : ℕ) where
  /-- Transmission from exposed individuals. -/
  betaExposed : TimePoint d → ℝ → ℝ
  /-- Transmission from infectious individuals. -/
  betaInfectious : TimePoint d → ℝ → ℝ
  /-- Loss of immunity, which is independent of space and density. -/
  immunityLoss : ℝ → ℝ

/-- Variable coefficients satisfy the measurability and almost-everywhere bounds from §2. -/
def Reactions.Admissible {d : ℕ} (β : Reactions d) (D : Region d) (b : Bounds) : Prop :=
  IsCaratheodory D β.betaExposed ∧ IsCaratheodory D β.betaInfectious ∧
    (∀ᵐ q ∂volume.restrict D.box, ∀ n,
      β.betaExposed q n ∈ Icc 0 b.transmissionMax ∧
      β.betaInfectious q n ∈ Icc 0 b.transmissionMax) ∧
    AEMeasurable β.immunityLoss (volume.restrict (Ioo 0 D.finalTime)) ∧
    ∀ᵐ t ∂volume.restrict (Ioo 0 D.finalTime), β.immunityLoss t ∈ Icc 0 b.immunityLossMax

/-- Lipschitz condition on both transmission coefficients together in the density variable. -/
def Reactions.LipschitzInDensity {d : ℕ} (β : Reactions d) (D : Region d) (L : ℝ) : Prop :=
  ∀ᵐ q ∂volume.restrict D.box, ∀ n₁ n₂,
    |β.betaInfectious q n₁ - β.betaInfectious q n₂| +
      |β.betaExposed q n₁ - β.betaExposed q n₂| ≤ L * |n₁ - n₂|

/-- A Carathéodory representative of a density derivative. At almost every space-time point
it agrees almost everywhere in density with the derivative of the original coefficient. -/
def IsDensityDerivative {d : ℕ} (D : Region d) (f f' : TimePoint d → ℝ → ℝ) : Prop :=
  IsCaratheodory D f' ∧ ∀ᵐ q ∂volume.restrict D.box, ∀ᵐ n ∂(volume : Measure ℝ),
    HasDerivAt (f q) (f' q n) n

/-- Four diffusivities, as functions of space-time and total density. -/
abbrev Diffusivity (d : ℕ) := Compartment → TimePoint d → ℝ → ℝ

/-- The diffusion coefficients are Carathéodory with values in the interval
`[b.diffusionMin, b.diffusionMax]`; when `b.Admissible`, they are uniformly elliptic and bounded. -/
def AdmissibleDiffusivity {d : ℕ} (κ : Diffusivity d) (D : Region d) (b : Bounds) : Prop :=
  (∀ c, IsCaratheodory D (κ c)) ∧
    ∀ᵐ q ∂volume.restrict D.box, ∀ c n, κ c q n ∈ Icc b.diffusionMin b.diffusionMax

/-- The four reaction terms on the left of arXiv:2308.08251v2, (2.12)–(2.15). For
`u = (s,e,i,r)`, set `n = s+e+i+r`, `F = s (βᵢ(n)i + βₑ(n)e)`, and write `γ` for immunity
loss, `σ` for incubation, and `φₑ, φᵣ` for recovery from the exposed and infectious classes.
The terms are `F - γr`, `-F + (σ+φₑ)e`, `φᵣi - σe`, and `-φᵣi - φₑe + γr`. -/
def reaction {d : ℕ} (r : Rates) (β : Reactions d) (q : TimePoint d)
    (u : Compartment → ℝ) (c : Compartment) : ℝ :=
  let n := ∑ j, u j
  let infection := (β.betaInfectious q n * u 2 + β.betaExposed q n * u 1) * u 0
  if c = 0 then infection - β.immunityLoss q.1 * u 3
  else if c = 1 then -infection + (r.incubation + r.recoverExposed) * u 1
  else if c = 2 then r.recoverInfectious * u 2 - r.incubation * u 1
  else -r.recoverInfectious * u 2 - r.recoverExposed * u 1 + β.immunityLoss q.1 * u 3

/-- The linearized reaction in direction `w = (δs,δe,δi,δr)`, with `δn = ∑_j w_j` and
supplied density derivatives `β′ᵢ = bi'`, `β′ₑ = be'`. For `k` exposed or infectious, the
linearization of `s β_k(n) u_k` is `β′_k(n) δn s u_k + β_k(n) (δs u_k + s δu_k)`.
These two expressions replace `F` in `reaction`; the linear terms are evaluated at `w`.
In arXiv:2308.08251v2 the exposed coefficient `B₂` uses `-B₁ + σ + φₑ`, as in (4.26),
rather than `-A₂ + σ + φₑ` printed in (4.15). -/
def reactionLinearized {d : ℕ} (r : Rates) (β : Reactions d)
    (bi' be' : TimePoint d → ℝ → ℝ) (q : TimePoint d)
    (u w : Compartment → ℝ) (c : Compartment) : ℝ :=
  let n := ∑ j, u j
  let hn := ∑ j, w j
  let di := bi' q n * hn * u 0 * u 2 + β.betaInfectious q n * (w 0 * u 2 + u 0 * w 2)
  let de := be' q n * hn * u 0 * u 1 + β.betaExposed q n * (w 0 * u 1 + u 0 * w 1)
  if c = 0 then di + de - β.immunityLoss q.1 * w 3
  else if c = 1 then -(di + de) + (r.incubation + r.recoverExposed) * w 1
  else if c = 2 then r.recoverInfectious * w 2 - r.incubation * w 1
  else -r.recoverInfectious * w 2 - r.recoverExposed * w 1 + β.immunityLoss q.1 * w 3

/-- Regularity `L²(0,T;V) ∩ C([0,T];H)` with time derivative in `L²(0,T;V')`, and concrete
square-integrable weak partial derivatives. The dual time-derivative norm uses the embedding
of `H` in `V'` by the spatial `L²` pairing. -/
def IsEnergyState {d : ℕ} (D : Region d) (u : State d) (g : Gradients d) : Prop :=
  ∀ c,
    MemLqSobolev 2 1 2 D.finalTime D.space (u c) ∧
    MemCSobolev 0 D.finalTime D.space (u c) ∧
    dualTimeDerivNorm D.finalTime D.space (u c) < ⊤ ∧
    ∀ j, MemLp (Function.uncurry (g c j)) 2 (volume.restrict D.box) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 D.finalTime),
        IsWeakDerivOn D.space (Pi.single j 1) (u c t) (g c j t)

/-- Sum of the component energy norms. The `L²(V)` term already controls the `L²(V')` norm of
values, leaving only the dual derivative term to represent the time-Sobolev contribution. -/
def energyNorm {d : ℕ} (D : Region d) (u : State d) : ℝ≥0∞ :=
  ∑ c, (l2H1Norm D.finalTime D.space (u c) + cSobolevNorm 0 D.finalTime D.space (u c) +
    dualTimeDerivNorm D.finalTime D.space (u c))

/-- `L∞`-norm on the cylinder, summed over compartments. -/
def supremumNorm {d : ℕ} (D : Region d) (u : State d) : ℝ≥0∞ :=
  ∑ c, eLpNorm (Function.uncurry (u c)) ⊤ (volume.restrict D.box)

/-- Nonnegative essentially bounded initial profiles. -/
def AdmissibleInitial {d : ℕ} (D : Region d) (initial : Compartment → E d → ℝ) : Prop :=
  ∀ c, MemLp (initial c) ⊤ (volume.restrict D.space) ∧
    ∀ᵐ x ∂volume.restrict D.space, 0 ≤ initial c x

/-- Weak solution with homogeneous Neumann flux, arXiv:2308.08251v2, (2.9)–(2.17).
Each component is in
`L²(0,T;H¹(Ω)) ∩ C([0,T];L²(Ω))` with time derivative in `L²(0,T;(H¹(Ω))′)`, is
essentially bounded and nonnegative almost everywhere, and has initial trace `initial c`.
Writing `n = ∑_j u_j` and `R = reaction`, the identity is
`∫_Q (-u_c ∂ₜψ + κ_c(t,x,n) ∇u_c · ∇ψ + R_c ψ) = 0`. The smooth tests are compactly
supported in `(0,T) × ℝᵈ` and need not vanish at the spatial boundary. -/
def IsWeakSolution {d : ℕ} (D : Region d) (r : Rates) (β : Reactions d) (κ : Diffusivity d)
    (initial : Compartment → E d → ℝ) (u : State d) (g : Gradients d) : Prop :=
  IsEnergyState D u g ∧ ∀ c,
    MemLp (Function.uncurry (u c)) ⊤ (volume.restrict D.box) ∧
    (∀ᵐ q ∂volume.restrict D.box, 0 ≤ u c q.1 q.2) ∧
    u c 0 =ᵐ[volume.restrict D.space] initial c ∧
    ∀ ψ : ℝ → E d → ℝ, IsTimeTestFunction D.finalTime ψ →
      ∫ q in D.box, -(u c q.1 q.2 * timeDeriv ψ q.1 q.2) +
        κ c q (∑ j, u j q.1 q.2) * (∑ j, g c j q.1 q.2 * partialDeriv j (ψ q.1) q.2) +
        reaction r β q (fun j => u j q.1 q.2) c * ψ q.1 q.2 = 0

/-- Equality of states as continuous `L²(Ω)` paths, not pointwise equality of representatives. -/
def SameState {d : ℕ} (D : Region d) (u v : State d) : Prop :=
  ∀ c t, t ∈ Icc 0 D.finalTime → u c t =ᵐ[volume.restrict D.space] v c t

/-- Four diffusivities independent of the total density. -/
abbrev Mobility (d : ℕ) := Compartment → TimePoint d → ℝ

/-- Regard a density-independent diffusivity as a diffusivity in the state equations. -/
def constantInDensity {d : ℕ} (κ : Mobility d) : Diffusivity d := fun c q _ => κ c q

/-- Finite region partition and bounds for the constant controls on each cell. -/
structure ControlCells (d m : ℕ) where
  /-- Spatial cells that partition the domain. -/
  cell : Fin m → Set (E d)
  /-- Lower coefficient for each compartment and cell. -/
  lower : Compartment → Fin m → ℝ
  /-- Upper coefficient for each compartment and cell. -/
  upper : Compartment → Fin m → ℝ

/-- The cells form a measurable partition with positive volumes; all boxes are nonempty and
contained in the interval `[b.diffusionMin, b.diffusionMax]`, so that the coefficients are uniformly
elliptic when `b.Admissible`. -/
def ControlCells.Admissible {d m : ℕ} (C : ControlCells d m) (D : Region d) (b : Bounds) : Prop :=
  (⋃ j, C.cell j) = D.space ∧ Pairwise (fun j k => Disjoint (C.cell j) (C.cell k)) ∧
    (∀ j, MeasurableSet (C.cell j) ∧ 0 < volume (C.cell j)) ∧
    ∀ c j, b.diffusionMin ≤ C.lower c j ∧ C.lower c j ≤ C.upper c j ∧
      C.upper c j ≤ b.diffusionMax

/-- The coefficient array lies in its prescribed box. -/
def ControlCells.Feasible {d m : ℕ} (C : ControlCells d m) (a : Compartment → Fin m → ℝ) : Prop :=
  ∀ c j, a c j ∈ Icc (C.lower c j) (C.upper c j)

/-- The piecewise constant mobility associated to an array, restricted by cell indicators. -/
def ControlCells.mobility {d m : ℕ} (C : ControlCells d m) (a : Compartment → Fin m → ℝ) :
    Mobility d :=
  fun c q => ∑ j, (C.cell j).indicator (fun _ => a c j) q.2

/-- Objective of arXiv:2308.08251v2, (1.11):
`1/2 ∫_{Q_C} (e² + i²) + α/2 ∫_Q ∑_c κ_c²`, tracking the
exposed and infectious fields on `Q_C = (0,T) × target` and penalizing mobility on `Q`. -/
def objective {d : ℕ} (D : Region d) (target : Set (E d)) (α : ℝ)
    (κ : Mobility d) (u : State d) : ℝ :=
  (∫ q in cylinder D.finalTime target, u 1 q.1 q.2 ^ 2 + u 2 q.1 q.2 ^ 2) / 2 +
    α / 2 * ∫ q in D.box, ∑ c, κ c q ^ 2

/-- Backward adjoint of arXiv:2308.08251v2, (4.35)–(4.39), in the energy class with terminal
trace zero. Write `J` for the linearized reaction at `u` using the supplied density
derivatives, and `p` for the adjoint. For each compartment `c` and each smooth test compactly
supported in `(0,T) × ℝᵈ`, the identity is
`∫_Q (p_c ∂ₜψ + κ_c ∇p_c · ∇ψ + (Jᵀp)_c ψ) = ∫_{Q_C} u_c ψ` for exposed and infectious
components. For the other components the right-hand side is zero. -/
def IsAdjoint {d : ℕ} (D : Region d) (r : Rates) (β : Reactions d)
    (bi' be' : TimePoint d → ℝ → ℝ) (κ : Mobility d) (target : Set (E d))
    (u adj : State d) (g : Gradients d) : Prop :=
  IsEnergyState D adj g ∧ ∀ c,
    adj c D.finalTime =ᵐ[volume.restrict D.space] 0 ∧
    ∀ ψ : ℝ → E d → ℝ, IsTimeTestFunction D.finalTime ψ →
      (∫ q in D.box, adj c q.1 q.2 * timeDeriv ψ q.1 q.2 +
        κ c q * (∑ j, g c j q.1 q.2 * partialDeriv j (ψ q.1) q.2) +
        (∑ j, adj j q.1 q.2 * reactionLinearized r β bi' be' q
          (fun k => u k q.1 q.2) (Pi.single c 1) j) * ψ q.1 q.2) =
        if c = 1 ∨ c = 2 then ∫ q in cylinder D.finalTime target, u c q.1 q.2 * ψ q.1 q.2
        else 0

end Domains.Biology.Epidemiology.HeterogeneousDiffusionSEIR
