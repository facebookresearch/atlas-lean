/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Fin

/-!
# A zero-range process in a random chemical environment

Configurations on the discrete torus, the random environment, the zero-range generator and its
evolutions, the grand-canonical measures, the macroscopic density, and the empirical and
macroscopic means.
-/

@[expose] public section

namespace WantedExt.Biology.ZeroRangeChemotaxisWanted

open MeasureTheory
open scoped ENNReal

/-- The continuous torus `𝕋^d`, as a product of circles of circumference `1`. -/
abbrev Torus (d : ℕ) := Fin d → AddCircle (1 : ℝ)

/-- Volume measure on the torus: the product of the circle volumes. -/
noncomputable def torusVolume (d : ℕ) : Measure (Torus d) :=
  Measure.pi (fun _ : Fin d => (volume : Measure (AddCircle (1 : ℝ))))

/-- The discrete torus `𝕋^d_N`, as `d`-tuples of residues mod `N`. -/
abbrev Site (d N : ℕ) := Fin d → Fin N

/-- Particle configurations `η : 𝕋^d_N → ℕ`; `η x` counts cells at site `x`. -/
abbrev Config (d N : ℕ) := Site d N → ℕ

/-- The random chemical environment type: real fields `q : ℤ^d → ℝ`. -/
abbrev Env (d : ℕ) := (Fin d → ℤ) → ℝ

/-- Embedding `x ↦ x / N` of the discrete torus into the continuous torus. -/
noncomputable def siteEmbed {d N : ℕ} (x : Site d N) : Torus d :=
  fun i => ((((x i).val : ℝ) / (N : ℝ)) : AddCircle (1 : ℝ))

/-- Coercion of a lattice site to an integer vector, for evaluating the field `q`. -/
def siteInt {d N : ℕ} (x : Site d N) : Fin d → ℤ :=
  fun i => ((x i).val : ℤ)

/-- Shift of an environment field by an integer vector. -/
def envShift {d : ℕ} (q : Env d) (z : Fin d → ℤ) : Env d :=
  fun w => q (w + z)

/-- Ergodicity of the environment law under integer shifts: every shift-invariant
measurable set has measure `0` or `1`. -/
def IsErgodicField (d : ℕ) (m : Measure (Env d)) : Prop :=
  ∀ s : Set (Env d), MeasurableSet s →
    (∀ z : Fin d → ℤ, (fun q => envShift q z) ⁻¹' s = s) → m s = 0 ∨ m s = 1

/-- Successor coordinate modulo `N`, with `N + 1 ≡ 1` periodicity. -/
def plusCoord {N : ℕ} (a : Fin N) : Fin N :=
  ⟨((a.val + 1) % N), Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

/-- Predecessor coordinate modulo `N`. -/
def minusCoord {N : ℕ} (a : Fin N) : Fin N :=
  ⟨(((a.val + N) - 1) % N), Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

/-- Nearest-neighbour relation on the discrete torus: `x ~ y` when they agree off
one coordinate, where they differ by `±1` modulo `N`. -/
def IsNeighbour {d N : ℕ} (x y : Site d N) : Prop :=
  ∃ i : Fin d, (∀ j : Fin d, j = i ∨ x j = y j) ∧
    (y i = plusCoord (x i) ∨ y i = minusCoord (x i))

/-- Configuration `η^{x,y}` after one cell jumps from site `x` to site `y`. -/
def jumpConfig {d N : ℕ} (η : Config d N) (x y : Site d N) : Config d N :=
  fun z => (if z = x then η z - 1 else η z) + (if z = y then 1 else 0)

/-- The chemical environment `p^N_x = v (x / N) + q_x`. -/
noncomputable def chemEnv {d N : ℕ} (v : Torus d → ℝ) (q : Env d) (x : Site d N) : ℝ :=
  v (siteEmbed x) + q (siteInt x)

open Classical in
/-- The zero-range generator `ℒ_N` with diffusive `N²` scaling: for ordered
neighbours `x ~ y`, one cell jumps `x → y` at rate `N² g (η x) p_x`. -/
noncomputable def zeroRangeGen {d N : ℕ} (g : ℕ → ℝ) (p : Site d N → ℝ)
    (f : Config d N → ℝ) (η : Config d N) : ℝ :=
  ∑ x : Site d N, ∑ y : Site d N,
    (if IsNeighbour x y then (1 : ℝ) else 0) *
      ((N : ℝ) ^ 2 * g (η x) * p x * (f (jumpConfig η x y) - f η))

/-- The zero-range evolution: laws starting from `μ0` whose expectations of finitely
supported observables are continuous in time on `[0, ∞)` and satisfy the Kolmogorov
forward equation for `zeroRangeGen` at every positive time, with genuine
differentiability (`HasDerivAt`, not the totalized `deriv`) and integrability of
both the observable and its generator image. Only times `t ≥ 0` are constrained,
so the derivative at `t = 0` is not two-sided. -/
noncomputable def IsZeroRangeEvolution {d N : ℕ} (g : ℕ → ℝ) (p : Site d N → ℝ)
    (μ0 : Measure (Config d N)) (μ : ℝ → Measure (Config d N)) : Prop :=
  μ 0 = μ0 ∧
    ∀ f : Config d N → ℝ, Measurable f → Set.Finite {η | f η ≠ 0} →
      (∀ t : ℝ, 0 ≤ t →
        Integrable f (μ t) ∧ Integrable (zeroRangeGen g p f) (μ t)) ∧
      ContinuousOn (fun s => ∫ η, f η ∂(μ s)) (Set.Ici 0) ∧
      ∀ t : ℝ, 0 < t →
        HasDerivAt (fun s => ∫ η, f η ∂(μ s))
          (∫ η, zeroRangeGen g p f η ∂(μ t)) t

/-- Factorial-like product `g(n)! = g(1) ⋯ g(n)`, with `g(0)! = 1`. -/
def rateFact (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => rateFact g n * g (n + 1)

/-- Partition function `Z(φ) = Σ_n φ^n / g(n)! `. -/
noncomputable def partFun (g : ℕ → ℝ) (φ : ℝ) : ℝ :=
  ∑' n : ℕ, φ ^ n / rateFact g n

/-- One-site marginal `ψ^n / (Z(ψ) g(n)!)` as a measure on `ℕ`. -/
noncomputable def siteLaw (g : ℕ → ℝ) (ψ : ℝ) : Measure ℕ :=
  Measure.count.withDensity fun n => ENNReal.ofReal ((ψ ^ n / rateFact g n) / partFun g ψ)

/-- Grand-canonical product measure `ν^{N,p}_φ`, with fugacity `(p_x)⁻¹ φ`
at site `x`. -/
noncomputable def grandCan {d N : ℕ} (g : ℕ → ℝ) (p : Site d N → ℝ) (φ : ℝ) :
    Measure (Config d N) :=
  Measure.pi fun x => siteLaw g ((p x)⁻¹ * φ)

/-- Mean `M(φ)` of the one-site marginal. -/
noncomputable def siteMean (g : ℕ → ℝ) (φ : ℝ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * ((φ ^ n / rateFact g n) / partFun g φ)

/-- Macroscopic density `R(u, φ) = 𝔼_m[M(φ / (v(u) + q_0))]`. -/
noncomputable def macroDensity {d : ℕ} (v : Torus d → ℝ) (m : Measure (Env d))
    (g : ℕ → ℝ) (u : Torus d) (φ : ℝ) : ℝ :=
  ∫ q, siteMean g (φ / (v u + q 0)) ∂m

/-- Periodic lift of a torus function to `ℝ^d`. -/
def torusLift {d : ℕ} (f : Torus d → ℝ) : (Fin d → ℝ) → ℝ :=
  fun x => f (fun i => ((x i : ℝ) : AddCircle (1 : ℝ)))

/-- Fundamental-domain representative of a torus point, via `AddCircle.equivIco`. -/
noncomputable def torusRep {d : ℕ} (u : Torus d) : Fin d → ℝ :=
  fun i => ((AddCircle.equivIco (1 : ℝ) (0 : ℝ) (u i)).val : ℝ)

/-- Second partial derivative `∂²F / ∂xᵢ²` at `x`, via iterated `deriv`. -/
noncomputable def secondPartial {d : ℕ} (F : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (i : Fin d) : ℝ :=
  deriv (fun t : ℝ => deriv (fun s : ℝ => F (x + s • Pi.single i (1 : ℝ))) t) 0

/-- Laplacian on the torus: the sum of second partials of the periodic lift,
evaluated at the fundamental-domain representative. -/
noncomputable def torusLaplacian {d : ℕ} (f : Torus d → ℝ) (u : Torus d) : ℝ :=
  ∑ i : Fin d, secondPartial (torusLift f) (torusRep u) i

/-- Empirical mean `N⁻ᵈ Σ_x G(x / N) η(x)`. -/
noncomputable def empiricalMean {d N : ℕ} (G : C(Torus d, ℝ)) (η : Config d N) : ℝ :=
  (∑ x : Site d N, G (siteEmbed x) * (η x : ℝ)) / (N : ℝ) ^ d

/-- Macroscopic mean `∫ G(u) ρ(u) du` against torus volume. -/
noncomputable def macroMean {d : ℕ} (G : C(Torus d, ℝ)) (ρ : Torus d → ℝ) : ℝ :=
  ∫ u, G u * ρ u ∂torusVolume d

end WantedExt.Biology.ZeroRangeChemotaxisWanted
