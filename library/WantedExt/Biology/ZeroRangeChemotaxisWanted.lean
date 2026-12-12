/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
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

/-- **Hydrodynamic limit of a zero-range process in a slowly varying random chemical
environment.** Cells on the discrete torus `𝕋^d_N` perform symmetric nearest-neighbour
jumps at rate `N² g (η x) p^N_x` with `p^N_x = v (x / N) + q_x`, where `v` is the
slowly varying mean and `q` is a stationary ergodic mean-zero field of law `m`. Assume
that `v` is `C¹` on the torus and nonnegative; that `0 < a < b` and `a ≤ p^N_x ≤ b` for
every `N` and `x`, for `m`-almost every `q`; that `q` is uniformly bounded, `m`-almost
surely; and that `g ≥ 0` with `g n = 0 ↔ n = 0`, `|g (n + 1) - g n| ≤ g*` for some `g*`,
and `g n ≥ g₀ n` for `n ≥ 1` with some `g₀ > 0`. For initial laws `μ^N_0` with profile
`ρ₀ ∈ L^∞` such that, for `m`-almost every `q`, for some `φ > 0` and `C`, the relative
entropy `H(μ^N_0 | ν^{N,p}_φ) ≤ C N^d` and `E Σ_x η(x)² ≤ C N^d` for every `N`, the empirical
mean converges in probability to `∫ G ρ_t` for `m`-almost every environment, where
`ρ_t` is the weak solution of `∂_t ρ_t (u) = Δ Φ (u, ρ_t (u))` with `Φ` inverse to `R`:
for every `C²` test function `H` and `t ≥ 0`,
`∫ H ρ_t = ∫ H ρ₀ + ∫₀ᵗ ∫ ΔH Φ(·, ρ_s)`.

Source: S. Großkinsky, D. Marahrens and A. Stevens, "A hydrodynamic limit for
chemotaxis in a given heterogeneous environment", Vietnam J. Math. 45 (2017);
preprint arXiv:1508.03569, Theorem 2.1 with Assumption 1 (proof in Section 3),
https://arxiv.org/abs/1508.03569.

The linear-growth bound is stated for `n ≠ 0` (the source infimum is over `n ≥ 1`);
the `m`-a.e. reading of `p^N_x ∈ [a, b]`, the initial condition `ρ 0 = ρ₀`,
nonnegativity and `L^∞` bound of the density (source Lemma 3.4), the weak PDE
formulation with its initial datum, the one-sided time regularity of the evolution
and the characterization of `Φ` follow the source. -/
public theorem_wanted hydrodynamicLimit
    (d : ℕ) (hd : 1 ≤ d)
    (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (v : Torus d → ℝ)
    (hv_diff : ContDiff ℝ 1 (torusLift v))
    (hv_nonneg : ∀ u : Torus d, 0 ≤ v u)
    (m : Measure (Env d))
    (hm_prob : IsProbabilityMeasure m)
    (hm_stat : ∀ z : Fin d → ℤ, MeasurePreserving (fun q => envShift q z) m m)
    (hm_erg : IsErgodicField d m)
    (hm_mean : ∫ q, q 0 ∂m = 0)
    (hm_bdd : ∃ B : ℝ, ∀ᵐ q ∂m, ∀ z : Fin d → ℤ, |q z| ≤ B)
    (hp_bdd : ∀ᵐ q ∂m, ∀ N : ℕ, ∀ x : Site d N, chemEnv v q x ∈ Set.Icc a b)
    (g : ℕ → ℝ)
    (hg_nonneg : ∀ n : ℕ, 0 ≤ g n)
    (hg_zero : ∀ n : ℕ, g n = 0 ↔ n = 0)
    (hg_lip : ∃ gstar : ℝ, ∀ n : ℕ, |g (n + 1) - g n| ≤ gstar)
    (hg_lin : ∃ g0 : ℝ, 0 < g0 ∧ ∀ n : ℕ, n ≠ 0 → g0 ≤ g n / (n : ℝ))
    (ρ0 : Torus d → ℝ)
    (hρ0_mem : MemLp ρ0 ∞ (torusVolume d))
    (μ0 : (q : Env d) → (N : ℕ) → Measure (Config d N))
    (hμ0_prob : ∀ᵐ q ∂m, ∀ N : ℕ, IsProbabilityMeasure (μ0 q N))
    (hμ0_prof : ∀ᵐ q ∂m, ∀ G : C(Torus d, ℝ), ∀ δ : ℝ, 0 < δ →
      Filter.Tendsto
        (fun N => (μ0 q N) {η | δ ≤ |empiricalMean G η - macroMean G ρ0|})
        Filter.atTop (nhds 0))
    (hμ0_bdd : ∀ᵐ q ∂m, ∃ φ : ℝ, ∃ _ : 0 < φ, ∃ C : ℝ, ∀ N : ℕ,
      InformationTheory.klDiv (μ0 q N) (grandCan g (chemEnv v q) φ) ≤
        ENNReal.ofReal (C * (N : ℝ) ^ d) ∧
      Integrable (fun η => ∑ x : Site d N, ((η x : ℝ)) ^ 2) (μ0 q N) ∧
      (∫ η, (∑ x : Site d N, ((η x : ℝ)) ^ 2) ∂(μ0 q N)) ≤ C * (N : ℝ) ^ d)
    (μ : (q : Env d) → (N : ℕ) → (t : ℝ) → Measure (Config d N))
    (hμ_prob : ∀ q : Env d, ∀ N : ℕ, ∀ t : ℝ, IsProbabilityMeasure (μ q N t))
    (hμ_zr : ∀ᵐ q ∂m, ∀ N : ℕ,
      IsZeroRangeEvolution g (chemEnv v q) (μ0 q N) (μ q N))
    (Φ : Torus d → ℝ → ℝ)
    (hR_mono : ∀ u : Torus d,
      StrictMonoOn (fun φ => macroDensity v m g u φ) (Set.Ici 0))
    (hΦ_inv : ∀ u : Torus d, ∀ r : ℝ, 0 ≤ r → macroDensity v m g u (Φ u r) = r)
    (hΦ_nonneg : ∀ u : Torus d, ∀ r : ℝ, 0 ≤ r → 0 ≤ Φ u r)
    (ρ : ℝ → Torus d → ℝ)
    (hρ_mem : ∀ t : ℝ, MemLp (ρ t) ∞ (torusVolume d))
    (hρ_nonneg : ∀ t : ℝ, ∀ u : Torus d, 0 ≤ ρ t u)
    (hρ_init : ∀ u : Torus d, ρ 0 u = ρ0 u)
    (hρ_joint : Measurable (fun p : ℝ × Torus d => ρ p.1 p.2))
    (hρ_flux : ∀ H : C(Torus d, ℝ), ContDiff ℝ 2 (torusLift H) →
      ∀ s : ℝ, 0 ≤ s →
        Integrable (fun u => torusLaplacian H u * Φ u (ρ s u)) (torusVolume d))
    (hρ_time : ∀ H : C(Torus d, ℝ), ContDiff ℝ 2 (torusLift H) →
      ∀ t : ℝ, 0 ≤ t → IntervalIntegrable
        (fun s => ∫ u, torusLaplacian H u * Φ u (ρ s u) ∂torusVolume d)
        volume 0 t)
    (hρ_weak : ∀ H : C(Torus d, ℝ), ContDiff ℝ 2 (torusLift H) →
      ∀ t : ℝ, 0 ≤ t →
        ∫ u, H u * ρ t u ∂torusVolume d =
          ∫ u, H u * ρ0 u ∂torusVolume d +
            ∫ s in (0)..(t),
              ∫ u, torusLaplacian H u * Φ u (ρ s u) ∂torusVolume d) :
    ∀ᵐ q ∂m, ∀ t : ℝ, 0 < t → ∀ G : C(Torus d, ℝ), ∀ δ : ℝ, 0 < δ →
      Filter.Tendsto
        (fun N => (μ q N t) {η | δ ≤ |empiricalMean G η - macroMean G (ρ t)|})
        Filter.atTop (nhds 0)

end WantedExt.Biology.ZeroRangeChemotaxisWanted
