/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Defs.Induced
public import MathlibExt.Geometry.Manifold.Lorentzian.Curvature
public import WantedExt.Physics.AsymptoticStructure.Common

/-! # Positivity of the Bondi mass -/

open Set Filter Topology Asymptotics Bundle Matrix
open scoped Manifold ContDiff

noncomputable section

namespace WantedExt.Physics.AsymptoticStructure

open Real

@[expose] public section

/-- The induced distance on a hypersurface `ι : N → M` of a spacetime: the infimum, over smooth
curves `c : [a, b] → N` from `p` to `q`, of the induced length
`∫_a^b √(g(dι(c'(t)), dι(c'(t)))) dt`. -/
def asInducedDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G)
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    (S : Lorentzian.Spacetime I M) (ι : N → M) (p q : N) : ℝ :=
  sInf {L : ℝ | ∃ (c : ℝ → N) (a b : ℝ), a ≤ b ∧ c a = p ∧ c b = q ∧
    ContMDiffOn 𝓘(ℝ, ℝ) J ∞ c (Icc a b) ∧
    L = ∫ t in a..b,
      √(S.g (ι (c t)) (mfderiv J I ι (c t) (mfderivWithin 𝓘(ℝ, ℝ) J c (Icc a b) t (1 : ℝ)))
        (mfderiv J I ι (c t) (mfderivWithin 𝓘(ℝ, ℝ) J c (Icc a b) t (1 : ℝ))))}

end

/-- **Positivity of the Bondi mass.** Units `G = c = 1`. Let `S` be a four-dimensional
time-oriented spacetime (`Lorentzian.Spacetime`) satisfying Einstein's equation `G_ab = 8π T_ab`,
written in trace-reversed form `Ric(v, w) = 8π (T(v, w) - (tr T / 2) g(v, w))` with
`T(v, w) = g(A v, w)`, where `T` obeys the dominant energy condition `T(v, w) ≥ 0` for all future
causal `v, w`. Asymptotic flatness at future null infinity in the Bondi–Sachs sense: a Bondi chart
`Φ`, smooth and open on `asBondiRegion R` and injective there up to the period `2π` of the
longitude `φ`, pulls `g` back to `asBondiSachsMetric V β U h` with `∂_r` future null, `r` is the
area radius (`h` is symmetric with `det h = det q` for the round metric `q`), the metric functions
satisfy the Bondi fall-off with mass aspect `M` (`asBondiFalloff`) and are smooth in `1/r` up to
null infinity (`asSmoothAtNullInfinity`), and `M` is smooth on `ℝ × S²`. Let `ι : Σ → M` be a
smooth embedded spacelike hypersurface (`Σ` three-dimensional without boundary), complete for its
induced distance (`asInducedDist`), asymptotically null with a single end: for `r > R'` and
`θ ∈ (0, π)` its intersection with the chart is exactly the graph `u = F(1/r, θ, φ)`, and outside
a compact subset of `Σ` its image lies in the closure of this graph (the chart leaves out the
poles `θ = 0, π`). Here `F` is smooth in `(ρ, θ, φ)` across `ρ = 1/r = 0` and `2π`-periodic in
`φ`, with `F(0, θ, φ) = u₀`. Then the Bondi four-momentum `P^a(u₀) = (1/4π) ∮ M(u₀, ·) n^a dΩ`
(`asBondiMomentum`), whose time component is the Bondi mass `m_B(u₀)`, is future causal or zero:
`m_B(u₀) ≥ √(δ_ij P^i P^j) ≥ 0`.

Sources: M. Ludvigsen, J. A. G. Vickers, "The positivity of the Bondi mass", J. Phys. A 14
(1981), L389–L391, doi:10.1088/0305-4470/14/10/002; R. Schoen, S.-T. Yau, "Proof that the Bondi
mass is positive", Phys. Rev. Lett. 48 (1982), 369–371, doi:10.1103/PhysRevLett.48.369;
G. T. Horowitz, M. J. Perry, "Gravitational energy cannot become negative", Phys. Rev. Lett. 48
(1982), 371–374, doi:10.1103/PhysRevLett.48.371; E. Witten, "A new proof of the positive energy
theorem", Comm. Math. Phys. 80 (1981), 381–402, doi:10.1007/BF01208277. -/
public theorem_wanted bondiMass_nonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (S : Lorentzian.Spacetime I M) (hdim : Module.finrank ℝ E = 4)
    (A : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x)
    (heinstein : ∀ (x : M) (v w : TangentSpace I x),
      S.ricci x v w = 8 * π *
        (S.g x (A x v) w - LinearMap.trace ℝ (TangentSpace I x) (A x).toLinearMap / 2 *
          S.g x v w))
    (hdec : ∀ (x : M) (v w : TangentSpace I x), S.IsFutureCausal x v →
      S.IsFutureCausal x w → 0 ≤ S.g x (A x v) w)
    (R : ℝ) (hR : 0 < R) (Φ : (Fin 4 → ℝ) → M) (V β : (Fin 4 → ℝ) → ℝ)
    (U : (Fin 4 → ℝ) → Fin 2 → ℝ) (h : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (C : ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Mb : ℝ → ℝ → ℝ → ℝ)
    (hΦsmooth : ContMDiffOn 𝓘(ℝ, Fin 4 → ℝ) I ∞ Φ (asBondiRegion R))
    (hΦinj : ∀ x ∈ asBondiRegion R, ∀ y ∈ asBondiRegion R,
      Φ x = Φ y ↔ ∃ n : ℤ, y = x + Pi.single 3 (2 * π * n))
    (hΦopen : IsOpen (Φ '' asBondiRegion R))
    (hΦmetric : ∀ x ∈ asBondiRegion R, ∀ i j : Fin 4,
      S.g (Φ x) (mfderiv 𝓘(ℝ, Fin 4 → ℝ) I Φ x (Pi.single i 1))
        (mfderiv 𝓘(ℝ, Fin 4 → ℝ) I Φ x (Pi.single j 1)) = asBondiSachsMetric V β U h x i j)
    (hΦfuture : ∀ x ∈ asBondiRegion R,
      S.IsFutureNull (Φ x) (mfderiv 𝓘(ℝ, Fin 4 → ℝ) I Φ x (Pi.single 1 1)))
    (hsymm : ∀ x ∈ asBondiRegion R, (h x)ᵀ = h x)
    (hdet : ∀ x ∈ asBondiRegion R, (h x).det = (asRoundMetric (x 2)).det)
    (hscri : asSmoothAtNullInfinity R V β U h) (hfall : asBondiFalloff V β U h C Mb)
    (hMsmooth : asIsSmoothSphereScalar Mb)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
    {Hyp : Type*} [TopologicalSpace Hyp] [ChartedSpace G Hyp] [IsManifold J ∞ Hyp]
    (hdimHyp : Module.finrank ℝ F = 3) (ι : Hyp → M) (hι : ContMDiff J I ∞ ι)
    (hιemb : Topology.IsEmbedding ι)
    (hspacelike : ∀ (p : Hyp) (v : TangentSpace J p), v ≠ 0 →
      0 < S.g (ι p) (mfderiv J I ι p v) (mfderiv J I ι p v))
    (hcomplete : ∀ s : ℕ → Hyp,
      (∀ ε > 0, ∃ K : ℕ, ∀ m ≥ K, ∀ n ≥ K, asInducedDist J S ι (s m) (s n) < ε) →
        ∃ p : Hyp, Tendsto s atTop (𝓝 p))
    (u₀ R' : ℝ) (hR' : R ≤ R') (Fu : (Fin 3 → ℝ) → ℝ)
    (hFu : ContDiffOn ℝ ∞ Fu {z | z 0 < R'⁻¹})
    (hFuper : ∀ ρ θ φ : ℝ, Fu ![ρ, θ, φ + 2 * π] = Fu ![ρ, θ, φ])
    (hFu₀ : ∀ θ φ : ℝ, Fu ![0, θ, φ] = u₀)
    (hgraph : range ι ∩ Φ '' asBondiRegion R' =
      Φ '' {x ∈ asBondiRegion R' | x 0 = Fu ![(x 1)⁻¹, x 2, x 3]})
    (hend : ∃ K : Set Hyp, IsCompact K ∧ ∀ q ∉ K,
      ι q ∈ closure (Φ '' {x ∈ asBondiRegion R' | x 0 = Fu ![(x 1)⁻¹, x 2, x 3]})) :
    asBondiMomentum Mb u₀ 0 = asBondiMass Mb u₀ ∧
    √(∑ i : Fin 3, asBondiMomentum Mb u₀ i.succ ^ 2) ≤ asBondiMass Mb u₀ ∧
    0 ≤ asBondiMass Mb u₀

end WantedExt.Physics.AsymptoticStructure
