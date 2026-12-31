/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SemiDiscreteSISStrongOrder.StrongError

/-!
# Strong order 1 of the semi-discrete exponential scheme for the stochastic SIS model

In the stochastic SIS model of Gray et al. (population size `K > 0`, contact rate `β > 0`,
recovery rate `γ > 0`, birth rate `b ≥ 0`, noise intensity `σ > 0` on the contact rate), the
number of infectives solves

  `I_t = I_0 + ∫_0^t (η I_s - (β / K) I_s^2) ds + σ ∫_0^t (K - I_s) I_s dW_s`

with `η = β - b - γ` (`sisEta`), where `W` is a standard Wiener process. For `I_0 ∈ (0, K)`
the solution stays in `(0, K)` for all `t ≥ 0` almost surely; the explicit Euler–Maruyama
scheme does not preserve `(0, K)`.

With `V(x) = x / (K - x)`, Itô's formula turns `ẑ_t = V(I_t)` (`transZ`) into the SDE
`dẑ_t = F̂(ẑ_t) dt + σK ẑ_t dW_t` with `F̂(x) = x φ(x)` (`sisFhat`) and
`φ(x) = η - (b + γ) x + σ^2 K^2 x / (1 + x)` (`sisPhi`). The transformed solution has finite
moments `sup_{t ≤ T} E ẑ_t^p < ∞` of every real order `p` (Lemma 1). Freezing `φ` at the left
endpoint of each step of size `Δ ∈ (0, 1)` and solving the resulting linear SDE exactly (the
semi-discrete method) gives the explicit scheme (`schemeX`)

  `X̂_{n+1} = X̂_n exp{(φ(X̂_n) - σ^2 K^2 / 2) Δ + σK ΔW_n}`,
  `X̂_0 = I_0 / (K - I_0)`,

transformed back by `Ŷ_n = K X̂_n / (1 + X̂_n)` (`schemeY`). Since `X̂_n > 0`, the scheme
preserves the domain: `Ŷ_n ∈ (0, K)` for every `n`.

**Theorem (strong order 1).** For every `q > 0` and `T > 0` there is `C`, independent of the
step size `Δ`, such that `E sup_{n = 0, …, ⌈T / Δ⌉} |Ŷ_n - I_{t_n}|^q ≤ C Δ^q`
(`strongOrder_one`, second conclusion). The same declaration also records the transformation
(`strongOrder_one`, first conclusion): `ẑ` satisfies the transformed SDE with the genuine Itô
integral and has uniformly bounded moments of every real order `p`, including negative orders.

Sources: Y. Kiouvrekis and I. S. Stamatiou, "Domain preserving and strongly converging
explicit scheme for the stochastic SIS epidemic model", Journal of Computational and Applied
Mathematics 456 (2025), 116219, https://doi.org/10.1016/j.cam.2024.116219. Preprint:
arXiv:2307.14404 (2023), Introduction and Section 1 (the semi-discrete scheme, Lemma 1) and
Theorem 1, proved in Section 2, https://doi.org/10.48550/arXiv.2307.14404.

This formalisation makes no claim of independence or priority.

## The proof

The proof works with the log-odds `y = log (I / (K - I))` of a solution: their equation has additive
noise, and the logarithm of the scheme `X̂` is the Euler scheme of that equation. Below, `B` is the
Wiener process `W`. The files are in the folder `SemiDiscreteSISStrongOrder`, and all auxiliary
statements in the namespace `Internal`.

1. **Itô's formula for a solution** (`ito_sis`, in `ItoSIS`). For fixed `t`, almost surely on every
   uniform partition of `[0, t]`, the increments of a solution `I` are the drift integrals, the
   noise `σ (K - I) I ΔB` at the left end points, and the increments of a square-integrable
   remainder martingale (`grid_decomposition`, in `ItoCompact`). The second moment of the remainder
   at `t` tends to zero along the partitions (`LeftStep`, `LeftStepIto`). With uniformly bounded
   weights measurable at the left end points, the weighted sums of its increments and of
   `(ΔB)² - Δt` vanish in `L²` (`MartingaleIncrements`, `QuadraticVariation`). So along a
   subsequence of partitions the second-order Taylor sums converge on almost every path (`Taylor`,
   `ItoPathwise`), which gives the formula while the path stays in a compact interval
   (`ito_on_compact`, in `ItoCompact`). For `C²` functions on `(0, K)`, `ito_sis` passes to the
   limit along compact intervals that increase to `(0, K)`, using a progressive finite-energy
   integrand and a uniform domination bound on the clipped diffusion integrands (`ItoBasic` has
   the convergence lemma).
2. **The two equations** (`LogOdds`). Itô's formula for the logarithm of `x / (K - x)` gives
   `dy = g(y) dt + σK dB`, almost surely for all times simultaneously (`logOdds_eq`). For
   `x / (K - x)` itself it gives the transformed SDE of `ẑ`, for each fixed time almost surely, once
   the integrand `σK ẑ` has finite energy (`transZ_eq_of_energy`).
3. **Moments** (`Envelope`, `Moments`). The drift `g` is bounded above, and below on `y ≤ 0`. So on
   `[0, T]` the log-odds are, in absolute value, at most a constant plus a multiple of
   `|sup B| + |sup (-B)|` (`path_envelope`), where by the reflection principle both suprema have
   all exponential moments. As `ẑ = e^y`, this bounds the moments of `ẑ` of every real order
   (`moments`) and gives the finite energy that step 2 needs. The first conclusion also needs the
   positivity of `ẑ`, from `IsSISSolution.mem_Ioo`, and the Itô approximability of `σK ẑ`, from
   its progressivity and finite energy (`approx`).
4. **The error on one path** (`DriftBounds`, `PathwiseError`). Let `e_n` be the logarithm of `X̂_n`
   minus `y_{t_n}`. Then `e_{n+1} = A_n e_n - h_n - ρ_n`, where `h_n` is `σK g'(y_{t_n})` times the
   integral of `B - B_{t_n}` over the step. For `N = ⌈T / Δ⌉`, use the envelope `U` of step 3
   through `T + 1`, since `N Δ ≤ T + 1` for `0 < Δ < 1`. With `D_n` the bound `cellSup` for
   `|B - B_{t_n}|` on the step, `|ρ_n| ≤ C Δ e^(3U) (Δ + D_n²)`, which is `O(Δ²)` in all moments.
   If `Δ (b + γ) e^U ≤ 1`, then `0 ≤ A_n ≤ 1 + σ² K² Δ`, and up to a constant factor `|e_n|`, hence
   also the error of `Ŷ`, is at most the maximum absolute value of the partial sums of the `h_n`
   plus the sum of the `|ρ_n|`. Otherwise the error of `Ŷ`, which never exceeds `K`, is at most
   `K Δ (b + γ) e^U` (`pathwise_error`).
5. **The moments of the error** (`SmallMoments`, `CellNoise`, `MartingaleMoments`, `StrongError`).
   The `h_n` have mean zero given the past and are of order `Δ^(3/2)` in all moments. The
   even-moment estimates and Doob's inequality give the maximal bound: the maximum absolute value
   of their partial sums is of order `Δ` in all moments (`momentO_sup_martingale`). The other terms
   of the bound are of order `Δ` too, and `MomentO.rpow` extends the nonnegative error bound to
   every real `q > 0`. All constants come from the parameters and the envelope, hence do not depend
   on the solution or on the step size. This is the second conclusion (`strong`).
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

set_option linter.unusedVariables false in
/-- **Strong order 1 of the semi-discrete exponential scheme** (Kiouvrekis–Stamatiou,
Theorem 1, with the Transformation and Lemma 1 as supporting conclusions). For every
`q > 0` and `T > 0`: first, every solution `I` of the stochastic SIS equation transforms by
`ẑ_t = I_t / (K - I_t)` (`transZ`) into a strictly positive process satisfying the
transformed SDE `ẑ_t = I₀ / (K - I₀) + ∫_0^t F̂(ẑ_s) ds + ∫_0^t σK ẑ_s dW_s` with the genuine
Itô integral (the diffusion integrand is `IsItoApproximable` at every time), and `ẑ` has
uniformly bounded moments of every real order `p` (including negative orders): for each `p`
there is `M` with `ẑ_t^p` integrable and `E ẑ_t^p ≤ M` for all `t ≤ T` (Lemma 1); second,
there is `C`, independent of the step size `Δ`, such that for every `Δ ∈ (0, 1)` and every
solution `I`, `E sup_{n = 0, …, ⌈T / Δ⌉} |Ŷ_n - I_{t_n}|^q ≤ C Δ^q`, where `Ŷ` is the
back-transformed scheme driven by the same Wiener process and `t_n = n Δ`.

Sources: Y. Kiouvrekis and I. S. Stamatiou, "Domain preserving and strongly converging
explicit scheme for the stochastic SIS epidemic model", Journal of Computational and Applied
Mathematics 456 (2025), 116219, https://doi.org/10.1016/j.cam.2024.116219; preprint
arXiv:2307.14404, Theorem 1 (proved in Section 2), https://doi.org/10.48550/arXiv.2307.14404. -/
theorem strongOrder_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P)
    (hBcont : ∀ ω, Continuous fun t => B t ω)
    (hBF : Adapted F B)
    (hBindep : ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) P)
    (K β b γ σ I₀ : ℝ)
    (hK : 0 < K) (hβ : 0 < β) (hγ : 0 < γ) (hb : 0 ≤ b) (hσ : 0 < σ)
    (hI₀ : I₀ ∈ Set.Ioo 0 K)
    (q T : ℝ) (hq : 0 < q) (hT : 0 < T) :
    (∀ I : ℝ≥0 → Ω → ℝ, IsSISSolution P F B K β b γ σ I₀ I →
      (∀ᵐ ω ∂P, ∀ t, 0 < transZ K I t ω) ∧
      (∀ t : ℝ≥0,
        IsItoApproximable P F (fun u ω => σ * K * transZ K I u ω) t) ∧
      (∀ t : ℝ≥0, ∀ᵐ ω ∂P, transZ K I t ω = I₀ / (K - I₀)
        + (∫ u in (0 : ℝ)..t, sisFhat K β b γ σ (transZ K I u.toNNReal ω))
        + itoIntegral P F B (fun u ω => σ * K * transZ K I u ω) t ω) ∧
      (∀ p : ℝ, ∃ M : ℝ, ∀ t : ℝ≥0, (t : ℝ) ≤ T →
        Integrable (fun ω => (transZ K I t ω) ^ p) P ∧
        ∫ ω, (transZ K I t ω) ^ p ∂P ≤ M))
    ∧
    (∃ C : ℝ, ∀ (Δ : ℝ≥0) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (I : ℝ≥0 → Ω → ℝ),
      IsSISSolution P F B K β b γ σ I₀ I →
      ∫ ω, ((Finset.range (⌈T / (Δ : ℝ)⌉₊ + 1)).sup'
        ⟨0, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.zero_le _))⟩
        (fun n => |schemeY K (schemeX B K β b γ σ I₀ Δ) n ω - I (gridPt Δ n) ω| ^ q)) ∂P
        ≤ C * (Δ : ℝ) ^ q) := by
  have hBM : Internal.BM P F B := ⟨hB, hBcont, hBF, hBindep⟩
  have hp : Internal.Params K β b γ σ I₀ := ⟨hK, hβ, hγ, hb, hσ, hI₀⟩
  refine ⟨fun I hI => ⟨?_, Internal.approx hBM hp hI, Internal.transZ_eq hBM hp hI,
    Internal.moments hBM hp hI hT⟩, Internal.strong hBM hp hq hT⟩
  filter_upwards [hI.mem_Ioo] with ω hω t
  exact div_pos (hω t).1 (sub_pos.2 (hω t).2)

end WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted
