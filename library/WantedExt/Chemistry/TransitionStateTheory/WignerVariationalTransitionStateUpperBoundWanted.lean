/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Wigner's variational transition-state theory upper bound -/

@[expose] public section

namespace WantedExt.Chemistry.TransitionStateTheory

open Filter Topology MeasureTheory
open scoped ENNReal

/-- **Single crossing within a reactive segment.** For a flow $\varphi$ on the phase space
$\mathbb R^f\times\mathbb R^f$ with points $z=(q,p)$, reactant and product regions $R,P$ of
configurations, a function $s$ on configurations and a phase point $z$: there are times
$a<0<b$ with $q(\varphi_a z)\in R$, $q(\varphi_b z)\in P$, $q(\varphi_t z)\notin R\cup P$ for
$a<t<b$, and a single time $t_0\in(a,b)$ at which $s(q(\varphi_tz))=0$. Only the segment from
time $a$ to time $b$ is constrained.

Source: derived here. -/
def CrossesOnceFromReactantToProduct {f : ℕ}
    (φ : ℝ → (Fin f → ℝ) × (Fin f → ℝ) → (Fin f → ℝ) × (Fin f → ℝ))
    (R P : Set (Fin f → ℝ)) (s : (Fin f → ℝ) → ℝ) (z : (Fin f → ℝ) × (Fin f → ℝ)) : Prop :=
  ∃ a b t₀ : ℝ, a < 0 ∧ 0 < b ∧ a < t₀ ∧ t₀ < b ∧ (φ a z).1 ∈ R ∧ (φ b z).1 ∈ P ∧
    (∀ t ∈ Set.Ioo a b, (φ t z).1 ∉ R ∧ (φ t z).1 ∉ P) ∧
    ∀ t ∈ Set.Ioo a b, s (φ t z).1 = 0 ↔ t = t₀

open Classical in
/-- **Wigner's variational upper bound.** As stated by Wigner (1937, abstract p. 720) for the upper
bound and by Keck (1967, abstract p. 85 and body of the chapter) for its variational form and the
equality criterion, the target statement to prove here: let $\Omega\subseteq\mathbb R^f$ be open,
let $H$ be of class $C^2$ on the phase space $\Omega\times\mathbb R^f$ with points $z=(q,p)$, and
let $\varphi$ be a flow that, from every $z\in\Omega\times\mathbb R^f$, satisfies $\varphi_0z=z$,
stays in $\Omega\times\mathbb R^f$ for all times and solves
$\tfrac{d}{dt}\varphi_tz=X_H(\varphi_tz)$, where
$X_H=(\partial H/\partial p,-\partial H/\partial q)$ with partial derivatives taken from the Fréchet
derivative (taken to be $0$ where $H$ is not differentiable). Let $R,P\subseteq\Omega$ be disjoint
closed sets, $\beta>0$, and suppose $e^{-\beta H}$ is integrable on $R\times\mathbb R^f$ with
$Q_R=\int_{R\times\mathbb R^f}e^{-\beta H}\,dq\,dp>0$. Let $s$ be of class $C^1$ on $\Omega$ with
$s<0$ on $R$, $s>0$ on $P$ and $Ds(q)\ne0$ where $s(q)=0$, and put
$\dot s(z)=\nabla s(q)\cdot\partial H/\partial p(z)$ and $\dot s_+=\max(\dot s,0)$. For a weight
$\Psi\ge0$ and $\varepsilon>0$ let $S_\varepsilon=\{(q,p) : q\in\Omega,\ |s(q)|<\varepsilon\}$ and
let the smeared one-way flux be

$$F_\Psi(\varepsilon)=\frac{1}{2\varepsilon}\int_{S_\varepsilon}\Psi\dot s_+e^{-\beta H}dq\,dp,$$

a lower Lebesgue integral in $[0,\infty]$. Let $k_{\mathrm{TST}}\in[0,\infty]$ satisfy
$F_1(\varepsilon)\to Q_R\,k_{\mathrm{TST}}$ as $\varepsilon\to0^+$, and let the reactive flux be

$$k_R=\int_{\Omega\times\mathbb R^f}N(z)\,e^{-\beta H(z)}\,dq\,dp\in[0,\infty],$$

where $N(z)\in[0,\infty]$ is the number of times $a\in[0,1)$ at which $q(\varphi_az)\in R$ and, for
some $b>a$, $q(\varphi_bz)\in P$ with $q(\varphi_tz)\notin R\cup P$ for $a<t<b$ (the starts of
reactive segments). Then $k_R/Q_R\le k_{\mathrm{TST}}$ (division in $[0,\infty]$), and, when both
$k_R$ and $k_{\mathrm{TST}}$ are finite, $k_R/Q_R=k_{\mathrm{TST}}$ if and only if
$F_\Psi(\varepsilon)\to0$ as $\varepsilon\to0^+$ for the weight $\Psi$ equal to $0$ at the phase
points that cross $\{s=0\}$ exactly once within a reactive segment from $R$ to $P$ through time
$0$ (the single-crossing condition above) and $1$ elsewhere.

Source: E. Wigner, *Calculation of the Rate of Elementary Association Reactions*, The Journal of
Chemical Physics 5 (1937) (abstract, p. 720), which obtains an upper limit for the rate of
association reactions, <https://doi.org/10.1063/1.1750107>; J. C. Keck, *Variational Theory of
Reaction Rates*, in I. Prigogine (ed.), Advances in Chemical Physics, vol. 13, Wiley (1967)
(abstract, p. 85), which reviews the variational theory and gives the rate constant as the flow of
phase points through any trial surface between reactants and products,
<https://doi.org/10.1002/9780470140154.ch5>; the equality criterion, absence of recrossing within
the reactive segment, is credited to the body of the same chapter (not read; unverified). -/
public theorem_wanted wigner_tst_upper_bound {f : ℕ} (Ω : Set (Fin f → ℝ)) (hΩ : IsOpen Ω)
    (H : (Fin f → ℝ) × (Fin f → ℝ) → ℝ) (hH : ContDiffOn ℝ 2 H (Ω ×ˢ Set.univ))
    (φ : ℝ → (Fin f → ℝ) × (Fin f → ℝ) → (Fin f → ℝ) × (Fin f → ℝ))
    (R P : Set (Fin f → ℝ)) (hR : IsClosed R) (hP : IsClosed P) (hRΩ : R ⊆ Ω) (hPΩ : P ⊆ Ω)
    (hRP : Disjoint R P) (β : ℝ) (hβ : 0 < β)
    (hint : IntegrableOn (fun z => Real.exp (-β * H z)) (R ×ˢ Set.univ))
    (hQR : 0 < ∫ z in R ×ˢ (Set.univ : Set (Fin f → ℝ)), Real.exp (-β * H z))
    (s : (Fin f → ℝ) → ℝ) (hs : ContDiffOn ℝ 1 s Ω) (hsR : ∀ q ∈ R, s q < 0)
    (hsP : ∀ q ∈ P, 0 < s q) (hsS : ∀ q ∈ Ω, s q = 0 → fderiv ℝ s q ≠ 0)
    (kTST : ℝ≥0∞) :
    let XH : (Fin f → ℝ) × (Fin f → ℝ) → (Fin f → ℝ) × (Fin f → ℝ) := fun z =>
      (fun i => fderiv ℝ H z (0, Pi.single i 1), fun i => -fderiv ℝ H z (Pi.single i 1, 0))
    let sdot : (Fin f → ℝ) × (Fin f → ℝ) → ℝ := fun z =>
      ∑ i, fderiv ℝ s z.1 (Pi.single i 1) * fderiv ℝ H z (0, Pi.single i 1)
    let flux : ((Fin f → ℝ) × (Fin f → ℝ) → ℝ≥0∞) → ℝ → ℝ≥0∞ := fun Ψ ε =>
      ENNReal.ofReal (2 * ε)⁻¹ * ∫⁻ z in {z : (Fin f → ℝ) × (Fin f → ℝ) | z.1 ∈ Ω ∧ |s z.1| < ε},
        Ψ z * ENNReal.ofReal (max (sdot z) 0 * Real.exp (-β * H z))
    let starts : (Fin f → ℝ) × (Fin f → ℝ) → Set ℝ := fun z =>
      {a | (φ a z).1 ∈ R ∧ ∃ b, a < b ∧ (φ b z).1 ∈ P ∧
        ∀ t ∈ Set.Ioo a b, (φ t z).1 ∉ R ∧ (φ t z).1 ∉ P}
    let reactiveFlux : ℝ≥0∞ := ∫⁻ z in Ω ×ˢ (Set.univ : Set (Fin f → ℝ)),
      ((starts z ∩ Set.Ico 0 1).encard : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-β * H z))
    let QR : ℝ≥0∞ :=
      ENNReal.ofReal (∫ z in R ×ˢ (Set.univ : Set (Fin f → ℝ)), Real.exp (-β * H z))
    (∀ z ∈ Ω ×ˢ (Set.univ : Set (Fin f → ℝ)), φ 0 z = z ∧ ∀ t : ℝ,
      φ t z ∈ Ω ×ˢ (Set.univ : Set (Fin f → ℝ)) ∧
        HasDerivAt (fun τ => φ τ z) (XH (φ t z)) t) →
    Tendsto (flux fun _ => 1) (𝓝[>] 0) (𝓝 (QR * kTST)) →
    reactiveFlux / QR ≤ kTST ∧
    (reactiveFlux ≠ ⊤ → kTST ≠ ⊤ →
      (reactiveFlux / QR = kTST ↔
        Tendsto (flux fun z => if CrossesOnceFromReactantToProduct φ R P s z then 0 else 1)
          (𝓝[>] 0) (𝓝 0)))

end WantedExt.Chemistry.TransitionStateTheory
