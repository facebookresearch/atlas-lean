/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.NumberTheory.LocalField.Basic
public import MathlibExt.NumberTheory.TateLocal

@[expose] public section

namespace LanglandsTunnell.TateLocal

open MeasureTheory ValuativeRel Valued.integer
open scoped Pointwise

/-!
# The unramified local Tate zeta computation over every non-archimedean local field

The page states the unramified computation of Tate's local zeta integral and local
$\varepsilon$-factor for every non-archimedean local field, of any characteristic. The
completions of number fields at finite places are proved in
`MathlibExt.RepresentationTheory.TateLocalFunctionalEquation`
(`LanglandsTunnell.TateLocal.unramified_local_tate_zeta`), in the setting of the finite-place
notions `localLFactorAt` and `IsLocalEpsilonFactorAt` of `MathlibExt.NumberTheory.TateLocal`.
This module states the full field range,
positive characteristic included (for example $\mathbb{F}_p((t))$), with the field-general notions
of `MathlibExt.NumberTheory.TateLocal`: the zeta integral `localZeta`, the Fourier transform
`tateFourier`, the multiplicative measure `mulMeasure` and the local gamma factor
`IsLocalGammaFactor`. The unramified $L$-factor is written out as the Euler factor
$(1 - \chi(\varpi) q^{-s})^{-1}$, and the $\varepsilon$-factor enters through the gamma factor
$\gamma = \varepsilon\,L(1 - s, \chi^{-1}) / L(s, \chi)$, the normalization of
`IsLocalEpsilonFactorAt`. A non-archimedean local field is Mathlib's
`IsNonarchimedeanLocalField`, a field with a valuative relation whose topology it induces,
locally compact and not discrete.
-/

/-- **Unramified local Tate integral and $\varepsilon$-factor over every non-archimedean local
field.** Let $F$ be a non-archimedean local field (`IsNonarchimedeanLocalField`), of any
characteristic, with valuation ring $\mathcal{O}_F$, uniformizer $\varpi \in F^\times$ (its
valuation generates the value group, `uniformizer F`) and finite residue field of cardinality
$q \ge 2$. The instance argument `TotallyDisconnectedSpace F` holds for every non-archimedean local
field, whose closed balls are clopen additive subgroups of a Hausdorff field; it is an argument
only because Mathlib does not infer it from `IsNonarchimedeanLocalField`, so it does not restrict
the fields covered. Let $\chi \colon F^\times \to \mathbb{C}^\times$ be an unramified continuous
quasicharacter, meaning $\chi(u) = 1$ for every unit $u$ of valuation $1$, with real exponent
$\sigma(\chi) = -\log \lvert \chi(\varpi) \rvert / \log q$. Fix an additive Haar measure $\mu$ on
$F$, its multiplicative measure $d^\times x$ = `mulMeasure μ`, and a nontrivial continuous unitary
additive character $\psi$ of $F$ of conductor exponent $c \in \mathbb{Z}$: $\psi$ is trivial on
$\varpi^{c}\mathcal{O}_F$ and nontrivial on $\varpi^{c-1}\mathcal{O}_F$. Write
$\Phi_0 = \mathbf{1}_{\mathcal{O}_F}$, $Z(\Phi, \chi, s)$ for the local zeta integral `localZeta`,
$L(s, \chi) = (1 - \chi(\varpi) q^{-s})^{-1}$ for the unramified local $L$-factor and
$\mathrm{vol}(\mathcal{O}_F^\times)$ for the $d^\times x$-measure of the elements of valuation $1$.
This lemma asserts:

1. $\mathrm{Re}(s) > -\sigma(\chi)$ exactly when $\lvert \chi(\varpi) q^{-s} \rvert < 1$, and for
   every such $s$

    $$Z(\Phi_0, \chi, s) = \mathrm{vol}(\mathcal{O}_F^\times)\,\sum_{n=0}^{\infty}
    \bigl(\chi(\varpi)\,q^{-s}\bigr)^n
    = \mathrm{vol}(\mathcal{O}_F^\times)\,(1 - \chi(\varpi)\,q^{-s})^{-1},$$

   the series converging to $Z(\Phi_0, \chi, s)$; in particular
   $Z(\Phi_0, \chi, s) = (1 - \chi(\varpi)\,q^{-s})^{-1}$ when
   $\mathrm{vol}(\mathcal{O}_F^\times) = 1$.
2. If $\mu$ is the self-dual additive Haar measure for $\psi$, meaning that the Fourier transform
   $\widehat{f}$ = `tateFourier ψ μ f` satisfies $\widehat{\widehat{f}}(x) = f(-x)$ for every test
   function $f$, then $\mu(\mathcal{O}_F) = q^{c/2}$ and
   $\widehat{\Phi_0} = q^{c/2}\,\mathbf{1}_{\varpi^{c}\mathcal{O}_F}$, and

    $$\varepsilon(s, \chi, \psi) = \chi(\varpi)^{-c}\,q^{c(s - 1/2)}$$

   in the following sense: at every $s$ with $\lvert \chi(\varpi) q^{-s} \rvert < 1$ and
   $\lvert \chi(\varpi)^{-1} q^{-(1-s)} \rvert < 1$, where both zeta integrals of the functional
   equation converge, the local gamma factor (`IsLocalGammaFactor`) is
   $\chi(\varpi)^{-c}\,q^{c(s - 1/2)}\,(1 - \chi(\varpi) q^{-s}) /
   (1 - \chi(\varpi)^{-1} q^{-(1-s)})$, and every entire function $\varepsilon$ for which
   $\varepsilon(s)\,(1 - \chi(\varpi) q^{-s}) / (1 - \chi(\varpi)^{-1} q^{-(1-s)})$ is the local
   gamma factor at each such $s$ equals $\chi(\varpi)^{-c}\,q^{c(s - 1/2)}$ at every
   $s \in \mathbb{C}$. In particular, when $\psi$ is unramified ($c = 0$),
   $\widehat{\Phi_0} = \Phi_0$ and $\varepsilon(s, \chi, \psi) = 1$.

Denominator condition: the geometric series converges absolutely exactly when
$\lvert \chi(\varpi) q^{-s} \rvert < 1$, which ensures $1 - \chi(\varpi) q^{-s} \ne 0$; the
denominator vanishes exactly at the poles $q^s = \chi(\varpi)$, and
$s \mapsto \mathrm{vol}(\mathcal{O}_F^\times)\,(1 - \chi(\varpi) q^{-s})^{-1}$ is meromorphic on
$\mathbb{C}$, so the rational formula continues $Z(\Phi_0, \chi, s)$ meromorphically to all of
$\mathbb{C}$.

Source: J. T. Tate, *Fourier analysis in number fields, and Hecke's zeta-functions*, in
*Algebraic Number Theory*, ed. J. W. S. Cassels and A. Fröhlich, Academic Press, 1967 (§2.5,
pp. 319–321); [D. Ramakrishnan and R. J. Valenza, *Fourier Analysis on Number Fields*
(§7.1, pp. 255–260)][ramakrishnan1999fourier]; [J. Tate, *Number theoretic background*
(§3.2)][tate1979number] (not read; unverified). -/
public theorem_wanted unramified_local_tate_zeta_of_isNonarchimedeanLocalField
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [TotallyDisconnectedSpace F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure]
    (ϖ : Fˣ) (_hϖ : valuation F (ϖ : F) = uniformizer F)
    (χ : Fˣ →* ℂˣ) (_hχ : Continuous χ) (_hunr : ∀ u : Fˣ, valuation F (u : F) = 1 → χ u = 1)
    (ψ : AddChar F ℂ) (_hψ : Continuous ψ) (_hψ₀ : ψ ≠ 1) (_hunitary : ∀ x, ‖ψ x‖ = 1)
    (c : ℤ) (_hc : ∀ x ∈ (ϖ ^ c) • (𝒪[F] : Set F), ψ x = 1)
    (_hc' : ∃ x ∈ (ϖ ^ (c - 1)) • (𝒪[F] : Set F), ψ x ≠ 1) :
    (∀ σ : ℝ, σ = -(Real.log ‖(χ ϖ : ℂ)‖ / Real.log (Nat.card 𝓀[F])) →
      ∀ s : ℂ, -σ < s.re ↔ ‖(χ ϖ : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) ∧
    (∀ s : ℂ, ‖(χ ϖ : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1 →
      HasSum (fun n : ℕ => ((mulMeasure μ).real {x : F | valuation F x = 1} : ℂ) *
          ((χ ϖ : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ n)
        (localZeta μ ((𝒪[F] : Set F).indicator 1) χ s) ∧
      localZeta μ ((𝒪[F] : Set F).indicator 1) χ s =
        ((mulMeasure μ).real {x : F | valuation F x = 1} : ℂ) *
          (1 - (χ ϖ : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s))⁻¹ ∧
      ((mulMeasure μ).real {x : F | valuation F x = 1} = 1 →
        localZeta μ ((𝒪[F] : Set F).indicator 1) χ s =
          (1 - (χ ϖ : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s))⁻¹)) ∧
    ((∀ f ∈ testSpace F, tateFourier ψ μ (tateFourier ψ μ f) = fun x => f (-x)) →
      μ.real (𝒪[F] : Set F) = (Nat.card 𝓀[F] : ℝ) ^ ((c : ℝ) / 2) ∧
      tateFourier ψ μ ((𝒪[F] : Set F).indicator 1) =
        ((ϖ ^ c) • (𝒪[F] : Set F)).indicator
          (fun _ => (((Nat.card 𝓀[F] : ℝ) ^ ((c : ℝ) / 2) : ℝ) : ℂ)) ∧
      (∀ s : ℂ, ‖(χ ϖ : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1 →
        ‖(χ ϖ : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ (-(1 - s))‖ < 1 →
        IsLocalGammaFactor μ ψ χ s
          ((χ ϖ : ℂ) ^ (-c) * (Nat.card 𝓀[F] : ℂ) ^ ((c : ℂ) * (s - 1 / 2)) *
            (1 - (χ ϖ : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)) /
            (1 - (χ ϖ : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ (-(1 - s))))) ∧
      (∀ ε : ℂ → ℂ, Differentiable ℂ ε →
        (∀ s : ℂ, ‖(χ ϖ : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1 →
          ‖(χ ϖ : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ (-(1 - s))‖ < 1 →
          IsLocalGammaFactor μ ψ χ s
            (ε s * (1 - (χ ϖ : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)) /
              (1 - (χ ϖ : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ (-(1 - s))))) →
        ∀ s : ℂ, ε s = (χ ϖ : ℂ) ^ (-c) * (Nat.card 𝓀[F] : ℂ) ^ ((c : ℂ) * (s - 1 / 2))) ∧
      (c = 0 →
        tateFourier ψ μ ((𝒪[F] : Set F).indicator 1) = (𝒪[F] : Set F).indicator 1 ∧
        (∀ s : ℂ, ‖(χ ϖ : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1 →
          ‖(χ ϖ : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ (-(1 - s))‖ < 1 →
          IsLocalGammaFactor μ ψ χ s
            ((1 - (χ ϖ : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)) /
              (1 - (χ ϖ : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ (-(1 - s))))) ∧
        (∀ ε : ℂ → ℂ, Differentiable ℂ ε →
          (∀ s : ℂ, ‖(χ ϖ : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1 →
            ‖(χ ϖ : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ (-(1 - s))‖ < 1 →
            IsLocalGammaFactor μ ψ χ s
              (ε s * (1 - (χ ϖ : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)) /
                (1 - (χ ϖ : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ (-(1 - s))))) →
          ∀ s : ℂ, ε s = 1))) ∧
    (∀ s : ℂ, (Summable fun n : ℕ => ‖((χ ϖ : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ n‖) ↔
      ‖(χ ϖ : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) ∧
    (∀ s : ℂ, ‖(χ ϖ : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1 →
      1 - (χ ϖ : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s) ≠ 0) ∧
    (∀ s : ℂ, 1 - (χ ϖ : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s) = 0 ↔
      (Nat.card 𝓀[F] : ℂ) ^ s = χ ϖ) ∧
    Meromorphic (fun s : ℂ => ((mulMeasure μ).real {x : F | valuation F x = 1} : ℂ) *
      (1 - (χ ϖ : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s))⁻¹)

end LanglandsTunnell.TateLocal
