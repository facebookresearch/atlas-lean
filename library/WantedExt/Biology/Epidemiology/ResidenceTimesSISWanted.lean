/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Domains.Biology.Epidemiology.ResidenceTimesSIS
public import Domains.Biology.Epidemiology.MultilayerSISThreshold.Model

/-!
# Thresholds for the residence-times SIS model

The global threshold uses the contact matrix, not the residence matrix. The patch thresholds
apply even when the contact matrix is reducible.
-/

public section

namespace Domains.Biology.Epidemiology.ResidenceTimesSIS

open Matrix Set Filter Topology
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0)
open MetaMathlibExt.Matrix (IsSupportIrreducible)
open WantedExt.Biology.MultilayerSISThresholdWanted (Solution Stable GloballyAsymptoticallyStable)

/-- **Global dynamics of the residence-times SIS patch model.** In a nonempty finite set of
patches let recruitment $b_i$ and mortality $d_i$ be positive, recovery $γ_i$ and risk $β_i$
nonnegative, and $P$ a nonnegative matrix of residence fractions with unit row sums and no
zero column. Put $N=b/d$, $δ=d+γ$, $C=P\,\mathrm{diag}(β/(P^T N))P^T$ with componentwise
division, and $R_0=ρ(\mathrm{diag}(N)C\,\mathrm{diag}(δ)^{-1})$, where $ρ$ is spectral radius.
Consider $I'_i=(N_i-I_i)(CI)_i-δ_i I_i$ on $D=[0,N]$.

If every group can reach every other along positive entries of $C$ (allowing paths of length
zero), zero is globally asymptotically stable on $D$ for $R_0≤1$. For $R_0>1$ it is unstable
and there is a unique strictly positive equilibrium in $D$, globally asymptotically stable on
$D$ minus zero. Global asymptotic stability means Lyapunov stability and attraction of all
forward solutions from the indicated set. Zero is excluded from endemic attraction because
it is itself an equilibrium.

Without any connectivity assumption, for each $i$ with $β_i>0$ let $R_i(P)$ be the patch
reproduction number weighted by residence times and resident shares. If $R_i(P)>1$, every
forward solution from $D$ with infection in group $i$ at some nonnegative time eventually
has $I_i$ bounded below by a positive constant. This excludes exactly the paths on which that
group never has infection. If nobody else uses any destination visited by $i$ and $R_i(P)<1$,
then $I_i$ tends to zero. The risk ratios in $R_i(P)$ are undefined at $β_i=0$.

Source: [D. Bichara, Y. Kang, C. Castillo-Chavez, R. Horan and C. Perrings,
*SIS and SIR epidemic models under virtual dispersal* (Section 2, Theorems 2.1–2.2 and the
appendix on the basic reproduction number) (not read; unverified)][bichara2015virtual].
The connectivity condition here is on shared exposure, not on travel alone. -/
theorem_wanted global_dynamics {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (P : Matrix ι ι ℝ) (b d γ β : ι → ℝ) (hb : ∀ i, 0 < b i) (hd : ∀ i, 0 < d i)
    (hγ : ∀ i, 0 ≤ γ i) (hβ : ∀ j, 0 ≤ β j) (hcol : ∀ j, ∃ i, 0 < P i j)
    (hrow : P ∈ rowStochastic ℝ ι) :
    let N := b / d
    let δ := d + γ
    let C := residenceContact P N β
    let R := R0 (diagonal N * C) (diagonal δ)
    let f := infectedField P N β δ
    let D := Icc 0 N
    (IsSupportIrreducible C →
      (R ≤ 1 → GloballyAsymptoticallyStable f D 0) ∧
      (1 < R → ¬ Stable f D 0 ∧
        ∃ e : ι → ℝ, (∀ i, 0 < e i) ∧ GloballyAsymptoticallyStable f (D \ {0}) e ∧
          ∀ z ∈ D, (∀ i, 0 < z i) → f z = 0 → z = e)) ∧
    ∀ i, 0 < β i → ∀ I : ℝ → ι → ℝ, Solution f I → I 0 ∈ D →
      (1 < patchReproductionNumber P N β δ i → (∃ t ≥ 0, 0 < I t i) →
        ∃ c > 0, ∀ᶠ t in atTop, c ≤ I t i) ∧
      ((∀ j, 0 < P i j → ∀ k, k ≠ i → P k j = 0) → patchReproductionNumber P N β δ i < 1 →
        Tendsto (fun t => I t i) atTop (𝓝 0))

end Domains.Biology.Epidemiology.ResidenceTimesSIS
