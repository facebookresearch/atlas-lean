/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.AntitheticIntegralFeedback
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Logic.Relation

/-!
# Moments and Fano factors of the three-stage gene expression model

A gene switches on and off, makes mRNAs while it is on, and each mRNA makes proteins; mRNAs and
proteins decay. The statement below gives the moments of the invariant law of the numbers of
mRNAs and proteins, their Fano factors, and when the chain is irreducible or has transient states.

## Main declarations

* `WantedExt.Biology.ThreeStageGeneFanoFactorsWanted.three_stage_moments_and_fano_factors`.

## Conventions

The state is `(I, M, P) : Fin 2 × ℕ × ℕ`, with the gene state `I` read as the number `0` or `1`.
The chain is given by its jump rates `q x y`; the invariant law, the jump-and-hold realizations
and the jump chain are `IsStationaryLaw q` and `IsJumpHold q` of
`WantedExt.Biology.Biophysics.AntitheticIntegralFeedbackWanted`.

## References

* As stated on the repository page
  `moments-and-fano-factors-of-the-three-stage-gene-expression-model.md` in the folder
  `three-stage-model-of-protein-production/` of
  `graph/roadmap/Biology/systems-biology/gene-regulatory-network-dynamics/`, which credits
  [Philippe Robert, *Mathematical models of gene expression*][robert2019mathematical] (numbering
  as in arXiv:1905.02578: Section 2 (Propositions 2, 4 and 5) and the central limit theorem of
  Section 6) (not read; unverified).
-/

public section

open MeasureTheory
open WantedExt.Biology.Biophysics.AntitheticIntegralFeedbackWanted (IsJumpHold IsStationaryLaw)

namespace WantedExt.Biology.ThreeStageGeneFanoFactorsWanted

/-- **Moments and Fano factors of the three-stage gene expression model.** In the three-stage
model of protein production, a gene switches between an inactive state $I = 0$ and an active
state $I = 1$ at rates $k_+$ (from $0$ to $1$) and $k_-$ (from $1$ to $0$); while active it
produces mRNAs at rate $k_M$; each mRNA lives an exponential time of rate $\gamma_M$ and produces
proteins at rate $k_P$; each protein lives an exponential time of rate $\gamma_P$. The process
$(I, M, P)$ of the gene state and the numbers of mRNAs and proteins is read as the
continuous-time Markov chain on $\{0, 1\} \times \mathbb N^2$ with the jumps
$(0, m, p) \to (1, m, p)$ at rate $k_+$, $(1, m, p) \to (0, m, p)$ at rate $k_-$,
$(1, m, p) \to (1, m + 1, p)$ at rate $k_M$, $(i, m, p) \to (i, m - 1, p)$ at rate $\gamma_M m$,
$(i, m, p) \to (i, m, p + 1)$ at rate $k_P m$ and $(i, m, p) \to (i, m, p - 1)$ at rate
$\gamma_P p$; this reading is introduced here. Let
$k_+, k_M, \gamma_M, k_P, \gamma_P > 0$ and $k_- \ge 0$, and write
$\delta_+ = k_+ / (k_+ + k_-)$ and $\Lambda = k_+ + k_-$.

The repository page states that the chain has a unique invariant law, which has finite second
moments; that it is irreducible on $\{0, 1\} \times \mathbb N^2$ when $k_- > 0$; that when
$k_- = 0$ the states with $I = 0$ are transient; and that if $(I, M, P)$ has the invariant law,
then

$$
\mathbb E(I) = \delta_+, \qquad \mathbb E(M) = \delta_+ \frac{k_M}{\gamma_M}, \qquad
\mathbb E(P) = \delta_+ \frac{k_M k_P}{\gamma_M \gamma_P},
$$

$$
\frac{\mathrm{Var}(M)}{\mathbb E(M)} = 1 + (1 - \delta_+) \frac{k_M}{\Lambda + \gamma_M},
$$

$$
\frac{\mathrm{Var}(P)}{\mathbb E(P)} = 1 + \frac{k_P}{\gamma_M + \gamma_P}
  + (1 - \delta_+) \frac{k_M k_P}{\gamma_M + \gamma_P} \cdot
  \frac{\Lambda + \gamma_M + \gamma_P}{(\Lambda + \gamma_M)(\Lambda + \gamma_P)},
$$

so that the protein Fano factor $\mathrm{Var}(P) / \mathbb E(P)$ exceeds $1$, while for a
constitutively active gene ($k_- = 0$) the number of mRNAs has the Poisson law.

An invariant law is read as a probability law $\pi$ on the states such that every realization of
the chain by a jump chain and exponential holding times, with initial law $\pi$, does not explode
and has law $\pi$ at every time $t \ge 0$. Irreducibility is read as: every state can be reached
from every other by finitely many jumps of positive rate. A state $x$ is read as transient when
the jump chain started at $x$ visits $x$ only finitely often, almost surely. The moments are the
sums over the states of the counts, or their squares, weighted by $\pi$, a variance is the second
moment minus the square of the mean, and the Poisson law of the number of mRNAs is the one of mean
$k_M / \gamma_M$, the mean of $M$ when $k_- = 0$. This encoding is introduced here.

Source: as stated on the repository page
`moments-and-fano-factors-of-the-three-stage-gene-expression-model.md` in the folder
`three-stage-model-of-protein-production/` of
`graph/roadmap/Biology/systems-biology/gene-regulatory-network-dynamics/`, which credits
[Philippe Robert, *Mathematical models of gene expression*][robert2019mathematical] (numbering as in
arXiv:1905.02578: Section 2 (Propositions 2, 4 and 5) and the central limit theorem of
Section 6) (not read; unverified). -/
theorem_wanted three_stage_moments_and_fano_factors {kPlus kMinus kM γM kP γP : ℝ}
    (hkPlus : 0 < kPlus) (hkMinus : 0 ≤ kMinus) (hkM : 0 < kM) (hγM : 0 < γM) (hkP : 0 < kP)
    (hγP : 0 < γP) :
    let q : Fin 2 × ℕ × ℕ → Fin 2 × ℕ × ℕ → ℝ := fun x y =>
      (if x.1 = 0 ∧ y = (1, x.2) then kPlus else 0) +
      (if x.1 = 1 ∧ y = (0, x.2) then kMinus else 0) +
      (if x.1 = 1 ∧ y = (1, x.2.1 + 1, x.2.2) then kM else 0) +
      (if y = (x.1, x.2.1 - 1, x.2.2) then γM * x.2.1 else 0) +
      (if y = (x.1, x.2.1, x.2.2 + 1) then kP * x.2.1 else 0) +
      (if y = (x.1, x.2.1, x.2.2 - 1) then γP * x.2.2 else 0)
    let δ := kPlus / (kPlus + kMinus)
    let Λ := kPlus + kMinus
    (∃! π : Fin 2 × ℕ × ℕ → ℝ, IsStationaryLaw q π) ∧
    (0 < kMinus → ∀ x y : Fin 2 × ℕ × ℕ, Relation.ReflTransGen (fun a b => 0 < q a b) x y) ∧
    (kMinus = 0 → ∀ x : Fin 2 × ℕ × ℕ, x.1 = 0 →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → Fin 2 × ℕ × ℕ)
        (E : ℕ → Ω → ℝ), IsJumpHold q P Y E → (∀ᵐ ω ∂P, Y 0 ω = x) →
          ∀ᵐ ω ∂P, {n | Y n ω = x}.Finite) ∧
    ∀ π : Fin 2 × ℕ × ℕ → ℝ, IsStationaryLaw q π →
      let EM := ∑' x, π x * (x.2.1 : ℝ)
      let EP := ∑' x, π x * (x.2.2 : ℝ)
      Summable (fun x => π x * ((x.2.1 : ℝ) ^ 2 + (x.2.2 : ℝ) ^ 2)) ∧
      ∑' x, π x * ((x.1 : ℕ) : ℝ) = δ ∧
      EM = δ * kM / γM ∧
      EP = δ * (kM * kP) / (γM * γP) ∧
      ((∑' x, π x * (x.2.1 : ℝ) ^ 2) - EM ^ 2) / EM = 1 + (1 - δ) * kM / (Λ + γM) ∧
      ((∑' x, π x * (x.2.2 : ℝ) ^ 2) - EP ^ 2) / EP =
        1 + kP / (γM + γP) +
          (1 - δ) * (kM * kP / (γM + γP)) * ((Λ + γM + γP) / ((Λ + γM) * (Λ + γP))) ∧
      1 < ((∑' x, π x * (x.2.2 : ℝ) ^ 2) - EP ^ 2) / EP ∧
      (kMinus = 0 → ∀ m : ℕ,
        ∑' z : Fin 2 × ℕ, π (z.1, m, z.2) = Real.exp (-(kM / γM)) * (kM / γM) ^ m / m.factorial)

end WantedExt.Biology.ThreeStageGeneFanoFactorsWanted
