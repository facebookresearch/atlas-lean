/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# AMR 22, Problem 7040
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.CompletePartialOrder
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Analysis.AMR22Problem7040Wanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-022-7040`), CC BY 4.0. -/
open MeasureTheory Set

-- closed disc D(z,r) = {w | ‖w - z‖ ≤ r}
/-- The closed disc `{w | ‖w - z‖ ≤ r}` of radius `r` about `z`. -/
def closedDisc (z : ℂ) (r : ℝ) : Set ℂ :=
  {w : ℂ | ‖w - z‖ ≤ r}

-- admissible family of N disjoint discs of radius r contained in |z| ≤ 1/2
/-- The centers give `N` closed discs of radius `r`, each contained in `‖w‖ ≤ 1 / 2`, and the discs
with distinct indices are disjoint. -/
def IsAdmissibleCenters (N : ℕ) (r : ℝ) (centers : Fin N → ℂ) : Prop :=
  (∀ j : Fin N, ∀ w ∈ closedDisc (centers j) r, ‖w‖ ≤ (1 : ℝ) / 2) ∧
  (∀ i j : Fin N, i ≠ j → Disjoint (closedDisc (centers i) r) (closedDisc (centers j) r))

-- punctured domain Ω = {z | |z|<1} \ ⋃ D(z_j,r)
/-- The open unit disc with the `N` closed discs of radius `r` about `centers` removed. -/
def Omega (N : ℕ) (r : ℝ) (centers : Fin N → ℂ) : Set ℂ :=
  {z : ℂ | ‖z‖ < 1} \ Set.iUnion (fun j : Fin N => closedDisc (centers j) r)

-- harmonic on a set via mean-value property (nontrivial, uses h and s)
-- continuous and satisfies h(z) = (1/2π) ∫_0^{2π} h(z + r e^{iθ}) dθ
-- whenever the closed disc of radius r about z is contained in s
/-- A mean-value encoding of harmonicity on `s`: `h` is continuous on `s` and, for every `z ∈ s`
and `r > 0` with `closedDisc z r ⊆ s`, `h z` equals `1 / (2π)` times the integral of
`h (z + r e^{iθ})` over `θ` from `0` to `2π`. -/
def HarmonicOn (h : ℂ → ℝ) (s : Set ℂ) : Prop :=
  ContinuousOn h s ∧
  ∀ z ∈ s, ∀ r : ℝ, 0 < r → closedDisc z r ⊆ s →
    h z = (1 / (2 * Real.pi)) * ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
      h (z + (↑r : ℂ) * Complex.exp (Complex.I * (↑θ : ℂ)))

-- Dirichlet data: harmonic in Ω, =1 on |z|=1, =0 on the closed discs,
-- continuous up to |z|≤1
/-- `h` is `HarmonicOn` the domain `Omega N r centers`, equals `1` on the unit circle, equals `0` on
every removed closed disc, and is continuous on the closed unit disc. -/
def IsDirichletData (h : ℂ → ℝ) (N : ℕ) (r : ℝ) (centers : Fin N → ℂ) : Prop :=
  HarmonicOn h (Omega N r centers) ∧
  (∀ z : ℂ, ‖z‖ = 1 → h z = 1) ∧
  (∀ j : Fin N, ∀ w ∈ closedDisc (centers j) r, h w = 0) ∧
  ContinuousOn h {z : ℂ | ‖z‖ ≤ 1}

/-- Problem 7.40 as encoded: there is `δ > 0` such that for every `r` with `0 < r ≤ δ`, every `N`
with `N ≥ (⌊1 / r⌋₊ : ℝ) ^ (2 - δ)` (the natural floor of `1 / r`, cast to `ℝ`, raised to the
real power `2 - δ`), every admissible family of centers and every `h` with
`IsDirichletData h N r centers`, some index `j` has the unnormalized integral of
`h (centers j + 2 r e^{iθ})` over `θ` from `0` to `2π` at most `r ^ (2 + δ)`. -/
noncomputable def conjecture : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ r : ℝ, 0 < r → r ≤ δ →
      ∀ N : ℕ, (N : ℝ) ≥ Real.rpow (↑⌊1 / r⌋₊ : ℝ) (2 - δ) →
        ∀ centers : Fin N → ℂ, IsAdmissibleCenters N r centers →
          ∀ h : ℂ → ℝ, IsDirichletData h N r centers →
            ∃ j : Fin N,
              (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
                h (centers j + (↑(2 * r) : ℂ) * Complex.exp (Complex.I * (↑θ : ℂ)))) ≤
              Real.rpow r (2 + δ)

-- Carried source audit `UM-02307040-Q001` (see the Moved/ record).

/--
Resolved true: Problem 7.40 of Hayman-Lingham (arXiv:1809.07200v2) asks exactly the Lean
question: closed discs D(z_j,r) disjoint and contained in |z|<=1/2, h harmonic in Omega with h=1
on |z|=1 and h=0 on the discs, and asks for delta>0 with r<=delta and N>=[1/r]^(2-delta)
implying the integral of h(z_j+2re^{i theta}) over [0,2pi] is <= r^(2+delta) for at least one j.
Update 7.40 of the same book states it has been proved by Lewis and Wu. Lean matches clause by
clause (floor, endpoints r<=delta, existential j; mean-value HarmonicOn plus continuity on the
closed disc pins h uniquely by the maximum principle). Polarity holds. The Lewis-Wu paper itself
is paywalled and was not opened; the book update is the explicit maintained record, as accepted
for other moved AMR22 entries. This records external mathematics; no external Lean proof was
replayed or imported by this migration. Source: W. K. Hayman and E. F. Lingham, Research
Problems in Function Theory, Problem 7.40 and Update 7.40, https://arxiv.org/abs/1809.07200v2;
J. L. Lewis and J.-M. G. Wu, On conjectures of Arakelyan and Littlewood, J. Analyse Math. 50
(1988), 259-283, https://doi.org/10.1007/BF02796126. Moved from
`OpenConjectures/Analysis/AMR22Problem7040`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Analysis.AMR22Problem7040Wanted
