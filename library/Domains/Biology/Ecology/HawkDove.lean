/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReplicatorStability
public import Mathlib.LinearAlgebra.Matrix.Notation
import Domains.Biology.Ecology.BishopCannings
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Hawk–Dove game

In the Hawk–Dove game two contestants compete for a resource of value `V`. A Hawk escalates and
a Dove retreats from an escalated contest: two Hawks each win `V` or are injured at cost `C`
with even chances, a Hawk takes the resource from a Dove, and two Doves share it. With rows and
columns ordered Hawk, Dove, the row player's payoff matrix is
`A = [[(V - C) / 2, V], [0, V / 2]]` (`payoffMatrix V C`).

Write `E(q, p)` for the payoff `(q, 1 - q) · A (p, 1 - p)` of the mixed strategy that plays Hawk
with probability `q` against the one that plays Hawk with probability `p`. For all real `V`,
`C`, `p` and `q`, `E(q, p) = q (V - p C) / 2 + (1 - p) V / 2`, so
`E(q, p) - E(p, p) = (q - p)(V - p C) / 2`. When fights are cheap, `V ≥ C > 0`:

* against any `p < 1`, pure Hawk earns `(1 - p)(V - p C) / 2 > 0` more than `p` itself, so no
  `p < 1` is even a symmetric Nash equilibrium;
* against pure Hawk, every `q < 1` earns `(1 - q)(V - C) / 2 ≥ 0` less than Hawk itself, strictly
  when `V > C`; when `V = C` it earns as much, and against `q` Hawk then earns
  `C (1 - q)² / 2 > 0` more than `q` itself, which is the second ESS condition.

When fights are costly, `C > V > 0`, let `p* = V / C`, so that `0 < p* < 1` and `V - p* C = 0`:

* against `p*`, every `q` earns as much as `p*` itself, `E(q, p*) = E(p*, p*)`, and against every
  `q ≠ p*`, `p*` earns `E(p*, q) - E(q, q) = C (q - p*)² / 2 > 0` more than `q` itself, which is
  the second ESS condition, so `p*` is an ESS;
* since `p*` plays both strategies with positive probability, no other mixed strategy is an ESS,
  by the Bishop–Cannings theorem; in particular neither pure Hawk nor pure Dove is.

## Main definitions

* `payoffMatrix V C`: the Hawk–Dove payoff matrix `[[(V - C) / 2, V], [0, V / 2]]`, rows and
  columns ordered Hawk, Dove.

## Main results

* `isESS_iff_of_le`: for `C > 0`, `V ≥ C` and every real `p`, the vector `(p, 1 - p)` is an
  evolutionarily stable state of `payoffMatrix V C` (`Replicator.IsESS`) if and only if
  `p = 1`: pure Hawk is the only ESS.
* `isESS_iff_of_lt`: for `V > 0`, `C > V` and every real `p`, the vector `(p, 1 - p)` is an
  evolutionarily stable state of `payoffMatrix V C` if and only if `p = V / C`: the only ESS plays
  Hawk with probability `V / C`, and neither pure strategy is an ESS.

## Implementation notes

The ESS predicate is the matrix-game `MathlibExt.Biology.Dynamics.Replicator.IsESS` of
`Domains.Biology.Dynamics.ReplicatorStability`, which includes membership of the simplex, so
both theorems hold for every real `p`, both sides being false when `p` is outside `0 ≤ p ≤ 1`
(for `isESS_iff_of_lt`, because `0 < V / C < 1`). The forward direction of `isESS_iff_of_le` goes
through `IsESS.isNash`. In `isESS_iff_of_lt`, `(V / C, 1 - V / C)` is an ESS by the regular-ESS
criterion of Taylor and Jonker (`BishopCannings.isESS_of_regular`), and no other vector is one by
the Bishop–Cannings theorem (`BishopCannings.not_isESS_of_support_subset`), as both of its
coordinates are positive.

## References

* J. Maynard Smith, *Evolution and the Theory of Games*, Cambridge University Press (1982),
  Ch. 2.
* A. Laruelle, A. Rocha, C. Manini, J. I. López and E. Inarra, *Effects of heterogeneity on
  cancer: a game theory perspective*, Bull. Math. Biol. 85 (2023), Article 72, Sect. 3
  (homogeneous population), which states for this payoff matrix, with `v`, `c` for `V`, `C`
  and `c > v`, that `v / c` is the only ESS.
* D. T. Bishop and C. Cannings, *A generalized war of attrition*, J. Theor. Biol. 70 (1978),
  85–124.
* P. D. Taylor and L. B. Jonker, *Evolutionarily stable strategies and game dynamics*,
  Math. Biosci. 40 (1978), 145–156.
-/

@[expose] public section

namespace Domains.Biology.Ecology.HawkDove

open Matrix
open MathlibExt.Biology.Dynamics.Replicator (IsESS)

/-- **Hawk–Dove payoff matrix.** The row player's payoffs `[[(V - C) / 2, V], [0, V / 2]]` for
the value of the resource `V` and the cost of injury `C`, with rows and columns ordered Hawk
(index `0`), Dove (index `1`). The mixed strategy that plays Hawk with probability `p` is the
vector `(p, 1 - p)`.

Source: Maynard Smith (1982), Ch. 2. -/
noncomputable def payoffMatrix (V C : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(V - C) / 2, V; 0, V / 2]

-- For all real `V`, `C`, `q` and `p`, the payoff of `(q, 1 - q)` against `(p, 1 - p)` is
-- `q (V - p C) / 2 + (1 - p) V / 2`.
private lemma payoff_eq (V C q p : ℝ) :
    ![q, 1 - q] ⬝ᵥ payoffMatrix V C *ᵥ ![p, 1 - p] = q * (V - p * C) / 2 + (1 - p) * V / 2 := by
  simp [payoffMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

-- Every `q : Fin 2 → ℝ` whose coordinates sum to `1` is `(q 0, 1 - q 0)`.
private lemma eq_vecCons_of_sum_eq_one {q : Fin 2 → ℝ} (h : ∑ i, q i = 1) :
    q = ![q 0, 1 - q 0] := by
  rw [Fin.sum_univ_two] at h
  ext i
  fin_cases i
  · simp
  · simp
    linarith

/-- **Hawk–Dove game: pure Hawk is the only ESS when `V ≥ C > 0`.** Let `C > 0` and `V ≥ C`. For
every real `p`, the vector `(p, 1 - p)` is an evolutionarily stable state of the Hawk–Dove matrix
game (`Replicator.IsESS` for `payoffMatrix V C`) if and only if `p = 1` (pure Hawk). For
`0 ≤ p ≤ 1` the vector is the mixed strategy that plays Hawk with probability `p`; for other `p`
both sides are false, since `Replicator.IsESS` requires a mixed strategy.

Source: Maynard Smith (1982), Ch. 2, for the Hawk–Dove game and for pure Hawk being an ESS when
`V > C`. Derived here: the boundary case `V = C`, where Dove earns as much as Hawk against Hawk
and the second ESS condition decides, and the converse, that no other `p` is an ESS, both from
the identity `E(q, p) - E(p, p) = (q - p)(V - p C) / 2` for the payoff `E(q, p)` of `(q, 1 - q)`
against `(p, 1 - p)`. -/
theorem isESS_iff_of_le (V C : ℝ) (hC : 0 < C) (hCV : C ≤ V) (p : ℝ) :
    IsESS (payoffMatrix V C) ![p, 1 - p] ↔ p = 1 := by
  constructor
  · intro h
    have hp1 : p ≤ 1 := by
      have := h.1.1 1
      simp at this
      linarith
    by_contra hne
    have hlt : p < 1 := lt_of_le_of_ne hp1 hne
    -- Against `(p, 1 - p)`, pure Hawk earns `(1 - p)(V - p C) / 2 > 0` more than `(p, 1 - p)`,
    -- so `(p, 1 - p)` is not even a symmetric Nash equilibrium.
    have hN := h.isNash.2 ![1, 1 - 1]
      ⟨fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_two]⟩
    rw [payoff_eq, payoff_eq] at hN
    have hVp : 0 < V - p * C := by nlinarith
    nlinarith [mul_pos (sub_pos.2 hlt) hVp]
  · rintro rfl
    refine ⟨⟨fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_two]⟩, ?_⟩
    rintro q ⟨hq0, hq1⟩ hne
    obtain ⟨r, rfl⟩ : ∃ r, q = ![r, 1 - r] := ⟨q 0, eq_vecCons_of_sum_eq_one hq1⟩
    have hr1 : r ≤ 1 := by
      have := hq0 1
      simp at this
      linarith
    have hr : r < 1 := by
      refine lt_of_le_of_ne hr1 ?_
      rintro rfl
      exact hne rfl
    simp only [payoff_eq]
    rcases hCV.lt_or_eq with hlt | rfl
    · -- `V > C`: against Hawk, `(r, 1 - r)` earns `(1 - r)(V - C) / 2 > 0` less than Hawk.
      left
      nlinarith [mul_pos (sub_pos.2 hr) (sub_pos.2 hlt)]
    · -- `V = C`: it earns as much against Hawk, and `C (1 - r)² / 2 > 0` less against itself.
      right
      constructor
      · ring
      · nlinarith [mul_pos (mul_pos (sub_pos.2 hr) (sub_pos.2 hr)) hC]

/-- **Hawk–Dove game: the only ESS plays Hawk with probability `V / C` when `C > V > 0`.**
Let `V > 0` and `C > V`. For every real `p`, the vector `(p, 1 - p)` is an evolutionarily stable
state of the Hawk–Dove matrix game (`Replicator.IsESS` for `payoffMatrix V C`) if and only if
`p = V / C`; in particular neither pure Hawk (`p = 1`) nor pure Dove (`p = 0`) is an ESS. As
`0 < V / C < 1`, the ESS is the mixed strategy that plays Hawk with probability `V / C`; for `p`
outside `0 ≤ p ≤ 1` both sides are false, since `Replicator.IsESS` requires a mixed strategy.

Source: Maynard Smith (1982), Ch. 2, for the Hawk–Dove game. The statement is in Laruelle, Rocha,
Manini, López and Inarra (2023), Sect. 3, for this payoff matrix, attributed there to Maynard Smith
(1982). -/
theorem isESS_iff_of_lt (V C : ℝ) (hV : 0 < V) (hVC : V < C) (p : ℝ) :
    IsESS (payoffMatrix V C) ![p, 1 - p] ↔ p = V / C := by
  have hC : 0 < C := hV.trans hVC
  -- For `V > 0` and `C > V`, both coordinates of `(V / C, 1 - V / C)` are positive.
  have hpos : ∀ i, 0 < (![V / C, 1 - V / C] : Fin 2 → ℝ) i :=
    Fin.forall_fin_two.2 ⟨by simpa using div_pos hV hC, by simpa using (div_lt_one hC).2 hVC⟩
  -- For `C > V > 0`, `(V / C, 1 - V / C)` is a regular ESS: both pure strategies earn as much
  -- against it as it does itself, and `x · A x = -C x₀² / 2 < 0` for every `x = (x₀, -x₀) ≠ 0`.
  have hess : IsESS (payoffMatrix V C) ![V / C, 1 - V / C] := by
    refine BishopCannings.isESS_of_regular _ _ ⟨fun i => (hpos i).le, by simp [Fin.sum_univ_two]⟩
      (fun i _ => ?_) (fun j hj => absurd hj (hpos j).ne') (fun x hx hsum _ => ?_)
    · fin_cases i <;> simp [payoffMatrix, mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp <;>
        ring
    · have hx1 : x 1 = -x 0 := by
        rw [Fin.sum_univ_two] at hsum
        linarith
      have hx0 : x 0 ≠ 0 := fun h => hx (by ext i; fin_cases i <;> simp [h, hx1])
      have hxx : x ⬝ᵥ payoffMatrix V C *ᵥ x = -(C * x 0 ^ 2) / 2 := by
        simp [payoffMatrix, mulVec, dotProduct, Fin.sum_univ_two, hx1]
        ring
      rw [hxx]
      have : 0 < C * x 0 ^ 2 := by positivity
      linarith
  constructor
  · -- An ESS `(p, 1 - p)` is a mixed strategy, whose support lies inside that of the ESS
    -- `(V / C, 1 - V / C)`; by the Bishop–Cannings theorem it is that ESS.
    intro h
    by_contra hne
    exact BishopCannings.not_isESS_of_support_subset _ _ _ hess h.1
      (fun e => hne (by simpa using congr_fun e 0)) (fun i _ => hpos i) h
  · rintro rfl
    exact hess

end Domains.Biology.Ecology.HawkDove
