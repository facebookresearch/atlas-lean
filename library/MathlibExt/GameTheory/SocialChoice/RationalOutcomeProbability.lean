/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Fintype.Perm
import MathlibExt.Analysis.Fourier.BooleanCubeMajority
import MathlibExt.Combinatorics.OddFunctionsFourierWeight
import MathlibExt.GameTheory.SocialChoice.KalaiCondorcet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probability of a rational outcome for low-influence rules

An election between three alternatives is decided pair by pair with the same odd rule
`f : {-1, 1}^n → {-1, 1}`, and the `n` voters draw their rankings independently and uniformly. If
every voter has a small influence on `f`, the three social preferences avoid a cycle with
probability at most `3 / 4 + 3 / (2 * π) * arcsin (1 / 3) + ε`.

The theorem is due to E. Mossel, R. O'Donnell and K. Oleszkiewicz and is formalized here. This
formalization makes no claim of independence or priority.

## References

* [E. Mossel, R. O'Donnell and K. Oleszkiewicz, *Noise stability of functions with low influences:
  invariance and optimality* (Theorem 2.9)][mossel2010noise] (not read; unverified), Annals of
  Mathematics 171 (2010), 295–341, arXiv:math/0503503
* [R. O'Donnell, *Analysis of Boolean Functions* (Theorem 2.56 and
  Section 11.7)][odonnell2021boolean] (not read; unverified)
-/

public section

namespace BooleanCube

open scoped BigOperators

/-- **Probability of a rational outcome for low-influence rules.** Each of $n$ voters draws one of
the six strict rankings of three alternatives $a, b, c$, independently and uniformly at random. Let
$f : \{-1, 1\}^n \to \{-1, 1\}$ be odd: $f(-x) = -f(x)$ for all $x$. The social preferences on the
pairs $(a, b)$, $(b, c)$ and $(c, a)$ are the values of $f$ at the vectors whose $i$-th entry is $1$
if voter $i$ prefers the first alternative of the pair and $-1$ otherwise. The outcome is *rational*
if these preferences are not cyclic, that is, if the three values are not all equal.

For every $\varepsilon > 0$ there is $\tau > 0$ such that the following holds for every $n$ and
every odd $f$. The influence $\mathrm{Inf}_i(f)$ of each voter $i$ is the probability, for $x$
uniform on $\{-1, 1\}^n$, that flipping the $i$-th coordinate of $x$ changes $f(x)$. If
$\mathrm{Inf}_i(f) \le \tau$ for every $i$, then the probability of a rational outcome is at most

$$\frac34 + \frac{3}{2\pi} \arcsin\frac13 + \varepsilon.$$

In the Lean statement the Boolean values true and false stand for $1$ and $-1$, the alternatives are
$0, 1, 2$, and a ranking gives each alternative its position, smaller positions being preferred. For
$n = 0$ no $f$ is odd.

Source: [E. Mossel, R. O'Donnell and K. Oleszkiewicz, *Noise stability of functions with low
influences: invariance and optimality* (Theorem 2.9)][mossel2010noise] (not read; unverified);
[R. O'Donnell, *Analysis of Boolean Functions* (Theorem 2.56 and
Section 11.7)][odonnell2021boolean] (not read; unverified). -/
theorem probability_rational_outcome_le {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (n : ℕ) (f : BoolCube n → Bool), (∀ x, f (fun i => !x i) = !f x) →
      (∀ i, boolInfluence (cubeVal ∘ f) i =
        𝔼 x, if f (flipCoord x i) ≠ f x then (1 : ℝ) else 0) ∧
      ((∀ i, boolInfluence (cubeVal ∘ f) i ≤ τ) →
        (𝔼 profile : Fin n → Equiv.Perm (Fin 3),
          let ab := f (fun i => decide (profile i 0 < profile i 1))
          let bc := f (fun i => decide (profile i 1 < profile i 2))
          let ca := f (fun i => decide (profile i 2 < profile i 0))
          if ¬(ab = bc ∧ bc = ca) then (1 : ℝ) else 0) ≤
        3 / 4 + 3 / (2 * Real.pi) * Real.arcsin (1 / 3) + ε) := by
  obtain ⟨τ, hτ, stable⟩ := majority_is_stablest (ρ := 1 / 3) (by norm_num) (by norm_num)
    (show 0 < 4 / 3 * ε by positivity)
  refine ⟨τ, hτ, fun n f hodd => ⟨fun i => ?_, fun hinf => ?_⟩⟩
  · rw [boolInfluence_eq_expect_ite_ne fun x => by cases h : f x <;> simp [h]]
    refine Finset.expect_congr rfl fun x _ => ?_
    cases h : f (flipCoord x i) <;> cases h' : f x <;> norm_num [h, h']
  · obtain ⟨coeff, stab⟩ :=
      odd_fourier_weight_and_noise_stability n (cubeVal ∘ f) fun x => by simp [hodd]
    have mean : 𝔼 x, (cubeVal ∘ f) x = 0 := by
      simpa [boolFourierCoeff_eq_expect] using coeff ∅ (by simp)
    have bound := stable n (cubeVal ∘ f) (fun x => by simp) mean hinf
    -- Three preferences avoid a cycle exactly when some alternative wins both its contests.
    have winner (a b c : Bool) : ¬(a = b ∧ b = c) ↔
        (a = true ∧ c = false) ∨ (b = true ∧ a = false) ∨ (c = true ∧ b = false) := by
      decide +revert
    simp only [winner]
    rw [probability_condorcet_winner_eq_noiseStab, neg_div, stab,
      show 3 / (2 * Real.pi) = 3 / 4 * (2 / Real.pi) by ring]
    linarith

end BooleanCube
