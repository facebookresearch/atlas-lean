/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BrierLoss
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The quadratic (Brier) scoring rule is strictly proper

A forecaster reports a probability distribution $p$ on a finite set of outcomes and is paid
$S(p, \omega)$ when the outcome $\omega$ occurs. The quadratic rule pays
$S(p, \omega) = 2 p(\omega) - \sum_{\omega'} p(\omega')^2$, and the Brier score is
$-\sum_{\omega'} (p(\omega') - \mathbf 1[\omega' = \omega])^2 = S(p, \omega) - 1$. Both reward
an honest report uniquely, whatever the forecaster believes. How large can the payments be? For
a report in the probability simplex the quadratic score lies in $[-1, 1]$, and with two outcomes
or more every value of $[-1, 1]$ is the score of some report.

* `quadraticRule_isStrictlyProper_and_range`: on a finite outcome set, the quadratic rule and the
  Brier score are strictly proper on the whole probability simplex; the quadratic score of every
  report in the simplex lies in $[-1, 1]$, and with two distinct outcomes $\omega \ne \omega'$
  every value of $[-1, 1]$ is the score $S(p, \omega)$ of a report $p$ in the simplex; and for
  real $a$ and $b > 0$, the rule $a + bS$ is strictly proper, its scores of reports in the
  simplex lie in $[a - b, a + b]$, and with two distinct outcomes every value of
  $[a - b, a + b]$ is a score.

**Reading.** With two outcomes or more, $[-1, 1]$ is exactly the set of quadratic scores of reports
in the simplex at a given outcome, and $[a - b, a + b]$ that of the rule $a + bS$; with a single
outcome the only report is the sure one, and its quadratic score is $1$ (tests).

## References

* G. W. Brier, *Verification of forecasts expressed in terms of probability*, Monthly Weather
  Review 78 (1950).
* T. Gneiting and A. E. Raftery, *Strictly proper scoring rules, prediction, and estimation*,
  Journal of the American Statistical Association 102 (2007).
* E. Friedman, P. Resnick and R. Sami, *Manipulation-resistant reputation systems*, in
  Algorithmic Game Theory, Cambridge University Press, 2007.
-/

@[expose] public section

namespace MathlibExt.GameTheory.ProperScoring

open MathlibExt.GameTheory.Regret (IsSimplex isSimplex_iff)

-- The quadratic score of a report in the simplex lies in `[-1, 1]`.
private theorem quadratic_mem_Icc {X : Type*} [Fintype X] {p : X → ℝ} (hp : IsSimplex p)
    (ω : X) : 2 * quadraticRule X p ω ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := (isSimplex_iff p).mp hp
  have hle : p ω ≤ 1 := by
    rw [← h1]
    exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ ω)
  have hsq : p ω ^ 2 ≤ ∑ j, p j ^ 2 :=
    Finset.single_le_sum (f := fun j => p j ^ 2) (fun j _ => sq_nonneg (p j))
      (Finset.mem_univ ω)
  -- the gaps `p j - p j ^ 2` are nonnegative
  have hgap : p ω - p ω ^ 2 ≤ ∑ j, (p j - p j ^ 2) := by
    refine Finset.single_le_sum (f := fun j => p j - p j ^ 2) (fun j _ => ?_)
      (Finset.mem_univ ω)
    have hj : p j ≤ 1 := by
      rw [← h1]
      exact Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_univ j)
    nlinarith [h0 j]
  rw [Finset.sum_sub_distrib, h1] at hgap
  simp only [quadraticRule]
  constructor <;> nlinarith [h0 ω]

-- The report putting `t` on `ω` and `1 - t` on `ω'` is in the simplex for `t ∈ [0, 1]`, and its
-- quadratic score at `ω` is `1 - 2 (1 - t) ^ 2`.
private theorem twoPoint {X : Type*} [Fintype X] [DecidableEq X] {ω ω' : X} (hne : ω ≠ ω')
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsSimplex (fun j => if j = ω then t else if j = ω' then 1 - t else 0) ∧
      2 * quadraticRule X (fun j => if j = ω then t else if j = ω' then 1 - t else 0) ω =
        1 - 2 * (1 - t) ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [isSimplex_iff]
    refine ⟨fun j => ?_, ?_⟩
    · split_ifs <;> linarith
    · rw [Fintype.sum_eq_add ω ω' hne (fun j hj => by simp [hj.1, hj.2])]
      simp [hne.symm]
  · simp only [quadraticRule, ite_true]
    rw [Fintype.sum_eq_add ω ω' hne (fun j hj => by simp [hj.1, hj.2])]
    simp only [ite_true, hne.symm, ite_false]
    ring

/-- **The quadratic rule and the Brier score are strictly proper on the whole probability simplex,
the quadratic scores of reports in the simplex lie in $[-1, 1]$, and every positive affine
transformation $a + bS$ is strictly proper with scores in $[a - b, a + b]$.** Let $\Omega$ be a
finite set of outcomes. A report is a function $p$ on $\Omega$; it is in the probability simplex
when $p \ge 0$ and $\sum_\omega p(\omega) = 1$. The quadratic rule pays
$S(p, \omega) = 2 p(\omega) - \sum_{\omega'} p(\omega')^2$ at the outcome $\omega$, and the
Brier score is $-\sum_{\omega'} (p(\omega') - \mathbf 1[\omega' = \omega])^2$. Then:

1. both rules are strictly proper: for every belief $q$ in the simplex, the expected score
   $\sum_\omega q(\omega) S(p, \omega)$ over reports $p$ in the simplex is largest at $p = q$
   and only there, and likewise for the Brier score;
2. for every report $p$ in the simplex and every outcome $\omega$, $-1 \le S(p, \omega) \le 1$;
3. for distinct outcomes $\omega \ne \omega'$ and every $s \in [-1, 1]$, some report $p$ in the
   simplex has $S(p, \omega) = s$;
4. for real $a$ and $b > 0$, the rule $a + bS$ is strictly proper, every report $p$ in the
   simplex has $a - b \le a + b S(p, \omega) \le a + b$, and for distinct outcomes
   $\omega \ne \omega'$ every $s \in [a - b, a + b]$ is the score $a + b S(p, \omega)$ of some
   report $p$ in the simplex.

Source: in substance, the strict propriety of the quadratic rule is in G. W. Brier,
*Verification of forecasts expressed in terms of probability*, Monthly Weather Review 78 (1950),
and in T. Gneiting and A. E. Raftery, *Strictly proper scoring rules, prediction, and
estimation*, Journal of the American Statistical Association 102 (2007); the ranges of the
scores are derived here, with their proofs. -/
theorem quadraticRule_isStrictlyProper_and_range (X : Type*) [Fintype X] [DecidableEq X] :
    let S : ScoringRule X := fun p ω => 2 * quadraticRule X p ω
    (IsStrictlyProper X S ∧ IsStrictlyProper X (fun p ω => -brierLoss p ω)) ∧
    (∀ p, IsSimplex p → ∀ ω, S p ω ∈ Set.Icc (-1 : ℝ) 1) ∧
    (∀ ω ω' : X, ω ≠ ω' → ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∃ p, IsSimplex p ∧ S p ω = s) ∧
    ∀ a b : ℝ, 0 < b →
      IsStrictlyProper X (fun p ω => a + b * S p ω) ∧
      (∀ p, IsSimplex p → ∀ ω, a + b * S p ω ∈ Set.Icc (a - b) (a + b)) ∧
      ∀ ω ω' : X, ω ≠ ω' → ∀ s ∈ Set.Icc (a - b) (a + b), ∃ p, IsSimplex p ∧ a + b * S p ω = s := by
  intro S
  have hq : IsStrictlyProper X (fun p ω => 2 * quadraticRule X p ω) := by
    simpa using (quadraticRule_isStrictlyProper X).affine (b := 2) (by norm_num) (fun _ => 0)
  -- with two distinct outcomes, every value in `[-1, 1]` is a quadratic score
  have hex : ∀ ω ω' : X, ω ≠ ω' → ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      ∃ p, IsSimplex p ∧ 2 * quadraticRule X p ω = s := by
    intro ω ω' hne s ⟨hs0, hs1⟩
    have hr0 : 0 ≤ (1 - s) / 2 := by linarith
    have hroot : Real.sqrt ((1 - s) / 2) ^ 2 = (1 - s) / 2 := Real.sq_sqrt hr0
    have hroot1 : Real.sqrt ((1 - s) / 2) ≤ 1 := by
      rw [Real.sqrt_le_one]
      linarith
    have hroot0 := Real.sqrt_nonneg ((1 - s) / 2)
    obtain ⟨h1, h2⟩ := twoPoint (X := X) hne (t := 1 - Real.sqrt ((1 - s) / 2)) (by linarith)
      (by linarith)
    refine ⟨_, h1, ?_⟩
    rw [h2]
    nlinarith [hroot]
  refine ⟨⟨hq, isStrictlyProper_neg_brierLoss X⟩, fun p hp ω => quadratic_mem_Icc hp ω, hex,
    fun a b hb => ⟨?_, ?_, ?_⟩⟩
  · have h := hq.affine hb (fun _ => a)
    have e : (fun (r : X → ℝ) (i : X) => b * (2 * quadraticRule X r i) + a) =
        fun p ω => a + b * (2 * quadraticRule X p ω) := by
      funext r i
      ring
    rwa [e] at h
  · intro p hp ω
    obtain ⟨h0, h1⟩ := quadratic_mem_Icc hp ω
    constructor <;> nlinarith
  · intro ω ω' hne s hs
    obtain ⟨hs0, hs1⟩ := hs
    obtain ⟨p, hp, hpe⟩ := hex ω ω' hne ((s - a) / b)
      ⟨by rw [le_div_iff₀ hb]; linarith, by rw [div_le_iff₀ hb]; linarith⟩
    refine ⟨p, hp, ?_⟩
    change a + b * (2 * quadraticRule X p ω) = s
    rw [hpe]
    field_simp
    ring

end MathlibExt.GameTheory.ProperScoring
