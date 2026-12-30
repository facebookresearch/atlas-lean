/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith

/-! # The saddle phase for Zudilin's derivative forms -/

@[expose] public section

noncomputable section

open Complex Finset

namespace DerivativePhase

/-- **Parameters for the phase of order two.** For an odd integer $q\ge 7$, take positive
integers $\eta_0,\ldots,\eta_q$ with $\eta_1\le\cdots\le\eta_q<\eta_0/2$.

Source: W. Zudilin, "Arithmetic of linear forms involving odd zeta values", Journal de Théorie
des Nombres de Bordeaux 16 (2004), 251–291, doi:10.5802/jtnb.447, arXiv:math/0206176v2,
§8, phase definition between (8.13) and Lemma 20 (not read; unverified). -/
structure Parameters (q : ℕ) where
  /-- Lower bound on the last index. -/
  length : 7 ≤ q
  /-- The last index is odd. -/
  odd : Odd q
  /-- The distinguished parameter and the ordered tail. -/
  η : Fin (q + 1) → ℕ
  /-- Every parameter is positive. -/
  pos : ∀ j, 0 < η j
  /-- The parameters from index one onwards are nondecreasing. -/
  ordered : MonotoneOn η (Set.Ici 1)
  /-- Twice the last entry is strictly smaller than the distinguished parameter. -/
  last : 2 * η (Fin.last q) < η 0

variable {q : ℕ} (a : Parameters q)

/-- **Domain of the saddle phase.** Remove the closed real rays ending at
$\eta_0-\eta_1$ on the left and beginning at $\eta_0$ on the right. All nonreal points
are included.

Source: W. Zudilin, "Arithmetic of linear forms involving odd zeta values", Journal de Théorie
des Nombres de Bordeaux 16 (2004), 251–291, doi:10.5802/jtnb.447, arXiv:math/0206176v2,
§8, phase definition between (8.13) and Lemma 20 (not read; unverified). -/
def domain : Set ℂ :=
  {z | z.im = 0 → (a.η 0 : ℝ) - a.η 1 < z.re ∧ z.re < a.η 0}

/-- The two boundary logarithms detect the domain, by `Complex.mem_slitPlane_iff`.
The slit plane excludes the nonpositive real axis. -/
lemma mem_domain_iff (z : ℂ) : z ∈ domain a ↔
    (a.η 0 : ℂ) - z ∈ slitPlane ∧ z - a.η 0 + a.η 1 ∈ slitPlane := by
  by_cases hz : z.im = 0
  · simp only [domain, Set.mem_ofPred_eq, hz, true_implies, mem_slitPlane_iff, sub_re, add_re,
      sub_im, add_im, natCast_re, natCast_im, sub_zero, add_zero, ne_eq, not_true_eq_false,
      or_false]
    constructor <;> intro h <;> constructor <;> linarith
  · simp [domain, mem_slitPlane_iff, hz]

/-- **Saddle phase for Zudilin’s derivative forms.** For the parameters of order two and
$z$ off the closed real rays $(-\infty,\eta_0-\eta_1]$ and $[\eta_0,\infty)$, put

$$
\begin{aligned}
f_0(z)={}&3\eta_0\log(\eta_0-z)\\
&+\sum_{j=1}^q\bigl(\eta_j\log(z-\eta_j)-(\eta_0-\eta_j)\log(z-\eta_0+\eta_j)\bigr)\\
&-2\sum_{j=1}^3\eta_j\log\eta_j
+\sum_{j=4}^q(\eta_0-2\eta_j)\log(\eta_0-2\eta_j).
\end{aligned}
$$

Use the principal logarithm on the slit plane, agreeing with the natural logarithm on
positive reals. The bounds $q\ge 7$ ensure that the indices $1,3,4$ do not wrap around.

Source: W. Zudilin, "Arithmetic of linear forms involving odd zeta values", Journal de Théorie
des Nombres de Bordeaux 16 (2004), 251–291, doi:10.5802/jtnb.447, arXiv:math/0206176v2,
§8, phase definition between (8.13) and Lemma 20 (not read; unverified). -/
def phase (z : domain a) : ℂ :=
  3 * (a.η 0 : ℂ) * log ((a.η 0 : ℂ) - z.val) +
    (∑ j ∈ Icc 1 (Fin.last q), ((a.η j : ℂ) * log (z.val - a.η j) -
      ((a.η 0 : ℂ) - a.η j) * log (z.val - a.η 0 + a.η j))) -
    2 * (∑ j ∈ Icc (1 : Fin (q + 1)) 3, (a.η j : ℂ) * log (a.η j)) +
    ∑ j ∈ Icc 4 (Fin.last q),
      ((a.η 0 : ℂ) - 2 * a.η j) * log ((a.η 0 : ℂ) - 2 * a.η j)

/-- All logarithm arguments of the phase lie in the slit plane. This holds for both
constant arguments at every index from one to $q$. On the positive real axis the principal
logarithm agrees with the real logarithm by `Complex.ofReal_log`. -/
lemma branches (z : domain a) :
    (a.η 0 : ℂ) - z.val ∈ slitPlane ∧
    (∀ j ∈ Icc 1 (Fin.last q), z.val - a.η j ∈ slitPlane ∧
      z.val - a.η 0 + a.η j ∈ slitPlane ∧ (a.η j : ℂ) ∈ slitPlane ∧
      (a.η 0 : ℂ) - 2 * a.η j ∈ slitPlane) ∧
    ∀ r : ℝ, 0 < r → log (r : ℂ) = (Real.log r : ℂ) := by
  refine ⟨((mem_domain_iff a _).mp z.property).1, ?_, fun _ hr ↦ (ofReal_log hr.le).symm⟩
  intro j hj
  obtain ⟨h₁, hq⟩ := mem_Icc.mp hj
  have lo : (a.η 1 : ℝ) ≤ a.η j := by
    exact_mod_cast a.ordered (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h₁) h₁
  have hi : 2 * (a.η j : ℝ) < a.η 0 := by
    have hle := a.ordered (Set.mem_Ici.mpr h₁) (Set.mem_Ici.mpr (h₁.trans hq)) hq
    exact_mod_cast (Nat.mul_le_mul_left 2 hle).trans_lt a.last
  refine ⟨?_, ?_, natCast_mem_slitPlane.mpr (a.pos j).ne', ?_⟩
  · by_cases hz : z.val.im = 0
    · apply mem_slitPlane_iff.mpr
      left
      simp only [sub_re, natCast_re]
      linarith [(z.property hz).1]
    · exact mem_slitPlane_iff.mpr (.inr (by simpa using hz))
  · by_cases hz : z.val.im = 0
    · apply mem_slitPlane_iff.mpr
      left
      simp only [add_re, sub_re, natCast_re]
      linarith [(z.property hz).1]
    · exact mem_slitPlane_iff.mpr (.inr (by simpa using hz))
  · exact mem_slitPlane_iff.mpr (.inl (by simp [hi]))

/-- The two constant sums in the phase can be evaluated in $\mathbb R$. The logarithms
of their positive arguments agree with `Real.log` by `Complex.ofReal_log`. -/
lemma phase_eq_real_constants (z : domain a) : phase a z =
    3 * (a.η 0 : ℂ) * log ((a.η 0 : ℂ) - z.val) +
      (∑ j ∈ Icc 1 (Fin.last q), ((a.η j : ℂ) * log (z.val - a.η j) -
        ((a.η 0 : ℂ) - a.η j) * log (z.val - a.η 0 + a.η j))) -
      2 * ↑(∑ j ∈ Icc (1 : Fin (q + 1)) 3, (a.η j : ℝ) * Real.log (a.η j)) +
      ↑(∑ j ∈ Icc 4 (Fin.last q),
        ((a.η 0 : ℝ) - 2 * a.η j) * Real.log ((a.η 0 : ℝ) - 2 * a.η j)) := by
  simp only [phase, ofReal_sum, ofReal_mul, ofReal_sub, ofReal_ofNat, ofReal_natCast, natCast_log]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  have h₁ : (1 : Fin (q + 1)) ≤ 4 := by
    have := a.length
    change 1 % (q + 1) ≤ 4 % (q + 1)
    rw [Nat.mod_eq_of_lt (show 1 < q + 1 by omega), Nat.mod_eq_of_lt (show 4 < q + 1 by omega)]
    decide
  have hj' := mem_Icc.mpr ⟨h₁.trans (mem_Icc.mp hj).1, (mem_Icc.mp hj).2⟩
  have hp : 0 < (a.η 0 : ℝ) - 2 * a.η j := by
    apply ofReal_mem_slitPlane.mp
    simpa only [ofReal_sub, ofReal_mul, ofReal_ofNat, ofReal_natCast] using
      ((branches a z).2.1 j hj').2.2.2
  rw [← (branches a z).2.2 _ hp, ofReal_sub, ofReal_mul, ofReal_ofNat, ofReal_natCast,
    ofReal_natCast]

end DerivativePhase
