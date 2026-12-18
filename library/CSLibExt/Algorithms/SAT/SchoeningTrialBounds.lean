/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.SAT.SchoeningTrial

/-!
# Two bounds around one Schöning trial

`trial_success_eq_one_of_zero` shows that a `trial` over `n = 0` variables on a satisfiable
formula returns an assignment with probability one. `success_bound_le_two_thirds_mul_pow`
compares the explicit bound `1 / (3n + 1) * (k / (2 (k - 1)))^n * ((k - 1) / k)^(k - 3)`, for
`3 ≤ k` and `1 ≤ n`, with `2 / 3 * (k / (2 (k - 1)))^m` for every `m ≤ n`. The second form, with
`m` the number of variables of the formula, is the lower bound that Welzl's notes give for one
run of Schöning's procedure.

## References

- [E. Welzl, *Boolean Satisfiability—Combinatorics and Algorithms*
  (§7.2.1, pp. 152–153)][welzl2016boolean]
-/

public section

namespace Cslib.Logic.LegacyPL.CNF.Schoening

/-- **A Schöning trial over no variables succeeds surely.** Let $\varphi$ be a CNF formula, a
finite list of clauses, each a finite list of literals $(x, b)$ with a variable index
$x \in \mathbb{N}$ and a polarity $b \in \{\mathrm{true}, \mathrm{false}\}$. Assume that every
variable index occurring in $\varphi$ is less than $0$, that is, no literal occurs in $\varphi$,
and that $\varphi$ is satisfiable: some assignment
$v : \mathbb{N} \to \{\mathrm{true}, \mathrm{false}\}$ gives every clause of $\varphi$ a literal
$(x, b)$ with $v(x) = b$. One Schöning trial on $\varphi$ over $n = 0$ variables takes the only
assignment of no variables and allows no flip: it returns that assignment if it satisfies
$\varphi$, and no assignment otherwise. Then the trial returns an assignment with probability
one.

Source: derived here. -/
theorem trial_success_eq_one_of_zero {φ : CNF} (hsat : CNFSat φ)
    (hφ : ∀ c ∈ φ, ∀ l ∈ c, l.1 < 0) :
    (trial φ hφ).toOuterMeasure {o | o.isSome} = 1 := by
  obtain rfl : φ = [] := by
    obtain ⟨v, hv⟩ := hsat
    cases φ with
    | nil => rfl
    | cons c φ =>
        obtain ⟨x, b, hxb, -⟩ := hv c List.mem_cons_self
        exact absurd (hφ c List.mem_cons_self _ hxb) (Nat.not_lt_zero _)
  rw [PMF.toOuterMeasure_apply_eq_one_iff]
  intro o ho
  obtain ⟨a, -, ha⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
  have hwalk : walk [] hφ (3 * 0) a = PMF.pure (some a) := by
    rw [walk.eq_def]
    rfl
  rw [hwalk, PMF.mem_support_pure_iff] at ha
  simp [ha]

/-- **Comparison of the explicit Schöning bound with a two-thirds bound.** Let $k$, $n$ and $m$
be natural numbers with $k \ge 3$, $n \ge 1$ and $m \le n$. Then
$$\frac{1}{3n+1}\left(\frac{k}{2(k-1)}\right)^{n}\left(\frac{k-1}{k}\right)^{k-3}
\le \frac{2}{3}\left(\frac{k}{2(k-1)}\right)^{m}.$$

Source: derived here. -/
theorem success_bound_le_two_thirds_mul_pow {k n m : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n)
    (hmn : m ≤ n) :
    1 / (3 * n + 1 : ℝ) * ((k : ℝ) / (2 * ((k : ℝ) - 1))) ^ n * (((k : ℝ) - 1) / k) ^ (k - 3) ≤
      2 / 3 * ((k : ℝ) / (2 * ((k : ℝ) - 1))) ^ m := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set x : ℝ := (k : ℝ) / (2 * ((k : ℝ) - 1))
  set y : ℝ := ((k : ℝ) - 1) / k
  have hx₀ : 0 ≤ x := div_nonneg (by linarith) (by linarith)
  have hx₁ : x ≤ 1 := (div_le_one₀ (by linarith)).mpr (by linarith)
  have hy₀ : 0 ≤ y := div_nonneg (by linarith) (by linarith)
  have hy₁ : y ^ (k - 3) ≤ 1 := pow_le_one₀ hy₀ ((div_le_one₀ (by linarith)).mpr (by linarith))
  have hc₀ : 0 ≤ 1 / (3 * n + 1 : ℝ) := by positivity
  have hc : 1 / (3 * n + 1 : ℝ) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hxn₀ : 0 ≤ x ^ n := pow_nonneg hx₀ n
  calc 1 / (3 * n + 1 : ℝ) * x ^ n * y ^ (k - 3)
      ≤ 1 / (3 * n + 1 : ℝ) * x ^ n * 1 := mul_le_mul_of_nonneg_left hy₁ (mul_nonneg hc₀ hxn₀)
    _ = 1 / (3 * n + 1 : ℝ) * x ^ n := mul_one _
    _ ≤ 2 / 3 * x ^ m := mul_le_mul hc (pow_le_pow_of_le_one hx₀ hx₁ hmn) hxn₀ (by norm_num)

end Cslib.Logic.LegacyPL.CNF.Schoening
