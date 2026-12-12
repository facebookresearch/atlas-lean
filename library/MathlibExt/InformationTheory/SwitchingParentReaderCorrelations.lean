/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Noisy readings of a switching two-parent oracle

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, two possible answering secrets, pp. 162–163; §3.5.4, pair moments, pp. 68–69.
Vadhan asks about an oracle choosing between two secrets. The algebraic identification result
here assumes the switching and reading error model.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.SwitchingParentReaderCorrelations
open Finset

/-- **Pair correlation along a switching-parent answer chain.** At informative
queries encode the reporting error and each intervening parent change as independent sign
multipliers. The means of the endpoint read errors multiply the intervening link means.
Here $t_i$ is the product of link means up to site $i$, and $i < j$ are the queried sites.
The ratio $t_j/t_i$ gives the intervening product when $t_i \ne 0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, two possible answering secrets, pp. 162–163; §3.5.4, pair moments, pp. 68–69.
Vadhan allows either of two secrets to answer. The stochastic path correlation is defined here.
-/
noncomputable def corr (a t : ℕ → ℝ) (i j : ℕ) := a i*a j*t j/t i

/-- **The first two correlation bands identify all interior readers and all longer pairs.**
At sites zero through $n$ assume at least four sites and strictly positive reading and link
means in both models. Compare adjacent and distance-two correlations. These determine
the squared interior reading strengths, hence the strengths themselves, and the link ratios
between interior sites. At each endpoint the product of the reading mean and the
incident link mean agrees between the two models. Equality of the bands is equivalent to
equality of all distinct-site correlations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, two possible answering secrets, pp. 162–163; §3.5.4, pair moments, pp. 68–69.
Vadhan asks about questions answered by two secrets. The two-band identification result proved
here is algebraic, given the correlation model. -/
theorem bands (n : ℕ) (many : 3 ≤ n) (a t b s : ℕ → ℝ)
    (pa : ∀ i, 0 < a i) (pt : ∀ i, 0 < t i) (pb : ∀ i, 0 < b i) (ps : ∀ i, 0 < s i) :
    let C := corr a t; let D := corr b s
    let short := (∀ i,i < n → C i (i+1)=D i (i+1)) ∧ (∀ i,i+2 ≤ n → C i (i+2)=D i (i+2))
    (short ↔ ∀ i j,i < j → j ≤ n → C i j=D i j) ∧
      (short → (∀ i,0 < i → i < n → a i=b i) ∧
        (∀ i,0 < i → i+1 < n → t (i+1)/t i=s (i+1)/s i) ∧
          a 0*(t 1/t 0)=b 0*(s 1/s 0) ∧ a n*(t n/t (n-1))=b n*(s n/s (n-1))) := by
  intro C D short
  have bridge (v u : ℕ → ℝ) (pos : ∀ i,0 < u i) i j k :
      corr v u i j*corr v u j k=v j^2*corr v u i k := by
    dsimp [corr]; field_simp [(pos i).ne',(pos j).ne']
  have mid (obs : short) i (lo : 0 < i) (hi : i < n) : a i=b i := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero lo.ne'
    have x := bridge a t pt j (j+1) (j+2); have y := bridge b s ps j (j+1) (j+2)
    change C j (j+1)*C (j+1) (j+2)=a (j+1)^2*C j (j+2) at x
    change D j (j+1)*D (j+1) (j+2)=b (j+1)^2*D j (j+2) at y
    rw [obs.1 j (by omega),obs.1 _ hi,obs.2 j (by omega)] at x
    have dn : D j (j+2)≠0 := (div_pos (mul_pos (mul_pos (pb j) (pb (j+2))) (ps (j+2))) (ps j)).ne'
    have z := mul_right_cancel₀ dn (x.symm.trans y)
    exact (pow_left_inj₀ (pa _).le (pb _).le (by decide : 2≠0)).mp z
  constructor
  · constructor
    · intro obs i j lt hn; induction j with
      | zero => omega
      | succ k ih =>
        by_cases eq : i=k; · subst k; exact obs.1 i (by omega)
        have u := bridge a t pt i k (k+1); have v := bridge b s ps i k (k+1)
        change C i k*C k (k+1)=a k^2*C i (k+1) at u
        change D i k*D k (k+1)=b k^2*D i (k+1) at v
        rw [ih (by omega) (by omega),obs.1 _ (by omega),mid obs k (by omega) (by omega)] at u
        exact mul_left_cancel₀ (pow_ne_zero 2 (pb k).ne') (u.symm.trans v)
    · intro all; exact ⟨fun i hi ↦ all _ _ (by omega) (by omega),fun i hi ↦ all _ _ (by omega) hi⟩
  · intro obs; refine ⟨mid obs,?_,?_,?_⟩
    · intro i lo hi; have x := obs.1 i (by omega); dsimp only [C,D,corr] at x
      rw [mid obs i lo (by omega),mid obs (i+1) (by omega) hi] at x
      apply mul_left_cancel₀ (mul_ne_zero (pb i).ne' (pb (i+1)).ne'); simpa [mul_div_assoc] using x
    · have x := obs.1 0 (by omega); dsimp only [C,D,corr] at x
      rw [mid obs 1 (by omega) (by omega)] at x
      apply mul_left_cancel₀ (pb 1).ne'; linear_combination x
    · have x := obs.1 (n-1) (by omega); rw [show n-1+1=n by omega] at x; dsimp only [C,D,corr] at x
      rw [mid obs (n-1) (by omega) (by omega)] at x
      apply mul_left_cancel₀ (pb (n-1)).ne'; linear_combination x

end MathlibExt.InformationTheory.SwitchingParentReaderCorrelations
