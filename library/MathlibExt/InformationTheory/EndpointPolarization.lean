/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Strong polarization from a neighborhood of an endpoint

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.3, Lemma 16.5.16, pp. 337–338.
-/

@[expose] public section

namespace MathlibExt.InformationTheory.EndpointPolarization

/-- **Fair binary terminal probability.** Given a history $w$, a natural number $m$, and an event
$E$ on binary histories, draw $m$ independent fair bits, prepending each new bit to the history.
The result is the probability that $E$ holds at the end. Each extension has mass $2^{-m}$; at
$m=0$ the result is the indicator of $E(w)$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.3, Lemma 16.5.16, pp. 337–338 (finite fair-tree model). -/
noncomputable def fairChance (E : List Bool → Prop) : ℕ → List Bool → ℝ
  | 0, w => by classical exact if E w then 1 else 0
  | m + 1, w => (fairChance E m (false :: w) + fairChance E m (true :: w)) / 2

private theorem chance_le_one (E : List Bool → Prop) (m : ℕ) (w : List Bool) :
    fairChance E m w ≤ 1 := by
  induction m generalizing w with
  | zero => simp only [fairChance]; split <;> norm_num
  | succ m ih => rw [fairChance]; linarith [ih (false :: w), ih (true :: w)]

-- At least j/4 favored moves suffice: 2^j / c^k ≤ γ^(2j).
private theorem few_favors {γ x : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) {j k : ℕ}
    (hx : 0 ≤ x) (hlive : x * ((2 / γ ^ 2) ^ 4) ^ k ≤ 2 ^ j) (hbad : γ ^ (2 * j) < x) :
    4 * k < j := by
  by_contra! h
  have hR : 1 ≤ 2 / γ ^ 2 := (le_div_iff₀ (sq_pos_of_pos hγ)).2 (by
    nlinarith [mul_self_lt_mul_self hγ.le hγ₁])
  have hp := pow_le_pow_right₀ hR h
  rw [pow_mul] at hp
  have ht : γ ^ (2 * j) * (2 / γ ^ 2) ^ j = 2 ^ j := by
    rw [pow_mul, ← mul_pow]; field_simp
  have hlt := mul_lt_mul_of_pos_right hbad (show 0 < (2 / γ ^ 2) ^ j by positivity)
  rw [ht] at hlt
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hp hx).trans hlive)) hlt

private theorem weight_ge_one {j k : ℕ} (hk : 4 * k ≤ j) :
    1 ≤ (5 / 4 : ℝ) ^ j * (1 / 2 : ℝ) ^ k := by
  have h₁ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ (5 / 4) ^ 4) k
  have h₂ := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5 / 4) hk
  rw [pow_mul] at h₂
  rw [one_div_pow, ← div_eq_mul_one_div, le_div_iff₀ (by positivity)]
  simpa using h₁.trans h₂

private theorem low_tail (X : List Bool → ℝ) (τ γ : ℝ) (hτ : 0 < τ) (hγ : 0 < γ) (hγ₁ : γ < 1)
    (hn : ∀ w, 0 ≤ X w) (hm : ∀ w, X (false :: w) + X (true :: w) = 2 * X w)
    (hs : ∀ w, X w < τ → ∃ b : Bool, X (b :: w) ≤ X w / (2 / γ ^ 2) ^ 4)
    (j : ℕ) (E : List Bool → Prop) (hE : ∀ w, E w → γ ^ (2 * j) < X w) (h₀ : X [] ≤ 1) :
    fairChance E j [] ≤ X [] / τ + (15 / 16 : ℝ) ^ j := by
  let c := (2 / γ ^ 2) ^ 4
  have hc : 0 < c := by dsimp [c]; positivity
  have aux (m d k : ℕ) (w : List Bool) (hd : d + m = j) (hlive : X w * c ^ k ≤ 2 ^ d) :
      fairChance E m w ≤ X w / τ + (5 / 4 : ℝ) ^ j * (1 / 2 : ℝ) ^ k * (3 / 4 : ℝ) ^ m := by
    induction m generalizing d k w with
    | zero =>
      simp only [fairChance, pow_zero, mul_one]
      split_ifs with he
      · have hdk : d = j := by omega
        subst d
        have hw := weight_ge_one (few_favors hγ hγ₁ (hn w) hlive (hE w he)).le
        linarith [div_nonneg (hn w) hτ.le]
      · positivity [hn w]
    | succ m ih =>
      by_cases hit : τ ≤ X w
      · have ht : 1 ≤ X w / τ := (le_div_iff₀ hτ).2 (by simpa using hit)
        exact (chance_le_one E _ w).trans (ht.trans (le_add_of_nonneg_right (by positivity)))
      obtain ⟨b, hb⟩ := hs w (lt_of_not_ge hit)
      have hmean : X (b :: w) + X ((!b) :: w) = 2 * X w := by
        cases b <;> simpa [add_comm] using hm w
      have hv : X (b :: w) * c ^ (k + 1) ≤ 2 ^ (d + 1) := by
        rw [pow_succ, pow_succ]
        have hh := mul_le_mul_of_nonneg_right ((le_div_iff₀ hc).mp hb) (pow_nonneg hc.le k)
        nlinarith only [hh, hlive, show (0 : ℝ) ≤ 2 ^ d by positivity]
      have ho : X ((!b) :: w) * c ^ k ≤ 2 ^ (d + 1) := by
        rw [pow_succ]
        have hh := mul_le_mul_of_nonneg_right
          (show X ((!b) :: w) ≤ 2 * X w by linarith [hn (b :: w)]) (pow_nonneg hc.le k)
        linarith
      have h₁ := ih (d + 1) (k + 1) (b :: w) (by omega) hv
      have h₂ := ih (d + 1) k ((!b) :: w) (by omega) ho
      have hchance : fairChance E (m + 1) w =
          (fairChance E m (b :: w) + fairChance E m ((!b) :: w)) / 2 := by
        cases b <;> simp [fairChance, add_comm]
      rw [hchance, pow_succ (3 / 4 : ℝ)]
      rw [pow_succ] at h₁
      have hh := congrArg (fun a : ℝ ↦ a / τ) hmean
      simp only [add_div, mul_div_assoc] at hh
      linarith
  have H := aux j 0 0 [] (by simp) (by simpa using h₀)
  simpa only [pow_zero, mul_one, ← mul_pow, show (5 / 4 : ℝ) * (3 / 4) = 15 / 16 by norm_num]
    using H

/-- **Endpoint-to-strong polarization.** Assign a value $X(w)\in[0,1]$ to every binary history
$w$, with the value of each parent equal to the mean of its two children. Fix $0<\gamma<1$ and
$\tau>0$, and set $c=(2/\gamma^2)^4$. If $X(w)<\tau$, some child has value at most $X(w)/c$;
if $1-X(w)<\tau$, some child has distance from one at most $(1-X(w))/c$. Which child satisfies
these bounds may depend on $w$.

Suppose the root value is within $\lambda$ of zero or one. After $j$ independent fair draws, the
probability that the terminal value lies strictly between $\gamma^{2j}$ and $1-\gamma^{2j}$ is at
most $\lambda/\tau+(15/16)^j$. No additional condition is imposed in the middle of the interval.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.3, Lemmas 16.5.15–16.5.16, pp. 337–338. The source obtains
λ/τ+α₂^t for some α₂<1 after t/2 steps. Here t=2j, the contraction divisor (2/γ²)^4 is a
hypothesis and (15/16)^j is proved for a finite fair tree with no middle-region condition. -/
theorem endpoint_polarization (X : List Bool → ℝ) {γ τ lam : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (hr : ∀ w, X w ∈ Set.Icc 0 1)
    (hm : ∀ w, X (false :: w) + X (true :: w) = 2 * X w)
    (hl : ∀ w, X w < τ → ∃ b : Bool, X (b :: w) ≤ X w / (2 / γ ^ 2) ^ 4)
    (hu : ∀ w, 1 - X w < τ → ∃ b : Bool, 1 - X (b :: w) ≤ (1 - X w) / (2 / γ ^ 2) ^ 4)
    (hstart : X [] ≤ lam ∨ 1 - X [] ≤ lam) (j : ℕ) :
    fairChance (fun w ↦ X w ∈ Set.Ioo (γ ^ (2 * j)) (1 - γ ^ (2 * j))) j [] ≤
      lam / τ + (15 / 16 : ℝ) ^ j := by
  rcases hstart with h | h
  · exact (low_tail X τ γ hτ hγ hγ₁ (fun w ↦ (hr w).1) hm hl j _
      (fun _ hw ↦ hw.1) (hr []).2).trans (add_le_add_left (div_le_div_of_nonneg_right h hτ.le) _)
  · have hm' (w : List Bool) : (1 - X (false :: w)) + (1 - X (true :: w)) = 2 * (1 - X w) := by
      linarith [hm w]
    exact (low_tail (fun w ↦ 1 - X w) τ γ hτ hγ hγ₁ (fun w ↦ sub_nonneg.mpr (hr w).2) hm' hu j _
      (fun _ hw ↦ by have hh := hw.2; linarith) (by linarith [(hr []).1])).trans
      (add_le_add_left (div_le_div_of_nonneg_right h hτ.le) _)

end MathlibExt.InformationTheory.EndpointPolarization
