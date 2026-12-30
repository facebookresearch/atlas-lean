/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.PacketPartition
public import MathlibExt.NumberTheory.SquarefreeBinomial.FactorWeights

/-!
# Divisors and the two orientations of a product

Use one square of factors for each of the three divisor sums. The twist
is zero off the prescribed set of products. Splitting the long sum at
the diagonal leaves two sums with the smaller factor first.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.QuotientPrimeStrip

open Finset Real
open scoped FourierTransform

variable {X L h : ℝ} {s : Finset ℕ} {N R : ℕ}

/-- Reciprocal character at frequency `h` with numerator scale `X²`,
extended by zero off the finite set `s`. -/
def twist (s : Finset ℕ) (X h : ℝ) (n : ℕ) : ℂ :=
  if n ∈ s then (𝐞 (h * X ^ 2 / n) : ℂ) else 0

/-- Two real weights on `[1,N]`, with the twist evaluated at their product index. -/
def productSum (s : Finset ℕ) (X h : ℝ) (N : ℕ) (A B : ℕ → ℝ) : ℂ :=
  ∑ d ∈ Icc 1 N, ∑ t ∈ Icc 1 N, (A d : ℂ) * (B t * twist s X h (d * t))

private lemma reindex (hs : s ⊆ Icc 1 N) (f : ℕ → ℕ → ℂ) :
    ∑ n ∈ s, ∑ x ∈ n.divisors, f x (n / x) =
      ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, if x * y ∈ s then f x y else 0 := by
  simp only [← sum_filter]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun v _ => ⟨v.2, v.1 / v.2⟩) (fun w _ => ⟨w.1 * w.2, w.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, x⟩ h
    obtain ⟨hn, hx⟩ := mem_sigma.mp h
    have hp := Nat.pos_of_mem_divisors hx
    have hle := (mem_Icc.mp (hs hn)).2
    have hdiv := Nat.div_pos (Nat.divisor_le hx) hp
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hp, (Nat.divisor_le hx).trans hle⟩, mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hdiv, (Nat.div_le_self _ _).trans hle⟩,
        (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hx)).symm ▸ hn⟩⟩
  · rintro ⟨x, y⟩ h
    have hn : x * y ∈ s := (mem_filter.mp (mem_sigma.mp h).2).2
    exact mem_sigma.mpr ⟨hn, Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,
      Nat.ne_of_gt (mem_Icc.mp (hs hn)).1⟩⟩
  · rintro ⟨n, x⟩ h
    simp only [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp h).2)]
  · rintro ⟨x, y⟩ h
    have hx : 0 < x := (mem_Icc.mp (mem_sigma.mp h).1).1
    simp only [Nat.mul_div_cancel_left y hx]
  · intros
    rfl

open scoped ArithmeticFunction

/-- Suppose `s ⊆ [1,N]` lies strictly above `R` and, for every `n > R`, `Λ n` is the sum of
`A m * log (n / m) - B m + C m * D (n / m)` over the divisors `m` of `n`. Then the twisted
von Mangoldt sum on `s` equals the product sum for `(A, log)` minus that for `(B, 1)` plus
that for `(C, D)`, all on `[1,N]²` with the same twist. -/
theorem split_twist (hs : s ⊆ Icc 1 N) (hr : ∀ n ∈ s, R < n)
    {A B C D : ℕ → ℝ} (hw : ∀ n > R, Λ n = ∑ m ∈ n.divisors,
      (A m * log (n / m : ℕ) - B m + C m * D (n / m))) :
    ∑ n ∈ s, (Λ n : ℂ) * (𝐞 (h * X ^ 2 / n) : ℂ) =
      productSum s X h N A (fun y => log y) - productSum s X h N B (fun _ => 1) +
        productSum s X h N C D := by
  let f (x y : ℕ) := ((A x : ℂ) * log y - B x + (C x : ℂ) * D y) *
    (𝐞 (h * X ^ 2 / (x * y : ℕ)) : ℂ)
  refine Eq.trans ?_ ((reindex hs f).trans ?_)
  · refine sum_congr rfl fun n hn => ?_
    rw [hw n (hr n hn), Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun x hx => ?_
    simp only [f, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hx), Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_mul]
  · unfold productSum
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    unfold f twist
    split <;> simp [add_mul, sub_mul, mul_assoc]

private lemma orientations (s : Finset ℕ) (X h : ℝ) (N : ℕ) (A B : ℕ → ℝ) :
    productSum s X h N A B =
      (∑ d ∈ Icc 1 N, ∑ t ∈ Icc 1 N, (B t : ℂ) * (A d * entry s X h 0 d t)) +
      ∑ d ∈ Icc 1 N, ∑ t ∈ Icc 1 N, (A t : ℂ) * (B d * entry s X h 1 d t) := by
  conv_rhs => rhs; rw [sum_comm]
  unfold productSum
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [entry, twist, Nat.mul_comm y x, Nat.cast_mul, Nat.add_zero, mul_comm (y : ℝ)]
  by_cases hxy : x ≤ y
  · simp [hxy, show ¬ y + 1 ≤ x by omega, mul_left_comm]
  · simp [hxy, show y + 1 ≤ x by omega]

/-- For a strip in `(X,X L²]`, assume `2 ≤ L ≤ R`, `42 ≤ R`, `X ≥ R^34` and `1 ≤ h ≤ R`.
If both real weights are bounded in absolute value by `L` on `[1,N]` and vanish at every index
at most `R`, the product sum has norm at most `2 (X / R) L^5 √R (1 + log N)` by `oriented_sum`
on the two sides of the diagonal. -/
theorem long_products (hs : Strip X L s) (hl : 2 ≤ L)
    (hlr : L ≤ R) (hr : 42 ≤ (R : ℝ)) (hx : (R : ℝ) ^ 34 ≤ X)
    (hh : 1 ≤ h) (hh' : h ≤ R)
    {A B : ℕ → ℝ} (ha : ∀ t ∈ Icc 1 N, |A t| ≤ L) (hb : ∀ d ∈ Icc 1 N, |B d| ≤ L)
    (hz : ∀ d ≤ R, A d = 0 ∧ B d = 0) :
    ‖productSum s X h N A B‖ ≤ 2 * (X / R * L ^ 5 * √R * (1 + log N)) := by
  have ah (t : ℕ) (ht : t ∈ Icc 1 N) : ‖(A t : ℂ)‖ ≤ L := by
    simpa using ha t ht
  have bh (t : ℕ) (ht : t ∈ Icc 1 N) : ‖(B t : ℂ)‖ ≤ L := by
    simpa using hb t ht
  rw [orientations, two_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (oriented_sum hs hl hlr hr hx hh hh' 0 bh ah (fun d hd => by simp [(hz d hd).1]))
    (oriented_sum hs hl hlr hr hx hh hh' 1 ah bh (fun d hd => by simp [(hz d hd).2])))

end MathlibExt.NumberTheory.QuotientPrimeStrip
