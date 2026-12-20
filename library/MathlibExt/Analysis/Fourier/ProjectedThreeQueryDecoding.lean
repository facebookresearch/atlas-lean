/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Fourier.ProjectedThreeQuery
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
-- `ProjectedThreeQuery` defines `coefficient` through a sign and a Walsh character that it keeps
-- private. Only `coefficient_eq_expect` below reads them; every other result uses the public
-- `bitSign` and `walsh` of this file.
import all MathlibExt.Analysis.Fourier.ProjectedThreeQuery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parseval's identity and Fourier decoding for the projected three-query test

For a sign table `f` on `I → Bool`, with Walsh coefficients `f̂(S)` as in
`BooleanAnalysis.ProjectedTest.coefficient`:

* Parseval's identity: `∑_S f̂(S)² = 1` (`sum_coefficient_sq`);
* folded tables (`f (¬x) = ¬f x`) have `f̂(∅) = 0` (`coefficient_empty_of_folded`);
* the decoding weights `P(a) = ∑_{S ∋ a} f̂(S)² / |S|` sum to `∑_S f̂(S)² - f̂(∅)²`
  (`sum_decodeWeight`), hence to `1` for a folded table by the two facts above, so they then
  form a probability distribution on labels;
* for tables `f` on `I → Bool` and `g` on `J → Bool` with `ĝ(∅) = 0` and a map `h : I → J`, the
  probability that labels drawn from the decoding weights `P` of `f` and `Q` of `g` agree under `h`
  satisfies `∑_a P(a) Q(h a) ≥ 4ρ X²` when `X = ∑_{S ≠ ∅} (1 - 2ρ)^|S| f̂(S)² ĝ(h₂(S)) ≥ 0` and
  `0 < ρ ≤ 1/2`, where `h₂(S)` is the odd-fiber image of `S` (`decode_agreement_ge`).

Together with the bias formula `BooleanAnalysis.ProjectedTest.folded_bound`, this turns a test
that accepts with probability `1/2 + δ` into labelings that agree with probability `≥ 16ρδ²`.

The definition of `coefficient` uses a sign and a Walsh character that its file keeps private, so
this file imports it with `import all`; the single lemma `coefficient_eq_expect` restates the
coefficient through the public `bitSign` and `walsh`, and everything else is proved from it.

Source: J. Håstad, "Some optimal inapproximability results", Journal of the ACM 48 (2001),
798-859, Lemma 5.3 and the proof of Lemma 5.2 (decoding by the Fourier weights, used in Theorem
5.4); S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University
Press 2009, §22.5, Lemma 22.17.
-/

@[expose] public section

namespace BooleanAnalysis.ProjectedTest.Decoding

open Finset
open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Sign of a bit.** `true` stands for `1` and `false` for `-1`. -/
def bitSign (K : Type*) [Ring K] (b : Bool) : K := if b then 1 else -1

/-- **Walsh character.** For `S ⊆ I` and `x : I → Bool`, the product `∏_{i ∈ S} bitSign (x i)`
of the signs of the coordinates of `x` in `S`. -/
def walsh (K : Type*) [CommRing K] (S : Finset I) (x : I → Bool) : K := ∏ i ∈ S, bitSign K (x i)

omit [Fintype J] [DecidableEq J] in
/-- **The Walsh coefficient as an average.** `f̂(S) = 𝔼_x bitSign (f x) · walsh S x`. This is
the only statement of the file that unfolds `coefficient`. -/
theorem coefficient_eq_expect (f : (I → Bool) → Bool) (S : Finset I) :
    coefficient K f S = 𝔼 x, bitSign K (f x) * walsh K S x := by
  unfold coefficient chi sign
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **A sign squares to one.** `bitSign b · bitSign b = 1`. -/
theorem bitSign_mul_self (b : Bool) : bitSign K b * bitSign K b = 1 := by
  cases b <;> simp [bitSign]

omit [Fintype J] [DecidableEq I] [DecidableEq J] [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Orthogonality of the Walsh characters in the inputs.**
`∑_{S ⊆ I} walsh S x · walsh S y` is `2^|I|` if `x = y` and `0` otherwise. -/
theorem sum_walsh_mul_walsh (x y : I → Bool) :
    (∑ S : Finset I, walsh K S x * walsh K S y) =
      if x = y then (2 : K) ^ Fintype.card I else 0 := by
  have h1 : (∑ S : Finset I, walsh K S x * walsh K S y) =
      ∏ i, (1 + bitSign K (x i) * bitSign K (y i)) := by
    rw [prod_one_add, powerset_univ]; apply sum_congr rfl; intro S _
    simp only [walsh, prod_mul_distrib]
  rw [h1]
  split_ifs with hxy
  · subst hxy; simp only [bitSign_mul_self]; norm_num [prod_const, card_univ]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    apply prod_eq_zero (mem_univ i)
    revert hi; cases x i <;> cases y i <;> simp [bitSign]

omit [Fintype J] [DecidableEq J] in
/-- **Parseval's identity for sign tables.** For every `f : (I → Bool) → Bool`, the Walsh
coefficients satisfy `∑_{S ⊆ I} f̂(S)² = 1`. -/
theorem sum_coefficient_sq (f : (I → Bool) → Bool) :
    ∑ S : Finset I, coefficient K f S ^ 2 = 1 := by
  have hc : ((Fintype.card (I → Bool) : ℕ) : K) = (2 : K) ^ Fintype.card I := by simp
  have step : ∀ S : Finset I, coefficient K f S ^ 2 =
      𝔼 x, 𝔼 y, bitSign K (f x) * bitSign K (f y) * (walsh K S x * walsh K S y) := by
    intro S
    rw [sq, coefficient_eq_expect, expect_mul_expect]
    apply expect_congr rfl; intro x _; apply expect_congr rfl; intro y _; ring
  simp_rw [step]
  simp_rw [← expect_sum_comm, ← mul_sum, sum_walsh_mul_walsh, mul_ite, mul_zero]
  have inner : ∀ x : I → Bool, (𝔼 y, if x = y then bitSign K (f x) * bitSign K (f y) *
      (2 : K) ^ Fintype.card I else 0) = 1 := by
    intro x
    rw [Fintype.expect_eq_sum_div_card, sum_ite_eq, ite_eq_left (mem_univ _), bitSign_mul_self,
      one_mul, hc, div_self (by positivity)]
  simp_rw [inner]; simp

omit [Fintype J] [DecidableEq J] in
/-- **Folded tables have no constant term.** If `f (¬x) = ¬f x` for every `x`, then
`f̂(∅) = 0`. -/
theorem coefficient_empty_of_folded (f : (I → Bool) → Bool)
    (fold : ∀ x, f (fun i ↦ !(x i)) = !(f x)) : coefficient K f ∅ = 0 := by
  let e : (I → Bool) ≃ (I → Bool) := ⟨fun x i ↦ !(x i), fun x i ↦ !(x i),
    fun x ↦ by funext i; simp, fun x ↦ by funext i; simp⟩
  have hc (x : I → Bool) : bitSign K (f (e x)) = -bitSign K (f x) := by
    change bitSign K (f (fun i ↦ !(x i))) = _; rw [fold]; cases f x <;> simp [bitSign]
  have ht := Fintype.expect_equiv e (fun x ↦ -bitSign K (f x)) (fun x ↦ bitSign K (f x))
    (fun x ↦ (hc x).symm)
  rw [expect_neg_distrib] at ht
  simp only [coefficient_eq_expect, walsh, prod_empty, mul_one]
  linarith

omit [Fintype J] [DecidableEq J] in
/-- **Decoding weight of a label.** For a sign table `f` on `I → Bool` and `a : I`, the weight
`∑_{S ∋ a} f̂(S)² / |S|`: the probability of `a` when a support `S` is drawn with probability
`f̂(S)²` and then a uniform element of `S`. -/
noncomputable def decodeWeight (f : (I → Bool) → Bool) (a : I) : ℝ :=
  ∑ S ∈ univ.filter (fun S : Finset I => a ∈ S), coefficient ℝ f S ^ 2 / S.card

omit [Fintype J] [DecidableEq J] in
/-- **Decoding weights are nonnegative.** `0 ≤ ∑_{S ∋ a} f̂(S)² / |S|`. -/
theorem decodeWeight_nonneg (f : (I → Bool) → Bool) (a : I) : 0 ≤ decodeWeight f a :=
  sum_nonneg fun S _ => by positivity

omit [Fintype J] [DecidableEq J] in
/-- **Total decoding weight.** `∑_a ∑_{S ∋ a} f̂(S)² / |S| = ∑_S f̂(S)² - f̂(∅)²`. -/
theorem sum_decodeWeight (f : (I → Bool) → Bool) :
    ∑ a, decodeWeight f a = ∑ S : Finset I, coefficient ℝ f S ^ 2 - coefficient ℝ f ∅ ^ 2 := by
  unfold decodeWeight
  rw [sum_comm' (t' := univ) (s' := fun S => S) (h := by intro a S; simp)]
  calc ∑ S : Finset I, ∑ _a ∈ S, coefficient ℝ f S ^ 2 / S.card
      = ∑ S : Finset I, (coefficient ℝ f S ^ 2 - if S = ∅ then coefficient ℝ f S ^ 2 else 0) := by
        apply sum_congr rfl; intro S _
        by_cases hS : S = ∅
        · subst hS; simp
        have hne : (S.card : ℝ) ≠ 0 := by
          exact_mod_cast Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
        rw [sum_const, nsmul_eq_mul, ite_eq_right hS]; field_simp; ring
    _ = _ := by rw [sum_sub_distrib, sum_ite_eq']; simp

/-- **Agreement of decoded labels.** If `ĝ(∅) = 0`, then
`∑_S f̂(S)² ĝ(h₂(S))² / |S| ≤ ∑_a P(a) Q(h a)` for the decoding weights `P` of `f` and `Q` of
`g`, where `h₂(S)` is the odd-fiber image of `S`: every coordinate of `h₂(S)` has a preimage
in `S`. -/
theorem sum_le_decode_agreement (h : I → J) (f : (I → Bool) → Bool) (g : (J → Bool) → Bool)
    (hg : coefficient ℝ g ∅ = 0) :
    ∑ S : Finset I, coefficient ℝ f S ^ 2 * coefficient ℝ g (parityImage h S) ^ 2 / S.card ≤
      ∑ a, decodeWeight f a * decodeWeight g (h a) := by
  have e1 : ∑ a, decodeWeight f a * decodeWeight g (h a) =
      ∑ S : Finset I, coefficient ℝ f S ^ 2 / S.card * ∑ a ∈ S, decodeWeight g (h a) := by
    unfold decodeWeight
    simp_rw [sum_mul, mul_sum]
    rw [sum_comm' (t' := univ) (s' := fun S => S) (h := by intro a S; simp)]
  rw [e1]
  apply sum_le_sum; intro S _
  set T := parityImage h S
  have key : coefficient ℝ g T ^ 2 ≤ ∑ a ∈ S, decodeWeight g (h a) := by
    rcases T.eq_empty_or_nonempty with hT | hT
    · rw [hT, hg]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact sum_nonneg fun a _ => decodeWeight_nonneg g _
    have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
    have sub : T ⊆ (S.filter fun a => h a ∈ T).image h := by
      intro j hj
      have hodd := (mem_filter.mp hj).2
      obtain ⟨a, ha⟩ := card_pos.mp hodd.pos
      rw [mem_filter] at ha
      exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha.1, ha.2 ▸ hj⟩, ha.2⟩
    have hcard : (T.card : ℝ) ≤ (S.filter fun a => h a ∈ T).card := by
      exact_mod_cast (card_le_card sub).trans card_image_le
    have term : ∀ a ∈ S.filter (fun a => h a ∈ T),
        coefficient ℝ g T ^ 2 / T.card ≤ decodeWeight g (h a) := by
      intro a ha
      unfold decodeWeight
      exact single_le_sum (f := fun S : Finset J => coefficient ℝ g S ^ 2 / S.card)
        (fun _ _ => by positivity) (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩)
    calc coefficient ℝ g T ^ 2
        = (T.card : ℝ) * (coefficient ℝ g T ^ 2 / T.card) := by field_simp
      _ ≤ ((S.filter fun a => h a ∈ T).card : ℝ) * (coefficient ℝ g T ^ 2 / T.card) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ∑ a ∈ S.filter (fun a => h a ∈ T), coefficient ℝ g T ^ 2 / T.card := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ S.filter (fun a => h a ∈ T), decodeWeight g (h a) := sum_le_sum term
      _ ≤ ∑ a ∈ S, decodeWeight g (h a) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun a _ _ => decodeWeight_nonneg g _)
  calc coefficient ℝ f S ^ 2 * coefficient ℝ g T ^ 2 / S.card
      = coefficient ℝ f S ^ 2 / S.card * coefficient ℝ g T ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)

/-- **Noise decay.** For `0 < ρ ≤ 1/2` and every `s : ℕ`, `(1 - 2ρ)^(2s) · 4ρs ≤ 1`: by
`1 - x ≤ e^{-x}` and `y e^{-y} ≤ 1`. It plays the role of Håstad's Lemma 5.3 in the decoding
bound. -/
theorem noise_pow_mul_le_one (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 2) (s : ℕ) :
    (1 - 2 * ρ) ^ (2 * s) * (4 * ρ * s) ≤ 1 := by
  have hb : (1 - 2 * ρ) ^ (2 * s) ≤ Real.exp (-(4 * ρ * s)) := by
    calc (1 - 2 * ρ) ^ (2 * s) ≤ Real.exp (-2 * ρ) ^ (2 * s) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-2 * ρ)]) _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have he : Real.exp (-(4 * ρ * s)) * (4 * ρ * s) ≤ 1 := by
    have := Real.add_one_le_exp (4 * ρ * s)
    have hpos := Real.exp_pos (4 * ρ * s)
    rw [Real.exp_neg, inv_mul_le_iff₀ hpos]; linarith
  calc _ ≤ Real.exp (-(4 * ρ * s)) * (4 * ρ * s) :=
        mul_le_mul_of_nonneg_right hb (by positivity)
    _ ≤ 1 := he

/-- **Decoding bound of Håstad's test.** For `0 < ρ ≤ 1/2`, any `h : I → J`, any sign table `f`
and a sign table `g` with `ĝ(∅) = 0`, put
`X = ∑_{S ≠ ∅} (1 - 2ρ)^|S| f̂(S)² ĝ(h₂(S))`. Then `4ρ · max(X, 0)² ≤ ∑_a P(a) Q(h a)`, where `P`
and `Q` are the decoding weights of `f` and `g`. -/
theorem decode_agreement_ge (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 2) (h : I → J)
    (f : (I → Bool) → Bool) (g : (J → Bool) → Bool) (hg : coefficient ℝ g ∅ = 0) :
    4 * ρ * max (∑ S ∈ (univ : Finset (Finset I)).erase ∅,
      (1 - 2 * ρ) ^ S.card * coefficient ℝ f S ^ 2 * coefficient ℝ g (parityImage h S)) 0 ^ 2 ≤
      ∑ a, decodeWeight f a * decodeWeight g (h a) := by
  set X := ∑ S ∈ (univ : Finset (Finset I)).erase ∅,
      (1 - 2 * ρ) ^ S.card * coefficient ℝ f S ^ 2 * coefficient ℝ g (parityImage h S)
  have hY := sum_le_decode_agreement h f g hg
  have hYnn : 0 ≤ ∑ S : Finset I,
      coefficient ℝ f S ^ 2 * coefficient ℝ g (parityImage h S) ^ 2 / S.card :=
    sum_nonneg fun _ _ => by positivity
  rcases le_or_gt X 0 with hX | hX
  · rw [max_eq_right hX]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    linarith
  rw [max_eq_left hX.le]
  set E := (univ : Finset (Finset I)).erase ∅
  have cs := sum_mul_sq_le_sq_mul_sq E (fun S => coefficient ℝ f S)
    (fun S => coefficient ℝ f S * ((1 - 2 * ρ) ^ S.card * coefficient ℝ g (parityImage h S)))
  have hXeq : X = ∑ S ∈ E, coefficient ℝ f S *
      (coefficient ℝ f S * ((1 - 2 * ρ) ^ S.card * coefficient ℝ g (parityImage h S))) := by
    apply sum_congr rfl; intro S _; ring
  rw [← hXeq] at cs
  have p1 : ∑ S ∈ E, coefficient ℝ f S ^ 2 ≤ 1 := by
    rw [← sum_coefficient_sq (K := ℝ) f]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  set Z := ∑ S ∈ E,
    (coefficient ℝ f S * ((1 - 2 * ρ) ^ S.card * coefficient ℝ g (parityImage h S))) ^ 2
  have hZnn : 0 ≤ Z := sum_nonneg fun _ _ => by positivity
  have p2 : 4 * ρ * Z ≤ ∑ S : Finset I,
      coefficient ℝ f S ^ 2 * coefficient ℝ g (parityImage h S) ^ 2 / S.card := by
    rw [mul_sum]
    refine (sum_le_sum fun S hS => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun _ _ _ => by positivity))
    have hne : (1 : ℝ) ≤ S.card := by
      have : S.card ≠ 0 := by rw [Ne, card_eq_zero]; exact ne_of_mem_erase hS
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
    have hn := noise_pow_mul_le_one ρ h0 h1 S.card
    have hc : 0 ≤ coefficient ℝ f S ^ 2 * coefficient ℝ g (parityImage h S) ^ 2 := by positivity
    have : 4 * ρ * (coefficient ℝ f S *
        ((1 - 2 * ρ) ^ S.card * coefficient ℝ g (parityImage h S))) ^ 2 =
        coefficient ℝ f S ^ 2 * coefficient ℝ g (parityImage h S) ^ 2 *
          ((1 - 2 * ρ) ^ (2 * S.card) * (4 * ρ)) := by ring
    rw [this, le_div_iff₀ (by linarith)]
    calc coefficient ℝ f S ^ 2 * coefficient ℝ g (parityImage h S) ^ 2 *
          ((1 - 2 * ρ) ^ (2 * S.card) * (4 * ρ)) * S.card
        = coefficient ℝ f S ^ 2 * coefficient ℝ g (parityImage h S) ^ 2 *
          ((1 - 2 * ρ) ^ (2 * S.card) * (4 * ρ * S.card)) := by ring
      _ ≤ coefficient ℝ f S ^ 2 * coefficient ℝ g (parityImage h S) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hn hc
      _ = _ := mul_one _
  calc 4 * ρ * X ^ 2 ≤ 4 * ρ * ((∑ S ∈ E, coefficient ℝ f S ^ 2) * Z) :=
        mul_le_mul_of_nonneg_left cs (by positivity)
    _ ≤ 4 * ρ * (1 * Z) := by gcongr
    _ = 4 * ρ * Z := by ring
    _ ≤ _ := p2.trans hY

end BooleanAnalysis.ProjectedTest.Decoding
