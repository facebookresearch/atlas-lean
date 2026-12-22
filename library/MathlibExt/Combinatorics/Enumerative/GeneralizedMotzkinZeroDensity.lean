/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinZeroDigitPrimeMinusTwo
public import MathlibExt.Data.Set.Density
-- Reuse the two-state counting limit and the passage from multiples to arbitrary cutoffs.
import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModPSymmetricConstantTermZeroDensityFormula
import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModPMotzkinZeroDensity
import MathlibExt.Combinatorics.Enumerative.CentralTrinomialPrimeSymmetry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Density of zeros among the generalized Motzkin numbers

Use the two exceptional final digits separately. Their tests differ by reflection of the
first non-maximal digit before the carry, hence have identical counts. Two further maximal
digits leave either test unchanged because the last trinomial residue squares to one.
See [N. Kohen, Theorem 3, p. 13](https://math.colgate.edu/~integers/aa22/aa22.pdf#page=13).
-/

namespace MetaMathlibExt

open Filter Topology

namespace MotzkinZeroDensity

-- Append k copies of the largest base-p digit to a prefix.
private def pad (p u : ℕ) : ℕ → ℕ
  | 0 => u
  | k + 1 => pad p u k * p + (p - 1)

private lemma pad_eq (p u k : ℕ) (hp : 0 < p) : pad p u k = u * p ^ k + (p ^ k - 1) := by
  have h : pad p u k + 1 = (u + 1) * p ^ k := by
    induction k with
    | zero => simp [pad]
    | succ k ih =>
      rw [pad, Nat.add_assoc, Nat.sub_add_cancel hp, ← Nat.succ_mul, Nat.succ_eq_add_one, ih,
        pow_succ, mul_assoc]
  rw [add_mul, one_mul] at h
  have := pow_pos hp k
  omega

private lemma split_digits (p : ℕ) (hp : 1 < p) (u : ℕ) :
    ∃ q m k, m < p - 1 ∧ u = pad p (q * p + m) k := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    have hd := Nat.mod_lt u (by omega : 0 < p)
    have split := Nat.div_add_mod u p
    by_cases h : u % p < p - 1
    · exact ⟨u / p, u % p, 0, h, by simp [pad, Nat.mul_comm, split]⟩
    · have hm : u % p = p - 1 := by omega
      have hu : 0 < u := by by_contra! hz; simp [show u = 0 by omega] at hm; omega
      obtain ⟨q, m, k, hmp, he⟩ := ih (u / p) (Nat.div_lt_self hu hp)
      exact ⟨q, m, k + 1, hmp, by rw [pad, ← he, ← hm, Nat.mul_comm, split]⟩

-- One trailing maximal digit switches the boundary test, two restore the original test.
private lemma boundary_limit (p : ℕ) (hp : 1 < p) (F : ℕ → Prop) [DecidablePred F]
    (D : ℕ → ℕ → Prop) [∀ k, DecidablePred (D k)]
    (hd : ∀ q m k, m < p - 1 → (F (pad p (q * p + m) k) ↔ D k m))
    (hper : ∀ k m, D (k + 2) m ↔ D k m) :
    Tendsto (fun N : ℕ ↦ (Nat.count F N : ℝ) / N) atTop
      (𝓝 (((p : ℝ) * Nat.count (D 0) (p - 1) + Nat.count (D 1) (p - 1)) / ((p : ℝ)^2 - 1))) := by
  apply two_state_count_limit p hp F (fun u ↦ F (u * p + (p - 1))) (D 0) (D 1)
  · exact fun q m hm ↦ hd q m 0 hm
  · exact fun _ ↦ Iff.rfl
  · exact fun q m hm ↦ hd q m 1 hm
  · intro u; obtain ⟨q, m, k, hm, rfl⟩ := split_digits p hp u
    exact (hd q m (k + 2) hm).trans ((hper k m).trans (hd q m k hm).symm)

-- Reflection permutes the p-1 choices of the first non-maximal digit.
private lemma count_reflected (p : ℕ) (D : ℕ → Prop) [DecidablePred D] :
    Nat.count (fun m ↦ D (p - 2 - m)) (p - 1) = Nat.count D (p - 1) := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  apply Finset.card_bij (fun m _ ↦ p - 2 - m)
  · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
    exact ⟨by omega, hm.2⟩
  · intro m hm l hl he
    simp only [Finset.mem_filter, Finset.mem_range] at hm hl; omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    exact ⟨p - 2 - m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
      simpa only [show p - 2 - (p - 2 - m) = m by omega] using hm.2⟩, by omega⟩

private lemma join_digits (p : ℕ) (hp : 2 < p) (P : ℕ → Prop) [DecidablePred P]
    (small : ∀ u r, r < p - 2 → (P (u * p + r) ↔ P r)) (L : ℝ)
    (lim : ∀ r ∈ ({p - 2, p - 1} : Finset ℕ),
      Tendsto (fun N : ℕ ↦ (Nat.count (fun u ↦ P (u * p + r)) N : ℝ) / N) atTop (𝓝 L)) :
    ({n | P n} : Set ℕ).HasDensity (((Nat.count P (p - 2) : ℝ) + L + L) / p) := by
  let U (q : ℕ) := P (q * p + (p - 2))
  let V (q : ℕ) := P (q * p + (p - 1))
  have block (q : ℕ) : Nat.count (fun r ↦ P (q * p + r)) p =
      Nat.count P (p - 2) + (if U q then 1 else 0) + (if V q then 1 else 0) := by
    have lo : Nat.count (fun r ↦ P (q * p + r)) (p - 2) = Nat.count P (p - 2) := by
      simp only [Nat.count_eq_card_filter_range]
      congr 1; exact Finset.filter_congr fun r hr ↦ small q r (Finset.mem_range.mp hr)
    conv_lhs => arg 2; rw [show p = p - 2 + 1 + 1 by omega]
    rw [Nat.count_succ, Nat.count_succ, lo, show p - 2 + 1 = p - 1 by omega]
  have count (N : ℕ) : Nat.count P (N * p) =
      N * Nat.count P (p - 2) + Nat.count U N + Nat.count V N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [add_mul, one_mul, Nat.count_add, ih, block, Nat.count_succ, Nat.count_succ]; ring
  apply density_of_counts_at_multiples P p (by omega)
  have hc : Tendsto (fun _ : ℕ ↦ (Nat.count P (p - 2) : ℝ)) atTop _ := tendsto_const_nhds
  refine ((hc.add (lim (p - 2) (by simp))).add (lim (p - 1) (by simp))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [count]; push_cast; field_simp [hn]; rfl

end MotzkinZeroDensity

open MotzkinZeroDensity in
/-- **Zero density formula for generalized Motzkin numbers modulo a prime.** Let $a, b$ be
integers and let $p > 2$ be a prime with $a \not\equiv 0 \pmod p$. Write $T_r = T^{(a,b)}_r$ for
the generalized central trinomial coefficients and $M_n = M^{(a,b)}_n$ for the generalized Motzkin
numbers, and suppose that $T_r \not\equiv 0 \pmod p$ for every $r < p$. Let $A$ be the number of
$r < p - 2$ with $M_r \equiv 0 \pmod p$, let $B$ be the number of $m < p - 1$ with
$b T_m \equiv T_{p-1} T_{m+1} \pmod p$, and let $C$ be the number of $m < p - 1$ with
$b T_m \equiv T_{m+1} \pmod p$. Then the set of $n \in \mathbb{N}$ with $M_n \equiv 0 \pmod p$ has
natural density
$$D_0 = \frac{A}{p} + \frac{2B}{(p-1)(p+1)} + \frac{2C}{(p-1)p(p+1)}.$$

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Theorem 3. The hypothesis $a \not\equiv 0 \pmod p$ is implicit in
the paper, which cancels $2a^2$. -/
public theorem generalizedMotzkin_zero_density_formula
    (a b : ℤ) (p : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (ha : ¬(a ≡ 0 [ZMOD p]))
    (hnonzero : ∀ r < p, ¬(centralTrinomial a b r ≡ 0 [ZMOD p])) :
    let D₀ :=
      ((((Finset.range (p - 2)).filter
          (fun r => generalizedMotzkin a b r ≡ 0 [ZMOD p])).card : ℝ) /
          (p : ℝ) +
        2 * (((Finset.range (p - 1)).filter (fun m =>
          b * centralTrinomial a b m ≡
            centralTrinomial a b (p - 1) * centralTrinomial a b (m + 1)
            [ZMOD p])).card : ℝ) /
          (((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ)) +
        2 * (((Finset.range (p - 1)).filter (fun m =>
          b * centralTrinomial a b m ≡ centralTrinomial a b (m + 1)
            [ZMOD p])).card : ℝ) /
          (((p - 1 : ℕ) : ℝ) * (p : ℝ) * (p + 1 : ℝ)))
    ({n | generalizedMotzkin a b n ≡ 0 [ZMOD p]} : Set ℕ).HasDensity D₀ := by
  dsimp only
  let T := centralTrinomial a b
  let t := T (p - 1)
  let P (n : ℕ) := generalizedMotzkin a b n ≡ 0 [ZMOD p]
  let D (k m : ℕ) := b * T m ≡ t ^ (k + 1) * T (m + 1) [ZMOD p]
  have hlast := hnonzero (p - 1) (by omega)
  have disc : ¬(b ^ 2 - 4 * a ^ 2 ≡ 0 [ZMOD p]) := by
    intro h
    have hs := centralTrinomial_mod_prime_symmetry a b p 0 hp hp2 (Nat.zero_le _)
    simp only [Nat.sub_zero] at hs
    apply hlast
    have hpow := (h.pow ((p - 1) / 2)).mul_right (centralTrinomial a b 0)
    simpa [zero_pow (show (p - 1) / 2 ≠ 0 by omega)] using hs.trans hpow
  have sq : t ^ 2 ≡ 1 [ZMOD p] := centralTrinomial_prime_minus_one_sq a b p hp disc
  have period (k m : ℕ) : D (k + 2) m ↔ D k m := by
    have e := (sq.mul_left (t ^ (k + 1))).mul_right (T (m + 1))
    rw [mul_one, ← pow_add, show k + 1 + 2 = k + 2 + 1 by omega] at e
    exact ⟨fun h ↦ h.trans e, fun h ↦ h.trans e.symm⟩
  let B := Nat.count (D 0) (p - 1)
  let C := Nat.count (D 1) (p - 1)
  let L := ((p : ℝ) * B + C) / ((p : ℝ) ^ 2 - 1)
  have lim (r : ℕ) (hr : r ∈ ({p - 2, p - 1} : Finset ℕ)) :
      Tendsto (fun N : ℕ ↦ (Nat.count (fun u ↦ P (u * p + r)) N : ℝ) / N) atTop (𝓝 L) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · apply boundary_limit p hp.one_lt _ D _ period
      intro q m k hm
      exact generalizedMotzkin_zero_digit_prime_minus_two a b p q m k _ hp hp2 ha disc hnonzero hm
        (by rw [pad_eq _ _ _ hp.pos])
    · have h := boundary_limit p hp.one_lt (fun u ↦ P (u * p + (p - 1)))
          (fun k m ↦ D k (p - 2 - m)) (fun q m k hm ↦ ?_) (fun k m ↦ period k _)
      · rw [count_reflected p (D 0), count_reflected p (D 1)] at h
        exact h
      · exact generalizedMotzkin_zero_digit_prime_minus_one a b p q m k _ hp hp2 ha disc hnonzero hm
          (by rw [pad_eq _ _ _ hp.pos])
  have dens := join_digits p hp2 P (fun u r hr ↦
    generalizedMotzkin_zero_digit_below_prime_minus_two a b p u r _ hp hp2 disc hnonzero hr rfl)
    L lim
  have hB : B = ((Finset.range (p - 1)).filter (fun m ↦
      b * T m ≡ t * T (m + 1) [ZMOD p])).card := by
    simp only [B, Nat.count_eq_card_filter_range, D, zero_add, pow_one]
  have hC : C = ((Finset.range (p - 1)).filter (fun m ↦ b * T m ≡ T (m + 1) [ZMOD p])).card := by
    rw [show C = Nat.count (D 1) (p - 1) from rfl, Nat.count_eq_card_filter_range]
    congr 1; apply Finset.filter_congr; intro m _
    have hm := sq.mul_right (T (m + 1)); rw [one_mul] at hm
    exact ⟨fun h ↦ h.trans hm, fun h ↦ h.trans hm.symm⟩
  convert dens using 1
  dsimp only [L]; rw [hB, hC, Nat.count_eq_card_filter_range, Nat.cast_sub hp.one_le, Nat.cast_one]
  dsimp only [P, t, T]; have hpR : (2 : ℝ) < p := by exact_mod_cast hp2
  field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0),
    (by linarith : (p : ℝ) + 1 ≠ 0), (by nlinarith : (p : ℝ)^2 - 1 ≠ 0)]
  ring

end MetaMathlibExt
