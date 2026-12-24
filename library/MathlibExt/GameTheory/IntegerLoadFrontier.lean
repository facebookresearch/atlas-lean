/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
import MathlibExt.GameTheory.AffineCongestionGame
import Mathlib.Tactic

/-!
# Sharp coefficients in the integer load inequality for atomic routing

Fix the coefficient of the current squared load and minimize the coefficient of the comparison
load. The extremal comparison load is one. Its integral opposing load is obtained by rounding,
not by maximizing over a continuous variable. This concerns the resource inequality itself;
a sharp inequality need not be witnessed by an equilibrium of a particular network.
-/

@[expose] public noncomputable section

namespace MathlibExt.GameTheory.IntegerLoadFrontier

/-- **Universal integer-load certificate.** For real coefficients $a,b$, compare the unit-delay
cost $n(m+1)$ of a deviation with $an^2+bm^2$ on every pair of nonnegative integer loads.
Here $n$ is the comparison load and $m$ is the current load. The extra one is not scaled by $n$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Claim 8.4.2, p. 161, proves the inequality for
$(a,b)=(5/3,1/3)$. The variable-coefficient certificate is defined here. -/
def Certifies (a b : ℝ) : Prop := ∀ n m : ℕ, (n : ℝ) * (m + 1) ≤ a * n ^ 2 + b * m ^ 2

private def score (b : ℝ) (m : ℕ) := 1 + (m : ℝ) - b * m ^ 2
private abbrev near (b : ℝ) (j : ℕ) := b * (2 * (j : ℝ) - 1) ≤ 1 ∧ 1 ≤ b * (2 * (j : ℝ) + 1)

private theorem peak {b : ℝ} (hb : 0 < b) (j : ℕ) :
    near b j ↔ ∀ m, score b m ≤ score b j := by
  constructor
  · rintro ⟨hlo, hhi⟩ m; rcases lt_trichotomy m j with h | rfl | h
    · have e : (m : ℝ) + 1 ≤ j := by exact_mod_cast (show m + 1 ≤ j by omega)
      have bound : b * ((m : ℝ) + j) ≤ 1 := by
        linarith only [hlo,
          mul_le_mul_of_nonneg_left (show (m : ℝ) + j ≤ 2 * j - 1 by linarith) hb.le]
      dsimp [score]
      nlinarith only [mul_nonneg (show 0 ≤ (j : ℝ) - m by linarith)
        (sub_nonneg.mpr bound)]
    · exact le_rfl
    · have e : (j : ℝ) + 1 ≤ m := by exact_mod_cast (show j + 1 ≤ m by omega)
      have bound : 1 ≤ b * ((m : ℝ) + j) := by
        linarith only [hhi,
          mul_le_mul_of_nonneg_left (show 2 * (j : ℝ) + 1 ≤ m + j by linarith) hb.le]
      dsimp [score]
      nlinarith only [mul_nonneg (show 0 ≤ (m : ℝ) - j by linarith)
        (sub_nonneg.mpr bound)]
  · intro h; constructor
    · cases j with
      | zero => simp; linarith
      | succ k => have lo := h k; simp [score] at lo ⊢; nlinarith only [lo]
    · have hi := h (j + 1); simp [score] at hi; nlinarith only [hi]

private def nearest (b : ℝ) := ⌊1 / (2 * b) + 1 / 2⌋₊

private theorem rounded {b : ℝ} (hb : 0 < b) : near b (nearest b) := by
  have h := Nat.floor_le (show (0 : ℝ) ≤ 1 / (2 * b) + 1 / 2 by positivity)
  have k := Nat.lt_floor_add_one (1 / (2 * b) + 1 / 2)
  change ((nearest b : ℕ) : ℝ) ≤ _ at h; change _ < ((nearest b : ℕ) : ℝ) + 1 at k
  have den : 0 < 2 * b := by linarith
  have e := (le_div_iff₀ den).mp (show (nearest b : ℝ) - 1 / 2 ≤ 1 / (2 * b) by linarith)
  have f := (div_lt_iff₀ den).mp (show 1 / (2 * b) < (nearest b : ℝ) + 1 / 2 by linarith)
  constructor <;> linarith only [e, f]

-- The rounding residual has absolute value at most b. Squaring leaves a strict margin
-- for comparison loads at least two, even at a tie between integer maximizers.
private theorem strict_large {b : ℝ} (hb : 0 < b) (h1 : b ≤ 1) {j : ℕ} (hj : near b j)
    {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    (n : ℝ) * (m + 1) < score b j * n ^ 2 + b * m ^ 2 := by
  have ⟨l, u⟩ := hj
  have hsq : (2 * b * j - 1) ^ 2 ≤ b ^ 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ b - (2 * b * j - 1) by linarith only [l])
      (show 0 ≤ b + (2 * b * j - 1) by linarith only [u])]
  have c : 3 * b ≤ 4 * b * score b j - 1 := by
    unfold score; nlinarith only [hsq, mul_nonneg hb.le (sub_nonneg.mpr h1)]
  have N : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < b * n * (3 * (n : ℝ) - 4) := by positivity [show 0 < 3 * (n : ℝ) - 4 by linarith]
  have lhs : 0 < 4 * b * (score b j * (n : ℝ) ^ 2 + b * m ^ 2 - n * (m + 1)) := by
    nlinarith only [sq_nonneg (2 * b * m - (n : ℝ)), pos,
      mul_le_mul_of_nonneg_right c (sq_nonneg (n : ℝ))]
  exact sub_pos.mp (pos_of_mul_pos_right lhs (by positivity))

private theorem at_peak {b : ℝ} (hb : 0 < b) (h1 : b ≤ 1) {j : ℕ} (hj : near b j) :
    Certifies (score b j) b := by
  intro n m; rcases n with _ | n
  · simpa using mul_nonneg hb.le (sq_nonneg (m : ℝ))
  · cases n with
    | zero => have h := (peak hb j).mp hj m; simp [score] at h ⊢; linarith
    | succ k => exact (strict_large hb h1 hj (by omega) m).le

/-- **Exact frontier for a positive squared-load coefficient.** Given $0<b≤1$, round $1/(2b)$
to the nearest nonnegative integer $j$, choosing the upper integer at a half-integer tie. The
integer-load certificate holds exactly for $a≥1+j-bj^2$. For $b≥1$ the least coefficient is
one. No finite $a$ works for $b≤0$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Claim 8.4.2, p. 161, states one admissible coefficient pair
for integer loads. The nonpositive-coefficient obstruction is in T. Roughgarden, *Intrinsic
robustness of the price of anarchy*, J. ACM 62(5) (2015), Article 32, Lemma 5.1 and its proof
(comparison load 1, large current load). The full frontier and rounding convention are proved
here. -/
theorem coefficient_frontier (a b : ℝ) : Certifies a b ↔
    0 < b ∧ (if b ≤ 1 then
      let j := ⌊1 / (2 * b) + 1 / 2⌋₊; 1 + (j : ℝ) - b * j ^ 2 else 1) ≤ a := by
  constructor
  · intro h; have nonneg := h 0 1; norm_num at nonneg
    have hb : 0 < b := by
      by_contra! neg; have z : b = 0 := le_antisymm neg nonneg
      obtain ⟨m, hm⟩ := exists_nat_gt a; have bad := h 1 m; rw [z] at bad; norm_num at bad; linarith
    refine ⟨hb, ?_⟩; split_ifs with low
    · have bound := h 1 (nearest b); simp at bound; change score b (nearest b) ≤ a
      unfold score; linarith only [bound]
    · simpa using h 1 0
  · rintro ⟨hb, minA⟩; split_ifs at minA with low
    · have all := at_peak hb low (rounded hb)
      intro n m; have hn := all n m; change score b (nearest b) ≤ a at minA
      linarith only [hn, mul_le_mul_of_nonneg_right minA (sq_nonneg (n : ℝ))]
    · have all := at_peak (b := (1 : ℝ)) (by norm_num) le_rfl (j := 0) (by norm_num [near])
      intro n m; have hn := all n m; norm_num [score] at hn
      nlinarith only [hn, mul_le_mul_of_nonneg_right minA (sq_nonneg (n : ℝ)),
        mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ b by linarith) (sq_nonneg (m : ℝ))]

/-- **All tight integer load pairs along the frontier.** Fix $0<b≤1$ and any nonnegative
integer $j$ nearest to $1/(2b)$. For $a=1+j-bj^2$, equality holds exactly
at $(n,m)=(0,0)$ or at $n=1$ with $m$ a nearest integer to the same real number. In
particular there can be two positive-comparison-load witnesses when the center is a half-integer.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Claim 8.4.2, p. 161, proves its fixed-coefficient bound by
separating small cases. The full parameterized equality criterion is proved here. -/
theorem tight_iff (b : ℝ) (hb : 0 < b) (h1 : b ≤ 1) (j : ℕ)
    (hj : b * (2 * (j : ℝ) - 1) ≤ 1 ∧ 1 ≤ b * (2 * (j : ℝ) + 1)) (n m : ℕ) :
    (n : ℝ) * (m + 1) = (1 + (j : ℝ) - b * j ^ 2) * n ^ 2 + b * m ^ 2 ↔
      (n = 0 ∧ m = 0) ∨ (n = 1 ∧ b * (2 * (m : ℝ) - 1) ≤ 1 ∧ 1 ≤ b * (2 * (m : ℝ) + 1)) := by
  change (n : ℝ) * (m + 1) = score b j * n ^ 2 + b * m ^ 2 ↔ _
  rcases n with _ | n
  · simp [hb.ne']
  · cases n with
    | zero =>
      rw [show (0 : ℕ) + 1 = 1 by decide]
      simp only [Nat.cast_one, one_mul, one_pow, mul_one, one_ne_zero, false_and, true_and,
        false_or]
      change _ ↔ near b m
      constructor
      · intro e; apply (peak hb m).2; intro k; have h := (peak hb j).1 hj k
        dsimp [score] at e h ⊢; linarith
      · intro h; have a := (peak hb m).1 h j; have c := (peak hb j).1 hj m
        dsimp [score] at a c ⊢; linarith
    | succ k =>
      have strict := strict_large hb h1 hj (n := k + 2) (by omega) m
      exact iff_of_false strict.ne (by omega)

/-- **Unique optimum of the affine load smoothness ratio.** Among all real certificate pairs
with $b<1$, the smallest $a/(1-b)$ is $5/2$. It is attained precisely at $a=5/3,b=1/3$.
This proves optimality within the family of universal per-resource inequalities; it does not
say that every routing instance reaches the ratio.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Claim 8.4.2 and Lemma 8.4.3, p. 161, use $(5/3,1/3)$ for
affine atomic congestion. T. Roughgarden, *Intrinsic robustness of the price of anarchy*, J. ACM
62(5) (2015), Article 32, Example 5.4, finds the least ratio $5/2$ from the constraints at
comparison load 1 and current loads 1 and 2, attained at $(5/3,1/3)$, and the opening of §5.2
describes this minimizer as unique. -/
theorem optimal_ratio : Certifies (5 / 3) (1 / 3) ∧ ∀ (a b : ℝ), Certifies a b → b < 1 →
    5 / 2 ≤ a / (1 - b) ∧ (a / (1 - b) = 5 / 2 ↔ a = 5 / 3 ∧ b = 1 / 3) := by
  refine ⟨AffineCongestionGame.nat_mul_succ_le, ?_⟩
  intro a b h hb; have h₁ := h 1 1; have h₂ := h 1 2; norm_num at h₁ h₂
  have hd := sub_pos.mpr hb
  constructor
  · apply (le_div_iff₀ hd).2; linarith
  · constructor
    · intro eq; have e := (div_eq_iff hd.ne').1 eq; constructor <;> linarith
    · rintro ⟨rfl, rfl⟩; norm_num

/-- **Equivalence with affine resource charges.** For real coefficients $a,b$, the quadratic
integer-load certificate is equivalent to its affine-delay version simultaneously for every
nonnegative slope, every nonnegative intercept and all pairs of nonnegative integer loads.
The pure unit-slope, zero-intercept case is already necessary.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Claim 8.4.2 and Lemma 8.4.3, p. 161, pass from integer loads
to an affine routing bound using the fixed pair $(5/3,1/3)$; the per-resource step in the proof
of Lemma 8.4.3 gives the forward direction for every certifying pair. The same step is
T. Roughgarden, *Intrinsic robustness of the price of anarchy*, J. ACM 62(5) (2015), Article 32,
Example 2.5, inequality (6), and its §5.1 states the condition for general pairs. The converse
is the instance with unit slope and zero intercept. -/
theorem affine_iff (a b : ℝ) : Certifies a b ↔ ∀ (u v : ℝ), 0 ≤ u → 0 ≤ v → ∀ n m : ℕ,
    (n : ℝ) * (u * (m + 1) + v) ≤ a * n * (u * n + v) + b * m * (u * m + v) := by
  constructor
  · intro h u v hu hv n m
    have ha : 1 ≤ a := by simpa using h 1 0
    have hb : 0 ≤ b := by simpa using h 0 1
    nlinarith only [mul_le_mul_of_nonneg_left (h n m) hu,
      mul_le_mul_of_nonneg_right ha (mul_nonneg (Nat.cast_nonneg n) hv),
      mul_nonneg hb (mul_nonneg (Nat.cast_nonneg m) hv)]
  · intro h n m; have e := h 1 0 (by norm_num) le_rfl n m
    simp only [one_mul, add_zero] at e; nlinarith only [e]

end MathlibExt.GameTheory.IntegerLoadFrontier
