/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AccessibleSets
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Growth bounds for two-accessibility and two-largeness

If a strictly increasing sequence of positive gaps eventually grows by a factor of at least
$3 + \delta$ for some $\delta > 0$, its range is not two-accessible. If every consecutive gap
ratio is at least $3$, its range is not two-large: nesting scale intervals puts every scaled gap
in $[1/4, 3/4]$ modulo one, and coloring by the two halves of $[0,1)$ rules out monochromatic
three-term progressions with these gaps.

## References

* Oscar Quester, *On Some Properties of Accessible Sets*, INTEGERS 25 (2025), Article A64,
  pp. 1–23, Corollary 1, p. 3, and Theorem 5, p. 4.
  https://math.colgate.edu/~integers/z64/z64.pdf
* Tom C. Brown, Ronald L. Graham and Bruce M. Landman, *On the Set of Common Differences in
  van der Waerden's Theorem on Arithmetic Progressions*, Canadian Mathematical Bulletin 42(1)
  (1999), pp. 25–36, Theorem 2.2, part (1), p. 27, the original result cited by Quester.
  https://fanchung.ucsd.edu/ron/papers/99_02_common_differences.pdf
* `MathlibExt.Combinatorics.FibonacciGapTwoColoring`, `fibonacci_two_coloring_avoids_six_term_AP`,
  for the half-interval coloring and the choice of a short representative of a step.
-/

namespace MetaMathlibExt

namespace AccessibleSets

-- Nest intervals of scales whose scaled gaps have fractional part in `[l, u]`.
private lemma exists_scale (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) {l u : ℝ}
    (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u < 1)
    (hwidth : ∀ n, (1 + (u - l)) * a n ≤ (u - l) * a (n + 1)) :
    ∃ α ∈ Set.Icc (l / a 0) (u / a 0),
      ∀ n, Int.fract (α * a n) ∈ Set.Icc l u := by
  -- Round up to the first left endpoint of the form `(k + l) / a (n + 1)` in the old interval.
  let k : ℕ → ℤ := Nat.rec 0 fun n (z : ℤ) => ⌈((z : ℝ) + l) / a n * a (n + 1) - l⌉
  let lo (n : ℕ) : ℝ := (Int.cast (k n) + l) / a n
  let hi (n : ℕ) : ℝ := (Int.cast (k n) + u) / a n
  have hlo : Monotone lo := monotone_nat_of_le_succ fun n => by
    apply (le_div_iff₀ (ha _)).2
    have hceil : lo n * a (n + 1) - l ≤ (k (n + 1) : ℝ) := Int.le_ceil _
    linarith only [hceil]
  have hhi : Antitone hi := antitone_nat_of_succ_le fun n => by
    apply (div_le_iff₀ (ha _)).2
    have hlen : 1 + (u - l) ≤ (hi n - lo n) * a (n + 1) := by
      dsimp only [hi, lo]
      rw [← sub_div, add_sub_add_left_eq_sub, div_mul_eq_mul_div]
      exact (le_div_iff₀ (ha n)).2 (hwidth n)
    have hceil : (k (n + 1) : ℝ) < lo n * a (n + 1) - l + 1 := Int.ceil_lt_add_one _
    linarith only [hceil, hlen]
  have hle (n : ℕ) : lo n ≤ hi n :=
    div_le_div_of_nonneg_right (add_le_add_right hlu _) (ha n).le
  obtain ⟨α, hlα, huα⟩ := exists_between_of_forall_le
    (Set.range_nonempty lo) (Set.range_nonempty hi) (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact (hlo (le_max_left i j)).trans ((hle _).trans (hhi (le_max_right i j))))
  have bounds (n : ℕ) : α ∈ Set.Icc (lo n) (hi n) :=
    ⟨hlα (Set.mem_range_self n), huα (Set.mem_range_self n)⟩
  refine ⟨α, by simpa [lo, hi, k] using bounds 0, fun n => ?_⟩
  have lower := (div_le_iff₀ (ha n)).1 (bounds n).1
  have upper := (le_div_iff₀ (ha n)).1 (bounds n).2
  have hfloor : ⌊α * a n⌋ = k n :=
    Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  simp only [Int.fract, hfloor, Set.mem_Icc]
  constructor <;> linarith

end AccessibleSets

/-- **Fast eventual growth rules out 2-accessibility.** Let $d_0 < d_1 < d_2 < \cdots$ be a
strictly increasing sequence of natural numbers with $d_0 > 0$, and let
$D = \{d_n : n \in \mathbb{N}\}$. Suppose there are a real number $\delta > 0$ and a natural
number $N \ge 1$ such that $d_{n+1} \ge (3 + \delta) d_n$ for every $n \in \mathbb{N}$ with
$n + 1 \ge N$. Then $D$ is not $2$-accessible.

Source: Oscar Quester, *On Some Properties of Accessible Sets*, INTEGERS 25 (2025), Article A64,
        Corollary 1. -/
public theorem not_two_accessible_of_growth (D : Set ℕ) (d : ℕ → ℕ)
    (hmono : StrictMono d) (hD : D = Set.range d) (hd0 : 0 < d 0)
    (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (hN : 0 < N)
    (hgrowth : ∀ n : ℕ, N ≤ n + 1 →
      (d (n + 1) : ℝ) ≥ (3 + δ) * (d n : ℝ)) :
    ¬ IsRAccessible 2 D := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let a (n : ℕ) : ℝ := d (m + n)
  have hd (n : ℕ) : 0 < (d n : ℝ) := by
    exact_mod_cast hd0.trans_le (hmono.monotone (Nat.zero_le n))
  let ε : ℝ := δ / (2 * (3 + δ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hwidth : (1 / 2 - ε) * (3 + δ) = 3 / 2 := by
    dsimp [ε]
    field_simp
    ring
  have hpos : 0 < 1 / 2 - ε := by
    apply pos_of_mul_pos_left (b := 3 + δ) _ (by positivity)
    rw [hwidth]
    norm_num
  obtain ⟨α, hα, htail⟩ := AccessibleSets.exists_scale a (fun n => hd _)
    (l := ε) (u := 1 / 2) hε.le (by linarith) (by norm_num) (fun n => calc
      (1 + (1 / 2 - ε)) * a n ≤ 3 / 2 * a n :=
        mul_le_mul_of_nonneg_right (by linarith) (hd _).le
      _ = (1 / 2 - ε) * ((3 + δ) * a n) := by rw [← mul_assoc, hwidth]
      _ ≤ (1 / 2 - ε) * a (n + 1) :=
        mul_le_mul_of_nonneg_left (hgrowth (m + n) (by omega)) hpos.le)
  have hαpos : 0 < α := (div_pos hε (hd _)).trans_le hα.1
  -- Before the tail starts, all scaled gaps already lie in the first half of the unit interval.
  have hfrac (n : ℕ) : Int.fract (α * (d n : ℝ)) ∈ Set.Icc (min α ε) (1 / 2) := by
    rcases le_total m n with h | h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      exact ⟨(min_le_right ..).trans (htail j).1, (htail j).2⟩
    · have h₁ : 1 ≤ (d n : ℝ) := by
        exact_mod_cast hd0.trans_le (hmono.monotone (Nat.zero_le n))
      have hlo : α ≤ α * (d n : ℝ) := le_mul_of_one_le_right hαpos.le h₁
      have hhi : α * (d n : ℝ) ≤ 1 / 2 := calc
        _ ≤ α * a 0 := mul_le_mul_of_nonneg_left (by
          dsimp [a]
          exact_mod_cast hmono.monotone h) hαpos.le
        _ ≤ 1 / 2 := (le_div_iff₀ (hd _)).1 hα.2
      rw [Int.fract_eq_self.mpr ⟨hαpos.le.trans hlo, hhi.trans_lt (by norm_num)⟩]
      exact ⟨(min_le_left ..).trans hlo, hhi⟩
  obtain ⟨c, hc⟩ := coloring_avoids_diffsequence_of_fractional_bounds 2 (by decide)
    D d hmono hD hd0 α (min α ε) (lt_min hαpos hε) (by simpa using hfrac)
  exact fun h => hc ((isRAccessible_iff 2 D).mp h |>.2.2 c _ (Nat.le_add_left 1 _))

/-- **Sets growing by a factor of three are not 2-large.** Let $d_0 < d_1 < d_2 < \cdots$ be a
strictly increasing sequence of natural numbers with $d_0 > 0$ and $d_{n+1} \ge 3 d_n$ for every
$n \in \mathbb{N}$, and let $D = \{d_n : n \in \mathbb{N}\}$. Then $D$ is not $2$-large.

Source: Oscar Quester, *On Some Properties of Accessible Sets*, INTEGERS 25 (2025), Article A64,
        Theorem 5. -/
public theorem not_two_large_of_triple_growth (D : Set ℕ) (d : ℕ → ℕ)
    (hmono : StrictMono d) (hD : D = Set.range d) (hd0 : 0 < d 0)
    (hgrowth : ∀ n : ℕ, d (n + 1) ≥ 3 * d n) :
    ¬ IsRLarge 2 D := by
  classical
  let a (n : ℕ) : ℝ := d n
  have ha (n : ℕ) : 0 < a n := by
    dsimp only [a]
    exact_mod_cast hd0.trans_le (hmono.monotone (Nat.zero_le n))
  obtain ⟨α, _, hfrac⟩ := AccessibleSets.exists_scale a ha (l := 1 / 4) (u := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (fun n => by
      have hg : 3 * a n ≤ a (n + 1) := by
        dsimp only [a]
        exact_mod_cast hgrowth n
      linarith only [hg])
  let phase (v : ℕ+) : ℝ := Int.fract (α * (v : ℕ))
  let color (v : ℕ+) : Fin 2 := if phase v < 1 / 2 then 0 else 1
  intro hlarge
  obtain ⟨x, hmonoColor, hap⟩ := (isRLarge_iff 2 D).mp hlarge |>.2.2 color 3 (by decide)
  obtain ⟨start, gap, hgap, hx⟩ := (isDAP_iff D 3 x).mp hap
  let t : ℝ := Int.fract (α * gap)
  have ht : t ∈ Set.Icc (1 / 4) (3 / 4) := by
    rw [hD] at hgap
    obtain ⟨n, rfl⟩ := hgap
    exact hfrac n
  have in_first_half (i : Fin 3) : phase (x i) < 1 / 2 ↔ color (x i) = 0 := by
    dsimp only [color]
    split
    · rename_i h
      exact iff_of_true h rfl
    · rename_i h
      exact iff_of_false h (by decide)
  have same_half (i j : Fin 3) : phase (x i) < 1 / 2 ↔ phase (x j) < 1 / 2 := by
    rw [in_first_half i, in_first_half j, hmonoColor.color_eq i j]
  -- Two representatives in the same half are strictly less than half a unit apart.
  have near (i j : Fin 3) : phase (x i) - phase (x j) < 1 / 2 := by
    rcases lt_or_ge (phase (x i)) (1 / 2) with hi | hi
    · have hj : 0 ≤ phase (x j) := Int.fract_nonneg _
      linarith only [hi, hj]
    · have hj : 1 / 2 ≤ phase (x j) := le_of_not_gt (mt (same_half i j).mpr hi.not_gt)
      have hi' : phase (x i) < 1 := Int.fract_lt_one _
      linarith only [hi', hj]
  have step {i j : Fin 3} (hij : (x j : ℕ) = (x i : ℕ) + gap) :
      phase (x j) - phase (x i) = t ∨ phase (x j) - phase (x i) = t - 1 := by
    have hcast : ((x j : ℕ) : ℝ) = (x i : ℕ) + (gap : ℝ) := by exact_mod_cast hij
    have hadd := Int.fract_add_eq_or (α * (x i : ℕ)) (α * (gap : ℝ))
    rw [← mul_add, ← hcast] at hadd
    change phase (x j) = phase (x i) + t ∨ phase (x j) = phase (x i) + t - 1 at hadd
    rcases hadd with h | h
    · exact Or.inl (by linarith only [h])
    · exact Or.inr (by linarith only [h])
  have hx0 : (x 0 : ℕ) = start := by simpa using hx 0
  have hx1 : (x 1 : ℕ) = start + gap := by simpa using hx 1
  have hx2 : (x 2 : ℕ) = start + 2 * gap := by simpa using hx 2
  -- Steps of opposite signs cannot both be short. Two steps of the same sign span at least 1/2.
  rcases step (i := 0) (j := 1) (by omega) with h₀₁ | h₀₁ <;>
    rcases step (i := 1) (j := 2) (by omega) with h₁₂ | h₁₂ <;>
    linarith only [h₀₁, h₁₂, ht.1, ht.2, near 0 1, near 1 0, near 1 2, near 2 1,
      near 0 2, near 2 0]

end MetaMathlibExt
