/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Removing the lower Wythoff subsequence

We describe the three sets directly as images of lattice points under
$(a,b) \mapsto (p+q)a + (2p+q)b + r$. For $a > 0$ and $b \ge 0$, the full strip
$0 < a\varphi - b < \varphi + 1$ splits at $1$, which no such lattice point attains.
The part above $1$ gives the lower Wythoff subsequence. When $p+q > 0$ and $2p+q > 0$,
the map separates the two parts because the points in the strip are ordered coordinatewise.
-/

open scoped goldenRatio

namespace MetaMathlibExt

@[expose] public section

/-- **Generalized Beatty sequence.** Let $\varphi$ be the golden ratio. For integers $p, q, r$, the
generalized Beatty sequence $V(p, q, r)$ is the integer sequence defined for every natural number
$n$, including $n = 0$, by $V(p, q, r)(n) = p\lfloor n\varphi \rfloor + qn + r$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Section 5. -/
noncomputable def generalizedBeatty (p q r : ℤ) (n : ℕ) : ℤ :=
  p * ⌊(n : ℝ) * φ⌋ + q * n + r

/-- **Terms of a generalized Beatty sequence.** For integers $p$, $q$ and $r$, this is the set of
integers $p \lfloor n\varphi \rfloor + qn + r$ for natural numbers $n \ge 1$, where $\varphi$ is
the golden ratio: the set of terms $V(p, q, r)(n)$, $n \ge 1$, of the generalized Beatty
sequence $V(p, q, r)$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Section 5. -/
def beattySet (p q r : ℤ) : Set ℤ :=
  {x | ∃ n : ℕ, 1 ≤ n ∧ x = generalizedBeatty p q r n}

/-- **Complement of the lower Wythoff part of a generalized Beatty sequence.** Let $\varphi$ be the
golden ratio and, for integers $a$, $b$, $c$, let $V(a, b, c)$ be the set of integers
$a \lfloor n\varphi \rfloor + bn + c$ for natural numbers $n \ge 1$. Let $p$, $q$, $r$ be
integers with $p + q > 0$ and $2p + q > 0$. If $U$ and $W$ are disjoint sets of integers with
$U \cup W = V(p, q, r)$ and $U = V(p + q, p, r - p)$, then $W = V(2p + q, p + q, r)$.

This is the converse of the composition lemma. The hypotheses $p + q > 0$ and $2p + q > 0$ say
that the sequence $n \mapsto p \lfloor n\varphi \rfloor + qn + r$ is increasing, as the paper's
sequences are.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Lemma 4 (`integers-2024-A24-lem-4`). -/
theorem beattySet_complement_of_lowerWythoff (p q r : ℤ) (hpq : 0 < p + q)
    (h2pq : 0 < 2 * p + q) (U W : Set ℤ) (hdisj : Disjoint U W)
    (hunion : U ∪ W = beattySet p q r) (hU : U = beattySet (p + q) p (r - p)) :
    W = beattySet (2 * p + q) (p + q) r := by
  let value (a b : ℤ) := (p + q) * a + (2 * p + q) * b + r
  let strip (l u : ℝ) : Set ℤ :=
    {x | ∃ a b : ℤ, 0 < a ∧ 0 ≤ b ∧ l < a * φ - b ∧ a * φ - b < u ∧ x = value a b}
  have hφ := Real.one_lt_goldenRatio
  -- A positive integer multiple of φ never lands on an integer.
  have mem (s t u x : ℤ) : x ∈ beattySet s t u ↔
      ∃ n m : ℤ, 0 < n ∧ 0 < n * φ - m ∧ n * φ - m < 1 ∧ x = s * m + t * n + u := by
    constructor
    · rintro ⟨n, hn, rfl⟩
      refine ⟨n, ⌊(n : ℝ) * φ⌋, by omega, ?_, ?_, rfl⟩ <;> rw [Int.cast_natCast]
      · exact sub_pos.mpr ((Int.floor_le _).lt_of_ne
          ((Real.goldenRatio_irrational.natCast_mul (by omega : n ≠ 0)).ne_int _).symm)
      · exact sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
    · rintro ⟨n, m, hn, hlo, hhi, rfl⟩
      have hm : ⌊(n : ℝ) * φ⌋ = m :=
        Int.floor_eq_iff.mpr ⟨(sub_pos.mp hlo).le, sub_lt_iff_lt_add'.mp hhi⟩
      refine ⟨n.toNat, by omega, ?_⟩
      rw [generalizedBeatty, ← Int.cast_natCast, Int.toNat_of_nonneg hn.le, hm]
  have bounds (n m : ℤ) (hn : 0 < n) (hlo : 0 < n * φ - m) (hhi : n * φ - m < 1) :
      n ≤ m ∧ m < 2 * n := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hm : n < m + 1 := by exact_mod_cast (show (n : ℝ) < m + 1 by nlinarith)
    have h2m : (m : ℝ) < 2 * n := by nlinarith [Real.goldenRatio_lt_two]
    exact ⟨by omega, by exact_mod_cast h2m⟩
  -- Write the index as a + b and the floor of its product with φ as a + 2b.
  have full : beattySet p q r = strip 0 (φ + 1) := by
    have scale (a b : ℤ) :
        (φ + 1) * (((a + b : ℤ) : ℝ) * φ - (↑(a + 2 * b : ℤ) : ℝ)) = a * φ - b := by
      push_cast
      linear_combination ((a : ℝ) + b) * Real.goldenRatio_sq
    ext x
    rw [mem]
    constructor
    · rintro ⟨n, m, hn, hlo, hhi, rfl⟩
      obtain ⟨hm, h2m⟩ := bounds n m hn hlo hhi
      have hs := scale (2 * n - m) (m - n)
      rw [show 2 * n - m + (m - n) = n by ring, show 2 * n - m + 2 * (m - n) = m by ring] at hs
      refine ⟨2 * n - m, m - n, by omega, by omega, ?_, ?_, by unfold value; ring⟩
      · rw [← hs]; exact mul_pos (by linarith) hlo
      · rw [← hs]; exact mul_lt_of_lt_one_right (by linarith) hhi
    · rintro ⟨a, b, ha, hb, hlo, hhi, rfl⟩
      rw [← scale a b] at hlo hhi
      refine ⟨a + b, a + 2 * b, by omega, pos_of_mul_pos_right hlo (by linarith), ?_,
        by unfold value; ring⟩
      exact (mul_lt_mul_iff_right₀ (show 0 < φ + 1 by linarith)).mp (by simpa using hhi)
  -- For the lower part, the same coordinates give index b + 1 and floor a + b.
  have lower : U = strip 1 (φ + 1) := by
    have scale (a b : ℤ) :
        φ * (((b + 1 : ℤ) : ℝ) * φ - (↑(a + b : ℤ) : ℝ)) = φ + 1 - (a * φ - b) := by
      push_cast
      linear_combination ((b : ℝ) + 1) * Real.goldenRatio_sq
    ext x
    rw [hU, mem]
    constructor
    · rintro ⟨n, m, hn, hlo, hhi, rfl⟩
      have hm := (bounds n m hn hlo hhi).1
      have hs := scale (m - n + 1) (n - 1)
      rw [sub_add_cancel, show m - n + 1 + (n - 1) = m by ring] at hs
      refine ⟨m - n + 1, n - 1, by omega, by omega, ?_, ?_, by unfold value; ring⟩
      · linarith [mul_lt_of_lt_one_right Real.goldenRatio_pos hhi]
      · linarith [mul_pos Real.goldenRatio_pos hlo]
    · rintro ⟨a, b, _, hb, hlo, hhi, rfl⟩
      refine ⟨b + 1, a + b, by omega, ?_, ?_, by unfold value; ring⟩
      · apply pos_of_mul_pos_right _ Real.goldenRatio_pos.le
        rw [scale]; linarith
      · apply (mul_lt_mul_iff_right₀ Real.goldenRatio_pos).mp
        rw [scale, mul_one]; linarith
  have upper : beattySet (2 * p + q) (p + q) r = strip 0 1 := by
    ext x
    rw [mem]
    constructor
    · rintro ⟨a, b, ha, hlo, hhi, rfl⟩
      have hb := (bounds a b ha hlo hhi).1
      exact ⟨a, b, ha, ha.le.trans hb, hlo, hhi, by unfold value; ring⟩
    · rintro ⟨a, b, ha, _, hlo, hhi, rfl⟩
      exact ⟨a, b, ha, hlo, hhi, by unfold value; ring⟩
  rw [upper]
  rw [lower, full] at hunion
  rw [lower] at hdisj
  ext x
  constructor
  · intro hx
    have hv : x ∈ strip 0 (φ + 1) := hunion ▸ (show x ∈ strip 1 (φ + 1) ∪ W from Or.inr hx)
    obtain ⟨a, b, ha, hb, hlo, hhi, rfl⟩ := hv
    have hne : (a : ℝ) * φ - b ≠ 1 := by
      intro he
      rw [sub_eq_iff_eq_add, ← Int.cast_one, ← Int.cast_add] at he
      exact (Real.goldenRatio_irrational.intCast_mul ha.ne').ne_int _ he
    rcases hne.lt_or_gt with h | h
    · exact ⟨a, b, ha, hb, hlo, h, rfl⟩
    · exact (Set.disjoint_left.mp hdisj ⟨a, b, ha, hb, h, hhi, rfl⟩ hx).elim
  · rintro ⟨a, b, ha, hb, hlo, hhi, rfl⟩
    have hx : value a b ∈ strip 1 (φ + 1) ∪ W := by
      rw [hunion]; exact ⟨a, b, ha, hb, hlo, by linarith, rfl⟩
    refine hx.resolve_left ?_
    rintro ⟨s, t, _, _, hs, ht, he⟩
    -- Two lattice points in the full strip cannot have oppositely ordered coordinates.
    unfold value at he
    rcases le_or_gt s a with h | h
    · have htb : t < b := by
        by_contra! ht'
        have h' : (s : ℝ) ≤ a := by exact_mod_cast h
        have ht'' : (b : ℝ) ≤ t := by exact_mod_cast ht'
        nlinarith
      linarith [mul_le_mul_of_nonneg_left h hpq.le, mul_lt_mul_of_pos_left htb h2pq]
    · have hbt : b ≤ t := by
        by_contra! ht'
        have h' : (a : ℝ) + 1 ≤ s := by exact_mod_cast (show a + 1 ≤ s by omega)
        have ht'' : (t : ℝ) + 1 ≤ b := by exact_mod_cast (show t + 1 ≤ b by omega)
        nlinarith
      linarith [mul_lt_mul_of_pos_left h hpq, mul_le_mul_of_nonneg_left hbt h2pq.le]

end

end MetaMathlibExt
