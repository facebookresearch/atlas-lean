/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Rayleigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Chromatic Nim on complementary Beatty levels

Colors are read at the source position. A move never adds tokens, and each turn strictly
reduces at least one heap. Unlike Wythoff Nim, a two-heap reduction need not remove equal
amounts; it depends on both top colors instead.
-/

@[expose] public section

namespace MathlibExt.GameTheory.ChromaticNim

/-- **Legal reductions in two-stack Chromatic Nim.**
For natural heap sizes $x,y,u,v$ and a predicate $R$ specifying red heights, a move from
$(x,y)$ to $(u,v)$ may reduce either heap alone. Both may be reduced strictly together only
when neither starting height is red. The predicate is evaluated before any token is removed.

Source: Michael Fisher and Urban Larsson, [*Chromatic Nim finds a game for your solution*](https://arxiv.org/pdf/1601.03034v2),
arXiv:1601.03034v2, 25 February 2016, §2, rules preceding Theorem 1. -/
inductive Move (R : ℕ → Prop) (x y : ℕ) : ℕ → ℕ → Prop where
  | left {u} : u < x → Move R x y u y
  | right {v} : v < y → Move R x y x v
  | both {u v} : ¬ R x → ¬ R y → u < x → v < y → Move R x y u v

private lemma Move.lt_sum {R x y u v} (h : Move R x y u v) : u + v < x + y := by
  cases h <;> omega

private lemma Move.swap {R x y u v} (h : Move R x y u v) : Move R y x v u := by
  cases h with
  | left h => exact .right h
  | right h => exact .left h
  | both hx hy h₁ h₂ => exact .both hy hx h₂ h₁

/-- **Normal-play losing positions.**
Given a predicate $R$ of red heights and natural heap sizes $x,y$, the player to act loses
when every legal reduction passes a winning position to the opponent. Single-heap reductions
are unconditional; reducing both heaps requires two nonred starting heights. The player
facing two empty heaps loses.

Source: Michael Fisher and Urban Larsson, [*Chromatic Nim finds a game for your solution*](https://arxiv.org/pdf/1601.03034v2),
arXiv:1601.03034v2, 25 February 2016, §2, normal-play convention. -/
def Loses (R : ℕ → Prop) (x y : ℕ) : Prop :=
  ∀ u v, (h : Move R x y u v) → ¬ Loses R u v
termination_by x + y
decreasing_by exact Move.lt_sum h

private def Target (A B : ℕ → ℕ) (x y : ℕ) : Prop :=
  (x = 0 ∧ y = 0) ∨ (∃ i, x = A i ∧ y = B i) ∨ ∃ i, x = B i ∧ y = A i

private lemma Target.swap {A B x y} (h : Target A B x y) : Target A B y x := by
  rcases h with h | ⟨i, hx, hy⟩ | ⟨i, hx, hy⟩
  · exact .inl h.symm
  · exact .inr (.inr ⟨i, hy, hx⟩)
  · exact .inr (.inl ⟨i, hy, hx⟩)

private structure Matching (A B : ℕ → ℕ) : Prop where
  low : StrictMono A
  high : StrictMono B
  pos : ∀ i, 0 < A i
  gap : ∀ i, A i < B i
  sep : ∀ i j, A i ≠ B j
  cover : ∀ x, 0 < x → x ∈ Set.range A ∨ x ∈ Set.range B

variable {A B : ℕ → ℕ}

private lemma Matching.unique (M : Matching A B) {x y z : ℕ} (h : Target A B x y)
    (h' : Target A B x z) : y = z := by
  have hA (n) := (M.pos n).ne'
  have hB (n) := ((M.pos n).trans (M.gap n)).ne'
  rcases h with ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ <;>
    rcases h' with ⟨he, rfl⟩ | ⟨j, he, rfl⟩ | ⟨j, he, rfl⟩
  · rfl
  · exact (hA j he.symm).elim
  · exact (hB j he.symm).elim
  · exact (hA i he).elim
  · exact congrArg B (M.low.injective he)
  · exact (M.sep i j he).elim
  · exact (hB i he).elim
  · exact (M.sep j i he.symm).elim
  · exact congrArg A (M.high.injective he)

private lemma Matching.avoids (M : Matching A B) {x y u v} (h : Target A B x y)
    (move : Move (· ∈ Set.range B) x y u v) : ¬ Target A B u v := by
  intro h'
  cases move with
  | left hlt => exact hlt.ne (M.unique h'.swap h.swap)
  | right hlt => exact hlt.ne (M.unique h' h)
  | both hx hy hu hv =>
    rcases h with ⟨rfl, _⟩ | ⟨i, _, rfl⟩ | ⟨i, rfl, _⟩
    · omega
    · exact hy ⟨i, rfl⟩
    · exact hx ⟨i, rfl⟩

private def Reach (A B : ℕ → ℕ) (x y : ℕ) : Prop :=
  ∃ u v, Move (· ∈ Set.range B) x y u v ∧ Target A B u v

private lemma Reach.swap {x y} (h : Reach A B x y) : Reach A B y x := by
  obtain ⟨u, v, hm, hp⟩ := h; exact ⟨v, u, hm.swap, hp.swap⟩

private lemma Matching.mixed (M : Matching A B) (i j : ℕ) (hn : ¬ Target A B (A i) (B j)) :
    Reach A B (A i) (B j) := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact ⟨_, _, .right (M.high h), .inr (.inl ⟨i, rfl, rfl⟩)⟩
  · exact (hn (.inr (.inl ⟨i, rfl, rfl⟩))).elim
  · exact ⟨_, _, .left (M.low h), .inr (.inl ⟨j, rfl, rfl⟩)⟩

private lemma Matching.reaches (M : Matching A B) (x y : ℕ) (hn : ¬ Target A B x y) :
    Reach A B x y := by
  have origin : Target A B 0 0 := .inl ⟨rfl, rfl⟩
  by_cases hx : x = 0
  · subst x
    have hpos : 0 < y := by by_contra! he; exact hn (by simpa [Nat.le_zero.mp he] using origin)
    exact ⟨0, 0, .right hpos, origin⟩
  by_cases hy : y = 0
  · subst y; exact ⟨0, 0, .left (Nat.pos_of_ne_zero hx), origin⟩
  rcases M.cover x (Nat.pos_of_ne_zero hx) with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases M.cover y (Nat.pos_of_ne_zero hy) with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have green (k) : A k ∉ Set.range B := fun ⟨l, he⟩ => M.sep k l he.symm
    exact ⟨0, 0, .both (green i) (green j) (M.pos i) (M.pos j), origin⟩
  · exact M.mixed i j hn
  · exact (M.mixed j i (fun h => hn h.swap)).swap
  · rcases le_total i j with h | h
    · exact ⟨_, _, .right ((M.gap i).trans_le (M.high.monotone h)), .inr (.inr ⟨i, rfl, rfl⟩)⟩
    · exact ⟨_, _, .left ((M.gap j).trans_le (M.high.monotone h)), .inr (.inl ⟨j, rfl, rfl⟩)⟩

private lemma Matching.classify (M : Matching A B) (x y : ℕ) :
    Loses (· ∈ Set.range B) x y ↔ Target A B x y := by
  rw [Loses]
  constructor
  · intro h; by_contra hn
    obtain ⟨u, v, hm, ht⟩ := M.reaches x y hn
    exact h u v hm ((M.classify u v).mpr ht)
  · intro ht u v hm hw
    exact M.avoids ht hm ((M.classify u v).mp hw)
termination_by x + y
decreasing_by all_goals exact Move.lt_sum hm

-- Positive-indexed Beatty heights, indexed here from zero.
private noncomputable def seq (r : ℝ) (k : ℕ) : ℕ := ⌊((k + 1 : ℕ) : ℝ) * r⌋₊

private lemma seq_mono {r : ℝ} (hr : 1 ≤ r) : StrictMono (seq r) := by
  apply strictMono_nat_of_lt_succ; intro k
  have hnon : 0 ≤ ((k + 1 : ℕ) : ℝ) * r := mul_nonneg (by positivity) (by linarith)
  have h : ((k + 1 : ℕ) : ℝ) * r + 1 ≤ ((k + 1 + 1 : ℕ) : ℝ) * r := by
    push_cast; nlinarith
  exact Nat.lt_of_succ_le (by simpa only [seq, Nat.floor_add_one hnon] using Nat.floor_mono h)

private lemma mem_range_seq (r : ℝ) (hr : 0 ≤ r) (x : ℕ) :
    (x : ℤ) ∈ {beattySeq r k | k > 0} ↔ x ∈ Set.range (seq r) := by
  constructor
  · rintro ⟨k, hk, he⟩
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n + 1 : ℕ) := ⟨k.toNat - 1, by omega⟩
    exact ⟨n, by simpa [seq, beattySeq, Int.floor_toNat] using congrArg Int.toNat he⟩
  · rintro ⟨n, rfl⟩
    refine ⟨(n + 1 : ℕ), by positivity, ?_⟩
    simp only [seq, beattySeq, Int.cast_natCast]
    exact (Int.natCast_floor_eq_floor (mul_nonneg (by positivity) hr)).symm

private lemma beatty_matching {α β : ℝ} (hb : 2 < β) (hirr : Irrational β)
    (hs : α⁻¹ + β⁻¹ = 1) : Matching (seq α) (seq β) := by
  have hc : β.HolderConjugate α := Real.holderConjugate_iff.mpr ⟨by linarith, by rwa [add_comm]⟩
  have ha := hc.symm.lt
  have hp : α * β = β + α := by
    field_simp [hc.ne_zero, hc.symm.ne_zero] at hs; linarith
  have ha2 : α < 2 := by
    by_contra! he
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ β - 1 by linarith)]
  have partition (x : ℕ) (hx : 0 < x) :
      (x ∈ Set.range (seq β) ∧ x ∉ Set.range (seq α)) ∨
      (x ∈ Set.range (seq α) ∧ x ∉ Set.range (seq β)) := by
    have h : (x : ℤ) ∈ ({n : ℤ | 0 < n}) := by
      change (0 : ℤ) < x; exact_mod_cast hx
    rw [← hirr.beattySeq_symmDiff_beattySeq_pos hc, Set.mem_symmDiff,
      mem_range_seq β hc.nonneg, mem_range_seq α hc.symm.nonneg] at h
    exact h
  have hpos (i : ℕ) : 0 < seq α i := Nat.le_floor (by
    push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hc.symm.nonneg])
  refine ⟨seq_mono ha.le, seq_mono (by linarith), hpos, ?_, ?_, ?_⟩
  · intro i
    have hn : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
    have hl : seq α i < 2 * (i + 1) := (Nat.floor_lt (mul_nonneg hn.le hc.symm.nonneg)).mpr (by
      push_cast; nlinarith [mul_pos hn (sub_pos.mpr ha2)])
    have hu : 2 * (i + 1) ≤ seq β i := Nat.le_floor (by
      push_cast; nlinarith [mul_nonneg hn.le (show 0 ≤ β - 2 by linarith)])
    omega
  · intro i j he
    rcases partition _ (hpos i) with h | h
    · exact h.2 ⟨i, rfl⟩
    · exact h.2 ⟨j, he.symm⟩
  · intro x hx; exact (partition x hx).elim (fun h => .inr h.1) (fun h => .inl h.1)

/-- **The complementary Beatty pairs are precisely the losing positions.**
Let $\beta>2$ be irrational and $\alpha$ real with $1/\alpha+1/\beta=1$. Color a height red
exactly when it is $\lfloor k\beta\rfloor$ for a positive integer $k$. From heaps of arbitrary
natural sizes $x,y$, either player may reduce one heap alone, or both by positive amounts if
neither original height is red. The player who cannot move loses. The losing pairs, in either
order, are $(\lfloor n\alpha\rfloor,\lfloor n\beta\rfloor)$ for $n\ge0$ integral, including
$(0,0)$ at $n=0$.

Source: Michael Fisher and Urban Larsson, [*Chromatic Nim finds a game for your solution*](https://arxiv.org/pdf/1601.03034v2),
arXiv:1601.03034v2, 25 February 2016, §2, Theorem 1. -/
theorem loses_iff_beatty_pair {α β : ℝ} (hb : 2 < β) (hirr : Irrational β)
    (hs : α⁻¹ + β⁻¹ = 1) (x y : ℕ) :
    Loses (fun z => ∃ k : ℕ, 0 < k ∧ ⌊(k : ℝ) * β⌋₊ = z) x y ↔
      ∃ n : ℕ, (x = ⌊(n : ℝ) * α⌋₊ ∧ y = ⌊(n : ℝ) * β⌋₊) ∨
        (x = ⌊(n : ℝ) * β⌋₊ ∧ y = ⌊(n : ℝ) * α⌋₊) := by
  have hr : (fun z => ∃ k : ℕ, 0 < k ∧ ⌊(k : ℝ) * β⌋₊ = z) = (· ∈ Set.range (seq β)) := by
    funext z; apply propext; constructor
    · rintro ⟨k, hk, he⟩; cases k with
      | zero => omega
      | succ n => exact ⟨n, he⟩
    · rintro ⟨n, he⟩; exact ⟨n + 1, Nat.succ_pos _, he⟩
  rw [hr, (beatty_matching hb hirr hs).classify]
  constructor
  · rintro (h | ⟨i, hx, hy⟩ | ⟨i, hx, hy⟩)
    · exact ⟨0, .inl (by simpa using h)⟩
    · exact ⟨i + 1, .inl ⟨hx, hy⟩⟩
    · exact ⟨i + 1, .inr ⟨hx, hy⟩⟩
  · rintro ⟨(_ | i), h | h⟩
    · exact .inl (by simpa using h)
    · exact .inl (by simpa using h)
    · exact .inr (.inl ⟨i, h⟩)
    · exact .inr (.inr ⟨i, h⟩)

-- Positive multiples alternate with blocks of m nonmultiples when the modulus is m+1.
private def low (m i : ℕ) := (m + 1) * (i / m) + (i % m + 1)
private def high (m i : ℕ) := (m + 1) * (i + 1)

private lemma low_block {m r : ℕ} (hm : 0 < m) (hr : r < m) (q : ℕ) :
    low m (m * q + r) = (m + 1) * q + (r + 1) := by
  simp [low, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]

private lemma high_range (m x : ℕ) : x ∈ Set.range (high m) ↔ 0 < x ∧ m + 1 ∣ x := by
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨Nat.mul_pos (by omega) (by omega), i + 1, rfl⟩
  · rintro ⟨hx, k, rfl⟩
    cases k with
    | zero => simp at hx
    | succ k => exact ⟨k, rfl⟩

private lemma blocks_matching (m : ℕ) (hm : 0 < m) : Matching (low m) (high m) := by
  have low_eq (i) : low m i = i + i / m + 1 := by
    have := Nat.div_add_mod i m; simp only [low, Nat.add_mul, one_mul]; omega
  constructor
  · intro i j hij; rw [low_eq, low_eq]; have := Nat.div_le_div_right (c := m) hij.le; omega
  · intro i j hij; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  · intro i; rw [low_eq]; exact Nat.succ_pos _
  · intro i; rw [low_eq]; dsimp [high]
    have := Nat.div_le_self i m
    have := Nat.mul_le_mul_right (i + 1) (show 2 ≤ m + 1 by omega); omega
  · intro i j he
    have h := congrArg (· % (m + 1)) he
    have hlt := Nat.mod_lt i hm
    simp only [low, high, Nat.mul_add_mod, Nat.mod_eq_of_lt (show i % m + 1 < m + 1 by omega),
      Nat.mul_mod_right] at h
    omega
  · intro x hx; by_cases hd : m + 1 ∣ x
    · exact .inr ((high_range m x).mpr ⟨hx, hd⟩)
    · have hpos : x % (m + 1) ≠ 0 := mt Nat.dvd_of_mod_eq_zero hd
      have hlt : x % (m + 1) ≤ m := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
      refine .inl ⟨m * (x / (m + 1)) + (x % (m + 1) - 1), ?_⟩
      rw [low_block hm ((Nat.sub_lt (Nat.pos_of_ne_zero hpos) (by decide : 0 < 1)).trans_le hlt),
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hpos), Nat.div_add_mod]

/-- **Losing pairs for an integer color modulus.**
Let $b$ be an integer at least two, and let $x\le y$ be nonnegative integer heap sizes.
Color exactly the positive multiples of $b$ red. A player can reduce one heap, or both heaps
when neither starting height is red; no move loses. Besides the empty pair, the losing pairs
are $x=bn+t$, $y=b((b-1)n+t)$, with integers $n\ge0$ and $1\le t<b$. The natural difference
in this expression is $\max(b-1,0)$, which is $b-1$ in the stated range.

Source: Michael Fisher and Urban Larsson, [*Chromatic Nim finds a game for your solution*](https://arxiv.org/pdf/1601.03034v2),
arXiv:1601.03034v2, 25 February 2016, §3, Theorem 2, formula (3). -/
theorem loses_iff_integer_pair (b : ℕ) (hb : 2 ≤ b) (x y : ℕ) (hxy : x ≤ y) :
    Loses (fun z => 0 < z ∧ b ∣ z) x y ↔ (x = 0 ∧ y = 0) ∨
      ∃ n t : ℕ, 0 < t ∧ t < b ∧ x = b * n + t ∧ y = b * ((b - 1) * n + t) := by
  obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
  have hm : 0 < m := by omega
  have hR : (fun z => 0 < z ∧ m + 1 ∣ z) = (· ∈ Set.range (high m)) :=
    funext fun z => propext (high_range m z).symm
  rw [hR, (blocks_matching m hm).classify]
  simp only [Nat.add_sub_cancel]
  constructor
  · rintro (h | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
    · exact .inl h
    · refine .inr ⟨i / m, i % m + 1, by omega, by have := Nat.mod_lt i hm; omega, rfl, ?_⟩
      have he := Nat.div_add_mod i m
      exact congrArg ((m + 1) * ·) (by omega)
    · exact (not_lt_of_ge hxy ((blocks_matching m hm).gap i)).elim
  · rintro (h | ⟨n, t, ht, htb, rfl, rfl⟩)
    · exact .inl h
    · refine .inr (.inl ⟨m * n + (t - 1), ?_, ?_⟩)
      · rw [low_block hm (by omega)]; omega
      · exact congrArg ((m + 1) * ·) (by omega)

end MathlibExt.GameTheory.ChromaticNim
