/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.InfiniteWord.FibonacciWord
public import MathlibExt.Combinatorics.Words.RelativePositionBinaryWords
import MathlibExt.Combinatorics.Words.FibonacciLetterPositions
import MathlibExt.Combinatorics.Words.RelativePositionInjective

/-!
# Gap codings of words starting with b

For infinite binary words in which both letters occur infinitely often and which start with b,
the two letter-position gap codings characterize the reflected Fibonacci word and the
alternating word. Injective codings characterize the reflected Fibonacci word alone.

Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in Binary
Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5
(arXiv:2410.12173, TeX source read for the definitions).
-/

namespace MetaMathlibExt

/-- Suppose the gaps between consecutive occurrences of `α` in `w` are coded by `σ` (`h`), that
`i` and `j` are positions of `α` (`hi`, `hj`), that `n` occurrences of `α` precede `i` and `n + 1`
precede `j` (`hc`), and that `w n = β` (`hn`). Then `σ β = j - i`. -/
private theorem coded_gap {w : ℕ → Bool} {α β : Bool} {σ : Bool → ℕ}
    (h : ∀ n, 1 ≤ n → letterPosition w α (n + 1) - letterPosition w α n = σ (w (n - 1)))
    {i j n : ℕ} (hi : w i = α) (hj : w j = α) (hn : w n = β)
    (hc : Nat.count (fun k => w k = α) i = n ∧ Nat.count (fun k => w k = α) j = n + 1 := by
      simp [Nat.count_succ, *]) : σ β = j - i := by
  have hg := h (n + 1) (Nat.succ_pos n)
  rw [letterPosition_succ, letterPosition_succ, Nat.add_sub_cancel, hn, ← hc.2, ← hc.1,
    Nat.nth_count (p := fun k => w k = α) hj, Nat.nth_count (p := fun k => w k = α) hi] at hg
  exact hg.symm

/-- Suppose `α` occurs infinitely often in `w` (`hα`), the gaps between consecutive occurrences of
`α` are coded by `σ` (`h`), `i` is a position of `α` (`hi`) preceded by exactly `n` occurrences of
`α` (`hc`), `w n = β` (`hn`) and `σ β = g` (`hg`). Then the next occurrence of `α` after `i` is at
`i + g`: that position carries `α`, and every position strictly between carries the other letter. -/
private theorem coded_next {w : ℕ → Bool} {α β : Bool} {σ : Bool → ℕ}
    (hα : {i | w i = α}.Infinite)
    (h : ∀ n, 1 ≤ n → letterPosition w α (n + 1) - letterPosition w α n = σ (w (n - 1)))
    {i n g : ℕ} (hi : w i = α) (hn : w n = β) (hg : σ β = g)
    (hc : Nat.count (fun k => w k = α) i = n := by simp [Nat.count_succ, *]) :
    w (i + g) = α ∧ ∀ k, i < k → k < i + g → w k = !α := by
  have hp : Nat.nth (fun k => w k = α) n = i := hc ▸ Nat.nth_count (p := fun k => w k = α) hi
  have hd := h (n + 1) (Nat.succ_pos n)
  have hlt := Nat.nth_strictMono hα n.lt_add_one
  rw [letterPosition_succ, letterPosition_succ, Nat.add_sub_cancel, hn, hg, hp] at hd
  have hq : Nat.nth (fun k => w k = α) (n + 1) = i + g := by omega
  refine ⟨hq ▸ Nat.nth_mem_of_infinite hα (n + 1), fun k hik hk => ?_⟩
  by_contra hne
  have hle := Nat.le_nth_of_lt_nth_succ (p := fun k => w k = α) (hq ▸ hk) (by simpa using hne)
  omega

private theorem coding_head {w : ℕ → Bool} (hw : BothLettersInfinite w)
    (h₀ : w 0 = false) (σ : Bool → ℕ)
    (h : ∀ n, 1 ≤ n → letterPosition w false (n + 1) -
      letterPosition w false n = σ (w (n - 1))) : w 1 = true := by
  by_contra h₁
  rw [Bool.not_eq_true] at h₁
  have hs : σ false = 1 := coded_gap h h₀ h₁ h₀
  -- Every gap is then one, so the word is constant.
  have hall (i : ℕ) : w i = false ∧ Nat.count (fun k => w k = false) i = i := by
    induction i with
    | zero => simp [h₀]
    | succ i ih =>
      exact ⟨(coded_next hw.2 h ih.1 ih.1 hs ih.2).1, by simp [Nat.count_succ, ih]⟩
  obtain ⟨i, hi⟩ := hw.1.nonempty
  exact Bool.false_ne_true ((hall i).1.symm.trans hi)

private theorem coding_values {w : ℕ → Bool} (hw : BothLettersInfinite w)
    (h₀ : w 0 = false) (σa σb : Bool → ℕ)
    (h : ∀ n, 1 ≤ n →
      letterPosition w true (n + 1) - letterPosition w true n = σa (w (n - 1)) ∧
      letterPosition w false (n + 1) - letterPosition w false n = σb (w (n - 1))) :
    (σa false = 3 ∧ σa true = 2 ∧ σb false = 2 ∧ σb true = 1) ∨
      (σa false = 2 ∧ σa true = 2 ∧ σb false = 2 ∧ σb true = 2) := by
  have ha := fun n hn => (h n hn).1
  have hb := fun n hn => (h n hn).2
  have h₁ := coding_head hw h₀ σb hb
  -- Each coding value found so far forces the letters up to the next occurrence it codes.
  cases h2 : w 2 with
  | false =>
    have bf : σb false = 2 := coded_gap hb h₀ h2 h₀
    cases h3 : w 3 with
    | false =>
      have bt : σb true = 1 := coded_gap hb h2 h3 h₁
      obtain ⟨h5, m5⟩ := coded_next hw.2 hb h3 h2 bf
      have h4 : w 4 = true := m5 4 (by omega) (by omega)
      have af : σa false = 3 := coded_gap ha h₁ h4 h₀
      have h6 : w 6 = true := (coded_next hw.2 hb h5 h3 bf).2 6 (by omega) (by omega)
      have at' : σa true = 2 := coded_gap ha h4 h6 h₁
      omega
    | true =>
      have af : σa false = 2 := coded_gap ha h₁ h3 h₀
      cases h4 : w 4 with
      | false =>
        have bt : σb true = 2 := coded_gap hb h2 h4 h₁
        have h5 : w 5 = true := (coded_next hw.2 hb h4 h2 bf).2 5 (by omega) (by omega)
        have at' : σa true = 2 := coded_gap ha h3 h5 h₁
        omega
      | true =>
        have at' : σa true = 1 := coded_gap ha h3 h4 h₁
        obtain ⟨h6, m6⟩ := coded_next hw.1 ha h4 h2 af
        have h5 : w 5 = false := m6 5 (by omega) (by omega)
        have h7 := (coded_next hw.2 hb h5 h2 bf).1
        have h7' := (coded_next hw.1 ha h6 h3 at').1
        exact absurd (h7.symm.trans h7') Bool.false_ne_true
  | true =>
    have af : σa false = 1 := coded_gap ha h₁ h2 h₀
    cases h3 : w 3 with
    | false =>
      have bf : σb false = 3 := coded_gap hb h₀ h3 h₀
      cases h4 : w 4 with
      | false =>
        have bt : σb true = 1 := coded_gap hb h3 h4 h₁
        have h5 : w 5 = false := (coded_next hw.2 hb h4 h2 bt).1
        have m8 := (coded_next hw.2 hb h5 h3 bf).2
        have h6 : w 6 = true := m8 6 (by omega) (by omega)
        have at' : σa true = 4 := coded_gap ha h2 h6 h₁
        have h7 := (coded_next hw.1 ha h6 h2 at').2 7 (by omega) (by omega)
        exact absurd (h7.symm.trans (m8 7 (by omega) (by omega))) Bool.false_ne_true
      | true =>
        have at' : σa true = 2 := coded_gap ha h2 h4 h₁
        obtain ⟨h6, m6⟩ := coded_next hw.1 ha h4 h2 at'
        have h5 : w 5 = false := m6 5 (by omega) (by omega)
        have bt : σb true = 2 := coded_gap hb h3 h5 h₁
        have h7 := (coded_next hw.2 hb h5 h2 bt).1
        have h7' := (coded_next hw.1 ha h6 h3 af).1
        exact absurd (h7.symm.trans h7') Bool.false_ne_true
    | true =>
      have at' : σa true = 1 := coded_gap ha h2 h3 h₁
      -- Every gap of `true` is one, so `false` never occurs after position zero.
      have hall (i : ℕ) : w (i + 1) = true := by
        induction i with
        | zero => exact h₁
        | succ i ih => exact (coded_next hw.1 ha ih rfl (by cases w _ <;> assumption) rfl).1
      obtain ⟨i, hi, hpos⟩ := hw.2.exists_gt 0
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      exact absurd (hi.symm.trans (hall k)) Bool.false_ne_true

private theorem reflected_gaps :
    (∀ n, 1 ≤ n → letterPosition fibInf true (n + 1) - letterPosition fibInf true n =
      if fibInf (n - 1) then 2 else 3) ∧
    (∀ n, 1 ≤ n → letterPosition fibInf false (n + 1) - letterPosition fibInf false n =
      if fibInf (n - 1) then 1 else 2) := by
  obtain ⟨ha, hb, _⟩ := fibonacciWord_letterPosition_diff
  constructor
  · intro n hn
    cases hh : fibInf (n - 1) <;> simpa [letterPosition, hh] using hb n hn
  · intro n hn
    cases hh : fibInf (n - 1) <;> simpa [letterPosition, hh] using ha n hn

private theorem reflected_infinite : BothLettersInfinite fibInf := by
  simpa [BothLettersInfinite, and_comm] using bothLettersInfinite_fibonacciWord

private theorem reflected_relative (n : ℕ) (hn : 1 ≤ n) :
    relativePosition fibInf n = -(n : ℤ) := by
  have hr := fibonacciWord_letterPosition_diff.2.2 n hn
  simp only [relativePosition, letterPosition, Bool.not_eq_true', Bool.not_eq_false'] at hr
  unfold relativePosition letterPosition
  omega

private theorem alternating_positions :
    BothLettersInfinite (fun i => decide (i % 2 = 1)) ∧
      ∀ α n, letterPosition (fun i => decide (i % 2 = 1)) α (n + 1) =
        2 * n + α.toNat := by
  let w := fun i => decide (i % 2 = 1)
  have hm (α : Bool) (i : ℕ) : w (2 * i + α.toNat) = α := by
    cases α <;> simp [w, Bool.toNat, Nat.add_mod]
  have hi (α : Bool) : {i | w i = α}.Infinite :=
    Set.infinite_of_injective_forall_mem
      (f := fun i => 2 * i + α.toNat) (by intro i j h; dsimp at h; omega) (hm α)
  refine ⟨⟨hi true, hi false⟩, fun α n => ?_⟩
  have hc : Nat.count (fun i => w i = α) (2 * n + α.toNat) = n := by
    induction n with
    | zero => cases α <;> simp [w, Nat.count_succ]
    | succ n ih => cases α <;> simp_all [w, Nat.mul_succ, Nat.count_succ, Nat.add_mod]
  have hp := Nat.nth_count (p := fun i => w i = α) (hm α n)
  rwa [hc, ← letterPosition_succ] at hp

private theorem coding_relative {w : ℕ → Bool} (hw : BothLettersInfinite w)
    (h₀ : w 0 = false) (σa σb : Bool → ℕ)
    (h : ∀ n, 1 ≤ n →
      letterPosition w true (n + 1) - letterPosition w true n = σa (w (n - 1)) ∧
      letterPosition w false (n + 1) - letterPosition w false n = σb (w (n - 1)))
    (d : Bool) (hs : ∀ x, σa x = σb x + if d then 1 else 0) :
    ∀ n, 1 ≤ n → relativePosition w n = if d then -(n : ℤ) else -1 := by
  have h₁ := coding_head hw h₀ σb (fun n hn => (h n hn).2)
  have pa : letterPosition w true 1 = 1 := by
    simpa [letterPosition, Nat.count_succ, h₀] using
      Nat.nth_count (p := fun i => w i = true) h₁
  have pb := letterPosition_one_of_head h₀
  have step (n : ℕ) (hn : 1 ≤ n) :
      relativePosition w (n + 1) = relativePosition w n - if d then 1 else 0 := by
    obtain ⟨ha, hb⟩ := h n hn
    have sa := Nat.nth_strictMono hw.1 (show n - 1 < n + 1 - 1 by omega)
    have sb := Nat.nth_strictMono hw.2 (show n - 1 < n + 1 - 1 by omega)
    change letterPosition w true n < letterPosition w true (n + 1) at sa
    change letterPosition w false n < letterPosition w false (n + 1) at sb
    have hc := hs (w (n - 1))
    unfold relativePosition
    cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hc ⊢ <;> omega
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction k with
  | zero => simp [relativePosition, pa, pb]
  | succ k ih =>
    have ht := step (k + 1) (by omega)
    cases d <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, Nat.succ_eq_add_one] at ht ih ⊢ <;>
      omega

private theorem alternating_gap (α : Bool) (n : ℕ) (hn : 1 ≤ n) :
    letterPosition (fun i => decide (i % 2 = 1)) α (n + 1) -
      letterPosition (fun i => decide (i % 2 = 1)) α n = 2 := by
  have hp := alternating_positions.2 α (n - 1)
  rw [show n - 1 + 1 = n by omega] at hp
  have hq := alternating_positions.2 α n
  omega

private theorem alternating_relative (n : ℕ) (hn : 1 ≤ n) :
    relativePosition (fun i => decide (i % 2 = 1)) n = -1 := by
  have h := relativePosition_of_dimers (w := fun i => decide (i % 2 = 1))
    (fun i => by simp [Nat.add_mod]) n hn
  simpa using h

/-- **Gap codings single out the reflected Fibonacci word among words starting with $b$.** Let
$w = \ell_0 \ell_1 \ell_2 \cdots$ be an infinite binary word over the letters $a$ and $b$ in which
both letters occur infinitely often and $\ell_0 = b$. For a letter $\alpha$ let $p_\alpha(n)$ be
the position (counting from $0$) of the $n$-th occurrence of $\alpha$ in $w$ and
$\Delta p_\alpha(n) = p_\alpha(n+1) - p_\alpha(n)$. Call $\Delta p_a$ and $\Delta p_b$ codings of
$w$ if there are maps $\sigma_a, \sigma_b$ from $\{a, b\}$ to the natural numbers with
$\Delta p_a(n) = \sigma_a(\ell_{n-1})$ and $\Delta p_b(n) = \sigma_b(\ell_{n-1})$ for all
$n \ge 1$, and injective codings if moreover $\sigma_a$ and $\sigma_b$ are injective. Let
$\bar f = babba\cdots$ be the infinite Fibonacci word written with $b$ for $0$ and $a$ for $1$
(the Fibonacci word $f = abaab\cdots$ with $a$ and $b$ exchanged). Then $\Delta p_a$ and
$\Delta p_b$ are codings of $w$ if and only if $w = \bar f$ or $w = (ba)^\omega$, and they are
injective codings of $w$ if and only if $w = \bar f$.

The second part drops the paper's word "aperiodic": for $(ba)^\omega$ the sequences $\Delta p_a$
and $\Delta p_b$ are constant, so they are not injective codings.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Corollary 48
(`jis-2025-25.1.5-cor-48`). -/
public theorem letterPosition_diff_codings_iff_fibonacci_reflect {w : ℕ → Bool}
    (hw : BothLettersInfinite w) (h₀ : w 0 = false) :
    ((∃ σa σb : Bool → ℕ, ∀ n, 1 ≤ n →
        letterPosition w true (n + 1) - letterPosition w true n = σa (w (n - 1)) ∧
          letterPosition w false (n + 1) - letterPosition w false n = σb (w (n - 1))) ↔
        w = fibInf ∨ w = fun i => decide (i % 2 = 1)) ∧
      ((∃ σa σb : Bool → ℕ, Function.Injective σa ∧ Function.Injective σb ∧
        ∀ n, 1 ≤ n →
        letterPosition w true (n + 1) - letterPosition w true n = σa (w (n - 1)) ∧
          letterPosition w false (n + 1) - letterPosition w false n = σb (w (n - 1))) ↔
        w = fibInf)
    := by
  have hf : ∃ σa σb : Bool → ℕ, Function.Injective σa ∧ Function.Injective σb ∧
      ∀ n, 1 ≤ n →
        letterPosition fibInf true (n + 1) - letterPosition fibInf true n =
          σa (fibInf (n - 1)) ∧
        letterPosition fibInf false (n + 1) - letterPosition fibInf false n =
          σb (fibInf (n - 1)) := by
    refine ⟨(fun x => if x then 2 else 3), (fun x => if x then 1 else 2), ?_, ?_, ?_⟩
    · intro x y h
      cases x <;> cases y <;> simp_all
    · intro x y h
      cases x <;> cases y <;> simp_all
    · intro n hn
      exact ⟨reflected_gaps.1 n hn, reflected_gaps.2 n hn⟩
  have classify (σa σb : Bool → ℕ)
      (hc : ∀ n, 1 ≤ n →
        letterPosition w true (n + 1) - letterPosition w true n = σa (w (n - 1)) ∧
        letterPosition w false (n + 1) - letterPosition w false n = σb (w (n - 1))) :
      w = fibInf ∨ w = fun i => decide (i % 2 = 1) := by
    rcases coding_values hw h₀ σa σb hc with ⟨haf, hat, hbf, hbt⟩ | ⟨haf, hat, hbf, hbt⟩
    · have hr := coding_relative hw h₀ σa σb hc true
        (by intro x; cases x <;> simp [haf, hat, hbf, hbt])
      left
      apply (eq_iff_relativePosition_eq hw reflected_infinite).mpr
      intro n hn
      rw [hr n hn, reflected_relative n hn]
      rfl
    · have hr := coding_relative hw h₀ σa σb hc false
        (by intro x; cases x <;> simp [haf, hat, hbf, hbt])
      right
      apply (eq_iff_relativePosition_eq hw alternating_positions.1).mpr
      intro n hn
      rw [hr n hn, alternating_relative n hn]
      rfl
  constructor
  · constructor
    · rintro ⟨σa, σb, hc⟩
      exact classify σa σb hc
    · rintro (rfl | rfl)
      · obtain ⟨σa, σb, _, _, hc⟩ := hf
        exact ⟨σa, σb, hc⟩
      · exact ⟨(fun _ => 2), (fun _ => 2), fun n hn =>
          ⟨alternating_gap true n hn, alternating_gap false n hn⟩⟩
  · constructor
    · rintro ⟨σa, σb, ha, _, hc⟩
      rcases classify σa σb hc with hfib | halt
      · exact hfib
      · subst w
        have h₁ : σa false = 2 := by
          simpa using ((hc 1 le_rfl).1).symm.trans (alternating_gap true 1 le_rfl)
        have h₂ : σa true = 2 := by
          simpa using ((hc 2 (by decide)).1).symm.trans (alternating_gap true 2 (by decide))
        have he := ha (h₁.trans h₂.symm)
        cases he
    · rintro rfl
      exact hf

end MetaMathlibExt
