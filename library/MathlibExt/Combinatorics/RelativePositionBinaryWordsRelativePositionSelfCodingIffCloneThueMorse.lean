/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.InfiniteWord.ThueMorse
public import MathlibExt.Combinatorics.Words.RelativePositionBinaryWords
import MathlibExt.Combinatorics.Words.ClonedWordPositions
import MathlibExt.Combinatorics.Words.ThueMorseRelativePosition

/-!
# Characterization of the cloned Thue–Morse words by their relative positions

A word over `{a, b}` starting with `a`, in which both letters occur infinitely often,
and whose relative position at `n ≥ 1` is `k` when the letter at position `n - 1` is `a`
and `-k` when it is `b`, with `k > 0`, is constant on each block of `k` consecutive letters.
The word formed by the block letters then satisfies the Thue–Morse self-coding, so the word
is the `k`-cloning of the Thue–Morse word. Conversely, this clone satisfies the relative-position
coding by `MetaMathlibExt.letterPosition_clone` and Theorem 70.

## Main results

* `MetaMathlibExt.relativePosition_self_coding_iff_clone_thueMorse`: the characterization.

## References

* Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in Binary
  Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 72
  (`jis-2025-25.1.5-thm-72`).
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Coons/coons6.pdf
-/

namespace MetaMathlibExt

-- Prefix counts at block boundaries are multiples of the block length when all
-- earlier blocks are constant.
private theorem count_mul_of_const_blocks {w : ℕ → Bool} {k : ℕ} (α : Bool) :
    ∀ (q : ℕ), (∀ i < q, ∀ j < k, w (k * i + j) = w (k * i)) →
    ∃ t, Nat.count (fun i => w i = α) (k * q) = k * t := by
  intro q
  induction q with
  | zero => intro; exact ⟨0, by rw [Nat.mul_zero, Nat.count_zero]⟩
  | succ q ih =>
    intro hconst
    obtain ⟨t, ht⟩ := ih fun i hi j hj => hconst i (hi.trans (Nat.lt_succ_self q)) j hj
    have hq : ∀ a < k, w (k * q + a) = w (k * q) := hconst q (Nat.lt_succ_self q)
    have hsplit : Nat.count (fun i => w i = α) (k * (q + 1)) =
        k * t + Nat.count (fun a => w (k * q + a) = α) k := by
      rw [Nat.mul_succ, Nat.count_add, ht]
    by_cases h : w (k * q) = α
    · have hwin : Nat.count (fun a => w (k * q + a) = α) k = k :=
        Nat.count_iff_forall.mpr fun a ha => by rw [hq a ha]; exact h
      exact ⟨t + 1, by rw [hsplit, hwin, Nat.mul_succ]⟩
    · have hwin : Nat.count (fun a => w (k * q + a) = α) k = 0 :=
        Nat.count_iff_forall_not.mpr fun a ha => by rw [hq a ha]; exact h
      exact ⟨t, by rw [hsplit, hwin, Nat.add_zero]⟩

-- The first occurrence at or after a block boundary that meets the block lies inside it.
private theorem letterPosition_succ_count_mem_block {w : ℕ → Bool} (hw : BothLettersInfinite w)
    {k q : ℕ} (α : Bool) {P : ℕ} (hPl : k * q ≤ P) (hP : w P = α) :
    k * q ≤ letterPosition w α (Nat.count (fun i => w i = α) (k * q) + 1) ∧
      letterPosition w α (Nat.count (fun i => w i = α) (k * q) + 1) ≤ P := by
  have hInf : {i | w i = α}.Infinite := bothLettersInfinite_iff.mp hw α
  rw [letterPosition_succ]
  constructor
  · exact Nat.le_nth_count hInf (k * q)
  · have hlt : Nat.count (fun i => w i = α) (k * q) < Nat.count (fun i => w i = α) (P + 1) := by
      have h1 : Nat.count (fun i => w i = α) (P + 1) = Nat.count (fun i => w i = α) P + 1 :=
        Nat.count_succ_eq_succ_count (p := fun i => w i = α) (n := P) hP
      have h2 : Nat.count (fun i => w i = α) (k * q) ≤ Nat.count (fun i => w i = α) P := by
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hPl
        rw [hr, Nat.count_add]
        exact Nat.le_add_right _ _
      omega
    have hnth := Nat.nth_lt_of_lt_count (p := fun i => w i = α) hlt
    omega

-- The signed difference of same-numbered occurrences is the relative position up to sign.
private theorem diff_eq_or_neg {w : ℕ → Bool} {α β : Bool} (hne : α ≠ β) (n : ℕ) :
    (letterPosition w β n : ℤ) - letterPosition w α n = relativePosition w n ∨
    (letterPosition w β n : ℤ) - letterPosition w α n = -relativePosition w n := by
  cases α <;> cases β
  · exact absurd rfl hne
  · exact Or.inr (by unfold relativePosition; ring)
  · exact Or.inl rfl
  · exact absurd rfl hne

-- Suppose both letters occur infinitely often in `w` and every relative position from the
-- first on is `k` or `-k`. If the letters `α ≠ β` occur `k * ta` and `k * tb` times before
-- position `k * q`, with `tb < ta`, then no position `Pa` of the block `[k * q, k * (q + 1))`
-- holds `α`: otherwise the block has fewer than `k` letters `β`, so some occurrence of `β`
-- past the block has the same number as an occurrence of `α` before it, more than `k` away.
private theorem mixed_block_unbalanced_absurd {w : ℕ → Bool} (hw : BothLettersInfinite w)
    {k q : ℕ} (hr : ∀ n, 1 ≤ n → relativePosition w n = (k : ℤ) ∨ relativePosition w n = -(k : ℤ))
    {α β : Bool} (hne : α ≠ β)
    {ta tb : ℕ} (hsa : Nat.count (fun i => w i = α) (k * q) = k * ta)
    (hsb : Nat.count (fun i => w i = β) (k * q) = k * tb) (hlt : tb < ta)
    {Pa : ℕ} (hPaL : k * q ≤ Pa) (hPaU : Pa < k * (q + 1)) (hPa : w Pa = α) : False := by
  have hkk : k * (q + 1) = k * q + k := Nat.mul_succ k q
  have hBlt : Nat.count (fun a => w (k * q + a) = β) k < k := by
    refine lt_of_le_of_ne (Nat.count_le _) fun hB => hne ?_
    have hww := Nat.count_iff_forall.mp hB (Pa - k * q) (by omega)
    rwa [Nat.add_sub_cancel' hPaL, hPa] at hww
  have hcount : Nat.count (fun i => w i = β) (k * (q + 1)) <
      Nat.count (fun i => w i = α) (k * q) := by
    have hle : k * (tb + 1) ≤ k * ta := Nat.mul_le_mul_left k hlt
    rw [hkk, Nat.count_add, hsa, hsb]
    rw [Nat.mul_succ] at hle
    omega
  have hβ := Nat.le_nth_count (bothLettersInfinite_iff.mp hw β) (k * (q + 1))
  have hα := Nat.nth_lt_of_lt_count hcount
  rw [←letterPosition_succ] at hα hβ
  set N := Nat.count (fun i => w i = β) (k * (q + 1))
  rcases diff_eq_or_neg (w := w) hne (N + 1) with h | h <;>
    rcases hr (N + 1) (Nat.le_add_left 1 N) with h' | h' <;> omega

-- Relative positions in `{k, -k}` force every block of `k` letters constant: with
-- balanced earlier counts both first occurrences land in a mixed block, and with
-- unbalanced counts the previous argument applies after swapping the letters.
private theorem const_blocks_of_mem_range {w : ℕ → Bool} (hw : BothLettersInfinite w) {k : ℕ}
    (hr : ∀ n, 1 ≤ n → relativePosition w n = (k : ℤ) ∨ relativePosition w n = -(k : ℤ)) :
    ∀ (q j : ℕ), j < k → w (k * q + j) = w (k * q) := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro j hj
    by_contra hne_j
    have hkk : k * (q + 1) = k * q + k := Nat.mul_succ k q
    have hkq : k * q < k * (q + 1) := by omega
    obtain ⟨Pa, hPaL, hPaU, hPa⟩ : ∃ Pa, k * q ≤ Pa ∧ Pa < k * (q + 1) ∧ w Pa = true := by
      cases hkk0 : w (k * q)
      · have hwj : w (k * q + j) = true := by
          rw [hkk0] at hne_j
          simpa using hne_j
        exact ⟨k * q + j, by omega, by omega, hwj⟩
      · exact ⟨k * q, le_rfl, hkq, hkk0⟩
    obtain ⟨Pb, hPbL, hPbU, hPb⟩ : ∃ Pb, k * q ≤ Pb ∧ Pb < k * (q + 1) ∧ w Pb = false := by
      cases hkk0 : w (k * q)
      · exact ⟨k * q, le_rfl, hkq, hkk0⟩
      · have hwj : w (k * q + j) = false := by
          rw [hkk0] at hne_j
          simpa using hne_j
        exact ⟨k * q + j, by omega, by omega, hwj⟩
    have hconst : ∀ i < q, ∀ j' < k, w (k * i + j') = w (k * i) :=
      fun i hi j' hj' => ih i hi j' hj'
    obtain ⟨TA, hsa⟩ := count_mul_of_const_blocks (w := w) (k := k) true q hconst
    obtain ⟨TB, hsb⟩ := count_mul_of_const_blocks (w := w) (k := k) false q hconst
    rcases lt_trichotomy TA TB with hlt | heq | hgt
    · exact mixed_block_unbalanced_absurd hw hr (α := false) (β := true) (by decide)
        hsb hsa hlt hPbL hPbU hPb
    · have hsame : Nat.count (fun i => w i = false) (k * q) =
          Nat.count (fun i => w i = true) (k * q) := by rw [hsb, hsa, heq]
      obtain ⟨hNAL, hNAU⟩ := letterPosition_succ_count_mem_block hw true hPaL hPa
      obtain ⟨hNBL, hNBU⟩ := letterPosition_succ_count_mem_block hw false hPbL hPb
      rw [hsame] at hNBL hNBU
      have hN1 : 1 ≤ Nat.count (fun i => w i = true) (k * q) + 1 := by omega
      have hrN := hr (Nat.count (fun i => w i = true) (k * q) + 1) hN1
      rw [relativePosition_eq_sub] at hrN
      rcases hrN with h | h <;> omega
    · exact mixed_block_unbalanced_absurd hw hr (α := true) (β := false) (by decide)
        hsa hsb hgt hPaL hPaU hPa

-- Infinitude of both letters passes from a word to the word read off at multiples.
private theorem infinite_of_precomp_div {v s : ℕ → Bool} {k : ℕ} (hk : 0 < k)
    (h : ∀ j, s j = v (j / k)) (hw : BothLettersInfinite s) : BothLettersInfinite v := by
  rw [bothLettersInfinite_iff] at hw ⊢
  intro α
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨j, hj, hgt⟩ := (hw α).exists_gt (k * (N + 1))
  refine ⟨j / k, ?_, ?_⟩
  · change v (j / k) = α
    rw [←h j]
    exact hj
  · have hle : (N + 1) * k ≤ j := by
      have hkk : (N + 1) * k = k * (N + 1) := mul_comm _ _
      omega
    have hdiv := (Nat.le_div_iff_mul_le hk).mpr hle
    omega

/-- **Characterization of the cloned Thue–Morse words by their relative positions.** Let $k > 1$
be an integer, let $w = \ell_0 \ell_1 \ell_2 \cdots$ be an infinite word over $\{a, b\}$ that starts
with $a$ and in which both letters occur infinitely often, and let $r$ be its relative position
function. Then $r(n) = k$ when $\ell_{n-1} = a$ and $r(n) = -k$ when $\ell_{n-1} = b$, for all
$n \ge 1$, if and only if $w = \varphi_k(t)$, the word whose letter at position $i$ is
$t_{\lfloor i/k \rfloor}$, where $t = abbabaab\cdots$ is the Thue–Morse word (the Thue–Morse
sequence with $0$ read as $a$ and $1$ as $b$).

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 72
(`jis-2025-25.1.5-thm-72`). -/
public theorem relativePosition_self_coding_iff_clone_thueMorse (k : ℕ) (hk : 1 < k)
    {w : ℕ → Bool} (hw : BothLettersInfinite w) (h₀ : w 0 = true) :
    (∀ n, 1 ≤ n → relativePosition w n = if w (n - 1) then (k : ℤ) else -k) ↔
      w = fun i => !thueMorse (i / k) := by
  have hk' : 0 < k := by omega
  constructor
  · intro h
    have hr : ∀ n, 1 ≤ n → relativePosition w n = (k : ℤ) ∨ relativePosition w n = -(k : ℤ) := by
      intro n hn
      rw [h n hn]
      by_cases hw' : w (n - 1) = true <;> simp [hw']
    have hconst := const_blocks_of_mem_range hw hr
    set u : ℕ → Bool := fun i => w (k * i) with hu
    have hwu : w = fun i => u (i / k) := by
      funext i
      have hci := hconst (i / k) (i % k) (Nat.mod_lt i hk')
      rw [Nat.div_add_mod i k] at hci
      simpa [hu] using hci
    have huW : BothLettersInfinite u :=
      infinite_of_precomp_div hk' (fun j => by simpa using congrFun hwu j) hw
    have hu0 : u 0 = true := by simpa [hu] using h₀
    have hucode : ∀ n, 1 ≤ n → relativePosition u n = if u (n - 1) then (1 : ℤ) else -1 := by
      intro n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hclone := (letterPosition_clone huW k m 1 le_rfl (by omega : 1 ≤ k)).2.2
      rw [←hwu] at hclone
      have hcode := h (m * k + 1) (by omega)
      rw [hclone] at hcode
      simp only [Nat.add_sub_cancel] at hcode
      have hwm : w (m * k) = u m := by
        have h2 := congrFun hwu (m * k)
        simpa [Nat.mul_div_cancel m hk'] using h2
      rw [hwm] at hcode
      have hk0 : (k : ℤ) ≠ 0 := by exact_mod_cast ne_of_gt hk'
      by_cases hum : u m = true <;>
        simp only [hum, Bool.false_eq_true, ↓reduceIte, add_tsub_cancel_right, Int.reduceNeg]
          at hcode ⊢
      · have h2 : (k : ℤ) * relativePosition u (m + 1) = (k : ℤ) * 1 := by
          rw [mul_one]
          exact hcode
        exact mul_left_cancel₀ hk0 h2
      · have h2 : (k : ℤ) * relativePosition u (m + 1) = (k : ℤ) * (-1) := by
          rw [mul_neg, mul_one]
          exact hcode
        have h3 := mul_left_cancel₀ hk0 h2
        exact h3
    have hut : u = fun i => !thueMorse i :=
      (relativePosition_self_coding_iff_thueMorse huW hu0).mp hucode
    exact hwu.trans (by simp [hut])
  · rintro rfl
    have htW : BothLettersInfinite (fun i => !thueMorse i) :=
      infinite_of_precomp_div hk' (fun j => rfl) hw
    have htm0 : thueMorse 0 = false := by
      simp only [thueMorse, Nat.digits_zero, List.count_nil]
      decide
    have ht0 : (fun i => !thueMorse i) 0 = true := by simp [htm0]
    have htm := (relativePosition_self_coding_iff_thueMorse htW ht0).mpr rfl
    intro n hn
    have hj1 : 1 ≤ (n - 1) % k + 1 := by omega
    have hjk : (n - 1) % k + 1 ≤ k := by
      have hmod := Nat.mod_lt (n - 1) hk'
      omega
    have hdecomp : ((n - 1) / k) * k + ((n - 1) % k + 1) = n := by
      have hdiv := Nat.div_add_mod (n - 1) k
      rw [mul_comm ((n - 1) / k) k]
      omega
    have hclone' :
        relativePosition (fun i => !thueMorse (i / k))
            (((n - 1) / k) * k + ((n - 1) % k + 1)) =
        (k : ℤ) * relativePosition (fun i => !thueMorse i) ((n - 1) / k + 1) :=
      (letterPosition_clone htW k ((n - 1) / k) ((n - 1) % k + 1) hj1 hjk).2.2
    have hLHS : relativePosition (fun i => !thueMorse (i / k)) n =
        (k : ℤ) * relativePosition (fun i => !thueMorse i) ((n - 1) / k + 1) := by
      conv_lhs => rw [←hdecomp]
      exact hclone'
    rw [hLHS]
    have htm' : relativePosition (fun i => !thueMorse i) ((n - 1) / k + 1) =
        if (fun i => !thueMorse i) ((n - 1) / k) then (1 : ℤ) else -1 := by
      have hh := htm ((n - 1) / k + 1) (Nat.succ_le_succ (Nat.zero_le _))
      simpa using hh
    rw [htm']
    have hweq : (fun i => !thueMorse (i / k)) (n - 1) = (fun i => !thueMorse i) ((n - 1) / k) := rfl
    rw [hweq]
    by_cases htb : (fun i => !thueMorse (i / k)) ((n - 1) / k) = true <;> simp [htb]

end MetaMathlibExt
