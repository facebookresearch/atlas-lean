/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Relation
public import MathlibExt.NumberTheory.Digits.CommaDangerSuccessor

/-!
# Shifting non-escaping comma values to the next base

For `b ≥ 3` and `k ≥ 3`, increasing the penultimate digit by one and keeping the last digit
embeds the non-escaping values of `[(b - 1)^k - (b - 1)^2, (b - 1)^k)` in the non-escaping
values of `[b^k - b², b^k)`. Non-escaping means that no reachable term is at least the right
endpoint. The bound `k ≥ 3` ensures that these intervals have the leading digit used in the
source's argument; at `k = 2`, for example, the base-three path from `3` stops at `4`, but its
shift `8` escapes in base four. The internal step for a positive last digit reduces that digit
by one, so comparison of paths in the two bases can be done by induction on the last digit.

## References

* Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other Bases*,
  Journal of Integer Sequences 28 (2025), Article 25.5.5, §4, Lemmas 14 and 15, pp. 11–12.
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Dougherty/dough3.html
* Éric Angelini, Michael S. Branicky, Giovanni Resta, N. J. A. Sloane, and David W. Wilson,
  *The Comma Sequence: A Simple Sequence With Bizarre Properties*, The Fibonacci Quarterly
  62 (2024), 215–232, §5 (comma successors and terminal values).
-/

namespace MetaMathlibExt

private def dangerNum (c k r s : ℕ) : ℕ := c ^ k - c ^ 2 + r * c + s

private def StaysBelow (c k n : ℕ) : Prop :=
  ∀ t, Relation.ReflTransGen (IsCommaSucc c) n t → t < c ^ k

private theorem dangerNum_lt_pow_iff {c k r s : ℕ} (hc : 2 ≤ c) (hk : 3 ≤ k) (hs : s < c) :
    dangerNum c k r s < c ^ k ↔ r < c := by
  have hp : c ^ 2 ≤ c ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  calc
    dangerNum c k r s < c ^ k ↔ r * c + s < c ^ 2 := by
      simp only [dangerNum]
      omega
    _ ↔ r < c := by
      rw [Nat.pow_two, ← Nat.add_zero (c * c), Nat.mul_add_lt_iff_of_lt hs (by omega : 0 < c)]
      omega

private theorem dangerNum_last_digit {c k r s : ℕ} (hk : 3 ≤ k) (hs : s < c) :
    dangerNum c k r s % c = s := by
  have hbase : (c ^ k - c ^ 2) % c = 0 := by
    apply Nat.mod_eq_zero_of_dvd (Nat.dvd_sub ?_ ?_) <;>
      simpa only [Nat.pow_one] using Nat.pow_dvd_pow c (show 1 ≤ _ by omega)
  rw [dangerNum, Nat.add_assoc, Nat.add_mod, hbase, Nat.mul_add_mod_of_lt hs,
    Nat.zero_add, Nat.mod_eq_of_lt hs]

/-- If `dangerNum c k r s = dangerNum c k r' s'` and `s, s' < c`, then `r = r'` and `s = s'`. -/
private theorem dangerNum_inj {c k r s r' s' : ℕ} (hs : s < c) (hs' : s' < c)
    (h : dangerNum c k r s = dangerNum c k r' s') : r = r' ∧ s = s' := by
  have hdigits : s + c * r = s' + c * r' := by
    rw [dangerNum, dangerNum, Nat.mul_comm r c, Nat.mul_comm r' c] at h
    omega
  obtain ⟨hq, hm⟩ := (Nat.div_mod_unique (by omega : 0 < c)).2 ⟨hdigits, hs⟩
  obtain ⟨hq', hm'⟩ := (Nat.div_mod_unique (by omega : 0 < c)).2 ⟨rfl, hs'⟩
  exact ⟨hq.symm.trans hq', hm.symm.trans hm'⟩

/-- For `c ≥ 2`, `k ≥ 3`, `r < c` and `0 < s < c`, `m` is a base-`c` comma successor of
`dangerNum c k r s` iff `m = dangerNum c k (r + s + 1) (s - 1)` (the carry) with `m < c^k`,
or `m = dangerNum c k r s + c * s + 1` with `c^k ≤ m`. -/
private theorem isCommaSucc_dangerNum_iff {c k r s m : ℕ} (hc : 2 ≤ c) (hk : 3 ≤ k)
    (hr : r < c) (hs : s < c) (hs₀ : 0 < s) :
    IsCommaSucc c (dangerNum c k r s) m ↔
      (m = dangerNum c k (r + s + 1) (s - 1) ∧ m < c ^ k) ∨
      (m = dangerNum c k r s + c * s + 1 ∧ c ^ k ≤ m) := by
  have hlo : c ^ k - c ^ 2 ≤ dangerNum c k r s := by simp [dangerNum, Nat.add_assoc]
  have hcarry : dangerNum c k r s + c * s + (c - 1) = dangerNum c k (r + s + 1) (s - 1) := by
    simp only [dangerNum, Nat.add_mul, Nat.one_mul, Nat.mul_comm c s]
    omega
  rw [isCommaSucc_iff_near_pow hc hk hlo ((dangerNum_lt_pow_iff hc hk hs).2 hr),
    dangerNum_last_digit hk hs, hcarry]

private theorem dangerNum_succ_iff_digits {c k x y r s : ℕ} (hc : 2 ≤ c) (hk : 3 ≤ k)
    (hx : x < c) (hy : 0 < y) (hyc : y < c) (hr : r < c) (hs : s < c) :
    IsCommaSucc c (dangerNum c k x y) (dangerNum c k r s) ↔ r = x + y + 1 ∧ s = y - 1 := by
  have hm := (dangerNum_lt_pow_iff hc hk hs).2 hr
  rw [isCommaSucc_dangerNum_iff hc hk hx hyc hy]
  simp only [hm, Nat.not_le_of_lt hm, and_true, and_false, or_false]
  constructor
  · exact dangerNum_inj hs (by omega : y - 1 < c)
  · rintro ⟨rfl, rfl⟩
    rfl

/-- For `0 < y < b - 1` (which forces `b ≥ 3`), writing
`overline{(x, y)}_c = c^k - c² + x c + y` (the base-`c` numeral `(c - 1, …, c - 1, x, y)_c` with
`k` digits), `overline{(x, y)}_{b-1}` has comma successor `overline{(r, s)}_{b-1}` in base `b - 1`
if and only if `overline{(x + 1, y)}_b` has comma successor `overline{(r + 1, s)}_b` in base `b`.
Stated for `k ≥ 3`, so that the leading digit is `c - 1` as the proof uses; the paper's standing
`k ≥ 2` fails at `k = 2`: for `b = 4`, `x = 0`, `y = 1`, `r = 1`, `s = 2`, the base-`3` successor
of `1` is `5 = overline{(1, 2)}_3`, but the base-`4` successor of `5 = overline{(1, 1)}_4` is `11`,
not `10 = overline{(2, 2)}_4`. The bound `b ≥ 3`, which the source assumes, is derived here from
`0 < y < b - 1`.

Source: Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other
Bases*, Journal of Integer Sequences 28 (2025), Article 25.5.5,
Lemma 14 (`jis-2025-25.5.5-lem-14`). -/
public theorem commaSucc_overline_iff (b k x y r s : ℕ) (hk : 3 ≤ k)
    (hx : x < b - 1) (hy : 0 < y) (hyb : y < b - 1) (hr : r < b - 1) (hs : s < b - 1) :
    IsCommaSucc (b - 1) ((b - 1) ^ k - (b - 1) ^ 2 + x * (b - 1) + y)
        ((b - 1) ^ k - (b - 1) ^ 2 + r * (b - 1) + s) ↔
      IsCommaSucc b (b ^ k - b ^ 2 + (x + 1) * b + y) (b ^ k - b ^ 2 + (r + 1) * b + s) := by
  have hb : 3 ≤ b := by omega
  change IsCommaSucc (b - 1) (dangerNum (b - 1) k x y) (dangerNum (b - 1) k r s) ↔
    IsCommaSucc b (dangerNum b k (x + 1) y) (dangerNum b k (r + 1) s)
  rw [dangerNum_succ_iff_digits (by omega) hk hx hy hyb hr hs,
    dangerNum_succ_iff_digits (by omega) hk (by omega) hy (by omega) (by omega) (by omega)]
  omega

-- An internal move carries in the units digit; an exit adds `1` instead of `c - 1`.
private theorem staysBelow_pos_digit {c k r s : ℕ} (hc : 2 ≤ c) (hk : 3 ≤ k)
    (hr : r < c) (hs : s < c) (hs₀ : 0 < s) :
    StaysBelow c k (dangerNum c k r s) ↔
      if r + s + 1 < c then StaysBelow c k (dangerNum c k (r + s + 1) (s - 1))
      else ¬ (c ≤ r + s ∨ (r = 0 ∧ s + 1 = c)) := by
  let n := dangerNum c k r s
  let next := dangerNum c k (r + s + 1) (s - 1)
  have hn : n < c ^ k := (dangerNum_lt_pow_iff hc hk hs).2 hr
  have hshort : next < c ^ k ↔ r + s + 1 < c := dangerNum_lt_pow_iff hc hk (by omega)
  have hexit : c ^ k ≤ n + c * s + 1 ↔ c ≤ r + s ∨ (r = 0 ∧ s + 1 = c) := by
    by_cases hlast : s + 1 = c
    · have he : n + c * s + 1 = dangerNum c k (r + s + 1) 0 := by
        simp only [n, dangerNum, Nat.add_mul, Nat.one_mul, Nat.add_zero, Nat.mul_comm c s]
        omega
      rw [he, ← Nat.not_lt, dangerNum_lt_pow_iff hc hk (by omega : 0 < c)]
      omega
    · have he : n + c * s + 1 = dangerNum c k (r + s) (s + 1) := by
        simp only [n, dangerNum, Nat.add_mul, Nat.mul_comm c s]
        omega
      rw [he, ← Nat.not_lt, dangerNum_lt_pow_iff hc hk (show s + 1 < c by omega)]
      omega
  have hsucc (m : ℕ) : IsCommaSucc c n m ↔
      (m = next ∧ r + s + 1 < c) ∨
      (m = n + c * s + 1 ∧ (c ≤ r + s ∨ (r = 0 ∧ s + 1 = c))) := by
    rw [isCommaSucc_dangerNum_iff hc hk hr hs hs₀]
    exact or_congr (and_congr_right fun hm => hm ▸ hshort) (and_congr_right fun hm => hm ▸ hexit)
  by_cases hi : r + s + 1 < c
  · rw [ite_eq_left hi]
    have hnotExit : ¬ (c ≤ r + s ∨ (r = 0 ∧ s + 1 = c)) := by omega
    have hstep (m : ℕ) : IsCommaSucc c n m ↔ m = next := by simp [hsucc, hi, hnotExit]
    constructor
    · intro h t ht
      exact h t (.head ((hstep next).2 rfl) ht)
    · intro h t ht
      rcases ht.cases_head with rfl | ⟨m, hm, hmt⟩
      · exact hn
      · obtain rfl := (hstep m).1 hm
        exact h t hmt
  · rw [ite_eq_right hi]
    constructor
    · intro h he
      have hstep := (hsucc _).2 (Or.inr ⟨rfl, he⟩)
      exact (Nat.not_lt_of_ge (hexit.2 he)) (h _ (.single hstep))
    · intro he t ht
      rcases ht.cases_head with rfl | ⟨m, hm, _⟩
      · exact hn
      · rcases (hsucc m).1 hm with ⟨_, h⟩ | ⟨_, h⟩
        · exact (hi h).elim
        · exact (he h).elim

-- The maximal last digit always exits; a zero first moves to that digit in the same row.
private theorem not_staysBelow_last_digit {c k r : ℕ} (hc : 2 ≤ c) (hk : 3 ≤ k)
    (hr : r < c) : ¬ StaysBelow c k (dangerNum c k r (c - 1)) := by
  rw [staysBelow_pos_digit hc hk hr (by omega) (by omega), ite_eq_right (by omega)]
  omega

private theorem not_staysBelow_zero_digit {c k r : ℕ} (hc : 2 ≤ c) (hk : 3 ≤ k)
    (hr : r < c) : ¬ StaysBelow c k (dangerNum c k r 0) := by
  have hn := (dangerNum_lt_pow_iff hc hk (show 0 < c by omega)).2 hr
  have hlo : c ^ k - c ^ 2 ≤ dangerNum c k r 0 := by simp [dangerNum]
  have hstep : IsCommaSucc c (dangerNum c k r 0) (dangerNum c k r (c - 1)) := by
    apply (isCommaSucc_iff_near_pow hc hk hlo hn).2
    refine Or.inl ⟨?_, (dangerNum_lt_pow_iff hc hk (by omega)).2 hr⟩
    rw [dangerNum_last_digit hk (show 0 < c by omega)]
    simp [dangerNum]
  intro h
  apply not_staysBelow_last_digit hc hk hr
  intro t ht
  exact h t (.head hstep ht)

-- The only exception to the reverse implication is the image of `(0, c - 1)`.
private theorem staysBelow_shift_iff {c k r s : ℕ} (hc : 2 ≤ c) (hk : 3 ≤ k)
    (hr : r < c) (hs : s < c) (he : r ≠ 0 ∨ s + 1 ≠ c) :
    StaysBelow c k (dangerNum c k r s) ↔
      StaysBelow (c + 1) k (dangerNum (c + 1) k (r + 1) s) := by
  induction s generalizing r with
  | zero =>
    exact iff_of_false (not_staysBelow_zero_digit hc hk hr)
      (not_staysBelow_zero_digit (by omega) hk (by omega))
  | succ s ih =>
    rw [staysBelow_pos_digit hc hk hr hs (by omega),
      staysBelow_pos_digit (by omega : 2 ≤ c + 1) hk (by omega) (by omega) (by omega)]
    by_cases hstep : r + (s + 1) + 1 < c
    · rw [ite_eq_left hstep, ite_eq_left (by omega : (r + 1) + (s + 1) + 1 < c + 1)]
      have hrow : (r + 1) + (s + 1) + 1 = (r + (s + 1) + 1) + 1 := by omega
      rw [hrow]
      exact ih hstep (by omega) (Or.inl (by omega))
    · rw [ite_eq_right hstep, ite_eq_right (by omega : ¬ (r + 1) + (s + 1) + 1 < c + 1)]
      omega

/-- For `b ≥ 3`, with `I_k(c)` the initial values in `[c^k - c², c^k)` whose base-`c` comma sequence
never reaches `c^k` (`k ≥ 3`), the map `f(overline{(r, s)}_{b-1}) = overline{(r + 1, s)}_b` sends
`I_k(b - 1)` injectively into `I_k(b)`, and every element of `I_k(b)` outside its image is
`overline{(1, b - 2)}_b` or some `overline{(0, y)}_b` with `0 < y < b - 1`.

Source: Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other
Bases*, Journal of Integer Sequences 28 (2025), Article 25.5.5,
Lemma 15 (`jis-2025-25.5.5-lem-15`). -/
public theorem commaNotReach_shift_injection (b k : ℕ) (hb : 3 ≤ b) (hk : 3 ≤ k) :
    let I : ℕ → Set ℕ := fun c =>
      {v | c ^ k - c ^ 2 ≤ v ∧ v < c ^ k ∧
        ∀ t, Relation.ReflTransGen (IsCommaSucc c) v t → t < c ^ k}
    (∀ r s, r < b - 1 → s < b - 1 → (b - 1) ^ k - (b - 1) ^ 2 + r * (b - 1) + s ∈ I (b - 1) →
      b ^ k - b ^ 2 + (r + 1) * b + s ∈ I b) ∧
    (∀ r s r' s', r < b - 1 → s < b - 1 → r' < b - 1 → s' < b - 1 →
      b ^ k - b ^ 2 + (r + 1) * b + s = b ^ k - b ^ 2 + (r' + 1) * b + s' → r = r' ∧ s = s') ∧
    ∀ w ∈ I b, (¬ ∃ r s, r < b - 1 ∧ s < b - 1 ∧
        (b - 1) ^ k - (b - 1) ^ 2 + r * (b - 1) + s ∈ I (b - 1) ∧
        w = b ^ k - b ^ 2 + (r + 1) * b + s) →
      w = b ^ k - b ^ 2 + b + (b - 2) ∨ ∃ y, 0 < y ∧ y < b - 1 ∧ w = b ^ k - b ^ 2 + y := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Set.mem_ofPred_eq]
  have hc : 2 ≤ c := by omega
  have hc' : 2 ≤ c + 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro r s hr hs hv
    have hstay : StaysBelow c k (dangerNum c k r s) := hv.2.2
    have he : s + 1 ≠ c := by
      intro he
      have hmax : s = c - 1 := by omega
      exact not_staysBelow_last_digit hc hk hr (hmax ▸ hstay)
    refine ⟨by omega, (dangerNum_lt_pow_iff hc' hk (by omega)).2 (by omega), ?_⟩
    exact (staysBelow_shift_iff hc hk hr hs (Or.inr he)).1 hstay
  · intro r s r' s' _ hs _ hs' h
    have hdigits : dangerNum (c + 1) k (r + 1) s = dangerNum (c + 1) k (r' + 1) s' := h
    obtain ⟨hrow, heq⟩ := dangerNum_inj (by omega : s < c + 1) (by omega : s' < c + 1) hdigits
    exact ⟨by omega, heq⟩
  · intro w hw hmiss
    obtain ⟨hwl, hwh, hwstay⟩ := hw
    let u := w - ((c + 1) ^ k - (c + 1) ^ 2)
    let r := u / (c + 1)
    let s := u % (c + 1)
    have hs : s < c + 1 := Nat.mod_lt _ (by omega)
    have hdigits : w = dangerNum (c + 1) k r s := by
      have hsplit : r * (c + 1) + s = u := Nat.div_add_mod' _ _
      rw [dangerNum, Nat.add_assoc, hsplit]
      exact (Nat.add_sub_of_le hwl).symm
    have hr : r < c + 1 := (dangerNum_lt_pow_iff hc' hk hs).1 (hdigits ▸ hwh)
    have hstay : StaysBelow (c + 1) k (dangerNum (c + 1) k r s) := hdigits ▸ hwstay
    have hs₀ : 0 < s := by
      by_cases hz : s = 0
      · exact (not_staysBelow_zero_digit hc' hk hr (hz ▸ hstay)).elim
      · omega
    have hsc : s < c := by
      by_cases hmax : s = (c + 1) - 1
      · exact (not_staysBelow_last_digit hc' hk hr (hmax ▸ hstay)).elim
      · omega
    by_cases hr₀ : r = 0
    · right
      refine ⟨s, hs₀, hsc, ?_⟩
      simpa only [dangerNum, hr₀, Nat.zero_mul, Nat.add_zero] using hdigits
    by_cases he : r = 1 ∧ s + 1 = c
    · left
      have hlast : s = (c + 1) - 2 := by omega
      simpa only [dangerNum, he.1, Nat.one_mul, hlast] using hdigits
    exfalso
    let r₀ := r - 1
    have hr₀' : r₀ + 1 = r := Nat.sub_add_cancel (Nat.pos_of_ne_zero hr₀)
    have hrc : r₀ < c := by omega
    have hex : r₀ ≠ 0 ∨ s + 1 ≠ c := by omega
    apply hmiss
    refine ⟨r₀, s, hrc, hsc, ⟨by omega, (dangerNum_lt_pow_iff hc hk hsc).2 hrc, ?_⟩, ?_⟩
    · apply (staysBelow_shift_iff hc hk hrc hsc hex).2
      rwa [hr₀']
    · rwa [hr₀']

end MetaMathlibExt
