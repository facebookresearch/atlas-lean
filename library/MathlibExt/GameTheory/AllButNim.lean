/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SpragueGrundyValues
import Mathlib.Tactic

/-!
# All-but Nim with one or two forbidden removals

**Exact values from the empty heap onward.** Both players may reduce the same heap by any
positive amount except the listed exclusions. If the smallest exclusion is $a$, the values
in a block run from $0$ to $a-1$ twice, or three times when the exclusions are exactly
$a,2a$. Each subsequent block increases those values by $a$. The play convention is normal:
a player without a legal move loses.

Source: A. Siegel, *Finite Excluded Subtraction Sets and Infinite Modular Nim* (2005), as
stated in K. Suetsugu, Appendix A, Theorem A.2 of U. Larsson and I. Saha,
[*A brief conversation about subtraction games*](https://arxiv.org/html/2405.20054v2),
arXiv:2405.20054v2 (11 August 2024).
-/

@[expose] public section

namespace MetaMathlibExt.SpragueGrundy.AllButNim

open Finset

/-- **Game with excluded removals.** Starting from $n$ counters, either player can move from
heap $p$ to $q$ precisely if $q<p$ and the number removed is not in the finite exclusion set
$E$. Moves strictly decrease the heap, and the last player to move wins.

Source: K. Suetsugu, Appendix A in U. Larsson and I. Saha,
[*A brief conversation about subtraction games*](https://arxiv.org/html/2405.20054v2),
arXiv:2405.20054v2 (11 August 2024), rules preceding Theorem A.1. -/
abbrev game (E : Finset ℕ) (n : ℕ) : ImpartialGame where
  Pos := ℕ
  eqDec := inferInstance
  moves p := (range p).filter fun q => p - q ∉ E
  rank := id
  rank_lt := fun _ _ h => mem_range.mp (mem_filter.mp h).1
  start := n

/-- **All-but nim-value.** For a finite excluded set $E$ and heap size $n$, this is the size of
the equivalent ordinary Nim heap, using normal-play impartial-game equivalence.

Source: K. Suetsugu, Appendix A in U. Larsson and I. Saha,
[*A brief conversation about subtraction games*](https://arxiv.org/html/2405.20054v2),
arXiv:2405.20054v2 (11 August 2024), notation preceding Theorem A.1. -/
noncomputable def nimValue (E : Finset ℕ) (n : ℕ) : ℕ := (sprague_grundy (game E n)).choose

/-- **Equivalent ordinary heap.** For normal-play all-but Nim with finite excluded set $E$,
the position of size $n$ is interchangeable with an unrestricted Nim heap of size `nimValue E n`
in every disjunctive sum with another impartial game.

Source: K. Suetsugu, Appendix A in U. Larsson and I. Saha,
[*A brief conversation about subtraction games*](https://arxiv.org/html/2405.20054v2),
arXiv:2405.20054v2 (11 August 2024), for the nim-value notation before Theorem A.1;
the identification with impartial-game equivalence is made here. -/
theorem equiv_nimHeap_nimValue (E : Finset ℕ) (n : ℕ) :
    Equiv (game E n) (nimHeap (nimValue E n)) :=
  (sprague_grundy (game E n)).choose_spec

-- Certify a candidate against the actual impartial-game mex rule, proceeding down the heap.
private theorem value_of_options (E : Finset ℕ) (f : ℕ → ℕ)
    (avoid : ∀ n m, m < n → n - m ∉ E → f m ≠ f n)
    (reach : ∀ n v, v < f n → ∃ m < n, n - m ∉ E ∧ f m = v) (n : ℕ) : nimValue E n = f n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨ha, hr⟩ := spragueGrundyValue_eq_mex_options _ _ (equiv_nimHeap_nimValue E n)
    rcases lt_trichotomy (nimValue E n) (f n) with h | h | h
    · obtain ⟨m, hm, hE, hv⟩ := reach n _ h
      have eq := (ih m hm).trans hv
      exact (ha m (mem_filter.mpr ⟨mem_range.mpr hm, hE⟩) (eq ▸ equiv_nimHeap_nimValue E m)).elim
    · exact h
    · obtain ⟨m, hm, hv⟩ := hr _ h
      obtain ⟨hmn, hE⟩ := mem_filter.mp hm
      have hmn' := mem_range.mp hmn
      have eq := (equiv_nimHeap_iff_eq_of_equiv_nimHeap (equiv_nimHeap_nimValue E m) (f n)).mp hv
      exact (avoid n m hmn' hE ((ih m hmn').symm.trans eq.symm)).elim

-- Block q contains k copies of the residues r < a. Copy j has height slot a k q j r.
private def slot (a k q j r : ℕ) := r + a * (j + k * q)
private def label (a k n : ℕ) := n % a + a * (n / a / k)

private theorem label_slot {a k : ℕ} (ha : 0 < a) (hk : 0 < k) (q j r : ℕ)
    (hj : j < k) (hr : r < a) : label a k (slot a k q j r) = r + a * q := by
  simp only [label, slot, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
    Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hr, Nat.zero_add,
    Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hj]

private theorem locate {a k : ℕ} (ha : 0 < a) (hk : 0 < k) (n : ℕ) :
    ∃ q j r, j < k ∧ r < a ∧ n = slot a k q j r := by
  refine ⟨n / a / k, (n / a) % k, n % a, Nat.mod_lt _ hk, Nat.mod_lt _ ha, ?_⟩
  simp only [slot, Nat.mod_add_div]

-- Three simple properties of the forbidden distances suffice for a k-copy block.
private theorem block_formula {a k : ℕ} (ha : 0 < a) (hk : 0 < k) (E : Finset ℕ)
    (short : ∀ d < a, 0 < d → d ∉ E)
    (within : ∀ d < k, 0 < d → a * d ∈ E)
    (escape : ∀ d, 0 < d → ∃ j < k, d + a * j ∉ E) (n : ℕ) :
    nimValue E n = label a k n := by
  apply value_of_options
  · intro N M hMN legal eq
    obtain ⟨q,j,r,hj,hr,rfl⟩ := locate ha hk N
    obtain ⟨p,i,s,hi,hs,rfl⟩ := locate ha hk M
    rw [label_slot ha hk _ _ _ hi hs, label_slot ha hk _ _ _ hj hr] at eq
    have er := congrArg (· % a) eq
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] at er
    subst s
    have ep := Nat.mul_left_cancel ha (Nat.add_left_cancel eq)
    subst p
    have h := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left hMN)
    have ij : i < j := by omega
    apply legal
    simpa only [slot, Nat.add_sub_add_left, Nat.mul_add, Nat.add_sub_add_right, ← Nat.mul_sub]
      using within (j - i) (by omega) (by omega)
  · intro N v hv
    obtain ⟨q,j,r,hj,hr,rfl⟩ := locate ha hk N
    rw [label_slot ha hk _ _ _ hj hr] at hv
    let p := v / a
    let s := v % a
    have hs : s < a := Nat.mod_lt _ ha
    have ev : s + a * p = v := Nat.mod_add_div v a
    have pq : p ≤ q := by
      by_contra! h
      have le := Nat.mul_le_mul_left a h
      rw [Nat.mul_succ] at le
      omega
    rcases pq.lt_or_eq with hp | hp
    · let top := slot a k p (k - 1) s
      have step : k - 1 + k * p + 1 = k * (p + 1) := by rw [Nat.mul_succ]; omega
      have top_lt : top < slot a k q j r := calc
        top < a * (k * (p + 1)) := by rw [← step, Nat.mul_succ]; dsimp [top, slot]; omega
        _ ≤ a * (k * q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)
        _ ≤ _ := by simp only [slot, Nat.mul_add]; omega
      obtain ⟨d, hd, hE⟩ := escape (slot a k q j r - top) (by omega)
      let m := slot a k p (k - 1 - d) s
      have add_back : m + a * d = top := calc
        _ = s + a * (k - 1 - d + k * p + d) := by dsimp [m, slot]; ring
        _ = top := by dsimp [top, slot]; congr 2; omega
      exact ⟨m, by omega, (by omega : slot a k q j r - m = slot a k q j r - top + a * d) ▸ hE,
        (label_slot ha hk _ _ _ (by omega) hs).trans ev⟩
    · rw [hp] at ev
      have sr : s < r := by omega
      refine ⟨slot a k q j s, by simpa only [slot, Nat.add_lt_add_iff_right] using sr, ?_,
        (label_slot ha hk _ _ _ hj hs).trans ev⟩
      simpa only [slot, Nat.add_sub_add_right] using short (r - s) (by omega) (by omega)

/-- **One forbidden removal.** If the only excluded subtraction is $a>0$, a heap of any size
$n\ge 0$ has nim-value $(n\bmod a)+a\lfloor n/(2a)\rfloor$. Thus two copies of the length-$a$
ramp occur in each block; increasing the heap by $2a$ raises its value by $a$ from the start.

Source: A. Siegel, *Finite Excluded Subtraction Sets and Infinite Modular Nim* (2005), as
stated in K. Suetsugu, Appendix A, Theorem A.2 of U. Larsson and I. Saha,
[*A brief conversation about subtraction games*](https://arxiv.org/html/2405.20054v2),
arXiv:2405.20054v2 (11 August 2024), singleton case. -/
theorem nimValue_singleton {a : ℕ} (ha : 0 < a) (n : ℕ) :
    nimValue {a} n = n % a + a * (n / (2 * a)) := by
  have h := block_formula ha (by decide : 0 < 2) {a}
    (by intro d hd _; simpa using hd.ne)
    (by intro d hd hp; interval_cases d; simp)
    (by intro d hd; exact ⟨1, by decide, by simp; omega⟩) n
  simpa only [label, Nat.div_div_eq_div_mul, Nat.mul_comm a 2] using h

/-- **Two forbidden removals.** In normal-play one-heap all-but Nim, exclude exactly two
positive sizes $a<b$. With $k=3$ if $b=2a$ and $k=2$ otherwise, every heap $n$ has nim-value
$(n\bmod a)+a\lfloor n/(ka)\rfloor$. In particular the arithmetic shift from the first heap
is $+a$ per block of length $3a$ in the double case and $2a$ in every other case.

Source: A. Siegel, *Finite Excluded Subtraction Sets and Infinite Modular Nim* (2005), as
stated in K. Suetsugu, Appendix A, Theorem A.2 of U. Larsson and I. Saha,
[*A brief conversation about subtraction games*](https://arxiv.org/html/2405.20054v2),
arXiv:2405.20054v2 (11 August 2024), two-element case. -/
theorem nimValue_pair {a b : ℕ} (ha : 0 < a) (hab : a < b) (n : ℕ) :
    nimValue {a, b} n = n % a + a * (n / ((if b = 2 * a then 3 else 2) * a)) := by
  have short (d : ℕ) (hd : d < a) (_ : 0 < d) : d ∉ ({a, b} : Finset ℕ) := by simp; omega
  by_cases h : b = 2 * a
  · subst b
    have H := block_formula ha (by decide : 0 < 3) {a, 2 * a} short
      (by intro d hd hp; interval_cases d <;> simp [two_mul, Nat.mul_succ])
      (by intro d hd; exact ⟨2, by decide, by simp [Nat.mul_two]; omega⟩) n
    simpa only [label, Nat.div_div_eq_div_mul, Nat.mul_comm a 3, ite_true, ↓reduceIte] using H
  · have H := block_formula ha (by decide : 0 < 2) {a, b} short
      (by intro d hd hp; interval_cases d; simp)
      (by
        intro d hd
        by_cases he : d ∈ ({a, b} : Finset ℕ)
        · refine ⟨1, by decide, ?_⟩
          simp at he ⊢; omega
        · exact ⟨0, by decide, by simpa using he⟩) n
    simpa only [label, Nat.div_div_eq_div_mul, Nat.mul_comm a 2, ite_eq_right h] using H

private theorem shift_block {a k : ℕ} (ha : 0 < a) (hk : 0 < k) (n : ℕ) :
    (n + k * a) % a + a * ((n + k * a) / (k * a)) = n % a + a * (n / (k * a)) + a := by
  rw [Nat.add_mul_mod_self_right, Nat.add_div_right _ (Nat.mul_pos hk ha), Nat.mul_succ]
  omega

/-- **Block shift from heap zero.** Exclude $a,b$ with $0<a\le b$, allowing $b=a$ to denote
just one exclusion. For every $n$, the nim-value increases by $a$ on adding a block of length
$3a$ if $b=2a$, and of length $2a$ otherwise. There is no initial exceptional segment.

Source: A. Siegel, *Finite Excluded Subtraction Sets and Infinite Modular Nim* (2005), as
stated in K. Suetsugu, Appendix A, Theorem A.2 of U. Larsson and I. Saha,
[*A brief conversation about subtraction games*](https://arxiv.org/html/2405.20054v2),
arXiv:2405.20054v2 (11 August 2024), pure arithmetic periodicity and saltus. -/
theorem nimValue_add_block {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    let k := if b = 2 * a then 3 else 2
    nimValue {a, b} (n + k * a) = nimValue {a, b} n + a := by
  dsimp only
  rcases hab.lt_or_eq with h | rfl
  · rw [nimValue_pair ha h, nimValue_pair ha h]
    exact shift_block ha (by split_ifs <;> decide) n
  · have ne : a ≠ 2 * a := by omega
    simp only [ne, ↓reduceIte, insert_eq_of_mem (mem_singleton_self a), nimValue_singleton ha]
    exact shift_block ha (by decide : 0 < 2) n

end MetaMathlibExt.SpragueGrundy.AllButNim
