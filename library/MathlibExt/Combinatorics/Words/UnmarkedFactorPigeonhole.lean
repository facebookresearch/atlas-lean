/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Infix

/-!
# Long factors avoiding marked letters

A word is a list `w : List α`. A Boolean test `p : α → Bool` marks the letters `a` with
`p a = false`, and a factor of `w` is a block of consecutive letters, `u <:+: w` (Mathlib's
`List.IsInfix`). If `w` has `e` marked letters, they cut it into at most `e + 1` blocks of
unmarked letters holding `|w| - e` letters in all, so one of these blocks has at least
`(|w| - e) / (e + 1)` letters. In additive form: some factor `u` of `w` without marked letters
satisfies `|w| ≤ e + (e + 1) |u|`.

This pigeonhole step is the counting behind error-free seeds of approximate matches: in an
alignment, the marked letters are the error columns and the unmarked factors are runs of match
columns.

## Main results

* `List.exists_infix_forall_length_le_countP`: a word with `e` marked letters has a factor `u`
  without marked letters with `|w| ≤ e + (e + 1) |u|`.
* `List.exists_infix_forall_length_le_of_countP_le`: a word with at most `k` marked letters has
  a factor `u` without marked letters with `|w| ≤ k + (k + 1) |u|`, that is
  `|u| ≥ ⌈(|w| - k) / (k + 1)⌉`.

## References

* B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC Bioinformatics
  12 (Suppl. 9) (2011) S15, Methods, section "Definition and existence of ε-cores", proof of
  Lemma 1.
-/

@[expose] public section

namespace List

variable {α : Type*} (p : α → Bool)

/-- The pigeonhole bound with an unmarked prefix `g` carried along. -/
private theorem exists_infix_forall_length_le_aux : ∀ (w g : List α), (∀ a ∈ g, p a = true) →
    ∃ u, u <:+: g ++ w ∧ (∀ a ∈ u, p a = true) ∧
      g.length + w.length ≤
        w.countP (fun a => !p a) + (w.countP (fun a => !p a) + 1) * u.length
  | [], g, hg => ⟨g, by simp, hg, by simp⟩
  | a :: w, g, hg => by
    by_cases ha : p a = true
    · obtain ⟨u, hu, hgood, hlen⟩ := exists_infix_forall_length_le_aux w (g ++ [a]) (by
        intro b hb
        rcases mem_append.mp hb with hb | hb
        · exact hg b hb
        · rw [mem_singleton.mp hb]
          exact ha)
      have hc : (a :: w).countP (fun b => !p b) = w.countP (fun b => !p b) := by
        simp [ha]
      refine ⟨u, by simpa using hu, hgood, ?_⟩
      rw [hc]
      simp only [length_append, length_cons] at hlen ⊢
      omega
    · obtain ⟨v, hv, hvgood, hvlen⟩ := exists_infix_forall_length_le_aux w [] (by simp)
      have hc : (a :: w).countP (fun b => !p b) = w.countP (fun b => !p b) + 1 := by
        simp [ha]
      rw [hc]
      simp only [nil_append, length_nil, Nat.zero_add] at hv hvlen
      simp only [length_cons]
      by_cases hgv : g.length ≤ v.length
      · refine ⟨v, (infix_cons hv).trans (suffix_append g (a :: w)).isInfix, hvgood, ?_⟩
        have h2 : (w.countP (fun b => !p b) + 1 + 1) * v.length =
            (w.countP (fun b => !p b) + 1) * v.length + v.length := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      · refine ⟨g, (prefix_append g (a :: w)).isInfix, hg, ?_⟩
        have h1 : (w.countP (fun b => !p b) + 1) * v.length ≤
            (w.countP (fun b => !p b) + 1) * g.length :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : (w.countP (fun b => !p b) + 1 + 1) * g.length =
            (w.countP (fun b => !p b) + 1) * g.length + g.length := by
          rw [Nat.add_mul, Nat.one_mul]
        omega

/-- **A long factor avoiding marked letters.** Let $w$ be a word over $\alpha$ and let
$p : \alpha \to \mathrm{Bool}$ mark the letters $a$ with $p(a) = \mathrm{false}$; let $e$ be the
number of marked letters of $w$. Then $w$ has a factor (a block of consecutive letters) $u$
containing no marked letter with $|w| \le e + (e + 1)\,|u|$: the $e$ marked letters cut $w$ into
at most $e + 1$ blocks of unmarked letters, and one of them has at least $(|w| - e)/(e + 1)$
letters.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Definition and existence of
ε-cores", proof of Lemma 1, https://doi.org/10.1186/1471-2105-12-S9-S15 -/
theorem exists_infix_forall_length_le_countP (w : List α) :
    ∃ u, u <:+: w ∧ (∀ a ∈ u, p a = true) ∧
      w.length ≤ w.countP (fun a => !p a) + (w.countP (fun a => !p a) + 1) * u.length := by
  simpa using exists_infix_forall_length_le_aux p w [] (by simp)

/-- **A long factor avoiding at most $k$ marked letters.** Let $w$ be a word over $\alpha$, let
$p : \alpha \to \mathrm{Bool}$ mark the letters $a$ with $p(a) = \mathrm{false}$, and let $k$ be a
natural number such that $w$ has at most $k$ marked letters. Then $w$ has a factor $u$ containing
no marked letter with $|w| \le k + (k + 1)\,|u|$, that is,
$|u| \ge \lceil (|w| - k)/(k + 1) \rceil$.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Definition and existence of
ε-cores", proof of Lemma 1, https://doi.org/10.1186/1471-2105-12-S9-S15 -/
theorem exists_infix_forall_length_le_of_countP_le {w : List α} {k : ℕ}
    (hk : w.countP (fun a => !p a) ≤ k) :
    ∃ u, u <:+: w ∧ (∀ a ∈ u, p a = true) ∧ w.length ≤ k + (k + 1) * u.length := by
  obtain ⟨u, hu, hgood, hlen⟩ := exists_infix_forall_length_le_countP p w
  refine ⟨u, hu, hgood, ?_⟩
  have := Nat.mul_le_mul_right u.length (Nat.add_le_add_right hk 1)
  omega

end List
