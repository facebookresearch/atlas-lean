/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AccessibleSets
public import MathlibExt.NumberTheory.LucasSequence

/-!
# The Lucas numbers are not $4$-accessible

Wesley's periodic $4$-coloring of the positive integers pairs residues modulo $8$ as
$\{1, 7\}$, $\{2, 4\}$, $\{3, 5\}$ and $\{0, 6\}$. No Lucas number is $0$ or $6$ modulo $8$,
so a monochromatic Lucas step has difference $2$ modulo $8$; this forces the middle term of a
monochromatic $3$-term Lucas diffsequence into a residue from which every monochromatic step
is $0$ or $6$ modulo $8$, a contradiction. Hence such a coloring admits no monochromatic
$3$-term Lucas diffsequence, and the Lucas set is not $r$-accessible for any $r \ge 4$.

This module proves `MetaMathlibExt.lucasSet_not_four_accessible`.

Source: William J. Wesley, *Improved Ramsey-Type Theorems for Fibonacci Numbers and Other
Sequences*, INTEGERS 25 (2025), Article A29.
-/

namespace MetaMathlibExt

namespace lucasSet_not_four_accessible

/-- Colors of residues modulo $8$: $0 \mapsto 3$, $1 \mapsto 0$, $2 \mapsto 1$, $3 \mapsto 2$,
$4 \mapsto 1$, $5 \mapsto 2$, $6 \mapsto 3$, $7 \mapsto 0$. -/
private def residueColor : Fin 8 → Fin 4 := fun u =>
  match u.val with
  | 0 => 3
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | 5 => 2
  | 6 => 3
  | _ => 0

/-- Wesley's $4$-coloring: the color of the residue of $x$ modulo $8$. -/
private def lucasColor (x : ℕ+) : Fin 4 :=
  residueColor ⟨(x : ℕ) % 8, Nat.mod_lt _ (by norm_num)⟩

/-- If residues $u$, $v$ and $w$ modulo $8$ have one color, then one of the differences $v - u$
and $w - v$ is $0$ or $6$ modulo $8$. -/
private lemma residueColor_step :
    ∀ u v w : Fin 8, residueColor u = residueColor v → residueColor v = residueColor w →
      (v.val - u.val : ℤ) % 8 = 0 ∨ (v.val - u.val : ℤ) % 8 = 6 ∨
        (w.val - v.val : ℤ) % 8 = 0 ∨ (w.val - v.val : ℤ) % 8 = 6 := by
  decide

/-- Twelve steps of the Lucas recurrence give $L_{n+12} = 144 L_{n+1} + 89 L_n$. -/
private lemma lucas_add_twelve (n : ℕ) :
    lucasNumber (n + 12) = 144 * lucasNumber (n + 1) + 89 * lucasNumber n := by
  have e12 : lucasNumber (n + 12) = lucasNumber (n + 11) + lucasNumber (n + 10) := rfl
  have e11 : lucasNumber (n + 11) = lucasNumber (n + 10) + lucasNumber (n + 9) := rfl
  have e10 : lucasNumber (n + 10) = lucasNumber (n + 9) + lucasNumber (n + 8) := rfl
  have e9 : lucasNumber (n + 9) = lucasNumber (n + 8) + lucasNumber (n + 7) := rfl
  have e8 : lucasNumber (n + 8) = lucasNumber (n + 7) + lucasNumber (n + 6) := rfl
  have e7 : lucasNumber (n + 7) = lucasNumber (n + 6) + lucasNumber (n + 5) := rfl
  have e6 : lucasNumber (n + 6) = lucasNumber (n + 5) + lucasNumber (n + 4) := rfl
  have e5 : lucasNumber (n + 5) = lucasNumber (n + 4) + lucasNumber (n + 3) := rfl
  have e4 : lucasNumber (n + 4) = lucasNumber (n + 3) + lucasNumber (n + 2) := rfl
  have e3 : lucasNumber (n + 3) = lucasNumber (n + 2) + lucasNumber (n + 1) := rfl
  have e2 : lucasNumber (n + 2) = lucasNumber (n + 1) + lucasNumber n := rfl
  omega

/-- The Lucas numbers modulo $8$ have period $12$. -/
private lemma lucas_mod8_period (n : ℕ) :
    lucasNumber (n + 12) % 8 = lucasNumber n % 8 := by
  rw [lucas_add_twelve]
  omega

/-- The first twelve Lucas numbers are not $0$ or $6$ modulo $8$. -/
private lemma lucas_small_ne :
    ∀ k : Fin 12, lucasNumber k.val % 8 ≠ 0 ∧ lucasNumber k.val % 8 ≠ 6 := by
  decide

/-- No Lucas number is $0$ or $6$ modulo $8$. -/
private lemma lucas_mod8_ne (n : ℕ) :
    lucasNumber n % 8 ≠ 0 ∧ lucasNumber n % 8 ≠ 6 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 12 with h | h
    · exact lucas_small_ne ⟨n, h⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
      rw [lucas_mod8_period]
      exact ih m (by omega)

/-- Wesley's coloring admits no monochromatic $3$-term Lucas diffsequence. -/
private theorem lucasColor_avoids_three : ¬ ∃ x : Fin 3 → ℕ+,
    IsMonochromatic lucasColor x ∧
      IsDDiffSequence (Set.range lucasNumber) (fun i => ((x i : ℕ) : ℤ)) := by
  rintro ⟨x, hmono, hdiff⟩
  obtain ⟨_, ⟨n₁, rfl⟩, hgap₁⟩ := hdiff 0 (by decide)
  obtain ⟨_, ⟨n₂, rfl⟩, hgap₂⟩ := hdiff 1 (by decide)
  have h := residueColor_step _ _ _ (hmono 0 1) (hmono 1 2)
  have hL₁ := lucas_mod8_ne n₁
  have hL₂ := lucas_mod8_ne n₂
  change (x 1 : ℤ) - x 0 = _ at hgap₁
  change (x 2 : ℤ) - x 1 = _ at hgap₂
  dsimp only at h
  omega

end lucasSet_not_four_accessible

open lucasSet_not_four_accessible in
/-- **The Lucas numbers are not $4$-accessible.** Let $L = \{2, 1, 3, 4, 7, \dots\}$ be the set of
Lucas numbers $L_0 = 2$, $L_1 = 1$, $L_{n+2} = L_{n+1} + L_n$. There is a coloring of the positive
integers with the colors $0, 1, 2, 3$ for which no sequence $x_0, x_1, x_2$ of positive integers is
both monochromatic and an $L$-diffsequence; and $L$ is not $r$-accessible for any $r \ge 4$.

Source: William J. Wesley, *Improved Ramsey-Type Theorems for Fibonacci Numbers and Other
Sequences*, INTEGERS 25 (2025), Article A29, Lemma 6 (`integers-2025-A29-lem-6`). -/
public theorem lucasSet_not_four_accessible :
    (∃ c : ℕ+ → Fin 4, ¬ ∃ x : Fin 3 → ℕ+,
      IsMonochromatic c x ∧ IsDDiffSequence (Set.range lucasNumber) (fun i => ((x i : ℕ) : ℤ))) ∧
    ∀ r, 4 ≤ r → ¬ IsRAccessible r (Set.range lucasNumber) := by
  refine ⟨⟨lucasColor, lucasColor_avoids_three⟩, fun r hr h => ?_⟩
  exact lucasColor_avoids_three ((h.mono _ (by decide) hr).2.2 lucasColor 3 (by decide))

end MetaMathlibExt
