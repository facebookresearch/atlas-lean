/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.NumberTheory.LucasLeonardoBraceletDecomposition
import Mathlib.Tactic.Ring

/-!
# Counting Lucas–Leonardo bracelets

For $p \ge 1$ and $n \ge 1$, the number of Lucas–Leonardo bracelets on an $n$-board is
$R_{p,n}$. The proof counts the single-tile bracelets separately from the bracelets
obtained by appending a square or a $p$-mino. At $n=p+1$, the mino and short-tile phases
are counted directly: the paper's value at zero is a convention, not a count of the
zero board in this model.

## References

* Amine Belkhir and Elif Tan, *Combinatorial Insights into Leonardo p-Numbers and
  Lucas-Leonardo p-Numbers*, INTEGERS 25 (2025), Article A57, pp. 11–12, Proposition 12.
  https://math.colgate.edu/~integers/z57/z57.pdf
-/

namespace MetaMathlibExt

public section

private theorem card_const_subtype (α : Type*) (q : Prop) [Decidable q] :
    Nat.card {_x : α // q} = if q then Nat.card α else 0 := by
  by_cases h : q
  · simpa only [h, ite_true] using (Nat.card_subtype_true (α := α))
  · have _ : IsEmpty {_x : α // q} := ⟨fun x ↦ h x.property⟩
    rw [ite_eq_right h, Nat.card_of_isEmpty]

private theorem card_bracelet_split (p n : ℕ) :
    Nat.card (lucasLeonardoBracelets p n) =
      ((if n = 1 then 1 else 0) +
        ((if n = p + 1 then p + 1 else 0) +
          ((if n = p + 1 then p * (p + 1) else 0) + (if p + 2 ≤ n then p else 0)))) +
        (Nat.card (lucasLeonardoBracelets p (n - 1)) +
          Nat.card (lucasLeonardoBracelets p (n - (p + 1)))) := by
  have hunit : Nat.card Unit = 1 := by simp [Nat.card_eq_fintype_card]
  rw [Nat.card_congr (LucasLeonardoBracelets.splitLast p n)]
  simp only [Nat.card_sum, card_const_subtype, Nat.card_fin, Nat.card_prod, hunit]

/-- **Counting Lucas–Leonardo bracelets.** For all natural numbers $p \ge 1$ and $n \ge 1$, let
$B_{p,n}$ be the set of tilings of a circular $n$-board by curved squares (length $1$), curved
$p$-minos (length $p + 1$) and at most one curved $p$-tile in one of $p$ colors, which if present
is the tile covering cell $1$ and either has length $p + 1$, in any of its $p + 1$ phases, or has
length at least $p + 2$ and starts at cell $1$. Then the number of bracelets in $B_{p,n}$ equals
the Lucas–Leonardo $p$-number $R_{p,n}$, given by $R_{p,0} = p^2 + p + 1$, $R_{p,i} = 1$ for
$1 \le i \le p$ and $R_{p,n} = R_{p,n-1} + R_{p,n-p-1} + p$ for $n > p$.

Source: Amine Belkhir and Elif Tan, *Combinatorial Insights into Leonardo `p`-Numbers and
Lucas-Leonardo `p`-Numbers*, INTEGERS 25 (2025), Article A57, Proposition 12. -/
theorem card_lucasLeonardoBracelets (p n : ℕ) (hp : 1 ≤ p) (hn : 1 ≤ n) :
    (Nat.card (lucasLeonardoBracelets p n) : ℤ) = lucasLeonardoP p n := by
  have hzero : Nat.card (lucasLeonardoBracelets p 0) = 0 := Nat.card_of_isEmpty
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hsmall : n ≤ p
    · rw [lucasLeonardoP_of_le p hn hsmall, card_bracelet_split]
      have hlt : n ≠ p + 1 := by omega
      have hle : ¬p + 2 ≤ n := by omega
      have hsub : n - (p + 1) = 0 := by omega
      by_cases hone : n = 1
      · subst n
        simp [show p ≠ 0 by omega, show ¬p + 2 ≤ 1 by omega]
      · have hprev := (ih (n - 1) (by omega) (by omega)).trans
          (lucasLeonardoP_of_le p (by omega) (show n - 1 ≤ p by omega))
        simpa [hone, hlt, hle, hsub, hzero] using hprev
    by_cases hnext : n = p + 1
    · subst n
      have hbase := lucasLeonardoP_of_le p hp le_rfl
      have hprev := (ih p (by omega) hp).trans hbase
      rw [card_bracelet_split, lucasLeonardoP_of_lt p (by omega)]
      simp only [show p + 1 ≠ 1 by omega, ite_false, ite_true, show ¬p + 2 ≤ p + 1 by omega,
        Nat.add_one_sub_one, Nat.sub_self, hzero, Nat.sub_sub, zero_add, add_zero,
        lucasLeonardoP_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_one, hprev, hbase]
      ring
    · have hlarge : p + 2 ≤ n := by omega
      rw [card_bracelet_split, lucasLeonardoP_of_lt p (by omega)]
      simp only [show n ≠ 1 by omega, hnext, hlarge, ite_false, ite_true, zero_add, Nat.cast_add,
        ← Nat.sub_sub]
      rw [ih (n - 1) (by omega) (by omega), ih (n - p - 1) (by omega) (by omega)]
      ring

end

end MetaMathlibExt
