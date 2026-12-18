/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prove associativity of Moser’s two square-root operations

## References

* L. Moser, [*An Introduction to the Theory of Numbers*](http://www.trillia.com/moser-number.html), The Trillia Group, 2011, Miscellaneous Problems 66–67, p. 78.
-/

namespace Nat

/-- **Nearest integer square root.** Round $\sqrt n$ up from $s=\lfloor\sqrt n\rfloor$ exactly
when $n>s^2+s$. An integer radicand cannot give a half-integer square root.

Source: posed as an exercise in L. Moser, [*An Introduction to the Theory of Numbers*](http://www.trillia.com/moser-number.html), The Trillia Group, 2011, Miscellaneous Problems 66–67, p. 78, nearest-integer notation in Problem 67; the integer cutoff is derived here. -/
@[expose] public def nearestSqrt (n : ℕ) : ℕ :=
  if n ≤ n.sqrt ^ 2 + n.sqrt then n.sqrt else n.sqrt + 1

private lemma nearest_bounds (n : ℕ) : n ≤ (nearestSqrt n)^2 + nearestSqrt n ∧
    (nearestSqrt n ≠ 0 → (nearestSqrt n)^2 < n + nearestSqrt n) := by
  have h := Nat.sqrt_le n
  have h' := Nat.lt_succ_sqrt' n
  change n < (n.sqrt + 1)^2 at h'
  unfold nearestSqrt
  split
  · rename_i H; refine ⟨H, fun hn ↦ ?_⟩
    have hp := Nat.pos_of_ne_zero hn; nlinarith
  · rename_i H
    have L : n.sqrt^2 + n.sqrt + 1 ≤ n := by omega
    constructor
    · omega
    · intro _; nlinarith

private lemma nearest_unique {n r : ℕ} (hu : n ≤ r ^ 2 + r) (hl : r ≠ 0 → r ^ 2 < n + r) :
    nearestSqrt n = r := by
  obtain ⟨h,h'⟩ := nearest_bounds n
  by_contra! hn; rcases lt_or_gt_of_ne hn with hlt | hgt
  · have hr : r ≠ 0 := by omega
    have HH := Nat.mul_le_mul (by omega : nearestSqrt n + 1 ≤ r)
      (by omega : nearestSqrt n ≤ r-1)
    have H := hl hr; have he : r-1+1=r := by omega
    nlinarith
  · have hr : nearestSqrt n ≠ 0 := by omega
    have HH := Nat.mul_le_mul (by omega : r+1 ≤ nearestSqrt n)
      (by omega : r ≤ nearestSqrt n-1)
    have H := h' hr; have he : nearestSqrt n-1+1=nearestSqrt n := by omega
    nlinarith

/-- **Moser's floor and nearest-root additions.** For either $r(n)=\lfloor\sqrt n\rfloor$
or the nearest integer to $\sqrt n$, put $m*n=m+n+2r(m)r(n)$. Then $r(m*n)=r(m)+r(n)$
and $*$ is associative.

Source: posed as an exercise in L. Moser, [*An Introduction to the Theory of Numbers*](http://www.trillia.com/moser-number.html), The Trillia Group, 2011, Miscellaneous Problems 66–67, p. 78. The additive root identity and integer rounding formula are derived here. -/
public theorem moser_root_operations :
    (∀ n : ℕ, (nearestSqrt n : ℤ) = round (Real.sqrt n)) ∧
    ∀ r ∈ ({Nat.sqrt, nearestSqrt} : Set (ℕ → ℕ)),
      let f := fun m n ↦ m+n+2*r m*r n
      (∀ m n, r (f m n) = r m + r n) ∧ Std.Associative f := by
  constructor
  · intro n; symm; rw [round_eq_iff]; simp only [Set.mem_Ico, Int.cast_natCast]
    let r := nearestSqrt n
    obtain ⟨hu,hl⟩ := nearest_bounds n
    have U : (n : ℝ) ≤ (r : ℝ)^2+r := by exact_mod_cast hu
    have sq := Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)
    have pos := Real.sqrt_nonneg (n : ℝ)
    change (r : ℝ)-1/2 ≤ _ ∧ _ < (r : ℝ)+1/2
    constructor
    · by_cases hr : r = 0
      · rw [hr]; norm_num; linarith
      have L : (r : ℝ)^2+1 ≤ n+r := by exact_mod_cast (hl hr)
      by_contra! neg; nlinarith [sq_nonneg (Real.sqrt n - (r-1/2 : ℝ)),
        mul_pos (by linarith : 0 < (r:ℝ)-1/2-Real.sqrt n) (by linarith : 0 < (r:ℝ)-1/2+Real.sqrt n)]
    · by_contra! neg
      nlinarith [mul_nonneg (by linarith : 0 ≤ Real.sqrt n-((r:ℝ)+1/2))
        (by positivity : 0 ≤ Real.sqrt n+((r:ℝ)+1/2))]
  · intro r hr f
    have addroot (m n : ℕ) : r (f m n) = r m + r n := by
      rcases hr with h | h
      · change r = Nat.sqrt at h; subst r
        apply le_antisymm
        · have Hm := Nat.lt_succ_sqrt' m; have Hn := Nat.lt_succ_sqrt' n
          have H := (Nat.sqrt_lt.mpr (show f m n < (m.sqrt+n.sqrt+1)*(m.sqrt+n.sqrt+1) by
            dsimp [f]; nlinarith))
          omega
        · apply Nat.le_sqrt.mpr; dsimp [f]; nlinarith [Nat.sqrt_le m, Nat.sqrt_le n]
      · change r = nearestSqrt at h; subst r
        obtain ⟨u,v⟩ := nearest_bounds m; obtain ⟨u',v'⟩ := nearest_bounds n
        apply nearest_unique
        · dsimp [f]; nlinarith
        · intro hne; dsimp [f]
          by_cases hm : nearestSqrt m = 0
          · have hn : nearestSqrt n ≠ 0 := by omega
            rw [hm]; nlinarith [v' hn]
          by_cases hn : nearestSqrt n = 0
          · rw [hn]; nlinarith [v hm]
          nlinarith [v hm,v' hn]
    exact ⟨addroot, ⟨fun a b c ↦ by
      change f a b+c+2*r (f a b)*r c = a+f b c+2*r a*r (f b c)
      rw [addroot,addroot]; dsimp [f]; ring⟩⟩

end Nat
