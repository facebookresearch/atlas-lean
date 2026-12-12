/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Counting stable local purification decisions around a lake -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.LocalPurificationRing

/-- **Best-response completions of adjacent actions.** True means purify and false means
pollute. Purifying costs $c$; polluting costs $D$ if neither neighbor purifies and zero
otherwise. Begin with two given bits $a,b$ and append $n$ bits, requiring each middle
bit to cost no more than switching it against its two actual neighbors. Keep precisely
those extensions ending in the specified pair $u,v$. Setting the final pair equal to
the initial pair closes a labeled ring: at length at least three each site and both of
its distinct neighbors are tested exactly once. No quotient by rotation is taken.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.3.9, p. 85, describes local damage
on a four-firm lake. The arbitrary-length labeled completion rule is defined here. -/
def completions (c D : ℝ) (u v : Bool) : ℕ → Bool → Bool → List (List Bool)
  | 0, a, b => if a=u ∧ b=v then [[]] else []
  | n + 1, a, b =>
    let cost := fun (take next : Bool) => if take then c else if a || next then 0 else D
    let tails := fun z => if cost b z ≤ cost (!b) z then completions c D u v n b z else []
    (tails false).map (false :: ·) ++ (tails true).map (true :: ·)

/-- **Exact labeled ring census under strictly costly but worthwhile purification.**
Assume $0<c<D$. Write $C_n$ for the number of closed best-response completions at length
$n$, summed over the four possible initial pairs. Each list has no repeated words. For
rings with three, four and five sites the counts are respectively $3,2,5$. For every
$n≥3$ one has $C_{n+3}=C_{n+1}+C_n$, so these initial values determine the census for all
larger rings. The count is of pure profiles: sites are labeled and each bit must be a
best response, rather than merely minimizing a global pollution criterion.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.3.9, p. 85, uses purification cost
one and damage three when all three pollute. The ring recurrence is proved here. -/
theorem census (c D : ℝ) (price : 0 < c) (damage : c < D) :
    let W := completions c D
    let C := fun n => (W false false n false false).length + (W false true n false true).length+
      (W true false n true false).length + (W true true n true true).length
    (∀ u v n a b, (W u v n a b).Nodup) ∧ C 3=3 ∧ C 4=2 ∧ C 5=5 ∧
      ∀ n, 3 ≤ n → C (n + 3)=C (n + 1) + C n := by
  intro W C
  have step00 u v n : (W u v (n + 1) false false).length=(W u v n false true).length := by
    simp [W, completions, damage.not_ge, price.le]
  have step01 u v n : (W u v (n + 1) false true).length=(W u v n true false).length := by
    simp [W, completions, damage.le, price.not_ge]
  have step10 u v n : (W u v (n + 1) true false).length=
      (W u v n false false).length + (W u v n false true).length := by
    simp [W, completions, price.le]
  have step11 u v n : (W u v (n + 1) true true).length=0 := by simp [W, completions, price.not_ge]
  have unique u v n a b : (W u v n a b).Nodup := by
    induction n generalizing a b with
    | zero => dsimp [W, completions]; split_ifs <;> simp
    | succ n ih =>
      dsimp [W, completions]; apply List.nodup_append.2; refine ⟨?_, ?_, ?_⟩
      · apply List.Nodup.map (fun _ _ h => (List.cons.inj h).2); split_ifs <;> simp [ih, W] at *
      · apply List.Nodup.map (fun _ _ h => (List.cons.inj h).2); split_ifs <;> simp [ih, W] at *
      · intro x hx y hy; obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hy; simp
  have rec0 u v n a b :
      (W u v (n + 4) a b).length=(W u v (n + 2) a b).length + (W u v (n + 1) a b).length := by
    cases a <;> cases b <;>
      simp only [Nat.add_succ, Nat.add_zero, step00, step01, step10, step11] <;> omega
  refine ⟨unique, ?_, ?_, ?_, ?_⟩
  · norm_num [C, W, completions, price.le, price.not_ge, damage.le, damage.not_ge]
  · norm_num [C, W, completions, price.le, price.not_ge, damage.le, damage.not_ge]
  · norm_num [C, W, completions, price.le, price.not_ge, damage.le, damage.not_ge]
  · intro n hn; obtain ⟨k, rfl⟩ : ∃ k, n=k + 1 := ⟨n - 1, by omega⟩
    change C (k + 4)=C (k + 2) + C (k + 1); dsimp [C]; simp_rw [rec0]; omega

end MathlibExt.GameTheory.LocalPurificationRing
