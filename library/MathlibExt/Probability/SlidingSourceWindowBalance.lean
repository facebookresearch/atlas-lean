/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Exact extraction on consecutive sources

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.1.2, Definition 6.9, p. 173. Vadhan defines
deterministic extraction and min-entropy sources. This finite family restricts the source support
to intervals, making the exact sliding-window classification possible.
-/

@[expose] public section
namespace MathlibExt.Probability.SlidingSourceWindowBalance
open Finset

/-- **Window count.** Count the ones output by the rule on a consecutive block of integer
inputs. For a positive width $k$, division by $k$ gives the success probability on the
uniform source supported by that window.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.1.2, Definition 6.9, p. 173. The book defines the
output distribution of a deterministic extractor. This sliding family of sources is local. -/
def ones (f : ℕ → Bool) (k a : ℕ) := ∑ j ∈ range k, if f (a+j) then 1 else 0

/-- **Balance forces a repeated first block.** For positive width $k$, consider the $n+1$
consecutive windows beginning at positions zero through $n$. An exactly unbiased output bit
under the uniform distribution on each window is equivalent to an initial half-one block followed,
throughout the covered range, by repetitions of that block. The rule outside the covered range is
unrestricted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.1.2, Definition 6.9, p. 173. Definition 6.1 tests
extraction against a prescribed class of sources. The period classification for consecutive
finite supports is derived here. -/
theorem classify (f : ℕ → Bool) (k n : ℕ) (hk : 0 < k) :
    (∀ a ≤ n, 2*ones f k a = k) ↔
      2*ones f k 0 = k ∧ ∀ i < n+k, f i = f (i%k) := by
  have slide (a : ℕ) : ones f k (a+1) + (if f a then 1 else 0) =
      ones f k a + (if f (a+k) then 1 else 0) := by
    have z := sum_range_succ' (fun j ↦ if f (a+j) then 1 else 0) k
    rw [sum_range_succ] at z; simpa [ones,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using z.symm
  constructor
  · intro fair; refine ⟨fair 0 (Nat.zero_le _),?_⟩; intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro h; by_cases low : i<k
      · rw [Nat.mod_eq_of_lt low]
      · let m := i-k; have id : m+k=i := by dsimp [m]; omega
        have prior : m < i := by dsimp [m]; omega
        have a := fair m (by omega); have b := fair (m+1) (by omega)
        have count : ones f k (m+1) = ones f k m := by omega
        have l := slide m; rw [id,count] at l; have eq : f m=f i := by
          cases e : f m <;> cases d : f i <;> simp [e,d] at l <;> rfl
        rw [← eq,ih m prior (by omega),← id,Nat.add_mod_right]
  · rintro ⟨first,period⟩ a ha; induction a with
    | zero => exact first
    | succ a ih =>
      have l := slide a; have eq : f (a+k)=f a := by
        rw [period (a+k) (by omega),Nat.add_mod_right,← period a (by omega)]
      rw [eq] at l; have u := ih (by omega); omega

/-- **Number of periodic half-weight rules.** Let $k = 2h$. To each $h$-element set $S$ of
residues modulo $k$ (a subset of $\{0, \dots, k-1\}$) attach the periodic rule on positions
$0$ through $n+k-1$ that outputs one at position $i$ exactly when $i \bmod k \in S$. Distinct
such residue sets give distinct rules, so there are exactly $\binom{2h}{h}$ such periodic
half-weight rules, for every $n$. For $h=0$ the window is empty, and the only rule counted is
the one that is false everywhere.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.1.2, Definition 6.9, p. 173. Vadhan's min-entropy
bound describes a larger class of sources. The enumerator for balanced periodic rules here is
derived for consecutive supports. -/
theorem extensions (h n : ℕ) :
    let k := 2*h; let T := (range k).powersetCard h
    let rule := fun (S : Finset ℕ) (i : Fin (n+k)) ↦ decide (i.val%k ∈ S)
    (T.image rule).card = k.choose h := by
  intro k T rule; rw [card_image_of_injOn]; · simp [T]
  intro A ha B hb eq; ext j; have a := (mem_powersetCard.mp ha).1
  have b := (mem_powersetCard.mp hb).1
  by_cases lt : j<k
  · have d := congrFun eq (⟨j,by omega⟩ : Fin (n+k)); simpa [rule,Nat.mod_eq_of_lt lt] using d
  · have na : j ∉ A := fun m ↦ lt (mem_range.mp (a m))
    have nb : j ∉ B := fun m ↦ lt (mem_range.mp (b m))
    simp [na,nb]

end MathlibExt.Probability.SlidingSourceWindowBalance
