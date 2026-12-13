/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! # When freely transferable club passes confer no benefit -/

@[expose] public section
namespace MathlibExt.GameTheory.ClubPassPoolingChains

/-- **Visits served by a dedicated pass division.** Two club members need $a,b$
visits in the realized state. At capacity $m$, $k≤m$ passes are assigned in advance
to the first and the rest to the second. Unused personal passes are forfeited;
with a shared pool, every pass can serve either member after demands are known.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares feasible
alternatives. The dedicated and pooled service rules are defined here. -/
def served (a b m k : ℕ) := min a k + min b (m - k)

/-- **One advance assignment order matches pooled capacity exactly for nested demand states.**
Take any set of possible nonnegative integer demands for the two members.
At every capacity, dedicated assignments can serve as many visits in every state
as freely transferable passes if and only if the realized demand pairs are totally
ordered coordinatewise. If this holds, a single sequence of pass assignments
works: never take back an existing pass when capacity rises by one. Conversely,
two states with strictly oppositely ordered demands certify a specific capacity
at which every dedicated split loses at least one visit in one of those states.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the feasible
choice comparison. The nesting criterion and obstructing capacity are derived here. -/
theorem allocations {I : Type*} (a b : I → ℕ) :
    let fit := fun m k => k≤m ∧ ∀ i, served (a i) (b i) m k=min m (a i + b i)
    let nested := ∀ i j, (a i≤a j ∧ b i≤b j) ∨ (a j≤a i ∧ b j≤b i)
    ((∀ m,∃ k, fit m k) ↔ nested) ∧
      (nested → ∃ F : ℕ → ℕ, F 0=0 ∧ (∀ m, F (m + 1)=F m ∨ F (m + 1)=F m + 1) ∧ ∀ m, fit m (F m)) ∧
        ∀ i j, a i<a j → b j<b i → let m := a i + b j + 1
          ∀ k≤m, served (a i) (b i) m k<m ∨ served (a j) (b j) m k<m := by
  classical
  intro fit nested
  let lo := fun m i => min (a i) (m - b i)
  let hi := fun m i => min m (max (a i) (m - b i))
  have interval m k (cap : k≤m) i : served (a i) (b i) m k=min m (a i + b i) ↔
      lo m i≤k ∧ k≤hi m i := by dsimp [served, lo, hi]; omega
  have fail i j (left : a i<a j) (right : b j<b i) : let m := a i + b j + 1
      ∀ k≤m, served (a i) (b i) m k<m ∨ served (a j) (b j) m k<m := by
    intro m k bound; dsimp [served, m] at *; omega
  have construct (chain : nested) : ∃ F : ℕ → ℕ, F 0=0 ∧
      (∀ m, F (m + 1)=F m ∨ F (m + 1)=F m + 1) ∧ ∀ m, fit m (F m) := by
    let pool := fun m => (Finset.range (m + 1)).filter (fun k => ∃ i, lo m i=k)
    let F := fun m => (pool m).sup id
    have bounded m i : lo m i≤m := by dsimp [lo]; omega
    have lower m i : lo m i≤F m := by
      apply Finset.le_sup (f := id) (b := lo m i)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := bounded m i; omega), i, rfl⟩
    have upper m k (h : ∀ i, lo m i≤k) : F m≤k := by
      apply Finset.sup_le; intro v hv
      obtain ⟨i, rfl⟩ := (Finset.mem_filter.mp hv).2; exact h i
    have cap m : F m≤m := upper _ _ (bounded m)
    refine ⟨F, by exact Nat.eq_zero_of_le_zero (cap 0), ?_, ?_⟩
    · intro m; have up : F (m + 1)≤F m + 1 := by
        apply upper; intro i; have h := lower m i; dsimp [lo] at h ⊢; omega
      have down : F m≤F (m + 1) := by
        apply upper; intro i; have h := lower (m + 1) i; dsimp [lo] at h ⊢; omega
      omega
    · intro m; refine ⟨cap m, ?_⟩; intro j; apply (interval m _ (cap m) j).2
      refine ⟨lower m j, upper _ _ ?_⟩; intro i
      rcases chain i j with ⟨x, y⟩|⟨x, y⟩ <;> dsimp [lo, hi] <;> omega
  refine ⟨⟨?_, ?_⟩, construct, fail⟩
  · intro all i j; by_contra! bad
    have no r s (x : a r<a s) (y : b s<b r) : False := by
      obtain ⟨k, cap, ok⟩ := all (a r + b s + 1)
      have one := ok r; have two := ok s
      rcases fail r s x y k cap with l|l <;> omega
    rcases lt_trichotomy (a i) (a j) with x|x|x
    · exact no i j x (by grind)
    · grind
    · exact no j i x (by grind)
  · intro chain m; obtain ⟨F, _, _, ok⟩ := construct chain; exact ⟨F m, ok m⟩

end MathlibExt.GameTheory.ClubPassPoolingChains
