/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

/-! # Simultaneous best replies on a directed ring -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CyclicEffortSynchrony
open Function

/-- **One simultaneous revision of effort on a ring.** At each site $i$ the player
wishes to match the successor's previous real effort, subject to its own closed
interval with lower endpoint $L_i$ and upper endpoint $U_i$. The nearest feasible
point is the new effort. The previous profile need not be feasible. The order and
number of sites enter only through the supplied successor map.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares an agent's
own choices holding the others fixed. The interval-constrained adjustment rule is defined here. -/
def revise {I : Type*} (s : I → I) (L U x : I → ℝ) (i : I) := max (L i) (min (U i) (x (s i)))

/-- **Incompatible effort intervals erase initial conditions after one tour.**
Take a ring with a designated site and a tour length $n$. From any site its first $n$
positions, starting with that site, cover the ring. After $n$ steps the successor map
returns every site to itself; the designated site has no earlier positive return.
Each real effort interval is closed and nonempty, possibly a singleton. With no point
common to all intervals, every real initial profile produces the same profile after
$n$ simultaneous revisions; it is the unique fixed profile. Conversely, given any two
strictly ordered common points, assigning the higher only to the designated site and
the lower everywhere else gives a profile with first positive return at $n$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, gives the unilateral
incentive criterion. The comparison of revision orbits on the ring is established here. -/
theorem tours {I : Type*} [DecidableEq I] (o : I) (s : I → I) (n : ℕ)
    (tour : ∀ i j, ∃ k < n, (s^[k]) i = j) (cycle : ∀ i, (s^[n]) i = i)
    (first : ∀ k, 0 < k → k < n → (s^[k]) o ≠ o) (L U : I → ℝ) (ok : ∀ i, L i ≤ U i) :
    let step := revise s L U
    (¬ (∃ z : ℝ,∀ i, L i≤z ∧ z≤U i) → ∃! a : I → ℝ,
      step a=a ∧ ∀ x : I → ℝ, (step^[n]) x=a) ∧
      ∀ z Z : ℝ, z<Z → (∀ i, L i≤z ∧ Z≤U i) →
        let x := fun i => if i=o then Z else z
        (step^[n]) x=x ∧ ∀ k, 0<k → k<n → (step^[k]) x≠x := by
  classical
  intro step
  have unclip i a b t (ab : max (L i) (min (U i) a)<t ∧ t<max (L i) (min (U i) b)) :
      L i<t ∧ t<U i ∧ a<t ∧ t<b := by
    have cap := ab.2.trans_le (max_le (ok i) (min_le_left ..))
    rcases ab with ⟨lo, hi⟩; rw [max_lt_iff, min_lt_iff] at lo
    rw [lt_max_iff, lt_min_iff] at hi
    rcases hi with bad|⟨tu, tb⟩
    · linarith only [lo.1, bad]
    exact ⟨lo.1, cap, lo.2.resolve_left tu.not_gt, tb⟩
  have window t (x y : I → ℝ) i v
      (apart : ((step^[t]) x) i<v ∧ v<((step^[t]) y) i) :
      ∀ k<t, L ((s^[k]) i)<v ∧ v<U ((s^[k]) i) := by
    induction t generalizing i with
    | zero => omega
    | succ t ih =>
      rw [iterate_succ_apply', iterate_succ_apply'] at apart
      have w := unclip i _ _ v apart
      intro k hk; cases k with
      | zero => exact ⟨w.1, w.2.1⟩
      | succ k => exact ih (s i) w.2.2 k (by omega)
  constructor
  · intro no
    have collapse (x y : I → ℝ) : (step^[n]) x=(step^[n]) y := by
      funext i
      have notLess (v w : I → ℝ) (gap : ((step^[n]) v) i<((step^[n]) w) i) : False := by
        obtain ⟨m, lo, hi⟩ := exists_between gap; apply no; refine ⟨m, ?_⟩; intro j
        obtain ⟨k, hk, rfl⟩ := tour i j; have h := window n v w i m ⟨lo, hi⟩ k hk
        exact ⟨h.1.le, h.2.le⟩
      exact le_antisymm (le_of_not_gt (fun g => notLess y x g))
        (le_of_not_gt (fun g => notLess x y g))
    let a := (step^[n]) (fun _ => 0); refine ⟨a,⟨?_, fun x => collapse x _⟩, ?_⟩
    · change step ((step^[n]) _) = _
      rw [← iterate_succ_apply' step n (fun _ => 0), iterate_succ_apply]; exact collapse _ _
    · intro b hb; exact (hb.2 (fun _ => 0)).symm
  · intro z Z gap common x
    have signal t i : ((step^[t]) x) i=x ((s^[t]) i) := by
      induction t generalizing i with
      | zero => rfl
      | succ t ih =>
        rw [iterate_succ_apply', iterate_succ_apply]; change max _ (min _ _) = _
        rw [ih (s i)]; dsimp [x]; split_ifs
        · rw [min_eq_right (common i).2, max_eq_right ((common i).1.trans gap.le)]
        · rw [min_eq_right (gap.le.trans (common i).2), max_eq_right (common i).1]
    constructor
    · funext i; rw [signal, cycle]
    · intro k pos short eq; have v := congrFun eq o; rw [signal] at v
      simp [x, first k pos short, gap.ne] at v

end MathlibExt.GameTheory.CyclicEffortSynchrony
