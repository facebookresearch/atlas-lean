/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Topology.MetricSpace.Defs

/-!
# Discrete Fréchet distance with simultaneous steps

For two nonempty finite sequences in the same metric space, `discreteFrechetSimultaneous`
minimizes the maximum point distance along a grid walk in which each step advances one index or
both. The source uses Euclidean distance; the definition uses the distance of an arbitrary metric
space.

The definition adapts that of `discreteFrechet` in
`CSLibExt.Algorithms.Lean.Geometry.DiscreteFrechet`, including its walk that shows that a walk
exists, with the diagonal step added and the number of steps left free.

## References

* Karl Bringmann, *Why walking the dog takes time: Fréchet distance has no strongly subquadratic
  algorithms unless SETH fails*, in 2014 IEEE 55th Annual Symposium on Foundations of Computer
  Science (FOCS 2014), pp. 661–670 (not read; unverified); read in
  [arXiv:1404.1448v2](https://arxiv.org/abs/1404.1448v2): §2, p. 6.
-/

public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

/-- **Discrete Fréchet distance with simultaneous steps.** Let `p` and `q` be sequences of
`n + 1` and `m + 1` points in the same metric space (`n, m : ℕ`); empty sequences are not inputs.
A walk is a sequence of `K + 1` index pairs, in zero-based indices, starting at `(0, 0)` and ending
at `(n, m)`, in which each step adds `(1, 0)`, `(0, 1)` or `(1, 1)` to the current pair. The leash
length of a walk is the maximum of `dist (p i) (q j)` over its pairs `(i, j)`, both endpoints
included, and the distance is the minimum leash length over all walks, of any number `K` of steps;
at least one walk exists, even when either sequence is a single point. The value is at most the
leash length of every walk (`discreteFrechetSimultaneous_le_leash`) and equals that of some walk
(`exists_walk_leash_eq_discreteFrechetSimultaneous`). The tests prove that the value for two copies
of `(0, 10)` in `ℝ` is `0`, where `discreteFrechet`, whose steps advance exactly one index,
gives `10`.

This is the discrete Fréchet distance of Karl Bringmann, *Why walking the dog takes time: Fréchet
distance has no strongly subquadratic algorithms unless SETH fails*, §2, p. 6 of
arXiv:1404.1448v2, with `dist` in place of Euclidean distance. -/
noncomputable def discreteFrechetSimultaneous {X : Type*} [MetricSpace X] {n m : ℕ}
    (p : Fin (n + 1) → X) (q : Fin (m + 1) → X) : ℝ := by
  classical
  let walks : (K : ℕ) → Finset (Fin (K + 1) → Fin (n + 1) × Fin (m + 1)) := fun K =>
    (Finset.univ : Finset (Fin (K + 1) → Fin (n + 1) × Fin (m + 1))).filter fun w =>
      w 0 = (0, 0) ∧ w (Fin.last K) = (Fin.last n, Fin.last m) ∧
        ∀ t : Fin K,
          ((w t.succ).1.val = (w t.castSucc).1.val + 1 ∧ (w t.succ).2 = (w t.castSucc).2) ∨
          ((w t.succ).1 = (w t.castSucc).1 ∧ (w t.succ).2.val = (w t.castSucc).2.val + 1) ∨
          ((w t.succ).1.val = (w t.castSucc).1.val + 1 ∧
            (w t.succ).2.val = (w t.castSucc).2.val + 1)
  -- Each step raises `i + j` by at least one, so a walk has at most `n + m` steps and the lengths
  -- below reach every walk; `discreteFrechetSimultaneous_le_leash` proves this bound.
  let leashes : Finset ℝ := (Finset.range (n + m + 1)).biUnion fun K =>
    (walks K).image fun w =>
      Finset.univ.sup' Finset.univ_nonempty fun t => dist (p (w t).1) (q (w t).2)
  have hLeashes : leashes.Nonempty := by
    -- Advance along the first sequence until it ends, then along the second.
    let w : Fin (n + m + 1) → Fin (n + 1) × Fin (m + 1) :=
      fun t => (⟨min t.val n, by omega⟩, ⟨t.val - n, by have := t.isLt; omega⟩)
    have hw : w ∈ walks (n + m) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, fun t => ?_⟩
      · exact Prod.ext (Fin.ext (by simp [w])) (Fin.ext (by simp [w]))
      · exact Prod.ext (Fin.ext (by simp [w])) (Fin.ext (by simp [w]))
      · by_cases h : t.val < n
        · exact Or.inl ⟨by simp only [w, Fin.val_succ, Fin.val_castSucc]; omega,
            Fin.ext (by simp only [w, Fin.val_succ, Fin.val_castSucc]; omega)⟩
        · exact Or.inr (Or.inl ⟨Fin.ext (by simp only [w, Fin.val_succ, Fin.val_castSucc]; omega),
            by simp only [w, Fin.val_succ, Fin.val_castSucc]; omega⟩)
    exact ⟨_, Finset.mem_biUnion.mpr ⟨n + m, Finset.mem_range.mpr (by omega),
      Finset.mem_image_of_mem _ hw⟩⟩
  exact leashes.min' hLeashes

/-- **The discrete Fréchet distance with simultaneous steps is at most every leash length.** For
sequences `p` and `q` of `n + 1` and `m + 1` points in a metric space and every walk `w` of `K + 1`
index pairs from `(0, 0)` to `(n, m)` whose steps add `(1, 0)`, `(0, 1)` or `(1, 1)`, the value
`discreteFrechetSimultaneous p q` is at most the maximum of `dist (p i) (q j)` over the pairs
`(i, j)` of `w`. -/
theorem discreteFrechetSimultaneous_le_leash {X : Type*} [MetricSpace X] {n m : ℕ}
    (p : Fin (n + 1) → X) (q : Fin (m + 1) → X) {K : ℕ}
    (w : Fin (K + 1) → Fin (n + 1) × Fin (m + 1)) (h0 : w 0 = (0, 0))
    (hlast : w (Fin.last K) = (Fin.last n, Fin.last m))
    (hstep : ∀ t : Fin K,
      ((w t.succ).1.val = (w t.castSucc).1.val + 1 ∧ (w t.succ).2 = (w t.castSucc).2) ∨
      ((w t.succ).1 = (w t.castSucc).1 ∧ (w t.succ).2.val = (w t.castSucc).2.val + 1) ∨
      ((w t.succ).1.val = (w t.castSucc).1.val + 1 ∧
        (w t.succ).2.val = (w t.castSucc).2.val + 1)) :
    discreteFrechetSimultaneous p q ≤
      Finset.univ.sup' Finset.univ_nonempty fun t => dist (p (w t).1) (q (w t).2) := by
  classical
  have hsum : ∀ t : Fin (K + 1), t.val ≤ (w t).1.val + (w t).2.val := by
    intro t
    induction t using Fin.induction with
    | zero => simp
    | succ t ih =>
      rw [Fin.val_succ]
      rw [Fin.val_castSucc] at ih
      rcases hstep t with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h2' := congrArg Fin.val h2
        omega
      · have h1' := congrArg Fin.val h1
        omega
      · omega
  have hK : K ≤ n + m := by
    have h := hsum (Fin.last K)
    rw [hlast] at h
    simpa using h
  exact Finset.min'_le _ _ (Finset.mem_biUnion.mpr ⟨K, Finset.mem_range.mpr (by omega),
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hlast, hstep⟩)⟩)

/-- **Some walk attains the discrete Fréchet distance with simultaneous steps.** For sequences `p`
and `q` of `n + 1` and `m + 1` points in a metric space, there is a walk `w` of `K + 1` index pairs,
for some `K`, from `(0, 0)` to `(n, m)` whose steps add `(1, 0)`, `(0, 1)` or `(1, 1)`, such that
the maximum of `dist (p i) (q j)` over the pairs `(i, j)` of `w` equals
`discreteFrechetSimultaneous p q`. -/
theorem exists_walk_leash_eq_discreteFrechetSimultaneous {X : Type*} [MetricSpace X] {n m : ℕ}
    (p : Fin (n + 1) → X) (q : Fin (m + 1) → X) :
    ∃ (K : ℕ) (w : Fin (K + 1) → Fin (n + 1) × Fin (m + 1)), w 0 = (0, 0) ∧
      w (Fin.last K) = (Fin.last n, Fin.last m) ∧
      (∀ t : Fin K,
      ((w t.succ).1.val = (w t.castSucc).1.val + 1 ∧ (w t.succ).2 = (w t.castSucc).2) ∨
      ((w t.succ).1 = (w t.castSucc).1 ∧ (w t.succ).2.val = (w t.castSucc).2.val + 1) ∨
      ((w t.succ).1.val = (w t.castSucc).1.val + 1 ∧
        (w t.succ).2.val = (w t.castSucc).2.val + 1)) ∧
      Finset.univ.sup' Finset.univ_nonempty (fun t => dist (p (w t).1) (q (w t).2)) =
        discreteFrechetSimultaneous p q := by
  classical
  have hmem : discreteFrechetSimultaneous p q ∈ _ := Finset.min'_mem _ _
  obtain ⟨K, -, hK⟩ := Finset.mem_biUnion.mp hmem
  obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp hK
  obtain ⟨-, h0, hlast, hstep⟩ := Finset.mem_filter.mp hw
  exact ⟨K, w, h0, hlast, hstep, hwv⟩

end Cslib.Algorithms.Lean.Geometry
