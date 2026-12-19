/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Simultaneous lossless labeling for statistical distance

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3(5),(7), p. 169. Vadhan defines statistical distance,
identifies the half-norm and gives data processing. The cancellation identity and simultaneous
labeling criterion are proved here.

Probability interpretation: for probability tables `p` and `q` on a finite space, the score
`p - q` sums to zero, so its positive mass `pos univ (p - q)` is half its ℓ¹ norm, which is the
statistical distance between `p` and `q`; the same holds after grouping by a label, since the
fibre sums of `p - q` again sum to zero. Under that reading, `simultaneous` characterizes the
labels that preserve all the statistical distances of the supplied pairs of laws. This concerns
those distances only, not sufficiency of the label for every decision problem.
-/

@[expose] public section
namespace MathlibExt.Probability.VariationPreservingTestLabels
open Finset
variable {X Y J : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

/-- **Positive mass within a set.** For a finite set `s` of observations and a real score `d`,
`pos s d` is the sum over `x ∈ s` of the positive part `max (d x) 0`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3(5),(7), p. 169. The source defines distance by a maximum
over events. This positive-part notation is local. -/
noncomputable def pos (s : Finset X) (d : X → ℝ) := ∑ x ∈ s, max (d x) 0

/-- **Cancellation under deterministic labeling.** Let `f` map a finite observation set `X` to a
finite label set `Y`, and let `d` be any real score on `X`. Give each label `y` the **sum of the
signed scores** `d x` over its fibre `{x | f x = y}`, before taking positive parts. Then the
positive mass of `d` on `X` minus the positive mass of these label sums equals the sum over
labels `y` of the minimum of the positive mass of `d` and the positive mass of `-d` on the fibre
of `y`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3(5),(7), p. 169. The source gives an inequality for
deterministic processing. This fiberwise exact loss is derived here. -/
theorem loss (f : X → Y) (d : X → ℝ) :
    let S := fun y ↦ univ.filter (fun x ↦ f x = y)
    pos univ d - pos univ (fun y ↦ ∑ x ∈ S y, d x) =
      ∑ y, min (pos (S y) d) (pos (S y) (-d)) := by
  intro S
  have total : pos univ d = ∑ y, pos (S y) d := (sum_fiberwise univ f (fun x ↦ max (d x) 0)).symm
  rw [total]; unfold pos; rw [← sum_sub_distrib]; apply sum_congr rfl; intro y _
  have e : ∑ x ∈ S y, d x = (∑ x ∈ S y, max (d x) 0) - ∑ x ∈ S y, max (-d x) 0 := by
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro x _; grind
  dsimp only [Pi.neg_apply]; rw [e]; grind

omit [Fintype X] in
private lemma positive (s : Finset X) (d : X → ℝ) : 0 < pos s d ↔ ∃ x ∈ s, 0 < d x := by
  unfold pos; rw [sum_pos_iff_of_nonneg (fun _ _ ↦ le_max_right _ _)]; simp

/-- **Simultaneous exactness is a coloring condition.** Let `f` map a finite observation set `X`
to a finite label set `Y`, and let `d j` be real scores on `X`, indexed by `j` in an arbitrary
type `J`. For each `j`, give each label the **sum of the signed scores** `d j x` over its fibre,
before taking positive parts. Then, for every `j`, the positive mass of `d j` on `X` equals the
positive mass of these label sums if and only if `f x ≠ f z` whenever some `j` has
`0 < d j x` and `d j z < 0`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3(5),(7), p. 169. Lemma 6.3 gives data processing for one pair
of laws. The conflict condition for many tests is proved here. -/
theorem simultaneous (f : X → Y) (d : J → X → ℝ) :
    (∀ j, pos univ (d j) = pos univ (fun y ↦ ∑ x with f x = y, d j x)) ↔
      ∀ j x z, 0 < d j x → d j z < 0 → f x ≠ f z := by
  let S := fun y ↦ univ.filter (fun x ↦ f x = y)
  have nn (s : Finset X) (v : X → ℝ) : 0 ≤ pos s v := sum_nonneg fun _ _ ↦ le_max_right _ _
  have zero (j : J) : (∀ y, min (pos (S y) (d j)) (pos (S y) (-d j)) = 0) ↔
      ∀ x z, 0 < d j x → d j z < 0 → f x ≠ f z := by
    constructor
    · intro h x z hx hz eq
      have a := (positive (S (f z)) (d j)).mpr ⟨x,mem_filter.mpr ⟨mem_univ _,eq⟩,hx⟩
      have b := (positive (S (f z)) (-d j)).mpr ⟨z,by simp [S],neg_pos.mpr hz⟩
      exact (lt_min a b).ne' (h _)
    · intro h y; apply le_antisymm _ (le_min (nn ..) (nn ..)); by_contra! pos'
      obtain ⟨x,hx,px⟩ := (positive _ _).mp (lt_of_lt_of_le pos' (min_le_left ..))
      obtain ⟨z,hz,pz⟩ := (positive _ _).mp (lt_of_lt_of_le pos' (min_le_right ..))
      exact h x z px (neg_pos.mp pz) ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm)
  have eq (j : J) := loss f (d j)
  constructor
  · intro h j; apply (zero j).mp; have h' := eq j
    change pos univ (d j) - pos univ (fun y ↦ ∑ x with f x = y, d j x) = _ at h'
    rw [h j,sub_self] at h'
    exact fun y ↦ (sum_eq_zero_iff_of_nonneg (fun y _ ↦ le_min (nn (S y) _) (nn (S y) _))).mp
      h'.symm y (mem_univ y)
  · intro h j; have H := (zero j).mpr (h j); have e := eq j
    change _ - _ = ∑ y, min (pos (S y) (d j)) (pos (S y) (-d j)) at e
    simp only [H,sum_const_zero,sub_eq_zero] at e; exact e

end MathlibExt.Probability.VariationPreservingTestLabels
