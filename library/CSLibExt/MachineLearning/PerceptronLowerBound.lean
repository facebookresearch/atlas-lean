/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Perceptron

/-!
# A matching lower bound for Novikoff's perceptron mistake bound

`CSLibExt.MachineLearning.Perceptron` proves Novikoff's bound: on examples `(x, y)` with
`x ⬝ᵥ x ≤ R ^ 2`, separated by some `u` with margin `γ > 0`, the perceptron makes `k` mistakes
with `k * γ ^ 2 ≤ (u ⬝ᵥ u) * R ^ 2` (`mistakes_mul_sq_le`). This file shows that no deterministic
online learner does better in the worst case.

A deterministic online learner on `ι → K` is a map `learner : List ((ι → K) × Bool) → (ι → K) →
Bool` that predicts a label from the labelled examples seen so far and the next point, as in
`main`'s online classification, whose `OnlineClassification.mistakes learner xs` counts its
mistakes on a sequence `xs`. The adversary presents the standard basis vectors `Pi.single i 1`,
each once, and labels each with the opposite of the learner's prediction. The learner errs in every
round, so its count `OnlineClassification.mistakes learner xs` is `Fintype.card ι` (derived in the
tests), and the sequence satisfies the hypotheses of `mistakes_mul_sq_le` with `γ = 1`, `R = 1`
and `u i = sign (label of e_i)`, for which `u ⬝ᵥ u` is the dimension `Fintype.card ι`
(`exists_mistake_each_round`). So the number of mistakes, `Fintype.card ι`, equals
`(u ⬝ᵥ u) * R ^ 2 / γ ^ 2`: Novikoff's bound is attained, by every deterministic learner. This
includes the perceptron run as a learner that predicts the sign of `w ⬝ᵥ x` for its current weights
`w`, with either tie rule: each of its prediction mistakes has `sign y * (w ⬝ᵥ x) ≤ 0`, so it is a
perceptron update, and the perceptron makes at least, hence exactly, `Fintype.card ι` updates on
the sequence built against it.

## Implementation notes

The labels are built by induction on the list of basis indices, carrying the history: the label of
the next point is the negation of the learner's prediction on the history so far, and the labels of
later points are those of the induction hypothesis (`Function.update`, using that the list of
indices has no duplicates). A mistake is a prediction different from the label; this is the usual
mistake count of an online learner, not the perceptron's update rule, which also updates on a zero
margin.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.Perceptron

open Matrix

variable {ι K : Type*} [Fintype ι] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

omit [Fintype ι] [LinearOrder K] [IsStrictOrderedRing K] in
-- The adversary: along a list of distinct basis indices, after a history `h`, some labelling makes
-- the learner err in every round.
private theorem exists_labels_mistake [DecidableEq ι]
    (learner : List ((ι → K) × Bool) → (ι → K) → Bool) :
    ∀ (is : List ι), is.Nodup → ∀ h : List ((ι → K) × Bool), ∃ lab : ι → Bool,
      ∀ t (ht : t < is.length),
        learner (h ++ (is.take t).map fun j => ((Pi.single j 1 : ι → K), lab j))
          (Pi.single is[t] 1) ≠ lab is[t]
  | [], _, _ => ⟨fun _ => true, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | i :: is, hnd, h => by
      have hi : i ∉ is := (List.nodup_cons.1 hnd).1
      set b := !learner h (Pi.single i 1) with hb
      obtain ⟨lab', hlab'⟩ :=
        exists_labels_mistake learner is (List.nodup_cons.1 hnd).2 (h ++ [(Pi.single i 1, b)])
      refine ⟨Function.update lab' i b, fun t ht => ?_⟩
      have hagree : ∀ j ∈ is, Function.update lab' i b j = lab' j := fun j hj =>
        Function.update_of_ne (by rintro rfl; exact hi hj) _ _
      cases t with
      | zero =>
          simp only [List.take_zero, List.map_nil, List.append_nil, List.getElem_cons_zero,
            Function.update_self, hb]
          cases hc : learner h (Pi.single i 1) <;> simp
      | succ t =>
          have ht' : t < is.length := by simpa using ht
          have hmem : is[t] ∈ is := List.getElem_mem ht'
          have hmap : (is.take t).map (fun j => ((Pi.single j 1 : ι → K),
              Function.update lab' i b j)) =
              (is.take t).map fun j => ((Pi.single j 1 : ι → K), lab' j) :=
            List.map_congr_left fun j hj => by rw [hagree j (List.mem_of_mem_take hj)]
          simp only [List.take_succ_cons, List.map_cons, List.getElem_cons_succ,
            Function.update_self, hmap, hagree _ hmem]
          have := hlab' t ht'
          simpa [List.append_assoc] using this

omit [IsStrictOrderedRing K] in
/-- **Every deterministic online learner can be forced to err once per dimension.** Let $K$ be a
commutative ring with a linear order, $\iota$ a finite type with $k$ elements and
$v \cdot w = \sum_{i \in \iota} v_i w_i$ the dot product on $K^\iota$; a label $y$ is a Boolean,
with sign $\operatorname{sign}(y) = 1$ if $y$ is true and $-1$ otherwise. A deterministic online
learner is a map that takes the list of labelled examples seen so far and a new point of
$K^\iota$ and predicts a label. For every such learner there are a list of $k$ labelled examples
$(x_1, y_1), \dots, (x_k, y_k)$ and a vector $u \in K^\iota$ with the following properties. In
every round $t$, the learner's prediction from the examples $(x_1, y_1), \dots, (x_{t-1}, y_{t-1})$
and the point $x_t$ differs from $y_t$. Every example satisfies
$1 \le \operatorname{sign}(y_t)\,(u \cdot x_t)$ and $x_t \cdot x_t \le 1^2$. Finally,
$u \cdot u = k$.

Source: derived here. -/
theorem exists_mistake_each_round (learner : List ((ι → K) × Bool) → (ι → K) → Bool) :
    ∃ xs : List ((ι → K) × Bool), ∃ u : ι → K, xs.length = Fintype.card ι ∧
      (∀ t (ht : t < xs.length), learner (xs.take t) xs[t].1 ≠ xs[t].2) ∧
      (∀ e ∈ xs, 1 ≤ sign e.2 * (u ⬝ᵥ e.1)) ∧ (∀ e ∈ xs, e.1 ⬝ᵥ e.1 ≤ 1 ^ 2) ∧
      u ⬝ᵥ u = Fintype.card ι := by
  classical
  set is := (Finset.univ : Finset ι).toList with his
  obtain ⟨lab, hlab⟩ := exists_labels_mistake learner is (Finset.nodup_toList _) []
  refine ⟨is.map fun j => ((Pi.single j 1 : ι → K), lab j), fun j => sign (lab j), ?_, ?_, ?_,
    ?_, ?_⟩
  · simp [his]
  · intro t ht
    have ht' : t < is.length := by simpa using ht
    simpa [List.map_take] using hlab t ht'
  · intro e he
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
    simp [dotProduct_single, sign_mul_sign]
  · intro e he
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
    simp [dotProduct_single]
  · simp [dotProduct, sign_mul_sign]

end Cslib.MachineLearning.Perceptron
