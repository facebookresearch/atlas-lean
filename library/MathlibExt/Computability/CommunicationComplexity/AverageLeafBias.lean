/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Minimax
public import MathlibExt.Computability.CommunicationComplexity.RectangleDAG

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Convexity Finset

private theorem fixAverage {X Y : Type*} [Fintype X] [Fintype Y] (μ : StdSimplex ℝ (X × Y))
    (P : RandomizedProtocol X Y) (f : X → Y → Bool) {ε : ℝ}
    (h : P.weights.sum (fun p w => w * distError μ p f) ≤ ε) :
    ∃ p, p.depth ≤ P.cost ∧ distError μ p f ≤ ε := by
  classical
  by_contra! no
  have lt := Finset.sum_lt_sum_of_nonempty P.support_weights_nonempty fun p hp =>
    mul_lt_mul_of_pos_left (no p (show p.depth ≤ P.cost from Finset.le_sup hp))
      ((P.weights_nonneg p).lt_of_ne (Finsupp.mem_support_iff.mp hp).symm)
  have one : ∑ i ∈ P.weights.support, P.weights i = 1 := P.total
  rw [← Finset.sum_mul, one, one_mul] at lt
  exact h.not_gt lt

open scoped Classical in
/-- **Average bias of transcript rectangles.** For a randomized protocol of cost $c$ and error at
most $\varepsilon$ under a finite input
law, there is a partition into at most $2^c$ rectangles whose average bias is at least
$1-\varepsilon$. Here each rectangle contributes the larger of its two output masses: this is
its bias weighted by its input probability and gives zero for a rectangle of mass zero.

Source: Rao and Yehudayoff, [*Communication
Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf), early draft dated
2016-02-22, Chapter 3, Theorem 3.7, p. 50. The theorem bounds expected rectangle bias below by
$1-\varepsilon$ for a $c$-bit protocol. The unnormalized formulation assigning zero
contribution to a null rectangle is proved here. -/
theorem exists_partition_average_bias {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : StdSimplex ℝ (X × Y)) (P : RandomizedProtocol X Y) (f : X → Y → Bool) {ε : ℝ}
    (h : P.weights.sum (fun p w => w * distError μ p f) ≤ ε) :
    ∃ (L : Finset (List Bool)) (R : List Bool → Rectangle X Y), L.card ≤ 2 ^ P.cost ∧
      (∀ z : X × Y, ∃! t : L, z ∈ (R t.val).points) ∧
      1 - ε ≤ ∑ t ∈ L, max
        (∑ z : X × Y, if z ∈ (R t).points ∧ f z.1 z.2 = false then μ.weights z else 0)
        (∑ z : X × Y, if z ∈ (R t).points ∧ f z.1 z.2 = true then μ.weights z else 0) := by
  classical
  obtain ⟨p, hc, he⟩ := fixAverage μ P f h
  let τ (z : X × Y) := p.transcript z.1 z.2
  let R (t : List Bool) : Rectangle X Y :=
    ({x | ∃ y, p.transcript x y = t}, {y | ∃ x, p.transcript x y = t})
  have mem (t) (z : X × Y) : z ∈ (R t).points ↔ τ z = t :=
    (p.transcript_eq_iff t z.1 z.2).symm
  refine ⟨p.leaves, R, p.card_leaves_le.trans (Nat.pow_le_pow_right (by decide) hc), ?_, ?_⟩
  · intro z
    exact ⟨⟨τ z, p.transcript_mem_leaves _ _⟩, (mem _ _).mpr rfl,
      fun t ht => Subtype.ext ((mem _ _).mp ht).symm⟩
  let correct (z : X × Y) := if p.eval z.1 z.2 = f z.1 z.2 then μ.weights z else 0
  have total : (∑ z, correct z) + distError μ p f = 1 := by
    rw [distError, ← sum_add_distrib, ← μ.total_of_fintype]
    refine sum_congr rfl fun z _ => ?_
    by_cases e : p.eval z.1 z.2 = f z.1 z.2 <;> simp [correct, errorIndicator, e]
  have group : (∑ z, correct z) = ∑ t ∈ p.leaves, ∑ z ∈ univ.filter (τ · = t), correct z :=
    (sum_fiberwise_of_maps_to (fun z _ => p.transcript_mem_leaves z.1 z.2) correct).symm
  refine (show 1 - ε ≤ ∑ z, correct z by linarith).trans ?_
  rw [group]
  apply sum_le_sum
  intro t _
  let mass (b : Bool) := ∑ z : X × Y, if z ∈ (R t).points ∧ f z.1 z.2 = b then μ.weights z else 0
  change _ ≤ max (mass false) (mass true)
  obtain ⟨b, hb⟩ : ∃ b, ∀ z : X × Y, τ z = t → p.eval z.1 z.2 = b := by
    by_cases reached : ∃ z, τ z = t
    · obtain ⟨w, hw⟩ := reached
      exact ⟨_, fun z hz => p.eval_eq_of_transcript_eq (hz.trans hw.symm)⟩
    · exact ⟨false, fun z hz => (reached ⟨z, hz⟩).elim⟩
  have eq : (∑ z ∈ univ.filter (τ · = t), correct z) = mass b := by
    rw [sum_filter]
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : τ z = t
    · simp [hz, correct, hb z hz, mem, eq_comm]
    · simp [hz, mem]
  rw [eq]
  cases b <;> simp

end MathlibExt.Computability.CommunicationComplexity
