/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Crossings in a uniform random chord matching

Place the two labeled ends of each of `k` chords bijectively at `2k` ordered sites. Forgetting
chord labels and end labels gives the uniform matching: every matching has exactly `k! * 2^k`
labeled placements. Of the three pairings of four distinct sites, exactly one crosses. Thus a
fixed pair of distinct chords crosses with probability `1/3`, and the expected number of
crossings in the whole matching is `k.choose 2 / 3`. The identities below clear denominators
so division is not rounded. For `k ≥ 2` the probability of at most half that mean is bounded
by `24 * k / k.choose 2`. None of these counts conditions on a component of the crossing graph.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomChordCrossings

variable {α ι : Type*} [LinearOrder α]

/-- A chord on a linearly ordered set, represented by its endpoints in increasing order. -/
structure Chord (α : Type*) [LinearOrder α] where
  /-- The smaller endpoint. -/
  left : α
  /-- The larger endpoint. -/
  right : α
  /-- The endpoints are distinct and in increasing order. -/
  lt : left < right

/-- Two chords cross when their four endpoints strictly alternate in either order. -/
def Interleaved (u v : Chord α) : Prop :=
  (u.left < v.left ∧ v.left < u.right ∧ u.right < v.right) ∨
    (v.left < u.left ∧ u.left < v.right ∧ v.right < u.right)

/-- If `u` interleaves `v`, then `v` interleaves `u`. -/
theorem interleaved_symm {u v : Chord α} (h : Interleaved u v) : Interleaved v u :=
  h.symm

/-- No chord interleaves itself. -/
theorem not_interleaved_self (u : Chord α) : ¬ Interleaved u u := by
  simp [Interleaved]

/-- The crossing graph of an indexed chord family has an edge exactly when the two chords'
endpoints strictly alternate. -/
def crossingGraph (V : ι → Chord α) : SimpleGraph ι where
  Adj i j := Interleaved (V i) (V j)
  symm := ⟨fun _ _ => interleaved_symm⟩
  loopless := ⟨fun i => not_interleaved_self (V i)⟩

instance {u v : Chord α} : Decidable (Interleaved u v) := by
  unfold Interleaved
  infer_instance

instance (V : ι → Chord α) : DecidableRel (crossingGraph V).Adj :=
  fun _ _ => inferInstanceAs (Decidable (Interleaved _ _))

/-- For `k` labeled chords, a placement bijectively assigns their two labeled ends to `2k`
ordered sites. The chord of label `i` has the smaller and larger assigned positions
as endpoints. Uniform placements represent uniform matchings: forgetting labels and end
orientations gives the same number of representations for each matching. -/
def placedChord {k : ℕ} (σ : Fin k × Bool ≃ Fin (2 * k)) (i : Fin k) :
    Chord (Fin (2 * k)) where
  left := min (σ (i, false)) (σ (i, true))
  right := max (σ (i, false)) (σ (i, true))
  lt := min_lt_max.mpr (σ.injective.ne (by simp))

private def crossBit (a b c d : α) : ℕ :=
  if (min a b < min c d ∧ min c d < max a b ∧ max a b < max c d) ∨
     (min c d < min a b ∧ min a b < max c d ∧ max c d < max a b) then 1 else 0

-- The three ways to pair four ordered points exhaust the possibilities. Which pairing
-- crosses depends on the order, but exactly one of them does.
private theorem three_pairings {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    crossBit a b c d + crossBit a c b d + crossBit a d c b = 1 := by
  rcases lt_or_gt_of_ne hab with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne hcd with h₂ | h₂ <;>
    grind (splits := 24) [crossBit]

private theorem sum_after_swap {k : ℕ} (p q : Fin k × Bool)
    (g : (Fin k × Bool ≃ Fin (2 * k)) → ℕ) :
    ∑ σ : Fin k × Bool ≃ Fin (2 * k), g ((Equiv.swap p q).trans σ) = ∑ σ, g σ := by
  let e := (Equiv.swap p q).equivCongr (Equiv.refl (Fin (2 * k)))
  simpa [e, Equiv.equivCongr] using e.sum_comp g

/-- For distinct chord labels `i` and `j`, suppose a natural-number weight takes equal values
whenever two placements agree on each labeled endpoint of every other chord. Agreement here is
pointwise in the end label, not just equality of the unordered endpoint pairs. The sum of the
weights where `i` crosses `j` is one third of the sum over all placements. -/
theorem three_mul_weighted_crossing_sum {k : ℕ} (i j : Fin k) (hij : i ≠ j)
    (f : (Fin k × Bool ≃ Fin (2 * k)) → ℕ)
    (hf : ∀ σ τ, (∀ m, m ≠ i → m ≠ j → ∀ b, σ (m, b) = τ (m, b)) → f σ = f τ) :
    3 * (∑ σ : Fin k × Bool ≃ Fin (2 * k),
      if Interleaved (placedChord σ i) (placedChord σ j) then f σ else 0) = ∑ σ, f σ := by
  let g (σ : Fin k × Bool ≃ Fin (2 * k)) := crossBit (σ (i, false)) (σ (i, true))
    (σ (j, false)) (σ (j, true)) * f σ
  let g₂ (σ : Fin k × Bool ≃ Fin (2 * k)) := crossBit (σ (i, false)) (σ (j, false))
    (σ (i, true)) (σ (j, true)) * f σ
  let g₃ (σ : Fin k × Bool ≃ Fin (2 * k)) := crossBit (σ (i, false)) (σ (j, true))
    (σ (j, false)) (σ (i, true)) * f σ
  have hfix (σ) (b : Bool) : f ((Equiv.swap (i, true) (j, b)).trans σ) = f σ := by
    apply hf
    intro m hmi hmj c
    simp [Equiv.swap_apply_def, hmi, hmj]
  have h₂ : ∑ σ, g₂ σ = ∑ σ, g σ := by
    simpa [g, g₂, hfix, Equiv.swap_apply_def, hij, hij.symm] using
      sum_after_swap (i, true) (j, false) g
  have h₃ : ∑ σ, g₃ σ = ∑ σ, g σ := by
    simpa [g, g₃, hfix, Equiv.swap_apply_def, hij, hij.symm] using
      sum_after_swap (i, true) (j, true) g
  have hone (σ : Fin k × Bool ≃ Fin (2 * k)) : g σ + g₂ σ + g₃ σ = f σ := by
    unfold g g₂ g₃
    rw [← Nat.add_mul, ← Nat.add_mul, three_pairings, Nat.one_mul] <;>
      apply σ.injective.ne <;> simp [hij]
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun σ _ => hone σ)
  simp only [Finset.sum_add_distrib, h₂, h₃] at h
  have heq (σ) : (if Interleaved (placedChord σ i) (placedChord σ j) then f σ else 0) = g σ := by
    change (if Interleaved (placedChord σ i) (placedChord σ j) then f σ else 0) =
      (if Interleaved (placedChord σ i) (placedChord σ j) then 1 else 0) * f σ
    split <;> simp
  simp_rw [heq]
  change 3 * Finset.univ.sum g = Finset.univ.sum f
  change Finset.univ.sum g + Finset.univ.sum g + Finset.univ.sum g = Finset.univ.sum f at h
  omega

/-- In a uniform bijective placement at `2k` ordered sites, two distinct chord labels
interleave in exactly one third of all placements. -/
theorem three_mul_crossing_placements {k : ℕ} (i j : Fin k) (hij : i ≠ j) :
    3 * (∑ σ : Fin k × Bool ≃ Fin (2 * k),
      if Interleaved (placedChord σ i) (placedChord σ j) then 1 else 0) =
      Fintype.card (Fin k × Bool ≃ Fin (2 * k)) := by
  simpa using three_mul_weighted_crossing_sum i j hij (fun _ => 1) (by simp)

/-- In a uniform placement of `k` labeled chords, the expected number of unordered interleaved
pairs is `k.choose 2 / 3`. In denominator-free form, three times the sum of graph edge counts
over all placements equals the number of placements times the number of unordered label pairs.
This is for the whole matching, not conditional on membership in its largest component. -/
theorem three_mul_total_crossings (k : ℕ) :
    3 * (∑ σ : Fin k × Bool ≃ Fin (2 * k), (crossingGraph (placedChord σ)).edgeFinset.card) =
      Fintype.card (Fin k × Bool ≃ Fin (2 * k)) * k.choose 2 := by
  classical
  let pairs := (⊤ : SimpleGraph (Fin k)).edgeFinset
  let edges (σ : Fin k × Bool ≃ Fin (2 * k)) := (crossingGraph (placedChord σ)).edgeFinset
  have hcount (σ) : (edges σ).card = ∑ e ∈ pairs, if e ∈ edges σ then 1 else 0 := by
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr]
    exact SimpleGraph.edgeFinset_mono le_top
  have hpair (e) (he : e ∈ pairs) :
      3 * (∑ σ, if e ∈ edges σ then 1 else 0) = Fintype.card (Fin k × Bool ≃ Fin (2 * k)) := by
    induction e using Sym2.inductionOn with
    | _ i j =>
      have hij : i ≠ j := (SimpleGraph.top_adj i j).mp (SimpleGraph.mem_edgeFinset.mp he)
      have hmem (σ) : s(i, j) ∈ edges σ ↔ Interleaved (placedChord σ i) (placedChord σ j) :=
        SimpleGraph.mem_edgeFinset.trans ((crossingGraph (placedChord σ)).mem_edgeSet)
      rw [← three_mul_crossing_placements i j hij]
      congr 1
      apply Finset.sum_congr rfl
      intro σ _
      by_cases h : Interleaved (placedChord σ i) (placedChord σ j) <;> simp [hmem, h]
  change 3 * (∑ σ, (edges σ).card) = _
  simp_rw [hcount]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_const_nat hpair, Nat.mul_comm]
  simp only [pairs, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

private abbrev Placement (k : ℕ) := Fin k × Bool ≃ Fin (2 * k)

private abbrev crossingEdges {k : ℕ} (σ : Placement k) :=
  (crossingGraph (placedChord σ)).edgeFinset

private theorem crossing_mem {k : ℕ} (σ : Placement k) (i j : Fin k) :
    s(i, j) ∈ crossingEdges σ ↔ Interleaved (placedChord σ i) (placedChord σ j) :=
  SimpleGraph.mem_edgeFinset.trans ((crossingGraph (placedChord σ)).mem_edgeSet)

-- Removing the two starred vertices leaves a statistic independent of their pairing;
-- at most two stars, each of size at most k, have been removed.
private theorem crossing_weight_bound {k : ℕ} (i j : Fin k) (hij : i ≠ j) :
    3 * (∑ σ : Placement k, if s(i, j) ∈ crossingEdges σ then (crossingEdges σ).card else 0) ≤
      (∑ σ : Placement k, (crossingEdges σ).card) + 2 * k * Fintype.card (Placement k) := by
  classical
  let far (σ : Placement k) := (crossingEdges σ).filter (fun e => i ∉ e ∧ j ∉ e)
  have hfar (σ : Placement k) : (far σ).card ≤ (crossingEdges σ).card := Finset.card_filter_le ..
  have hbound (σ : Placement k) : (crossingEdges σ).card ≤ (far σ).card + 2 * k := by
    let G := crossingGraph (placedChord σ)
    have hsub : crossingEdges σ ⊆ far σ ∪ (G.incidenceFinset i ∪ G.incidenceFinset j) := by
      intro e he
      have hm : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
      simp only [far, Finset.mem_union, Finset.mem_filter, he, true_and,
        SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, Set.mem_ofPred_eq, hm]
      tauto
    have hdeg (a : Fin k) : (G.incidenceFinset a).card ≤ k := by
      rw [G.card_incidenceFinset_eq_degree]
      exact (G.degree_lt_card_verts a).le.trans_eq (Fintype.card_fin k)
    have h := Finset.card_le_card hsub
    have h₁ := Finset.card_union_le (far σ) (G.incidenceFinset i ∪ G.incidenceFinset j)
    have h₂ := Finset.card_union_le (G.incidenceFinset i) (G.incidenceFinset j)
    have hi := hdeg i
    have hj := hdeg j
    omega
  have hinv (σ τ : Placement k) (h : ∀ m, m ≠ i → m ≠ j → ∀ b, σ (m, b) = τ (m, b)) :
      (far σ).card = (far τ).card := by
    congr 1
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [far, Finset.mem_filter, crossing_mem, Sym2.mem_iff, not_or]
      by_cases ha : i = a ∨ j = a <;> by_cases hb : i = b ∨ j = b
      all_goals try tauto
      obtain ⟨hai, haj⟩ := not_or.mp ha
      obtain ⟨hbi, hbj⟩ := not_or.mp hb
      simp only [Interleaved, placedChord, h a (Ne.symm hai) (Ne.symm haj),
        h b (Ne.symm hbi) (Ne.symm hbj)]
  let bit (σ : Placement k) := Interleaved (placedChord σ i) (placedChord σ j)
  have hp (σ : Placement k) : (if bit σ then (crossingEdges σ).card else 0) ≤
      (if bit σ then (far σ).card else 0) + 2 * k * (if bit σ then 1 else 0) := by
    by_cases hh : bit σ <;> simp [hh, hbound]
  have hs := Nat.mul_le_mul_left 3 (Finset.sum_le_sum (s := Finset.univ) (fun σ _ => hp σ))
  have hw := three_mul_weighted_crossing_sum i j hij (fun σ => (far σ).card) hinv
  have hc := three_mul_crossing_placements i j hij
  change 3 * (∑ σ, if bit σ then (far σ).card else 0) = _ at hw
  change 3 * (∑ σ, if bit σ then 1 else 0) = _ at hc
  have hf := Finset.sum_le_sum (s := Finset.univ) (fun σ _ => hfar σ)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Nat.mul_add, hw, Nat.mul_left_comm 3, hc] at hs
  simp_rw [crossing_mem]
  exact hs.trans (Nat.add_le_add_right hf _)

private theorem second_moment_bound (k : ℕ) :
    3 * (∑ σ : Placement k, (crossingEdges σ).card ^ 2) ≤ k.choose 2 *
      ((∑ σ : Placement k, (crossingEdges σ).card) + 2 * k * Fintype.card (Placement k)) := by
  classical
  let pairs := (⊤ : SimpleGraph (Fin k)).edgeFinset
  let X (σ : Placement k) := (crossingEdges σ).card
  have hsquare (σ : Placement k) : X σ ^ 2 =
      ∑ e ∈ pairs, if e ∈ crossingEdges σ then X σ else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (SimpleGraph.edgeFinset_mono le_top)]
    exact (sq (X σ)).trans (nsmul_eq_mul _ _).symm
  have hpair (e) (he : e ∈ pairs) : 3 * (∑ σ, if e ∈ crossingEdges σ then X σ else 0) ≤
      (∑ σ, X σ) + 2 * k * Fintype.card (Placement k) := by
    induction e using Sym2.inductionOn with
    | _ i j =>
      exact crossing_weight_bound i j
        ((SimpleGraph.top_adj i j).mp (SimpleGraph.mem_edgeFinset.mp he))
  change 3 * (∑ σ, X σ ^ 2) ≤ _
  simp_rw [hsquare]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hp : pairs.card = k.choose 2 := by
    simp only [pairs, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hp] using Finset.sum_le_sum hpair

-- A pointwise form of the one-sided second-moment estimate, using only natural numbers.
private theorem small_count_penalty (x m : ℕ) :
    24 * m * x + (if 6 * x ≤ m then m ^ 2 else 0) ≤ 36 * x ^ 2 + 4 * m ^ 2 := by
  split
  · rename_i hx
    have h₁ : (0 : ℤ) ≤ (m : ℤ) - 6 * x := by omega
    have h₂ : (0 : ℤ) ≤ 3 * (m : ℤ) - 6 * x := by omega
    zify
    nlinarith [mul_nonneg h₁ h₂]
  · zify
    nlinarith [sq_nonneg ((6 : ℤ) * x - 2 * m)]

/-- For `k ≥ 2` uniformly paired chords, the fraction of placements with at most half the
mean number of crossings (at most `choose k 2 / 6`) is at most `24 k / choose k 2`, hence
tends to zero. The bound counts all placements, without conditioning on a selected cluster. -/
theorem few_crossings_bound (k : ℕ) (hk : 2 ≤ k) :
    k.choose 2 * (Finset.univ.filter (fun σ : Fin k × Bool ≃ Fin (2 * k) =>
      6 * (crossingGraph (placedChord σ)).edgeFinset.card ≤ k.choose 2)).card ≤
      24 * k * Fintype.card (Fin k × Bool ≃ Fin (2 * k)) := by
  classical
  let X (σ : Placement k) := (crossingEdges σ).card
  let m := k.choose 2
  let n := Fintype.card (Placement k)
  let bad := Finset.univ.filter (fun σ : Placement k => 6 * X σ ≤ m)
  have hm : 0 < m := Nat.choose_pos hk
  have h₁ : 3 * (∑ σ, X σ) = n * m := three_mul_total_crossings k
  have h₂ : 3 * (∑ σ, X σ ^ 2) ≤ m * ((∑ σ, X σ) + 2 * k * n) := second_moment_bound k
  have h₃ := Finset.sum_le_sum (s := Finset.univ) (fun σ _ => small_count_penalty (X σ) m)
  have heq : (∑ σ, if 6 * X σ ≤ m then m ^ 2 else 0) = bad.card * m ^ 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, heq, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id] at h₃
  change 24 * m * (∑ σ, X σ) + bad.card * m ^ 2 ≤ 36 * (∑ σ, X σ ^ 2) + 4 * (n * m ^ 2) at h₃
  have h₄ : 36 * (∑ σ, X σ ^ 2) ≤ 12 * m * ((∑ σ, X σ) + 2 * k * n) := by
    linarith [Nat.mul_le_mul_left 12 h₂, Nat.mul_assoc 12 m ((∑ σ, X σ) + 2 * k * n)]
  apply Nat.le_of_mul_le_mul_left (c := m) _ hm
  change m * (m * bad.card) ≤ m * (24 * k * n)
  nlinarith only [h₃, h₄, congrArg (fun z => m * z) h₁]

end MathlibExt.Combinatorics.RandomChordCrossings
