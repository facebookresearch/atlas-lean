/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.DenseSlice
import Mathlib.Tactic.Ring

/-!
# Iterating an exact layer rule above a prescribed cutoff
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Combining two fractional face budgets.** For $t>0$ and $d\ge2t$, the sum of
$\lfloor n/(2t)\rfloor$ and $\lfloor n/d\rfloor$ is at most $\lfloor n/t\rfloor$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: cover-down; integer budget bound)][glockKuhnLoOsthus2023]. -/
public theorem split_face_budget {n t d : ℕ} (ht : 0 < t) (h : 2 * t ≤ d) :
    n / (2 * t) + n / d ≤ n / t := by
  apply (Nat.le_div_iff_mul_le ht).mpr
  apply (Nat.mul_le_mul_right t (Nat.add_le_add_left (Nat.div_le_div_left h (by omega)) _)).trans
  have eq : (n / (2 * t) + n / (2 * t)) * t = (2 * t) * (n / (2 * t)) := by ring
  rw [eq]; exact Nat.mul_div_le ..

private theorem combine_levels (r a l j t d₀ g N M : ℕ) (ht : 0 < t) (hd : 0 < d₀) (hg : 0 < g)
    (Good : (n : ℕ) → Finset (Finset (Fin n)) → Prop)
    (join : ∀ n A B, Disjoint A B → Good n A → Good n B → Good n (A ∪ B))
    (tail : ∀ n ≥ M, ∀ (S Y : Finset (Fin n)) (H : Finset (Finset (Fin n))),
      Y ⊆ S → n ≤ a * Y.card → n ≤ a * (Finset.univ \ S).card →
      H ⊆ lowerLayers Finset.univ S r (l + j) → (∀ s : Finset (Fin n), s.card = r - 1 →
        ((lowerLayers Finset.univ S r (l + j) \ H).filter (s ⊆ ·)).card ≤ n / g) →
      let base := lowerLayers Finset.univ S r l
      ∃ P ⊆ H, Good n P ∧ H \ P ⊆ base ∧ (∀ e ∈ P, e ∈ base → ∃ v ∈ e, v ∈ Y) ∧
        ∀ s : Finset (Fin n), s.card = r - 1 → ((base ∩ P).filter (s ⊆ ·)).card ≤ n / (2 * t)) :
    let u := max (2 * g) (2 * t)
    (∀ n ≥ N, ∀ (S Y : Finset (Fin n))
      (i : ℕ) (H : Finset (Finset (Fin n))), l ≤ i → Y ⊆ S → n ≤ a * Y.card →
      n ≤ a * (Finset.univ \ S).card → H ⊆ lowerLayers Finset.univ S r (i + 1) →
      (∀ s : Finset (Fin n), s.card = r - 1 →
        ((lowerLayers Finset.univ S r (i + 1) \ H).filter (s ⊆ ·)).card ≤ n / d₀) →
      let top := H.filter fun e ↦ (e \ S).card = i + 1
      ∃ E ⊆ H ∩ lowerLayers Finset.univ S r i, (∀ e ∈ E, ∃ v ∈ e, v ∈ Y) ∧
        Good n (top ∪ E) ∧ ∀ s : Finset (Fin n), s.card = r - 1 → (E.filter (s ⊆ ·)).card ≤ n / u) →
    ∀ n ≥ max N M, ∀ (S Y : Finset (Fin n)) (H : Finset (Finset (Fin n))),
      Y ⊆ S → n ≤ a * Y.card → n ≤ a * (Finset.univ \ S).card →
      H ⊆ lowerLayers Finset.univ S r (l + j + 1) → (∀ s : Finset (Fin n), s.card = r - 1 →
        ((lowerLayers Finset.univ S r (l + j + 1) \ H).filter (s ⊆ ·)).card ≤ n / max d₀ (2*g)) →
      let base := lowerLayers Finset.univ S r l
      ∃ P ⊆ H, Good n P ∧ H \ P ⊆ base ∧ (∀ e ∈ P, e ∈ base → ∃ v ∈ e, v ∈ Y) ∧
        ∀ s : Finset (Fin n), s.card = r - 1 → ((base ∩ P).filter (s ⊆ ·)).card ≤ n / t := by
  classical
  intro u step n hn S Y H ys shell other sub miss
  let low := lowerLayers Finset.univ S r (l + j)
  let full := lowerLayers Finset.univ S r (l + j + 1)
  let top := H.filter fun e ↦ (e \ S).card = l + j + 1
  obtain ⟨E, allowed, usesY, frontPart, spent⟩ := step n ((le_max_left ..).trans hn) S Y
    (l + j) H (Nat.le_add_right l j)
    ys shell other sub (fun s hs ↦ (miss s hs).trans (Nat.div_le_div_left (le_max_left ..) hd))
  let front := top ∪ E
  let next := H \ front
  have inH : front ⊆ H := Finset.union_subset (Finset.filter_subset _ _)
    (allowed.trans Finset.inter_subset_left)
  have nextLow : next ⊆ low := by
    intro e he
    obtain ⟨eh, notUsed⟩ := Finset.mem_sdiff.mp he
    obtain ⟨ek, lim⟩ := Finset.mem_filter.mp (sub eh)
    have neq : (e \ S).card ≠ l + j + 1 := fun h ↦ notUsed (Finset.mem_union_left E
      (Finset.mem_filter.mpr ⟨eh, h⟩))
    exact Finset.mem_filter.mpr ⟨ek, by omega⟩
  have separate {e} (he : e ∈ low) : e ∉ top := fun h ↦ by
    have le := (Finset.mem_filter.mp he).2
    have eq := (Finset.mem_filter.mp h).2
    omega
  have lowFull : low ⊆ full := fun e he ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.trans (Nat.le_succ _)⟩
  have changed : low \ next ⊆ (full \ H) ∪ E := by
    intro e he
    obtain ⟨elow, notNext⟩ := Finset.mem_sdiff.mp he
    by_cases eh : e ∈ H
    · have hit : e ∈ front := by by_contra hn; exact notNext (Finset.mem_sdiff.mpr ⟨eh, hn⟩)
      exact Finset.mem_union_right _ ((Finset.mem_union.mp hit).resolve_left (separate elow))
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨lowFull elow, eh⟩)
  have inherited (s : Finset (Fin n)) (hs : s.card = r - 1) :
      ((low \ next).filter (s ⊆ ·)).card ≤ n / g := by
    have cost := Finset.card_le_card (Finset.filter_subset_filter (s ⊆ ·) changed)
    rw [Finset.filter_union] at cost
    apply (cost.trans (Finset.card_union_le _ _)).trans
    have paid := (miss s hs).trans (Nat.div_le_div_left (le_max_right ..) (by omega : 0 < 2 * g))
    apply (Nat.add_le_add paid (spent s hs)).trans
    exact split_face_budget hg (le_max_left ..)
  obtain ⟨P, pn, pp, inner, keep, spend⟩ := tail n ((le_max_right ..).trans hn) S Y next ys shell
    other nextLow inherited
  have dj : Disjoint front P := Finset.disjoint_left.mpr fun e he h ↦
    (Finset.mem_sdiff.mp (pn h)).2 he
  have exactH : H \ (front ∪ P) = next \ P := by ext; simp [next, and_assoc]
  have innerLow {e} (he : e ∈ lowerLayers Finset.univ S r l) : e ∈ low := by
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,
      (Finset.mem_filter.mp he).2.trans (Nat.le_add_right l j)⟩
  refine ⟨front ∪ P, Finset.union_subset inH (pn.trans Finset.sdiff_subset),
    join n _ _ dj frontPart pp, exactH ▸ inner, fun e he base ↦ ?_, fun s hs ↦ ?_⟩
  · rcases Finset.mem_union.mp he with he | he
    · exact usesY e ((Finset.mem_union.mp he).resolve_left (separate (innerLow base)))
    · exact keep e he base
  · let base := lowerLayers Finset.univ S r l
    have charge : base ∩ (front ∪ P) ⊆ (base ∩ P) ∪ E := by
      intro e he
      obtain ⟨inside, he⟩ := Finset.mem_inter.mp he
      rcases Finset.mem_union.mp he with hf | hp
      · exact Finset.mem_union_right _
          ((Finset.mem_union.mp hf).resolve_left (separate (innerLow inside)))
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨inside, hp⟩)
    have le := Finset.card_le_card (Finset.filter_subset_filter (s ⊆ ·) charge)
    rw [Finset.filter_union] at le
    exact (le.trans (Finset.card_union_le _ _)).trans
      ((Nat.add_le_add (spend s hs) (spent s hs)).trans (split_face_budget ht (le_max_right ..)))

/-- **Iterating fixed-tolerance slice rules without shrinking the input tolerance with
output precision.** Suppose each positive slice above cutoff $l$ can be exactly cleared
at one fixed missing-degree denominator, chosen before any expenditure bound $n/u$.
Lower edges spent at each pass must meet $Y$ and both pool and exterior must occupy
at least $1/a$ of the alphabet. For a fixed number $j$ of successive slices there is
likewise a single positive input denominator before every requested final bound $n/t$.
The rule is applied to the actual successive host differences. The combined property
must contain the empty family and be closed under disjoint union.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: cover-down; fixed-density slice iteration)][glockKuhnLoOsthus2023]. -/
public theorem fixed_density_above_cutoff (r a l j : ℕ)
    (Good : (n : ℕ) → Finset (Finset (Fin n)) → Prop) (empty : ∀ n, Good n ∅)
    (join : ∀ n A B, Disjoint A B → Good n A → Good n B → Good n (A ∪ B))
    (stepFor : ∃ d : ℕ, 0 < d ∧ ∀ u > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (S Y : Finset (Fin n))
      (i : ℕ) (H : Finset (Finset (Fin n))), l ≤ i → Y ⊆ S → n ≤ a * Y.card →
      n ≤ a * (Finset.univ \ S).card → H ⊆ lowerLayers Finset.univ S r (i + 1) →
      (∀ s : Finset (Fin n), s.card = r - 1 →
        ((lowerLayers Finset.univ S r (i + 1) \ H).filter (s ⊆ ·)).card ≤ n / d) →
      let top := H.filter fun e ↦ (e \ S).card = i + 1
      ∃ E ⊆ H ∩ lowerLayers Finset.univ S r i, (∀ e ∈ E, ∃ v ∈ e, v ∈ Y) ∧
        Good n (top ∪ E) ∧ ∀ s : Finset (Fin n), s.card = r - 1 → (E.filter (s ⊆ ·)).card ≤ n / u) :
    ∃ d : ℕ, 0 < d ∧ ∀ t > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∀ (S Y : Finset (Fin n)) (H : Finset (Finset (Fin n))),
      Y ⊆ S → n ≤ a * Y.card → n ≤ a * (Finset.univ \ S).card →
      H ⊆ lowerLayers Finset.univ S r (l + j) → (∀ s : Finset (Fin n), s.card = r - 1 →
        ((lowerLayers Finset.univ S r (l + j) \ H).filter (s ⊆ ·)).card ≤ n / d) →
      let base := lowerLayers Finset.univ S r l
      ∃ P ⊆ H, Good n P ∧ H \ P ⊆ base ∧ (∀ e ∈ P, e ∈ base → ∃ v ∈ e, v ∈ Y) ∧
        ∀ s : Finset (Fin n), s.card = r - 1 → ((base ∩ P).filter (s ⊆ ·)).card ≤ n / t := by
  classical
  obtain ⟨d₀,hd,steps⟩ := stepFor
  induction j with
  | zero =>
    refine ⟨1,by decide,fun t _ ↦ ⟨0,?_⟩⟩
    intro n _ S Y H _ _ _ sub _
    exact ⟨∅,Finset.empty_subset _,empty _,Finset.sdiff_subset.trans sub,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨g,hg,next⟩ := ih
    refine ⟨max d₀ (2*g),hd.trans_le (le_max_left ..),fun t ht ↦ ?_⟩
    obtain ⟨M,tail⟩ := next (2*t) (by omega)
    obtain ⟨N,step⟩ := steps (max (2*g) (2*t)) (by omega)
    exact ⟨max N M,combine_levels r a l j t d₀ g N M ht hd hg Good join tail step⟩

end MathlibExt.Combinatorics.UniversalCycles
