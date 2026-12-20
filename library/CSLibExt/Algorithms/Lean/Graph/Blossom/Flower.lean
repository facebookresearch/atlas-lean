/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Blossom.Search
public import CSLibExt.Algorithms.Lean.Graph.Blossom.Shrink

/-!
# Flipping the stem of a flower

A flower found by loop erasure (`FlowerRev`) consists of a stem, an alternating path with an even
number of edges from an uncovered vertex to the base, and an odd cycle through the base. Flipping
the matching along the stem keeps its size and makes the cycle a blossom whose base is uncovered
(Edmonds, §4.15, p. 458).

## References

* [J. Edmonds, *Paths, trees, and flowers* (§4.15, p. 458)][edmonds1965paths]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Blossom

variable {E M : List (ℕ × ℕ)} {acc : List ℕ} {d : ℕ}

-- Every member is the entry at some position.
private theorem exists_getD_eq_of_mem {l : List ℕ} {x : ℕ} (h : x ∈ l) :
    ∃ i < l.length, l.getD i 0 = x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h
  exact ⟨i, hi, List.getD_eq_getElem _ _ hi⟩

-- In a list without repetitions, entries at two positions below the length agree only when the
-- positions do.
private theorem getD_eq_getD_iff {l : List ℕ} (h : l.Nodup) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) : l.getD i 0 = l.getD j 0 ↔ i = j := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  exact h.getElem_inj_iff

-- Flipping along `S` does not change the matching status of a pair of vertices outside `S`.
private theorem inM_flipPath_iff {S : List ℕ} {M : List (ℕ × ℕ)} {u v : ℕ} (hu : u ∉ S)
    (hv : v ∉ S) : InM (flipPath S M) u v ↔ InM M u v := by
  unfold InM
  simp only [mem_flipPath]
  constructor
  · rintro ((⟨h, -⟩ | h) | (⟨h, -⟩ | h))
    · exact Or.inl h
    · exact absurd (mem_of_mem_pairsOf h).1 hu
    · exact Or.inr h
    · exact absurd (mem_of_mem_pairsOf h).1 hv
  · rintro (h | h)
    · exact Or.inl (Or.inl ⟨h, hu, hv⟩)
    · exact Or.inr (Or.inl ⟨h, hv, hu⟩)

-- The entries of the stem `(acc.drop d).reverse`, oldest vertex of `acc` first.
private theorem getD_stem {acc : List ℕ} {d k : ℕ} (hk : k < acc.length - d) :
    (acc.drop d).reverse.getD k 0 = acc.getD (acc.length - 1 - k) 0 := by
  have hlen : (acc.drop d).length = acc.length - d := List.length_drop
  rw [List.getD_reverse k (by omega), hlen, List.getD_eq_getElem?_getD, List.getElem?_drop,
    show d + (acc.length - d - 1 - k) = acc.length - 1 - k by omega,
    ← List.getD_eq_getElem?_getD]

-- The entries of the cycle `(acc.take (d + 1)).reverse`, base `acc_d` first.
private theorem getD_cycle {acc : List ℕ} {d j : ℕ} (hd : d < acc.length) (hj : j ≤ d) :
    (acc.take (d + 1)).reverse.getD j 0 = acc.getD (d - j) 0 := by
  have hlen : (acc.take (d + 1)).length = d + 1 := by simp; omega
  rw [List.getD_reverse j (by omega), hlen, show d + 1 - 1 - j = d - j by omega,
    List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : d - j < d + 1),
    ← List.getD_eq_getElem?_getD]

/-- **Flipping the stem of a flower.** Let $M$ be a matching of the edge list $E$ and let
$a = [a_0, \dots, a_\ell]$ be a list of distinct vertices with $\ell$ even, such that $a_j$ and
$a_{j+1}$ are adjacent in $E$ for every $j < \ell$, the pair $\{a_j, a_{j+1}\}$ is an entry of $M$
(in either orientation) exactly when $j$ is even, and $a_\ell$ is an endpoint of no entry of $M$.
Let $d \le \ell$ be even with $d \ge 2$, and let $a_0$ and $a_d$ be adjacent in $E$ with
$\{a_0, a_d\}$ not an entry of $M$. Flip $M$ along the stem
$S = [a_\ell, a_{\ell - 1}, \dots, a_d]$: delete the entries of $M$ with an endpoint in $S$ and
add the pairs $(a_\ell, a_{\ell - 1}), (a_{\ell - 2}, a_{\ell - 3}), \dots, (a_{d+2}, a_{d+1})$.
The result $M'$ is a matching of $E$ with as many entries as $M$, and the cycle
$[a_d, a_{d-1}, \dots, a_0]$ is a blossom of $M'$ in $E$ whose base $a_d$ is an endpoint of no
entry of $M'$. -/
theorem flower_flip (hM : IsMatching E M) (hF : FlowerRev E M acc d) :
    IsMatching E (flipPath (acc.drop d).reverse M) ∧
      (flipPath (acc.drop d).reverse M).length = M.length ∧
      IsBlossom E (flipPath (acc.drop d).reverse M) (acc.take (d + 1)).reverse := by
  obtain ⟨⟨hnd, hR⟩, hd2, hd, hdL, hadj0, -, hpar⟩ := hF
  have hp : (acc.length + 1) % 2 = 0 := by omega
  rw [hp] at hR
  have halt : ∀ j, j + 1 < acc.length →
      (InM M (acc.getD j 0) (acc.getD (j + 1) 0) ↔ j % 2 = 0) := by
    intro j hj; rw [hR.alt j hj, Nat.add_zero]
  set S := (acc.drop d).reverse with hSdef
  set C := (acc.take (d + 1)).reverse with hCdef
  have hSlen : S.length = acc.length - d := by simp [hSdef]
  have hSget : ∀ k, k < acc.length - d → S.getD k 0 = acc.getD (acc.length - 1 - k) 0 :=
    fun k hk => getD_stem hk
  have hClen : C.length = d + 1 := by simp [hCdef]; omega
  have hCget : ∀ j, j ≤ d → C.getD j 0 = acc.getD (d - j) 0 := fun j hj => getD_cycle hdL hj
  -- the vertices of the stem are the vertices of `acc` from position `d` on
  have hmemS : ∀ j, j < acc.length → (acc.getD j 0 ∈ S ↔ d ≤ j) := by
    intro j hj
    constructor
    · intro h
      obtain ⟨k, hk, hkj⟩ := exists_getD_eq_of_mem h
      rw [hSget k (by omega)] at hkj
      have := (getD_eq_getD_iff hnd (by omega) hj).mp hkj
      omega
    · intro hdj
      have h := hSget (acc.length - 1 - j) (by omega)
      rw [show acc.length - 1 - (acc.length - 1 - j) = j by omega] at h
      rw [← h, List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
  -- the stem is an alternating path from an uncovered vertex, with an even number of edges
  have hS : IsAltPath E M S := by
    refine ⟨List.nodup_reverse.mpr (hnd.sublist (List.drop_sublist _ _)), by omega,
      fun k hk => ?_, fun k hk => ?_, ?_, fun h => ?_⟩
    · rw [hSget k (by omega), hSget (k + 1) (by omega)]
      have := hR.adj (acc.length - 1 - (k + 1)) (by omega)
      rw [show acc.length - 1 - (k + 1) + 1 = acc.length - 1 - k by omega] at this
      exact this.symm
    · rw [hSget k (by omega), hSget (k + 1) (by omega)]
      have := halt (acc.length - 1 - (k + 1)) (by omega)
      rw [show acc.length - 1 - (k + 1) + 1 = acc.length - 1 - k by omega] at this
      constructor
      · intro h; have := this.mp h.symm; omega
      · intro h; exact (this.mpr (by omega)).symm
    · rw [hSget 0 (by omega), Nat.sub_zero]; exact hR.start
    · omega
  have hlen : (flipPath S M).length = M.length := by
    rw [hS.length_flipPath hM]
    split_ifs <;> omega
  -- the base `acc_d` is not covered after the flip
  have hbase : ¬ Covered (flipPath S M) (acc.getD d 0) := by
    rintro ⟨e, he, hex⟩
    rcases mem_flipPath.mp he with ⟨-, h1, h2⟩ | hpe
    · have hdS : acc.getD d 0 ∈ S := (hmemS d hdL).mpr (Nat.le_refl _)
      rcases hex with h | h
      · exact h1 (h ▸ hdS)
      · exact h2 (h ▸ hdS)
    · obtain ⟨j, hj, rfl⟩ := mem_pairsOf.mp hpe
      rw [hSlen] at hj
      rw [hSget _ (by omega), hSget _ (by omega)] at hex
      rcases hex with h | h
      · have := (getD_eq_getD_iff hnd (by omega) hdL).mp h; omega
      · have := (getD_eq_getD_iff hnd (by omega) hdL).mp h; omega
  refine ⟨hS.isMatching_flipPath hM, hlen,
    ⟨List.nodup_reverse.mpr (hnd.sublist (List.take_sublist _ _)), by omega, by omega,
      fun j hj => ?_, fun j hj => ?_, ?_⟩⟩
  · rw [hClen] at hj ⊢
    by_cases hjd : j < d
    · rw [Nat.mod_eq_of_lt (by omega), hCget j (by omega), hCget (j + 1) (by omega)]
      have := hR.adj (d - (j + 1)) (by omega)
      rw [show d - (j + 1) + 1 = d - j by omega] at this
      exact this.symm
    · obtain rfl : j = d := by omega
      rw [Nat.mod_self, hCget _ (Nat.le_refl _), hCget 0 (Nat.zero_le _), Nat.sub_self,
        Nat.sub_zero]
      exact hadj0
  · rw [hClen] at hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · refine ⟨fun h => absurd ?_ hbase, fun h => absurd h (by omega)⟩
      have := h.covered
      rwa [hCget 0 (Nat.zero_le _), Nat.sub_zero] at this
    · rw [hCget j (by omega), hCget (j + 1) (by omega)]
      have hu : acc.getD (d - j) 0 ∉ S := fun h => by
        have := (hmemS _ (by omega)).mp h; omega
      have hv : acc.getD (d - (j + 1)) 0 ∉ S := fun h => by
        have := (hmemS _ (by omega)).mp h; omega
      rw [inM_flipPath_iff hu hv]
      have := halt (d - (j + 1)) (by omega)
      rw [show d - (j + 1) + 1 = d - j by omega] at this
      constructor
      · intro h; have := this.mp h.symm; omega
      · intro h; exact (this.mpr (by omega)).symm
  · rw [hCget 0 (Nat.zero_le _), Nat.sub_zero]; exact hbase

/-- **Vertices of a flower are bounded.** Let every pair $(u, v)$ of the edge list $E$ have
$u < n$ and $v < n$. Let $a = [a_0, \dots, a_\ell]$ be a list of distinct vertices with $\ell$ even,
consecutive entries adjacent in $E$, the pair $\{a_j, a_{j+1}\}$ an entry of the matching $M$
exactly when $j$ is even, and $a_\ell$ an endpoint of no entry of $M$; and let $d \le \ell$ be even
with $d \ge 2$, $a_0$ and $a_d$ adjacent in $E$ and $\{a_0, a_d\}$ not an entry of $M$. Then every
vertex $a_0, \dots, a_d$ of the cycle $[a_d, a_{d-1}, \dots, a_0]$ is below $n$. -/
theorem flower_lt {n : ℕ} (hlt : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (hF : FlowerRev E M acc d) :
    ∀ x ∈ (acc.take (d + 1)).reverse, x < n := by
  obtain ⟨⟨-, hR⟩, -, hd, hdL, -⟩ := hF
  have hadj : ∀ u v, Adj E u v → u < n ∧ v < n := by
    rintro u v ⟨-, h | h⟩
    · exact hlt _ h
    · exact (hlt _ h).symm
  intro x hx
  obtain ⟨j, hj, rfl⟩ := exists_getD_eq_of_mem (List.mem_of_mem_take (List.mem_reverse.mp hx))
  by_cases h : j + 1 < acc.length
  · exact (hadj _ _ (hR.adj j h)).1
  · have := hR.adj (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at this
    exact (hadj _ _ this).2

end Cslib.Algorithms.Lean.Blossom
