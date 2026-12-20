/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Blossom.Facts
public import Mathlib.Data.List.Nodup

/-!
# Flipping a matching along an alternating path

For an alternating path $P$ that starts at an uncovered vertex, `flipPath P M` (the edges of $M$
avoiding $P$, then the pairs $(p_0, p_1), (p_2, p_3), \dots$) is a matching; it has one more edge
than $M$ when $P$ is augmenting and the same number when $P$ has an even number of edges, as for
the stem of a flower.

## References

* [J. Edmonds, *Paths, trees, and flowers* (§3.6, p. 453; §4.15, p. 458)][edmonds1965paths]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Blossom

/-- **Alternating path from an uncovered vertex.** A list $P = [p_0, \dots, p_t]$ without
repetitions, nonempty, with consecutive entries adjacent in $E$, such that $\{p_i, p_{i+1}\}$ is
an edge of $M$ exactly when $i$ is odd, $p_0$ is not covered by $M$, and $p_t$ is not covered
when $t$ is odd. -/
structure IsAltPath (E M : List (ℕ × ℕ)) (P : List ℕ) : Prop where
  /-- No vertex is repeated. -/
  nodup : P.Nodup
  /-- At least one vertex. -/
  pos : 0 < P.length
  /-- Consecutive vertices are adjacent. -/
  adj : ∀ i, i + 1 < P.length → Adj E (P.getD i 0) (P.getD (i + 1) 0)
  /-- Edges alternate, starting outside the matching. -/
  alt : ∀ i, i + 1 < P.length → (InM M (P.getD i 0) (P.getD (i + 1) 0) ↔ i % 2 = 1)
  /-- The first vertex is not covered. -/
  head : ¬ Covered M (P.getD 0 0)
  /-- With an odd number of edges, the last vertex is not covered. -/
  last : P.length % 2 = 0 → ¬ Covered M (P.getD (P.length - 1) 0)

theorem IsAugPath.isAltPath {E M : List (ℕ × ℕ)} {P : List ℕ} (h : IsAugPath E M P) :
    IsAltPath E M P :=
  ⟨h.nodup, by have := h.two_le; omega, h.adj, h.alt, h.head, fun _ => h.last⟩

private theorem mem_iff_getD {P : List ℕ} {x : ℕ} : x ∈ P ↔ ∃ i < P.length, P.getD i 0 = x := by
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨i, hi, List.getD_eq_getElem _ _ hi⟩
  · rintro ⟨i, hi, rfl⟩
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi

private theorem getD_mem {P : List ℕ} {i : ℕ} (hi : i < P.length) : P.getD i 0 ∈ P :=
  mem_iff_getD.mpr ⟨i, hi, rfl⟩

private theorem nodup_getD_inj {P : List ℕ} (h : P.Nodup) {i j : ℕ} (hi : i < P.length)
    (hj : j < P.length) : P.getD i 0 = P.getD j 0 ↔ i = j := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  exact h.getElem_inj_iff

@[simp] theorem memV_eq_false {l : List ℕ} {x : ℕ} : memV l x = false ↔ x ∉ l := by
  rw [← Bool.not_eq_true, memV_eq_true]

theorem mem_flipPath {P : List ℕ} {M : List (ℕ × ℕ)} {e : ℕ × ℕ} :
    e ∈ flipPath P M ↔ (e ∈ M ∧ e.1 ∉ P ∧ e.2 ∉ P) ∨ e ∈ pairsOf P := by
  rw [flipPath_eq]
  simp

-- Both endpoints of an entry of `pairsOf P` lie in `P`.
theorem mem_of_mem_pairsOf {P : List ℕ} {e : ℕ × ℕ} (h : e ∈ pairsOf P) : e.1 ∈ P ∧ e.2 ∈ P := by
  obtain ⟨j, hj, rfl⟩ := mem_pairsOf.mp h
  exact ⟨getD_mem (by omega), getD_mem hj⟩

namespace IsAltPath

variable {E M : List (ℕ × ℕ)} {P : List ℕ}

-- An entry of the matching at a vertex of an alternating path is one of the path's matching
-- edges `{p_{2j+1}, p_{2j+2}}`.
theorem touch_cases (hP : IsAltPath E M P) (hM : IsMatching E M) {e : ℕ × ℕ} (he : e ∈ M)
    {i : ℕ} (hi : i < P.length) (hx : e.1 = P.getD i 0 ∨ e.2 = P.getD i 0) :
    ∃ j, 2 * j + 2 < P.length ∧
      (e = (P.getD (2 * j + 1) 0, P.getD (2 * j + 2) 0) ∨
        e = (P.getD (2 * j + 2) 0, P.getD (2 * j + 1) 0)) := by
  have key : ∀ k, k + 1 < P.length → InM M (P.getD k 0) (P.getD (k + 1) 0) →
      (P.getD k 0 = P.getD i 0 ∨ P.getD (k + 1) 0 = P.getD i 0) →
      e = (P.getD k 0, P.getD (k + 1) 0) ∨ e = (P.getD (k + 1) 0, P.getD k 0) := by
    intro k hk hin hki
    rcases hin with h | h
    · left
      exact hM.eq_of_touch he h (x := P.getD i 0) hx (by simpa [eq_comm] using hki)
    · right
      exact hM.eq_of_touch he h (x := P.getD i 0) hx (by simpa [eq_comm, or_comm] using hki)
  obtain ⟨j, hj⟩ : ∃ j, i = 2 * j ∨ i = 2 * j + 1 := ⟨i / 2, by omega⟩
  rcases hj with rfl | rfl
  · rcases j with _ | j
    · exact absurd ⟨e, he, by simpa using hx⟩ hP.head
    · refine ⟨j, by omega, ?_⟩
      have hin := (hP.alt (2 * j + 1) (by omega)).mpr (by omega)
      exact key _ (by omega) hin (Or.inr (by congr 1))
  · by_cases hlast : 2 * j + 1 + 1 < P.length
    · refine ⟨j, by omega, ?_⟩
      have hin := (hP.alt (2 * j + 1) hlast).mpr (by omega)
      exact key _ hlast hin (Or.inl rfl)
    · have h1 : P.length = 2 * j + 2 := by omega
      exact absurd ⟨e, he, by rw [h1]; simpa using hx⟩ (hP.last (by omega))

-- Every vertex `p_k` with `1 ≤ k ≤ 2 ⌊(|P| - 1)/2⌋` is covered by `M`.
theorem covered_of_index (hP : IsAltPath E M P) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ 2 * ((P.length - 1) / 2)) : ∃ e ∈ M, (e.1 ∉ P → False) ∧
      (e.1 = P.getD k 0 ∨ e.2 = P.getD k 0) := by
  have pick : ∀ a, a + 1 < P.length → InM M (P.getD a 0) (P.getD (a + 1) 0) →
      ∀ b, (b = a ∨ b = a + 1) → ∃ e ∈ M, (e.1 ∉ P → False) ∧
        (e.1 = P.getD b 0 ∨ e.2 = P.getD b 0) := by
    intro a ha hin b hb
    rcases hin with h | h
    · refine ⟨_, h, fun hn => hn (getD_mem (by omega)), ?_⟩
      rcases hb with rfl | rfl <;> simp
    · refine ⟨_, h, fun hn => hn (getD_mem ha), ?_⟩
      rcases hb with rfl | rfl <;> simp
  obtain ⟨j, hj⟩ : ∃ j, k = 2 * j ∨ k = 2 * j + 1 := ⟨k / 2, by omega⟩
  rcases hj with rfl | rfl
  · exact pick (2 * j - 1) (by omega) ((hP.alt _ (by omega)).mpr (by omega)) _ (by omega)
  · exact pick (2 * j + 1) (by omega) ((hP.alt _ (by omega)).mpr (by omega)) _ (by omega)

-- The entries of `M` meeting `P` cover exactly `p_1, …, p_{2q}` with `q = ⌊(|P| - 1)/2⌋`,
-- so there are `q` of them.
theorem length_filter_touch (hP : IsAltPath E M P) (hM : IsMatching E M) :
    (M.filter (fun e => memV P e.1 || memV P e.2)).length = (P.length - 1) / 2 := by
  set T := M.filter (fun e => memV P e.1 || memV P e.2)
  have hT : IsMatching E T := hM.sublist List.filter_sublist
  have hmem : ∀ x, x ∈ verts T ↔ x ∈ (P.drop 1).take (2 * ((P.length - 1) / 2)) := by
    intro x
    rw [mem_verts, mem_iff_getD]
    simp only [List.length_take, List.length_drop, List.getD_eq_getElem?_getD,
      List.getElem?_take, List.getElem?_drop]
    constructor
    · rintro ⟨e, heT, hex⟩
      have heM : e ∈ M := (List.mem_filter.mp heT).1
      have hP' : e.1 ∈ P ∨ e.2 ∈ P := by
        simpa using (List.mem_filter.mp heT).2
      obtain ⟨i, hi, hix⟩ : ∃ i < P.length, e.1 = P.getD i 0 ∨ e.2 = P.getD i 0 := by
        rcases hP' with h | h
        · obtain ⟨i, hi, hix⟩ := mem_iff_getD.mp h; exact ⟨i, hi, Or.inl hix.symm⟩
        · obtain ⟨i, hi, hix⟩ := mem_iff_getD.mp h; exact ⟨i, hi, Or.inr hix.symm⟩
      obtain ⟨j, hj, hje | hje⟩ := hP.touch_cases hM heM hi hix <;> subst hje
      · rcases hex with rfl | rfl
        · refine ⟨2 * j, by omega, ?_⟩
          simp only [show 2 * j < 2 * ((P.length - 1) / 2) by omega, ite_true]
          rw [← List.getD_eq_getElem?_getD]; congr 1; omega
        · refine ⟨2 * j + 1, by omega, ?_⟩
          simp only [show 2 * j + 1 < 2 * ((P.length - 1) / 2) by omega, ite_true]
          rw [← List.getD_eq_getElem?_getD]; congr 1; omega
      · rcases hex with rfl | rfl
        · refine ⟨2 * j + 1, by omega, ?_⟩
          simp only [show 2 * j + 1 < 2 * ((P.length - 1) / 2) by omega, ite_true]
          rw [← List.getD_eq_getElem?_getD]; congr 1; omega
        · refine ⟨2 * j, by omega, ?_⟩
          simp only [show 2 * j < 2 * ((P.length - 1) / 2) by omega, ite_true]
          rw [← List.getD_eq_getElem?_getD]; congr 1; omega
    · rintro ⟨k, hk, rfl⟩
      have hk' : k < 2 * ((P.length - 1) / 2) := by omega
      simp only [hk', ite_true]
      rw [← List.getD_eq_getElem?_getD]
      obtain ⟨e, he, hmemP, hek⟩ := hP.covered_of_index (k := 1 + k) (by omega) (by omega)
      refine ⟨e, List.mem_filter.mpr ⟨he, ?_⟩, hek⟩
      have hmem := getD_mem (P := P) (show 1 + k < P.length by omega)
      rcases hek with h | h
      · simp only [Bool.or_eq_true, memV_eq_true, h, hmem, true_or]
      · simp only [Bool.or_eq_true, memV_eq_true, h, hmem, or_true]
  have hnd : ((P.drop 1).take (2 * ((P.length - 1) / 2))).Nodup :=
    (hP.nodup.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
  have hlen := ((List.perm_ext_iff_of_nodup hT.nodup_verts hnd).mpr hmem).length_eq
  simp only [length_verts, List.length_take, List.length_drop] at hlen
  omega

/-- **Flipping along an alternating path keeps a matching.** Let $M$ be a matching of the edge
list $E$ and $P = [p_0, \dots, p_t]$ an alternating path from an uncovered vertex (no repeated
vertex, consecutive vertices adjacent, $\{p_i, p_{i+1}\}$ an edge of $M$ exactly when $i$ is
odd, $p_0$ uncovered, and $p_t$ uncovered when $t$ is odd). Then the edges of $M$ with no
endpoint on $P$, together with $(p_0, p_1), (p_2, p_3), \dots$, form a matching of $E$. -/
theorem isMatching_flipPath (hP : IsAltPath E M P) (hM : IsMatching E M) :
    IsMatching E (flipPath P M) := by
  constructor
  · intro e he
    rcases mem_flipPath.mp he with ⟨heM, -⟩ | hp
    · exact hM.adj e heM
    · obtain ⟨j, hj, rfl⟩ := mem_pairsOf.mp hp
      exact hP.adj (2 * j) hj
  · rw [flipPath_eq, List.pairwise_append]
    refine ⟨hM.pairwise.sublist List.filter_sublist, ?_, ?_⟩
    · unfold pairsOf
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := P.length / 2))
      intro a b ha hb hab
      simp only [List.mem_range] at ha hb
      have h := fun i j (hi : i < P.length) (hj : j < P.length) =>
        (nodup_getD_inj hP.nodup hi hj).not.mpr
      unfold Disj
      refine ⟨h _ _ (by omega) (by omega) (by omega), h _ _ (by omega) (by omega) (by omega),
        h _ _ (by omega) (by omega) (by omega), h _ _ (by omega) (by omega) (by omega)⟩
    · intro e he f hf
      obtain ⟨-, he⟩ := List.mem_filter.mp he
      simp only [Bool.not_or, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        ] at he
      obtain ⟨hf1, hf2⟩ := mem_of_mem_pairsOf hf
      have h1 : e.1 ∉ P := by simpa using he.1
      have h2 : e.2 ∉ P := by simpa using he.2
      unfold Disj
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro h <;> simp_all

/-- **Size after flipping.** For a matching $M$ of $E$ and an alternating path
$P = [p_0, \dots, p_t]$ from an uncovered vertex, the flipped matching has $|M| + 1$ edges when
$t$ is odd and $|M|$ edges when $t$ is even. -/
theorem length_flipPath (hP : IsAltPath E M P) (hM : IsMatching E M) :
    (flipPath P M).length = M.length + (if P.length % 2 = 0 then 1 else 0) := by
  have h1 := hP.length_filter_touch hM
  have h2 := List.length_eq_length_filter_add (l := M) (fun e => memV P e.1 || memV P e.2)
  rw [flipPath_eq, List.length_append, length_pairsOf]
  have hpos := hP.pos
  split_ifs with h <;> omega

end IsAltPath

/-- **Augmentation along an augmenting path.** If $M$ is a matching of the edge list $E$ and
$P$ an $M$-augmenting path of $E$, then flipping $M$ along $P$ gives a matching of $E$ with
$|M| + 1$ edges.

Source: [J. Edmonds, *Paths, trees, and flowers* (§3.6, p. 453)][edmonds1965paths]. -/
theorem IsAugPath.flipPath {E M : List (ℕ × ℕ)} {P : List ℕ} (hP : IsAugPath E M P)
    (hM : IsMatching E M) :
    IsMatching E (flipPath P M) ∧ (flipPath P M).length = M.length + 1 := by
  refine ⟨hP.isAltPath.isMatching_flipPath hM, ?_⟩
  rw [hP.isAltPath.length_flipPath hM]
  simp [hP.even]

/-- **An augmenting path refutes maximality.** If $M$ is a matching of the edge list $E$ and
$E$ has an $M$-augmenting path, then $M$ is not a maximum matching of $E$. -/
theorem IsAugPath.not_isMaximum {E M : List (ℕ × ℕ)} {P : List ℕ} (hP : IsAugPath E M P)
    (hM : IsMatching E M) : ¬ IsMaximum E M := by
  intro hmax
  have := hP.flipPath hM
  have := hmax.2 _ this.1
  omega

end Cslib.Algorithms.Lean.Blossom
