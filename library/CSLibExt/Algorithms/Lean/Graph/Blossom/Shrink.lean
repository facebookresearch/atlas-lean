/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Blossom.Bridge
public import CSLibExt.Algorithms.Lean.Graph.Blossom.Flip
import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.Find

/-!
# Shrinking and expanding a blossom

Let $C = [c_0, \dots, c_{2k}]$ be a blossom of a matching $M$ whose base $c_0$ is not covered:
an odd cycle of the edge list whose edges $\{c_{2l-1}, c_{2l}\}$ are matching edges. Shrinking
$C$ to its base (`contract C`) loses exactly the $k$ matching edges inside $C$
(`isMatching_contract`). If $M$ is not maximum, neither is the shrunken matching
(`not_isMaximum_contract`): an augmenting path of the whole graph, followed from an end outside
$C$ to its first vertex in $C$, becomes an augmenting path ending at the base. Conversely, a
matching of the shrunken graph expands to a matching with $k$ more edges (`expand_spec`), using
the near-perfect matching of the cycle that misses the vertex where the matching enters it
(Edmonds: shrinking §4.10, p. 457, and §4.12, p. 458; expanding §4.14, p. 458; augmenting paths
through a shrunken blossom with an uncovered base §4.15, pp. 458–459).

## References

* [J. Edmonds, *Paths, trees, and flowers* (§4.10, p. 457; §4.12 and §4.14, p. 458; §4.15,
  pp. 458–459)][edmonds1965paths]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Blossom

/-- **Blossom with an uncovered base.** Let $E$ be an edge list (a list of pairs of natural numbers,
each joining its two entries in either orientation) and $M$ a list of pairs. A list
$C = [c_0, \dots, c_{2k}]$ of natural numbers is a blossom of $M$ in $E$ with an uncovered base
when it has no repeated entry and $k \ge 1$, so that $C$ has an odd number $2k + 1 \ge 3$ of
entries; $c_j$ and $c_{j+1}$ are adjacent in $E$ for every $j < 2k$, and so are $c_{2k}$ and $c_0$;
the pair $\{c_j, c_{j+1}\}$ ($j < 2k$) is an entry of $M$, in either orientation, exactly when $j$
is odd; and the base $c_0$ is an endpoint of no entry of $M$. -/
structure IsBlossom (E M : List (ℕ × ℕ)) (C : List ℕ) : Prop where
  /-- No vertex is repeated. -/
  nodup : C.Nodup
  /-- At least three vertices. -/
  three_le : 3 ≤ C.length
  /-- An odd number of vertices. -/
  odd : C.length % 2 = 1
  /-- Cyclically consecutive vertices are adjacent. -/
  adj : ∀ j, j < C.length → Adj E (C.getD j 0) (C.getD ((j + 1) % C.length) 0)
  /-- The path edges alternate, starting outside the matching. -/
  alt : ∀ j, j + 1 < C.length → (InM M (C.getD j 0) (C.getD (j + 1) 0) ↔ j % 2 = 1)
  /-- The base is not covered. -/
  base : ¬ Covered M (C.getD 0 0)

variable {E M : List (ℕ × ℕ)} {C : List ℕ}

/-! ### Positions in a list -/

-- The entry at a position below the length is a member.
private theorem getD_mem_of_lt {l : List ℕ} {i : ℕ} (h : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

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

/-! ### Renaming into the base -/

-- A renamed vertex that lies in `C` is the base.
private theorem contractV_eq_of_mem {v : ℕ} (h : contractV C v ∈ C) :
    contractV C v = C.getD 0 0 := by
  by_cases hv : v ∈ C
  · exact contractV_of_mem hv
  · rw [contractV_of_not_mem hv] at h
    exact absurd h hv

-- A vertex renamed to a vertex outside `C` is that vertex.
private theorem eq_of_contractV_eq {v x : ℕ} (hx : x ∉ C) (h : contractV C v = x) : v = x := by
  by_cases hv : v ∈ C
  · rw [contractV_of_mem hv] at h
    exact absurd (h ▸ getD_mem_of_lt (List.length_pos_of_mem hv)) hx
  · rwa [contractV_of_not_mem hv] at h

-- An edge of the shrunken list with both endpoints outside `C` is an edge of `E`.
private theorem mem_of_mem_contract {x y : ℕ} (hx : x ∉ C) (hy : y ∉ C)
    (h : (x, y) ∈ contract C E) : (x, y) ∈ E := by
  obtain ⟨f, hf, -, hfe⟩ := mem_contract.1 h
  simp only [Prod.mk.injEq] at hfe
  rw [← eq_of_contractV_eq hx hfe.1.symm, ← eq_of_contractV_eq hy hfe.2.symm]
  exact hf

-- An endpoint in `C` of an edge of the shrunken list is the base.
private theorem eq_base_of_mem_contract {e : ℕ × ℕ} (he : e ∈ contract C E) {x : ℕ}
    (hx : e.1 = x ∨ e.2 = x) (hxC : x ∈ C) : x = C.getD 0 0 := by
  obtain ⟨f, -, -, rfl⟩ := mem_contract.1 he
  rcases hx with rfl | rfl
  · exact contractV_eq_of_mem hxC
  · exact contractV_eq_of_mem hxC

-- An edge of `E` with both endpoints outside `C` is kept by shrinking.
private theorem adj_contract_of_not_mem {x y : ℕ} (hx : x ∉ C) (hy : y ∉ C) (h : Adj E x y) :
    Adj (contract C E) x y := by
  refine ⟨h.1, h.2.imp (fun h' => mem_contract.2 ⟨_, h', ?_, ?_⟩)
    (fun h' => mem_contract.2 ⟨_, h', ?_, ?_⟩)⟩ <;>
    simp [contractV_of_not_mem hx, contractV_of_not_mem hy, h.1, Ne.symm h.1]

-- An edge of `E` from outside `C` into `C` becomes an edge to the base.
private theorem adj_contract_base {x z : ℕ} (hx : x ∉ C) (hz : z ∈ C) (h : Adj E x z) :
    Adj (contract C E) x (C.getD 0 0) := by
  have hne : x ≠ C.getD 0 0 := fun h' => hx (h' ▸ getD_mem_of_lt (List.length_pos_of_mem hz))
  refine ⟨hne, h.2.imp (fun h' => mem_contract.2 ⟨_, h', ?_, ?_⟩)
    (fun h' => mem_contract.2 ⟨_, h', ?_, ?_⟩)⟩ <;>
    simp only [contractV_of_not_mem hx, contractV_of_mem hz] <;> first | exact hne | exact hne.symm

/-! ### Blossoms -/

-- A blossom with an uncovered base is an alternating path from its base.
private theorem IsBlossom.isAltPath (hB : IsBlossom E M C) : IsAltPath E M C where
  nodup := hB.nodup
  pos := by have := hB.three_le; omega
  adj i hi := by
    have := hB.adj i (by omega)
    rwa [Nat.mod_eq_of_lt hi] at this
  alt := hB.alt
  head := hB.base
  last h := absurd h (by have := hB.odd; omega)

-- An entry of `M` meeting `C` has both endpoints in `C`.
private theorem IsBlossom.mem_of_touch (hM : IsMatching E M) (hB : IsBlossom E M C)
    {e : ℕ × ℕ} (he : e ∈ M) (h : e.1 ∈ C ∨ e.2 ∈ C) : e.1 ∈ C ∧ e.2 ∈ C := by
  obtain ⟨i, hi, hix⟩ : ∃ i < C.length, e.1 = C.getD i 0 ∨ e.2 = C.getD i 0 := by
    rcases h with h | h
    · obtain ⟨i, hi, hix⟩ := exists_getD_eq_of_mem h
      exact ⟨i, hi, Or.inl hix.symm⟩
    · obtain ⟨i, hi, hix⟩ := exists_getD_eq_of_mem h
      exact ⟨i, hi, Or.inr hix.symm⟩
  obtain ⟨j, hj, rfl | rfl⟩ := hB.isAltPath.touch_cases hM he hi hix
  · exact ⟨getD_mem_of_lt (by omega), getD_mem_of_lt hj⟩
  · exact ⟨getD_mem_of_lt hj, getD_mem_of_lt (by omega)⟩

-- The only vertex of `C` not covered by `M` is the base.
private theorem IsBlossom.eq_base (hB : IsBlossom E M C) {x : ℕ} (hx : x ∈ C)
    (hc : ¬ Covered M x) : x = C.getD 0 0 := by
  obtain ⟨k, hk, rfl⟩ := exists_getD_eq_of_mem hx
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rfl
  · obtain ⟨e, he, -, hek⟩ := hB.isAltPath.covered_of_index hk1 (by have := hB.odd; omega)
    exact absurd ⟨e, he, hek⟩ hc

-- Shrinking `C` in `M` keeps exactly the entries avoiding `C`.
private theorem IsBlossom.contract_eq_filter (hM : IsMatching E M) (hB : IsBlossom E M C) :
    contract C M = M.filter fun e => !(memV C e.1 || memV C e.2) := by
  have hc : M.filter (fun e => !decide (contractV C e.1 = contractV C e.2)) =
      M.filter fun e => !(memV C e.1 || memV C e.2) := by
    refine List.filter_congr fun e he => ?_
    by_cases h : e.1 ∈ C ∨ e.2 ∈ C
    · obtain ⟨h1, h2⟩ := hB.mem_of_touch hM he h
      simp [contractV_of_mem h1, contractV_of_mem h2, h1]
    · simp only [not_or] at h
      simp [contractV_of_not_mem h.1, contractV_of_not_mem h.2, h.1, h.2, hM.ne he]
  rw [contract_eq, hc]
  refine (List.map_congr_left fun e he => ?_).trans (List.map_id _)
  simp only [List.mem_filter, Bool.not_or, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true, memV_eq_false] at he
  rw [contractV_of_not_mem he.2.1, contractV_of_not_mem he.2.2]
  rfl

/-- **Shrinking a blossom keeps a matching.** Let $M$ be a matching of the edge list $E$ (a list of
pairs joining vertices adjacent in $E$, entries at different positions sharing no vertex), and
let $C = [c_0, \dots, c_{2k}]$ be a blossom of $M$ in $E$ with an uncovered base: an odd cycle of
$E$ without repeated vertices whose pairs $\{c_{2l-1}, c_{2l}\}$ are entries of $M$, with $c_0$
covered by no entry of $M$. Shrink $C$ in $E$ and in $M$: rename every vertex of $C$ to $c_0$ and
delete the pairs whose two renamed endpoints coincide. Then the shrunken $M$ is a matching of the
shrunken $E$, with exactly $k = \lfloor |C| / 2 \rfloor$ entries fewer than $M$. -/
theorem isMatching_contract (hM : IsMatching E M) (hB : IsBlossom E M C) :
    IsMatching (contract C E) (contract C M) ∧
      (contract C M).length + C.length / 2 = M.length := by
  rw [hB.contract_eq_filter hM]
  refine ⟨⟨fun e he => ?_, hM.pairwise.sublist List.filter_sublist⟩, ?_⟩
  · obtain ⟨heM, h⟩ := List.mem_filter.1 he
    simp only [Bool.not_or, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      memV_eq_false] at h
    exact adj_contract_of_not_mem h.1 h.2 (hM.adj e heM)
  · have h1 := hB.isAltPath.length_filter_touch hM
    have h2 := List.length_eq_length_filter_add (l := M) (fun e => memV C e.1 || memV C e.2)
    have := hB.odd
    omega

/-! ### Augmenting paths through a shrunken blossom -/

-- The reverse of an augmenting path is augmenting.
private theorem isAugPath_reverse {P : List ℕ} (hP : IsAugPath E M P) :
    IsAugPath E M P.reverse := by
  have hlen := hP.two_le
  have heven := hP.even
  have hrev : ∀ i < P.length, P.reverse.getD i 0 = P.getD (P.length - 1 - i) 0 :=
    fun i hi => congrFun (List.getD_reverse i hi) 0
  refine ⟨List.nodup_reverse.2 hP.nodup, by simpa using hlen, by simpa using heven,
    fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
  · rw [List.length_reverse] at hi
    rw [hrev i (by omega), hrev (i + 1) hi]
    have := hP.adj (P.length - 1 - (i + 1)) (by omega)
    rw [show P.length - 1 - (i + 1) + 1 = P.length - 1 - i by omega] at this
    exact this.symm
  · rw [List.length_reverse] at hi
    rw [hrev i (by omega), hrev (i + 1) hi]
    have := hP.alt (P.length - 1 - (i + 1)) (by omega)
    rw [show P.length - 1 - (i + 1) + 1 = P.length - 1 - i by omega] at this
    constructor
    · intro h
      have := this.1 h.symm
      omega
    · intro h
      exact (this.2 (by omega)).symm
  · rw [hrev 0 (by omega), Nat.sub_zero]
    exact hP.last
  · rw [List.length_reverse, hrev _ (by omega), show P.length - 1 - (P.length - 1) = 0 by omega]
    exact hP.head

-- Entries of a prefix.
private theorem getD_take_of_lt {l : List ℕ} {i j : ℕ} (h : i < j) :
    (l.take j).getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, h]

-- An augmenting path that starts outside the blossom gives one of the shrunken pair: the path
-- itself if it avoids `C`, and otherwise its part before `C` followed by the base.
private theorem exists_isAugPath_contract (hM : IsMatching E M) (hB : IsBlossom E M C)
    {P : List ℕ} (hP : IsAugPath E M P) (h0 : P.getD 0 0 ∉ C) :
    ∃ Q, IsAugPath (contract C E) (contract C M) Q := by
  have hfil := hB.contract_eq_filter hM
  have hsub : ∀ e ∈ contract C M, e ∈ M ∧ e.1 ∉ C ∧ e.2 ∉ C := by
    intro e he
    rw [hfil, List.mem_filter] at he
    simpa using he
  have hkeep : ∀ e ∈ M, e.1 ∉ C ∨ e.2 ∉ C → e ∈ contract C M := by
    intro e he h
    have h' : e.1 ∉ C ∧ e.2 ∉ C := by
      by_contra hc
      have := hB.mem_of_touch hM he (by tauto)
      tauto
    rw [hfil, List.mem_filter]
    simp [he, h'.1, h'.2]
  have hcov : ∀ x, Covered (contract C M) x → Covered M x ∧ x ∉ C := by
    rintro x ⟨e, he, hex⟩
    obtain ⟨heM, h1, h2⟩ := hsub e he
    refine ⟨⟨e, heM, hex⟩, ?_⟩
    rcases hex with rfl | rfl
    exacts [h1, h2]
  have hinm : ∀ x y, x ∉ C → (InM (contract C M) x y ↔ InM M x y) := by
    intro x y hx
    constructor
    · exact fun h => h.imp (fun h' => (hsub _ h').1) (fun h' => (hsub _ h').1)
    · exact fun h => h.imp (fun h' => hkeep _ h' (Or.inl hx)) (fun h' => hkeep _ h' (Or.inr hx))
  have hb : C.getD 0 0 ∈ C := getD_mem_of_lt (by have := hB.three_le; omega)
  by_cases hex : ∃ j, j < P.length ∧ P.getD j 0 ∈ C
  · obtain ⟨hjP, hjC⟩ := Nat.find_spec hex
    set j := Nat.find hex
    have hmin : ∀ i < j, P.getD i 0 ∉ C := fun i hi h => Nat.find_min hex hi ⟨by omega, h⟩
    have hj0 : 0 < j := Nat.pos_of_ne_zero fun h => h0 (h ▸ hjC)
    -- The edge into `C` is not a matching edge, so `j` is odd.
    have hjodd : j % 2 = 1 := by
      have hnot : ¬ InM M (P.getD (j - 1) 0) (P.getD (j - 1 + 1) 0) := by
        rw [Nat.sub_add_cancel hj0]
        rintro (h | h)
        · exact hmin (j - 1) (by omega) (hB.mem_of_touch hM h (Or.inr hjC)).1
        · exact hmin (j - 1) (by omega) (hB.mem_of_touch hM h (Or.inl hjC)).2
      have := (hP.alt (j - 1) (by omega)).not.1 hnot
      omega
    have hQ : ∀ i < j, (P.take j ++ [C.getD 0 0]).getD i 0 = P.getD i 0 := fun i hi => by
      rw [List.getD_append _ _ _ _ (by rw [List.length_take]; omega), getD_take_of_lt hi]
    have hQj : (P.take j ++ [C.getD 0 0]).getD j 0 = C.getD 0 0 := by
      rw [List.getD_append_right _ _ _ _ (by rw [List.length_take]; omega), List.length_take,
        Nat.min_eq_left (by omega), Nat.sub_self]
      rfl
    have hlenQ : (P.take j ++ [C.getD 0 0]).length = j + 1 := by
      rw [List.length_append, List.length_take, Nat.min_eq_left (by omega)]
      rfl
    refine ⟨P.take j ++ [C.getD 0 0], ⟨?_, by omega, by omega, fun i hi => ?_, fun i hi => ?_,
      ?_, ?_⟩⟩
    · refine List.nodup_append.2 ⟨hP.nodup.sublist (List.take_sublist _ _), List.nodup_singleton _,
        fun a ha c hc => ?_⟩
      rw [List.mem_singleton] at hc
      subst hc
      obtain ⟨i, hi, rfl⟩ := exists_getD_eq_of_mem ha
      have hij : i < j := by simp at hi; omega
      rw [getD_take_of_lt hij]
      exact fun h => hmin i hij (h ▸ hb)
    · rw [hlenQ] at hi
      rcases Nat.lt_or_ge (i + 1) j with hij | hij
      · rw [hQ i (by omega), hQ (i + 1) hij]
        exact adj_contract_of_not_mem (hmin i (by omega)) (hmin (i + 1) hij) (hP.adj i (by omega))
      · obtain rfl : i = j - 1 := by omega
        rw [hQ _ (by omega), Nat.sub_add_cancel hj0, hQj]
        have := hP.adj (j - 1) (by omega)
        rw [Nat.sub_add_cancel hj0] at this
        exact adj_contract_base (hmin _ (by omega)) hjC this
    · rw [hlenQ] at hi
      rcases Nat.lt_or_ge (i + 1) j with hij | hij
      · rw [hQ i (by omega), hQ (i + 1) hij, hinm _ _ (hmin i (by omega))]
        exact hP.alt i (by omega)
      · obtain rfl : i = j - 1 := by omega
        rw [hQ _ (by omega), Nat.sub_add_cancel hj0, hQj]
        refine iff_of_false (fun h => (hcov _ h.symm.covered).2 hb) (by omega)
    · rw [hQ 0 hj0]
      exact fun h => hP.head (hcov _ h).1
    · rw [hlenQ, Nat.add_sub_cancel, hQj]
      exact fun h => (hcov _ h).2 hb
  · have hall : ∀ i < P.length, P.getD i 0 ∉ C := fun i hi h => hex ⟨i, hi, h⟩
    refine ⟨P, hP.nodup, hP.two_le, hP.even, fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
    · exact adj_contract_of_not_mem (hall i (by omega)) (hall (i + 1) hi) (hP.adj i hi)
    · rw [hinm _ _ (hall i (by omega))]
      exact hP.alt i hi
    · exact fun h => hP.head (hcov _ h).1
    · exact fun h => hP.last (hcov _ h).1

/-- **Shrinking a blossom keeps augmenting paths (Edmonds).** Let $M$ be a matching of the edge
list $E$ and $C = [c_0, \dots, c_{2k}]$ a blossom of $M$ in $E$ with an uncovered base $c_0$.
Shrink $C$ in $E$ and in $M$ by renaming every vertex of $C$ to $c_0$ and deleting the pairs whose
two renamed endpoints coincide. If some matching of $E$ has more entries than $M$, then some
matching of the shrunken $E$ has more entries than the shrunken $M$. -/
theorem not_isMaximum_contract (hM : IsMatching E M) (hB : IsBlossom E M C)
    (h : ¬ IsMaximum E M) : ¬ IsMaximum (contract C E) (contract C M) := by
  obtain ⟨P, hP⟩ := exists_isAugPath_of_not_isMaximum hM h
  have hm := (isMatching_contract hM hB).1
  by_cases h0 : P.getD 0 0 ∈ C
  · -- Then the first vertex is the base, and the reversed path starts outside `C`.
    have hb0 := hB.eq_base h0 hP.head
    have hlen := hP.two_le
    have hlast : P.reverse.getD 0 0 ∉ C := by
      rw [congrFun (List.getD_reverse 0 (by omega)) 0, Nat.sub_zero]
      intro hl
      have := (getD_eq_getD_iff hP.nodup (by omega) (by omega)).1
        (hb0.trans (hB.eq_base hl hP.last).symm)
      omega
    obtain ⟨Q, hQ⟩ := exists_isAugPath_contract hM hB (isAugPath_reverse hP) hlast
    exact hQ.not_isMaximum hm
  · obtain ⟨Q, hQ⟩ := exists_isAugPath_contract hM hB hP h0
    exact hQ.not_isMaximum hm

/-! ### Expanding -/

-- The fold defining `partnerOf` ignores entries not at `x`.
private theorem foldl_partner_of_forall {x : ℕ} : ∀ (N : List (ℕ × ℕ)) (r : ℕ),
    (∀ e ∈ N, ¬ (e.1 = x ∨ e.2 = x)) →
      N.foldl (fun r e => if touches x e then other x e else r) r = r
  | [], _, _ => rfl
  | e :: N, r, h => by
    have hc : ¬ touches x e = true := by simpa using h e List.mem_cons_self
    simp only [List.foldl_cons]
    rw [ite_eq_right hc]
    exact foldl_partner_of_forall N r fun f hf => h f (List.mem_cons_of_mem _ hf)

-- If `e₀` is the only entry of `N` at `x`, the fold defining `partnerOf` gives its other end.
private theorem foldl_partner_of_unique {x : ℕ} {e₀ : ℕ × ℕ} (hx : e₀.1 = x ∨ e₀.2 = x) :
    ∀ (N : List (ℕ × ℕ)) (r : ℕ), e₀ ∈ N → (∀ e ∈ N, (e.1 = x ∨ e.2 = x) → e = e₀) →
      N.foldl (fun r e => if touches x e then other x e else r) r = other x e₀
  | [], _, h, _ => absurd h List.not_mem_nil
  | e :: N, r, hmem, huniq => by
    simp only [List.foldl_cons]
    by_cases hN : e₀ ∈ N
    · exact foldl_partner_of_unique hx N _ hN fun f hf => huniq f (List.mem_cons_of_mem _ hf)
    · obtain rfl : e = e₀ := by
        rcases List.mem_cons.1 hmem with h | h
        · exact h.symm
        · exact absurd h hN
      have hc : touches x e = true := by simpa using hx
      rw [ite_eq_left hc]
      exact foldl_partner_of_forall N _ fun f hf hfx =>
        hN (huniq f (List.mem_cons_of_mem _ hf) hfx ▸ hf)

-- Once the fold defining `entryOf` has left `y`, it stays.
private theorem foldl_entry_of_ne {y : ℕ} : ∀ (E : List (ℕ × ℕ)) (r : ℕ), r ≠ y →
    E.foldl (fun r e =>
      if decide (r = y) && touches y e && memV C (other y e) then other y e else r) r = r
  | [], _, _ => rfl
  | e :: E, r, hr => by
    have hc : ¬ (decide (r = y) && touches y e && memV C (other y e)) = true := by simp [hr]
    simp only [List.foldl_cons]
    rw [ite_eq_right hc]
    exact foldl_entry_of_ne E r hr

-- The fold defining `entryOf` finds an edge from `y` into `C` when there is one.
private theorem foldl_entry_spec {y : ℕ} (hy : y ∉ C) : ∀ E : List (ℕ × ℕ),
    (∃ f ∈ E, (f.1 = y ∨ f.2 = y) ∧ other y f ∈ C) →
      ∃ f ∈ E, (f.1 = y ∨ f.2 = y) ∧ other y f ∈ C ∧
        E.foldl (fun r e =>
          if decide (r = y) && touches y e && memV C (other y e) then other y e else r) y =
          other y f
  | [], ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | e :: E, ⟨f, hf, hfy, hfC⟩ => by
    simp only [List.foldl_cons]
    by_cases he : (e.1 = y ∨ e.2 = y) ∧ other y e ∈ C
    · have hc : (decide True && touches y e && memV C (other y e)) = true := by simpa using he
      rw [ite_eq_left hc]
      exact ⟨e, List.mem_cons_self, he.1, he.2,
        foldl_entry_of_ne E (other y e) fun h => hy (h ▸ he.2)⟩
    · have hc : ¬ (decide True && touches y e && memV C (other y e)) = true := by simpa using he
      rw [ite_eq_right hc]
      rcases List.mem_cons.1 hf with rfl | hf
      · exact absurd ⟨hfy, hfC⟩ he
      · obtain ⟨f', hf', h1, h2, h3⟩ := foldl_entry_spec hy E ⟨f, hf, hfy, hfC⟩
        exact ⟨f', List.mem_cons_of_mem _ hf', h1, h2, h3⟩

-- The pairs of a list without repetitions are pairwise disjoint.
private theorem pairwise_disj_pairsOf {l : List ℕ} (h : l.Nodup) : (pairsOf l).Pairwise Disj := by
  unfold pairsOf
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := l.length / 2))
  intro a b ha hb hab
  simp only [List.mem_range] at ha hb
  have h' := fun i j (hi : i < l.length) (hj : j < l.length) => (getD_eq_getD_iff h hi hj).not.mpr
  exact ⟨h' _ _ (by omega) (by omega) (by omega), h' _ _ (by omega) (by omega) (by omega),
    h' _ _ (by omega) (by omega) (by omega), h' _ _ (by omega) (by omega) (by omega)⟩

-- The cycle edges `{c_{j+1}, c_{j+2}}, {c_{j+3}, c_{j+4}}, …` (indices modulo `|C|`) form a
-- matching of `E` covering every vertex of `C` except `c_j`.
private theorem cyclePairs_spec (hnodup : C.Nodup) (hodd : C.length % 2 = 1)
    (hadj : ∀ j, j < C.length → Adj E (C.getD j 0) (C.getD ((j + 1) % C.length) 0)) {j : ℕ}
    (hj : j < C.length) :
    IsMatching E (pairsOf ((rotateTo C j).drop 1)) ∧
      (∀ e ∈ pairsOf ((rotateTo C j).drop 1), ∀ x, (e.1 = x ∨ e.2 = x) →
        x ∈ C ∧ x ≠ C.getD j 0) ∧
      (pairsOf ((rotateTo C j).drop 1)).length = C.length / 2 := by
  have hR : rotateTo C j = C.rotate j := (List.rotate_eq_drop_append_take hj.le).symm
  have hRlen : (rotateTo C j).length = C.length := by rw [hR, List.length_rotate]
  have hRnd : (rotateTo C j).Nodup := by
    rw [hR]
    exact List.nodup_rotate.2 hnodup
  have hget : ∀ i < C.length, (rotateTo C j).getD i 0 = C.getD ((i + j) % C.length) 0 := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]
    simp only [hR, List.getElem_rotate]
  have hD : ∀ i, i + 1 < C.length →
      ((rotateTo C j).drop 1).getD i 0 = (rotateTo C j).getD (i + 1) 0 := by
    intro i hi
    simp [List.getD_eq_getElem?_getD]
  have hpos : 0 < C.length := by omega
  refine ⟨⟨fun e he => ?_, pairwise_disj_pairsOf (hRnd.sublist (List.drop_sublist _ _))⟩,
    fun e he x hx => ?_, ?_⟩
  · obtain ⟨m, hm, rfl⟩ := mem_pairsOf.1 he
    rw [List.length_drop, hRlen] at hm
    rw [hD (2 * m) (by omega), hD (2 * m + 1) (by omega), hget _ (by omega),
      hget _ (by omega)]
    have := hadj ((2 * m + 1 + j) % C.length) (Nat.mod_lt _ hpos)
    rwa [Nat.mod_add_mod, show 2 * m + 1 + j + 1 = 2 * m + 1 + 1 + j by omega] at this
  · obtain ⟨m, hm, rfl⟩ := mem_pairsOf.1 he
    rw [List.length_drop, hRlen] at hm
    have key : ∀ i, 1 ≤ i → i < C.length →
        (rotateTo C j).getD i 0 ∈ C ∧ (rotateTo C j).getD i 0 ≠ C.getD j 0 := by
      intro i hi1 hi2
      refine ⟨by rw [hget i hi2]; exact getD_mem_of_lt (Nat.mod_lt _ hpos), ?_⟩
      have h0 : (rotateTo C j).getD 0 0 = C.getD j 0 := by
        rw [hget 0 hpos, Nat.zero_add, Nat.mod_eq_of_lt hj]
      rw [← h0]
      exact (getD_eq_getD_iff hRnd (by omega) (by omega)).not.2 (by omega)
    rcases hx with rfl | rfl
    · rw [hD (2 * m) (by omega)]
      exact key _ (by omega) (by omega)
    · rw [hD (2 * m + 1) (by omega)]
      exact key _ (by omega) (by omega)
  · rw [length_pairsOf, List.length_drop, hRlen]
    omega

-- Pairs with endpoints outside `C` are disjoint from pairs with endpoints in `C`.
private theorem disj_of_not_mem {e f : ℕ × ℕ} (he1 : e.1 ∉ C) (he2 : e.2 ∉ C) (hf1 : f.1 ∈ C)
    (hf2 : f.2 ∈ C) : Disj e f :=
  ⟨fun h => he1 (h ▸ hf1), fun h => he1 (h ▸ hf2), fun h => he2 (h ▸ hf1),
    fun h => he2 (h ▸ hf2)⟩

-- Concatenating three matchings with pairwise disjoint entries gives a matching.
private theorem isMatching_append_append {A B L : List (ℕ × ℕ)} (hA : IsMatching E A)
    (hB : IsMatching E B) (hL : IsMatching E L) (hAB : ∀ e ∈ A, ∀ f ∈ B, Disj e f)
    (hAL : ∀ e ∈ A, ∀ f ∈ L, Disj e f) (hBL : ∀ e ∈ B, ∀ f ∈ L, Disj e f) :
    IsMatching E (A ++ B ++ L) := by
  refine ⟨fun e he => ?_, ?_⟩
  · simp only [List.mem_append] at he
    rcases he with (he | he) | he
    exacts [hA.adj e he, hB.adj e he, hL.adj e he]
  · rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨hA.pairwise, hB.pairwise, hAB⟩, hL.pairwise, fun e he f hf => ?_⟩
    simp only [List.mem_append] at he
    rcases he with he | he
    exacts [hAL e he f hf, hBL e he f hf]

-- A list without repetitions whose entries all equal a member has length one.
private theorem length_eq_one_of_nodup {α : Type*} {l : List α} {a : α} (hl : l.Nodup)
    (ha : a ∈ l) (h : ∀ x ∈ l, x = a) : l.length = 1 := by
  have hrep := List.eq_replicate_iff.2 ⟨rfl, h⟩
  rw [hrep, List.nodup_replicate] at hl
  have := List.length_pos_of_mem ha
  omega

/-- **Expanding a blossom.** Let $C = [c_0, \dots, c_{2k}]$ with $k \ge 1$ be an odd cycle of the
edge list $E$: a list without repeated entries such that $c_j$ and $c_{j+1}$ are adjacent in $E$
for every $j < 2k$, and so are $c_{2k}$ and $c_0$. Let $N$ be a matching of the edge list obtained
from $E$ by shrinking $C$ (renaming every vertex of $C$ to $c_0$ and deleting the pairs whose two
renamed endpoints coincide). Expand $N$: keep its entries that avoid $c_0$; if $N$ matches $c_0$
to a vertex $y$, replace that entry by the pair $(u, y)$, where the first entry of $E$ joining $y$
to a vertex of $C$ joins it to $u$, and otherwise let $u = c_0$; then, for $u = c_i$, add the $k$
pairs $(c_{i+1}, c_{i+2}), (c_{i+3}, c_{i+4}), \dots, (c_{i+2k-1}, c_{i+2k})$ of the cycle, indices
taken modulo $2k + 1$. The expansion is a matching of $E$ with exactly
$k = \lfloor |C| / 2 \rfloor$ more entries than $N$. -/
theorem expand_spec {N : List (ℕ × ℕ)} (hnodup : C.Nodup) (h3 : 3 ≤ C.length)
    (hodd : C.length % 2 = 1)
    (hadj : ∀ j, j < C.length → Adj E (C.getD j 0) (C.getD ((j + 1) % C.length) 0))
    (hN : IsMatching (contract C E) N) :
    IsMatching E (expand E C N) ∧ (expand E C N).length = N.length + C.length / 2 := by
  have hpos : 0 < C.length := by omega
  have hb : C.getD 0 0 ∈ C := getD_mem_of_lt hpos
  -- Endpoints in `C` of entries of `N` are the base.
  have hNb : ∀ e ∈ N, ∀ x, (e.1 = x ∨ e.2 = x) → x ∈ C → x = C.getD 0 0 := by
    intro e he x hx hxC
    rcases (hN.adj e he).2 with h | h
    · exact eq_base_of_mem_contract h hx hxC
    · exact eq_base_of_mem_contract h hx.symm hxC
  -- Entries of `N` away from the base avoid `C` and are edges of `E`.
  have hNE : ∀ e ∈ N, ¬ (e.1 = C.getD 0 0 ∨ e.2 = C.getD 0 0) →
      Adj E e.1 e.2 ∧ e.1 ∉ C ∧ e.2 ∉ C := by
    intro e he hnb
    have h1 : e.1 ∉ C := fun h => hnb (Or.inl (hNb e he e.1 (Or.inl rfl) h))
    have h2 : e.2 ∉ C := fun h => hnb (Or.inr (hNb e he e.2 (Or.inr rfl) h))
    obtain ⟨hne, hin⟩ := hN.adj e he
    exact ⟨⟨hne, hin.imp (mem_of_mem_contract h1 h2) (mem_of_mem_contract h2 h1)⟩, h1, h2⟩
  have hA : ∀ e ∈ dropTouch (C.getD 0 0) N,
      e ∈ N ∧ ¬ (e.1 = C.getD 0 0 ∨ e.2 = C.getD 0 0) := by
    intro e he
    rw [dropTouch_eq, List.mem_filter] at he
    simpa [touches, not_or] using he
  have hAm : IsMatching E (dropTouch (C.getD 0 0) N) :=
    ⟨fun e he => (hNE e (hA e he).1 (hA e he).2).1,
      by rw [dropTouch_eq]; exact hN.pairwise.sublist List.filter_sublist⟩
  have hlenA := List.length_eq_length_filter_add (l := N) (touches (C.getD 0 0))
  rw [← dropTouch_eq] at hlenA
  unfold expand expandWith
  by_cases hT : ∃ e ∈ N, e.1 = C.getD 0 0 ∨ e.2 = C.getD 0 0
  · -- The base is matched in `N`, to a vertex `y` outside `C`.
    obtain ⟨e₀, he₀, hte₀⟩ := hT
    have huniq : ∀ e ∈ N, (e.1 = C.getD 0 0 ∨ e.2 = C.getD 0 0) → e = e₀ :=
      fun e he hx => hN.eq_of_touch he he₀ hx hte₀
    rw [show partnerOf (C.getD 0 0) N = other (C.getD 0 0) e₀ from
      foldl_partner_of_unique hte₀ N _ he₀ huniq]
    have he₀' := eq_or_eq_of_touches hte₀
    have hy0 : e₀.1 = other (C.getD 0 0) e₀ ∨ e₀.2 = other (C.getD 0 0) e₀ := by
      rcases he₀' with h | h
      · exact Or.inr (congrArg Prod.snd h)
      · exact Or.inl (congrArg Prod.fst h)
    set y := other (C.getD 0 0) e₀
    have hyb : y ≠ C.getD 0 0 := by
      have := hN.ne he₀
      rcases he₀' with h | h <;> rw [h] at this
      · exact Ne.symm this
      · exact this
    have hyC : y ∉ C := fun h => hyb (hNb e₀ he₀ y hy0 h)
    -- Some edge of `E` joins `y` to `C`.
    have hex : ∃ f ∈ E, (f.1 = y ∨ f.2 = y) ∧ other y f ∈ C := by
      have hin : InM (contract C E) (C.getD 0 0) y := by
        have := (hN.adj e₀ he₀).2
        rcases he₀' with h | h <;> rw [h] at this
        · exact this
        · exact this.symm
      rcases hin with h | h
      · obtain ⟨f, hf, -, hfe⟩ := mem_contract.1 h
        simp only [Prod.mk.injEq] at hfe
        have h2 := eq_of_contractV_eq hyC hfe.2.symm
        have h1 : f.1 ∈ C := by
          by_contra h1
          rw [contractV_of_not_mem h1] at hfe
          exact h1 (hfe.1 ▸ hb)
        refine ⟨f, hf, Or.inr h2, ?_⟩
        have hne : f.1 ≠ y := fun h' => hyC (h' ▸ h1)
        rw [show f = (f.1, y) from Prod.ext rfl h2, other_of_snd hne]
        exact h1
      · obtain ⟨f, hf, -, hfe⟩ := mem_contract.1 h
        simp only [Prod.mk.injEq] at hfe
        have h1 := eq_of_contractV_eq hyC hfe.1.symm
        have h2 : f.2 ∈ C := by
          by_contra h2
          rw [contractV_of_not_mem h2] at hfe
          exact h2 (hfe.2 ▸ hb)
        refine ⟨f, hf, Or.inl h1, ?_⟩
        rw [show f = (y, f.2) from Prod.ext h1 rfl, other_of_fst]
        exact h2
    obtain ⟨f, hf, hfy, hfC, hu⟩ := foldl_entry_spec hyC E hex
    rw [show entryOf E C y = other y f from hu]
    set u := other y f
    have huy : Adj E u y := by
      refine ⟨fun h => hyC (h ▸ hfC), ?_⟩
      rcases eq_or_eq_of_touches hfy with h | h
      · exact Or.inr (h ▸ hf)
      · exact Or.inl (h ▸ hf)
    obtain ⟨hjlt, hju⟩ := idxOf_lt_of_mem hfC
    obtain ⟨hLm, hLv, hLlen⟩ := cyclePairs_spec hnodup hodd hadj hjlt
    simp only [hyb, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨isMatching_append_append hAm ⟨fun e he => ?_, List.pairwise_singleton _ _⟩ hLm
      (fun e he g hg => ?_) (fun e he g hg => ?_) (fun e he g hg => ?_), ?_⟩
    · rw [List.mem_singleton] at he
      subst he
      exact huy
    · rw [List.mem_singleton] at hg
      subst hg
      obtain ⟨heN, hnb⟩ := hA e he
      obtain ⟨-, h1, h2⟩ := hNE e heN hnb
      have hd := hN.disj heN he₀ fun h => hnb (h ▸ hte₀)
      refine ⟨fun h => h1 (h ▸ hfC), fun h => ?_, fun h => h2 (h ▸ hfC), fun h => ?_⟩
      · rcases hy0 with h' | h'
        · exact hd.1 (h.trans h'.symm)
        · exact hd.2.1 (h.trans h'.symm)
      · rcases hy0 with h' | h'
        · exact hd.2.2.1 (h.trans h'.symm)
        · exact hd.2.2.2 (h.trans h'.symm)
    · obtain ⟨heN, hnb⟩ := hA e he
      obtain ⟨-, h1, h2⟩ := hNE e heN hnb
      exact disj_of_not_mem h1 h2 (hLv g hg _ (Or.inl rfl)).1 (hLv g hg _ (Or.inr rfl)).1
    · rw [List.mem_singleton] at he
      subst he
      have g1 := hLv g hg _ (Or.inl rfl)
      have g2 := hLv g hg _ (Or.inr rfl)
      rw [hju] at g1 g2
      exact ⟨fun h => g1.2 h.symm, fun h => g2.2 h.symm,
        fun h => hyC ((show y = g.1 from h) ▸ g1.1), fun h => hyC ((show y = g.2 from h) ▸ g2.1)⟩
    · have h1 : (N.filter (touches (C.getD 0 0))).length = 1 :=
        length_eq_one_of_nodup (hN.nodup.filter _) (List.mem_filter.2 ⟨he₀, by simpa using hte₀⟩)
          fun e he => huniq e (List.mem_filter.1 he).1 (by simpa using (List.mem_filter.1 he).2)
      rw [List.length_append, List.length_append, List.length_singleton, hLlen]
      omega
  · -- The base is not matched in `N`.
    have hT' : ∀ e ∈ N, ¬ (e.1 = C.getD 0 0 ∨ e.2 = C.getD 0 0) := fun e he h => hT ⟨e, he, h⟩
    rw [show partnerOf (C.getD 0 0) N = C.getD 0 0 from foldl_partner_of_forall N _ hT']
    simp only [decide_true, ↓reduceIte]
    obtain ⟨hLm, hLv, hLlen⟩ := cyclePairs_spec hnodup hodd hadj hpos
    refine ⟨isMatching_append_append hAm ⟨by simp, by simp⟩ hLm (by simp)
      (fun e he g hg => ?_) (by simp), ?_⟩
    · obtain ⟨heN, hnb⟩ := hA e he
      obtain ⟨-, h1, h2⟩ := hNE e heN hnb
      exact disj_of_not_mem h1 h2 (hLv g hg _ (Or.inl rfl)).1 (hLv g hg _ (Or.inr rfl)).1
    · have h0 : (N.filter (touches (C.getD 0 0))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro e he
        simpa using hT' e he
      rw [List.length_append, List.length_append, List.length_nil, hLlen]
      omega

/-- **Shrinking shortens the edge list.** Shrink a list $C$ of vertices in the edge list $E$:
rename every vertex of $C$ to the first entry of $C$ and delete the pairs whose two renamed
endpoints coincide. If two vertices of $C$ are adjacent in $E$, the shrunken edge list has fewer
entries than $E$. -/
theorem length_contract_lt {u v : ℕ} (hu : u ∈ C) (hv : v ∈ C) (h : Adj E u v) :
    (contract C E).length < E.length := by
  rw [contract_eq, List.length_map, List.length_filter_lt_length_iff_exists]
  rcases h.2 with h' | h'
  · exact ⟨_, h', by simp [contractV_of_mem hu, contractV_of_mem hv]⟩
  · exact ⟨_, h', by simp [contractV_of_mem hu, contractV_of_mem hv]⟩

/-- **Shrinking keeps vertex bounds.** Let every pair $(u, v)$ of the edge list $E$ have $u < n$
and $v < n$, and let every entry of the list $C$ be below $n$. Shrink $C$ in $E$: rename every
vertex of $C$ to the first entry of $C$ and delete the pairs whose two renamed endpoints coincide.
Then every pair $(u, v)$ of the shrunken edge list also has $u < n$ and $v < n$. -/
theorem contract_lt {n : ℕ} (hlt : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (hC : ∀ x ∈ C, x < n) :
    ∀ e ∈ contract C E, e.1 < n ∧ e.2 < n := by
  have key : ∀ v, v < n → contractV C v < n := by
    intro v hv
    by_cases h : v ∈ C
    · rw [contractV_of_mem h]
      exact hC _ (getD_mem_of_lt (List.length_pos_of_mem h))
    · rwa [contractV_of_not_mem h]
  intro e he
  obtain ⟨f, hf, -, rfl⟩ := mem_contract.1 he
  exact ⟨key _ (hlt f hf).1, key _ (hlt f hf).2⟩

/-- **Shrinking produces no loops.** Shrink a list $C$ of vertices in the edge list $E$: rename
every vertex of $C$ to the first entry of $C$ and delete the pairs whose two renamed endpoints
coincide. Then every pair $(u, v)$ of the shrunken edge list has $u \ne v$. -/
theorem contract_ne : ∀ e ∈ contract C E, e.1 ≠ e.2 := by
  intro e he
  obtain ⟨f, -, hne, rfl⟩ := mem_contract.1 he
  exact hne

end Cslib.Algorithms.Lean.Blossom
