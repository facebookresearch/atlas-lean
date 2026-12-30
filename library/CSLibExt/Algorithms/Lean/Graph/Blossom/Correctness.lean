/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Blossom.Flower

/-!
# Correctness of Edmonds' blossom algorithm

One augmentation (`improve`) either returns a matching with one more edge or certifies that the
matching is maximum (`improve_spec`). The shrinking phase keeps an invariant (`DescendInv`): a
maximum matching of the current shrunken graph certifies maximality of the original matching
(Edmonds' shrinking lemma, `not_isMaximum_contract`), and a matching of the current shrunken
graph with one more edge expands, through the stack of shrunken cycles, to a matching of the
original graph with one more edge (`expand_spec`). Each shrink shortens the edge list, so the
phase ends within $|E| + 1$ steps. Repeating `improve` from the empty matching gives a maximum
matching (`isMaximum_maxMatching`), and `matchingAlgo` decides the matching problem
(`matchingAlgo_eq`).

## References

* [J. Edmonds, *Paths, trees, and flowers* (§3.7, p. 453)][edmonds1965paths]
* [J. Edmonds, *Paths, trees, and flowers* (§§4.12–4.15, pp. 458–459)][edmonds1965paths]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Blossom

/-! ### Expanding through the stack -/

-- `unwind stack N`: expand `N` with `expand E C` for each entry `(E, C)` of the stack,
-- newest first.
def unwind (stack : List (List (ℕ × ℕ) × List ℕ)) (N : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  stack.foldl (fun N p => expand p.1 p.2 N) N

theorem iterate_ascendStep_nil (N : List (ℕ × ℕ)) :
    ∀ t, ascendStep^[t] (N, []) = (N, [])
  | 0 => rfl
  | t + 1 => by
    rw [Function.iterate_succ_apply, show ascendStep (N, []) = (N, []) by simp [ascendStep]]
    exact iterate_ascendStep_nil N t

theorem iterate_ascendStep :
    ∀ (t : ℕ) (stack : List (List (ℕ × ℕ) × List ℕ)) (N : List (ℕ × ℕ)), stack.length ≤ t →
      (ascendStep^[t] (N, stack)).1 = unwind stack N
  | t, [], N, _ => by rw [iterate_ascendStep_nil]; rfl
  | 0, _ :: _, _, h => by simp at h
  | t + 1, p :: stack, N, h => by
    rw [Function.iterate_succ_apply,
      show ascendStep (N, p :: stack) = (expand p.1 p.2 N, stack) by simp [ascendStep]]
    rw [iterate_ascendStep t stack _ (by simpa using h)]
    rfl

/-! ### The shrinking phase -/

section Descend

variable (n : ℕ) (E₀ M₀ : List (ℕ × ℕ))

-- Invariant of the shrinking phase, relative to the original edge list `E₀` and matching `M₀`:
-- the current edge list has no loops and endpoints below `n`; its length plus the stack height
-- is at most `|E₀|`; while searching, the current matching is a matching, a matching of the
-- current edge list with one more edge expands through the stack to a matching of `E₀` with
-- `|M₀| + 1` edges, and maximality of the current matching implies maximality of `M₀`; status
-- `1` means the current matching expands to such a matching, status `2` that `M₀` is maximum.
def DescendInv (st : DescendState) : Prop :=
  (∀ e ∈ st.1, e.1 ≠ e.2) ∧ (∀ e ∈ st.1, e.1 < n ∧ e.2 < n) ∧
    st.1.length + st.2.2.1.length ≤ E₀.length ∧ st.2.2.2 ≤ 2 ∧
    (st.2.2.2 = 0 → IsMatching st.1 st.2.1 ∧
      (∀ N, IsMatching st.1 N → N.length = st.2.1.length + 1 →
        IsMatching E₀ (unwind st.2.2.1 N) ∧ (unwind st.2.2.1 N).length = M₀.length + 1) ∧
      (IsMaximum st.1 st.2.1 → IsMaximum E₀ M₀)) ∧
    (st.2.2.2 = 1 → IsMatching E₀ (unwind st.2.2.1 st.2.1) ∧
      (unwind st.2.2.1 st.2.1).length = M₀.length + 1) ∧
    (st.2.2.2 = 2 → IsMaximum E₀ M₀)

variable {n E₀ M₀}

theorem descendInv_init (hE : ∀ e ∈ E₀, e.1 ≠ e.2) (hlt : ∀ e ∈ E₀, e.1 < n ∧ e.2 < n)
    (hM : IsMatching E₀ M₀) : DescendInv n E₀ M₀ (E₀, M₀, [], 0) := by
  refine ⟨hE, hlt, by simp, by simp, fun _ => ⟨hM, fun N hN hl => ⟨hN, hl⟩, id⟩, by simp,
    by simp⟩

theorem descendStep_of_ne {st : DescendState} (h : st.2.2.2 ≠ 0) : descendStep n st = st := by
  simp [descendStep, h]

-- The three outcomes of one searching step.
theorem descendStep_eq {st : DescendState} (h : st.2.2.2 = 0) :
    descendStep n st =
      if findWalk n st.1 st.2.1 = [] then (st.1, st.2.1, st.2.2.1, 2)
      else if (eraseLoops (findWalk n st.1 st.2.1)).2.2 = true then
        shrinkFlower st.1 st.2.1 st.2.2.1 (eraseLoops (findWalk n st.1 st.2.1))
      else (st.1, flipPath (eraseLoops (findWalk n st.1 st.2.1)).1 st.2.1, st.2.2.1, 1) := by
  simp only [descendStep, h, decide_true, ↓reduceIte, onWalk, onErased]
  by_cases hw : findWalk n st.1 st.2.1 = []
  · simp [hw]
  · have : (findWalk n st.1 st.2.1).length ≠ 0 := by simpa using hw
    simp [hw, this]

theorem descendInv_step {st : DescendState} (hinv : DescendInv n E₀ M₀ st) :
    DescendInv n E₀ M₀ (descendStep n st) := by
  obtain ⟨Ec, Mc, stack, s⟩ := st
  obtain ⟨hE, hlt, hlen, hs2, h0, h1, h2⟩ := hinv
  dsimp only at hE hlt hlen hs2 h0 h1 h2
  by_cases hs : s = 0
  swap
  · rw [descendStep_of_ne (st := (Ec, Mc, stack, s)) hs]
    exact ⟨hE, hlt, hlen, hs2, h0, h1, h2⟩
  subst hs
  obtain ⟨hM, hlift, hmax⟩ := h0 rfl
  rw [descendStep_eq (st := (Ec, Mc, stack, 0)) rfl]
  dsimp only
  split_ifs with hw hr
  · -- no walk: the matching is maximum
    refine ⟨hE, hlt, hlen, by simp, by simp, by simp, fun _ => hmax ?_⟩
    by_contra hnm
    obtain ⟨P, hP⟩ := exists_isAugPath_of_not_isMaximum hM hnm
    exact findWalk_ne_nil hlt hP hw
  · -- a flower: flip the stem and shrink the cycle
    have hfw := findWalk_spec hE hw
    set r := eraseLoops (findWalk n Ec Mc) with hrdef
    have hF : FlowerRev Ec Mc r.1 r.2.1 := by
      rcases eraseLoops_spec hM hfw with ⟨h, -⟩ | ⟨-, h⟩
      · rw [← hrdef] at h; rw [h] at hr; exact absurd hr (by simp)
      · exact h
    obtain ⟨hM1, hlen1, hB⟩ := flower_flip hM hF
    set C := (r.1.take (r.2.1 + 1)).reverse with hC
    set M1 := flipPath (r.1.drop r.2.1).reverse Mc with hM1def
    have hCn := flower_lt hlt hF
    obtain ⟨hMc, hlenc⟩ := isMatching_contract hM1 hB
    have h3 := hB.three_le
    have hadj01 : Adj Ec (C.getD 0 0) (C.getD 1 0) := by
      have := hB.adj 0 (by omega)
      rwa [show (0 + 1) % C.length = 1 from Nat.mod_eq_of_lt (by omega)] at this
    have hshort : (contract C Ec).length < Ec.length :=
      length_contract_lt (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
        (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _) hadj01
    unfold shrinkFlower
    rw [← hC, ← hM1def]
    refine ⟨contract_ne, contract_lt hlt hCn, by simp; omega, by simp, fun _ => ⟨hMc, ?_, ?_⟩,
      by simp, by simp⟩
    · intro N hN hl
      dsimp only at hN hl ⊢
      obtain ⟨hNE, hNl⟩ := expand_spec hB.nodup hB.three_le hB.odd hB.adj hN
      have := hlift (expand Ec C N) hNE (by omega)
      exact this
    · intro hmaxc
      apply hmax
      refine ⟨hM, fun N hN => ?_⟩
      have hm1 : IsMaximum Ec M1 := by
        by_contra hnm
        exact not_isMaximum_contract hM1 hB hnm hmaxc
      have := hm1.2 N hN
      omega
  · -- an augmenting path: flip it
    have hfw := findWalk_spec hE hw
    set r := eraseLoops (findWalk n Ec Mc) with hrdef
    have hP : IsAugPath Ec Mc r.1 := by
      rcases eraseLoops_spec hM hfw with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · rw [← hrdef] at h; exact absurd h hr
    obtain ⟨hN, hNl⟩ := hP.flipPath hM
    exact ⟨hE, hlt, hlen, by simp, by simp, fun _ => hlift _ hN hNl, by simp⟩

theorem descendInv_iterate (hE : ∀ e ∈ E₀, e.1 ≠ e.2) (hlt : ∀ e ∈ E₀, e.1 < n ∧ e.2 < n)
    (hM : IsMatching E₀ M₀) :
    ∀ t, DescendInv n E₀ M₀ ((descendStep n)^[t] (E₀, M₀, [], 0))
  | 0 => descendInv_init hE hlt hM
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    exact descendInv_step (descendInv_iterate hE hlt hM t)

-- While searching, the stack height is the number of steps taken.
theorem stack_length_iterate :
    ∀ t, ((descendStep n)^[t] (E₀, M₀, [], 0)).2.2.2 = 0 →
      ((descendStep n)^[t] (E₀, M₀, [], 0)).2.2.1.length = t
  | 0, _ => rfl
  | t + 1, h => by
    rw [Function.iterate_succ_apply'] at h ⊢
    set st := (descendStep n)^[t] (E₀, M₀, [], 0)
    by_cases hs : st.2.2.2 = 0
    · have ih := stack_length_iterate t hs
      rw [descendStep_eq hs] at h ⊢
      split_ifs at h ⊢ with hw hr
      simp only [shrinkFlower, List.length_cons, Nat.add_right_cancel_iff]
      exact ih
    · rw [descendStep_of_ne hs] at h
      exact absurd h hs

theorem status_ne_zero (hE : ∀ e ∈ E₀, e.1 ≠ e.2) (hlt : ∀ e ∈ E₀, e.1 < n ∧ e.2 < n)
    (hM : IsMatching E₀ M₀) :
    ((descendStep n)^[E₀.length + 1] (E₀, M₀, [], 0)).2.2.2 ≠ 0 := by
  intro h
  have h1 := stack_length_iterate _ h
  have h2 := (descendInv_iterate hE hlt hM (E₀.length + 1)).2.2.1
  omega

end Descend

/-! ### One augmentation -/

/-- **One augmentation is correct.** Let $E$ be an edge list without loops whose endpoints are
below $n$, and $M$ a matching of $E$. If one augmentation of Edmonds' algorithm on $(E, M)$
answers true, the matching it returns is a matching of $E$ with $|M| + 1$ edges; if it answers
false, $M$ is a maximum matching of $E$ and is returned unchanged.

Source: [J. Edmonds, *Paths, trees, and flowers* (§§4.12–4.15, pp. 458–459)][edmonds1965paths]. -/
theorem improve_spec {n : ℕ} {E M : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    (hlt : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (hM : IsMatching E M) :
    ((improve n E M).1 = true →
        IsMatching E (improve n E M).2 ∧ (improve n E M).2.length = M.length + 1) ∧
      ((improve n E M).1 = false → IsMaximum E M ∧ (improve n E M).2 = M) := by
  have hinv := descendInv_iterate hE hlt hM (E.length + 1)
  have hne := status_ne_zero hE hlt hM
  set d := (descendStep n)^[E.length + 1] (E, M, [], 0) with hd
  obtain ⟨-, -, hlen, hs2, -, h1, h2⟩ := hinv
  unfold improve finishImprove
  rw [← hd]
  by_cases hs : d.2.2.2 = 1
  · simp only [hs, decide_true, ↓reduceIte, Bool.true_eq_false, false_implies, and_true,
      forall_const]
    rw [iterate_ascendStep _ _ _ (by omega)]
    exact h1 hs
  · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte, false_implies, true_and,
      forall_const, and_true]
    exact h2 (by omega)

/-! ### The outer loop -/

theorem isMatching_nil (E : List (ℕ × ℕ)) : IsMatching E [] := ⟨by simp, by simp⟩

theorem outer_iterate {n : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    (hlt : ∀ e ∈ E, e.1 < n ∧ e.2 < n) :
    ∀ t, IsMatching E ((outerStep n E)^[t] []) ∧
      (IsMaximum E ((outerStep n E)^[t] []) ∨ ((outerStep n E)^[t] []).length = t)
  | 0 => ⟨isMatching_nil E, Or.inr rfl⟩
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    obtain ⟨hM, hor⟩ := outer_iterate hE hlt t
    set M := (outerStep n E)^[t] []
    have hspec := improve_spec hE hlt hM
    unfold outerStep keepBetter
    cases hb : (improve n E M).1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hM, Or.inl (hspec.2 hb).1⟩
    · simp only [↓reduceIte]
      obtain ⟨hM', hl'⟩ := hspec.1 hb
      refine ⟨hM', Or.inr ?_⟩
      rcases hor with hmax | hl
      · have := hmax.2 _ hM'; omega
      · omega

/-- **Edmonds' algorithm computes a maximum matching.** For an edge list $E$ without loops
whose endpoints are below $n$, the matching computed by Edmonds' algorithm with vertex count
$n$ (that many rounds of one augmentation from the empty matching) is a maximum matching of
$E$: a list of pairwise vertex-disjoint edges of $E$ such that no such list is longer.

Source: [J. Edmonds, *Paths, trees, and flowers* (§§4.12–4.15, pp. 458–459)][edmonds1965paths]. -/
theorem isMaximum_maxMatching {n : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    (hlt : ∀ e ∈ E, e.1 < n ∧ e.2 < n) : IsMaximum E (maxMatching n E) := by
  obtain ⟨hM, hor⟩ := outer_iterate hE hlt n
  rcases hor with hmax | hl
  · exact hmax
  · refine ⟨hM, fun N hN => ?_⟩
    have h1 := two_mul_length_le hlt hM
    have h2 := two_mul_length_le hlt hN
    unfold maxMatching
    omega

/-! ### The decision procedure -/

theorem wellFormed_eq_true {n : ℕ} {E : List (ℕ × ℕ)} :
    wellFormed n E = true ↔ ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
  simp [wellFormed, and_assoc]

open Classical in
/-- **Correctness of the matching decision procedure.** For a triple $(n, E, K)$ of a natural
number $n$, a list $E$ of pairs of natural numbers and a natural number $K$, the decision
procedure answers true exactly when every pair $(u, v)$ in $E$ has $u < n$, $v < n$ and
$u \neq v$, and some sublist $M$ of $E$ (keeping the order of $E$) with no repeated entries and
length at least $K$ has the property that any two different pairs in $M$ share no element.

Source: [J. Edmonds, *Paths, trees, and flowers* (§§4.12–4.15, pp. 458–459)][edmonds1965paths]. -/
theorem matchingAlgo_eq (i : ℕ × List (ℕ × ℕ) × ℕ) :
    matchingAlgo i = decide (
      (∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2) ∧
      ∃ matching : List (ℕ × ℕ), matching.Sublist i.2.1 ∧ matching.Nodup ∧
        matching.length ≥ i.2.2 ∧
        ∀ e₁ ∈ matching, ∀ e₂ ∈ matching, e₁ ≠ e₂ →
          e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) := by
  obtain ⟨n, E, K⟩ := i
  unfold matchingAlgo
  dsimp only
  by_cases hwf : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2
  · have hw : wellFormed n E = true := wellFormed_eq_true.mpr hwf
    rw [hw, Bool.true_and]
    have hrel := relabel_wellFormed (E := E) (fun e he => (hwf e he).2.2)
    have hmax := isMaximum_maxMatching (n := (vertexList E).length)
      (E := relabel (vertexList E) E) (fun e he => (hrel e he).2.2)
      (fun e he => ⟨(hrel e he).1, (hrel e he).2.1⟩)
    apply decide_eq_decide.mpr
    rw [exists_sublist_iff hwf, exists_isMatching_relabel_iff]
    constructor
    · intro h
      exact ⟨hwf, _, hmax.1, h⟩
    · rintro ⟨-, M, hM, hK⟩
      exact Nat.le_trans hK (hmax.2 M hM)
  · have hw : wellFormed n E = false := by
      rw [← Bool.not_eq_true, wellFormed_eq_true]; exact hwf
    rw [hw, Bool.false_and]
    symm
    simp only [decide_eq_false_iff_not, not_and]
    intro h
    exact absurd h hwf

end Cslib.Algorithms.Lean.Blossom
