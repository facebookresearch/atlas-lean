/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SimpleMaxCutUndirectedPathGraphsDefs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Defs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.Clique
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# SAT reduces to SIMPLE MAX CUT on undirected path graphs

SAT reduces to CLIQUE (`Cslib.Complexity.Karp.reduceClique`), and CLIQUE to DENSEST
k-SUBGRAPH (`Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect.cliqueToDensest`). An
instance `(n, E, k, l)` of DENSEST k-SUBGRAPH with `m` edges goes to a split graph. Its clique has
`2H` vertices in groups: `A` of size `α = g n + g + m`, `B` of size `β = g + m + 2 g k`, and one
group of size `g = n + m + 1` for each vertex of the input graph, where `H = α + g k`. Each group
has `M = 2H + 2` further vertices adjacent to all of the group, so that a large cut keeps every
group on one side. Each edge `(i, j)` gets one vertex adjacent to its own vertex of `A`, to a
vertex of group `i` and to a vertex of group `j`. With the threshold `H² + 2 H M + 2 m + l`, a
cut that large puts `A` and `B` on opposite sides and exactly `k` vertex groups on the side of
`A`, and these induce at least `l` edges. The graph is an undirected path graph on a spider tree:
one leg of length `M` for each group, and one leaf for each edge.

The output encoding is computed in polynomial time from the CLIQUE instance, whose counts are in
unary.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutUndirectedPathGraphs

section

open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance MaxCutFeasible)
open MetaMathlibExt.Complexity.NPComplete.DensestKSubgraph
  (DensestKSubgraphInstance DensestKSubgraphFeasible)

/-! ### Sizes -/

private def gs (n m : ℕ) : ℕ := n + m + 1
private def aSz (n m : ℕ) : ℕ := gs n m * n + gs n m + m
private def bSz (n k m : ℕ) : ℕ := gs n m + m + 2 * gs n m * k
private def half (n k m : ℕ) : ℕ := aSz n m + gs n m * k
private def cSz (n k m : ℕ) : ℕ := 2 * half n k m
private def mSz (n k m : ℕ) : ℕ := cSz n k m + 2
private def legs (n : ℕ) : ℕ := n + 2

private theorem cSz_eq (n k m : ℕ) : cSz n k m = aSz n m + bSz n k m + gs n m * n := by
  unfold cSz half aSz bSz; ring

/-! ### The edge list -/

private def xv (n k m i j : ℕ) : ℕ := aSz n m + bSz n k m + gs n m * i + j
private def wv (n k m q : ℕ) : ℕ := cSz n k m + mSz n k m * legs n + q

private def cliqueE (C : ℕ) : List (ℕ × ℕ) :=
  (List.range C).flatMap fun v => (List.range v).map fun u => (u, v)

private def forceGroup (C M L γ lo sz : ℕ) : List (ℕ × ℕ) :=
  (List.range M).flatMap fun t => (List.range sz).map fun u => (lo + u, C + t * L + γ)

private def forceE (n k m : ℕ) : List (ℕ × ℕ) :=
  forceGroup (cSz n k m) (mSz n k m) (legs n) 0 0 (aSz n m) ++
    forceGroup (cSz n k m) (mSz n k m) (legs n) 1 (aSz n m) (bSz n k m) ++
    (List.range n).flatMap fun i =>
      forceGroup (cSz n k m) (mSz n k m) (legs n) (i + 2) (xv n k m i 0) (gs n m)

private def wBlock (n k m q : ℕ) (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  [(q, wv n k m q), (xv n k m e.1 e.2, wv n k m q), (xv n k m e.2 e.1, wv n k m q)]

private def wE (n k : ℕ) (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range E.length).flatMap fun q => wBlock n k E.length q (E.getD q (0, 0))

private def targetN (n k m : ℕ) : ℕ := cSz n k m + mSz n k m * legs n + m

private def targetK (n k m l : ℕ) : ℕ :=
  half n k m * half n k m + mSz n k m * cSz n k m + 2 * m + l

private def targetE (n k : ℕ) (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  cliqueE (cSz n k E.length) ++ forceE n k E.length ++ wE n k E

private def target (i : DensestKSubgraphInstance) : MaxCutInstance :=
  (targetN i.1 i.2.2.1 i.2.1.length, targetE i.1 i.2.2.1 i.2.1,
    targetK i.1 i.2.2.1 i.2.1.length i.2.2.2)

/-! ### Counting cut edges -/

private def cuts (a : ℕ → Bool) (e : ℕ × ℕ) : Bool := a e.1 != a e.2

private def cutCount (a : ℕ → Bool) (E : List (ℕ × ℕ)) : ℕ := E.countP (cuts a)

private theorem feasible_iff (i : MaxCutInstance) (hw : ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1) :
    MaxCutFeasible i ↔ ∃ a : ℕ → Bool, i.2.2 ≤ cutCount a i.2.1 := by
  constructor
  · rintro ⟨S, -, cut, hsub, hlen, hc⟩
    refine ⟨fun v => decide (v ∈ S), hlen.trans ?_⟩
    have hall : cut.countP (cuts fun v => decide (v ∈ S)) = cut.length := by
      rw [List.countP_eq_length]
      intro e he
      rcases hc e he with h | h <;> simp [cuts, h.1, h.2]
    rw [← hall]
    exact hsub.countP_le
  · rintro ⟨a, h⟩
    refine ⟨(Finset.range i.1).filter (fun v => a v = true), fun v hv => ?_,
      i.2.1.filter (cuts a), List.filter_sublist, ?_, fun e he => ?_⟩
    · exact Finset.mem_range.mp (Finset.mem_filter.mp hv).1
    · rw [← List.countP_eq_length_filter]; exact h
    · obtain ⟨he, hx⟩ := List.mem_filter.mp he
      obtain ⟨h1, h2⟩ := hw e he
      simp only [Finset.mem_filter, Finset.mem_range, h1, h2, true_and]
      simp only [cuts, bne_iff_ne, ne_eq] at hx
      cases h₁ : a e.1 <;> cases h₂ : a e.2 <;> simp_all

private theorem countP_flatMap_range_le {α : Type*} {p : α → Bool} {f : ℕ → List α} {c : ℕ} (M : ℕ)
    (h : ∀ t < M, (f t).countP p ≤ c) : ((List.range M).flatMap f).countP p ≤ M * c := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.flatMap_append, List.countP_append, Nat.succ_mul]
    have h1 := ih fun t ht => h t (by omega)
    have h2 := h M (by omega)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    omega

private theorem countP_flatMap_range_eq {α : Type*} {p : α → Bool} {f : ℕ → List α} {c : ℕ} (M : ℕ)
    (h : ∀ t < M, (f t).countP p = c) : ((List.range M).flatMap f).countP p = M * c := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.flatMap_append, List.countP_append, Nat.succ_mul]
    have h1 := ih fun t ht => h t (by omega)
    have h2 := h M (by omega)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    omega

/-- The number of `true` colours among `0, …, C - 1`. -/
private def trues (a : ℕ → Bool) (C : ℕ) : ℕ := (List.range C).countP a

private theorem trues_le (a : ℕ → Bool) (C : ℕ) : trues a C ≤ C := by
  simpa [trues] using List.countP_le_length (p := a) (l := List.range C)

private theorem cutCount_cliqueE (a : ℕ → Bool) (C : ℕ) :
    cutCount a (cliqueE C) = trues a C * (C - trues a C) := by
  induction C with
  | zero => simp [cutCount, cliqueE, trues]
  | succ C ih =>
    have ht := trues_le a C
    have hcol : ((List.range C).map fun u => (u, C)).countP (cuts a) =
        if a C then C - trues a C else trues a C := by
      rw [List.countP_map]
      cases hC : a C
      · simp only [Bool.false_eq_true, ↓reduceIte, trues]
        congr 1; funext u; simp [cuts, hC]
      · have e1 : (List.range C).countP ((fun e : ℕ × ℕ => cuts a e) ∘ fun u => (u, C)) =
            (List.range C).countP (fun x => decide ¬a x = true) := by
          congr 1; funext u; simp [cuts, hC]
        have e2 := List.length_eq_countP_add_countP a (l := List.range C)
        simp only [List.length_range] at e2
        simp only [eq_self, ↓reduceIte, trues]
        rw [e1]
        omega
    have hsplit : cutCount a (cliqueE (C + 1)) =
        cutCount a (cliqueE C) + ((List.range C).map fun u => (u, C)).countP (cuts a) := by
      simp [cutCount, cliqueE, List.range_succ, List.flatMap_append, List.countP_append]
    have htr : trues a (C + 1) = trues a C + (if a C then 1 else 0) := by
      simp only [trues, List.range_succ, List.countP_append, List.countP_singleton]
    rw [hsplit, ih, hcol, htr]
    cases hC : a C
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [show C + 1 - trues a C = (C - trues a C) + 1 by omega]
      ring
    · simp only [eq_self, ↓reduceIte]
      rw [show C + 1 - (trues a C + 1) = C - trues a C by omega]
      ring

end

section

open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance MaxCutFeasible)
open MetaMathlibExt.Complexity.NPComplete.DensestKSubgraph
  (DensestKSubgraphInstance DensestKSubgraphFeasible)

/-- The number of `true` colours among `lo, …, lo + sz - 1`. -/
private def ones (a : ℕ → Bool) (lo sz : ℕ) : ℕ := (List.range sz).countP fun u => a (lo + u)

private theorem ones_le (a : ℕ → Bool) (lo sz : ℕ) : ones a lo sz ≤ sz := by
  simpa [ones] using List.countP_le_length (p := fun u => a (lo + u)) (l := List.range sz)

private theorem ones_of_mono (a : ℕ → Bool) (lo sz : ℕ) (h : ∀ u < sz, a (lo + u) = a lo) :
    ones a lo sz = if a lo then sz else 0 := by
  unfold ones
  cases hl : a lo
  · simp only [Bool.false_eq_true, ↓reduceIte, List.countP_eq_zero, List.mem_range]
    intro u hu; simp [h u hu, hl]
  · simp only [↓reduceIte]
    rw [List.countP_eq_length.mpr (fun u hu => by simp [h u (List.mem_range.mp hu), hl])]
    simp

private theorem block_cut (a : ℕ → Bool) (lo sz f : ℕ) :
    ((List.range sz).map fun u => (lo + u, f)).countP (cuts a) =
      if a f then sz - ones a lo sz else ones a lo sz := by
  rw [List.countP_map]
  have e2 := List.length_eq_countP_add_countP (fun u => a (lo + u)) (l := List.range sz)
  simp only [List.length_range] at e2
  cases hf : a f
  · simp only [Bool.false_eq_true, ↓reduceIte, ones]
    congr 1; funext u; simp [cuts, hf]
  · simp only [eq_self, ↓reduceIte, ones]
    have : (List.range sz).countP ((fun e : ℕ × ℕ => cuts a e) ∘ fun u => (lo + u, f)) =
        (List.range sz).countP (fun u => decide ¬a (lo + u) = true) := by
      congr 1; funext u; simp [cuts, hf]
    rw [this]; omega

private theorem forceGroup_le (a : ℕ → Bool) (C M L γ lo sz : ℕ) :
    cutCount a (forceGroup C M L γ lo sz) ≤ M * sz := by
  unfold cutCount forceGroup
  apply countP_flatMap_range_le
  intro t _
  rw [block_cut]
  have := ones_le a lo sz
  split <;> omega

private theorem forceGroup_split (a : ℕ → Bool) (C M L γ lo sz : ℕ) {u : ℕ} (hu : u < sz)
    (h : a (lo + u) ≠ a lo) : cutCount a (forceGroup C M L γ lo sz) + M ≤ M * sz := by
  have hpos : 0 < ones a lo sz := by
    unfold ones
    rw [List.countP_pos_iff]
    cases hl : a lo
    · exact ⟨u, List.mem_range.mpr hu, by simpa [hl] using h⟩
    · exact ⟨0, List.mem_range.mpr (by omega), by simpa using hl⟩
  have hlt : ones a lo sz < sz := by
    have e2 := List.length_eq_countP_add_countP (fun u => a (lo + u)) (l := List.range sz)
    simp only [List.length_range] at e2
    have : 0 < (List.range sz).countP (fun u => decide ¬a (lo + u) = true) := by
      rw [List.countP_pos_iff]
      cases hl : a lo
      · exact ⟨0, List.mem_range.mpr (by omega), by simpa using hl⟩
      · exact ⟨u, List.mem_range.mpr hu, by simpa [hl] using h⟩
    unfold ones; omega
  have hb : cutCount a (forceGroup C M L γ lo sz) ≤ M * (sz - 1) := by
    unfold cutCount forceGroup
    apply countP_flatMap_range_le
    intro t _
    rw [block_cut]
    split <;> omega
  have : M * (sz - 1) + M = M * sz := by
    rw [← Nat.mul_succ]; congr 1; omega
  omega

private theorem forceGroup_eq (a : ℕ → Bool) (C M L γ lo sz : ℕ) (b : Bool)
    (hm : ∀ u < sz, a (lo + u) = b) (hf : ∀ t < M, a (C + t * L + γ) = !b) :
    cutCount a (forceGroup C M L γ lo sz) = M * sz := by
  unfold cutCount forceGroup
  apply countP_flatMap_range_eq
  intro t ht
  rw [List.countP_map, List.countP_eq_length.mpr]
  · simp
  · intro u hu
    simp [cuts, hm u (List.mem_range.mp hu), hf t ht]

private theorem wBlock_le (a : ℕ → Bool) (n k m q : ℕ) (e : ℕ × ℕ) :
    cutCount a (wBlock n k m q e) ≤
      2 + (if a q = a (xv n k m e.1 e.2) ∧ a q = a (xv n k m e.2 e.1) then 1 else 0) := by
  have key : ∀ b0 b1 b2 bw : Bool, [(b0, bw), (b1, bw), (b2, bw)].countP
      (fun p : Bool × Bool => p.1 != p.2) ≤ 2 + (if b0 = b1 ∧ b0 = b2 then 1 else 0) := by
    decide
  have h := key (a q) (a (xv n k m e.1 e.2)) (a (xv n k m e.2 e.1)) (a (wv n k m q))
  unfold cutCount wBlock
  rw [show cuts a = (fun p : Bool × Bool => p.1 != p.2) ∘ (fun e : ℕ × ℕ => (a e.1, a e.2))
    from rfl, ← List.countP_map]
  simpa using h

private theorem wBlock_eq (a : ℕ → Bool) (n k m q : ℕ) (e : ℕ × ℕ) (hq : a q = true)
    (hw : a (wv n k m q) = (!a (xv n k m e.1 e.2) && !a (xv n k m e.2 e.1))) :
    cutCount a (wBlock n k m q e) =
      2 + (if a (xv n k m e.1 e.2) = true ∧ a (xv n k m e.2 e.1) = true then 1 else 0) := by
  have key : ∀ b1 b2 : Bool, [(true, !b1 && !b2), (b1, !b1 && !b2), (b2, !b1 && !b2)].countP
      (fun p : Bool × Bool => p.1 != p.2) = 2 + (if b1 = true ∧ b2 = true then 1 else 0) := by
    decide
  have h := key (a (xv n k m e.1 e.2)) (a (xv n k m e.2 e.1))
  unfold cutCount wBlock
  rw [show cuts a = (fun p : Bool × Bool => p.1 != p.2) ∘ (fun e : ℕ × ℕ => (a e.1, a e.2))
    from rfl, ← List.countP_map]
  simp only [List.map_cons, List.map_nil, hq, hw]
  exact h

private theorem countP_flatMap_range_le_sum {α : Type*} {p : α → Bool} {f : ℕ → List α} {g : ℕ → ℕ}
    (M : ℕ) (h : ∀ t < M, (f t).countP p ≤ g t) :
    ((List.range M).flatMap f).countP p ≤ ((List.range M).map g).sum := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.flatMap_append, List.countP_append, List.map_append,
      List.sum_append]
    have h1 := ih fun t ht => h t (by omega)
    have h2 := h M (by omega)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega

private theorem countP_flatMap_range_eq_sum {α : Type*} {p : α → Bool} {f : ℕ → List α} {g : ℕ → ℕ}
    (M : ℕ) (h : ∀ t < M, (f t).countP p = g t) :
    ((List.range M).flatMap f).countP p = ((List.range M).map g).sum := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.flatMap_append, List.countP_append, List.map_append,
      List.sum_append]
    have h1 := ih fun t ht => h t (by omega)
    have h2 := h M (by omega)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega

private theorem sum_two_add (M : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((List.range M).map fun q => 2 + (if P q then 1 else 0)).sum =
      2 * M + (List.range M).countP (fun q => decide (P q)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.countP_append, ih]
    by_cases hP : P M <;> simp [hP] <;> ring

private theorem countP_range_getD {α : Type*} (E : List α) (d : α) (p : α → Bool) :
    (List.range E.length).countP (fun q => p (E.getD q d)) = E.countP p := by
  induction E with
  | nil => simp
  | cons x E ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map,
      List.countP_cons]
    simp only [List.getD_cons_zero]
    rw [← ih]
    have : ((fun q => p ((x :: E).getD q d)) ∘ Nat.succ) = fun q => p (E.getD q d) := by
      funext q; simp
    rw [this]

private theorem length_wE (n k : ℕ) (E : List (ℕ × ℕ)) : (wE n k E).length = 3 * E.length := by
  unfold wE
  rw [List.length_flatMap]
  simp only [wBlock, List.length_cons, List.length_nil]
  induction E.length with
  | zero => simp
  | succ M ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp; ring

/-- Splitting the range `[0, g * n)` into `n` blocks of `g`. -/
private theorem countP_range_mul (p : ℕ → Bool) (base g n : ℕ) :
    (List.range (g * n)).countP (fun u => p (base + u)) =
      ((List.range n).map fun i => (List.range g).countP fun u => p (base + g * i + u)).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, List.range_add, List.countP_append, ih, List.range_succ, List.map_append,
      List.sum_append, List.countP_map]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    congr 2
    funext u; simp [Nat.add_assoc]

private theorem trues_split (a : ℕ → Bool) (n k m : ℕ) :
    trues a (cSz n k m) = ones a 0 (aSz n m) + ones a (aSz n m) (bSz n k m) +
      ((List.range n).map fun i => ones a (xv n k m i 0) (gs n m)).sum := by
  rw [trues, cSz_eq, List.range_add, List.range_add, List.countP_append, List.countP_append,
    List.countP_map, List.countP_map]
  have h := countP_range_mul a (aSz n m + bSz n k m) (gs n m) n
  simp only [ones, xv, Nat.zero_add, Nat.add_zero]
  rw [show ((fun u => a u) : ℕ → Bool) = a from rfl]
  simp only [Function.comp_def]
  rw [← h]

end

section

open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance MaxCutFeasible)
open MetaMathlibExt.Complexity.NPComplete.DensestKSubgraph
  (DensestKSubgraphInstance DensestKSubgraphFeasible)

private theorem sum_map_le {l : List ℕ} {f g : ℕ → ℕ} (h : ∀ i ∈ l, f i ≤ g i) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h x (by simp)
    have := ih fun i hi => h i (by simp [hi])
    omega

private theorem sum_map_add_le {l : List ℕ} {f g : ℕ → ℕ} {M i₀ : ℕ} (hi₀ : i₀ ∈ l)
    (h : ∀ i ∈ l, f i ≤ g i) (h₀ : f i₀ + M ≤ g i₀) : (l.map f).sum + M ≤ (l.map g).sum := by
  induction l with
  | nil => simp at hi₀
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x (by simp)
    by_cases hx₀ : i₀ = x
    · subst hx₀
      have := sum_map_le (l := l) (f := f) (g := g) fun i hi => h i (by simp [hi])
      omega
    · have := ih (by simpa [hx₀] using hi₀) fun i hi => h i (by simp [hi])
      omega

private theorem sum_ite_const (n g : ℕ) (p : ℕ → Bool) :
    ((List.range n).map fun i => if p i then g else 0).sum = g * (List.range n).countP p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.countP_append, ih]
    cases h : p n <;> simp [h]; ring

private theorem card_filter_range (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.range n).filter p).card = (List.range n).countP (fun i => decide (p i)) := by
  rw [List.countP_eq_length_filter]
  rfl

private theorem mul_sub_le_sq (H t : ℕ) : t * (2 * H - t) ≤ H * H := by
  rcases le_or_gt t (2 * H) with h | h
  · zify [h]; nlinarith [sq_nonneg ((t : ℤ) - H)]
  · rw [Nat.sub_eq_zero_of_le h.le]; simp

private theorem cutCount_targetE (a : ℕ → Bool) (n k : ℕ) (E : List (ℕ × ℕ)) :
    cutCount a (targetE n k E) = cutCount a (cliqueE (cSz n k E.length)) +
      cutCount a (forceE n k E.length) + cutCount a (wE n k E) := by
  rw [targetE, cutCount, List.countP_append, List.countP_append]; rfl

private theorem cutCount_forceE (a : ℕ → Bool) (n k m : ℕ) :
    cutCount a (forceE n k m) =
      cutCount a (forceGroup (cSz n k m) (mSz n k m) (legs n) 0 0 (aSz n m)) +
      cutCount a (forceGroup (cSz n k m) (mSz n k m) (legs n) 1 (aSz n m) (bSz n k m)) +
      ((List.range n).map fun i => cutCount a
        (forceGroup (cSz n k m) (mSz n k m) (legs n) (i + 2) (xv n k m i 0) (gs n m))).sum := by
  unfold forceE
  rw [cutCount, List.countP_append, List.countP_append]
  congr 1
  exact countP_flatMap_range_eq_sum n fun _ _ => rfl

/-- Every group of clique vertices has one colour. -/
private def Mono (a : ℕ → Bool) (n k m : ℕ) : Prop :=
  (∀ u < aSz n m, a (0 + u) = a 0) ∧ (∀ u < bSz n k m, a (aSz n m + u) = a (aSz n m)) ∧
    ∀ i < n, ∀ u < gs n m, a (xv n k m i 0 + u) = a (xv n k m i 0)

private theorem forceE_le (a : ℕ → Bool) (n k m : ℕ) :
    cutCount a (forceE n k m) ≤ mSz n k m * cSz n k m := by
  rw [cutCount_forceE]
  have h1 := forceGroup_le a (cSz n k m) (mSz n k m) (legs n) 0 0 (aSz n m)
  have h2 := forceGroup_le a (cSz n k m) (mSz n k m) (legs n) 1 (aSz n m) (bSz n k m)
  have h3 := sum_map_le (l := List.range n)
    (g := fun _ => mSz n k m * gs n m) fun i _ =>
      forceGroup_le a (cSz n k m) (mSz n k m) (legs n) (i + 2) (xv n k m i 0) (gs n m)
  simp only [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul] at h3
  have : mSz n k m * cSz n k m =
      mSz n k m * aSz n m + mSz n k m * bSz n k m + n * (mSz n k m * gs n m) := by
    rw [cSz_eq]; ring
  omega

private theorem forceE_split (a : ℕ → Bool) (n k m : ℕ) (h : ¬ Mono a n k m) :
    cutCount a (forceE n k m) + mSz n k m ≤ mSz n k m * cSz n k m := by
  rw [cutCount_forceE]
  have h1 := forceGroup_le a (cSz n k m) (mSz n k m) (legs n) 0 0 (aSz n m)
  have h2 := forceGroup_le a (cSz n k m) (mSz n k m) (legs n) 1 (aSz n m) (bSz n k m)
  have h3 := sum_map_le (l := List.range n)
    (g := fun _ => mSz n k m * gs n m) fun i _ =>
      forceGroup_le a (cSz n k m) (mSz n k m) (legs n) (i + 2) (xv n k m i 0) (gs n m)
  simp only [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul] at h3
  have hring : mSz n k m * cSz n k m =
      mSz n k m * aSz n m + mSz n k m * bSz n k m + n * (mSz n k m * gs n m) := by
    rw [cSz_eq]; ring
  simp only [Mono, not_and_or, not_forall] at h
  rcases h with ⟨u, hu, hne⟩ | ⟨u, hu, hne⟩ | ⟨i, hi, u, hu, hne⟩
  · have := forceGroup_split a (cSz n k m) (mSz n k m) (legs n) 0 0 (aSz n m) hu hne
    omega
  · have := forceGroup_split a (cSz n k m) (mSz n k m) (legs n) 1 (aSz n m) (bSz n k m) hu hne
    omega
  · have h4 := sum_map_add_le (l := List.range n) (i₀ := i) (M := mSz n k m)
      (g := fun _ => mSz n k m * gs n m) (List.mem_range.mpr hi)
      (fun i _ => forceGroup_le a (cSz n k m) (mSz n k m) (legs n) (i + 2) (xv n k m i 0)
        (gs n m))
      (forceGroup_split a (cSz n k m) (mSz n k m) (legs n) (i + 2) (xv n k m i 0) (gs n m) hu hne)
    simp only [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul] at h4
    omega

private theorem m_lt_mSz (n k m : ℕ) : m + 1 ≤ mSz n k m := by
  unfold mSz cSz half aSz; nlinarith

private theorem m_lt_gs (n m : ℕ) : m + 1 ≤ gs n m := by unfold gs; omega

private theorem n_lt_gs (n m : ℕ) : n < gs n m := by unfold gs; omega

private theorem xv_add (n k m i j : ℕ) : xv n k m i j = xv n k m i 0 + j := by unfold xv; ring

end

section

open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance MaxCutFeasible)
open MetaMathlibExt.Complexity.NPComplete.DensestKSubgraph
  (DensestKSubgraphInstance DensestKSubgraphFeasible)

private theorem far_false (C H u eS l m : ℕ) (hC : C = 2 * H) (hu : u ≤ C)
    (hfar : m + 1 ≤ u - H ∨ m + 1 ≤ H - u) (h : H * H + l ≤ u * (C - u) + eS)
    (he : eS ≤ m) : False := by
  subst hC
  have hsq : ((m : ℤ) + 1) * (m + 1) ≤ ((u : ℤ) - H) * (u - H) := by
    rcases hfar with h1 | h1
    · have : (m : ℤ) + 1 ≤ u - H := by omega
      nlinarith
    · have : (m : ℤ) + 1 ≤ H - u := by omega
      nlinarith
  zify [hu] at h
  nlinarith

private theorem dks_witness (n k l : ℕ) (E : List (ℕ × ℕ)) (S : Finset ℕ) (hS : ∀ v ∈ S, v < n)
    (hk : S.card = k) (hl : l ≤ E.countP (fun e => decide (e.1 ∈ S ∧ e.2 ∈ S))) :
    DensestKSubgraphFeasible (n, E, k, l) :=
  ⟨S, hS, hk, E.filter fun e => decide (e.1 ∈ S ∧ e.2 ∈ S), List.filter_sublist,
    by rwa [← List.countP_eq_length_filter],
    fun e he => by simpa using (List.mem_filter.mp he).2⟩

private theorem getD_mem {α : Type*} {E : List α} {q : ℕ} (d : α) (hq : q < E.length) :
    E.getD q d ∈ E := by
  rw [List.getD_eq_getElem _ _ hq]; exact List.getElem_mem _

private theorem dks_of_cut (n k : ℕ) (E : List (ℕ × ℕ)) (l : ℕ) (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    (a : ℕ → Bool) (h : targetK n k E.length l ≤ cutCount a (targetE n k E)) :
    DensestKSubgraphFeasible (n, E, k, l) := by
  rw [cutCount_targetE] at h
  set m := E.length with hm
  have hcl : cutCount a (cliqueE (cSz n k m)) ≤ half n k m * half n k m := by
    rw [cutCount_cliqueE]; exact mul_sub_le_sq _ _
  have hW : cutCount a (wE n k E) ≤ 3 * m := by
    have := List.countP_le_length (p := cuts a) (l := wE n k E)
    rw [length_wE] at this; exact this
  have hM := m_lt_mSz n k m
  have hf := forceE_le a n k m
  unfold targetK at h
  by_cases hmono : Mono a n k m
  swap
  · exfalso
    have := forceE_split a n k m hmono
    omega
  obtain ⟨hA, hB, hS⟩ := hmono
  set S := (Finset.range n).filter (fun i => a (xv n k m i 0) = a 0) with hSdef
  have hSn : ∀ v ∈ S, v < n := fun v hv => Finset.mem_range.mp (Finset.mem_filter.mp hv).1
  -- The W part.
  have hW2 : cutCount a (wE n k E) ≤ 2 * m + E.countP (fun e => decide (e.1 ∈ S ∧ e.2 ∈ S)) := by
    have e1 := sum_two_add m (fun q => (E.getD q (0, 0)).1 ∈ S ∧ (E.getD q (0, 0)).2 ∈ S)
    have e2 : (List.range m).countP (fun q => decide ((E.getD q (0, 0)).1 ∈ S ∧
        (E.getD q (0, 0)).2 ∈ S)) = E.countP (fun e => decide (e.1 ∈ S ∧ e.2 ∈ S)) := by
      rw [hm]; exact countP_range_getD E (0, 0) (fun e => decide (e.1 ∈ S ∧ e.2 ∈ S))
    have e3 : ((List.range m).map fun q => 2 + (if a q = a (xv n k m (E.getD q (0, 0)).1
        (E.getD q (0, 0)).2) ∧ a q = a (xv n k m (E.getD q (0, 0)).2 (E.getD q (0, 0)).1)
        then 1 else 0)).sum = ((List.range m).map fun q => 2 + (if (E.getD q (0, 0)).1 ∈ S ∧
        (E.getD q (0, 0)).2 ∈ S then 1 else 0)).sum := by
      congr 1
      apply List.map_congr_left
      intro q hq
      have hq' := List.mem_range.mp hq
      obtain ⟨h1, h2⟩ := hE _ (getD_mem (0, 0) hq')
      have hqA : a q = a 0 := by
        have := hA q (by unfold aSz; omega); simpa using this
      have hg := n_lt_gs n m
      have hx1 : a (xv n k m (E.getD q (0, 0)).1 (E.getD q (0, 0)).2) =
          a (xv n k m (E.getD q (0, 0)).1 0) := by
        rw [xv_add]; exact hS _ h1 _ (by omega)
      have hx2 : a (xv n k m (E.getD q (0, 0)).2 (E.getD q (0, 0)).1) =
          a (xv n k m (E.getD q (0, 0)).2 0) := by
        rw [xv_add]; exact hS _ h2 _ (by omega)
      have hiff : (a q = a (xv n k m (E.getD q (0, 0)).1 (E.getD q (0, 0)).2) ∧
          a q = a (xv n k m (E.getD q (0, 0)).2 (E.getD q (0, 0)).1)) ↔
          ((E.getD q (0, 0)).1 ∈ S ∧ (E.getD q (0, 0)).2 ∈ S) := by
        rw [hqA, hx1, hx2, hSdef]
        simp only [Finset.mem_filter, Finset.mem_range, h1, h2, true_and]
        constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₁.symm, h₂.symm⟩
      rw [if_congr hiff rfl rfl]
    have e4 : cutCount a (wE n k E) ≤ ((List.range m).map fun q => 2 + (if a q =
        a (xv n k m (E.getD q (0, 0)).1 (E.getD q (0, 0)).2) ∧
        a q = a (xv n k m (E.getD q (0, 0)).2 (E.getD q (0, 0)).1) then 1 else 0)).sum := by
      unfold wE cutCount
      rw [← hm]
      exact countP_flatMap_range_le_sum m fun q _ => wBlock_le a n k m q (E.getD q (0, 0))
    rw [e3, e1, e2] at e4
    exact e4
  have heS : E.countP (fun e => decide (e.1 ∈ S ∧ e.2 ∈ S)) ≤ m := List.countP_le_length
  -- The clique part.
  have ht : trues a (cSz n k m) = (if a 0 then aSz n m else 0) +
      (if a (aSz n m) then bSz n k m else 0) +
      gs n m * (List.range n).countP (fun i => a (xv n k m i 0)) := by
    rw [trues_split, ones_of_mono a 0 _ hA, ones_of_mono a _ _ hB, ← sum_ite_const]
    congr 1
    congr 1
    apply List.map_congr_left
    intro i hi
    exact ones_of_mono a _ _ (hS i (List.mem_range.mp hi))
  have hcard : S.card = (List.range n).countP (fun i => decide (a (xv n k m i 0) = a 0)) := by
    rw [hSdef, card_filter_range]
  have hsplit := List.length_eq_countP_add_countP (fun i => a (xv n k m i 0)) (l := List.range n)
  simp only [List.length_range] at hsplit
  have hcC := cSz_eq n k m
  have hcl2 : cutCount a (cliqueE (cSz n k m)) = trues a (cSz n k m) *
      (cSz n k m - trues a (cSz n k m)) := cutCount_cliqueE a _
  have hgm := m_lt_gs n m
  have hHalf : cSz n k m = 2 * half n k m := rfl
  have hHdef : half n k m = aSz n m + gs n m * k := rfl
  have hbdef : bSz n k m = gs n m + m + 2 * (gs n m * k) := by
    change gs n m + m + 2 * gs n m * k = _; ring
  set T := (List.range n).countP (fun i => a (xv n k m i 0)) with hT
  have hTn : T ≤ n := by omega
  have hgT : gs n m * T ≤ gs n m * n := Nat.mul_le_mul_left _ hTn
  have hmain : half n k m * half n k m + l ≤
      trues a (cSz n k m) * (cSz n k m - trues a (cSz n k m)) +
        E.countP (fun e => decide (e.1 ∈ S ∧ e.2 ∈ S)) := by omega
  cases hA0 : a 0 <;> cases hB0 : a (aSz n m)
  · -- both groups false: the complement side holds `A`, `B` and the true groups
    rw [hA0, hB0] at ht
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at ht
    rw [ht] at hmain
    have hsym : gs n m * T * (cSz n k m - gs n m * T) =
        (cSz n k m - gs n m * T) * (cSz n k m - (cSz n k m - gs n m * T)) := by
      rw [Nat.sub_sub_self (by omega)]; ring
    rw [hsym] at hmain
    exfalso
    refine far_false _ _ _ _ _ _ hHalf (by omega) (Or.inl ?_) hmain heS
    have hk : gs n m * k ≤ gs n m * k := le_rfl
    have : gs n m * T + gs n m * (n - T) = gs n m * n := by rw [← Nat.mul_add]; congr 1; omega
    omega
  · -- `A` false, `B` true
    rw [hA0, hB0] at ht
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at ht
    rw [ht] at hmain
    have hsym : (bSz n k m + gs n m * T) * (cSz n k m - (bSz n k m + gs n m * T)) =
        (cSz n k m - (bSz n k m + gs n m * T)) *
          (cSz n k m - (cSz n k m - (bSz n k m + gs n m * T))) := by
      rw [Nat.sub_sub_self (by omega)]; ring
    rw [hsym] at hmain
    have hs : S.card = n - T := by
      rw [hcard, hA0]
      have : (List.range n).countP (fun i => decide (a (xv n k m i 0) = false)) =
          (List.range n).countP (fun i => decide ¬a (xv n k m i 0) = true) := by
        congr 1
      omega
    have hcomp : cSz n k m - (bSz n k m + gs n m * T) = aSz n m + gs n m * (n - T) := by
      have : gs n m * T + gs n m * (n - T) = gs n m * n := by
        rw [← Nat.mul_add]; congr 1; omega
      omega
    rw [hcomp] at hmain
    by_cases hnk : n - T = k
    · refine dks_witness n k l E S hSn (hs.trans hnk) ?_
      rw [hnk] at hmain
      have : cSz n k m - (aSz n m + gs n m * k) = half n k m := by rw [hHalf, hHdef]; omega
      rw [this, ← hHdef] at hmain
      omega
    · exfalso
      refine far_false _ _ _ _ _ _ hHalf ?_ ?_ hmain heS
      · have : gs n m * (n - T) ≤ gs n m * n := Nat.mul_le_mul_left _ (by omega)
        omega
      · rcases Nat.lt_or_gt_of_ne hnk with hlt | hlt
        · right
          have : gs n m * (n - T) + gs n m ≤ gs n m * k := by
            rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
          omega
        · left
          have : gs n m * k + gs n m ≤ gs n m * (n - T) := by
            rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
          omega
  · -- `A` true, `B` false
    rw [hA0, hB0] at ht
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at ht
    rw [ht] at hmain
    have hs : S.card = T := by
      rw [hcard, hA0, hT]
      congr 1
    by_cases hTk : T = k
    · refine dks_witness n k l E S hSn (hs.trans hTk) ?_
      rw [hTk] at hmain
      have : cSz n k m - (aSz n m + gs n m * k) = half n k m := by rw [hHalf, hHdef]; omega
      rw [this, ← hHdef] at hmain
      omega
    · exfalso
      refine far_false _ _ _ _ _ _ hHalf (by omega) ?_ hmain heS
      rcases Nat.lt_or_gt_of_ne hTk with hlt | hlt
      · right
        have : gs n m * T + gs n m ≤ gs n m * k := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
        omega
      · left
        have : gs n m * k + gs n m ≤ gs n m * T := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
        omega
  · -- both true
    rw [hA0, hB0] at ht
    simp only [↓reduceIte] at ht
    rw [ht] at hmain
    exfalso
    refine far_false _ _ _ _ _ _ hHalf (by omega) (Or.inl ?_) hmain heS
    omega

end

section

open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance MaxCutFeasible)
open MetaMathlibExt.Complexity.NPComplete.DensestKSubgraph
  (DensestKSubgraphInstance DensestKSubgraphFeasible)

/-- The colouring of a cut built from a set `S` of `k` vertices. -/
private def colorOf (n k : ℕ) (E : List (ℕ × ℕ)) (S : Finset ℕ) (v : ℕ) : Bool :=
  if v < aSz n E.length then true
  else if v < aSz n E.length + bSz n k E.length then false
  else if v < cSz n k E.length then
    decide ((v - aSz n E.length - bSz n k E.length) / gs n E.length ∈ S)
  else if v < cSz n k E.length + mSz n k E.length * legs n then
    (if (v - cSz n k E.length) % legs n = 0 then false
      else if (v - cSz n k E.length) % legs n = 1 then true
      else decide ((v - cSz n k E.length) % legs n - 2 ∉ S))
  else decide ((E.getD (v - cSz n k E.length - mSz n k E.length * legs n) (0, 0)).1 ∉ S ∧
    (E.getD (v - cSz n k E.length - mSz n k E.length * legs n) (0, 0)).2 ∉ S)

section colorOf

variable (n k : ℕ) (E : List (ℕ × ℕ)) (S : Finset ℕ)

private theorem colorOf_a {v : ℕ} (hv : v < aSz n E.length) : colorOf n k E S v = true := by
  unfold colorOf; simp [hv]

private theorem colorOf_b {u : ℕ} (hu : u < bSz n k E.length) :
    colorOf n k E S (aSz n E.length + u) = false := by
  unfold colorOf
  simp [show ¬aSz n E.length + u < aSz n E.length by omega, hu]

private theorem colorOf_x {i j : ℕ} (hi : i < n) (hj : j < gs n E.length) :
    colorOf n k E S (xv n k E.length i j) = decide (i ∈ S) := by
  have hC := cSz_eq n k E.length
  have hlt : gs n E.length * i + j < gs n E.length * n := by
    have : gs n E.length * (i + 1) ≤ gs n E.length * n := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_succ] at this; omega
  have hdiv : (gs n E.length * i + j) / gs n E.length = i := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  unfold colorOf xv
  simp only [show ¬aSz n E.length + bSz n k E.length + gs n E.length * i + j < aSz n E.length
      by omega, show ¬aSz n E.length + bSz n k E.length + gs n E.length * i + j <
        aSz n E.length + bSz n k E.length by omega,
    show aSz n E.length + bSz n k E.length + gs n E.length * i + j < cSz n k E.length by omega,
    ↓reduceIte]
  rw [show aSz n E.length + bSz n k E.length + gs n E.length * i + j - aSz n E.length -
    bSz n k E.length = gs n E.length * i + j by omega, hdiv]

private theorem colorOf_f {t γ : ℕ} (ht : t < mSz n k E.length) (hγ : γ < legs n) :
    colorOf n k E S (cSz n k E.length + t * legs n + γ) =
      (if γ = 0 then false else if γ = 1 then true else decide (γ - 2 ∉ S)) := by
  have hC := cSz_eq n k E.length
  have hlt : t * legs n + γ < mSz n k E.length * legs n := by
    have : (t + 1) * legs n ≤ mSz n k E.length * legs n := Nat.mul_le_mul_right _ ht
    rw [Nat.succ_mul] at this; omega
  have hmod : (t * legs n + γ) % legs n = γ := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hγ]
  unfold colorOf
  simp only [show ¬cSz n k E.length + t * legs n + γ < aSz n E.length by omega,
    show ¬cSz n k E.length + t * legs n + γ < aSz n E.length + bSz n k E.length by omega,
    show ¬cSz n k E.length + t * legs n + γ < cSz n k E.length by omega,
    show cSz n k E.length + t * legs n + γ < cSz n k E.length + mSz n k E.length * legs n
      by omega, ↓reduceIte]
  rw [show cSz n k E.length + t * legs n + γ - cSz n k E.length = t * legs n + γ by omega, hmod]

private theorem colorOf_w {q : ℕ} :
    colorOf n k E S (wv n k E.length q) =
      decide ((E.getD q (0, 0)).1 ∉ S ∧ (E.getD q (0, 0)).2 ∉ S) := by
  have hC := cSz_eq n k E.length
  unfold colorOf wv
  simp only [show ¬cSz n k E.length + mSz n k E.length * legs n + q < aSz n E.length by omega,
    show ¬cSz n k E.length + mSz n k E.length * legs n + q < aSz n E.length + bSz n k E.length
      by omega,
    show ¬cSz n k E.length + mSz n k E.length * legs n + q < cSz n k E.length by omega,
    show ¬cSz n k E.length + mSz n k E.length * legs n + q <
      cSz n k E.length + mSz n k E.length * legs n by omega, ↓reduceIte]
  rw [show cSz n k E.length + mSz n k E.length * legs n + q - cSz n k E.length -
    mSz n k E.length * legs n = q by omega]

end colorOf

private theorem cut_of_dks (n k : ℕ) (E : List (ℕ × ℕ)) (l : ℕ) (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    (hd : DensestKSubgraphFeasible (n, E, k, l)) :
    ∃ a : ℕ → Bool, targetK n k E.length l ≤ cutCount a (targetE n k E) := by
  obtain ⟨S, hSn, hSk, E', hsub, hlen, hE'⟩ := hd
  dsimp only at hSn hSk hlen
  refine ⟨colorOf n k E S, ?_⟩
  set a := colorOf n k E S with ha
  rw [cutCount_targetE]
  have hg := n_lt_gs n E.length
  have hgm := m_lt_gs n E.length
  have hC := cSz_eq n k E.length
  -- The clique part.
  have ht : trues a (cSz n k E.length) = half n k E.length := by
    rw [trues_split]
    have h1 : ones a 0 (aSz n E.length) = aSz n E.length := by
      rw [ones_of_mono a 0 _ (fun u hu => by
        rw [ha, colorOf_a _ _ _ _ (by omega), colorOf_a _ _ _ _ (by unfold aSz; omega)])]
      rw [ha, colorOf_a _ _ _ _ (by unfold aSz; omega)]; rfl
    have h2 : ones a (aSz n E.length) (bSz n k E.length) = 0 := by
      unfold ones
      rw [List.countP_eq_zero]
      intro u hu
      rw [ha, colorOf_b _ _ _ _ (List.mem_range.mp hu)]; simp
    have h3 : ((List.range n).map fun i => ones a (xv n k E.length i 0) (gs n E.length)) =
        (List.range n).map fun i => if decide (i ∈ S) then gs n E.length else 0 := by
      apply List.map_congr_left
      intro i hi
      have hi' := List.mem_range.mp hi
      rw [ones_of_mono a _ _ (fun u hu => by
        rw [← xv_add, ha, colorOf_x _ _ _ _ hi' hu, colorOf_x _ _ _ _ hi' (by omega)])]
      rw [ha, colorOf_x _ _ _ _ hi' (by omega)]
    rw [h1, h2, h3, sum_ite_const, ← card_filter_range]
    have : (Finset.range n).filter (fun i => i ∈ S) = S := by
      ext v; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨hSn v h, h⟩⟩
    rw [this, hSk]; rfl
  have hcl : cutCount a (cliqueE (cSz n k E.length)) = half n k E.length * half n k E.length := by
    rw [cutCount_cliqueE, ht, show cSz n k E.length = 2 * half n k E.length from rfl]
    congr 1; omega
  -- The forcing part.
  have hf : cutCount a (forceE n k E.length) = mSz n k E.length * cSz n k E.length := by
    rw [cutCount_forceE]
    have f1 := forceGroup_eq a (cSz n k E.length) (mSz n k E.length) (legs n) 0 0
      (aSz n E.length) true
      (fun u hu => by rw [ha, colorOf_a _ _ _ _ (by omega)])
      (fun t ht => by rw [ha, colorOf_f _ _ _ _ ht (by unfold legs; omega)]; rfl)
    have f2 := forceGroup_eq a (cSz n k E.length) (mSz n k E.length) (legs n) 1
      (aSz n E.length) (bSz n k E.length) false
      (fun u hu => by rw [ha, colorOf_b _ _ _ _ hu])
      (fun t ht => by rw [ha, colorOf_f _ _ _ _ ht (by unfold legs; omega)]; rfl)
    have f3 : ((List.range n).map fun i => cutCount a
        (forceGroup (cSz n k E.length) (mSz n k E.length)
        (legs n) (i + 2) (xv n k E.length i 0) (gs n E.length))) =
        (List.range n).map fun _ => mSz n k E.length * gs n E.length := by
      apply List.map_congr_left
      intro i hi
      have hi' := List.mem_range.mp hi
      exact forceGroup_eq a _ _ _ _ _ _ (decide (i ∈ S))
        (fun u hu => by rw [← xv_add, ha, colorOf_x _ _ _ _ hi' hu])
        (fun t ht => by
          rw [ha, colorOf_f _ _ _ _ ht (by unfold legs; omega)]
          simp)
    rw [f1, f2, f3]
    simp only [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
    rw [hC]; ring
  -- The `W` part.
  have hw : cutCount a (wE n k E) =
      2 * E.length + E.countP (fun e => decide (e.1 ∈ S ∧ e.2 ∈ S)) := by
    unfold wE cutCount
    rw [countP_flatMap_range_eq_sum E.length (g := fun q => 2 + (if (E.getD q (0, 0)).1 ∈ S ∧
      (E.getD q (0, 0)).2 ∈ S then 1 else 0)) ?_]
    · rw [sum_two_add]
      congr 1
      exact countP_range_getD E (0, 0) (fun e => decide (e.1 ∈ S ∧ e.2 ∈ S))
    · intro q hq
      obtain ⟨h1, h2⟩ := hE _ (getD_mem (0, 0) (by omega))
      have e := wBlock_eq a n k E.length q (E.getD q (0, 0))
        (by rw [ha, colorOf_a _ _ _ _ (by unfold aSz; omega)])
        (by
          rw [ha, colorOf_w, colorOf_x _ _ _ _ h1 (by omega), colorOf_x _ _ _ _ h2 (by omega)]
          simp)
      unfold cutCount at e
      rw [e, ha, colorOf_x _ _ _ _ h1 (by omega), colorOf_x _ _ _ _ h2 (by omega)]
      simp
  have hcount : E'.length ≤ E.countP (fun e => decide (e.1 ∈ S ∧ e.2 ∈ S)) := by
    have : E'.countP (fun e => decide (e.1 ∈ S ∧ e.2 ∈ S)) = E'.length :=
      List.countP_eq_length.mpr fun e he => by simpa using hE' e he
    rw [← this]; exact hsub.countP_le
  unfold targetK
  rw [hcl, hf, hw]
  omega

end

section

open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance MaxCutFeasible)
open MetaMathlibExt.Complexity.NPComplete.DensestKSubgraph
  (DensestKSubgraphInstance DensestKSubgraphFeasible)

/-- The group (leg) of a clique vertex: `0` for `A`, `1` for `B`, `i + 2` for group `i`. -/
private def grp (n k m u : ℕ) : ℕ :=
  if u < aSz n m then 0 else if u < aSz n m + bSz n k m then 1
  else (u - aSz n m - bSz n k m) / gs n m + 2

/-- `u` is one of the three clique neighbours of the vertex of edge number `q`. -/
private def Nbr (n k : ℕ) (E : List (ℕ × ℕ)) (q u : ℕ) : Prop :=
  u = q ∨ u = xv n k E.length (E.getD q (0, 0)).1 (E.getD q (0, 0)).2 ∨
    u = xv n k E.length (E.getD q (0, 0)).2 (E.getD q (0, 0)).1

/-- The edges of the target, described directly. -/
private def EdgeP (n k : ℕ) (E : List (ℕ × ℕ)) (u v : ℕ) : Prop :=
  (u < v ∧ v < cSz n k E.length) ∨
    (u < cSz n k E.length ∧ ∃ t < mSz n k E.length, ∃ γ < legs n,
      v = cSz n k E.length + t * legs n + γ ∧ grp n k E.length u = γ) ∨
    (∃ q < E.length, v = wv n k E.length q ∧ Nbr n k E q u)

private theorem mem_cliqueE (C u v : ℕ) : (u, v) ∈ cliqueE C ↔ u < v ∧ v < C := by
  simp only [cliqueE, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨w, hw, x, hx, rfl, rfl⟩; exact ⟨hx, hw⟩
  · rintro ⟨h1, h2⟩; exact ⟨v, h2, u, h1, rfl, rfl⟩

private theorem mem_forceGroup (C M L γ lo sz u v : ℕ) :
    (u, v) ∈ forceGroup C M L γ lo sz ↔
      ∃ t < M, v = C + t * L + γ ∧ lo ≤ u ∧ u < lo + sz := by
  simp only [forceGroup, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨t, ht, x, hx, rfl, rfl⟩; exact ⟨t, ht, rfl, by omega, by omega⟩
  · rintro ⟨t, ht, rfl, h1, h2⟩; exact ⟨t, ht, u - lo, by omega, by omega, rfl⟩

private theorem grp_eq_iff (n k m u : ℕ) (hu : u < cSz n k m) (γ : ℕ) :
    grp n k m u = γ ↔
      (γ = 0 ∧ u < aSz n m) ∨ (γ = 1 ∧ aSz n m ≤ u ∧ u < aSz n m + bSz n k m) ∨
        (∃ i < n, γ = i + 2 ∧ xv n k m i 0 ≤ u ∧ u < xv n k m i 0 + gs n m) := by
  have hC := cSz_eq n k m
  have hg : 0 < gs n m := by unfold gs; omega
  by_cases h1 : u < aSz n m
  · have hgrp : grp n k m u = 0 := by unfold grp; simp [h1]
    rw [hgrp]
    constructor
    · intro h; exact Or.inl ⟨h.symm, h1⟩
    · rintro (⟨h, _⟩ | ⟨_, h, _⟩ | ⟨i, _, _, h, _⟩)
      · exact h.symm
      · omega
      · unfold xv at h; omega
  by_cases h2 : u < aSz n m + bSz n k m
  · have hgrp : grp n k m u = 1 := by unfold grp; simp [h1, h2]
    rw [hgrp]
    constructor
    · intro h; exact Or.inr (Or.inl ⟨h.symm, by omega, h2⟩)
    · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨i, _, _, h, _⟩)
      · omega
      · exact h.symm
      · unfold xv at h; omega
  have hgrp : grp n k m u = (u - aSz n m - bSz n k m) / gs n m + 2 := by
    unfold grp; simp [h1, h2]
  rw [hgrp]
  set r := u - aSz n m - bSz n k m with hr
  have hrn : r < gs n m * n := by omega
  have hdiv : r / gs n m < n := by
    rw [Nat.div_lt_iff_lt_mul hg]; rw [Nat.mul_comm]; exact hrn
  have hlo : gs n m * (r / gs n m) ≤ r := Nat.mul_div_le r (gs n m)
  have hhi : r < gs n m * (r / gs n m) + gs n m := by
    have := Nat.lt_mul_div_succ r hg
    rw [Nat.mul_succ] at this; omega
  constructor
  · intro h
    refine Or.inr (Or.inr ⟨r / gs n m, hdiv, h.symm, ?_, ?_⟩) <;> unfold xv <;> omega
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨i, hi, rfl, h3, h4⟩)
    · omega
    · omega
    · unfold xv at h3 h4
      have : r / gs n m = i := by
        apply Nat.div_eq_of_lt_le
        · rw [Nat.mul_comm]; omega
        · rw [Nat.succ_mul, Nat.mul_comm]; omega
      omega

private theorem mem_forceE (n k m u v : ℕ) :
    (u, v) ∈ forceE n k m ↔ u < cSz n k m ∧ ∃ t < mSz n k m, ∃ γ < legs n,
      v = cSz n k m + t * legs n + γ ∧ grp n k m u = γ := by
  have hC := cSz_eq n k m
  unfold forceE
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, mem_forceGroup]
  constructor
  · rintro ((⟨t, ht, rfl, _, h⟩ | ⟨t, ht, rfl, h0, h⟩) | ⟨i, hi, t, ht, rfl, h0, h⟩)
    · refine ⟨by omega, t, ht, 0, by unfold legs; omega, rfl, ?_⟩
      exact (grp_eq_iff n k m u (by omega) 0).mpr (Or.inl ⟨rfl, by omega⟩)
    · refine ⟨by omega, t, ht, 1, by unfold legs; omega, rfl, ?_⟩
      exact (grp_eq_iff n k m u (by omega) 1).mpr (Or.inr (Or.inl ⟨rfl, h0, h⟩))
    · have hx : xv n k m i 0 + gs n m ≤ cSz n k m := by
        have : gs n m * (i + 1) ≤ gs n m * n := Nat.mul_le_mul_left _ hi
        unfold xv; rw [Nat.mul_succ] at this; omega
      refine ⟨by omega, t, ht, i + 2, by unfold legs; omega, rfl, ?_⟩
      exact (grp_eq_iff n k m u (by omega) _).mpr (Or.inr (Or.inr ⟨i, hi, rfl, h0, h⟩))
  · rintro ⟨hu, t, ht, γ, _, rfl, hγ⟩
    rcases (grp_eq_iff n k m u hu γ).mp hγ with ⟨rfl, h⟩ | ⟨rfl, h0, h⟩ | ⟨i, hi, rfl, h0, h⟩
    · exact Or.inl (Or.inl ⟨t, ht, rfl, by omega, by omega⟩)
    · exact Or.inl (Or.inr ⟨t, ht, rfl, h0, h⟩)
    · exact Or.inr ⟨i, hi, t, ht, rfl, h0, h⟩

private theorem mem_wE (n k : ℕ) (E : List (ℕ × ℕ)) (u v : ℕ) :
    (u, v) ∈ wE n k E ↔ ∃ q < E.length, v = wv n k E.length q ∧ Nbr n k E q u := by
  unfold wE wBlock Nbr
  simp only [List.mem_flatMap, List.mem_range, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
    or_false]
  constructor
  · rintro ⟨q, hq, (⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩)⟩
    · exact ⟨q, hq, rfl, Or.inl h⟩
    · exact ⟨q, hq, rfl, Or.inr (Or.inl h)⟩
    · exact ⟨q, hq, rfl, Or.inr (Or.inr h)⟩
  · rintro ⟨q, hq, rfl, (h | h | h)⟩
    · exact ⟨q, hq, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨q, hq, Or.inr (Or.inl ⟨h, rfl⟩)⟩
    · exact ⟨q, hq, Or.inr (Or.inr ⟨h, rfl⟩)⟩

private theorem mem_targetE (n k : ℕ) (E : List (ℕ × ℕ)) (u v : ℕ) :
    (u, v) ∈ targetE n k E ↔ EdgeP n k E u v := by
  unfold targetE EdgeP
  rw [List.mem_append, List.mem_append, mem_cliqueE, mem_forceE, mem_wE, or_assoc]

end

section

open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance MaxCutFeasible)
open MetaMathlibExt.Complexity.NPComplete.DensestKSubgraph
  (DensestKSubgraphInstance DensestKSubgraphFeasible)

private theorem nodup_flatMap_range {β : Type*} {f : ℕ → List β} (n : ℕ) (h1 : ∀ i < n, (f i).Nodup)
    (h2 : ∀ i j, i < j → j < n → ∀ x ∈ f i, x ∉ f j) : ((List.range n).flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun i hi => h1 i (List.mem_range.mp hi), ?_⟩
  refine (List.pairwise_lt_range (n := n)).imp_of_mem ?_
  intro a b _ hb hab x hxa hxb
  exact h2 a b hab (List.mem_range.mp hb) x hxa hxb

private theorem leg_inj {C L t t' γ γ' : ℕ} (hγ : γ < L) (hγ' : γ' < L)
    (h : C + t * L + γ = C + t' * L + γ') : t = t' ∧ γ = γ' := by
  have hL : 0 < L := by omega
  have h1 : (t * L + γ) % L = (t' * L + γ') % L := by congr 1; omega
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hγ, Nat.add_comm,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hγ'] at h1
  subst h1
  refine ⟨?_, rfl⟩
  have : t * L = t' * L := by omega
  exact Nat.eq_of_mul_eq_mul_right hL this

private theorem nodup_cliqueE (C : ℕ) : (cliqueE C).Nodup := by
  unfold cliqueE
  apply nodup_flatMap_range
  · intro v _
    exact (List.nodup_range).map fun a b h => by simpa using h
  · intro i j hij _ x hx hx'
    simp only [List.mem_map, List.mem_range] at hx hx'
    obtain ⟨u, _, rfl⟩ := hx
    obtain ⟨u', _, h⟩ := hx'
    simp only [Prod.mk.injEq] at h
    omega

private theorem nodup_forceGroup (C M L γ lo sz : ℕ) (hγ : γ < L) :
    (forceGroup C M L γ lo sz).Nodup := by
  unfold forceGroup
  apply nodup_flatMap_range
  · intro t _
    exact (List.nodup_range).map fun a b h => by simp only [Prod.mk.injEq] at h; omega
  · intro i j hij _ x hx hx'
    simp only [List.mem_map, List.mem_range] at hx hx'
    obtain ⟨u, _, rfl⟩ := hx
    obtain ⟨u', _, h⟩ := hx'
    simp only [Prod.mk.injEq] at h
    have := (leg_inj hγ hγ h.2).1
    omega

private theorem snd_of_mem_forceGroup {C M L γ lo sz : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ forceGroup C M L γ lo sz) : ∃ t < M, x.2 = C + t * L + γ := by
  obtain ⟨u, v⟩ := x
  obtain ⟨t, ht, h, -⟩ := (mem_forceGroup C M L γ lo sz u v).mp hx
  exact ⟨t, ht, h⟩

private theorem forceGroup_disjoint {C M L γ γ' lo lo' sz sz' : ℕ} (hγ : γ < L) (hγ' : γ' < L)
    (hne : γ ≠ γ') (x : ℕ × ℕ) (hx : x ∈ forceGroup C M L γ lo sz) :
    x ∉ forceGroup C M L γ' lo' sz' := by
  intro hx'
  obtain ⟨t, _, h⟩ := snd_of_mem_forceGroup hx
  obtain ⟨t', _, h'⟩ := snd_of_mem_forceGroup hx'
  exact hne (leg_inj hγ hγ' (h.symm.trans h')).2

private theorem nodup_forceE (n k m : ℕ) : (forceE n k m).Nodup := by
  have hL : ∀ i < n, i + 2 < legs n := fun i hi => by unfold legs; omega
  have h0 : 0 < legs n := by unfold legs; omega
  have h1 : 1 < legs n := by unfold legs; omega
  unfold forceE
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨nodup_forceGroup _ _ _ _ _ _ h0, nodup_forceGroup _ _ _ _ _ _ h1, ?_⟩, ?_, ?_⟩
  · intro x hx y hy hxy
    subst hxy
    exact forceGroup_disjoint h0 h1 (by omega) x hx hy
  · apply nodup_flatMap_range
    · intro i hi; exact nodup_forceGroup _ _ _ _ _ _ (hL i hi)
    · intro i j hij hj x hx
      exact forceGroup_disjoint (hL i (by omega)) (hL j hj) (by omega) x hx
  · intro x hx y hy hxy
    subst hxy
    obtain ⟨i, hi, hy⟩ := List.mem_flatMap.mp hy
    have hi' := List.mem_range.mp hi
    rcases List.mem_append.mp hx with hx | hx
    · exact forceGroup_disjoint h0 (hL i hi') (by omega) x hx hy
    · exact forceGroup_disjoint h1 (hL i hi') (by omega) x hx hy

private theorem xv_lt (n k m i j : ℕ) (hi : i < n) (hj : j < gs n m) :
    xv n k m i j < cSz n k m := by
  have hC := cSz_eq n k m
  have : gs n m * (i + 1) ≤ gs n m * n := Nat.mul_le_mul_left _ hi
  unfold xv; rw [Nat.mul_succ] at this; omega

private theorem xv_ge (n k m i j : ℕ) : aSz n m + bSz n k m ≤ xv n k m i j := by unfold xv; omega

private theorem xv_inj {n k m i j i' j' : ℕ} (hj : j < gs n m) (hj' : j' < gs n m)
    (h : xv n k m i j = xv n k m i' j') : i = i' ∧ j = j' := by
  unfold xv at h
  have hg : 0 < gs n m := by omega
  have h1 : (j + gs n m * i) / gs n m = (j' + gs n m * i') / gs n m := by congr 1; omega
  rw [Nat.add_mul_div_left _ _ hg, Nat.add_mul_div_left _ _ hg, Nat.div_eq_of_lt hj,
    Nat.div_eq_of_lt hj'] at h1
  simp only [Nat.zero_add] at h1
  subst h1
  exact ⟨rfl, by omega⟩

private theorem nbr_lt (n k : ℕ) (E : List (ℕ × ℕ)) (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) {q u : ℕ}
    (hq : q < E.length) (h : Nbr n k E q u) : u < cSz n k E.length := by
  have hC := cSz_eq n k E.length
  obtain ⟨h1, h2⟩ := hE _ (getD_mem (0, 0) hq)
  have hg := n_lt_gs n E.length
  rcases h with rfl | rfl | rfl
  · unfold aSz at hC; omega
  · exact xv_lt _ _ _ _ _ h1 (by omega)
  · exact xv_lt _ _ _ _ _ h2 (by omega)

private theorem nodup_wE (n k : ℕ) (E : List (ℕ × ℕ))
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (wE n k E).Nodup := by
  unfold wE
  apply nodup_flatMap_range
  · intro q hq
    obtain ⟨h1, h2, h12⟩ := hE _ (getD_mem (0, 0) hq)
    have hg := n_lt_gs n E.length
    have ha := xv_ge n k E.length (E.getD q (0, 0)).1 (E.getD q (0, 0)).2
    have hb := xv_ge n k E.length (E.getD q (0, 0)).2 (E.getD q (0, 0)).1
    have hqa : q < aSz n E.length := by unfold aSz; omega
    have hne : xv n k E.length (E.getD q (0, 0)).1 (E.getD q (0, 0)).2 ≠
        xv n k E.length (E.getD q (0, 0)).2 (E.getD q (0, 0)).1 := by
      intro h; exact h12 (xv_inj (by omega) (by omega) h).1
    unfold wBlock
    simp only [List.nodup_cons, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, and_true, not_false_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro h; omega
    · intro h; omega
    · intro h; exact hne h
  · intro i j hij _ x hx hx'
    unfold wBlock at hx hx'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
    have h1 : x.2 = wv n k E.length i := by rcases hx with rfl | rfl | rfl <;> rfl
    have h2 : x.2 = wv n k E.length j := by rcases hx' with rfl | rfl | rfl <;> rfl
    unfold wv at h1 h2; omega

private theorem edgeP_lt (n k : ℕ) (E : List (ℕ × ℕ)) (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) {u v : ℕ}
    (h : EdgeP n k E u v) : u < v ∧ v < targetN n k E.length ∧ u < cSz n k E.length ∧
      (v < cSz n k E.length → u < v) := by
  have hlt : ∀ t < mSz n k E.length, ∀ γ < legs n,
      t * legs n + γ < mSz n k E.length * legs n := fun t ht γ hγ => by
    have : (t + 1) * legs n ≤ mSz n k E.length * legs n := Nat.mul_le_mul_right _ ht
    rw [Nat.succ_mul] at this; omega
  unfold targetN
  rcases h with ⟨h1, h2⟩ | ⟨hu, t, ht, γ, hγ, rfl, -⟩ | ⟨q, hq, rfl, hn⟩
  · exact ⟨h1, by omega, by omega, fun _ => h1⟩
  · have := hlt t ht γ hγ
    exact ⟨by omega, by omega, hu, fun h => by omega⟩
  · have := nbr_lt n k E hE hq hn
    unfold wv
    exact ⟨by omega, by omega, this, fun h => by omega⟩

private theorem target_maxCutWF (n k : ℕ) (E : List (ℕ × ℕ)) (l : ℕ)
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    MaxCut.WellFormed (target (n, E, k, l)) := by
  have hE' : ∀ e ∈ E, e.1 < n ∧ e.2 < n := fun e he => ⟨(hE e he).1, (hE e he).2.1⟩
  have hlt : ∀ e ∈ targetE n k E, e.1 < e.2 ∧ e.2 < targetN n k E.length := by
    rintro ⟨u, v⟩ he
    have := edgeP_lt n k E hE' ((mem_targetE n k E u v).mp he)
    exact ⟨this.1, this.2.1⟩
  refine ⟨?_, fun e he => ?_⟩
  · change (targetE n k E).Nodup
    unfold targetE
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨nodup_cliqueE _, nodup_forceE _ _ _, ?_⟩, nodup_wE n k E hE, ?_⟩
    · rintro ⟨u, v⟩ hx y hy rfl
      rw [mem_cliqueE] at hx
      rw [mem_forceE] at hy
      obtain ⟨_, t, _, γ, _, rfl, _⟩ := hy
      omega
    · rintro ⟨u, v⟩ hx y hy rfl
      rw [mem_wE] at hy
      obtain ⟨q, _, rfl, _⟩ := hy
      rcases List.mem_append.mp hx with hx | hx
      · rw [mem_cliqueE] at hx; unfold wv at hx; omega
      · rw [mem_forceE] at hx
        obtain ⟨_, t, ht, γ, hγ, h, _⟩ := hx
        have : (t + 1) * legs n ≤ mSz n k E.length * legs n := Nat.mul_le_mul_right _ ht
        rw [Nat.succ_mul] at this; unfold wv at h; omega
  · change e ∈ targetE n k E at he
    obtain ⟨h1, h2⟩ := hlt e he
    refine ⟨by change e.1 < targetN n k E.length; omega, h2, by omega, fun hr => ?_⟩
    have := (hlt _ hr).1
    simp only at this
    omega

end

section

open SimpleGraph

/-- The graph on `Fin N` joining each vertex `b ≠ 0` to `par b`. -/
private def parentGraph (N : ℕ) (par : ℕ → ℕ) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel fun a b => 0 < b.val ∧ a.val = par b.val

/-- The same graph with only the edges of vertices below `j`. -/
private def partialGraph (N : ℕ) (par : ℕ → ℕ) (j : ℕ) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel fun a b => 0 < b.val ∧ b.val < j ∧ a.val = par b.val

private theorem eq_of_reachable_of_isolated {V : Type*} {G : SimpleGraph V} {x y : V}
    (hy : ∀ w, ¬G.Adj w y) (h : G.Reachable x y) : x = y := by
  obtain ⟨p⟩ := h.symm
  cases p with
  | nil => rfl
  | cons ha _ => exact absurd ha.symm (hy _)

section

variable {N : ℕ} {par : ℕ → ℕ}

private theorem parentGraph_adj (a b : Fin N) : (parentGraph N par).Adj a b ↔
    a ≠ b ∧ ((0 < b.val ∧ a.val = par b.val) ∨ (0 < a.val ∧ b.val = par a.val)) :=
  SimpleGraph.fromRel_adj _ _ _

private theorem partialGraph_acyclic (hpar : ∀ v, 0 < v → par v < v) :
    ∀ j, (partialGraph N par j).IsAcyclic := by
  intro j
  induction j with
  | zero =>
    have : partialGraph N par 0 = ⊥ := by
      ext a b; simp [partialGraph]
    rw [this]; exact isAcyclic_bot
  | succ j ih =>
    by_cases hj : 0 < j ∧ j < N
    · obtain ⟨hj0, hjN⟩ := hj
      have hpj : par j < N := (hpar j hj0).trans hjN
      have heq : partialGraph N par (j + 1) =
          partialGraph N par j ⊔ edge ⟨par j, hpj⟩ ⟨j, hjN⟩ := by
        ext a b
        simp only [partialGraph, sup_adj, fromRel_adj, edge_adj, ne_eq, Fin.ext_iff]
        constructor
        · rintro ⟨hab, h | h⟩
          · by_cases hb : b.val = j
            · right; exact ⟨Or.inl ⟨by rw [← hb]; exact h.2.2, hb⟩, hab⟩
            · left; exact ⟨hab, Or.inl ⟨h.1, by omega, h.2.2⟩⟩
          · by_cases ha : a.val = j
            · right; exact ⟨Or.inr ⟨ha, by rw [← ha]; exact h.2.2⟩, hab⟩
            · left; exact ⟨hab, Or.inr ⟨h.1, by omega, h.2.2⟩⟩
        · rintro (⟨hab, h | h⟩ | ⟨h | h, hab⟩)
          · exact ⟨hab, Or.inl ⟨h.1, by omega, h.2.2⟩⟩
          · exact ⟨hab, Or.inr ⟨h.1, by omega, h.2.2⟩⟩
          · exact ⟨hab, Or.inl ⟨by omega, by omega, by rw [h.2]; exact h.1⟩⟩
          · exact ⟨hab, Or.inr ⟨by omega, by omega, by rw [h.1]; exact h.2⟩⟩
      have hiso : ∀ w, ¬(partialGraph N par j).Adj w ⟨j, hjN⟩ := by
        intro w hw
        simp only [partialGraph, fromRel_adj] at hw
        rcases hw.2 with h | h
        · exact absurd h.2.1 (lt_irrefl _)
        · have := hpar w.val h.1; omega
      have hnr : ¬(partialGraph N par j).Reachable ⟨par j, hpj⟩ ⟨j, hjN⟩ := by
        intro h
        have := congrArg Fin.val (eq_of_reachable_of_isolated hiso h)
        have := hpar j hj0
        simp at *; omega
      rw [heq]
      exact ih.sup_edge_of_not_reachable hnr
    · have : partialGraph N par (j + 1) = partialGraph N par j := by
        ext a b
        simp only [partialGraph, fromRel_adj]
        constructor
        · rintro ⟨hab, h | h⟩
          · exact ⟨hab, Or.inl ⟨h.1, by have := b.isLt; omega, h.2.2⟩⟩
          · exact ⟨hab, Or.inr ⟨h.1, by have := a.isLt; omega, h.2.2⟩⟩
        · rintro ⟨hab, h | h⟩
          · exact ⟨hab, Or.inl ⟨h.1, by omega, h.2.2⟩⟩
          · exact ⟨hab, Or.inr ⟨h.1, by omega, h.2.2⟩⟩
      rw [this]; exact ih

private theorem parentGraph_isTree (hN : 0 < N) (hpar : ∀ v, 0 < v → par v < v) :
    (parentGraph N par).IsTree := by
  have hacyc : (parentGraph N par).IsAcyclic := by
    have : parentGraph N par = partialGraph N par N := by
      ext a b
      simp only [parentGraph, partialGraph, fromRel_adj]
      constructor
      · rintro ⟨hab, h | h⟩
        · exact ⟨hab, Or.inl ⟨h.1, b.isLt, h.2⟩⟩
        · exact ⟨hab, Or.inr ⟨h.1, a.isLt, h.2⟩⟩
      · rintro ⟨hab, h | h⟩
        · exact ⟨hab, Or.inl ⟨h.1, h.2.2⟩⟩
        · exact ⟨hab, Or.inr ⟨h.1, h.2.2⟩⟩
    rw [this]; exact partialGraph_acyclic hpar N
  have hreach : ∀ v : ℕ, ∀ hv : v < N, (parentGraph N par).Reachable ⟨0, hN⟩ ⟨v, hv⟩ := by
    intro v
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro hv
      by_cases h0 : v = 0
      · subst h0; rfl
      · have hp := hpar v (by omega)
        have hadj : (parentGraph N par).Adj ⟨par v, hp.trans hv⟩ ⟨v, hv⟩ := by
          rw [parentGraph_adj]
          refine ⟨by simp only [ne_eq, Fin.mk.injEq]; omega, Or.inl ⟨by simp only; omega, rfl⟩⟩
        exact (ih (par v) hp (hp.trans hv)).trans hadj.reachable
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact ⟨⟨fun u v => (hreach u.val u.isLt).symm.trans (hreach v.val v.isLt)⟩, hacyc⟩

end

end

section

open SimpleGraph

variable {N : ℕ} {par : ℕ → ℕ}

private theorem parentGraph_adj_par (hpar : ∀ v, 0 < v → par v < v) {v : ℕ} (hv : v < N)
    (h : 0 < v) :
    (parentGraph N par).Adj ⟨v, hv⟩ ⟨par v, (hpar v h).trans hv⟩ := by
  rw [parentGraph_adj]
  have := hpar v h
  exact ⟨by simp only [ne_eq, Fin.mk.injEq]; omega, Or.inr ⟨h, rfl⟩⟩

/-- The walk from `v` to the root `0`, following parents. -/
private def toRoot (hpar : ∀ v, 0 < v → par v < v) (v : ℕ) (hv : v < N) :
    (parentGraph N par).Walk ⟨v, hv⟩ ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le v) hv⟩ :=
  if h : v = 0 then Walk.nil.copy (Fin.ext h.symm) rfl
  else Walk.cons (parentGraph_adj_par hpar hv (Nat.pos_of_ne_zero h))
    (toRoot hpar (par v) ((hpar v (Nat.pos_of_ne_zero h)).trans hv))
termination_by v
decreasing_by exact hpar v (Nat.pos_of_ne_zero h)

private theorem toRoot_support_zero (hpar : ∀ v, 0 < v → par v < v) (hv : 0 < N) :
    (toRoot hpar 0 hv).support = [⟨0, hv⟩] := by
  rw [toRoot]; simp

private theorem toRoot_support_pos (hpar : ∀ v, 0 < v → par v < v) {v : ℕ} (hv : v < N)
    (h : 0 < v) :
    (toRoot hpar v hv).support =
      ⟨v, hv⟩ :: (toRoot hpar (par v) ((hpar v h).trans hv)).support := by
  rw [toRoot]; simp [Nat.pos_iff_ne_zero.mp h]

private theorem toRoot_support_le (hpar : ∀ v, 0 < v → par v < v) (v : ℕ) (hv : v < N) :
    ∀ x ∈ (toRoot hpar v hv).support, x.val ≤ v := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    by_cases h : v = 0
    · subst h; rw [toRoot_support_zero]; simp
    · rw [toRoot_support_pos hpar hv (Nat.pos_of_ne_zero h)]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_rfl
      · have hp := hpar v (Nat.pos_of_ne_zero h)
        exact (ih _ hp _ x hx).trans hp.le

private theorem toRoot_isPath (hpar : ∀ v, 0 < v → par v < v) (v : ℕ) (hv : v < N) :
    (toRoot hpar v hv).IsPath := by
  rw [Walk.isPath_def]
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    by_cases h : v = 0
    · subst h; rw [toRoot_support_zero]; simp
    · have hp := hpar v (Nat.pos_of_ne_zero h)
      rw [toRoot_support_pos hpar hv (Nat.pos_of_ne_zero h), List.nodup_cons]
      refine ⟨fun hx => ?_, ih _ hp _⟩
      have := toRoot_support_le hpar _ _ _ hx
      simp only at this; omega

end

section

open SimpleGraph

/-- The parent of a vertex of the spider: one step down a leg, or the hub `0`. -/
private def spar (M L v : ℕ) : ℕ := if L < v ∧ v < 1 + M * L then v - L else 0

private theorem spar_lt (M L : ℕ) (hL : 0 < L) : ∀ v, 0 < v → spar M L v < v := by
  intro v hv; unfold spar; split <;> omega

/-- Tree vertices `1 + d * L + γ` (`d < M`, `γ < L`) form leg `γ`; `1 + M * L + q` are leaves. -/
private abbrev treeN (M L m : ℕ) : ℕ := 1 + M * L + m

private theorem leg_lt {M L d γ : ℕ} (hd : d < M) (hγ : γ < L) : d * L + γ < M * L := by
  have : (d + 1) * L ≤ M * L := Nat.mul_le_mul_right _ hd
  rw [Nat.succ_mul] at this; omega

private theorem mem_leg (M L m γ : ℕ) (hL : 0 < L) (hγ : γ < L) :
    ∀ d < M, ∀ w (hw : w < treeN M L m), w = 1 + d * L + γ → ∀ x : Fin (treeN M L m),
      x ∈ (toRoot (spar_lt M L hL) w hw).support ↔
        x.val = 0 ∨ ∃ d' ≤ d, x.val = 1 + d' * L + γ := by
  intro d
  induction d with
  | zero =>
    intro _ w hw hwd x
    have hs : spar M L w = 0 := by
      unfold spar; simp only [show ¬(L < w ∧ w < 1 + M * L) by omega, ↓reduceIte]
    rw [toRoot_support_pos (spar_lt M L hL) hw (by omega)]
    have h0 : ∀ (hp : spar M L w < treeN M L m),
        (toRoot (spar_lt M L hL) (spar M L w) hp).support = [⟨0, by omega⟩] := by
      intro hp
      have : ∀ z (hz : z < treeN M L m), z = 0 →
          (toRoot (spar_lt M L hL) z hz).support = [⟨0, by omega⟩] := by
        intro z hz hz0; subst hz0; exact toRoot_support_zero _ _
      exact this _ hp hs
    rw [h0]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
    constructor
    · rintro (h | h)
      · right; exact ⟨0, le_rfl, by omega⟩
      · left; exact h
    · rintro (h | ⟨d', hd', h⟩)
      · right; exact h
      · left; have : d' = 0 := by omega
        subst this; omega
  | succ d ih =>
    intro hd w hw hwd x
    have hlt : d * L + L + γ < M * L := by
      have := leg_lt hd hγ; rw [Nat.succ_mul] at this; omega
    have hwd' : w = 1 + d * L + L + γ := by rw [hwd, Nat.succ_mul]; omega
    have hc1 : L < w := by omega
    have hc2 : w < 1 + M * L := by omega
    have hs : spar M L w = 1 + d * L + γ := by
      unfold spar; simp only [hc1, hc2, and_self, ↓reduceIte]; omega
    rw [toRoot_support_pos (spar_lt M L hL) hw (by omega), List.mem_cons,
      ih (by omega) _ _ hs x, Fin.ext_iff]
    simp only
    constructor
    · rintro (h | h | ⟨d', hd', h⟩)
      · right; exact ⟨d + 1, le_rfl, by omega⟩
      · left; exact h
      · right; exact ⟨d', by omega, h⟩
    · rintro (h | ⟨d', hd', h⟩)
      · right; left; exact h
      · by_cases hdd : d' = d + 1
        · left; subst hdd; omega
        · right; right; exact ⟨d', by omega, h⟩

private theorem leaf_support (M L m q : ℕ) (hL : 0 < L) (hw : 1 + M * L + q < treeN M L m) :
    (toRoot (spar_lt M L hL) (1 + M * L + q) hw).support =
      [⟨1 + M * L + q, hw⟩, ⟨0, by omega⟩] := by
  have hs : spar M L (1 + M * L + q) = 0 := by
    unfold spar; simp only [show ¬(L < 1 + M * L + q ∧ 1 + M * L + q < 1 + M * L) by omega,
      ↓reduceIte]
  rw [toRoot_support_pos (spar_lt M L hL) hw (by omega)]
  congr 1
  have : ∀ z (hz : z < treeN M L m), z = 0 →
      (toRoot (spar_lt M L hL) z hz).support = [⟨0, by omega⟩] := by
    intro z hz hz0; subst hz0; exact toRoot_support_zero _ _
  exact this _ _ hs

end

section

open SimpleGraph

private theorem legs_pos (n : ℕ) : 0 < legs n := by unfold legs; omega

private theorem mSz_pos (n k m : ℕ) : 0 < mSz n k m := by unfold mSz; omega

private theorem grp_lt (n k m u : ℕ) (hu : u < cSz n k m) : grp n k m u < legs n := by
  rcases (grp_eq_iff n k m u hu _).mp rfl with ⟨h, _⟩ | ⟨h, _⟩ | ⟨i, hi, h, _⟩ <;>
    unfold legs <;> omega

/-- The tree vertices on the path of vertex `v` of the target graph. -/
private def InPath (n k : ℕ) (E : List (ℕ × ℕ)) (v x : ℕ) : Prop :=
  if v < cSz n k E.length then
    x = 0 ∨ (∃ d < mSz n k E.length, x = 1 + d * legs n + grp n k E.length v) ∨
      (∃ q < E.length, x = 1 + mSz n k E.length * legs n + q ∧ Nbr n k E q v)
  else x = v - cSz n k E.length + 1

open Classical in
/-- The path of vertex `v` of the target graph, as a set of tree vertices. -/
private noncomputable def pathSet (n k : ℕ) (E : List (ℕ × ℕ)) (v : ℕ) :
    Finset (Fin (treeN (mSz n k E.length) (legs n) E.length)) :=
  Finset.univ.filter fun x => InPath n k E v x.val

private theorem nbr_unique (n k : ℕ) (E : List (ℕ × ℕ)) (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    (hnd : E.Nodup) (hrev : ∀ e ∈ E, (e.2, e.1) ∉ E) {q q' u : ℕ} (hq : q < E.length)
    (hq' : q' < E.length) (h : Nbr n k E q u) (h' : Nbr n k E q' u) : q = q' := by
  have hg := n_lt_gs n E.length
  have hqa : q < aSz n E.length := by unfold aSz; omega
  have hqa' : q' < aSz n E.length := by unfold aSz; omega
  have he := getD_mem (0, 0) hq
  have he' := getD_mem (0, 0) hq'
  obtain ⟨h1, h2⟩ := hE _ he
  obtain ⟨h1', h2'⟩ := hE _ he'
  have hget : E.getD q (0, 0) = E.getD q' (0, 0) → q = q' := by
    intro heq
    rw [List.getD_eq_getElem _ _ hq, List.getD_eq_getElem _ _ hq'] at heq
    exact (List.Nodup.getElem_inj_iff hnd).mp heq
  have hx := fun i j => xv_ge n k E.length i j
  rcases h with rfl | rfl | rfl <;> rcases h' with h' | h' | h'
  · exact h'
  · have := hx (E.getD q' (0, 0)).1 (E.getD q' (0, 0)).2; omega
  · have := hx (E.getD q' (0, 0)).2 (E.getD q' (0, 0)).1; omega
  · have := hx (E.getD q (0, 0)).1 (E.getD q (0, 0)).2; omega
  · obtain ⟨a, b⟩ := xv_inj (by omega) (by omega) h'
    exact hget (Prod.ext a b)
  · obtain ⟨a, b⟩ := xv_inj (by omega) (by omega) h'
    exact absurd (show ((E.getD q' (0, 0)).2, (E.getD q' (0, 0)).1) ∈ E by
      rw [← a, ← b]; exact he) (hrev _ he')
  · have := hx (E.getD q (0, 0)).2 (E.getD q (0, 0)).1; omega
  · obtain ⟨a, b⟩ := xv_inj (by omega) (by omega) h'
    exact absurd (show ((E.getD q' (0, 0)).2, (E.getD q' (0, 0)).1) ∈ E by
      rw [← a, ← b]; exact he) (hrev _ he')
  · obtain ⟨a, b⟩ := xv_inj (by omega) (by omega) h'
    exact hget (Prod.ext b a)

end

section

open SimpleGraph

private theorem mem_pathSet (n k : ℕ) (E : List (ℕ × ℕ)) (v : ℕ)
    (x : Fin (treeN (mSz n k E.length) (legs n) E.length)) :
    x ∈ pathSet n k E v ↔ InPath n k E v x.val := by
  simp [pathSet]

private theorem path_exists (n k : ℕ) (E : List (ℕ × ℕ)) (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    (hnd : E.Nodup) (hrev : ∀ e ∈ E, (e.2, e.1) ∉ E) (v : ℕ)
    (hv : v < targetN n k E.length) :
    ∃ (a b : Fin (treeN (mSz n k E.length) (legs n) E.length))
      (p : (parentGraph (treeN (mSz n k E.length) (legs n) E.length)
        (spar (mSz n k E.length) (legs n))).Walk a b),
      p.IsPath ∧ p.support.toFinset = pathSet n k E v := by
  have hL : 0 < legs n := legs_pos n
  have hM0 : 0 < mSz n k E.length := mSz_pos n k E.length
  by_cases hvC : v < cSz n k E.length
  · have hγ : grp n k E.length v < legs n := grp_lt n k E.length v hvC
    have htop : 1 + (mSz n k E.length - 1) * legs n + grp n k E.length v <
        treeN (mSz n k E.length) (legs n) E.length := by
      have := leg_lt (show mSz n k E.length - 1 < mSz n k E.length by omega) hγ
      unfold treeN; omega
    have hmemtop := mem_leg (mSz n k E.length) (legs n) E.length _ hL hγ
      (mSz n k E.length - 1) (by omega) _ htop rfl
    have hletop := toRoot_support_le (spar_lt (mSz n k E.length) (legs n) hL) _ htop
    by_cases harm : ∃ q < E.length, Nbr n k E q v
    · obtain ⟨q, hq, hn⟩ := harm
      have hleaf : 1 + mSz n k E.length * legs n + q <
          treeN (mSz n k E.length) (legs n) E.length := by unfold treeN; omega
      have hsupp : ((toRoot (spar_lt (mSz n k E.length) (legs n) hL) _ htop).append
          (toRoot (spar_lt (mSz n k E.length) (legs n) hL) _ hleaf).reverse).support =
          (toRoot (spar_lt (mSz n k E.length) (legs n) hL) _ htop).support ++ [⟨_, hleaf⟩] := by
        rw [Walk.support_append, Walk.support_reverse, leaf_support _ _ _ q hL hleaf]
        simp
      have hlt := leg_lt (show mSz n k E.length - 1 < mSz n k E.length by omega) hγ
      refine ⟨_, _, (toRoot (spar_lt (mSz n k E.length) (legs n) hL) _ htop).append
        (toRoot (spar_lt (mSz n k E.length) (legs n) hL) _ hleaf).reverse, ?_, ?_⟩
      · rw [Walk.isPath_def, hsupp, List.nodup_append]
        refine ⟨(toRoot_isPath _ _ _).support_nodup, List.nodup_singleton _, ?_⟩
        intro x hx y hy hxy
        subst hxy
        have h1 := hletop x hx
        simp only [List.mem_singleton] at hy
        rw [hy] at h1
        simp only at h1
        omega
      · ext x
        rw [List.mem_toFinset, hsupp, List.mem_append, hmemtop, mem_pathSet]
        simp only [InPath, hvC, ↓reduceIte, List.mem_singleton, Fin.ext_iff]
        constructor
        · rintro ((h | ⟨d, hd, h⟩) | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨d, by omega, h⟩)
          · exact Or.inr (Or.inr ⟨q, hq, h, hn⟩)
        · rintro (h | ⟨d, hd, h⟩ | ⟨q', hq', h, hn'⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr ⟨d, by omega, h⟩)
          · have := nbr_unique n k E hE hnd hrev hq hq' hn hn'
            subst this
            exact Or.inr h
    · refine ⟨_, _, toRoot (spar_lt (mSz n k E.length) (legs n) hL) _ htop, toRoot_isPath _ _ _, ?_⟩
      ext x
      rw [List.mem_toFinset, hmemtop, mem_pathSet]
      simp only [InPath, hvC, ↓reduceIte]
      constructor
      · rintro (h | ⟨d, hd, h⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨d, by omega, h⟩)
      · rintro (h | ⟨d, hd, h⟩ | ⟨q', hq', h, hn'⟩)
        · exact Or.inl h
        · exact Or.inr ⟨d, by omega, h⟩
        · exact absurd ⟨q', hq', hn'⟩ harm
  · have hx0 : v - cSz n k E.length + 1 < treeN (mSz n k E.length) (legs n) E.length := by
      unfold targetN at hv; unfold treeN; omega
    refine ⟨⟨_, hx0⟩, ⟨_, hx0⟩, Walk.nil, Walk.IsPath.nil, ?_⟩
    ext x
    rw [mem_pathSet]
    simp only [Walk.support_nil, List.mem_toFinset, List.mem_singleton, InPath, hvC,
      ↓reduceIte, Fin.ext_iff]

private theorem inPath_clique_other (n k : ℕ) (E : List (ℕ × ℕ)) {u v : ℕ}
    (hu : u < cSz n k E.length) (hvC : cSz n k E.length ≤ v) :
    InPath n k E u (v - cSz n k E.length + 1) ↔ EdgeP n k E u v := by
  simp only [InPath, hu, ↓reduceIte]
  unfold EdgeP wv
  constructor
  · rintro (h | ⟨d, hd, h⟩ | ⟨q, hq, h, hn⟩)
    · omega
    · exact Or.inr (Or.inl ⟨hu, d, hd, _, grp_lt n k _ u hu, by omega, rfl⟩)
    · exact Or.inr (Or.inr ⟨q, hq, by omega, hn⟩)
  · rintro (⟨_, h⟩ | ⟨_, t, ht, γ, _, h, hg⟩ | ⟨q, hq, h, hn⟩)
    · omega
    · subst hg; exact Or.inr (Or.inl ⟨t, ht, by omega⟩)
    · exact Or.inr (Or.inr ⟨q, hq, by omega, hn⟩)

private theorem inter_iff (n k : ℕ) (E : List (ℕ × ℕ)) (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    {u v : ℕ} (hu : u < targetN n k E.length) (hv : v < targetN n k E.length) (huv : u ≠ v) :
    (∃ x < treeN (mSz n k E.length) (legs n) E.length, InPath n k E u x ∧ InPath n k E v x) ↔
      EdgeP n k E u v ∨ EdgeP n k E v u := by
  have hno : ∀ a b, cSz n k E.length ≤ a → ¬EdgeP n k E a b := fun a b ha h =>
    absurd (edgeP_lt n k E hE h).2.2.1 (by omega)
  have hlt : ∀ w, w < targetN n k E.length → cSz n k E.length ≤ w →
      w - cSz n k E.length + 1 < treeN (mSz n k E.length) (legs n) E.length := by
    intro w hw _; unfold targetN at hw; unfold treeN; omega
  by_cases huC : u < cSz n k E.length <;> by_cases hvC : v < cSz n k E.length
  · constructor
    · intro _
      rcases Nat.lt_or_gt_of_ne huv with h | h
      · exact Or.inl (Or.inl ⟨h, hvC⟩)
      · exact Or.inr (Or.inl ⟨h, huC⟩)
    · intro _
      refine ⟨0, by unfold treeN; omega, ?_, ?_⟩ <;> simp [InPath, huC, hvC]
  · have hv' : cSz n k E.length ≤ v := by omega
    rw [← inPath_clique_other n k E huC hv']
    constructor
    · rintro ⟨x, -, h1, h2⟩
      simp only [InPath, hvC, ↓reduceIte] at h2
      subst h2; exact Or.inl h1
    · rintro (h | h)
      · exact ⟨_, hlt v hv hv', h, by simp [InPath, hvC]⟩
      · exact absurd h (hno v u hv')
  · have hu' : cSz n k E.length ≤ u := by omega
    rw [or_comm, ← inPath_clique_other n k E hvC hu']
    constructor
    · rintro ⟨x, -, h1, h2⟩
      simp only [InPath, huC, ↓reduceIte] at h1
      subst h1; exact Or.inl h2
    · rintro (h | h)
      · exact ⟨_, hlt u hu hu', by simp [InPath, huC], h⟩
      · exact absurd h (hno u v hu')
  · constructor
    · rintro ⟨x, -, h1, h2⟩
      simp only [InPath, huC, hvC, ↓reduceIte] at h1 h2
      omega
    · rintro (h | h)
      · exact absurd h (hno u v (by omega))
      · exact absurd h (hno v u (by omega))

private theorem target_upg (n k : ℕ) (E : List (ℕ × ℕ)) (hnd : E.Nodup)
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) :
    DominatingSetUndirectedPathGraphs.IsUndirectedPathGraph
      (Cslib.Complexity.Karp.edgeGraph (targetN n k E.length) (targetE n k E)) := by
  have hE' : ∀ e ∈ E, e.1 < n ∧ e.2 < n := fun e he => ⟨(hE e he).1, (hE e he).2.1⟩
  have hrev : ∀ e ∈ E, (e.2, e.1) ∉ E := fun e he => (hE e he).2.2.2
  refine ⟨treeN (mSz n k E.length) (legs n) E.length,
    parentGraph _ (spar (mSz n k E.length) (legs n)),
    parentGraph_isTree (by unfold treeN; omega) (spar_lt _ _ (legs_pos n)),
    fun v => pathSet n k E v.val, fun v => path_exists n k E hE' hnd hrev v.val v.isLt, ?_⟩
  intro u v huv
  have huv' : u.val ≠ v.val := fun h => huv (Fin.ext h)
  rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, mem_targetE, mem_targetE,
    ← inter_iff n k E hE' u.isLt v.isLt huv']
  simp only [ne_eq, huv, not_false_eq_true, true_and, Finset.Nonempty, Finset.mem_inter,
    mem_pathSet]
  constructor
  · rintro ⟨x, hx, h1, h2⟩; exact ⟨⟨x, hx⟩, h1, h2⟩
  · rintro ⟨x, h1, h2⟩; exact ⟨x.val, x.isLt, h1, h2⟩

end

section

open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance MaxCutFeasible)
open MetaMathlibExt.Complexity.NPComplete.DensestKSubgraph
  (DensestKSubgraphInstance DensestKSubgraphFeasible)

private theorem target_wellFormed (n k : ℕ) (E : List (ℕ × ℕ)) (l : ℕ)
    (hi : DensestKSubgraph.WellFormed (n, E, k, l)) : WellFormed (target (n, E, k, l)) := by
  obtain ⟨hnd, hE⟩ := hi
  refine ⟨target_maxCutWF n k E l fun e he => ⟨(hE e he).1, (hE e he).2.1, (hE e he).2.2.1⟩,
    target_upg n k E hnd hE, ?_⟩
  change 0 < targetK n k E.length l
  have h1 := mSz_pos n k E.length
  have h2 : 0 < cSz n k E.length := by unfold cSz half aSz gs; omega
  have := Nat.mul_pos h1 h2
  unfold targetK; omega

private theorem feasible_target_iff (n k : ℕ) (E : List (ℕ × ℕ)) (l : ℕ)
    (hi : DensestKSubgraph.WellFormed (n, E, k, l)) :
    MaxCutFeasible (target (n, E, k, l)) ↔ DensestKSubgraphFeasible (n, E, k, l) := by
  have hE' : ∀ e ∈ E, e.1 < n ∧ e.2 < n := fun e he => ⟨(hi.2 e he).1, (hi.2 e he).2.1⟩
  have hw := (target_wellFormed n k E l hi).1
  rw [feasible_iff _ fun e he => ⟨(hw.2 e he).1, (hw.2 e he).2.1⟩]
  constructor
  · rintro ⟨a, ha⟩; exact dks_of_cut n k E l hE' a ha
  · intro h; exact cut_of_dks n k E l hE' h

end

section

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.Karp

/-- One step of a scan over `1^k 0 1^n 0 b`: the state records which zeros were seen; the scan
writes `ek` for each one of `k`, `en` for each one of `n` and `er c` for each bit `c` of `b`. -/
private def kgStep (ek en : List Bool) (er : Bool → List Bool) :
    Bool × Bool → Bool → (Bool × Bool) × List Bool
  | (false, _), true => ((false, false), ek)
  | (false, _), false => ((true, false), [])
  | (true, false), true => ((true, false), en)
  | (true, false), false => ((true, true), [])
  | (true, true), c => ((true, true), er c)

private def kgPart (ek en : List Bool) (er : Bool → List Bool) : List Bool → List Bool :=
  scan (kgStep ek en er) (fun _ => []) (false, false)

private theorem polyKgPart (ek en : List Bool) (er : Bool → List Bool) :
    IsPolyTime (kgPart ek en er) :=
  polyScan _ _ _

private theorem kgPart_rest (ek en : List Bool) (er : Bool → List Bool) (bs : List Bool) :
    scan (kgStep ek en er) (fun _ => []) (true, true) bs = bs.flatMap er := by
  induction bs with
  | nil => rfl
  | cons c bs ih => simp [scan, kgStep, ih]

private theorem kgPart_n (ek en : List Bool) (er : Bool → List Bool) (n : ℕ) (bs : List Bool) :
    scan (kgStep ek en er) (fun _ => []) (true, false) (List.replicate n true ++ false :: bs) =
      (List.replicate n en).flatten ++ bs.flatMap er := by
  induction n with
  | zero => simp [scan, kgStep, kgPart_rest]
  | succ n ih => simp [scan, kgStep, List.replicate_succ, ih]

private theorem kgPart_encodeKG (ek en : List Bool) (er : Bool → List Bool) (k n : ℕ)
    (bs : List Bool) :
    kgPart ek en er (encodeKG k n bs) =
      (List.replicate k ek).flatten ++ (List.replicate n en).flatten ++ bs.flatMap er := by
  unfold kgPart encodeKG
  induction k with
  | zero => simp [scan, kgStep, kgPart_n]
  | succ k ih => simp [scan, kgStep, List.replicate_succ, ih]

/-- The unary counts read from a graph instance. -/
private def kOf (x : List Bool) : ℕ := (kgPart [false] [] (fun _ => []) x).length
private def nOf (x : List Bool) : ℕ := (kgPart [] [false] (fun _ => []) x).length
private def mOf (x : List Bool) : ℕ := (kgPart [] [] (fun c => if c then [false] else []) x).length

private theorem kOf_encodeKG (k n : ℕ) (bs : List Bool) : kOf (encodeKG k n bs) = k := by
  simp [kOf, kgPart_encodeKG]

private theorem nOf_encodeKG (k n : ℕ) (bs : List Bool) : nOf (encodeKG k n bs) = n := by
  simp [nOf, kgPart_encodeKG]

private theorem length_flatMap_ite (bs : List Bool) :
    (bs.flatMap fun c => if c then [false] else []).length = bs.count true := by
  induction bs with
  | nil => rfl
  | cons c bs ih => cases c <;> simp [ih]

private theorem mOf_encodeKG (k n : ℕ) (bs : List Bool) :
    mOf (encodeKG k n bs) = bs.count true := by
  unfold mOf
  rw [kgPart_encodeKG, List.length_append, List.length_append, length_flatMap_ite]
  simp

private theorem polyCount_kOf : PolyCount kOf := PolyCount.length (polyKgPart _ _ _)
private theorem polyCount_nOf : PolyCount nOf := PolyCount.length (polyKgPart _ _ _)
private theorem polyCount_mOf : PolyCount mOf := PolyCount.length (polyKgPart _ _ _)

end

section

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Computability (encodeNat decodeNat)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DensestKSubgraph.Internal

/-- The block of an edge `(u, v)` in the code of an edge list, from the codes of `u` and `v`. -/
private def edgeCode (u v : List Bool) : List Bool := delimit (delimit u ++ v)

private def pG (x : List Bool) : ℕ := gs (nOf x) (mOf x)
private def pA (x : List Bool) : ℕ := aSz (nOf x) (mOf x)
private def pB (x : List Bool) : ℕ := bSz (nOf x) (kOf x) (mOf x)
private def pH (x : List Bool) : ℕ := half (nOf x) (kOf x) (mOf x)
private def pC (x : List Bool) : ℕ := cSz (nOf x) (kOf x) (mOf x)
private def pM (x : List Bool) : ℕ := mSz (nOf x) (kOf x) (mOf x)
private def pL (x : List Bool) : ℕ := legs (nOf x)
private def pChoose (x : List Bool) : ℕ :=
  ((List.range (kOf x)).flatMap fun i => List.replicate i false).length

private def cliqueOut (x : List Bool) : List Bool :=
  (List.range (pC x)).flatMap fun v =>
    (List.range v).flatMap fun u => edgeCode (encodeNat u) (encodeNat v)

private def forceBlockOut (C M L γ lo sz : ℕ) : List Bool :=
  (List.range M).flatMap fun t =>
    (List.range sz).flatMap fun u => edgeCode (encodeNat (lo + u)) (encodeNat (C + t * L + γ))

private def forceOut (x : List Bool) : List Bool :=
  forceBlockOut (pC x) (pM x) (pL x) 0 0 (pA x) ++
    forceBlockOut (pC x) (pM x) (pL x) 1 (pA x) (pB x) ++
    (List.range (nOf x)).flatMap fun i =>
      forceBlockOut (pC x) (pM x) (pL x) (i + 2) (pA x + pB x + pG x * i) (pG x)

private def edgesEnc (x : List Bool) : List Bool :=
  firstFrame (afterFrame (CliqueCorrect.cliqueToDensest x))

private def eAt (x : List Bool) (q : ℕ) : List Bool := frameAt (encodeNat q) (edgesEnc x)

private def wCode (x : List Bool) (q : ℕ) : List Bool := encodeNat (pC x + pM x * pL x + q)

private def x1Code (x : List Bool) (q : ℕ) : List Bool :=
  encodeNat (pA x + pB x + pG x * decodeNat (firstFrame (eAt x q)) +
    decodeNat (afterFrame (eAt x q)))

private def x2Code (x : List Bool) (q : ℕ) : List Bool :=
  encodeNat (pA x + pB x + pG x * decodeNat (afterFrame (eAt x q)) +
    decodeNat (firstFrame (eAt x q)))

private def wOut (x : List Bool) : List Bool :=
  (List.range (mOf x)).flatMap fun q =>
    edgeCode (encodeNat q) (wCode x q) ++ edgeCode (x1Code x q) (wCode x q) ++
      edgeCode (x2Code x q) (wCode x q)

/-- The reduction on graph instances. -/
private def redOut (x : List Bool) : List Bool :=
  delimit (encodeNat (pC x + pM x * pL x + mOf x)) ++
    (delimit (cliqueOut x ++ forceOut x ++ wOut x) ++
      encodeNat (pH x * pH x + pM x * pC x + 2 * mOf x + pChoose x))

/-! ### Polynomial time -/

private theorem pcAfter {p : List Bool → ℕ} (hp : PolyCount p) :
    PolyCount fun s => p (afterFrame s) := polyAfterFrame.comp hp

private theorem polyCount_idx : PolyCount fun s => (firstFrame s).length :=
  PolyCount.length polyFirstFrame

private theorem polyCount_pG : PolyCount pG :=
  (polyCount_nOf.add polyCount_mOf).add (PolyCount.const 1)
private theorem polyCount_pA : PolyCount pA :=
  ((polyCount_pG.mul polyCount_nOf).add polyCount_pG).add polyCount_mOf
private theorem polyCount_pB : PolyCount pB :=
  (polyCount_pG.add polyCount_mOf).add (((PolyCount.const 2).mul polyCount_pG).mul polyCount_kOf)
private theorem polyCount_pH : PolyCount pH := polyCount_pA.add (polyCount_pG.mul polyCount_kOf)
private theorem polyCount_pC : PolyCount pC := (PolyCount.const 2).mul polyCount_pH
private theorem polyCount_pM : PolyCount pM := polyCount_pC.add (PolyCount.const 2)
private theorem polyCount_pL : PolyCount pL := polyCount_nOf.add (PolyCount.const 2)
private theorem polyCount_pChoose : PolyCount pChoose :=
  PolyCount.length (polyFlatMapRange (f := fun _ i => List.replicate i false) polyCount_kOf
    polyCount_idx)

private theorem polyEdgeCode {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => edgeCode (a s) (b s) := (polyPack ha hb).comp polyDelimit

private theorem poly_cliqueOut : IsPolyTime cliqueOut := by
  have hinner : IsPolyTime fun s => (List.range (firstFrame s).length).flatMap fun u =>
      edgeCode (encodeNat u) (encodeNat (firstFrame s).length) :=
    polyFlatMapRange (f := fun s u => edgeCode (encodeNat u) (encodeNat (firstFrame s).length))
      polyCount_idx (polyEdgeCode polyCount_idx.binary (pcAfter polyCount_idx).binary)
  exact polyFlatMapRange (f := fun _ v => (List.range v).flatMap fun u =>
    edgeCode (encodeNat u) (encodeNat v)) polyCount_pC hinner

private theorem poly_forceBlockOut {C M L γ lo sz : List Bool → ℕ} (hC : PolyCount C)
    (hM : PolyCount M)
    (hL : PolyCount L) (hγ : PolyCount γ) (hlo : PolyCount lo) (hsz : PolyCount sz) :
    IsPolyTime fun x => forceBlockOut (C x) (M x) (L x) (γ x) (lo x) (sz x) := by
  have hinner : IsPolyTime fun s => (List.range (sz (afterFrame s))).flatMap fun u =>
      edgeCode (encodeNat (lo (afterFrame s) + u))
        (encodeNat (C (afterFrame s) + (firstFrame s).length * L (afterFrame s) +
          γ (afterFrame s))) :=
    polyFlatMapRange (f := fun s u => edgeCode (encodeNat (lo (afterFrame s) + u))
        (encodeNat (C (afterFrame s) + (firstFrame s).length * L (afterFrame s) +
          γ (afterFrame s)))) (pcAfter hsz)
      (polyEdgeCode ((pcAfter (pcAfter hlo)).add polyCount_idx).binary
        ((((pcAfter (pcAfter hC)).add ((pcAfter polyCount_idx).mul (pcAfter (pcAfter hL)))).add
          (pcAfter (pcAfter hγ))).binary))
  exact polyFlatMapRange (f := fun x t => (List.range (sz x)).flatMap fun u =>
    edgeCode (encodeNat (lo x + u)) (encodeNat (C x + t * L x + γ x))) hM hinner

private theorem poly_forceOut : IsPolyTime forceOut := by
  have h0 := poly_forceBlockOut polyCount_pC polyCount_pM polyCount_pL (PolyCount.const 0)
    (PolyCount.const 0) polyCount_pA
  have h1 := poly_forceBlockOut polyCount_pC polyCount_pM polyCount_pL (PolyCount.const 1)
    polyCount_pA polyCount_pB
  have h2 := polyFlatMapRange (f := fun x i =>
      forceBlockOut (pC x) (pM x) (pL x) (i + 2) (pA x + pB x + pG x * i) (pG x)) polyCount_nOf
    (poly_forceBlockOut (pcAfter polyCount_pC) (pcAfter polyCount_pM) (pcAfter polyCount_pL)
      (polyCount_idx.add (PolyCount.const 2))
      (((pcAfter polyCount_pA).add (pcAfter polyCount_pB)).add
        ((pcAfter polyCount_pG).mul polyCount_idx))
      (pcAfter polyCount_pG))
  exact polyAppend (polyAppend h0 h1) h2

private theorem poly_edgesEnc : IsPolyTime edgesEnc :=
  (CliqueReduction.isPolyTime_cliqueToDensest.comp polyAfterFrame).comp polyFirstFrame

private theorem poly_eAt : IsPolyTime fun s => eAt (afterFrame s) (firstFrame s).length :=
  polyFrameAt polyCount_idx.binary (polyAfterFrame.comp poly_edgesEnc)

private theorem poly_wOut : IsPolyTime wOut := by
  have hw : IsPolyTime fun s => wCode (afterFrame s) (firstFrame s).length :=
    (((pcAfter polyCount_pC).add ((pcAfter polyCount_pM).mul (pcAfter polyCount_pL))).add
      polyCount_idx).binary
  have hd1 := poly_eAt.comp polyFirstFrame
  have hd2 := poly_eAt.comp polyAfterFrame
  have hAB := ((pcAfter polyCount_pA).add (pcAfter polyCount_pB)).binary
  have hx1 : IsPolyTime fun s => x1Code (afterFrame s) (firstFrame s).length := by
    have := polyEncodeAdd (polyEncodeAdd hAB (polyEncodeMul (pcAfter polyCount_pG).binary hd1)) hd2
    convert this using 2 with s
    simp [x1Code, Computability.decode_encodeNat, Nat.add_assoc]
  have hx2 : IsPolyTime fun s => x2Code (afterFrame s) (firstFrame s).length := by
    have := polyEncodeAdd (polyEncodeAdd hAB (polyEncodeMul (pcAfter polyCount_pG).binary hd2)) hd1
    convert this using 2 with s
    simp [x2Code, Computability.decode_encodeNat, Nat.add_assoc]
  exact polyFlatMapRange (f := fun x q => edgeCode (encodeNat q) (wCode x q) ++
      edgeCode (x1Code x q) (wCode x q) ++ edgeCode (x2Code x q) (wCode x q)) polyCount_mOf
    (polyAppend (polyAppend (polyEdgeCode polyCount_idx.binary hw) (polyEdgeCode hx1 hw))
      (polyEdgeCode hx2 hw))

private theorem poly_redOut : IsPolyTime redOut :=
  polyPack ((polyCount_pC.add (polyCount_pM.mul polyCount_pL)).add polyCount_mOf).binary
    (polyPack (polyAppend (polyAppend poly_cliqueOut poly_forceOut) poly_wOut)
      ((((polyCount_pH.mul polyCount_pH).add (polyCount_pM.mul polyCount_pC)).add
        ((PolyCount.const 2).mul polyCount_mOf)).add polyCount_pChoose).binary)

end

section

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Computability (encodeNat decodeNat)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DensestKSubgraph.Internal
open Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.NPComplete.DensestKSubgraph (DensestKSubgraphInstance)

private theorem length_markedEdges (es : List (ℕ × ℕ)) (w : List Bool) (h : w.length = es.length) :
    (markedEdges es w).length = w.count true := by
  induction es generalizing w with
  | nil => cases w <;> simp_all [markedEdges]
  | cons e es ih =>
    cases w with
    | nil => simp at h
    | cons b w =>
      have ih' := ih w (by simpa using h)
      unfold markedEdges at ih' ⊢
      cases b <;> simp [ih']

private theorem length_choose (k : ℕ) :
    ((List.range k).flatMap fun i => List.replicate i false).length = k.choose 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [Nat.choose_succ_succ, Nat.add_comm]

private theorem frameAt_bitEncode {α : Type} [BitstringEncoding α] (as : List α) {q : ℕ}
    (hq : q < as.length) : frameAt (encodeNat q) (bitEncode as) = bitEncode as[q] := by
  unfold frameAt
  rw [show bitEncode as = ((as.map bitEncode).map delimit).flatten from rfl,
    undelimitBlocks_flatten_delimit]
  simp [Computability.decode_encodeNat, hq]

private theorem cliqueToDensest_encodeKG (k n : ℕ) (bs : List Bool)
    (hl : bs.length = (pairs n).length) :
    CliqueCorrect.cliqueToDensest (encodeKG k n bs) =
      bitEncode ((n, CliqueCorrect.edgesOfBits n bs, k, k.choose 2) :
        DensestKSubgraphInstance) := by
  simp [CliqueCorrect.cliqueToDensest, hl]

private theorem edgesEnc_encodeKG (k n : ℕ) (bs : List Bool) (hl : bs.length = (pairs n).length) :
    edgesEnc (encodeKG k n bs) = bitEncode (CliqueCorrect.edgesOfBits n bs) := by
  rw [edgesEnc, cliqueToDensest_encodeKG k n bs hl]
  change firstFrame (afterFrame (delimit (bitEncode n) ++
    (delimit (bitEncode (CliqueCorrect.edgesOfBits n bs)) ++ bitEncode (k, k.choose 2)))) = _
  simp

private theorem flatMap_range_congr {β : Type*} {f g : ℕ → List β} (M : ℕ)
    (h : ∀ q < M, f q = g q) :
    (List.range M).flatMap f = (List.range M).flatMap g := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, ih fun q hq => h q (by omega),
      List.flatMap_singleton, List.flatMap_singleton, h M (by omega)]

private theorem bitEncode_cliqueE (C : ℕ) : bitEncode (cliqueE C) =
    (List.range C).flatMap fun v =>
      (List.range v).flatMap fun u => edgeCode (encodeNat u) (encodeNat v) := by
  unfold cliqueE
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_assoc]
  congr 1; funext v
  rw [List.flatMap_map]; rfl

private theorem bitEncode_forceGroup (C M L γ lo sz : ℕ) :
    bitEncode (forceGroup C M L γ lo sz) = forceBlockOut C M L γ lo sz := by
  unfold forceGroup forceBlockOut
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_assoc]
  congr 1; funext t
  rw [List.flatMap_map]; rfl

private theorem bitEncode_append' {α : Type} [BitstringEncoding α] (l l' : List α) :
    bitEncode (l ++ l') = bitEncode l ++ bitEncode l' := by
  simp only [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_append]

private theorem bitEncode_flatMap' {α β : Type} [BitstringEncoding α] (l : List β)
    (f : β → List α) :
    bitEncode (l.flatMap f) = l.flatMap fun b => bitEncode (f b) := by
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_assoc]
  congr 1; funext b
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]

private theorem redOut_encodeKG (k n : ℕ) (bs : List Bool) (hl : bs.length = (pairs n).length) :
    redOut (encodeKG k n bs) =
      bitEncode (target (n, CliqueCorrect.edgesOfBits n bs, k, k.choose 2)) := by
  have hn : nOf (encodeKG k n bs) = n := nOf_encodeKG k n bs
  have hk : kOf (encodeKG k n bs) = k := kOf_encodeKG k n bs
  have hm : mOf (encodeKG k n bs) = (CliqueCorrect.edgesOfBits n bs).length := by
    rw [mOf_encodeKG, CliqueCorrect.edgesOfBits, length_markedEdges _ _ hl]
  have hch : pChoose (encodeKG k n bs) = k.choose 2 := by rw [pChoose, hk, length_choose]
  have hE := edgesEnc_encodeKG k n bs hl
  set E := CliqueCorrect.edgesOfBits n bs with hEdef
  set x := encodeKG k n bs with hx
  have hG : pG x = gs n E.length := by rw [pG, hn, hm]
  have hA : pA x = aSz n E.length := by rw [pA, hn, hm]
  have hB : pB x = bSz n k E.length := by rw [pB, hn, hk, hm]
  have hH : pH x = half n k E.length := by rw [pH, hn, hk, hm]
  have hC : pC x = cSz n k E.length := by rw [pC, hn, hk, hm]
  have hM : pM x = mSz n k E.length := by rw [pM, hn, hk, hm]
  have hL : pL x = legs n := by rw [pL, hn]
  have hwout : wOut x = bitEncode (wE n k E) := by
    unfold wOut wE
    rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_assoc, hm]
    apply flatMap_range_congr
    intro q hq
    have he : eAt x q = bitEncode (E.getD q (0, 0)) := by
      rw [eAt, hE, frameAt_bitEncode E hq, List.getD_eq_getElem _ _ hq]
    have h1 : decodeNat (firstFrame (eAt x q)) = (E.getD q (0, 0)).1 := by
      rw [he]; change decodeNat (firstFrame (delimit (encodeNat _) ++ _)) = _
      simp [Computability.decode_encodeNat]
    have h2 : decodeNat (afterFrame (eAt x q)) = (E.getD q (0, 0)).2 := by
      rw [he]; change decodeNat (afterFrame (delimit (encodeNat _) ++ encodeNat _)) = _
      simp [Computability.decode_encodeNat]
    simp only [wCode, x1Code, x2Code, h1, h2, hA, hB, hG, hC, hM, hL, wBlock, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc]
    rfl
  have hclique : cliqueOut x = bitEncode (cliqueE (cSz n k E.length)) := by
    unfold cliqueOut; rw [hC, bitEncode_cliqueE]
  have hforce : forceOut x = bitEncode (forceE n k E.length) := by
    unfold forceOut forceE
    rw [bitEncode_append', bitEncode_append', bitEncode_forceGroup, bitEncode_forceGroup,
      bitEncode_flatMap', hC, hM, hL, hA, hB, hG, hn]
    congr 1
    congr 1; funext i
    rw [bitEncode_forceGroup]
    simp [xv]
  unfold redOut
  rw [hclique, hforce, hwout, hC, hM, hL, hH, hm, hch]
  change _ = delimit (bitEncode (targetN n k E.length)) ++
    (delimit (bitEncode (targetE n k E)) ++ bitEncode (targetK n k E.length (k.choose 2)))
  unfold targetE
  rw [bitEncode_append', bitEncode_append']
  rfl

end

section

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal

/-- **SAT reduces to SIMPLE MAX CUT for undirected path graphs.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Bodlaender and Jansen (1991; STACS 1994; Nordic J.
Computing 2000). -/
public theorem satDec_polyManyOneRed_simpleMaxCutUndirectedPathGraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec simpleMaxCutUndirectedPathGraphsDec := by
  refine ⟨redOut ∘ reduceClique, isPolyTime_reduceClique.comp poly_redOut, fun x => ?_⟩
  have hr : ∃ k n bs, reduceClique x = encodeKG k n bs ∧ bs.length = (pairs n).length := by
    cases hc : Cslib.CookLevin.decodeCNF x with
    | none => exact ⟨1, 0, [], by simp [reduceClique, hc, noKG], rfl⟩
    | some φ =>
      exact ⟨φ.length, (occs φ).length, cliqueBits φ, by simp [reduceClique, hc, toClique],
        by simp [cliqueBits]⟩
  obtain ⟨k, n, bs, he, hl⟩ := hr
  rw [satDec_eq_cliqueDec_reduceClique, CliqueCorrect.cliqueDec_eq_densestKSubgraphDec,
    Function.comp_apply, he, redOut_encodeKG k n bs hl, cliqueToDensest_encodeKG k n bs hl]
  have hwf := CliqueCorrect.wellFormed_edges n k bs
  apply Bool.eq_iff_iff.mpr
  simp only [DensestKSubgraph.densestKSubgraphDec, simpleMaxCutUndirectedPathGraphsDec,
    bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · rintro ⟨w, f⟩
    exact ⟨target_wellFormed _ _ _ _ w, (feasible_target_iff _ _ _ _ w).mpr f⟩
  · rintro ⟨_, f⟩
    exact ⟨hwf, (feasible_target_iff _ _ _ _ hwf).mp f⟩

end

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutUndirectedPathGraphs
