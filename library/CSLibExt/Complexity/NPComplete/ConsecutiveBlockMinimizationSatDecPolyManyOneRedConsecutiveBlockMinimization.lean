/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Data.Fintype.Perm
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to CONSECUTIVE BLOCK MINIMIZATION

`satDec_polyManyOneRed_consecutiveBlockMinimization`: a polynomial-time many-one reduction from
SAT to CONSECUTIVE BLOCK MINIMIZATION.

SAT is first reduced to directed HAMPATH (`Cslib.Complexity.Karp.reduceHam`). Each vertex `v` of
the digraph is split into three columns `3v, 3v + 1, 3v + 2` joined by a path, and an arc
`(u, v)` with `u ≠ t` and `v ≠ s` joins column `3u + 2` to column `3v`. This undirected graph on
`N = 3n` columns has a Hamiltonian path exactly when the digraph has one from `s` to `t`. For
every ordered pair of columns `(i, j)` the matrix has the single row `{i, j}` if `i` and `j` are
adjacent, and the two rows `{i}` and `{j}` otherwise. Every column then ends `2N` blocks, minus
two when the next column is adjacent to it, so some column order has at most
`K = 2 + 2N(N - 1)` blocks exactly when the graph has a Hamiltonian path.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SR17] CONSECUTIVE BLOCK MINIMIZATION;
L. T. Kou, "Polynomial complete consecutive information retrieval problems", SIAM Journal on
Computing 6 (1977), 67-75.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConsecutiveBlockMinimization

/-- An instance: the number of columns `n`, the rows of `A` (each a list of `n` entries,
`true` for `1`), and the bound `K`. -/
abbrev ConsecutiveBlockMinimizationInstance := ℕ × List (List Bool) × ℕ

/-- Well-formedness of an instance: every row has exactly `n` entries, and `K` is positive. -/
def WellFormed (i : ConsecutiveBlockMinimizationInstance) : Prop :=
  (∀ row ∈ i.2.1, row.length = i.1) ∧ 0 < i.2.2

/-- The entry `b_rj` of the matrix `B` whose column `j` is column `σ j` of `A` (indices from
`0`), and `false` for `j ≥ n`. -/
def permutedEntry (i : ConsecutiveBlockMinimizationInstance) (σ : Equiv.Perm (Fin i.1))
    (r j : ℕ) : Bool :=
  if h : j < i.1 then (i.2.1.getD r []).getD (σ ⟨j, h⟩) false else false

/-- Some permutation `σ` of the columns gives a matrix `B` with at most `K` entries `b_rj = 1`
such that `j` is the last column or `b_{r, j+1} = 0`. -/
def ConsecutiveBlockMinimizationFeasible (i : ConsecutiveBlockMinimizationInstance) : Prop :=
  ∃ σ : Equiv.Perm (Fin i.1),
    ((Finset.range i.2.1.length ×ˢ Finset.range i.1).filter fun p =>
      permutedEntry i σ p.1 p.2 = true ∧ permutedEntry i σ p.1 (p.2 + 1) = false).card ≤ i.2.2

open Classical in
/-- CONSECUTIVE BLOCK MINIMIZATION as a decision problem over bitstrings. -/
noncomputable def consecutiveBlockMinimizationDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ConsecutiveBlockMinimizationInstance) x with
  | some i => decide (WellFormed i ∧ ConsecutiveBlockMinimizationFeasible i)
  | none => false


section Helpers

open Cslib.Complexity Cslib.Complexity.Karp
open MetaMathlibExt.BitstringEncoding

private abbrev Bits := List Bool

private abbrev Edge := ℕ × ℕ

/-! ### The split graph -/

private structure Graph where
  s : ℕ
  t : ℕ
  n : ℕ
  es : List Edge

private def internal (v : ℕ) : List Edge :=
  [(3 * v, 3 * v + 1), (3 * v + 1, 3 * v + 2)]

private def external (g : Graph) (e : Edge) : List Edge :=
  if e.1 = g.t ∨ e.2 = g.s then [] else [(3 * e.1 + 2, 3 * e.2)]

private def links (g : Graph) : List Edge :=
  (List.range g.n).flatMap internal ++ g.es.flatMap (external g)

private def Adj (g : Graph) (x y : ℕ) := (x, y) ∈ links g ∨ (y, x) ∈ links g

private theorem sym {g : Graph} {x y : ℕ} (h : Adj g x y) : Adj g y x := h.symm

private theorem link_cases {g : Graph} {x y : ℕ} (h : (x, y) ∈ links g) :
    (∃ i, x = 3 * i ∧ y = 3 * i + 1) ∨ (∃ i, x = 3 * i + 1 ∧ y = 3 * i + 2) ∨
    ∃ u v, x = 3 * u + 2 ∧ y = 3 * v ∧ (u, v) ∈ g.es ∧ u ≠ g.t ∧ v ≠ g.s := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
    simp [internal] at hi
    exact hi.elim (fun p => .inl ⟨i, p⟩) (fun p => .inr (.inl ⟨i, p⟩))
  · obtain ⟨⟨u, v⟩, he, hh⟩ := List.mem_flatMap.mp h
    simp [external] at hh
    exact .inr (.inr ⟨u, v, by grind⟩)

private theorem nearMid {g : Graph} {v x : ℕ} (h : Adj g (3 * v + 1) x) :
    x = 3 * v ∨ x = 3 * v + 2 := by
  rcases h with h | h <;>
    rcases link_cases h with ⟨i, h₁, h₂⟩ | ⟨i, h₁, h₂⟩ | ⟨u, w, h₁, h₂, _⟩ <;> omega

private theorem nearOut {g : Graph} {v x : ℕ} (h : Adj g (3 * v + 2) x)
    (hne : x ≠ 3 * v + 1) : ∃ w, x = 3 * w ∧ (v, w) ∈ g.es ∧ v ≠ g.t := by
  rcases h with h | h <;>
    rcases link_cases h with ⟨i, h₁, h₂⟩ | ⟨i, h₁, h₂⟩ | ⟨u, w, h₁, h₂, he, ht, _⟩ <;>
    try omega
  have : u = v := by omega
  subst u
  exact ⟨w, h₂, he, ht⟩

private theorem nearStart {g : Graph} {x : ℕ} (h : Adj g (3 * g.s) x) :
    x = 3 * g.s + 1 := by
  rcases h with h | h <;>
    rcases link_cases h with ⟨i, h₁, h₂⟩ | ⟨i, h₁, h₂⟩ | ⟨u, w, h₁, h₂, _, _, hs⟩ <;> omega

-- A vertex with at most one available neighbour cannot be internal to a simple path.
private theorem endpoint {g : Graph} {a b : ℕ} {l : List ℕ} (hn : l.Nodup)
    (hc : l.IsChain (Adj g)) (hm : a ∈ l)
    (hu : ∀ x ∈ l, Adj g a x → x = b) :
    l.head? = some a ∨ l.getLast? = some a := by
  induction l with
  | nil => simp at hm
  | cons x l ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact .inl rfl
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hn
    obtain ⟨hh, hc⟩ := List.isChain_cons.mp hc
    have h := ih hn hc hm (fun y hy => hu y (List.mem_cons_of_mem _ hy))
    cases l with
    | nil => simp at hm
    | cons y ys =>
      rw [List.getLast?_cons_cons]
      rcases h with h | h
      · have : y = a := Option.some.inj h
        subst y
        cases ys with
        | nil => exact .inr rfl
        | cons z zs =>
          have h₁ := hu x (by simp) (sym (hh a rfl))
          have h₂ := hu z (by simp) (List.isChain_cons_cons.mp hc).1
          exact (hx (by simp [h₁, h₂])).elim
      · exact .inr h

private def triple (v : ℕ) := [3 * v, 3 * v + 1, 3 * v + 2]

private theorem decodeTriples {g : Graph} {l : List ℕ} (hn : l.Nodup)
    (hc : l.IsChain (Adj g)) (hb : ∀ x ∈ l, x < 3 * g.n)
    (hm : ∀ w, 3 * w ∈ l → 3 * w + 1 ∈ l) (hl : l.getLast? = some (3 * g.t + 2))
    {v : ℕ} (hh : l.head? = some (3 * v)) :
    ∃ p : List ℕ, l = p.flatMap triple ∧ p.head? = some v ∧ p.getLast? = some g.t ∧
      p.IsChain (Path.arc g.n g.es) := by
  induction hlen : l.length using Nat.strong_induction_on generalizing l v with
  | ind k ih =>
    obtain ⟨r, rfl⟩ := List.head?_eq_some_iff.mp hh
    have hv := hb (3 * v) (by simp)
    have hmid : 3 * v + 1 ∈ r := by simpa using hm v (by simp)
    have hr := (List.nodup_cons.mp hn).1
    have hr' := (List.nodup_cons.mp hn).2
    have hc' := (List.isChain_cons.mp hc).2
    have he := endpoint (b := 3 * v + 2) hr' hc' hmid fun x hx h => by
      rcases nearMid h with rfl | h
      · contradiction
      · exact h
    cases r with
    | nil => simp at hmid
    | cons y ys =>
      rw [List.getLast?_cons_cons] at hl
      have hy : y = 3 * v + 1 := Option.some.inj (he.resolve_right (by rw [hl]; simp; omega))
      subst y
      cases ys with
      | nil => simp at hl; omega
      | cons z zs =>
        have hz := nearMid (List.isChain_cons_cons.mp hc').1
        have hz' := hz.resolve_left (by intro e; apply hr; simp [e])
        subst z
        rw [List.getLast?_cons_cons] at hl
        cases zs with
        | nil =>
          have : v = g.t := by simp at hl; omega
          exact ⟨[v], rfl, rfl, by simp [this], by simp⟩
        | cons x xs =>
          have hx : x ≠ 3 * v + 1 := by
            intro e
            apply (List.nodup_cons.mp hr').1
            simp [e]
          obtain ⟨w, rfl, hw, _⟩ := nearOut
            (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hc').2).1 hx
          have sub : ∀ y ∈ 3 * w :: xs, y ∈ 3 * v :: (3 * v + 1) :: (3 * v + 2) :: 3 * w :: xs :=
            fun y hy => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))
          have hmw : ∀ i, 3 * i ∈ 3 * w :: xs → 3 * i + 1 ∈ 3 * w :: xs := by
            intro i hi
            have hi' := hm i (sub _ hi)
            have : i ≠ v := by
              rintro rfl
              exact hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))
            rcases List.mem_cons.mp hi' with h | h
            · omega
            rcases List.mem_cons.mp h with h | h
            · omega
            rcases List.mem_cons.mp h with h | h
            · omega
            exact h
          rw [List.getLast?_cons_cons] at hl
          obtain ⟨p, hp, hph, hpl, hpc⟩ :=
            ih (3 * w :: xs).length (by rw [← hlen]; simp) (l := 3 * w :: xs)
            hr'.of_cons.of_cons (List.isChain_cons_cons.mp
              (List.isChain_cons_cons.mp hc').2).2 (fun i hi => hb i (sub _ hi)) hmw hl
            (v := w) rfl rfl
          obtain ⟨q, rfl⟩ := List.head?_eq_some_iff.mp hph
          have hw' := hb (3 * w) (sub _ (by simp))
          exact ⟨v :: w :: q, by rw [List.flatMap_cons, ← hp]; rfl, rfl,
            by rwa [List.getLast?_cons_cons],
            List.isChain_cons_cons.mpr ⟨⟨hw, by omega, by omega⟩, hpc⟩⟩


private def Order (n : ℕ) (l : List ℕ) :=
  l.Nodup ∧ l.length = n ∧ ∀ x ∈ l, x < n

private theorem covers {l : List ℕ} {n : ℕ} (ho : Order n l) {x : ℕ} (hx : x < n) :
    x ∈ l := by
  have hsub : l.toFinset ⊆ Finset.range n :=
    fun i hi => Finset.mem_range.mpr (ho.2.2 i (List.mem_toFinset.mp hi))
  have heq : l.toFinset = Finset.range n :=
    Finset.eq_of_subset_of_card_le hsub (by simp [List.toFinset_card_of_nodup ho.1, ho.2.1])
  exact List.mem_toFinset.mp (heq.symm ▸ Finset.mem_range.mpr hx : x ∈ l.toFinset)

private theorem triples_length (p : List ℕ) : (p.flatMap triple).length = 3 * p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [List.flatMap_cons, List.length_append, ih]; simp [triple]; omega

private theorem triples_nodup (p : List ℕ) : (p.flatMap triple).Nodup ↔ p.Nodup := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [List.flatMap_cons, List.nodup_append, ih, List.nodup_cons]
    constructor
    · rintro ⟨_, hn, hd⟩
      exact ⟨fun ha => hd (3 * a) (by simp [triple]) (3 * a)
        (List.mem_flatMap.mpr ⟨a, ha, by simp [triple]⟩) rfl, hn⟩
    · rintro ⟨ha, hn⟩
      refine ⟨by simp [triple], hn, ?_⟩
      intro x hx z he heq
      obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp he
      simp [triple] at hx hxy
      exact ha ((show y = a by omega) ▸ hy)

private theorem expandChain {g : Graph} {v : ℕ} {p : List ℕ}
    (hn : (v :: p).Nodup) (hl : (v :: p).getLast? = some g.t)
    (hs : g.s ∉ p) (hb : ∀ x ∈ v :: p, x < g.n)
    (hc : (v :: p).IsChain (Path.arc g.n g.es)) :
    ((v :: p).flatMap triple).IsChain (Adj g) := by
  induction p generalizing v
  all_goals
    have hv := List.mem_range.mpr (hb v (by simp))
    have h₁ : Adj g (3 * v) (3 * v + 1) :=
      .inl (List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, hv, by simp [internal]⟩))
    have h₂ : Adj g (3 * v + 1) (3 * v + 2) :=
      .inl (List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, hv, by simp [internal]⟩))
    rw [List.flatMap_cons]
    refine List.isChain_cons_cons.mpr ⟨h₁, List.isChain_cons_cons.mpr ⟨h₂, ?_⟩⟩
    try exact List.isChain_singleton _
  · rename_i w p ih
    rw [List.getLast?_cons_cons] at hl
    obtain ⟨he, hc⟩ := List.isChain_cons_cons.mp hc
    have ht : v ≠ g.t := fun e => (List.nodup_cons.mp hn).1
      (by
        rw [e, ← List.mem_reverse]
        rw [← List.head?_reverse] at hl
        obtain ⟨r, hr⟩ := List.head?_eq_some_iff.mp hl
        rw [hr]
        simp)
    have hw : w ≠ g.s := by grind
    have ha : Adj g (3 * v + 2) (3 * w) := .inl (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨(v, w), he.1, by simp [external, ht, hw]⟩))
    exact List.isChain_cons_cons.mpr ⟨ha, ih hn.of_cons hl (by grind)
      (fun i hi => hb i (List.mem_cons_of_mem _ hi)) hc⟩


private theorem encodePath {g : Graph} (h : ∃ p, IsHamPath g.n g.es g.s g.t p) :
    ∃ l, Order (3 * g.n) l ∧ l.IsChain (Adj g) := by
  obtain ⟨p, hn, he, hb, hh, hl, hc⟩ := h
  obtain ⟨q, rfl⟩ := List.head?_eq_some_iff.mp hh
  refine ⟨_, ⟨(triples_nodup _).mpr hn, by rw [triples_length, he], ?_⟩,
    expandChain hn hl (List.nodup_cons.mp hn).1 hb hc⟩
  intro x hx
  obtain ⟨i, hi, hxi⟩ := List.mem_flatMap.mp hx
  have := hb i hi
  simp [triple] at hxi
  omega

private theorem decodeForward {g : Graph} (ht : g.t < g.n)
    {l : List ℕ} (ho : Order (3 * g.n) l) (hc : l.IsChain (Adj g))
    (hh : l.head? = some (3 * g.s)) : ∃ p, IsHamPath g.n g.es g.s g.t p := by
  have hl := endpoint (a := 3 * g.t + 2) (b := 3 * g.t + 1) ho.1 hc
    (covers ho (by omega)) fun x _ h => by
      by_contra hne
      obtain ⟨_, _, _, h'⟩ := nearOut h hne
      exact h' rfl
  have hm : ∀ w, 3 * w ∈ l → 3 * w + 1 ∈ l := fun w hw =>
    covers ho (by have := ho.2.2 _ hw; omega)
  obtain ⟨p, rfl, hp, he, hc'⟩ := decodeTriples ho.1 hc ho.2.2 hm
    (hl.resolve_left (by rw [hh]; simp; omega)) hh
  have h := ho.2.1
  rw [triples_length] at h
  refine ⟨p, (triples_nodup p).mp ho.1, by omega, ?_, hp, he, hc'⟩
  intro v hv
  have := ho.2.2 (3 * v) (List.mem_flatMap.mpr ⟨v, hv, by simp [triple]⟩)
  omega

private theorem path_iff {g : Graph} (hs : g.s < g.n) (ht : g.t < g.n) :
    (∃ p, IsHamPath g.n g.es g.s g.t p) ↔ ∃ l, Order (3 * g.n) l ∧ l.IsChain (Adj g) := by
  refine ⟨encodePath, ?_⟩
  rintro ⟨l, ho, hc⟩
  rcases endpoint (a := 3 * g.s) (b := 3 * g.s + 1) ho.1 hc
      (covers ho (by omega)) (fun _ _ => nearStart) with h | h
  · exact decodeForward ht ho hc h
  · exact decodeForward ht (l := l.reverse) ⟨List.nodup_reverse.mpr ho.1,
      by simpa using ho.2.1, fun i hi => ho.2.2 i (by simpa using hi)⟩
      (List.isChain_reverse.mpr (hc.imp fun _ _ => sym)) (by rwa [List.head?_reverse])


private def cells (n i j : ℕ) : Bits :=
  (List.range n).map fun k => decide (k = i ∨ k = j)

private instance (g : Graph) (x y : ℕ) : Decidable (Adj g x y) :=
  inferInstanceAs (Decidable ((x, y) ∈ links g ∨ (y, x) ∈ links g))

private def pairRows (g : Graph) (n i j : ℕ) :=
  if Adj g i j then [cells n i j] else [cells n i i, cells n j j]

private def matrix (g : Graph) (n : ℕ) :=
  (List.range n).flatMap fun i => (List.range n).flatMap (pairRows g n i)

private def total {α : Type} (xs : List α) (f : α → ℕ) := (xs.map f).sum

private theorem total_index {α : Type} (xs : List α) (d : α) (f : α → ℕ) :
    (∑ i ∈ Finset.range xs.length, f (xs.getD i d)) = total xs f := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simpa [List.getD, total, add_comm] using congrArg (· + f a) ih

private theorem total_flat {α : Type} (n : ℕ) (r : ℕ → List α) (f : α → ℕ) :
    total ((List.range n).flatMap r) f = ∑ i ∈ Finset.range n, total (r i) f := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, Finset.sum_range_succ, ← ih]
    simp [total]

private def stop (a b : ℕ) (r : Bits) : ℕ :=
  if r.getD a false = true ∧ r.getD b false = false then 1 else 0

private theorem lookup_cells {n i j : ℕ} (hi : i < n) (hj : j < n) (k : ℕ) :
    (cells n i j).getD k false = decide (k = i ∨ k = j) := by
  by_cases hk : k < n
  · simp [cells, List.getD, hk]
  · have hi' : k ≠ i := by omega
    have hj' : k ≠ j := by omega
    simp [cells, List.getD, Nat.le_of_not_gt hk, hi', hj']

private theorem pair_score {g : Graph} {n i j a b : ℕ}
    (hi : i < n) (hj : j < n) (hne : a ≠ b) :
    total (pairRows g n i j) (stop a b) +
      ((if i = a then if j = b then if Adj g a b then 1 else 0 else 0 else 0) +
       (if j = a then if i = b then if Adj g a b then 1 else 0 else 0 else 0)) =
      (if i = a then 1 else 0) + (if j = a then 1 else 0) := by
  have hii : ¬ Adj g i i := by
    intro h
    rcases h with h | h <;>
      rcases link_cases h with ⟨u, h₁, h₂⟩ | ⟨u, h₁, h₂⟩ | ⟨u, v, h₁, h₂, _⟩ <;> omega
  have hab : Adj g a b ↔ Adj g b a := ⟨sym, sym⟩
  unfold pairRows
  split <;> simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    stop, lookup_cells hi hj, lookup_cells hi hi, lookup_cells hj hj,
    decide_eq_true_eq, decide_eq_false_iff_not] <;> grind

private theorem score {g : Graph} {n a b : ℕ} (ha : a < n) (hne : a ≠ b) :
    total (matrix g n) (stop a b) + (if b < n ∧ Adj g a b then 2 else 0) = 2 * n := by
  let s := Finset.range n
  let c := if Adj g a b then 1 else 0
  let u (i j : ℕ) := if i = a then if j = b then c else 0 else 0
  have hu : (∑ i ∈ s, ∑ j ∈ s, u i j) = if b < n then c else 0 := by
    simp only [s, u]
    rw [Finset.sum_eq_single a (fun i _ hi => by simp [hi])
      (fun h => absurd (Finset.mem_range.mpr ha) h)]
    simp [Finset.sum_ite_eq']
  have hv : (∑ i ∈ s, ∑ j ∈ s, u j i) = if b < n then c else 0 := by
    rw [Finset.sum_comm]; exact hu
  have he : (∑ i ∈ s, ∑ j ∈ s, (u i j + u j i)) =
      if b < n ∧ Adj g a b then 2 else 0 := by
    simp only [Finset.sum_add_distrib, hu, hv, c]
    split_ifs <;> simp_all
  rw [matrix, total_flat, ← he, ← Finset.sum_add_distrib]
  have h (i : ℕ) (hi : i ∈ s) :
      total ((List.range n).flatMap (pairRows g n i)) (stop a b) +
        (∑ j ∈ s, (u i j + u j i)) = (if i = a then n else 0) + 1 := by
    rw [total_flat, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl (fun j hj => pair_score (g := g)
      (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hne)).trans ?_
    by_cases e : i = a <;> simp [Finset.sum_add_distrib, ha, e]
  rw [Finset.sum_congr rfl h]
  simp [Finset.sum_add_distrib, s, ha, two_mul]


/-! ### Adjacency between column triples -/

private theorem mem_links {g : Graph} {x y : ℕ} :
    (x, y) ∈ links g ↔ (∃ i < g.n, x = 3 * i ∧ y = 3 * i + 1) ∨
      (∃ i < g.n, x = 3 * i + 1 ∧ y = 3 * i + 2) ∨
      ∃ u v, x = 3 * u + 2 ∧ y = 3 * v ∧ (u, v) ∈ g.es ∧ u ≠ g.t ∧ v ≠ g.s := by
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i, hi, hx⟩ := List.mem_flatMap.mp h
      simp only [internal, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx
      · exact .inl ⟨i, List.mem_range.mp hi, hx⟩
      · exact .inr (.inl ⟨i, List.mem_range.mp hi, hx⟩)
    · obtain ⟨⟨u, v⟩, he, hh⟩ := List.mem_flatMap.mp h
      simp [external] at hh
      exact .inr (.inr ⟨u, v, by grind⟩)
  · rintro (⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨u, v, rfl, rfl, he, hu, hv⟩)
    · exact List.mem_append_left _
        (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp [internal]⟩)
    · exact List.mem_append_left _
        (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp [internal]⟩)
    · exact List.mem_append_right _
        (List.mem_flatMap.mpr ⟨(u, v), he, by simp [external, hu, hv]⟩)

-- Adjacency of column `3v + r` and column `3w + q`, by the offsets `r` and `q`.
private def AdjT (g : Graph) (v r w q : ℕ) : Prop :=
  (r = 2 ∧ q = 0 ∧ (v, w) ∈ g.es ∧ v ≠ g.t ∧ w ≠ g.s) ∨
    (r = 0 ∧ q = 2 ∧ (w, v) ∈ g.es ∧ w ≠ g.t ∧ v ≠ g.s) ∨ ((r + 1 = q ∨ q + 1 = r) ∧ w = v)

private instance (g : Graph) (v r w q : ℕ) : Decidable (AdjT g v r w q) := by
  unfold AdjT
  infer_instance

private theorem adj_iff {g : Graph} {v r w q : ℕ} (hv : v < g.n) (hr : r < 3) (hq : q < 3) :
    Adj g (3 * v + r) (3 * w + q) ↔ AdjT g v r w q := by
  unfold Adj AdjT
  rw [mem_links, mem_links]
  constructor
  · rintro ((⟨i, -, h₁, h₂⟩ | ⟨i, -, h₁, h₂⟩ | ⟨a, b, h₁, h₂, he, ha, hb⟩) |
      (⟨i, -, h₁, h₂⟩ | ⟨i, -, h₁, h₂⟩ | ⟨a, b, h₁, h₂, he, ha, hb⟩))
    · exact .inr (.inr ⟨by omega, by omega⟩)
    · exact .inr (.inr ⟨by omega, by omega⟩)
    · obtain ⟨rfl, rfl⟩ : a = v ∧ b = w := ⟨by omega, by omega⟩
      exact .inl ⟨by omega, by omega, he, ha, hb⟩
    · exact .inr (.inr ⟨by omega, by omega⟩)
    · exact .inr (.inr ⟨by omega, by omega⟩)
    · obtain ⟨rfl, rfl⟩ : a = w ∧ b = v := ⟨by omega, by omega⟩
      exact .inr (.inl ⟨by omega, by omega, he, ha, hb⟩)
  · rintro (⟨rfl, rfl, he, ha, hb⟩ | ⟨rfl, rfl, he, ha, hb⟩ | ⟨hrq, rfl⟩)
    · exact .inl (.inr (.inr ⟨v, w, rfl, rfl, he, ha, hb⟩))
    · exact .inr (.inr (.inr ⟨w, v, rfl, rfl, he, ha, hb⟩))
    · have h : (r = 0 ∧ q = 1) ∨ (r = 1 ∧ q = 2) ∨ (r = 1 ∧ q = 0) ∨ (r = 2 ∧ q = 1) := by
        omega
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl (.inl ⟨_, hv, rfl, rfl⟩)
      · exact .inl (.inr (.inl ⟨_, hv, rfl, rfl⟩))
      · exact .inr (.inl ⟨_, hv, rfl, rfl⟩)
      · exact .inr (.inr (.inl ⟨_, hv, rfl, rfl⟩))

/-! ### Counting blocks -/

private theorem mem_matrix {g : Graph} {n : ℕ} {row : List Bool} (h : row ∈ matrix g n) :
    row.length = n := by
  obtain ⟨i, -, h⟩ := List.mem_flatMap.mp h
  obtain ⟨j, -, h⟩ := List.mem_flatMap.mp h
  unfold pairRows at h
  split at h
  · rw [List.mem_singleton.mp h]
    simp [cells]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [cells]

-- The column at position `p`, and `N` past the last position.
private def pos (N : ℕ) (σ : Equiv.Perm (Fin N)) (p : ℕ) : ℕ :=
  if h : p < N then (σ ⟨p, h⟩ : ℕ) else N

private theorem pos_lt {N : ℕ} {σ : Equiv.Perm (Fin N)} {p : ℕ} (hp : p ∈ Finset.range N) :
    pos N σ p < N := by
  have hp := Finset.mem_range.mp hp
  simp [pos, hp]

private theorem pos_ne {N : ℕ} (σ : Equiv.Perm (Fin N)) {p : ℕ} (hp : p ∈ Finset.range N) :
    pos N σ p ≠ pos N σ (p + 1) := by
  have hp := Finset.mem_range.mp hp
  unfold pos
  rw [dite_eq_left hp]
  split
  · intro h
    have := σ.injective (Fin.ext h)
    simp at this
  · exact (σ ⟨p, hp⟩).isLt.ne

private theorem entry_eq {N K : ℕ} {M : List (List Bool)} (hM : ∀ row ∈ M, row.length = N)
    (σ : Equiv.Perm (Fin N)) (r p : ℕ) :
    permutedEntry (N, M, K) σ r p = (M.getD r []).getD (pos N σ p) false := by
  by_cases h : p < N
  · simp only [permutedEntry, pos, h, dite_true]
  · have hl : (M.getD r []).length ≤ N := by
      rcases Nat.lt_or_ge r M.length with hr | hr
      · rw [List.getD_eq_getElem _ _ hr]
        exact (hM _ (List.getElem_mem hr)).le
      · rw [List.getD_eq_default _ _ hr]
        simp
    simp only [permutedEntry, pos, h, dite_false]
    exact (List.getD_eq_default _ _ hl).symm

private theorem blocks_eq {N K : ℕ} {M : List (List Bool)} (hM : ∀ row ∈ M, row.length = N)
    (σ : Equiv.Perm (Fin N)) :
    ((Finset.range M.length ×ˢ Finset.range N).filter fun p =>
      permutedEntry (N, M, K) σ p.1 p.2 = true ∧
        permutedEntry (N, M, K) σ p.1 (p.2 + 1) = false).card =
      ∑ p ∈ Finset.range N, total M (stop (pos N σ p) (pos N σ (p + 1))) := by
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← total_index M [] (stop (pos N σ p) (pos N σ (p + 1)))]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [entry_eq hM, stop]

private def gain (g : Graph) (N : ℕ) (σ : Equiv.Perm (Fin N)) (p : ℕ) : ℕ :=
  if pos N σ (p + 1) < N ∧ Adj g (pos N σ p) (pos N σ (p + 1)) then 2 else 0

private theorem blocks_add (g : Graph) {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    ∑ p ∈ Finset.range N, total (matrix g N) (stop (pos N σ p) (pos N σ (p + 1))) +
      ∑ p ∈ Finset.range N, gain g N σ p = N * (2 * N) := by
  rw [← Finset.sum_add_distrib]
  unfold gain
  rw [Finset.sum_congr rfl fun p hp => score (g := g) (pos_lt hp) (pos_ne σ hp),
    Finset.sum_const, Finset.card_range, smul_eq_mul]

private theorem gain_le (g : Graph) {N : ℕ} (σ : Equiv.Perm (Fin N)) (p : ℕ) :
    gain g N σ p ≤ 2 := by
  unfold gain
  split <;> omega

private theorem sum_drop {N : ℕ} (t : ℕ → ℕ) (ht : ∀ p, t p ≤ 2) {a b : ℕ} (ha : a < N)
    (hb : b < N) (hab : a ≠ b) (hta : t a = 0) (htb : t b = 0) :
    ∑ p ∈ Finset.range N, t p + 4 ≤ 2 * N := by
  have h1 : ∑ p ∈ Finset.range N, t p + ∑ p ∈ Finset.range N, (2 - t p) = 2 * N := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun p _ => Nat.add_sub_cancel' (ht p),
      Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  have h2 : ∑ p ∈ {a, b}, (2 - t p) ≤ ∑ p ∈ Finset.range N, (2 - t p) :=
    Finset.sum_le_sum_of_subset (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simpa)
  rw [Finset.sum_pair hab, hta, htb] at h2
  omega

private theorem chain_iff {R : ℕ → ℕ → Prop} {l : List ℕ} :
    l.IsChain R ↔ ∀ i (h : i + 1 < l.length), R l[i] l[i + 1] :=
  List.isChain_iff_getElem

private theorem feasible_iff {g : Graph} {N : ℕ} (hN : 0 < N) :
    ConsecutiveBlockMinimizationFeasible (N, matrix g N, 2 + N * (2 * (N - 1))) ↔
      ∃ l, Order N l ∧ l.IsChain (Adj g) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hK : 2 + (M + 1) * (2 * (M + 1 - 1)) + 2 * M = (M + 1) * (2 * (M + 1)) := by
    rw [Nat.add_sub_cancel]
    ring
  generalize (M + 1) * (2 * (M + 1 - 1)) = A at hK ⊢
  unfold ConsecutiveBlockMinimizationFeasible
  dsimp only
  constructor
  · rintro ⟨σ, hσ⟩
    rw [blocks_eq (fun _ h => mem_matrix h) σ] at hσ
    have hadd := blocks_add g σ
    have hall : ∀ p, p + 1 < M + 1 → Adj g (pos (M + 1) σ p) (pos (M + 1) σ (p + 1)) := by
      intro p hp
      by_contra hn
      have hle := sum_drop (N := M + 1) (gain g (M + 1) σ) (gain_le g σ) (a := p) (b := M)
        (by omega) (by omega) (by omega) (by unfold gain; rw [ite_eq_right fun h => hn h.2])
        (by unfold gain; rw [ite_eq_right fun h => by simp [pos] at h])
      generalize (M + 1) * (2 * (M + 1)) = Q at hK hadd
      omega
    refine ⟨(List.range (M + 1)).map (pos (M + 1) σ), ⟨?_, by simp, ?_⟩, ?_⟩
    · refine List.Nodup.map_on ?_ List.nodup_range
      intro x hx y hy hxy
      have hx := List.mem_range.mp hx
      have hy := List.mem_range.mp hy
      simp only [pos, hx, hy, dite_true] at hxy
      have := σ.injective (Fin.ext hxy)
      simpa using this
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact pos_lt (Finset.mem_range.mpr (List.mem_range.mp hp))
    · refine chain_iff.mpr fun i hi => ?_
      simp only [List.length_map, List.length_range] at hi
      simpa using hall i hi
  · rintro ⟨l, ho, hc⟩
    have hlen := ho.2.1
    let τ : Fin (M + 1) → Fin (M + 1) := fun p =>
      ⟨l[(p : ℕ)]'(by rw [hlen]; exact p.2), ho.2.2 _ (List.getElem_mem _)⟩
    have hτ : Function.Injective τ := by
      intro p q h
      have h' := congrArg Fin.val h
      exact Fin.ext ((List.Nodup.getElem_inj_iff ho.1).mp h')
    let σ := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ)
    have hpos : ∀ p (hp : p < M + 1), pos (M + 1) σ p = l[p]'(by rw [hlen]; exact hp) := by
      intro p hp
      simp [pos, hp, σ, τ]
    refine ⟨σ, ?_⟩
    rw [blocks_eq (fun _ h => mem_matrix h) σ]
    have hadd := blocks_add g σ
    have hterm : ∀ p ∈ Finset.range M, gain g (M + 1) σ p = 2 := by
      intro p hp
      have hp := Finset.mem_range.mp hp
      have h1 : pos (M + 1) σ (p + 1) < M + 1 := pos_lt (Finset.mem_range.mpr (by omega))
      have h2 : Adj g (pos (M + 1) σ p) (pos (M + 1) σ (p + 1)) := by
        rw [hpos p (by omega), hpos (p + 1) (by omega)]
        exact chain_iff.mp hc p (by omega)
      unfold gain
      rw [ite_eq_left ⟨h1, h2⟩]
    have hlast : gain g (M + 1) σ M = 0 := by
      unfold gain
      rw [ite_eq_right fun h => by simp [pos] at h]
    rw [Finset.sum_range_succ (gain g (M + 1) σ) M, Finset.sum_congr rfl hterm, hlast,
      Finset.sum_const, Finset.card_range, smul_eq_mul] at hadd
    generalize (M + 1) * (2 * (M + 1)) = Q at hK hadd
    omega

private def inst (g : Graph) : ConsecutiveBlockMinimizationInstance :=
  (3 * g.n, matrix g (3 * g.n), 2 + 3 * g.n * (2 * (3 * g.n - 1)))

private theorem inst_correct {g : Graph} (hs : g.s < g.n) (ht : g.t < g.n) :
    consecutiveBlockMinimizationDec (bitEncode (inst g)) = true ↔
      ∃ p, IsHamPath g.n g.es g.s g.t p := by
  simp only [consecutiveBlockMinimizationDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [path_iff hs ht, ← feasible_iff (g := g) (by omega)]
  refine ⟨fun h => h.2, fun h => ⟨⟨fun row hr => mem_matrix hr, ?_⟩, h⟩⟩
  change 0 < 2 + _
  omega

private theorem reduceHam_shape (x : List Bool) :
    ∃ s t n es, s < n ∧ t < n ∧ reduceHam x = Path.encodeP s t n es := by
  unfold reduceHam
  cases Cslib.CookLevin.decodeCNF x with
  | none => exact ⟨0, 0, 2, [], by omega, by omega, rfl⟩
  | some φ =>
    exact ⟨_, _, _, _, Nat.lt_succ_of_le (hpT_mono (Nat.zero_le _)), Nat.lt_succ_self _, rfl⟩


/-! ### Polynomial-time toolkit -/

open ComplexityTheory Computability Turing Function TM2Program
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)

private theorem polyId : IsPolyTime (fun x : Bits => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyIter {f : Bits → Bits} (hf : IsPolyTime f) (c : ℕ)
    (h : ∀ x, (f x).length ≤ x.length + c) :
    IsPolyTime (fun x => f^[(bitEncode x).length + 1] x) :=
  IsPolyTime.iterate hf (3 * c) fun x => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := h x
    omega

-- Delete one bit of the reserve for each bit emitted.
private def trim (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s
  else delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem trim_run (a b : Bits) (k : ℕ) (hk : a.length ≤ k) :
    afterFrame (trim^[k] (delimit a ++ b)) = b.drop a.length := by
  induction a generalizing b k with
  | nil =>
    rw [iterate_fixed (show trim (delimit [] ++ b) = delimit [] ++ b by simp [trim])]
    simp
  | cons x a ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [iterate_succ_apply, show trim (delimit (x :: a) ++ b) = delimit a ++ b.tail by
        simp [trim], ih _ _ (by simpa using hk)]
      simp

private theorem polyDrop {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (b x).drop (a x).length) := by
  have ht : IsPolyTime trim := polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hi := polyIter ht 1 fun s => by
    have := length_frames s
    unfold trim
    split
    · omega
    simp only [List.length_append, length_delimit, List.length_tail]
    omega
  convert ((polyPack ha hb).comp hi).comp polyAfterFrame using 2 with x
  exact (trim_run _ _ _ (by
    rw [length_bitEncode_bits, List.length_append, length_delimit]
    omega)).symm

private def unary (i : ℕ) : Bits := List.replicate i false

private def collect (f : Bits → Bits) (n : ℕ) (x : Bits) : Bits :=
  (List.range n).flatMap fun i => f (delimit (unary i) ++ x)

-- The state stores a unary countdown, the unchanged context, a reserve and the output.
private def state (c x p a : Bits) : Bits := delimit c ++ (delimit x ++ (delimit p ++ a))

private def step (f : Bits → Bits) (s : Bits) : Bits :=
  let c := firstFrame s
  let x := firstFrame (afterFrame s)
  let p := firstFrame (afterFrame (afterFrame s))
  let a := afterFrame (afterFrame (afterFrame s))
  let y := f (delimit c.tail ++ x)
  if c.isEmpty then s else
    if decide (y.length ≤ p.length) then state c.tail x (p.drop y.length) (y ++ a) else s

private theorem polyStep {f : Bits → Bits} (hf : IsPolyTime f) : IsPolyTime (step f) := by
  have hc := polyFirstFrame.comp polyTail
  have hx := polyAfterFrame.comp polyFirstFrame
  have hp := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have ha := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hy := (polyPack hc hx).comp hf
  exact polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyIte ((polyPair hp hy).comp polyLengthLe)
      (polyPack hc (polyPack hx (polyPack (polyDrop hy hp) (polyAppend hy ha)))) polyId)

private theorem length_step (f : Bits → Bits) (s : Bits) :
    (step f s).length ≤ s.length + 3 := by
  have := length_frames s
  have h₁ := length_frames (afterFrame s)
  have h₂ := length_frames (afterFrame (afterFrame s))
  simp only [step, decide_eq_true_eq]
  split
  · omega
  split
  · simp only [state, List.length_append, length_delimit, List.length_tail, List.length_drop]
    omega
  · omega

private def outPart (s : Bits) := afterFrame (afterFrame (afterFrame s))

private theorem step_run (f : Bits → Bits) (x : Bits) (m : ℕ) (n k : ℕ) (p a : Bits)
    (hf : ∀ i < n, (f (delimit (unary i) ++ x)).length ≤ m)
    (hp : n * m ≤ p.length) (hk : n ≤ k) :
    outPart ((step f)^[k] (state (unary n) x p a)) = collect f n x ++ a := by
  induction n generalizing k p a with
  | zero =>
    rw [iterate_fixed (show step f (state (unary 0) x p a) = state (unary 0) x p a by
      simp [step, state, unary])]
    simp [outPart, state, collect]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      let y := f (delimit (unary n) ++ x)
      have hy : y.length ≤ m := hf n (by omega)
      rw [Nat.succ_mul] at hp
      have h : y.length ≤ p.length := by omega
      have hs : step f (state (unary (n + 1)) x p a) =
          state (unary n) x (p.drop y.length) (y ++ a) := by
        rw [show unary (n + 1) = false :: unary n from List.replicate_succ]
        simp [step, state, ← show y = f (delimit (unary n) ++ x) from rfl, h]
      rw [iterate_succ_apply, hs, ih _ _ _ (fun i hi => hf i (by omega))
        (by rw [List.length_drop]; omega) (by omega)]
      simp [collect, List.range_succ, y]

private theorem polyCollect {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => collect f (firstFrame s).length (afterFrame s)) := by
  obtain ⟨q, hq⟩ := hf.length_bound
  let r := Polynomial.X * q.comp (Polynomial.X + 1)
  have hu : IsPolyTime (fun x : Bits => unary x.length) := by
    simpa [unary] using polySize Polynomial.X
  have hinit := polyPack (polyFirstFrame.comp hu)
    (polyPack polyAfterFrame (polyPack (polySize r) (polyConst [])))
  have hi := polyIter (polyStep hf) 3 (length_step f)
  convert (hinit.comp hi).comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
    using 2 with s
  symm
  have hs := length_frames s
  refine (step_run f (afterFrame s) (q.eval (s.length + 1)) (firstFrame s).length
    _ (unary (r.eval s.length)) [] ?_ ?_ ?_).trans (List.append_nil _)
  · intro i hi
    apply (hq _).trans
    apply TM2Composition.eval_mono
    simp only [List.length_append, length_delimit, unary, List.length_replicate]
    omega
  · simp only [unary, List.length_replicate, r, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one]
    exact Nat.mul_le_mul_right _ (by omega)
  · simp only [length_bitEncode_bits, List.length_append, length_delimit, unary,
      List.length_replicate, comp_apply]
    omega

/-! ### Reading the unary graph format -/

-- Reframe the unary graph as a count followed by a list of pairs of unary words.
private def readBit : Option Bool → Bool → Option Bool × Bits
  | none, true => (none, [true, false])
  | none, false => (some false, [false])
  | some false, true => (some false, [true, true, true, false])
  | some false, false => (some true, [true, false])
  | some true, true => (some true, [true, false])
  | some true, false => (some false, [false])

private def readGraph := scan readBit (fun _ => [])

private def rawPair (e : ℕ × ℕ) : Bits := delimit (unary e.1) ++ unary e.2

private def rawEdges (es : List (ℕ × ℕ)) : Bits := ((es.map rawPair).map delimit).flatten

private theorem readSecond (v : ℕ) (r : Bits) :
    readGraph (some true) (List.replicate v true ++ false :: r) =
      delimit (unary v) ++ readGraph (some false) r := by
  induction v with
  | zero => rfl
  | succ v ih =>
    unfold readGraph unary at *
    simp [List.replicate_succ, scan, readBit, delimit, ih]

private theorem readPair (u v : ℕ) (r : Bits) :
    readGraph (some false) (List.replicate u true ++ false ::
      (List.replicate v true ++ false :: r)) =
      delimit (rawPair (u, v)) ++ readGraph (some false) r := by
  induction u with
  | zero => exact congrArg (fun l => true :: false :: l) (readSecond v r)
  | succ u ih =>
    unfold readGraph rawPair unary at *
    simp [List.replicate_succ, scan, readBit, delimit, ih]

private theorem read_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    readGraph none (encodeE n es) = delimit (unary n) ++ rawEdges es := by
  induction n with
  | zero =>
    suffices h : readGraph (some false) (es.flatMap fun e =>
        List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])) =
        rawEdges es from congrArg (false :: ·) h
    induction es with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨u, v⟩ := e
      simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
      rw [readPair, ih]
      rfl
  | succ n ih =>
    unfold encodeE readGraph unary at *
    simp [List.replicate_succ, scan, readBit, delimit, ih]

private theorem polyNumber : IsPolyTime (fun x : Bits => bitEncode x.length) := by
  let c := PolynomialEncoding.UnaryNat.component false
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨w, U, hr, ho, _⟩ := PolynomialEncoding.UnaryNat.run_raw x.length [] false S
    (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨w, U, by simpa [c, S, PolynomialEncoding.UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

private def equalSize (x y : Bits) : Bool :=
  decide (x.length ≤ y.length) && decide (y.length ≤ x.length)

private theorem polyEqualSize {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => equalSize (a s) (b s)) :=
  IsPolyTime.combine Bool.and ((polyPair hb ha).comp polyLengthLe)
    ((polyPair ha hb).comp polyLengthLe)

private theorem length_unary (i : ℕ) : (unary i).length = i := List.length_replicate

private theorem equalSize_unary (x y : ℕ) : equalSize (unary x) (unary y) = decide (x = y) := by
  rw [Bool.eq_iff_iff]
  simp only [equalSize, length_unary, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h₁, h₂⟩
    omega
  · rintro rfl
    exact ⟨le_rfl, le_rfl⟩


/-! ### Reading the PATH format -/

private def pathStep : Option Bool ⊕ Bool → Bool → (Option Bool ⊕ Bool) × Bits
  | .inr false, true => (.inr false, [true, false])
  | .inr false, false => (.inr true, [false])
  | .inr true, true => (.inr true, [true, false])
  | .inr true, false => (.inl none, [false])
  | .inl q, b => (.inl (readBit q b).1, (readBit q b).2)

private def readPath := scan pathStep (fun _ => []) (.inr false)

private theorem scan_pathStep (q : Option Bool) (x : Bits) :
    scan pathStep (fun _ => []) (.inl q) x = readGraph q x := by
  induction x generalizing q with
  | nil => rfl
  | cons b x ih =>
    simp only [scan, pathStep, ih]
    rfl

private theorem read_encodeP (s t n : ℕ) (es : List (ℕ × ℕ)) :
    readPath (Path.encodeP s t n es) =
      delimit (unary s) ++ (delimit (unary t) ++ (delimit (unary n) ++ rawEdges es)) := by
  have ht : ∀ t : ℕ, scan pathStep (fun _ => []) (.inr true)
      (List.replicate t true ++ false :: encodeE n es) =
      delimit (unary t) ++ (delimit (unary n) ++ rawEdges es) := by
    intro t
    induction t with
    | zero =>
      change [false] ++ scan pathStep (fun _ => []) (.inl none) (encodeE n es) = _
      rw [scan_pathStep, read_encodeE]
      rfl
    | succ t ih =>
      unfold unary at *
      simp [List.replicate_succ, scan, pathStep, delimit, ih]
  have hs : ∀ s : ℕ, scan pathStep (fun _ => []) (.inr false)
      (List.replicate s true ++ false :: (List.replicate t true ++ false :: encodeE n es)) =
      delimit (unary s) ++ (delimit (unary t) ++ (delimit (unary n) ++ rawEdges es)) := by
    intro s
    induction s with
    | zero =>
      change [false] ++ scan pathStep (fun _ => []) (.inr true) _ = _
      rw [ht]
      rfl
    | succ s ih =>
      unfold unary at *
      simp [List.replicate_succ, scan, pathStep, delimit, ih]
  exact hs s

/-! ### Frames and unary arithmetic -/

private def rest : ℕ → Bits → Bits
  | 0, x => x
  | k + 1, x => rest k (afterFrame x)

private def fr (k : ℕ) (x : Bits) : Bits := firstFrame (rest k x)

@[simp] private theorem rest_zero (x : Bits) : rest 0 x = x := rfl

@[simp] private theorem rest_succ (k : ℕ) (a r : Bits) :
    rest (k + 1) (delimit a ++ r) = rest k r := by
  simp [rest]

@[simp] private theorem fr_zero (a r : Bits) : fr 0 (delimit a ++ r) = a := by
  simp [fr]

@[simp] private theorem fr_succ (k : ℕ) (a r : Bits) : fr (k + 1) (delimit a ++ r) = fr k r := by
  simp [fr]

private theorem polyRest (k : ℕ) : IsPolyTime (rest k) := by
  induction k with
  | zero =>
    have h : rest 0 = fun x => x := rfl
    rw [h]
    exact polyId
  | succ k ih =>
    have h : rest (k + 1) = rest k ∘ afterFrame := rfl
    rw [h]
    exact polyAfterFrame.comp ih

private theorem polyFr (k : ℕ) : IsPolyTime (fr k) := (polyRest k).comp polyFirstFrame


private theorem polyLoop {f a b : Bits → Bits} (hf : IsPolyTime f) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun x => collect f (a x).length (b x) := by
  have h := (polyPack ha hb).comp (polyCollect hf)
  simpa only [comp_def, firstFrame_delimit, afterFrame_delimit] using h

private theorem length_collect_const (f : Bits → Bits) (c : Bits) (m : ℕ) (x : Bits)
    (h : ∀ i, f (delimit (unary i) ++ x) = c) : (collect f m x).length = m * c.length := by
  simp [collect, h, List.length_flatMap]


/-! ### Testing arcs -/

private def sameArc (c d : Bits) : Bool :=
  equalSize (firstFrame c) (firstFrame d) && equalSize (afterFrame c) (afterFrame d)

private def hasArc (a b e : Bits) : Bool := anyF sameArc (delimit a ++ b) e

private theorem polyHasArc {a b e : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (he : IsPolyTime e) : IsPolyTime fun x => hasArc (a x) (b x) (e x) := by
  have hu := polyFirstFrame.comp polyFirstFrame
  have hv := polyAfterFrame.comp polyFirstFrame
  have hx := polyFirstFrame.comp polyAfterFrame
  have hy := polyAfterFrame.comp polyAfterFrame
  exact polyAnyF (IsPolyTime.combine Bool.and (polyEqualSize hu hv) (polyEqualSize hx hy))
    (polyPack ha hb) he

private theorem hasArc_eq (u v : ℕ) (es : List (ℕ × ℕ)) :
    hasArc (unary u) (unary v) (rawEdges es) = decide ((u, v) ∈ es) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [hasArc, anyF, rawEdges, undelimitBlocks_flatten_delimit, List.any_eq_true,
    List.mem_map]
  constructor
  · rintro ⟨b, ⟨⟨i, j⟩, he, rfl⟩, h⟩
    simp only [sameArc, rawPair, firstFrame_delimit, afterFrame_delimit, equalSize_unary,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rwa [h.1, h.2]
  · intro h
    exact ⟨_, ⟨_, h, rfl⟩, by simp [sameArc, rawPair, equalSize_unary]⟩


/-! ### Emitting the instance -/

private theorem polyBConst (c : Bool) : IsPolyTime fun _ : Bits => c := by
  cases c
  · exact (polyConst [true]).comp polyIsEmpty
  · exact (polyConst []).comp polyIsEmpty

private def thrice (x : Bits) : Bits := x ++ (x ++ x)

private theorem polyThrice {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun x => thrice (f x) :=
  polyAppend hf (polyAppend hf hf)

private theorem bitEncode_bits (l : List Bool) :
    bitEncode l = l.flatMap fun b => delimit [b] := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.flatMap_cons, ← ih]
    rfl

private theorem bitEncode_rows (L : List (List Bool)) :
    bitEncode L = L.flatMap fun r => delimit (bitEncode r) := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    rw [List.flatMap_cons, ← ih]
    rfl

private theorem range_three {β : Type} (n : ℕ) (h : ℕ → List β) :
    (List.range (3 * n)).flatMap h =
      (List.range n).flatMap fun k => h (3 * k + 0) ++ (h (3 * k + 1) ++ h (3 * k + 2)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, List.range_succ, List.range_succ,
      List.range_succ, List.range_succ]
    simp [List.flatMap_append, ih, List.append_assoc]

private theorem encode_cells (N i j : ℕ) :
    bitEncode (cells N i j) =
      (List.range N).flatMap fun k => delimit [decide (k = i ∨ k = j)] := by
  rw [bitEncode_bits, cells, List.flatMap_map]

-- In a cell context, frame `0` holds the column block `k`; frames `1` and `2` hold `w` and `v`.
private def cellOn (a b r q c : ℕ) (z : Bits) : Bool :=
  (decide (c = r) && equalSize (fr 0 z) (fr a z)) ||
    (decide (c = q) && equalSize (fr 0 z) (fr b z))

private def cellBit (a b r q c : ℕ) (z : Bits) : Bits :=
  if cellOn a b r q c z then [true, true, false] else [true, false, false]

private theorem cellBit_eq {a b r q c : ℕ} {z : Bits} {k va vb : ℕ} (hr : r < 3) (hq : q < 3)
    (hc : c < 3) (h0 : fr 0 z = unary k) (ha : fr a z = unary va) (hb : fr b z = unary vb) :
    cellBit a b r q c z =
      delimit [decide (3 * k + c = 3 * va + r ∨ 3 * k + c = 3 * vb + q)] := by
  have e : decide (3 * k + c = 3 * va + r ∨ 3 * k + c = 3 * vb + q) = cellOn a b r q c z := by
    rw [cellOn, h0, ha, hb, equalSize_unary, equalSize_unary, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true]
    constructor <;> intro h <;> omega
  rw [e, cellBit]
  cases cellOn a b r q c z <;> rfl

private def rowE (a b r q : ℕ) (w : Bits) : Bits :=
  collect (fun z => cellBit a b r q 0 z ++ (cellBit a b r q 1 z ++ cellBit a b r q 2 z))
    (fr 4 w).length w

private def ctx (s t n : ℕ) (es : List (ℕ × ℕ)) : Bits :=
  delimit (unary s) ++ (delimit (unary t) ++ (delimit (unary n) ++ rawEdges es))

private theorem rowE_eq {s t n : ℕ} {es : List (ℕ × ℕ)} {v w a b r q va vb : ℕ} (hr : r < 3)
    (hq : q < 3)
    (ha : ∀ k, fr a (delimit (unary k) ++ (delimit (unary w) ++ (delimit (unary v) ++
      ctx s t n es))) = unary va)
    (hb : ∀ k, fr b (delimit (unary k) ++ (delimit (unary w) ++ (delimit (unary v) ++
      ctx s t n es))) = unary vb) :
    rowE a b r q (delimit (unary w) ++ (delimit (unary v) ++ ctx s t n es)) =
      bitEncode (cells (3 * n) (3 * va + r) (3 * vb + q)) := by
  have hn : (fr 4 (delimit (unary w) ++ (delimit (unary v) ++ ctx s t n es))).length = n := by
    simp [ctx, length_unary]
  rw [rowE, hn, collect, encode_cells, range_three]
  refine List.flatMap_congr fun k _ => ?_
  have h0 : fr 0 (delimit (unary k) ++ (delimit (unary w) ++ (delimit (unary v) ++
      ctx s t n es))) = unary k := fr_zero _ _
  rw [cellBit_eq (c := 0) hr hq (by norm_num) h0 (ha k) (hb k),
    cellBit_eq (c := 1) hr hq (by norm_num) h0 (ha k) (hb k),
    cellBit_eq (c := 2) hr hq (by norm_num) h0 (ha k) (hb k)]

-- In a pair context, frames `0` to `4` hold `w`, `v`, `s`, `t`, `n`, followed by the arcs.
private def arcA (x : Bits) : Bool :=
  hasArc (fr 1 x) (fr 0 x) (rest 5 x) && !equalSize (fr 1 x) (fr 3 x) &&
    !equalSize (fr 0 x) (fr 2 x)

private def arcB (x : Bits) : Bool :=
  hasArc (fr 0 x) (fr 1 x) (rest 5 x) && !equalSize (fr 0 x) (fr 3 x) &&
    !equalSize (fr 1 x) (fr 2 x)

private def adjE (r q : ℕ) (x : Bits) : Bool :=
  ((decide (r = 2 ∧ q = 0) && arcA x) || (decide (r = 0 ∧ q = 2) && arcB x)) ||
    (decide (r + 1 = q ∨ q + 1 = r) && equalSize (fr 0 x) (fr 1 x))

private def pairE (r q : ℕ) (x : Bits) : Bits :=
  if adjE r q x then delimit (rowE 2 1 r q x)
  else delimit (rowE 2 2 r r x) ++ delimit (rowE 1 1 q q x)

private theorem adjE_eq (s t n : ℕ) (es : List (ℕ × ℕ)) (v w r q : ℕ) :
    adjE r q (delimit (unary w) ++ (delimit (unary v) ++ ctx s t n es)) =
      decide (AdjT ⟨s, t, n, es⟩ v r w q) := by
  simp only [adjE, arcA, arcB, ctx, fr_zero, fr_succ, rest_succ, rest_zero, hasArc_eq,
    equalSize_unary]
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp [AdjT, and_assoc, or_assoc]

private theorem pairE_eq {s t n : ℕ} {es : List (ℕ × ℕ)} {v w r q : ℕ} (hv : v < n)
    (hr : r < 3) (hq : q < 3) :
    pairE r q (delimit (unary w) ++ (delimit (unary v) ++ ctx s t n es)) =
      (pairRows ⟨s, t, n, es⟩ (3 * n) (3 * v + r) (3 * w + q)).flatMap
        fun row => delimit (bitEncode row) := by
  have hadj := adj_iff (g := ⟨s, t, n, es⟩) (w := w) hv hr hq
  have h1 : ∀ k, fr 1 (delimit (unary k) ++ (delimit (unary w) ++ (delimit (unary v) ++
      ctx s t n es))) = unary w := fun k => by simp
  have h2 : ∀ k, fr 2 (delimit (unary k) ++ (delimit (unary w) ++ (delimit (unary v) ++
      ctx s t n es))) = unary v := fun k => by simp
  unfold pairE pairRows
  rw [adjE_eq]
  by_cases h : Adj ⟨s, t, n, es⟩ (3 * v + r) (3 * w + q)
  · rw [ite_eq_left (decide_eq_true (hadj.mp h)), ite_eq_left h, rowE_eq hr hq h2 h1]
    simp
  · rw [ite_eq_right (by simpa using fun h' => h (hadj.mpr h')), ite_eq_right h,
      rowE_eq hr hr h2 h2,
      rowE_eq hq hq h1 h1]
    simp

private def rowsE (r : ℕ) (y : Bits) : Bits :=
  collect (fun x => pairE r 0 x ++ (pairE r 1 x ++ pairE r 2 x)) (fr 3 y).length y

private theorem rowsE_eq {s t n : ℕ} {es : List (ℕ × ℕ)} {v r : ℕ} (hv : v < n) (hr : r < 3) :
    rowsE r (delimit (unary v) ++ ctx s t n es) =
      ((List.range (3 * n)).flatMap (pairRows ⟨s, t, n, es⟩ (3 * n) (3 * v + r))).flatMap
        fun row => delimit (bitEncode row) := by
  have hn : (fr 3 (delimit (unary v) ++ ctx s t n es)).length = n := by
    simp [ctx, length_unary]
  rw [List.flatMap_assoc, range_three, rowsE, hn, collect]
  refine List.flatMap_congr fun w _ => ?_
  rw [pairE_eq (q := 0) hv hr (by norm_num), pairE_eq (q := 1) hv hr (by norm_num),
    pairE_eq (q := 2) hv hr (by norm_num)]

private def matE (X : Bits) : Bits :=
  collect (fun y => rowsE 0 y ++ (rowsE 1 y ++ rowsE 2 y)) (fr 2 X).length X

private theorem matE_eq (s t n : ℕ) (es : List (ℕ × ℕ)) :
    matE (ctx s t n es) = bitEncode (matrix ⟨s, t, n, es⟩ (3 * n)) := by
  have hn : (fr 2 (ctx s t n es)).length = n := by
    simp [ctx, length_unary]
  rw [bitEncode_rows, matrix, List.flatMap_assoc, range_three, matE, hn, collect]
  refine List.flatMap_congr fun v hv => ?_
  have hv := List.mem_range.mp hv
  rw [rowsE_eq (r := 0) hv (by norm_num), rowsE_eq (r := 1) hv (by norm_num),
    rowsE_eq (r := 2) hv (by norm_num)]

private def kWord (X : Bits) : Bits :=
  [false, false] ++ collect (fun z => (thrice (fr 3 z)).tail ++ (thrice (fr 3 z)).tail)
    (thrice (fr 2 X)).length X

private def convert (X : Bits) : Bits :=
  delimit (bitEncode (thrice (fr 2 X)).length) ++ (delimit (matE X) ++ bitEncode (kWord X).length)

private theorem convert_eq (s t n : ℕ) (es : List (ℕ × ℕ)) :
    convert (ctx s t n es) = bitEncode (inst ⟨s, t, n, es⟩) := by
  have h3 : (thrice (fr 2 (ctx s t n es))).length = 3 * n := by
    simp [thrice, ctx, length_unary]
    omega
  have ht : (thrice (unary n)).tail.length = 3 * n - 1 := by
    simp [thrice, length_unary]
    omega
  have hk : (kWord (ctx s t n es)).length = 2 + 3 * n * (2 * (3 * n - 1)) := by
    rw [kWord, List.length_append, length_collect_const _
      ((thrice (unary n)).tail ++ (thrice (unary n)).tail) _ _ (fun k => by simp [ctx]), h3,
      List.length_append, ht, ← two_mul]
    rfl
  rw [convert, h3, hk, matE_eq]
  rfl

private theorem polyConvert : IsPolyTime convert := by
  have hcell : ∀ a b r q c, IsPolyTime (cellBit a b r q c) := fun a b r q c =>
    polyIte (IsPolyTime.combine Bool.or
      (IsPolyTime.combine Bool.and (polyBConst _) (polyEqualSize (polyFr 0) (polyFr a)))
      (IsPolyTime.combine Bool.and (polyBConst _) (polyEqualSize (polyFr 0) (polyFr b))))
      (polyConst _) (polyConst _)
  have hrow : ∀ a b r q, IsPolyTime (rowE a b r q) := fun a b r q =>
    polyLoop (polyAppend (hcell a b r q 0) (polyAppend (hcell a b r q 1) (hcell a b r q 2)))
      (polyFr 4) polyId
  have hA : IsPolyTime arcA := IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and
    (polyHasArc (polyFr 1) (polyFr 0) (polyRest 5))
    (polyNotB (polyEqualSize (polyFr 1) (polyFr 3))))
    (polyNotB (polyEqualSize (polyFr 0) (polyFr 2)))
  have hB : IsPolyTime arcB := IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and
    (polyHasArc (polyFr 0) (polyFr 1) (polyRest 5))
    (polyNotB (polyEqualSize (polyFr 0) (polyFr 3))))
    (polyNotB (polyEqualSize (polyFr 1) (polyFr 2)))
  have hadj : ∀ r q, IsPolyTime (adjE r q) := fun r q =>
    IsPolyTime.combine Bool.or (IsPolyTime.combine Bool.or
      (IsPolyTime.combine Bool.and (polyBConst _) hA)
      (IsPolyTime.combine Bool.and (polyBConst _) hB))
      (IsPolyTime.combine Bool.and (polyBConst _) (polyEqualSize (polyFr 0) (polyFr 1)))
  have hpair : ∀ r q, IsPolyTime (pairE r q) := fun r q =>
    polyIte (hadj r q) ((hrow 2 1 r q).comp polyDelimit)
      (polyPack (hrow 2 2 r r) ((hrow 1 1 q q).comp polyDelimit))
  have hrows : ∀ r, IsPolyTime (rowsE r) := fun r =>
    polyLoop (polyAppend (hpair r 0) (polyAppend (hpair r 1) (hpair r 2))) (polyFr 3) polyId
  have hmat : IsPolyTime matE :=
    polyLoop (polyAppend (hrows 0) (polyAppend (hrows 1) (hrows 2))) (polyFr 2) polyId
  have hk : IsPolyTime kWord :=
    polyAppend (polyConst _) (polyLoop (polyAppend ((polyThrice (polyFr 3)).comp polyTail)
      ((polyThrice (polyFr 3)).comp polyTail)) (polyThrice (polyFr 2)) polyId)
  exact polyPack ((polyThrice (polyFr 2)).comp polyNumber) (polyPack hmat (hk.comp polyNumber))

private def fullConv : Bits → Bits := convert ∘ readPath

private theorem polyFullConv : IsPolyTime fullConv :=
  (polyScan pathStep (fun _ => []) (.inr false)).comp polyConvert

private theorem reduction_correct (x : List Bool) :
    Cslib.CookLevin.satDec x = consecutiveBlockMinimizationDec (fullConv (reduceHam x)) := by
  obtain ⟨s, t, n, es, hs, ht, he⟩ := reduceHam_shape x
  rw [satDec_eq_hamPathDec_reduceHam, he, fullConv, Function.comp_apply, read_encodeP,
    show delimit (unary s) ++ (delimit (unary t) ++ (delimit (unary n) ++ rawEdges es)) =
      ctx s t n es from rfl, convert_eq, Bool.eq_iff_iff, hamPathDec_encodeP]
  exact (inst_correct (g := ⟨s, t, n, es⟩) hs ht).symm

end Helpers

/-- **SAT reduces to CONSECUTIVE BLOCK MINIMIZATION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR17]; Kou (1977). -/
public theorem satDec_polyManyOneRed_consecutiveBlockMinimization :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec consecutiveBlockMinimizationDec
    := by
  exact ⟨fullConv ∘ Cslib.Complexity.Karp.reduceHam,
    Cslib.Complexity.Karp.isPolyTime_reduceHam.comp polyFullConv, reduction_correct⟩

end MetaMathlibExt.Complexity.NPComplete.ConsecutiveBlockMinimization
