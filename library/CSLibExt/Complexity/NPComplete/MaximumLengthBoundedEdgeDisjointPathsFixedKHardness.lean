/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedKDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# SAT reduces to MAXIMUM LENGTH-BOUNDED EDGE-DISJOINT PATHS for every fixed `K ≥ 5`

This module proves `satDec_polyManyOneRed_maximumLengthBoundedEdgeDisjointPathsFixedK`. The
reduction and its proof are derived here, for all `K ≥ 5` at once.

The maps `Cslib.Complexity.Karp.reduceCol` and `GraphColoring.Transducer.convF` turn a bit string
into a graph that is 3-colorable exactly when the string encodes a satisfiable formula. The
statement that this graph is 3-colorable is written as a CNF formula, and the instance is built
from that formula. It is laid out in cells, with a row for each variable, one more row for the
clauses and a column for each clause, and it asks for one path for each cell.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedK

open MaximumLengthBoundedDisjointPaths
open MathlibExt.Combinatorics.SimpleGraph.MengerEdgeWanted
open Cslib.Logic.LegacyPL (CNFClause CNF CNFSat)

/-! ### Short walks without a common edge -/

-- There are `J` walks from `s` to `t`, no two with a common edge, each with at most `K` edges.
private def Routes {W : Type} (H : SimpleGraph W) (s t : W) (J K : ℕ) : Prop :=
  ∃ w : Fin J → H.Walk s t, (∀ i j, i ≠ j → ∀ e ∈ (w i).edges, e ∉ (w j).edges) ∧
    ∀ j, (w j).length ≤ K

-- Walks can be carried along a map that is a graph homomorphism and that `g` undoes on the
-- vertices with a neighbor.
private theorem Routes.map {W W' : Type} {H : SimpleGraph W} {H' : SimpleGraph W'} {s t : W}
    {J K : ℕ} (h : Routes H s t J K) (f : W → W') (g : W' → W)
    (hf : ∀ u v, H.Adj u v → H'.Adj (f u) (f v) ∧ g (f u) = u) : Routes H' (f s) (f t) J K := by
  obtain ⟨w, hw, hl⟩ := h
  let F : H →g H' := ⟨f, fun h => (hf _ _ h).1⟩
  have undo (i) : ∀ e ∈ (w i).edges, (e.map f).map g = e := by
    intro e he
    induction e with | _ u v =>
    have h := (w i).adj_of_mem_edges he
    simp [(hf _ _ h).2, (hf _ _ h.symm).2]
  refine ⟨fun j => (w j).map F, fun i j hij e hi hj => ?_, fun j => by simpa using hl j⟩
  rw [SimpleGraph.Walk.edges_map, List.mem_map] at hi hj
  obtain ⟨e₁, h₁, rfl⟩ := hi
  obtain ⟨e₂, h₂, he⟩ := hj
  have : e₂ = e₁ := by rw [← undo i e₁ h₁, ← undo j e₂ h₂]; exact congrArg _ he
  exact hw i j hij e₁ h₁ (this ▸ h₂)

-- Shortening the walks to paths keeps only some of their edges.
private theorem feasible_iff_routes {i : MaximumLengthBoundedDisjointPathsInstance}
    (hs : i.2.2.1 < i.1) (ht : i.2.2.2.1 < i.1) : EdgeDisjointFeasible i ↔
      Routes (Graph i) ⟨i.2.2.1, hs⟩ ⟨i.2.2.2.1, ht⟩ i.2.2.2.2.1 i.2.2.2.2.2 := by
  classical
  constructor
  · rintro ⟨_, _, p, hp, hl⟩
    exact ⟨fun j => (p j).val, hp, hl⟩
  · rintro ⟨w, hw, hl⟩
    refine ⟨hs, ht, fun j => (w j).toPath, fun i j hij e hi hj => ?_, fun j => ?_⟩
    · exact hw i j hij e ((w i).edges_toPath_subset_edges hi) ((w j).edges_toPath_subset_edges hj)
    · exact ((w j).length_bypass_le_length).trans (hl j)

/-! ### The graph of a formula -/

-- All vertices except `s` and `t` lie in cells. The cell in row `x` and column `i` has a line
-- `a x i 1, a x i 2, ...` leaving `s` and a vertex `b x i` next to `t`. In the row of a variable it
-- also has a vertex `v x i σ` for each of the two literals and a vertex `w x i` next to `b x i`.
private inductive V
  | s | t
  | a (x i k : ℕ)
  | v (x i : ℕ) (σ : Bool)
  | w (x i : ℕ)
  | b (x i : ℕ)

-- The column after `i`, in cyclic order.
private def next (m i : ℕ) : ℕ := if i + 1 = m then 0 else i + 1

-- The edges, directed from `s` towards `t`. The rows `x < R` belong to the variables of `φ` and the
-- row `R` to its clauses, which are the columns. Every line has `D` vertices.
private inductive Arc (R D : ℕ) (φ : CNF) : V → V → Prop
  -- The lines.
  | start {x i : ℕ} : x ≤ R → i < φ.length → Arc R D φ .s (.a x i 1)
  | line {x i k : ℕ} : x ≤ R → i < φ.length → 1 ≤ k → k < D →
      Arc R D φ (.a x i k) (.a x i (k + 1))
  -- The line of a clause ends next to the end of the line of every variable in its column.
  | enter {x i : ℕ} : x < R → i < φ.length → Arc R D φ (.a R i D) (.a x i D)
  -- The line of a variable ends next to both literals. From there `false` leads to `t` in the same
  -- column and `true` in the next one.
  | pick {x i : ℕ} {σ : Bool} : x < R → i < φ.length → Arc R D φ (.a x i D) (.v x i σ)
  | stay {x i : ℕ} : x < R → i < φ.length → Arc R D φ (.v x i false) (.w x i)
  | shift {x i : ℕ} : x < R → i < φ.length →
      Arc R D φ (.v x i true) (.w x (next φ.length i))
  | out {x i : ℕ} : x < R → i < φ.length → Arc R D φ (.w x i) (.b x i)
  -- A literal also leads to `t` through the clause of its column, if that clause contains it.
  | lit {x i : ℕ} {σ : Bool} {C : CNFClause} : φ[i]? = some C → (x, σ) ∈ C →
      Arc R D φ (.v x i σ) (.b R i)
  | last {x i : ℕ} : x ≤ R → i < φ.length → Arc R D φ (.b x i) .t

private abbrev gadget (R D : ℕ) (φ : CNF) : SimpleGraph V := SimpleGraph.fromRel (Arc R D φ)

-- The vertex reached after `k` steps from `s` along a line.
private def post (x i k : ℕ) : V := if k = 0 then .s else .a x i k

variable {R D : ℕ} {φ : CNF}

private theorem Arc.adj {u v : V} (h : Arc R D φ u v) : (gadget R D φ).Adj u v :=
  ⟨by rintro rfl; cases h; omega, .inl h⟩

private theorem Arc.asymm {u v : V} (h : Arc R D φ u v) : ¬ Arc R D φ v u := by
  intro h'
  cases h <;> cases h'
  omega

private theorem next_lt {m i : ℕ} (h : i < m) : next m i < m := by
  unfold next; split <;> omega

private theorem next_inj {m i j : ℕ} (h : next m i = next m j) : i = j := by
  unfold next at h; split at h <;> split at h <;> omega

-- What holds in some column and passes from each column to the next one holds in every column.
private theorem around {m i j : ℕ} {P : ℕ → Prop} (h : ∀ i < m, P i → P (next m i)) (hi : i < m)
    (hP : P i) (hj : j < m) : P j := by
  have run (n : ℕ) : P ((i + n) % m) := by
    induction n with
    | zero => rwa [Nat.add_zero, Nat.mod_eq_of_lt hi]
    | succ n ih =>
      have hlt := Nat.mod_lt (i + n) (Nat.zero_lt_of_lt hi)
      have hn : next m ((i + n) % m) = (i + n + 1) % m := by
        rw [← Nat.mod_add_mod (i + n) m 1, next]
        split_ifs with hm
        · rw [hm, Nat.mod_self]
        · exact (Nat.mod_eq_of_lt (by omega)).symm
      exact hn ▸ h _ hlt ih
  have := run (m - i + j)
  rwa [show i + (m - i + j) = j + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj] at this

/-! ### Disjoint short walks satisfy the formula -/

-- A lower bound for the distance from `s`.
private def level (D : ℕ) : V → ℕ
  | .s => 0
  | .a _ _ k => k
  | .v _ _ _ => D + 1
  | .w _ _ | .b _ _ => D + 2
  | .t => D + 3

private theorem level_le {u : V} (p : (gadget R D φ).Walk u .s) : level D u ≤ p.length := by
  have step {u v : V} (h : (gadget R D φ).Adj u v) : level D u ≤ level D v + 1 := by
    obtain ⟨-, h | h⟩ := h <;> cases h <;> simp only [level] <;> omega
  generalize hv : V.s = v at p
  induction p with
  | nil => subst hv; exact Nat.zero_le _
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    exact (step h).trans (Nat.add_le_add_right (ih hv) 1)

-- The first step of a walk that ends at `s`.
private theorem step_back {u : V} (hu : u ≠ .s) {n : ℕ} (q : (gadget R D φ).Walk u .s)
    (hq : q.length ≤ n + 1) : ∃ y, (Arc R D φ u y ∨ Arc R D φ y u) ∧ level D y ≤ n ∧
      s(y, u) ∈ q.edges ∧ ∃ q' : (gadget R D φ).Walk y .s, q'.length ≤ n ∧ q'.edges ⊆ q.edges := by
  cases q with
  | nil => exact absurd rfl hu
  | cons h q =>
    simp only [SimpleGraph.Walk.length_cons, Nat.add_le_add_iff_right] at hq
    exact ⟨_, h.2, (level_le q).trans hq, by simp [Sym2.eq_swap], q, hq, by simp⟩

-- A short walk reaches `t` from some `b x i`. In the row of a variable it leaves the line of
-- column `i` for the literal `false`, or that of the column before `i` for the literal `true`. In
-- the row of the clauses it goes through a literal of the clause in column `i`.
private theorem ends (hD : 1 ≤ D) (p : (gadget R D φ).Walk .s .t) (hp : p.length ≤ D + 4) :
    ∃ x i, x ≤ R ∧ i < φ.length ∧ s(.b x i, .t) ∈ p.edges ∧
      (x < R → ∃ i' σ, i' < φ.length ∧ (i' = i ∧ σ = false ∨ next φ.length i' = i ∧ σ = true) ∧
        s(post x i' (D - 1), .a x i' D) ∈ p.edges ∧ s(.a x i' D, .v x i' σ) ∈ p.edges) ∧
      (x = R → ∃ C, φ[i]? = some C ∧ ∃ l ∈ C, s(.a l.1 i D, .v l.1 i l.2) ∈ p.edges) := by
  -- Follow the walk backwards. At each step `level` rules out the neighbors too far from `s`.
  obtain ⟨y₁, h₁, -, e₁, q₁, n₁, s₁⟩ :=
    step_back (n := D + 3) (by simp) p.reverse (by simpa using hp)
  replace e₁ := List.mem_reverse.mp (p.edges_reverse ▸ e₁)
  replace s₁ : q₁.edges ⊆ p.edges := fun e h => List.mem_reverse.mp (p.edges_reverse ▸ s₁ h)
  rcases h₁ with h₁ | h₁ <;> cases h₁
  rename_i x i hx hi
  obtain ⟨y₂, h₂, l₂, e₂, q₂, n₂, s₂⟩ := step_back (n := D + 2) (by simp) q₁ n₁
  refine ⟨x, i, hx, hi, e₁, fun hxR => ?_, fun hxR => ?_⟩
  · obtain rfl : y₂ = .w x i := by
      rcases h₂ with h | h <;> cases h
      · simp [level] at l₂
      · rfl
      · omega
    obtain ⟨y₃, h₃, l₃, -, q₃, n₃, s₃⟩ := step_back (n := D + 1) (by simp) q₂ n₂
    obtain ⟨i', σ, hi', hσ, rfl⟩ : ∃ i' σ, i' < φ.length ∧
        (i' = i ∧ σ = false ∨ next φ.length i' = i ∧ σ = true) ∧ y₃ = .v x i' σ := by
      rcases h₃ with h | h <;> cases h
      · simp [level] at l₃
      · exact ⟨_, _, hi, .inl ⟨rfl, rfl⟩, rfl⟩
      · exact ⟨_, _, by assumption, .inr ⟨rfl, rfl⟩, rfl⟩
    obtain ⟨y₄, h₄, l₄, e₄, q₄, n₄, s₄⟩ := step_back (n := D) (by simp) q₃ n₃
    obtain rfl : y₄ = .a x i' D := by
      rcases h₄ with h | h <;> cases h <;> first | rfl | (simp [level] at l₄)
    obtain ⟨y₅, h₅, l₅, e₅, -⟩ := step_back (n := D - 1) (by simp) q₄ (by omega)
    obtain rfl : y₅ = post x i' (D - 1) := by
      rcases h₅ with h | h <;> cases h <;> simp [level, post] at l₅ ⊢ <;> omega
    exact ⟨i', σ, hi', hσ, s₁ (s₂ (s₃ (s₄ e₅))), s₁ (s₂ (s₃ e₄))⟩
  · obtain ⟨C, x', σ, hC, hl, rfl⟩ : ∃ C x' σ, φ[i]? = some C ∧ (x', σ) ∈ C ∧
        y₂ = .v x' i σ := by
      rcases h₂ with h | h <;> cases h
      · simp [level] at l₂
      · omega
      · exact ⟨_, _, _, by assumption, by assumption, rfl⟩
    obtain ⟨y₃, h₃, l₃, e₃, -⟩ := step_back (n := D + 1) (by simp) q₂ n₂
    obtain rfl : y₃ = .a x' i D := by
      rcases h₃ with h | h <;> cases h <;> first | rfl | (simp [level] at l₃)
    exact ⟨C, hC, _, hl, s₁ (s₂ e₃)⟩

private theorem sound (hD : 1 ≤ D) (hφ : ∀ C ∈ φ, ∀ l ∈ C, l.1 < R)
    (h : Routes (gadget R D φ) .s .t ((R + 1) * φ.length) (D + 4)) : CNFSat φ := by
  classical
  obtain ⟨w, hw, hlen⟩ := h
  -- Walks with a common edge are the same.
  have same {i j e} (hi : e ∈ (w i).edges) (hj : e ∈ (w j).edges) : i = j := by
    by_contra hne
    exact hw i j hne e hi hj
  choose X I hX hI hlast hrow hclause using fun j => ends hD (w j) (hlen j)
  -- There are as many walks as edges at `t`, so each of these edges is used.
  have onto : ∀ x ≤ R, ∀ i < φ.length, ∃ j, X j = x ∧ I j = i := by
    have inj : Function.Injective fun j => (X j, I j) := by
      intro j j' he
      simp only [Prod.mk.injEq] at he
      exact same (hlast j) (by rw [he.1, he.2]; exact hlast j')
    have himg : Finset.univ.image (fun j => (X j, I j)) =
        Finset.range (R + 1) ×ˢ Finset.range φ.length := by
      apply Finset.eq_of_subset_of_card_le
      · intro p hp
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp
        simp [hX, hI]
      · rw [Finset.card_image_of_injective _ inj]; simp
    intro x hx i hi
    have : (x, i) ∈ Finset.univ.image (fun j => (X j, I j)) := by rw [himg]; simp [hx, hi]
    simpa using this
  -- `T x i`: the walk through `b x i` leaves the line of column `i` for the literal `false`.
  let T x i := ∃ j, X j = x ∧ I j = i ∧ s(.a x i D, .v x i false) ∈ (w j).edges ∧
    s(post x i (D - 1), .a x i D) ∈ (w j).edges
  have pass {x} (hx : x < R) : ∀ i < φ.length, T x i → T x (next φ.length i) := by
    rintro i hi ⟨j, hj, hji, hv, hp⟩
    obtain ⟨j', hj', hji'⟩ := onto x hx.le _ (next_lt hi)
    obtain ⟨i', σ, hi', ⟨rfl, rfl⟩ | ⟨h, rfl⟩, hp', hv'⟩ := hrow j' (hj' ▸ hx)
    · rw [hj', hji'] at hp' hv'
      exact ⟨j', hj', hji', hv', hp'⟩
    · -- Both walks use the last edge of the line of column `i`, so they are the same.
      rw [hji'] at h
      obtain rfl := next_inj h
      rw [hj'] at hp'
      obtain rfl := same hp hp'
      rw [← hji', hji]
      exact ⟨j, hj, hji, hv, hp⟩
  refine ⟨fun x => decide (∃ i < φ.length, T x i), fun C hC => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hC
  obtain ⟨j, hj, rfl⟩ := onto R le_rfl i hi
  obtain ⟨C, hC', l, hl, he⟩ := hclause j hj
  obtain rfl : φ[I j] = C := by simpa [hi] using hC'
  have hx := hφ _ hC l hl
  refine ⟨l.1, l.2, hl, ?_⟩
  by_cases hT : ∃ i < φ.length, T l.1 i
  · refine (decide_eq_true hT).trans ?_
    by_contra hne
    obtain ⟨i₀, hi₀, hT⟩ := hT
    obtain ⟨j', hj', -, hv, -⟩ := around (pass hx) hi₀ hT hi
    rw [show l.2 = false by simpa using Ne.symm hne] at he
    obtain rfl := same he hv
    omega
  · refine (decide_eq_false hT).trans ?_
    by_contra hne
    obtain ⟨j', hj', hji'⟩ := onto l.1 hx.le _ (next_lt hi)
    obtain ⟨i', σ, hi', ⟨rfl, rfl⟩ | ⟨h, rfl⟩, hp', hv'⟩ := hrow j' (hj' ▸ hx)
    · rw [hj'] at hp' hv'
      exact hT ⟨_, hi', j', hj', rfl, hv', hp'⟩
    · rw [hji'] at h
      obtain rfl := next_inj h
      rw [show l.2 = true by simpa using Ne.symm hne] at he
      rw [hj'] at hv'
      obtain rfl := same he hv'
      omega

/-! ### A satisfying assignment gives disjoint short walks -/

-- The edges of the walk along the line in row `x` and column `i`. In the row of a variable it
-- goes on through the literal that `τ` makes false, and in the row of the clauses through the
-- literal `c i`.
private def Own (R D m : ℕ) (τ : ℕ → Bool) (c : ℕ → ℕ × Bool) (x i : ℕ) (e : Sym2 V) : Prop :=
  (∃ k, e = s(post x i k, .a x i (k + 1))) ∨
    if x < R then
      let i' := if τ x then i else next m i
      e ∈ [s(.a x i D, .v x i (!τ x)), s(.v x i (!τ x), .w x i'), s(.w x i', .b x i'),
        s(.b x i', .t)]
    else e ∈ [s(.a R i D, .a (c i).1 i D), s(.a (c i).1 i D, .v (c i).1 i (c i).2),
      s(.v (c i).1 i (c i).2, .b R i), s(.b R i, .t)]

private theorem own_unique {m : ℕ} {τ : ℕ → Bool} {c : ℕ → ℕ × Bool} {x i x' i' : ℕ} {e : Sym2 V}
    (hx : x ≤ R) (hx' : x' ≤ R) (hc : (c i').1 < R ∧ τ (c i').1 = (c i').2)
    (h : Own R D m τ c x i e) (h' : Own R D m τ c x' i' e) : x = x' ∧ i = i' := by
  unfold Own at h h'
  rcases h with ⟨k, rfl⟩ | h <;> rcases h' with ⟨k', h'⟩ | h'
  · unfold post at h'
    split_ifs at h' <;> simp_all; omega
  · unfold post at h'
    split_ifs at h' <;> simp_all; omega
  · subst h'
    unfold post at h
    split_ifs at h <;> simp_all; omega
  · split_ifs at h h' with h₁ h₂ h₃ h₄ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h h' <;>
      rcases h with rfl | rfl | rfl | rfl <;> simp at h'
    all_goals grind [next_inj]

-- The walk along a line, up to its vertex `k + 1`.
private theorem along {x i : ℕ} (hx : x ≤ R) (hi : i < φ.length) : ∀ k < D,
    ∃ p : (gadget R D φ).Walk .s (.a x i (k + 1)), p.length = k + 1 ∧
      ∀ e ∈ p.edges, ∃ k, e = s(post x i k, .a x i (k + 1))
  | 0, _ => ⟨.cons (Arc.start hx hi).adj .nil, rfl, fun e h => ⟨0, by simpa [post] using h⟩⟩
  | k + 1, hk => by
    obtain ⟨p, hp, he⟩ := along hx hi k (by omega)
    refine ⟨p.concat (Arc.line hx hi (by omega) hk).adj, by simp [hp], fun e h => ?_⟩
    rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at h
    exact h.elim (he e) fun h => ⟨k + 1, by simp [h, post]⟩

private theorem complete (hD : 1 ≤ D) (hφ : ∀ C ∈ φ, ∀ l ∈ C, l.1 < R) (h : CNFSat φ) :
    Routes (gadget R D φ) .s .t ((R + 1) * φ.length) (D + 4) := by
  obtain ⟨τ, hτ⟩ := h
  -- Choose a true literal in every clause.
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ × Bool, ∀ i < φ.length, ∃ C, φ[i]? = some C ∧ c i ∈ C ∧
      τ (c i).1 = (c i).2 := by
    have (i : ℕ) : ∃ l, i < φ.length → ∃ C, φ[i]? = some C ∧ l ∈ C ∧ τ l.1 = l.2 := by
      by_cases hi : i < φ.length
      · obtain ⟨x, σ, hl, h⟩ := hτ _ (List.getElem_mem hi)
        exact ⟨(x, σ), fun _ => ⟨_, List.getElem?_eq_getElem hi, hl, h⟩⟩
      · exact ⟨default, fun h => absurd h hi⟩
    choose c hc using this
    exact ⟨c, hc⟩
  have hcR (i) (hi : i < φ.length) : (c i).1 < R ∧ τ (c i).1 = (c i).2 := by
    obtain ⟨C, hC, hl, h⟩ := hc i hi
    exact ⟨hφ C (List.mem_of_getElem? hC) _ hl, h⟩
  have walk (x i) (hx : x ≤ R) (hi : i < φ.length) : ∃ p : (gadget R D φ).Walk .s .t,
      p.length ≤ D + 4 ∧ ∀ e ∈ p.edges, Own R D φ.length τ c x i e := by
    obtain ⟨k, rfl⟩ : ∃ k, D = k + 1 := ⟨D - 1, by omega⟩
    obtain ⟨p, hp, he⟩ := along hx hi k k.lt_succ_self
    -- Four more steps lead from the end of the line to `t`.
    suffices H : ∃ q : (gadget R (k + 1) φ).Walk (.a x i (k + 1)) .t, q.length = 4 ∧
        ∀ e ∈ q.edges, Own R (k + 1) φ.length τ c x i e by
      obtain ⟨q, hq, he'⟩ := H
      refine ⟨p.append q, by simp [hp, hq], fun e h => ?_⟩
      rw [SimpleGraph.Walk.edges_append, List.mem_append] at h
      exact h.elim (fun h => .inl (he e h)) (he' e)
    by_cases hxR : x < R
    · have hv : Arc R (k + 1) φ (.v x i (!τ x)) (.w x (if τ x then i else next φ.length i)) := by
        cases τ x
        · exact .shift hxR hi
        · exact .stay hxR hi
      have hi' : (if τ x then i else next φ.length i) < φ.length := by
        split
        · exact hi
        · exact next_lt hi
      exact ⟨.cons (Arc.pick hxR hi).adj (.cons hv.adj (.cons (Arc.out hxR hi').adj
        (.cons (Arc.last hx hi').adj .nil))), rfl, fun e h => .inr (by simpa [hxR] using h)⟩
    · obtain rfl : x = R := by omega
      obtain ⟨C, hC, hl, -⟩ := hc i hi
      have h := (hcR i hi).1
      exact ⟨.cons (Arc.enter h hi).adj (.cons (Arc.pick h hi).adj (.cons (Arc.lit hC hl).adj
        (.cons (Arc.last hx hi).adj .nil))), rfl, fun e h => .inr (by simpa using h)⟩
  choose p hlen hown using fun j : Fin (R + 1) × Fin φ.length =>
    walk j.1 j.2 (Nat.le_of_lt_succ j.1.isLt) j.2.isLt
  refine ⟨fun j => p (finProdFinEquiv.symm j), fun j j' hne e h h' => hne ?_, fun j => hlen _⟩
  apply finProdFinEquiv.symm.injective
  have := own_unique (Nat.le_of_lt_succ (Fin.isLt _)) (Nat.le_of_lt_succ (Fin.isLt _))
    (hcR _ (Fin.isLt _)) (hown _ e h) (hown _ e h')
  exact Prod.ext (Fin.ext this.1) (Fin.ext this.2)

/-! ### The instance of a formula -/

-- The number of a vertex.
private def code : V → ℕ
  | .s => 0
  | .t => 1
  | .a x i k => 5 * Nat.pair x (Nat.pair i k) + 2
  | .v x i σ => 5 * Nat.pair x (Nat.pair i (if σ then 1 else 0)) + 3
  | .w x i => 5 * Nat.pair x (Nat.pair i 0) + 4
  | .b x i => 5 * Nat.pair x (Nat.pair i 0) + 5

private theorem code_injective : Function.Injective code := by
  have key {r x i k x' i' k' : ℕ}
      (h : 5 * Nat.pair x (Nat.pair i k) + r = 5 * Nat.pair x' (Nat.pair i' k') + r) :
      x = x' ∧ i = i' ∧ k = k' := by simpa using h
  rintro (_ | _ | _ | ⟨x, i, σ⟩ | _ | _) (_ | _ | _ | ⟨x', i', σ'⟩ | _ | _) h <;>
    simp only [code] at h <;>
    first
    | rfl
    | omega
    | (obtain ⟨rfl, rfl, hk⟩ := key h
       first | rfl | (subst hk; rfl) | (cases σ <;> cases σ' <;> first | rfl | simp at hk))

-- The edges that belong to the cell in row `x` and column `i`, the column of the clause `C`.
private def cell (R D m x i : ℕ) (C : CNFClause) : List (V × V) :=
  (.b x i, .t) :: (.s, .a x i 1) ::
    ((List.range (D - 1)).map (fun k => (.a x i (k + 1), .a x i (k + 2))) ++
      if x < R then
        [(.a R i D, .a x i D), (.a x i D, .v x i true), (.a x i D, .v x i false),
          (.v x i false, .w x i), (.v x i true, .w x (next m i)), (.w x i, .b x i)]
      else C.map fun l => (.v l.1 i l.2, .b R i))

private def arcs (R D : ℕ) (φ : CNF) : List (V × V) :=
  (List.range (R + 1)).flatMap fun x => φ.zipIdx.flatMap fun p => cell R D φ.length x p.2 p.1

private theorem mem_arcs {u v : V} : (u, v) ∈ arcs R D φ ↔ Arc R D φ u v := by
  simp only [arcs, cell, List.mem_flatMap, List.mem_range, Prod.exists,
    List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨x, hx, C, i, hC, h⟩
    have hi : i < φ.length := (List.getElem?_eq_some_iff.mp hC).1
    have hx' : x ≤ R := by omega
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩ | h
    · exact .last hx' hi
    · exact .start hx' hi
    · exact .line hx' hi (by omega) (by omega)
    · split_ifs at h with hxR
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [.enter hxR hi, .pick hxR hi, .pick hxR hi, .stay hxR hi, .shift hxR hi,
          .out hxR hi]
      · simp only [List.mem_map, Prod.mk.injEq, Prod.exists] at h
        obtain ⟨x', σ, hl, rfl, rfl⟩ := h
        exact .lit hC hl
  · have at' {i : ℕ} (hi : i < φ.length) : φ[i]? = some φ[i] := List.getElem?_eq_getElem hi
    intro h
    cases h with
    | start hx hi | last hx hi => exact ⟨_, Nat.lt_succ_of_le hx, _, _, at' hi, by simp⟩
    | @line x i k hx hi hk hkD =>
      refine ⟨_, Nat.lt_succ_of_le hx, _, _, at' hi, ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range]
      exact .inr (.inr (.inl ⟨k, by omega, rfl⟩))
    | lit hC hl => exact ⟨R, R.lt_succ_self, _, _, hC, by simpa using hl⟩
    | @pick x i σ hx hi =>
      exact ⟨_, Nat.lt_succ_of_lt hx, _, _, at' hi, by cases σ <;> simp [hx]⟩
    | enter hx hi | stay hx hi | shift hx hi | out hx hi =>
      exact ⟨_, Nat.lt_succ_of_lt hx, _, _, at' hi, by simp [hx]⟩

-- Lists without repetitions stay so when joined, if a key tells the elements of different lists
-- apart.
private theorem nodup_flatMap_of_key {α β κ : Type} {l : List α} {f : α → List β} (g : α → κ)
    (key : β → κ) (hl : (l.map g).Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hk : ∀ a ∈ l, ∀ b ∈ f a, key b = g a) : (l.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨hf, ?_⟩
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hl
  refine hl.imp_of_mem fun ha ha' hne b hb hb' => hne ?_
  rw [← hk _ ha b hb, hk _ ha' b hb']

-- The row and column of the cell that an edge belongs to.
private def place : V × V → ℕ × ℕ
  | (.v _ _ _, .b x i) | (.v x i _, _) | (.w x i, _) | (.b x i, _) | (_, .a x i _)
  | (_, .v x i _) => (x, i)
  | _ => (0, 0)

private theorem nodup_arcs (hφ : ∀ C ∈ φ, C.Nodup) : (arcs R D φ).Nodup := by
  have hplace {x i : ℕ} {C : CNFClause} {e : V × V} (hx : x ≤ R)
      (he : e ∈ cell R D φ.length x i C) : place e = (x, i) := by
    unfold cell at he
    simp only [List.mem_cons, List.mem_append, List.mem_map] at he
    rcases he with rfl | rfl | ⟨k, -, rfl⟩ | he
    · rfl
    · rfl
    · rfl
    · split_ifs at he with h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · obtain ⟨l, -, rfl⟩ := List.mem_map.mp he
        obtain rfl : x = R := by omega
        rfl
  refine nodup_flatMap_of_key id (fun e => (place e).1) (by simp [List.nodup_range]) ?_ ?_
  · intro x hx
    have hx : x ≤ R := Nat.le_of_lt_succ (List.mem_range.mp hx)
    refine nodup_flatMap_of_key Prod.snd (fun e => (place e).2) (by simp [List.nodup_range'])
      ?_ fun p _ e he => by rw [hplace hx he]
    rintro ⟨C, i⟩ hp
    have hC := hφ C (List.fst_mem_of_mem_zipIdx hp)
    have hline : ((List.range (D - 1)).map fun k =>
        ((.a x i (k + 1), .a x i (k + 2)) : V × V)).Nodup :=
      List.nodup_range.map fun k k' h => by simpa using h
    have hlits : (C.map fun l => ((.v l.1 i l.2, .b R i) : V × V)).Nodup :=
      hC.map fun l l' h => by simpa [Prod.ext_iff] using h
    unfold cell
    split_ifs with h
    · refine List.nodup_cons.mpr ⟨by simp, List.nodup_cons.mpr ⟨by simp,
        hline.append (by simp) fun e he he' => ?_⟩⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
      simp at he'
      omega
    · refine List.nodup_cons.mpr ⟨by simp, List.nodup_cons.mpr ⟨by simp,
        hline.append hlits fun e he he' => ?_⟩⟩
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp he
      obtain ⟨l, -, h⟩ := List.mem_map.mp he'
      cases h
  · intro x hx e he
    obtain ⟨p, -, he⟩ := List.mem_flatMap.mp he
    rw [hplace (Nat.le_of_lt_succ (List.mem_range.mp hx)) he, id]

-- The instance of `φ`, whose variables are below `R`, for the bound `D + 4`.
private def inst (R D : ℕ) (φ : CNF) : FixedBoundInstance :=
  ((R + 1) * φ.length + (5 * Nat.pair R (Nat.pair φ.length D) + 6),
    (arcs R D φ).map (Prod.map code code), 0, 1, (R + 1) * φ.length)

-- The vertices in range.
private def Near (R D m : ℕ) : V → Prop
  | .s | .t => True
  | .a x i k => x ≤ R ∧ i ≤ m ∧ k ≤ D
  | .v x i _ | .w x i | .b x i => x ≤ R ∧ i ≤ m

private theorem Near.code_lt (hD : 1 ≤ D) {m : ℕ} {u : V} (h : Near R D m u) :
    code u < 5 * Nat.pair R (Nat.pair m D) + 6 := by
  have mono {a b c d : ℕ} (h : a ≤ c) (h' : b ≤ d) : Nat.pair a b ≤ Nat.pair c d :=
    ((StrictMono.monotone fun _ _ => Nat.pair_lt_pair_left b) h).trans
      ((StrictMono.monotone fun _ _ => Nat.pair_lt_pair_right c) h')
  cases u with
  | s | t => simp [code]
  | a x i k => have := mono h.1 (mono h.2.1 h.2.2); simp only [code]; omega
  | v x i σ =>
    have := mono h.1 (mono h.2 (show (if σ then 1 else 0) ≤ D by split <;> omega))
    simp only [code]; omega
  | w x i | b x i => have := mono h.1 (mono h.2 D.zero_le); simp only [code]; omega

private theorem Arc.near (hD : 1 ≤ D) (hφ : ∀ C ∈ φ, ∀ l ∈ C, l.1 < R) {u v : V}
    (h : Arc R D φ u v) : Near R D φ.length u ∧ Near R D φ.length v := by
  cases h with
  | shift hx hi => have := next_lt hi; simp only [Near]; omega
  | lit hC hl =>
    have := hφ _ (List.mem_of_getElem? hC) _ hl
    have := (List.getElem?_eq_some_iff.mp hC).1
    simp only [Near]; omega
  | _ => simp only [Near, true_and, and_true]; omega

private theorem inst_iff (hD : 1 ≤ D) (h0 : φ ≠ []) (hφ : ∀ C ∈ φ, C.Nodup ∧ ∀ l ∈ C, l.1 < R) :
    WellFormed (withBound (inst R D φ) (D + 4)) ∧
      EdgeDisjointFeasible (withBound (inst R D φ) (D + 4)) ↔ CNFSat φ := by
  have hR : ∀ C ∈ φ, ∀ l ∈ C, l.1 < R := fun C hC => (hφ C hC).2
  let N := (inst R D φ).1
  have mem {p q : ℕ} :
      (p, q) ∈ (inst R D φ).2.1 ↔ ∃ u v, Arc R D φ u v ∧ code u = p ∧ code v = q := by
    simp [inst, Prod.exists, mem_arcs]
  have lt {u v : V} (h : Arc R D φ u v) : code u < N ∧ code v < N := by
    obtain ⟨hu, hv⟩ := h.near hD hR
    have := hu.code_lt hD
    have := hv.code_lt hD
    simp only [N, inst]
    omega
  have hwf : WellFormed (withBound (inst R D φ) (D + 4)) := by
    have h₁ := Nat.right_le_pair φ.length D
    have h₂ := Nat.right_le_pair R (Nat.pair φ.length D)
    refine ⟨⟨(nodup_arcs fun C hC => (hφ C hC).1).map (code_injective.prodMap code_injective),
      ?_⟩, ?_, ?_, zero_ne_one, Nat.mul_pos R.succ_pos (List.length_pos_iff.mpr h0), ?_, ?_, ?_⟩
    · rintro ⟨p, q⟩ hpq
      obtain ⟨u, v, h, rfl, rfl⟩ := mem.mp hpq
      refine ⟨(lt h).1, (lt h).2, code_injective.ne h.adj.ne, fun h' => ?_⟩
      obtain ⟨v', u', h', hv, hu⟩ := mem.mp h'
      rw [code_injective hv, code_injective hu] at h'
      exact h.asymm h'
    all_goals simp only [inst]; omega
  rw [and_iff_right hwf, feasible_iff_routes hwf.2.1 hwf.2.2.1]
  have hadj {p q : Fin N} (h : (Graph (withBound (inst R D φ) (D + 4))).Adj p q) :
      ∃ u v, (gadget R D φ).Adj u v ∧ code u = p ∧ code v = q := by
    rcases h.2 with h | h <;> obtain ⟨u, v, h, hu, hv⟩ := mem.mp h
    · exact ⟨u, v, h.adj, hu, hv⟩
    · exact ⟨v, u, h.adj.symm, hv, hu⟩
  -- The two graphs are the same up to the numbering of the vertices and isolated vertices.
  let f (u : V) : Fin N := ⟨code u % N, Nat.mod_lt _ (Nat.zero_lt_of_lt hwf.2.1)⟩
  have : Nonempty V := ⟨.s⟩
  let g (p : Fin N) : V := Function.invFun code p
  have hg (u : V) : Function.invFun code (code u) = u :=
    Function.leftInverse_invFun code_injective u
  have hf {u : V} (h : code u < N) : f u = ⟨code u, h⟩ := Fin.ext (Nat.mod_eq_of_lt h)
  constructor
  · intro h
    refine sound hD hR ?_
    have h := h.map (H' := gadget R D φ) g f fun p q h => by
      obtain ⟨u, v, h, hu, hv⟩ := hadj h
      have hp : g p = u := by simp only [g, ← hu, hg]
      have hq : g q = v := by simp only [g, ← hv, hg]
      rw [hp, hq]
      exact ⟨h, (hf (hu ▸ p.isLt)).trans (Fin.ext hu)⟩
    rwa [show g ⟨_, hwf.2.1⟩ = .s from hg .s, show g ⟨_, hwf.2.2.1⟩ = .t from hg .t] at h
  · intro h
    have h := (complete hD hR h).map (H' := Graph (withBound (inst R D φ) (D + 4))) f g
      fun u v h => by
        have hlt : code u < N ∧ code v < N := h.2.elim lt fun h => (lt h).symm
        rw [hf hlt.1, hf hlt.2]
        refine ⟨⟨fun h' => h.1 (code_injective (congrArg Fin.val h')), h.2.imp ?_ ?_⟩, hg u⟩
        · exact fun h => mem.mpr ⟨u, v, h, rfl, rfl⟩
        · exact fun h => mem.mpr ⟨v, u, h, rfl, rfl⟩
    rwa [hf (u := .s) hwf.2.1, hf (u := .t) hwf.2.2.1] at h

/-! ### A formula for 3-colorability -/

open Cslib.Complexity.Karp

-- The variable `3 * u + c` says that `u` may have the color `c`: no edge has a common color at
-- its ends, and every vertex below `n` has a color.
private def colorings (n : ℕ) (es : List (ℕ × ℕ)) : CNF :=
  (es.flatMap fun e => (List.range 3).map fun c => [(3 * e.1 + c, false), (3 * e.2 + c, false)]) ++
    (List.range n).map fun u => (List.range 3).map fun c => (3 * u + c, true)

private theorem colorings_iff {n : ℕ} {es : List (ℕ × ℕ)} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    CNFSat (colorings n es) ↔ ∃ f, ColProper f es := by
  constructor
  · rintro ⟨τ, hτ⟩
    have h (u : ℕ) : ∃ c : Fin 3, u < n → τ (3 * u + c) = true := by
      by_cases hu : u < n
      · obtain ⟨y, σ, hl, h⟩ := hτ _ (List.mem_append_right _
          (List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩))
        obtain ⟨c, hc, he⟩ := List.mem_map.mp hl
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨⟨c, List.mem_range.mp hc⟩, fun _ => h⟩
      · exact ⟨0, fun h => absurd h hu⟩
    choose f hf using h
    refine ⟨f, fun e he hne => ?_⟩
    obtain ⟨y, σ, hl, h⟩ := hτ _ (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨e, he, List.mem_map.mpr ⟨f e.1, List.mem_range.mpr (f e.1).isLt, rfl⟩⟩))
    have h₁ := hf e.1 (hb e he).1
    have h₂ := hf e.2 (hb e he).2
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hl
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  · rintro ⟨f, hf⟩
    have hdiv (u c : ℕ) (hc : c < 3) : (3 * u + c) % 3 = c ∧ (3 * u + c) / 3 = u := by omega
    refine ⟨fun y => decide (y % 3 = f (y / 3)), fun C hC => ?_⟩
    rcases List.mem_append.mp hC with hC | hC
    · obtain ⟨e, he, hC⟩ := List.mem_flatMap.mp hC
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
      obtain ⟨h₁, h₂⟩ := hdiv e.1 c (List.mem_range.mp hc)
      obtain ⟨h₃, h₄⟩ := hdiv e.2 c (List.mem_range.mp hc)
      by_cases h : c = f e.1
      · refine ⟨_, _, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        simp only [h₃, h₄, decide_eq_false_iff_not]
        exact fun h' => hf e he (Fin.ext (h.symm.trans h'))
      · exact ⟨_, _, List.mem_cons_self, by simp [h₁, h₂, h]⟩
    · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hC
      obtain ⟨h₁, h₂⟩ := hdiv u (f u) (f u).isLt
      exact ⟨_, _, List.mem_map.mpr ⟨_, List.mem_range.mpr (f u).isLt, rfl⟩, by simp [h₁, h₂]⟩

private theorem colorings_good {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    ∀ C ∈ colorings n es, C.Nodup ∧ ∀ l ∈ C, l.1 < 3 * n := by
  intro C hC
  rcases List.mem_append.mp hC with hC | hC
  · obtain ⟨e, he, hC⟩ := List.mem_flatMap.mp hC
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
    have := List.mem_range.mp hc
    have := hb e he
    simp; omega
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hC
    have := List.mem_range.mp hu
    refine ⟨List.nodup_range.map fun c c' h => by simpa using h, fun l hl => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
    have := List.mem_range.mp hc
    simp only; omega

/-! ### Polynomial time -/

open MetaMathlibExt BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding
open PolyRaw (pair fst snd snd_fst snd_snd natAdd natMul const cons append listMap listFlatMap)

section

variable {γ : Type} [BitstringEncoding γ]

private theorem polyNum (r : ℕ) {x i k : γ → ℕ} (hx : PolyRaw x) (hi : PolyRaw i)
    (hk : PolyRaw k) : PolyRaw fun a => 5 * Nat.pair (x a) (Nat.pair (i a) (k a)) + r := by
  have hp {f g : γ → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw fun a => Nat.pair (f a) (g a) := by
    refine (PolyRaw.ite ((pair hf hg).comp PolyRaw.natLt) (natAdd (natMul hg hg) hf)
      (natAdd (natAdd (natMul hf hf) hf) hg)).congr fun a => ?_
    simp [Nat.pair]
  exact natAdd (natMul (const 5) (hp hx (hp hi hk))) (const r)

private theorem polyCell (D : ℕ) {R m x i : γ → ℕ} {C : γ → CNFClause} (hR : PolyRaw R)
    (hm : PolyRaw m) (hx : PolyRaw x) (hi : PolyRaw i) (hC : PolyRaw C) :
    PolyRaw fun a => (cell (R a) D (m a) (x a) (i a) (C a)).map (Prod.map code code) := by
  have hD := const (α := γ) D
  have h0 := const (α := γ) 0
  have h1 := const (α := γ) 1
  have hn : PolyRaw fun a => next (m a) (i a) :=
    (PolyRaw.ite ((pair (hi.comp PolyRaw.succ) hm).comp PolyRaw.natEq) h0
      (hi.comp PolyRaw.succ)).congr fun a => by simp [next]
  have hline : PolyRaw fun a => (List.range (D - 1)).map fun k =>
      (code (.a (x a) (i a) (k + 1)), code (.a (x a) (i a) (k + 2))) :=
    listMap (f := fun a k => (code (.a (x a) (i a) (k + 1)), code (.a (x a) (i a) (k + 2))))
      (const _) (pair (polyNum 2 (fst.comp hx) (fst.comp hi) (natAdd snd (const 1)))
        (polyNum 2 (fst.comp hx) (fst.comp hi) (natAdd snd (const 2))))
  have hlits : PolyRaw fun a => (C a).map fun l =>
      (code (.v l.1 (i a) l.2), code (.b (R a) (i a))) :=
    listMap (f := fun a l => (code (.v l.1 (i a) l.2), code (.b (R a) (i a)))) hC
      (pair (polyNum 3 snd_fst (fst.comp hi) (PolyRaw.ite snd_snd (const 1) (const 0)))
        (polyNum 5 (fst.comp hR) (fst.comp hi) (const 0)))
  have ha := polyNum 2 hx hi hD
  have hv := polyNum 3 hx hi h0
  have hv' := polyNum 3 hx hi h1
  have hrow := cons (pair (polyNum 2 hR hi hD) ha) (cons (pair ha hv') (cons (pair ha hv)
    (cons (pair hv (polyNum 4 hx hi h0)) (cons (pair hv' (polyNum 4 hx hn h0))
      (PolyRaw.singleton (pair (polyNum 4 hx hi h0) (polyNum 5 hx hi h0)))))))
  refine (cons (pair (polyNum 5 hx hi h0) h1) (cons (pair h0 (polyNum 2 hx hi h1))
    (append hline (PolyRaw.ite ((pair hx hR).comp PolyRaw.natLt) hrow hlits)))).congr fun a => ?_
  by_cases h : x a < R a <;> simp [cell, code, h, Function.comp_def]

private theorem polyArcs (D : ℕ) {R : γ → ℕ} {φ : γ → CNF} (hR : PolyRaw R) (hφ : PolyRaw φ)
    (hX : PolyRaw fun a => List.range (R a + 1)) :
    PolyRaw fun a => (arcs (R a) D (φ a)).map (Prod.map code code) := by
  have hc : PolyRaw fun q : (γ × ℕ) × (CNFClause × ℕ) =>
      (cell (R q.1.1) D (φ q.1.1).length q.1.2 q.2.2 q.2.1).map (Prod.map code code) :=
    have ha : PolyRaw fun q : (γ × ℕ) × (CNFClause × ℕ) => q.1.1 := fst.comp fst
    polyCell D (ha.comp hR) ((ha.comp hφ).comp PolyRaw.length) (fst.comp snd) snd_snd snd_fst
  have hrow := PolyRaw.listFlatMapIdx (h := fun q : γ × ℕ => φ q.1)
    (f := fun q p => (cell (R q.1) D (φ q.1).length q.2 p.2 p.1).map (Prod.map code code))
    (fst.comp hφ) hc
  refine (listFlatMap (f := fun a x => (φ a).zipIdx.flatMap fun p =>
    (cell (R a) D (φ a).length x p.2 p.1).map (Prod.map code code)) hX hrow).congr fun a => ?_
  simp [arcs, List.map_flatMap]

end

private theorem polyColorings :
    PolyRaw fun q : List Bool × List (ℕ × ℕ) => colorings q.1.length q.2 := by
  have num {α : Type} [BitstringEncoding α] {u c : α → ℕ} (hu : PolyRaw u) (hc : PolyRaw c) :
      PolyRaw fun a => 3 * u a + c a := natAdd (natMul (const 3) hu) hc
  have hE : PolyRaw fun e : ℕ × ℕ =>
      (List.range 3).map fun c => [(3 * e.1 + c, false), (3 * e.2 + c, false)] :=
    listMap (f := fun (e : ℕ × ℕ) c => [(3 * e.1 + c, false), (3 * e.2 + c, false)]) (const _)
      (cons (pair (num (fst.comp fst) snd) (const false))
        (PolyRaw.singleton (pair (num (fst.comp snd) snd) (const false))))
  have hU : PolyRaw fun u : ℕ => (List.range 3).map fun c => (3 * u + c, true) :=
    listMap (f := fun (u : ℕ) c => (3 * u + c, true)) (const _) (pair (num fst snd) (const true))
  have h₁ : PolyRaw fun q : List Bool × List (ℕ × ℕ) => q.2.flatMap fun e =>
      (List.range 3).map fun c => [(3 * e.1 + c, false), (3 * e.2 + c, false)] :=
    listFlatMap snd (snd.comp hE)
  have h₂ : PolyRaw fun q : List Bool × List (ℕ × ℕ) => (List.range q.1.length).map fun u =>
      (List.range 3).map fun c => (3 * u + c, true) :=
    listMap (fst.comp PolyRaw.rangeLength) (snd.comp hU)
  exact append h₁ h₂

open GraphColoring (GraphColoringInstance graphColoringDec)

-- The bit string only supplies, in unary, a bound for the vertices with an edge: the number of
-- vertices in an instance of GRAPH COLORING is in binary.
private theorem polyInst (D : ℕ) : PolyRaw fun q : List Bool × GraphColoringInstance =>
    inst (3 * q.1.length) D (colorings q.1.length q.2.2.1) := by
  have hR : PolyRaw fun q : List Bool × GraphColoringInstance => 3 * q.1.length :=
    natMul (const 3) (fst.comp PolyRaw.length)
  have hφ : PolyRaw fun q : List Bool × GraphColoringInstance => colorings q.1.length q.2.2.1 :=
    (pair fst (snd.comp snd_fst)).comp polyColorings
  have hX : PolyRaw fun q : List Bool × GraphColoringInstance =>
      List.range (3 * q.1.length + 1) :=
    ((cons (const true) (append (append fst fst) fst)).comp PolyRaw.rangeLength).congr
      fun q => by congr 1; simp; omega
  have hm := hφ.comp PolyRaw.length
  have hJ := natMul (natAdd hR (const 1)) hm
  exact pair (natAdd hJ (polyNum 6 hR hm (const D))) (pair (polyArcs D hR hφ hX)
    (pair (const 0) (pair (const 1) hJ)))

/-! ### The reduction -/

open GraphColoring.Hardness GraphColoring.Transducer
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyPack length_bitEncode_bits)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

-- The code of a graph is longer than its numbers of vertices and edges together.
private theorem size_lt (n : ℕ) (es : List (ℕ × ℕ)) : n + es.length < (encodeE n es).length := by
  have h := List.length_le_sum_of_one_le (es.map fun e => e.1 + (e.2 + (0 + 1) + 1)) fun i hi => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hi
    omega
  rw [List.length_map] at h
  simpa [encodeE, List.length_flatMap] using Nat.lt_succ_of_le h

/-- **SAT reduces to MAXIMUM LENGTH-BOUNDED EDGE-DISJOINT PATHS for every fixed `K ≥ 5`.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND41], comment; Itai, Perl, and
Shiloach (1982). -/
public theorem satDec_polyManyOneRed_maximumLengthBoundedEdgeDisjointPathsFixedK (K : ℕ)
    (hK : 5 ≤ K) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (fixedBoundDec K) := by
  obtain ⟨D, rfl⟩ : ∃ D, K = D + 4 := ⟨K - 4, by omega⟩
  obtain ⟨F, hF, henc⟩ := polyInst D
  have hy := isPolyTime_reduceCol
  refine ⟨fun x => F (delimit (bitEncode (bitEncode (reduceCol x))) ++ convF (reduceCol x)),
    (polyPack ((hy.comp polyEncode).comp polyEncode) (hy.comp isPolyTime_convF)).comp hF,
    fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hw := wellFormed_target (n := n) (es := es) fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hn := size_lt n es
  have hU := length_bitEncode_bits (encodeE n es)
  generalize hUdef : bitEncode (encodeE n es) = U at hU
  have hgad : ∀ e ∈ gad n es, e.1 < U.length ∧ e.2 < U.length ∧ e.1 ≠ e.2 := fun e he => by
    have h := hw.2 e he
    simp only [target] at h
    omega
  have hne : colorings U.length (gad n es) ≠ [] := by
    refine List.append_ne_nil_of_right_ne_nil _ ?_
    simp only [ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
    omega
  have he : F (delimit (bitEncode U) ++ bitEncode (target n es)) =
      bitEncode (inst (3 * U.length) D (colorings U.length (gad n es))) := henc (U, target n es)
  dsimp only
  rw [satDec_eq_col3Dec_reduceCol, hx, convF_encodeE, ← graphColoringDec_target hb, hUdef, he,
    Bool.eq_iff_iff]
  simp only [graphColoringDec, fixedBoundDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [inst_iff (by omega) hne (colorings_good hgad),
    colorings_iff fun e he => ⟨(hgad e he).1, (hgad e he).2.1⟩, and_iff_right hw]
  exact colorable_iff_exists_colProper fun e he =>
    ⟨(hw.2 e he).1, (hw.2 e he).2.1, (hw.2 e he).2.2.1⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedK
