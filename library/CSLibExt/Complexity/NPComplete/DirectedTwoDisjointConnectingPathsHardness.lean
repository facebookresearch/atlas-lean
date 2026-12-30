/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# DIRECTED DISJOINT CONNECTING PATHS with `k = 2` is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND40] DISJOINT CONNECTING PATHS,
p. 217 (the problem; its comment records that the directed version is NP-complete in general);
S. Fortune, J. Hopcroft, and J. Wyllie, "The directed subgraph homeomorphism problem",
Theoretical Computer Science 10 (1980), 111-121, doi:10.1016/0304-3975(80)90009-2 (the
directed problem is NP-complete already for two pairs).
-/
module

public import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Cslib.Foundations.Data.List.IsChainFromTo

/-!
# DIRECTED DISJOINT CONNECTING PATHS with `k = 2` is NP-complete

INSTANCE: a directed graph `G = (V, A)` and two disjoint vertex pairs `(s₁, t₁)`, `(s₂, t₂)`.
QUESTION: does `G` contain two vertex-disjoint directed paths, one from `s₁` to `t₁` and one
from `s₂` to `t₂`?

This is DISJOINT CONNECTING PATHS ([ND40]) for directed graphs, with the number of pairs fixed
at `k = 2`. The vertices are `0, ..., n - 1` and the arcs are a list of ordered pairs without
repetitions or loops, as in the sibling `DirectedDisjointPathsWanted.lean` (the directed
problem with any number of pairs). "Disjoint vertex pairs" means that the four vertices
`s₁, t₁, s₂, t₂` are pairwise distinct. A directed path from `s` to `t` is a list of pairwise
distinct vertices that starts at `s`, ends at `t`, and has an arc from each vertex to the next
(`List.IsChain`); two paths are vertex-disjoint when their vertex lists are disjoint.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Of the two halves of NP-completeness described in `WantedExt/README.md`, the module states the
polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`). `directedTwoDisjointConnectingPaths_mem_NP` is proved in
`CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPaths

open BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)
open Relation (ReflTransGen)

variable {C : List (ℕ × ℕ)} {m : ℕ}

/-! ### The network of a list of conflicts -/

/-- A vertex: its kind, its side, its row or hub, and its level. -/
private abbrev Vertex := ℕ × Bool × ℕ × ℕ

private abbrev down (k : ℕ) : Vertex := (0, false, 0, k)
private abbrev up (k : ℕ) : Vertex := (0, true, 0, k)
private abbrev leave (s : Bool) (k : ℕ) : Vertex := (1, s, 0, k)
private abbrev enter (s : Bool) (k : ℕ) : Vertex := (2, s, 0, k)
private abbrev cross (s : Bool) (k : ℕ) : Vertex := (3, s, 0, k)
private abbrev hub (i : ℕ) : Vertex := (4, false, i, 0)
private abbrev cell (r k : ℕ) : Vertex := (4, true, r, k)

/-- The row on side `s` of the conflict `C[k]`. -/
private def side (C : List (ℕ × ℕ)) (s : Bool) (k : ℕ) : ℕ :=
  if s then (C.getD k (0, 0)).2 else (C.getD k (0, 0)).1

private theorem side_eq (s : Bool) {k : ℕ} (hk : k < C.length) :
    side C s k = if s then C[k].2 else C[k].1 := by
  rw [side, List.getD_eq_getElem _ _ hk]

private theorem eq_of_side_eq {s s' : Bool} {k : ℕ} (hk : k < C.length) (hne : C[k].1 ≠ C[k].2)
    (h : side C s k = side C s' k) : s = s' := by
  rw [side_eq _ hk, side_eq _ hk] at h
  cases s <;> cases s' <;> simp_all

/-- The heads of the arcs that leave a vertex, for a list `C` of conflicts, each a pair of rows.

* Level `k < |C|` is a switch for `C[k]`, with a channel `enter s k → leave s k` on each side `s`.
  The first path descends by `down (k + 1) → leave s k → cross s k → down k` and the second one
  climbs by `up k → cross (!s) k → enter s k → up (k + 1)`, with the same `s`: they close the
  channel on side `s` and leave the other one free.
* From `up |C|` the second path goes on to `hub 0` and visits the hubs in turn. Between `hub i` and
  `hub (i + 1)` it passes all levels along the cells of one of the rows `3 * i`, `3 * i + 1` and
  `3 * i + 2`. At level `k` it takes the channel on the side of `C[k]` that names its row, if there
  is one.

The switch is the one of `EvenLengthPath.Internal.Construction`, which credits Fortune, Hopcroft,
and Wyllie (1978) for it, without the vertices that adjust parity. -/
private def out (C : List (ℕ × ℕ)) : Vertex → List Vertex
  | (t, s, r, k) =>
    if t = 0 then
      if s then
        if k < C.length then [(3, false, r, k), (3, true, r, k)] else [hub 0]
      else if k = 0 then [] else [(1, false, r, k - 1), (1, true, r, k - 1)]
    else if t = 1 then [(3, s, r, k), cell (side C s k) (k + 1)]
    else if t = 2 then [(1, s, r, k), (0, true, r, k + 1)]
    else if t = 3 then [(0, false, r, k), (2, !s, r, k)]
    else if s then
      if k < C.length then
        if r = side C false k then [enter false k]
        else if r = side C true k then [enter true k]
        else [cell r (k + 1)]
      else [hub (r / 3 + 1)]
    else [cell (3 * r) 0, cell (3 * r + 1) 0, cell (3 * r + 2) 0]

private theorem eq_of_down_mem_out {x : Vertex} {k : ℕ} (h : down k ∈ out C x) :
    ∃ s, x = cross s k := by
  obtain ⟨t, s, r, i⟩ := x
  simp only [out] at h
  split_ifs at h <;> simp_all

private theorem eq_of_cross_mem_out {x : Vertex} {s : Bool} {k : ℕ} (h : cross s k ∈ out C x) :
    x = up k ∨ x = leave s k := by
  obtain ⟨t, s, r, i⟩ := x
  simp only [out] at h
  split_ifs at h <;> simp_all; omega

private theorem eq_of_leave_mem_out {x : Vertex} {s : Bool} {k : ℕ} (h : leave s k ∈ out C x) :
    x = down (k + 1) ∨ x = enter s k := by
  obtain ⟨t, s, r, i⟩ := x
  simp only [out] at h
  split_ifs at h <;> simp_all; omega

private theorem eq_of_mem_out_up {y : Vertex} {k : ℕ} (hk : k < C.length)
    (h : y ∈ out C (up k)) : ∃ s, y = cross s k := by
  simpa [out, hk] using h

private theorem eq_of_mem_out_cross {y : Vertex} {s : Bool} {k : ℕ} (h : y ∈ out C (cross s k)) :
    y = down k ∨ y = enter (!s) k := by
  simpa [out] using h

private theorem eq_of_mem_out_enter {y : Vertex} {s : Bool} {k : ℕ} (h : y ∈ out C (enter s k)) :
    y = leave s k ∨ y = up (k + 1) := by
  simpa [out] using h

private theorem eq_of_mem_out_leave {y : Vertex} {s : Bool} {k : ℕ} (h : y ∈ out C (leave s k)) :
    y = cross s k ∨ y = cell (side C s k) (k + 1) := by
  simpa [out] using h

private theorem eq_of_mem_out_cell {y : Vertex} {r k : ℕ} (hk : k < C.length)
    (h : y ∈ out C (cell r k)) : (∃ s, side C s k = r ∧ y = enter s k) ∨
      (∀ s, side C s k ≠ r) ∧ y = cell r (k + 1) := by
  by_cases h₀ : r = side C false k
  · exact .inl ⟨false, h₀.symm, by simpa [out, hk, h₀] using h⟩
  · by_cases h₁ : r = side C true k
    · subst h₁
      exact .inl ⟨true, rfl, by simpa [out, hk, h₀] using h⟩
    · exact .inr ⟨fun s hs => by cases s <;> simp_all, by simpa [out, hk, h₀, h₁] using h⟩

private theorem eq_of_mem_out_hub {y : Vertex} {i : ℕ} (h : y ∈ out C (hub i)) :
    ∃ j : Fin 3, y = cell (3 * i + j) 0 := by
  simp only [out, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Bool.false_eq_true, ↓reduceIte,
    List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-! ### Two disjoint paths give a choice of rows -/

/-- Row `r` is the row that the choice `f` takes at its hub `r / 3`. -/
private def Chosen (f : ℕ → Fin 3) (r : ℕ) : Prop := r = 3 * (r / 3) + f (r / 3)

/-- Let `P` and `Q` be the vertices of two disjoint paths, from `down (|C| + 1)` to `down 0` and
from `up 0` to `hub m`, and let `N x y` say that the second one goes from `x` to `y`. Then the rows
that the second path visits are a choice without conflicts. -/
private theorem exists_choice (hC : ∀ c ∈ C, c.1 < 3 * m ∧ c.2 < 3 * m ∧ c.1 ≠ c.2)
    {P Q : Vertex → Prop} {N : Vertex → Vertex → Prop}
    (hP₀ : P (down 0)) (hP : ∀ y, P y → y ≠ down (C.length + 1) → ∃ x, P x ∧ y ∈ out C x)
    (hQ₀ : Q (up 0)) (hQ : ∀ x, Q x → x ≠ hub m → ∃ y ∈ out C x, N x y)
    (hNQ : ∀ x y, N x y → Q y) (hN : ∀ x x' y, N x y → N x' y → x = x')
    (hd : ∀ x, P x → ¬ Q x) :
    ∃ f : ℕ → Fin 3, ∀ c ∈ C, ¬ (Chosen f c.1 ∧ Chosen f c.2) := by
  -- both paths cross every switch
  have lock : ∀ k ≤ C.length, Q (up k) ∧ P (down k) ∧ ∀ i < k, ∃ s, P (leave s i) ∧
      N (up i) (cross (!s) i) ∧ N (cross (!s) i) (enter s i) ∧ N (enter s i) (up (i + 1)) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨hQ₀, hP₀, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ k ih =>
      intro hk
      obtain ⟨hup, hdown, hlock⟩ := ih (by omega)
      obtain ⟨x, hcross, hx⟩ := hP _ hdown (by simp; omega)
      obtain ⟨s, rfl⟩ := eq_of_down_mem_out hx
      have hleave : P (leave s k) := by
        obtain ⟨y, hy, hyx⟩ := hP _ hcross (by simp)
        rcases eq_of_cross_mem_out hyx with rfl | rfl
        · exact absurd hup (hd _ hy)
        · exact hy
      have h₁ : N (up k) (cross (!s) k) := by
        obtain ⟨y, hy, hxy⟩ := hQ _ hup (by simp)
        obtain ⟨s', rfl⟩ := eq_of_mem_out_up (by omega) hy
        have : s' ≠ s := fun h => hd _ hcross (h ▸ hNQ _ _ hxy)
        rwa [Bool.eq_not_of_ne this] at hxy
      have h₂ : N (cross (!s) k) (enter s k) := by
        obtain ⟨y, hy, hxy⟩ := hQ _ (hNQ _ _ h₁) (by simp)
        rcases eq_of_mem_out_cross hy with rfl | rfl
        · exact absurd (hNQ _ _ hxy) (hd _ hdown)
        · simpa using hxy
      have h₃ : N (enter s k) (up (k + 1)) := by
        obtain ⟨y, hy, hxy⟩ := hQ _ (hNQ _ _ h₂) (by simp)
        rcases eq_of_mem_out_enter hy with rfl | rfl
        · exact absurd (hNQ _ _ hxy) (hd _ hleave)
        · exact hxy
      refine ⟨hNQ _ _ h₃, ?_, fun i hi => ?_⟩
      · obtain ⟨y, hy, hyx⟩ := hP _ hleave (by simp)
        rcases eq_of_leave_mem_out hyx with rfl | rfl
        · exact hy
        · exact absurd (hNQ _ _ h₂) (hd _ hy)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact hlock i hi
        · exact ⟨s, hleave, h₁, h₂, h₃⟩
  -- a channel entered from a row leads to the next cell of the row
  have channel : ∀ k < C.length, ∀ s r, N (cell r k) (enter s k) →
      Q (leave s k) ∧ Q (cell (side C s k) (k + 1)) := by
    intro k hk s r hr
    obtain ⟨s', -, h₁, h₂, h₃⟩ := (lock C.length le_rfl).2.2 k hk
    have hs : s ≠ s' := by
      rintro rfl
      simpa using hN _ _ _ hr h₂
    have h₄ : N (enter s k) (leave s k) := by
      obtain ⟨y, hy, hxy⟩ := hQ _ (hNQ _ _ hr) (by simp)
      rcases eq_of_mem_out_enter hy with rfl | rfl
      · exact hxy
      · exact absurd (by simpa using hN _ _ _ hxy h₃) hs
    obtain ⟨y, hy, hxy⟩ := hQ _ (hNQ _ _ h₄) (by simp)
    rcases eq_of_mem_out_leave hy with rfl | rfl
    · rw [← Bool.eq_not_of_ne hs] at h₁
      simpa using hN _ _ _ hxy h₁
    · exact ⟨hNQ _ _ h₄, hNQ _ _ hxy⟩
  -- a row is followed to its end, through all channels on its sides
  have row : ∀ r, Q (cell r 0) → ∀ k ≤ C.length, Q (cell r k) ∧
      ∀ i < k, ∀ s, side C s i = r → Q (leave s i) := by
    intro r hr k
    induction k with
    | zero => exact fun _ => ⟨hr, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ k ih =>
      intro hk
      obtain ⟨hcell, hrow⟩ := ih (by omega)
      have hk' : k < C.length := by omega
      have key : Q (cell r (k + 1)) ∧ ∀ s, side C s k = r → Q (leave s k) := by
        obtain ⟨y, hy, hxy⟩ := hQ _ hcell (by simp)
        rcases eq_of_mem_out_cell hk' hy with ⟨s, hs, rfl⟩ | ⟨hne, rfl⟩
        · obtain ⟨h₁, h₂⟩ := channel k hk' s r hxy
          refine ⟨hs ▸ h₂, fun s' hs' => ?_⟩
          rwa [eq_of_side_eq hk' (hC _ (List.getElem_mem hk')).2.2 (hs'.trans hs.symm)]
        · exact ⟨hNQ _ _ hxy, fun s hs => absurd hs (hne s)⟩
      refine ⟨key.1, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact hrow i hi
      · exact key.2
  -- the second path visits one row of every hub
  have hubs : ∀ i ≤ m, Q (hub i) ∧ ∀ i' < i, ∃ j : Fin 3, ∀ k < C.length, ∀ s,
      side C s k = 3 * i' + j → Q (leave s k) := by
    intro i
    induction i with
    | zero =>
      refine fun _ => ⟨?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      obtain ⟨y, hy, hxy⟩ := hQ _ (lock C.length le_rfl).1 (by simp)
      obtain rfl : y = hub 0 := by simpa [out] using hy
      exact hNQ _ _ hxy
    | succ i ih =>
      intro hi
      obtain ⟨hhub, hrows⟩ := ih (by omega)
      obtain ⟨y, hy, hxy⟩ := hQ _ hhub (by simp; omega)
      obtain ⟨j, rfl⟩ := eq_of_mem_out_hub hy
      obtain ⟨hend, hj⟩ := row _ (hNQ _ _ hxy) C.length le_rfl
      obtain ⟨y, hy, hxy⟩ := hQ _ hend (by simp)
      obtain rfl : y = hub (i + 1) := by
        have : y = hub ((3 * i + j) / 3 + 1) := by simpa [out] using hy
        rw [this, show (3 * i + (j : ℕ)) / 3 = i by omega]
      refine ⟨hNQ _ _ hxy, fun i' hi' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hi' | rfl
      · exact hrows i' hi'
      · exact ⟨j, hj⟩
  choose! f hf using (hubs m le_rfl).2
  refine ⟨f, fun c hc ⟨h₁, h₂⟩ => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨s, hs, -⟩ := (lock C.length le_rfl).2.2 k hk
  obtain ⟨h₃, h₄, -⟩ := hC _ hc
  refine hd _ hs ?_
  cases s
  · exact hf (C[k].1 / 3) (by omega) k hk false ((side_eq _ hk).trans h₁)
  · exact hf (C[k].2 / 3) (by omega) k hk true ((side_eq _ hk).trans h₂)

/-! ### A choice of rows gives two disjoint walks -/

/-- A box that contains every vertex of the two paths. -/
private def vertices (m : ℕ) (C : List (ℕ × ℕ)) : List Vertex :=
  List.range 5 ×ˢ [false, true] ×ˢ List.range (3 * m + 1) ×ˢ List.range (C.length + 2)

private theorem mem_vertices {t r k : ℕ} {s : Bool} :
    (t, s, r, k) ∈ vertices m C ↔ t < 5 ∧ r ≤ 3 * m ∧ k ≤ C.length + 1 := by
  cases s <;> simp [vertices, Nat.lt_succ_iff]

/-- There is an arc from `x` to `y`, and `y` lies in `S`. -/
private def Step (m : ℕ) (C : List (ℕ × ℕ)) (S : Vertex → Prop) (x y : Vertex) : Prop :=
  (x ∈ vertices m C ∧ y ∈ out C x) ∧ S y

private theorem step {S : Vertex → Prop} {t r k : ℕ} {s : Bool} {y : Vertex}
    (h : t < 5 ∧ r ≤ 3 * m ∧ k ≤ C.length + 1) (hy : y ∈ out C (t, s, r, k)) (hS : S y) :
    Step m C S (t, s, r, k) y :=
  ⟨⟨mem_vertices.2 h, hy⟩, hS⟩

/-- The vertices of the first path when it takes side `σ k` at level `k`. -/
private def First (σ : ℕ → Bool) : Vertex → Prop
  | (t, s, _, k) => if t = 0 then s = false else (t = 1 ∨ t = 3) ∧ s = σ k

private theorem walk_down (σ : ℕ → Bool) :
    ∀ k ≤ C.length + 1, ReflTransGen (Step m C (First σ)) (down k) (down 0) := by
  intro k
  induction k with
  | zero => exact fun _ => .refl
  | succ k ih =>
    intro hk
    exact .head (step (y := leave (σ k) k) (by omega) (by simp [out]) (by simp [First]))
      (.head (step (y := cross (σ k) k) (by omega) (by simp [out]) (by simp [First]))
        (.head (step (by omega) (by simp [out]) (by simp [First])) (ih (by omega))))

private theorem walk_up (σ : ℕ → Bool) :
    ∀ k ≤ C.length, ReflTransGen (Step m C (¬ First σ ·)) (up 0) (up k) := by
  intro k
  induction k with
  | zero => exact fun _ => .refl
  | succ k ih =>
    intro hk
    have hk' : k < C.length := by omega
    exact (((ih (by omega)).tail
      (step (y := cross (!σ k) k) (by omega) (by simp [out, hk']) (by simp [First]))).tail
        (step (y := enter (σ k) k) (by omega) (by simp [out]) (by simp [First]))).tail
          (step (by omega) (by simp [out]) (by simp [First]))

private theorem walk_row {σ : ℕ → Bool} {r : ℕ} (hr : r < 3 * m)
    (hσ : ∀ k < C.length, ∀ s, side C s k = r → σ k = !s) :
    ∀ k ≤ C.length, ReflTransGen (Step m C (¬ First σ ·)) (cell r 0) (cell r k) := by
  intro k
  induction k with
  | zero => exact fun _ => .refl
  | succ k ih =>
    intro hk
    have hk' : k < C.length := by omega
    obtain ⟨y, hy⟩ : ∃ y, y ∈ out C (cell r k) := by
      simp only [out]
      split_ifs <;> exact ⟨_, List.mem_cons_self⟩
    rcases eq_of_mem_out_cell hk' hy with ⟨s, hs, rfl⟩ | ⟨-, rfl⟩
    · have hσs := hσ k hk' s hs
      exact (((ih (by omega)).tail (step (by omega) hy (by simp [First]))).tail
        (step (y := leave s k) (by omega) (by simp [out]) (by simp [First, hσs]))).tail
          (step (by omega) (by simp [out, hs]) (by simp [First]))
    · exact (ih (by omega)).tail (step (by omega) hy (by simp [First]))

private theorem walk_hub {σ : ℕ → Bool} {f : ℕ → Fin 3}
    (hσ : ∀ k < C.length, ∀ s, Chosen f (side C s k) → σ k = !s) :
    ∀ i ≤ m, ReflTransGen (Step m C (¬ First σ ·)) (hub 0) (hub i) := by
  intro i
  induction i with
  | zero => exact fun _ => .refl
  | succ i ih =>
    intro hi
    have hdiv : (3 * i + (f i : ℕ)) / 3 = i := by omega
    have hout : cell (3 * i + f i) 0 ∈ out C (hub i) := by
      generalize f i = j
      fin_cases j <;> simp [out]
    exact (((ih (by omega)).tail (step (by omega) hout (by simp [First]))).trans
      (walk_row (by omega) (fun k hk s hs => hσ k hk s (by rw [Chosen, hs, hdiv]))
        C.length le_rfl)).tail (step (by omega) (by simp [out, hdiv]) (by simp [First]))

/-! ### The instance -/

/-- A vertex as a natural number: the bits of its encoding, then a leading one. -/
private def code (x : Vertex) : ℕ := Computability.decodeNat (bitEncode x ++ [true])

private theorem bitEncode_code (x : Vertex) : bitEncode (code x) = bitEncode x ++ [true] := by
  rw [BinaryNatEncoding.bitEncode_nat, code]
  exact (Cslib.Complexity.SatVerifier.encodeNat_decodeNat_eq_iff _).2 (by simp)

private theorem code_injective : Function.Injective code := fun x y h => by
  have h := congrArg bitEncode h
  rw [bitEncode_code, bitEncode_code] at h
  simpa using congrArg (bitDecode (α := Vertex)) (List.append_cancel_right h)

private def arcs (m : ℕ) (C : List (ℕ × ℕ)) : List (Vertex × Vertex) :=
  (vertices m C).flatMap fun x => (out C x).map fun y => (x, y)

private theorem mem_arcs {x y : Vertex} : (x, y) ∈ arcs m C ↔ x ∈ vertices m C ∧ y ∈ out C x := by
  simp [arcs]

private theorem nodup_arcs : (arcs m C).Nodup := by
  rw [arcs, List.nodup_flatMap]
  constructor
  · rintro ⟨t, s, r, k⟩ -
    refine List.Nodup.map (Prod.mk_right_injective _) ?_
    simp only [out]
    split_ifs <;> simp
  · have h : (vertices m C).Nodup := List.nodup_range.product
      (List.Nodup.product (by simp) (List.nodup_range.product List.nodup_range))
    refine h.imp fun hxy => List.disjoint_left.2 ?_
    simp only [List.mem_map]
    rintro _ ⟨z, -, rfl⟩ ⟨w, -, hw⟩
    exact hxy (congrArg Prod.fst hw).symm

private theorem ne_of_mem_out {x y : Vertex} (h : y ∈ out C x) : x ≠ y := by
  rintro rfl
  obtain ⟨t, s, r, k⟩ := x
  simp only [out] at h
  split_ifs at h <;> simp_all

private def terminals (m : ℕ) (C : List (ℕ × ℕ)) : List (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ :=
  ((arcs m C).map (Prod.map code code), code (down (C.length + 1)), code (down 0), code (up 0),
    code (hub m))

/-- The instance with the arcs and the terminals of the network. Its number of vertices is a power
of two above all their codes. -/
private def network (m : ℕ) (C : List (ℕ × ℕ)) : DirectedTwoDisjointConnectingPathsInstance :=
  (2 ^ (bitEncode (terminals m C)).length, terminals m C)

private theorem lt_two_pow_of_length_le {n L : ℕ} (h : (bitEncode n).length ≤ L) : n < 2 ^ L := by
  rw [BinaryNatEncoding.length_bitEncode] at h
  exact (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by decide) h)

private theorem length_bitEncode_le_of_mem {a : ℕ × ℕ} {l : List (ℕ × ℕ)} (h : a ∈ l) :
    (bitEncode a).length ≤ (bitEncode l).length := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [PolyRaw.encode_cons, List.length_append, length_delimit]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h
      omega

private theorem wellFormed_network (m : ℕ) (C : List (ℕ × ℕ)) : WellFormed (network m C) := by
  refine ⟨⟨nodup_arcs.map (code_injective.prodMap code_injective), fun e he => ?_⟩, ?_, ?_⟩
  · have h := length_bitEncode_le_of_mem he
    rw [PolyRaw.encode_prod, List.length_append, length_delimit] at h
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.1 he
    refine ⟨lt_two_pow_of_length_le ?_, lt_two_pow_of_length_le ?_,
      code_injective.ne (ne_of_mem_out (mem_arcs.1 hxy).2)⟩ <;>
    · simp only [network, terminals, PolyRaw.encode_pair, List.length_append,
        length_delimit] at h ⊢
      omega
  · intro v hv
    refine lt_two_pow_of_length_le ?_
    simp only [network, terminals, List.mem_cons, List.not_mem_nil, or_false] at hv
    simp only [terminals, PolyRaw.encode_pair, List.length_append, length_delimit]
    rcases hv with rfl | rfl | rfl | rfl <;> omega
  · simp [network, terminals, code_injective.eq_iff]

/-! ### Paths in the instance -/

private theorem exists_path {S : Vertex → Prop} {x y : Vertex} (hx : S x)
    (h : ReflTransGen (Step m C S) x y) :
    ∃ p, IsDirectedPath (network m C).2.1 (code x) (code y) p ∧ ∀ v ∈ p, ∃ z, S z ∧ code z = v := by
  obtain ⟨l₀, hl₀⟩ : ∃ l : List Vertex, l.IsChainFromTo (Step m C S) x y := by
    clear hx
    induction h using ReflTransGen.head_induction_on with
    | refl => exact ⟨[y], List.isChainFromTo_singleton⟩
    | head h _ ih =>
      obtain ⟨l, hl⟩ := ih
      exact ⟨_, hl.cons h⟩
  obtain ⟨l, hl, hnd⟩ := hl₀.exists_nodup
  refine ⟨l.map code, ⟨?_, ?_, hnd.map code_injective, ?_⟩, fun v hv => ?_⟩
  · rw [List.head?_map, List.head?_eq_some_head hl.ne_nil, hl.head_eq, Option.map_some]
  · rw [List.getLast?_map, List.getLast?_eq_some_getLast hl.ne_nil, hl.getLast_eq, Option.map_some]
  · rw [List.isChain_map]
    exact hl.isChain.imp fun a b h => List.mem_map.2 ⟨(a, b), mem_arcs.2 h.1, rfl⟩
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hv
    rcases (hl.reflTransGen_of_mem hz).cases_tail with rfl | ⟨_, -, h⟩
    exacts [⟨z, hx, rfl⟩, ⟨z, h.2, rfl⟩]

private theorem exists_pred {A : List (ℕ × ℕ)} {s t v : ℕ} {p : List ℕ}
    (h : IsDirectedPath A s t p) (hv : v ∈ p) (hne : v ≠ s) : ∃ u ∈ p, (u, v) ∈ A := by
  obtain ⟨hs, -, -, hc⟩ := h
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hv
  rcases List.eq_nil_or_concat l₁ with rfl | ⟨l, u, rfl⟩
  · exact absurd (by simpa using hs) hne
  · rw [List.concat_eq_append, List.append_assoc] at hc
    exact ⟨u, by simp, (List.isChain_cons_cons.1 (List.isChain_append.1 hc).2.1).1⟩

/-- `v` comes right after `u` in `q`. -/
private def Next (q : List ℕ) (u v : ℕ) : Prop := ∃ l₁ l₂, q = l₁ ++ u :: v :: l₂

private theorem exists_next {A : List (ℕ × ℕ)} {s t u : ℕ} {q : List ℕ}
    (h : IsDirectedPath A s t q) (hu : u ∈ q) (hne : u ≠ t) : ∃ v, (u, v) ∈ A ∧ Next q u v := by
  obtain ⟨-, ht, -, hc⟩ := h
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hu
  cases l₂ with
  | nil => exact absurd (by simpa using ht) hne
  | cons v l₂ =>
    exact ⟨v, (List.isChain_cons_cons.1 (List.isChain_append.1 hc).2.1).1, l₁, l₂, rfl⟩

private theorem Next.eq {q : List ℕ} (hq : q.Nodup) {u u' v : ℕ} (h : Next q u v)
    (h' : Next q u' v) : u = u' := by
  obtain ⟨l₁, l₂, rfl⟩ := h
  obtain ⟨l₃, l₄, h⟩ := h'
  rw [List.append_cons, List.append_cons l₃] at h
  rw [List.append_cons, List.nodup_append] at hq
  rw [List.append_cons_inj_of_notMem (fun hv => hq.2.2 v hv v (by simp) rfl)
    (List.nodup_cons.1 hq.2.1).1] at h
  simpa using congrArg List.getLast? h.1

private theorem feasible_network_iff
    (hC : ∀ c ∈ C, c.1 < 3 * m ∧ c.2 < 3 * m ∧ c.1 ≠ c.2) :
    DirectedTwoDisjointConnectingPathsFeasible (network m C) ↔
      ∃ f : ℕ → Fin 3, ∀ c ∈ C, ¬ (Chosen f c.1 ∧ Chosen f c.2) := by
  constructor
  · rintro ⟨p, q, hp, hq, hpq⟩
    refine exists_choice hC (P := fun x => code x ∈ p) (Q := fun x => code x ∈ q)
      (N := fun x y => Next q (code x) (code y)) (List.mem_of_getLast? hp.2.1) ?_
      (List.mem_of_head? hq.1) ?_ ?_ (fun x x' y h h' => code_injective (Next.eq hq.2.2.1 h h'))
      fun x hx hx' => hpq hx hx'
    · intro y hy hne
      obtain ⟨u, hu, huy⟩ := exists_pred hp hy (code_injective.ne hne)
      obtain ⟨⟨x, y'⟩, hxy, h⟩ := List.mem_map.1 huy
      obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
      exact ⟨x, hu, code_injective h ▸ (mem_arcs.1 hxy).2⟩
    · intro x hx hne
      obtain ⟨v, hxv, hv⟩ := exists_next hq hx (code_injective.ne hne)
      obtain ⟨⟨x', y⟩, hxy, h⟩ := List.mem_map.1 hxv
      obtain ⟨h, rfl⟩ := Prod.ext_iff.1 h
      exact ⟨y, code_injective h ▸ (mem_arcs.1 hxy).2, hv⟩
    · rintro x y ⟨l₁, l₂, h⟩
      simp [h]
  · classical
    rintro ⟨f, hf⟩
    let σ (k : ℕ) : Bool := decide (Chosen f (side C false k))
    have hσ : ∀ k < C.length, ∀ s, Chosen f (side C s k) → σ k = !s := by
      intro k hk s hs
      cases s
      · exact decide_eq_true hs
      · refine decide_eq_false fun h => hf _ (List.getElem_mem hk) ⟨?_, ?_⟩
        · simpa [side_eq _ hk] using h
        · simpa [side_eq _ hk] using hs
    obtain ⟨p, hp, hpS⟩ := exists_path (m := m) (S := First σ) (by simp [First])
      (walk_down (C := C) σ _ le_rfl)
    obtain ⟨q, hq, hqS⟩ := exists_path (m := m) (S := (¬ First σ ·)) (by simp [First])
      (((walk_up (C := C) σ _ le_rfl).tail (step (y := hub 0) (by omega) (by simp [out])
        (by simp [First]))).trans (walk_hub hσ _ le_rfl))
    refine ⟨p, q, hp, hq, fun v hv hv' => ?_⟩
    obtain ⟨z, hz, rfl⟩ := hpS v hv
    obtain ⟨z', hz', h⟩ := hqS _ hv'
    exact hz' (code_injective h ▸ hz)

/-! ### Polynomial time -/

open PolyRaw (pair fst snd snd_fst snd_snd natAdd natMul natDiv natSub natLt natEq const nil cons
  singleton listMap listFlatMap)

private theorem polyGetD {β : Type} [BitstringEncoding β] (d : β) :
    PolyRaw (fun p : List β × ℕ => p.1.getD p.2 d) := by
  have h : PolyRaw (fun l : List β => l.headD d) := by
    refine ⟨fun x => if x.isEmpty then bitEncode d else FrameLoop.firstFrame x,
      FrameLoop.polyIte FrameLoop.polyIsEmpty (polyConst _) FrameLoop.polyFirstFrame, fun l => ?_⟩
    cases l with
    | nil => rfl
    | cons b l =>
      simp only [PolyRaw.encode_cons, FrameLoop.firstFrame_delimit, List.headD_cons]
      cases bitEncode b <;> rfl
  exact (PolyRaw.dropTakeOne.comp h).congr fun p => by simp [List.head?_take]

private theorem polyProduct {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → List β} {g : α → List γ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a ×ˢ g a) :=
  listFlatMap (f := fun a b => (g a).map (Prod.mk b)) hf
    (listMap (h := fun q : α × β => g q.1) (f := fun q c => (q.2, c)) (fst.comp hg)
      (pair (fst.comp snd) snd))

private theorem polyTwoPow {α : Type} [BitstringEncoding α] :
    PolyRaw (fun a : α => 2 ^ (bitEncode a).length) := by
  refine ⟨StreamScan.scan (fun () _ => ((), [false])) (fun () => [true]) (),
    StreamScan.polyScan _ _ _, fun a => ?_⟩
  rw [BinaryNatEncoding.bitEncode_nat, Cslib.Complexity.Karp.Emit3.encodeNat_two_pow]
  induction bitEncode a with
  | nil => rfl
  | cons b x ih => simpa [StreamScan.scan, List.replicate_succ] using ih

private theorem polyCode : PolyRaw code :=
  ⟨fun x => x ++ [true], StreamScan.polyAppend polyId (polyConst _),
    fun x => (bitEncode_code x).symm⟩

private theorem polyOut : PolyRaw (fun q : List (ℕ × ℕ) × Vertex => out q.1 q.2) := by
  let D := List (ℕ × ℕ) × Vertex
  have ht : PolyRaw (fun q : D => q.2.1) := snd_fst
  have hs : PolyRaw (fun q : D => q.2.2.1) := snd_snd.comp fst
  have hr : PolyRaw (fun q : D => q.2.2.2.1) := (snd_snd.comp snd).comp fst
  have hk : PolyRaw (fun q : D => q.2.2.2.2) := (snd_snd.comp snd).comp snd
  have hk' : PolyRaw (fun q : D => q.2.2.2.2 + 1) := natAdd hk (const 1)
  have hlt : PolyRaw (fun q : D => decide (q.2.2.2.2 < q.1.length)) :=
    (pair hk (fst.comp PolyRaw.length)).comp natLt
  have hside {s : D → Bool} (hs : PolyRaw s) : PolyRaw (fun q : D => side q.1 (s q) q.2.2.2.2) :=
    have h := (pair fst hk).comp (polyGetD (0, 0))
    PolyRaw.ite hs (h.comp snd) (h.comp fst)
  have heq {x y : D → ℕ} (hx : PolyRaw x) (hy : PolyRaw y) :
      PolyRaw (fun q => decide (x q = y q)) := (pair hx hy).comp natEq
  have hv {t r k : D → ℕ} {s : D → Bool} (h₁ : PolyRaw t) (h₂ : PolyRaw s) (h₃ : PolyRaw r)
      (h₄ : PolyRaw k) : PolyRaw (fun q : D => ((t q, s q, r q, k q) : Vertex)) :=
    pair h₁ (pair h₂ (pair h₃ h₄))
  have two {x y : D → Vertex} (hx : PolyRaw x) (hy : PolyRaw y) : PolyRaw (fun q => [x q, y q]) :=
    cons hx (singleton hy)
  have hcell (j : ℕ) : PolyRaw (fun q : D => cell (3 * q.2.2.2.1 + j) 0) :=
    hv (const 4) (const true) (natAdd (natMul (const 3) hr) (const j)) (const 0)
  refine (PolyRaw.ite (heq ht (const 0))
    (PolyRaw.ite hs
      (PolyRaw.ite hlt (two (hv (const 3) (const false) hr hk) (hv (const 3) (const true) hr hk))
        (const [hub 0]))
      (PolyRaw.ite (heq hk (const 0)) nil
        (two (hv (const 1) (const false) hr (natSub hk (const 1)))
          (hv (const 1) (const true) hr (natSub hk (const 1))))))
    (PolyRaw.ite (heq ht (const 1))
      (two (hv (const 3) hs hr hk) (hv (const 4) (const true) (hside hs) hk'))
      (PolyRaw.ite (heq ht (const 2))
        (two (hv (const 1) hs hr hk) (hv (const 0) (const true) hr hk'))
        (PolyRaw.ite (heq ht (const 3))
          (two (hv (const 0) (const false) hr hk)
            (hv (const 2) (PolyRaw.boolOp (fun b _ => !b) hs hs) hr hk))
          (PolyRaw.ite hs
            (PolyRaw.ite hlt
              (PolyRaw.ite (heq hr (hside (const false)))
                (singleton (hv (const 2) (const false) (const 0) hk))
                (PolyRaw.ite (heq hr (hside (const true)))
                  (singleton (hv (const 2) (const true) (const 0) hk))
                  (singleton (hv (const 4) (const true) hr hk'))))
              (singleton (hv (const 4) (const false)
                (natAdd (natDiv hr (const 3)) (const 1)) (const 0))))
            (cons (hcell 0) (two (hcell 1) (hcell 2)))))))).congr ?_
  rintro ⟨C, t, s, r, k⟩
  simp only [out, decide_eq_true_eq, Nat.add_zero]

/-- A number of hubs, given as the length of a word, and a list of conflicts. -/
private abbrev Input := List Bool × List (ℕ × ℕ)

private theorem polyVertices : PolyRaw (fun p : Input => vertices p.1.length p.2) := by
  refine polyProduct (const _) (polyProduct (const _) (polyProduct ?_ ?_))
  · refine PolyRaw.range (natAdd (natMul (const 3) (fst.comp PolyRaw.length)) (const 1))
      (Polynomial.C 3 * Polynomial.X + 1) fun p => ?_
    have := PolyRaw.length_le_encode_list p.1
    simp [PolyRaw.encode_prod]
    omega
  · refine PolyRaw.range (natAdd (snd.comp PolyRaw.length) (const 2)) (Polynomial.X + 2)
      fun p => ?_
    have := PolyRaw.length_le_encode_list p.2
    simp [PolyRaw.encode_prod]
    omega

private theorem polyArcs : PolyRaw (fun p : Input => arcs p.1.length p.2) := by
  have h₁ : PolyRaw (fun q : Input × Vertex => out q.1.2 q.2) :=
    (pair (fst.comp snd) snd).comp polyOut
  have h₂ : PolyRaw (fun r : (Input × Vertex) × Vertex => (r.1.2, r.2)) := pair (fst.comp snd) snd
  have h₃ := listMap (f := fun (q : Input × Vertex) y => (q.2, y)) h₁ h₂
  have h₄ := listFlatMap (f := fun (p : Input) x => (out p.2 x).map fun y => (x, y)) polyVertices h₃
  exact h₄.congr fun p => by rw [arcs]

private theorem polyTerminals : PolyRaw (fun p : Input => terminals p.1.length p.2) := by
  have hA := listMap (f := fun (_ : Input) (e : Vertex × Vertex) => (code e.1, code e.2)) polyArcs
    (pair (snd_fst.comp polyCode) (snd_snd.comp polyCode))
  have hv {t : ℕ} {s : Bool} {r k : Input → ℕ} (h₁ : PolyRaw r) (h₂ : PolyRaw k) :
      PolyRaw (fun p => code (t, s, r p, k p)) :=
    (pair (const t) (pair (const s) (pair h₁ h₂))).comp polyCode
  have h₁ : PolyRaw (fun p : Input => code (down (p.2.length + 1))) :=
    hv (const 0) (natAdd (snd.comp PolyRaw.length) (const 1))
  have h₂ : PolyRaw (fun p : Input => code (hub p.1.length)) :=
    hv (fst.comp PolyRaw.length) (const 0)
  exact (pair hA (pair h₁ (pair (const (code (down 0))) (pair (const (code (up 0))) h₂)))).congr
    fun p => rfl

private theorem polyNetwork : PolyRaw (fun p : Input => network p.1.length p.2) :=
  (pair (polyTerminals.comp polyTwoPow) polyTerminals).congr fun p => by rw [network]

/-! ### From 3-COLOR -/

open Cslib.Complexity.Karp
open GraphColoring (GraphColoringInstance graphColoringDec)
open GraphColoring.Hardness GraphColoring.Transducer

/-- Row `3 * u + i` gives the vertex `u` color `i`, so an edge is a conflict in each color. -/
private def conflicts (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  es.flatMap fun e => (List.range 3).map fun i => (3 * e.1 + i, 3 * e.2 + i)

private theorem polyConflicts : PolyRaw conflicts :=
  listFlatMap (f := fun _ (e : ℕ × ℕ) =>
    (List.range 3).map fun i => (3 * e.1 + i, 3 * e.2 + i)) PolyRaw.id
      (listMap (f := fun (q : List (ℕ × ℕ) × ℕ × ℕ) i => (3 * q.2.1 + i, 3 * q.2.2 + i))
        (const (List.range 3)) (pair (natAdd (natMul (const 3) (fst.comp snd_fst)) snd)
          (natAdd (natMul (const 3) (fst.comp snd_snd)) snd)))

private theorem exists_choice_conflicts_iff {es : List (ℕ × ℕ)} :
    (∃ f : ℕ → Fin 3, ∀ c ∈ conflicts es, ¬ (Chosen f c.1 ∧ Chosen f c.2)) ↔
      ∃ f, ColProper f es := by
  refine exists_congr fun f => ?_
  have key (u i : ℕ) (hi : i < 3) : Chosen f (3 * u + i) ↔ (f u : ℕ) = i := by
    rw [Chosen, show (3 * u + i) / 3 = u by omega]
    omega
  constructor
  · intro h e he heq
    exact h (3 * e.1 + f e.1, 3 * e.2 + f e.1) (List.mem_flatMap.2 ⟨e, he, List.mem_map.2
      ⟨f e.1, List.mem_range.2 (f e.1).isLt, rfl⟩⟩) ⟨(key _ _ (f e.1).isLt).2 rfl,
        (key _ _ (f e.1).isLt).2 (by rw [heq])⟩
  · rintro h c hc ⟨h₁, h₂⟩
    obtain ⟨e, he, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
    rw [List.mem_range] at hi
    exact h e he (Fin.ext (((key _ _ hi).1 h₁).trans ((key _ _ hi).1 h₂).symm))

private theorem add_le_length_encodeE (n : ℕ) {es : List (ℕ × ℕ)} (h : ∀ e ∈ es, e.1 ≠ e.2) :
    n + 3 * es.length ≤ (encodeE n es).length := by
  induction es with
  | nil => simp [encodeE]
  | cons e es ih =>
    have h₁ := ih fun e he => h e (List.mem_cons_of_mem _ he)
    have h₂ := h e List.mem_cons_self
    simp only [encodeE, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_replicate, List.length_nil] at h₁ ⊢
    omega

/-- **SAT reduces to DIRECTED DISJOINT CONNECTING PATHS with `k = 2`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND40]; Fortune, Hopcroft, and
Wyllie (1980). -/
public theorem satDec_polyManyOneRed_directedTwoDisjointConnectingPaths :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec directedTwoDisjointConnectingPathsDec := by
  have h : PolyRaw (fun p : List Bool × GraphColoringInstance => (p.1, conflicts p.2.2.1)) :=
    pair fst ((snd_snd.comp fst).comp polyConflicts)
  obtain ⟨F, hF, henc⟩ := h.comp polyNetwork
  refine ⟨fun x => F (delimit (bitEncode (reduceCol x)) ++ convF (reduceCol x)),
    (isPolyTime_reduceCol.comp (FrameLoop.polyPack polyEncode isPolyTime_convF)).comp hF,
    fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  obtain ⟨-, hm⟩ := gad_good n es n le_rfl hb'
  have ht : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(hm e he).2.1, (hm e he).2.2.1, (hm e he).2.2.2.1⟩
  have hC : ∀ c ∈ conflicts (gad n es), c.1 < 3 * (encodeE n es).length ∧
      c.2 < 3 * (encodeE n es).length ∧ c.1 ≠ c.2 := by
    intro c hc
    obtain ⟨e, he, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
    have := List.mem_range.1 hi
    have := ht e he
    have := add_le_length_encodeE n fun e he => (hb e he).2.2
    dsimp only
    omega
  dsimp only
  rw [satDec_eq_col3Dec_reduceCol, hx, convF_encodeE, ← PolyRaw.encode_pair, henc,
    ← graphColoringDec_target hb, Bool.eq_iff_iff]
  simp only [graphColoringDec, directedTwoDisjointConnectingPathsDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  rw [and_iff_right (wellFormed_target hb'), and_iff_right (wellFormed_network _ _)]
  exact (colorable_iff_exists_colProper ht).trans
    (exists_choice_conflicts_iff.symm.trans (feasible_network_iff hC).symm)

end MetaMathlibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPaths
