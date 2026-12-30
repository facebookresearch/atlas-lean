/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PegSolitaireOnGraphsDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedDefs
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to SOLVABILITY OF PEG SOLITAIRE ON GRAPHS

This module proves `satDec_polyManyOneRed_pegSolitaireOnGraphs` by composing the reduction from SAT
to undirected Hamiltonian path
(`HamiltonianPathUndirected.satDec_polyManyOneRed_hamiltonianPathUndirected`) with a reduction from
undirected Hamiltonian path to the solvability of peg solitaire on graphs. The second reduction and
its proof are derived here.

## The graph

Let `H` be a graph on `0, …, n - 1`. The graph `gadget H` has the vertices (`Vert`)

* `t v i` and `y v i` for a vertex `v` and a level `i < n`, and `p v` for a vertex `v`;
* `a`, `z`, `q`, `l`, `r`, and `n ^ 2 + 3` pendant vertices `leaf j` of `q`.

Its edges join `y v i` to `t v i` and to `z`, `p v` to every `t v i`, `t v i` to `t w (i + 1)` when
`v w` is an edge of `H`, `a` to `l` and to every `t v (n - 1)`, `z` to every `t v 0`, and `r` to `z`
and `q`.

* `solvable_of_path`: if `H` has a Hamiltonian path, then `gadget H` is solvable, with initial hole
  `r`.
* `path_of_solvable`: if `gadget H` is solvable, with any initial hole, then `H` has a Hamiltonian
  path.

## The reduction on bit strings

The vertices are numbered by `num`, and `edges` lists the pairs of numbers that `arcB` accepts. The
map `reduceRaw` sends a bit string that encodes a well-formed instance `(n, E)` with
`n ≤ 2 |E| + 1` to the encoding of the graph, and any other bit string to the empty one, which is a
no-instance. Instances with more vertices have no Hamiltonian path (`le_of_hamFeasible`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.PegSolitaireOnGraphs

/-! ### Jump sequences as lists of moves -/

/-- The change of the total of `u` over the pegs under the move `m = (x, y, z)`: `x` and `y` become
holes and `z` gets a peg. -/
private def change {V : Type*} (u : V → ℤ) (m : V × V × V) : ℤ := u m.2.2 - u m.1 - u m.2.1

/-- The triple `m = (x, y, z)` is a path with `x ≠ z`, along which a peg can jump. -/
private def IsMove {V : Type*} (G : SimpleGraph V) (m : V × V × V) : Prop :=
  G.Adj m.1 m.2.1 ∧ G.Adj m.2.1 m.2.2 ∧ m.1 ≠ m.2.2

private theorem jump_move {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P Q : Finset V}
    (h : Jump G P Q) : ∃ m, IsMove G m ∧ m.2.2 ∉ P ∧ m.2.2 ∈ Q ∧
      ∀ u : V → ℤ, ∑ x ∈ Q, u x = ∑ x ∈ P, u x + change u m := by
  obtain ⟨x, y, z, hxy, hyz, hx, hy, hz, rfl⟩ := h
  refine ⟨(x, y, z), ⟨hxy, hyz, fun h : x = z => hz (h ▸ hx)⟩, hz, Finset.mem_insert_self _ _,
    fun u => ?_⟩
  have hy' : y ∈ P.erase x := Finset.mem_erase.2 ⟨hxy.ne.symm, hy⟩
  have hz' : z ∉ (P.erase x).erase y := fun h => hz (Finset.mem_of_mem_erase
    (Finset.mem_of_mem_erase h))
  rw [Finset.sum_insert hz', change, ← Finset.add_sum_erase _ _ hx, ← Finset.add_sum_erase _ _ hy']
  ring

private theorem exists_moves {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P Q : Finset V}
    (h : Relation.ReflTransGen (Jump G) P Q) : ∃ l : List (V × V × V), (∀ m ∈ l, IsMove G m) ∧
      ∀ u : V → ℤ, ∑ x ∈ Q, u x = ∑ x ∈ P, u x + (l.map (change u)).sum := by
  induction h with
  | refl => exact ⟨[], by simp, by simp⟩
  | tail _ hj ih =>
    obtain ⟨l, hl, hs⟩ := ih
    obtain ⟨m, hm, -, -, hu⟩ := jump_move hj
    refine ⟨l ++ [m], fun k hk => ?_, fun u => by rw [hu, hs]; simp [add_assoc]⟩
    rcases List.mem_append.1 hk with hk | hk
    · exact hl k hk
    · rw [List.mem_singleton.1 hk]; exact hm

/-- The moves of a solution: the first one fills the initial hole and the last one places the
last peg. -/
private theorem solution_moves {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hV : 4 ≤ Fintype.card V) {s : V} (h : SolvableFrom G s) :
    ∃ (e : V) (a b : V × V × V) (l : List (V × V × V)), a.2.2 = s ∧ b.2.2 = e ∧
      (∀ m ∈ a :: b :: l, IsMove G m) ∧
      ∀ u : V → ℤ, ((a :: b :: l).map (change u)).sum = u e + u s - ∑ x, u x := by
  obtain ⟨Q, hQ, hc⟩ := h
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.1 hc
  have h0 : (Finset.univ.erase s).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hone : ∀ {P R : Finset V}, Jump G P R → R.card + 1 = P.card := by
    intro P R h
    obtain ⟨m, -, -, -, hm⟩ := jump_move h
    have := hm fun _ => 1
    simp [change] at this
    omega
  rcases hQ.cases_head with h | ⟨P, hP, hPQ⟩
  · rw [h, Finset.card_singleton] at h0; omega
  rcases hPQ.cases_tail with h | ⟨R, hPR, hR⟩
  · have := hone hP
    rw [← h, h0, Finset.card_singleton] at this; omega
  obtain ⟨a, ha, haP, -, hsa⟩ := jump_move hP
  obtain ⟨b, hb, -, hbQ, hsb⟩ := jump_move hR
  obtain ⟨l, hl, hs⟩ := exists_moves hPR
  refine ⟨e, a, b, l, by simpa using haP, by simpa using hbQ, ?_, fun u => ?_⟩
  · simp only [List.mem_cons]
    rintro m (rfl | rfl | hm)
    exacts [ha, hb, hl m hm]
  · have h1 := hsb u
    rw [hs, hsa, Finset.sum_singleton] at h1
    have h2 := Finset.add_sum_erase Finset.univ u (Finset.mem_univ s)
    simp only [List.map_cons, List.sum_cons]
    linarith

/-! ### The graph of a Hamiltonian path instance -/

/-- The vertices of the graph built from a relation on `Fin n`. -/
private inductive Vert (n : ℕ)
  | t (v i : Fin n) | y (v i : Fin n) | p (v : Fin n) | leaf (j : Fin (n * n + 3))
  | a | z | q | l | r
  deriving DecidableEq, Fintype

open Vert

variable {n : ℕ}

/-- The edges of the graph, each in one direction. -/
private def Arc (H : Fin n → Fin n → Prop) : Vert n → Vert n → Prop
  | t v i, t w j => H v w ∧ i.val + 1 = j.val
  | y v i, t w j => v = w ∧ i = j
  | y _ _, z => True
  | p v, t w _ => v = w
  | t _ i, a => i.val + 1 = n
  | t _ i, z => i.val = 0
  | l, a => True
  | r, z => True
  | r, q => True
  | leaf _, q => True
  | _, _ => False

/-- The graph built from the relation `H`. -/
private def gadget (H : Fin n → Fin n → Prop) : SimpleGraph (Vert n) where
  Adj x y := Arc H x y ∨ Arc H y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by cases x <;> simp [Arc] at h⟩

/-- The weight of a vertex. -/
private def wt : Vert n → ℤ
  | t _ _ => 1 | a => 1 | z => 1 | q => 1 | leaf _ => -1 | _ => 0

/-- The balance of the vertex `t v i`. -/
private def bal (v i : Fin n) : Vert n → ℤ
  | t w j => if w = v ∧ j = i then 1 else 0
  | y w j => if w = v ∧ j = i then -1 else 0
  | _ => 0

/-- The balance of the class of `v`. -/
private def cls (v : Fin n) : Vert n → ℤ
  | t w _ => if w = v then 1 else 0
  | y w _ => if w = v then -1 else 0
  | p w => if w = v then -1 else 0
  | _ => 0

variable {H : Fin n → Fin n → Prop}

private theorem adj_iff {x y : Vert n} : (gadget H).Adj x y ↔ Arc H x y ∨ Arc H y x := Iff.rfl

private theorem adj_t {v i : Fin n} {x : Vert n} (h : (gadget H).Adj x (t v i)) :
    (∃ w j, x = t w j ∧ (H w v ∧ j.val + 1 = i.val ∨ H v w ∧ i.val + 1 = j.val)) ∨ x = y v i ∨
      x = p v ∨ (x = a ∧ i.val + 1 = n) ∨ (x = z ∧ i.val = 0) := by
  cases x <;> simp_all [adj_iff, Arc]

private theorem adj_a {x : Vert n} (h : (gadget H).Adj x a) :
    x = l ∨ ∃ v i : Fin n, x = t v i ∧ i.val + 1 = n := by
  cases x <;> simp_all [adj_iff, Arc]

private theorem adj_z {x : Vert n} (h : (gadget H).Adj x z) :
    x = r ∨ (∃ v i : Fin n, x = y v i) ∨ ∃ v i : Fin n, x = t v i ∧ i.val = 0 := by
  cases x <;> simp_all [adj_iff, Arc]

private theorem adj_q {x : Vert n} (h : (gadget H).Adj x q) : x = r ∨ ∃ j, x = leaf j := by
  cases x <;> simp_all [adj_iff, Arc]

private theorem adj_y {v i : Fin n} {x : Vert n} (h : (gadget H).Adj x (y v i)) :
    x = t v i ∨ x = z := by
  cases x <;> simp_all [adj_iff, Arc]

private theorem adj_p {v : Fin n} {x : Vert n} (h : (gadget H).Adj x (p v)) :
    ∃ i, x = t v i := by
  cases x <;> simp_all [adj_iff, Arc]

private theorem adj_r {x : Vert n} (h : (gadget H).Adj x r) : x = z ∨ x = q := by
  cases x <;> simp_all [adj_iff, Arc]

/-- The moves that keep the total weight, and the moves from a pendant vertex to another one. -/
private inductive Good (H : Fin n → Fin n → Prop) : Vert n → Vert n → Vert n → Prop
  | down (x : Vert n) (v i w j : Fin n) (hx : x = y v i ∨ x = p v)
      (h : H w v ∧ j.val + 1 = i.val ∨ H v w ∧ i.val + 1 = j.val) : Good H x (t v i) (t w j)
  | top (x : Vert n) (v i : Fin n) (hx : x = y v i ∨ x = p v) (h : i.val + 1 = n) :
      Good H x (t v i) a
  | bottom (x : Vert n) (v i : Fin n) (hx : x = y v i ∨ x = p v) (h : i.val = 0) :
      Good H x (t v i) z
  | start (v i : Fin n) (h : i.val + 1 = n) : Good H l a (t v i)
  | back (x : Vert n) (v i : Fin n) (hx : x = r ∨ ∃ w j, x = y w j) (h : i.val = 0) :
      Good H x z (t v i)
  | fill (j) : Good H (leaf j) q r
  | swap (j k) : Good H (leaf j) q (leaf k)
  | move (v i j : Fin n) (h : i ≠ j) : Good H (t v i) (p v) (t v j)
  | out (v i : Fin n) : Good H (t v i) (y v i) z
  | back' (v i : Fin n) : Good H z (y v i) (t v i)
  | absorb : Good H z r q
  | release : Good H q r z

private theorem change_wt {m : Vert n × Vert n × Vert n} (h : IsMove (gadget H) m) :
    change wt m ≤ 0 ∧ (change wt m = 0 → Good H m.1 m.2.1 m.2.2 ∧ ∀ j, m.2.2 ≠ leaf j) ∧
      ∀ j, m.2.2 = leaf j → change wt m ≤ -1 ∧
        (change wt m = -1 → Good H m.1 m.2.1 m.2.2) := by
  obtain ⟨x, m, w⟩ := m
  obtain ⟨h1, h2, h3⟩ := h
  dsimp only at h1 h2 h3
  replace h2 := h2.symm
  cases m with
  | t v i =>
    rcases adj_t h1 with ⟨v', i', rfl, h1⟩ | rfl | rfl | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
    rcases adj_t h2 with ⟨w', j', rfl, h2⟩ | rfl | rfl | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
    simp [change, wt] <;> constructor <;> simp_all
  | y v i =>
    rcases adj_y h1 with rfl | rfl <;> rcases adj_y h2 with rfl | rfl <;>
    simp_all [change, wt] <;> constructor
  | p v =>
    obtain ⟨i, rfl⟩ := adj_p h1
    obtain ⟨j, rfl⟩ := adj_p h2
    simp only [change, wt]
    simpa using Good.move v i j fun h => h3 (by rw [h])
  | leaf j =>
    have hx : ∀ {x}, (gadget H).Adj x (leaf j) → x = q := fun {x} h => by
      cases x <;> simp_all [adj_iff, Arc]
    exact absurd ((hx h1).trans (hx h2).symm) h3
  | l =>
    have hx : ∀ {x}, (gadget H).Adj x l → x = a := fun {x} h => by
      cases x <;> simp_all [adj_iff, Arc]
    exact absurd ((hx h1).trans (hx h2).symm) h3
  | a =>
    rcases adj_a h2 with rfl | ⟨w, j, rfl, hj⟩ <;> rcases adj_a h1 with rfl | ⟨v, i, rfl, h1⟩
    · exact absurd rfl h3
    · simp [change, wt]
    · simpa [change, wt] using Good.start w j hj
    · simp [change, wt]
  | z =>
    rcases adj_z h2 with rfl | ⟨w, j, rfl⟩ | ⟨w, j, rfl, hj⟩ <;>
    rcases adj_z h1 with rfl | ⟨v, i, rfl⟩ | ⟨v, i, rfl, h1⟩
    · exact absurd rfl h3
    iterate 5 simp [change, wt]
    · simpa [change, wt] using Good.back r w j (.inl rfl) hj
    · simpa [change, wt] using Good.back (y v i) w j (.inr ⟨v, i, rfl⟩) hj
    · simp [change, wt]
  | q =>
    rcases adj_q h1 with rfl | ⟨j, rfl⟩ <;> rcases adj_q h2 with rfl | ⟨k, rfl⟩ <;>
    simp_all [change, wt] <;> constructor
  | r =>
    rcases adj_r h1 with rfl | rfl <;> rcases adj_r h2 with rfl | rfl <;>
    simp_all [change, wt] <;> constructor

/-- A total of nonnegative changes. -/
private theorem le_sum {α : Type*} {f : α → ℤ} {l : List α} (hf : ∀ m ∈ l, 0 ≤ f m) {m : α}
    (hm : m ∈ l) : f m ≤ (l.map f).sum :=
  List.single_le_sum (by simpa using hf) _ (List.mem_map_of_mem hm)

private theorem two_le_sum {α : Type*} {f : α → ℤ} {l : List α}
    (hf : ∀ m ∈ l, 0 ≤ f m) {m k : α} (hm : m ∈ l) (hk : k ∈ l) (hne : m ≠ k) (h1 : 1 ≤ f m)
    (h2 : 1 ≤ f k) : 2 ≤ (l.map f).sum := by
  classical
  have hk' : k ∈ l.erase m := (List.mem_erase_of_ne hne.symm).2 hk
  have h := le_sum (l := l.erase m) (fun x hx => hf x (List.mem_of_mem_erase hx)) hk'
  have hp := ((List.perm_cons_erase hm).map f).sum_eq
  rw [List.map_cons, List.sum_cons] at hp
  omega

private theorem sum_neg_map {α : Type*} (f : α → ℤ) (l : List α) :
    (l.map fun x => - f x).sum = - (l.map f).sum := by
  rw [List.sum_neg, List.map_map]; rfl

private theorem exists_neg {α : Type*} {f : α → ℤ} {l : List α} (h : (l.map f).sum < 0) :
    ∃ m ∈ l, f m < 0 := by
  by_contra! hc
  exact absurd (List.sum_nonneg (by simpa using hc)) (not_le.2 h)

private theorem exists_pos {α : Type*} {f : α → ℤ} {l : List α} (h : 0 ≤ (l.map f).sum) {m : α}
    (hm : m ∈ l) (hn : f m < 0) : ∃ k ∈ l, 0 < f k := by
  by_contra! hc
  have := le_sum (f := fun x => - f x) (l := l) (fun x hx => by simpa using hc x hx) hm
  rw [sum_neg_map] at this
  omega

/-- The balance of the vertices `t v i`, `y v i` with `k < i`. -/
private def upper (k : ℕ) : Vert n → ℤ
  | t _ i => if k < i.val then 1 else 0
  | y _ i => if k < i.val then -1 else 0
  | _ => 0

/-- The balance of the vertices `a` and `l`. -/
private def bala : Vert n → ℤ
  | a => 1 | l => -1 | _ => 0

private theorem good_cls (v : Fin n) {x m w : Vert n} (h : Good H x m w) :
    0 ≤ change (cls v) (x, m, w) := by
  cases h with
  | down _ _ _ _ _ hx | top _ _ _ hx | bottom _ _ _ hx =>
    rcases hx with rfl | rfl <;> simp only [change, cls] <;> split_ifs <;> simp
  | back _ _ _ hx =>
    rcases hx with rfl | ⟨_, _, rfl⟩ <;> simp only [change, cls] <;> split_ifs <;> simp
  | _ =>
    simp only [change, cls]
    (try split_ifs) <;> simp

private theorem good_bal {v i : Fin n} {x m w : Vert n} (h : Good H x m w)
    (hb : 0 < change (bal v i) (x, m, w)) : 1 ≤ change (cls v) (x, m, w) := by
  revert hb
  cases h with
  | down _ _ _ _ _ hx | top _ _ _ hx | bottom _ _ _ hx =>
    rcases hx with rfl | rfl <;> simp only [change, bal, cls] <;> split_ifs <;> simp_all
  | back _ _ _ hx =>
    rcases hx with rfl | ⟨_, _, rfl⟩ <;> simp only [change, bal, cls] <;> split_ifs <;> simp_all
  | _ =>
    simp only [change, bal, cls]
    (try split_ifs) <;> simp_all

private theorem good_bala {x m w : Vert n} (h : Good H x m w) : 0 ≤ change bala (x, m, w) := by
  cases h with
  | down _ _ _ _ _ hx | top _ _ _ hx | bottom _ _ _ hx =>
    rcases hx with rfl | rfl <;> simp [change, bala]
  | back _ _ _ hx => rcases hx with rfl | ⟨_, _, rfl⟩ <;> simp [change, bala]
  | _ => simp [change, bala]

/-- A move that lowers the balance above level `k`. -/
private theorem good_upper {k : ℕ} {x m w : Vert n} (h : Good H x m w)
    (hu : change (upper k) (x, m, w) < 0) :
    (∃ v i w' j, x = p v ∧ m = t v i ∧ w = t w' j ∧ H w' v ∧ j.val = k ∧ j.val + 1 = i.val) ∨
      w = a ∨ ∃ v i j, i ≠ j ∧ x = t v i ∧ m = p v ∧ w = t v j := by
  revert hu
  cases h with
  | down x v i w j hx h =>
    rcases hx with rfl | rfl <;> simp only [change, upper]
    · split_ifs <;> simp
    · intro hu
      refine Or.inl ⟨v, i, w, j, rfl, rfl, rfl, ?_⟩
      split_ifs at hu with h1 h2 h2 <;> simp at hu
      rcases h with ⟨h, hi⟩ | ⟨h, hi⟩
      · exact ⟨h, by omega, hi⟩
      · omega
  | top x v i hx h => exact fun _ => Or.inr (Or.inl rfl)
  | bottom x v i hx h =>
    rcases hx with rfl | rfl <;> simp [change, upper, h]
  | back x v i hx h =>
    rcases hx with rfl | ⟨w, j, rfl⟩ <;> simp only [change, upper] <;> split_ifs <;> simp
  | move v i j h => exact fun _ => Or.inr (Or.inr ⟨v, i, j, h, rfl, rfl, rfl⟩)
  | _ =>
    simp only [change, upper]
    (try split_ifs) <;> simp

/-- A move into level `k`, not made by the peg of some `y w i`, raises no balance on another
level. -/
private theorem good_level {v w j k : Fin n} {x m : Vert n} (h : Good H x m (t w k))
    (hy : ∀ w i, x ≠ y w i) (hb : 0 < change (bal v j) (x, m, t w k)) : k = j := by
  by_contra hne
  revert hb
  cases h with
  | down _ v' i _ _ hx =>
    rcases hx with rfl | rfl
    · exact absurd rfl (hy _ _)
    · simp only [change, bal, hne, and_false, ↓reduceIte]
      split_ifs <;> simp
  | start => simp [change, bal, hne]
  | back _ _ _ hx =>
    rcases hx with rfl | ⟨w, i, rfl⟩
    · simp [change, bal, hne]
    · exact absurd rfl (hy _ _)
  | move v' i =>
    simp only [change, bal, hne, and_false, ↓reduceIte]
    split_ifs <;> simp
  | back' => simp [change, bal, hne]

/-- The vertices, by kind. -/
private def vertEquiv (n : ℕ) :
    Vert n ≃ (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ Fin n ⊕ Fin (n * n + 3) ⊕ Fin 5 where
  toFun
    | t v i => .inl (i, v)
    | y v i => .inr (.inl (i, v))
    | p v => .inr (.inr (.inl v))
    | leaf j => .inr (.inr (.inr (.inl j)))
    | a => .inr (.inr (.inr (.inr 0)))
    | z => .inr (.inr (.inr (.inr 1)))
    | q => .inr (.inr (.inr (.inr 2)))
    | l => .inr (.inr (.inr (.inr 3)))
    | r => .inr (.inr (.inr (.inr 4)))
  invFun
    | .inl (i, v) => t v i
    | .inr (.inl (i, v)) => y v i
    | .inr (.inr (.inl v)) => p v
    | .inr (.inr (.inr (.inl j))) => leaf j
    | .inr (.inr (.inr (.inr 0))) => a
    | .inr (.inr (.inr (.inr 1))) => z
    | .inr (.inr (.inr (.inr 2))) => q
    | .inr (.inr (.inr (.inr 3))) => l
    | .inr (.inr (.inr (.inr 4))) => r
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨i, v⟩ | ⟨i, v⟩ | v | j | c <;> try rfl
    fin_cases c <;> rfl

private theorem sum_vert (f : Vert n → ℤ) : ∑ x, f x = ∑ i, ∑ v, f (t v i) + ∑ i, ∑ v, f (y v i) +
    ∑ v, f (p v) + ∑ j, f (leaf j) + (f a + f z + f q + f l + f r) := by
  rw [← (vertEquiv n).symm.sum_comp f]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_five]
  simp only [vertEquiv, Equiv.coe_fn_symm_mk]
  ring

private theorem card_vert : 4 ≤ Fintype.card (Vert n) := by
  rw [Fintype.card_congr (vertEquiv n)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

/-- **From a solution to a Hamiltonian path.** -/
private theorem path_of_solvable {s : Vert n} (h : SolvableFrom (gadget H) s) :
    ∃ u : Fin n → Fin n, u.Injective ∧ ∀ i j : Fin n, i.val + 1 = j.val → H (u i) (u j) := by
  obtain ⟨e, c, d, L, hc, hd, hmv, hs⟩ := solution_moves card_vert h
  have hle : ∀ m ∈ c :: d :: L, change wt m ≤ 0 := fun m hm => (change_wt (hmv m hm)).1
  have hend : ∀ m ∈ c :: d :: L, change wt m ≤ wt m.2.2 := fun m hm => by
    obtain ⟨h1, -, h2⟩ := change_wt (hmv m hm)
    cases hw : m.2.2 with
    | leaf j => exact (h2 j hw).1
    | _ => exact h1.trans (by simp [wt])
  have hwt := hs wt
  have h0 : ∑ x : Vert n, wt x = 0 := by
    rw [sum_vert]; simp [wt]
  have hL : ∀ m ∈ L, 0 ≤ - change wt m := fun m hm => by
    have := hle m (by simp [hm]); omega
  have hLs := sum_neg_map (change wt) L
  have hLn : 0 ≤ (L.map fun m => - change wt m).sum := List.sum_nonneg fun x hx => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
    exact hL m hm
  have hc' := hend c (by simp)
  have hd' := hend d (by simp)
  rw [hc] at hc'
  rw [hd] at hd'
  simp only [List.map_cons, List.sum_cons, h0] at hwt
  have hgood : ∀ m ∈ c :: d :: L, Good H m.1 m.2.1 m.2.2 := by
    have hend' : ∀ m ∈ c :: d :: L, change wt m = wt m.2.2 → Good H m.1 m.2.1 m.2.2 := by
      intro m hm he
      obtain ⟨h1, h2, h3⟩ := change_wt (hmv m hm)
      cases hw : m.2.2 with
      | leaf j => rw [← hw]; exact (h3 j hw).2 (by rw [he, hw]; rfl)
      | _ => rw [← hw]; refine (h2 (le_antisymm h1 ?_)).1; rw [he, hw]; simp [wt]
    intro m hm
    rcases List.mem_cons.1 hm with rfl | hm'
    · exact hend' _ hm (by rw [hc]; omega)
    rcases List.mem_cons.1 hm' with rfl | hm'
    · exact hend' _ hm (by rw [hd]; omega)
    · have := le_sum hL hm'
      exact ((change_wt (hmv m hm)).2.1 (by have := hle m hm; omega)).1
  have hends : ∀ m ∈ c :: d :: L, change wt m = wt m.2.2 → ∀ f : Vert n → ℤ, f r = 0 →
      (∀ j, f (leaf j) = 0) → f m.2.2 = 0 := by
    intro m hm he f hr hl
    have h1 := hle m hm
    rw [he] at h1
    have h2 := hgood m hm
    obtain ⟨x, m, w⟩ := m
    dsimp only at h1 h2 ⊢
    cases h2 <;> simp_all [wt]
  have hsum : ∀ f : Vert n → ℤ, f r = 0 → (∀ j, f (leaf j) = 0) →
      ((c :: d :: L).map (change f)).sum = - ∑ x, f x := fun f hr hl => by
    have h1 := hends c (by simp) (by rw [hc]; omega) f hr hl
    have h2 := hends d (by simp) (by rw [hd]; omega) f hr hl
    rw [hc] at h1
    rw [hd] at h2
    rw [hs, h1, h2]; ring
  clear hs hwt hLs hLn hL hend hle hc' hd' hends h0 hmv hc hd h
  generalize c :: d :: L = M at hgood hsum
  have hcls : ∀ v, (M.map (change (cls v))).sum = 1 := fun v => by
    rw [hsum _ rfl fun _ => rfl, sum_vert]; simp [cls]
  have hbal : ∀ v i, (M.map (change (bal v i))).sum = 0 := fun v i => by
    rw [hsum _ rfl fun _ => rfl, sum_vert]; simp [bal, ite_and]
  have hupp : ∀ k, (M.map (change (upper k))).sum = 0 := fun k => by
    rw [hsum _ rfl fun _ => rfl, sum_vert]
    have h : ∀ i v : Fin n, upper k (y v i) = - upper k (t v i) := fun i v => by
      simp only [upper]; split_ifs <;> rfl
    simp only [h, Finset.sum_neg_distrib]
    simp [upper]
  have hbala : (M.map (change bala)).sum = 0 := by
    rw [hsum _ rfl fun _ => rfl, sum_vert]; simp [bala]
  have hl : (M.map (change fun x => if x = l then 1 else 0)).sum = -1 := by
    rw [hsum _ rfl fun _ => rfl, sum_vert]; simp
  have huniq : ∀ v, ∀ m ∈ M, ∀ k ∈ M, 1 ≤ change (cls v) m → 1 ≤ change (cls v) k → m = k := by
    intro v m hm k hk h1 h2
    by_contra hne
    have := two_le_sum (fun m hm => good_cls v (hgood m hm)) hm hk hne h1 h2
    rw [hcls] at this
    omega
  -- A move that lowers a balance is preceded or followed by the one move into its class.
  have hraise : ∀ v i, ∀ m ∈ M, change (bal v i) m < 0 → ∀ k ∈ M, 1 ≤ change (cls v) k →
      0 < change (bal v i) k := by
    intro v i m hm h1 k hk h2
    obtain ⟨k', hk', h3⟩ := exists_pos (hbal v i).ge hm h1
    rwa [huniq v k hk k' hk' h2 (good_bal (hgood k' hk') h3)]
  have ha : ∀ x m, (x, m, a) ∉ M := by
    intro x m hm
    have h1 := le_sum (fun m hm => good_bala (hgood m hm)) hm
    have h2 := hgood _ hm
    rw [hbala] at h1
    dsimp only at h2
    cases h2 with
    | top _ v i hx h => rcases hx with rfl | rfl <;> simp [change, bala] at h1
  have hmove : ∀ v i j, i ≠ j → (t v i, p v, t v j) ∉ M := by
    intro v i j hij hm
    have h1 := hraise v i _ hm (by simp [change, bal, hij.symm]) _ hm (by simp [change, cls])
    simp [change, bal, hij.symm] at h1
  obtain ⟨m₀, hm₀, h₀⟩ := exists_neg (hl.trans_lt (by norm_num))
  obtain ⟨w₀, i₀, hi₀, rfl⟩ : ∃ w i : Fin n, i.val + 1 = n ∧ m₀ = (l, a, t w i) := by
    have h1 := hgood _ hm₀
    obtain ⟨x, m, w⟩ := m₀
    dsimp only at h1
    cases h1 with
    | start v i h => exact ⟨v, i, h, rfl⟩
    | down x v i w j hx h => rcases hx with rfl | rfl <;> simp [change] at h₀
    | top x v i hx h => rcases hx with rfl | rfl <;> simp [change] at h₀
    | bottom x v i hx h => rcases hx with rfl | rfl <;> simp [change] at h₀
    | back x v i hx h => rcases hx with rfl | ⟨w, j, rfl⟩ <;> simp [change] at h₀
    | _ => simp [change] at h₀
  -- Each level is entered from the level above.
  have hstep : ∀ j : Fin n, ∃ w x m, (x, m, t w j) ∈ M ∧ 1 ≤ change (cls w) (x, m, t w j) ∧
      (∀ v i, x ≠ y v i) ∧ ∀ i : Fin n, j.val + 1 = i.val → ∃ v, H w v ∧ x = p v ∧ m = t v i := by
    intro j
    by_cases hj : j.val + 1 = n
    · obtain rfl : i₀ = j := Fin.ext (by omega)
      exact ⟨w₀, _, _, hm₀, by simp [change, cls], by simp, fun i hi => absurd i.isLt (by omega)⟩
    · have h1 : 0 < change (upper j.val) (l, a, t w₀ i₀) := by
        simp [change, upper, show j.val < i₀.val by omega]
      obtain ⟨m, hm, h2⟩ := exists_pos (f := fun m => - change (upper j.val) m)
        (by rw [sum_neg_map, hupp]; simp) hm₀ (by omega)
      obtain ⟨x, m, w⟩ := m
      rcases good_upper (hgood _ hm) (by simpa using h2) with
        ⟨v, i, w', j', rfl, rfl, rfl, hH, hj', hi⟩ | rfl | ⟨v, i, j', hij, rfl, rfl, rfl⟩
      · obtain rfl : j' = j := Fin.ext hj'
        refine ⟨w', _, _, hm, ?_, by simp, fun i' hi' =>
          ⟨v, hH, rfl, by rw [Fin.ext (hi'.symm.trans hi)]⟩⟩
        simp only [change, cls]
        split_ifs <;> simp
      · exact absurd hm (ha _ _)
      · exact absurd hm (hmove _ _ _ hij)
  choose u x m hM hu hy hlow using hstep
  have hinj : u.Injective := by
    intro j k hjk
    have := huniq (u k) _ (hjk ▸ hM j) _ (hM k) (by simpa [hjk] using hu j) (hu k)
    simpa using congrArg (fun m => m.2.2) this
  refine ⟨u, hinj, fun i j hij => ?_⟩
  obtain ⟨v, hH, hx, hm⟩ := hlow i j hij
  obtain ⟨k, rfl⟩ := Finite.surjective_of_injective hinj v
  have h1 := hraise (u k) j _ (hM i) (by
    rw [hx, hm]
    have : i ≠ j := fun h => by rw [h] at hij; omega
    simp [change, bal, this]) _ (hM k) (hu k)
  rwa [good_level (hgood _ (hM k)) (hy k) h1] at hH

/-! ### From a Hamiltonian path to a solution -/

open Classical in
/-- The position with a peg on the vertices that satisfy `A`. -/
private noncomputable def pos (A : Vert n → Prop) : Finset (Vert n) := Finset.univ.filter A

private theorem jump_pos {A B : Vert n → Prop} (x y w : Vert n) (hxy : (gadget H).Adj x y)
    (hyw : (gadget H).Adj y w) (hx : A x) (hy : A y) (hw : ¬A w)
    (hB : ∀ c, B c ↔ c = w ∨ c ≠ y ∧ c ≠ x ∧ A c) : Jump (gadget H) (pos A) (pos B) := by
  refine ⟨x, y, w, hxy, hyw, by simpa [pos], by simpa [pos], by simpa [pos], ?_⟩
  ext c
  simp [pos, hB]

/-- The pegs left when the vertices `t v i` with `(v, i) ∈ C` are cleared and the first `k`
pendant vertices of `q` are used up. -/
private def cleared (C : Finset (Fin n × Fin n)) (k : ℕ) : Vert n → Prop
  | t v i => (v, i) ∉ C
  | y v i => (v, i) ∉ C
  | leaf j => k ≤ j.val
  | z => False
  | q => False
  | _ => True

/-- The pegs left when the last peg to be moved is on level `j` of the path `u`. -/
private def walk (u : Fin n → Fin n) (j : Fin n) : Vert n → Prop
  | t v i => v = u j ∧ i = j
  | p v => ∃ i ≤ j, v = u i
  | leaf i => n * n + 2 ≤ i.val
  | r => True
  | _ => False

/-- Jumps lead from the position of `A` to the position of `B`. -/
private abbrev Reach (H : Fin n → Fin n → Prop) (A B : Vert n → Prop) : Prop :=
  Relation.ReflTransGen (Jump (gadget H)) (pos A) (pos B)

private theorem reach_open : Relation.ReflTransGen (Jump (gadget H)) (Finset.univ.erase r)
    (pos (cleared ∅ 2)) := by
  have h0 : Finset.univ.erase r = pos fun c : Vert n => c ≠ r := by ext; simp [pos]
  rw [h0]
  refine .head (jump_pos (B := fun c => c ≠ leaf ⟨0, by omega⟩ ∧ c ≠ q) (leaf ⟨0, by omega⟩) q r
    (by simp [adj_iff, Arc]) (by simp [adj_iff, Arc]) (by simp) (by simp) (by simp) fun c => ?_) <|
    .head (jump_pos (B := fun c => c ≠ leaf ⟨0, by omega⟩ ∧ c ≠ z ∧ c ≠ r) z r q
    (by simp [adj_iff, Arc]) (by simp [adj_iff, Arc]) (by simp) (by simp) (by simp) fun c => ?_) <|
    .single (jump_pos (leaf ⟨1, by omega⟩) q r (by simp [adj_iff, Arc]) (by simp [adj_iff, Arc])
      (by simp) (by simp) (by simp) fun c => ?_)
  · cases c <;> simp
  · cases c <;> simp
  · cases c with
    | leaf j =>
      simp only [cleared, ne_eq, reduceCtorEq, leaf.injEq, Fin.ext_iff, not_false_eq_true,
        true_and, false_or, and_true]
      omega
    | _ => simp [cleared]

private theorem reach_clear (C : Finset (Fin n × Fin n)) :
    Reach H (cleared ∅ 2) (cleared C (C.card + 2)) := by
  induction C using Finset.induction with
  | empty => exact .refl
  | insert c C hc ih =>
    obtain ⟨v, i⟩ := c
    have hk : C.card + 2 < n * n + 3 := by
      have := Finset.card_le_univ C
      simp only [Fintype.card_prod, Fintype.card_fin] at this
      omega
    refine ih.trans <| .head (jump_pos (B := fun c => c = z ∨ c ≠ q ∧
        cleared (insert (v, i) C) (C.card + 2) c) (t v i) (y v i) z
      (by simp [adj_iff, Arc]) (by simp [adj_iff, Arc]) hc hc (by simp [cleared]) fun c => ?_) <|
      .head (jump_pos (B := fun c => c = q ∨ c ≠ r ∧
        cleared (insert (v, i) C) (C.card + 2) c) z r q
      (by simp [adj_iff, Arc]) (by simp [adj_iff, Arc]) (by simp) (by simp [cleared])
      (by simp) fun c => ?_) <|
      .single (jump_pos (leaf ⟨C.card + 2, hk⟩) q r
      (by simp [adj_iff, Arc]) (by simp [adj_iff, Arc]) (by simp [cleared]) (by simp)
      (by simp) fun c => ?_)
    · cases c <;> simp [cleared, not_or]
    · cases c <;> simp [cleared]
    · cases c <;> simp [cleared, Finset.card_insert_of_notMem hc, Fin.ext_iff]
      omega

private theorem reach_walk {u : Fin n → Fin n} (hu : u.Injective)
    (hH : ∀ i j : Fin n, i.val + 1 = j.val → H (u i) (u j)) (hn : 0 < n) :
    Reach H (cleared Finset.univ (n * n + 2)) (walk u ⟨0, hn⟩) := by
  have hs := Finite.surjective_of_injective hu
  have key : ∀ k (hk : k < n), Reach H (cleared Finset.univ (n * n + 2))
      (walk u ⟨n - 1 - k, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine .single (jump_pos l a (t (u ⟨n - 1 - 0, by omega⟩) ⟨n - 1 - 0, by omega⟩)
        (by simp [adj_iff, Arc]) (by simp [adj_iff, Arc]; omega) (by simp [cleared])
        (by simp [cleared]) (by simp [cleared]) fun c => ?_)
      cases c with
      | p v =>
        obtain ⟨i, rfl⟩ := hs v
        simp only [cleared, walk, ne_eq, reduceCtorEq, not_false_eq_true, and_true, false_or,
          iff_true]
        exact ⟨i, by rw [Fin.le_def]; dsimp only; omega, rfl⟩
      | _ => simp [cleared, walk]
    | succ k ih =>
      intro hk
      have hj : (n - 1 - (k + 1)) + 1 = n - 1 - k := by omega
      have hij := hH ⟨n - 1 - (k + 1), by omega⟩ ⟨n - 1 - k, by omega⟩ hj
      refine (ih (by omega)).tail ?_
      generalize hj₁ : (⟨n - 1 - (k + 1), by omega⟩ : Fin n) = j₁ at hij
      generalize hj₂ : (⟨n - 1 - k, by omega⟩ : Fin n) = j₂ at hij
      have h12 : j₁.val + 1 = j₂.val := by rw [← hj₁, ← hj₂]; exact hj
      refine jump_pos (p (u j₂)) (t (u j₂) j₂) (t (u j₁) j₁)
        (by simp [adj_iff, Arc]) (by simp [adj_iff, Arc, h12, hij]) ⟨j₂, le_rfl, rfl⟩
        ⟨rfl, rfl⟩ (by simp [walk, Fin.ext_iff]; omega) fun c => ?_
      cases c with
      | p v =>
        simp only [walk, ne_eq, reduceCtorEq, p.injEq, not_false_eq_true, true_and, false_or]
        constructor
        · rintro ⟨i, hi, rfl⟩
          have hi' : i.val ≤ j₁.val := hi
          refine ⟨fun h => ?_, i, by rw [Fin.le_def]; omega, rfl⟩
          rw [hu h] at hi'
          omega
        · rintro ⟨h, i, hi, rfl⟩
          have hi' : i.val ≤ j₂.val := hi
          have hne := Fin.val_ne_of_ne fun h' : i = j₂ => h (by rw [h'])
          exact ⟨i, by rw [Fin.le_def]; omega, rfl⟩
      | _ => simp [walk]
  have := key (n - 1) (by omega)
  simpa using this

/-- **From a Hamiltonian path to a solution.** -/
private theorem solvable_of_path {u : Fin n → Fin n} (hu : u.Injective)
    (hH : ∀ i j : Fin n, i.val + 1 = j.val → H (u i) (u j)) (hn : 0 < n) :
    SolvableFrom (gadget H) r := by
  refine ⟨pos fun c => c = r, reach_open.trans <| (reach_clear Finset.univ).trans ?_,
    Finset.card_eq_one.2 ⟨r, by ext; simp [pos]⟩⟩
  rw [show (Finset.univ : Finset (Fin n × Fin n)).card = n * n by simp]
  refine (reach_walk hu hH hn).trans <|
    .head (jump_pos (B := fun c => c = z ∨ c = r ∨ c = leaf ⟨n * n + 2, by omega⟩) (p (u ⟨0, hn⟩))
      (t (u ⟨0, hn⟩) ⟨0, hn⟩) z (by simp [adj_iff, Arc]) (by simp [adj_iff, Arc])
      ⟨_, le_rfl, rfl⟩ ⟨rfl, rfl⟩ (by simp [walk]) fun c => ?_) <|
    .head (jump_pos (B := fun c => c = q ∨ c = leaf ⟨n * n + 2, by omega⟩) z r q
      (by simp [adj_iff, Arc]) (by simp [adj_iff, Arc]) (by simp) (by simp) (by simp)
      fun c => ?_) <|
    .single (jump_pos (leaf ⟨n * n + 2, by omega⟩) q r (by simp [adj_iff, Arc])
      (by simp [adj_iff, Arc]) (by simp) (by simp) (by simp) fun c => ?_)
  · cases c with
    | p v =>
      simp only [walk, ne_eq, reduceCtorEq, p.injEq, not_false_eq_true, true_and, or_self,
        false_or, false_iff, not_and]
      rintro h ⟨i, hi, hv⟩
      exact h (by rw [hv, show i = ⟨0, hn⟩ from Fin.ext (Nat.le_zero.1 hi)])
    | leaf j =>
      simp only [walk, ne_eq, reduceCtorEq, leaf.injEq, not_false_eq_true, true_and, false_or,
        Fin.ext_iff]
      omega
    | _ => simp [walk]
  · cases c <;> simp
  · cases c <;> simp

/-! ### The numbered graph -/

/-- The arcs of the graph, with `t v i`, `y v i`, `p v` and the pendant vertex `j` numbered
`n * i + v`, `n * n + (n * i + v)`, `2 * (n * n) + v` and `2 * (n * n) + n + j`, and `a`, `z`, `q`,
`l`, `r` numbered after them in this order. The edges of the instance are read by `e`. -/
private def arcB (n : ℕ) (e : ℕ → ℕ → Bool) (c d : ℕ) : Bool :=
  decide (c < n * n) && decide (d < n * n) && decide (c / n + 1 = d / n) &&
      (e (c % n) (d % n) || e (d % n) (c % n)) ||
    decide (d < n * n) && decide (c = n * n + d) ||
    decide (n * n ≤ c) && decide (c < 2 * (n * n)) && decide (d = 3 * (n * n) + n + 4) ||
    decide (d < n * n) && decide (2 * (n * n) ≤ c) && decide (c = 2 * (n * n) + d % n) ||
    decide (c < n * n) && decide (c / n + 1 = n) && decide (d = 3 * (n * n) + n + 3) ||
    decide (c < n) && decide (d = 3 * (n * n) + n + 4) ||
    decide (c = 3 * (n * n) + n + 6) && decide (d = 3 * (n * n) + n + 3) ||
    decide (c = 3 * (n * n) + n + 7) && decide (d = 3 * (n * n) + n + 4) ||
    decide (c = 3 * (n * n) + n + 7) && decide (d = 3 * (n * n) + n + 5) ||
    decide (2 * (n * n) + n ≤ c) && decide (c < 3 * (n * n) + n + 3) &&
      decide (d = 3 * (n * n) + n + 5)

/-- The number of vertices of the graph. -/
private def order (n : ℕ) : ℕ := 3 * (n * n) + n + 8

/-- The edge list of the graph. -/
private def edges (n : ℕ) (e : ℕ → ℕ → Bool) : List (ℕ × ℕ) :=
  (List.range (order n)).flatMap fun c => (List.range c).flatMap fun d =>
    if arcB n e c d || arcB n e d c then [(c, d)] else []

private theorem mem_edges {n : ℕ} {e : ℕ → ℕ → Bool} {c d : ℕ} : (c, d) ∈ edges n e ↔
    c < order n ∧ d < c ∧ (arcB n e c d = true ∨ arcB n e d c = true) := by
  simp only [edges, List.mem_flatMap, List.mem_range, List.mem_ite_nil_right, List.mem_singleton,
    Bool.or_eq_true, Prod.mk.injEq]
  constructor
  · rintro ⟨c', hc, d', hd, h, rfl, rfl⟩
    exact ⟨hc, hd, h⟩
  · rintro ⟨hc, hd, h⟩
    exact ⟨c, hc, d, hd, h, rfl, rfl⟩

private theorem wellFormed_edges (n : ℕ) (e : ℕ → ℕ → Bool) :
    WellFormed (order n, edges n e) := by
  refine ⟨?_, fun x hx => ?_⟩
  · refine List.nodup_flatMap.2 ⟨fun c _ => List.nodup_flatMap.2 ⟨fun d _ => ?_, ?_⟩, ?_⟩
    · split_ifs <;> simp
    · refine List.nodup_range.pairwise_of_forall_ne fun d _ d' _ hd => ?_
      simp only [Function.onFun, List.disjoint_left, List.mem_ite_nil_right, List.mem_singleton]
      rintro x ⟨-, rfl⟩ ⟨-, h⟩
      exact hd (Prod.ext_iff.1 h).2
    · refine List.nodup_range.pairwise_of_forall_ne fun c _ c' _ hc => ?_
      simp only [Function.onFun, List.disjoint_left, List.mem_flatMap, List.mem_ite_nil_right,
        List.mem_singleton]
      rintro x ⟨d, -, -, rfl⟩ ⟨d', -, -, h⟩
      exact hc (Prod.ext_iff.1 h).1
  · obtain ⟨c, d⟩ := x
    obtain ⟨h1, h2, -⟩ := mem_edges.1 hx
    exact ⟨h1, h2.trans h1, h2.ne', fun h => absurd (mem_edges.1 h).2.1 (not_lt.2 h2.le)⟩

/-! ### The numbered graph is the graph of the construction -/

/-- The numbering of the vertices. -/
private def numEquiv (n : ℕ) : Vert n ≃ Fin (order n) :=
  ((vertEquiv n).trans (((Equiv.refl _).sumCongr (((Equiv.refl _).sumCongr
    (((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv)).trans
      ((finProdFinEquiv.sumCongr (.refl _)).trans finSumFinEquiv))).trans
        ((finProdFinEquiv.sumCongr (.refl _)).trans finSumFinEquiv))).trans
    (finCongr (by unfold order; ring))

/-- The number of a vertex. -/
private def num (x : Vert n) : ℕ := (numEquiv n x).val

private theorem num_t (v i : Fin n) : num (t v i) = v.val + n * i.val := rfl

private theorem num_y (v i : Fin n) : num (y v i) = n * n + (v.val + n * i.val) := rfl

private theorem num_p (v : Fin n) : num (p v) = 2 * (n * n) + v.val :=
  (show _ = n * n + (n * n + v.val) from rfl).trans (by omega)

private theorem num_leaf (j : Fin (n * n + 3)) : num (leaf j) = 2 * (n * n) + n + j.val :=
  (show _ = n * n + (n * n + (n + j.val)) from rfl).trans (by omega)

private theorem num_a : num (a : Vert n) = 3 * (n * n) + n + 3 :=
  (show _ = n * n + (n * n + (n + (n * n + 3 + 0))) from rfl).trans (by omega)

private theorem num_z : num (z : Vert n) = 3 * (n * n) + n + 4 :=
  (show _ = n * n + (n * n + (n + (n * n + 3 + 1))) from rfl).trans (by omega)

private theorem num_q : num (q : Vert n) = 3 * (n * n) + n + 5 :=
  (show _ = n * n + (n * n + (n + (n * n + 3 + 2))) from rfl).trans (by omega)

private theorem num_l : num (l : Vert n) = 3 * (n * n) + n + 6 :=
  (show _ = n * n + (n * n + (n + (n * n + 3 + 3))) from rfl).trans (by omega)

private theorem num_r : num (r : Vert n) = 3 * (n * n) + n + 7 :=
  (show _ = n * n + (n * n + (n + (n * n + 3 + 4))) from rfl).trans (by omega)

private theorem num_injective : (num (n := n)).Injective := fun _ _ h =>
  (numEquiv n).injective (Fin.ext h)

-- The vertex `t v i` with a given number.
private theorem exists_cell {c : ℕ} (h : c < n * n) :
    ∃ v i : Fin n, v.val = c % n ∧ i.val = c / n ∧ v.val + n * i.val = c :=
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
  ⟨⟨c % n, Nat.mod_lt _ hn⟩, ⟨c / n, Nat.div_lt_of_lt_mul h⟩, rfl, rfl, Nat.mod_add_div c n⟩

private theorem cell (v i : Fin n) : v.val + n * i.val < n * n ∧ (v.val + n * i.val) % n = v.val ∧
    (v.val + n * i.val) / n = i.val := by
  refine ⟨?_, ?_, ?_⟩
  · calc v.val + n * i.val < n * (i.val + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ n * n := Nat.mul_le_mul_left _ i.isLt
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.isLt]
  · rw [Nat.add_mul_div_left _ _ v.pos, Nat.div_eq_of_lt v.isLt, zero_add]

private theorem arc_of_arcB {e : ℕ → ℕ → Bool} {c d : ℕ} (h : arcB n e c d = true) :
    ∃ x w : Vert n, num x = c ∧ num w = d ∧
      Arc (fun v w : Fin n => e v.val w.val = true ∨ e w.val v.val = true) x w := by
  simp only [arcB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨v, i, hv, hi, hc⟩ := exists_cell h1
    obtain ⟨w, j, hw, hj, hd⟩ := exists_cell h2
    exact ⟨t v i, t w j, by rw [num_t, hc], by rw [num_t, hd], by
      simpa only [Arc, hv, hw, hi, hj] using ⟨h4, h3⟩⟩
  · obtain ⟨h1, rfl⟩ := h
    obtain ⟨v, i, -, -, hc⟩ := exists_cell h1
    exact ⟨y v i, t v i, by rw [num_y, hc], by rw [num_t, hc], rfl, rfl⟩
  · obtain ⟨⟨h1, h2⟩, rfl⟩ := h
    obtain ⟨v, i, -, -, hc⟩ := exists_cell (n := n) (c := c - n * n) (by omega)
    exact ⟨y v i, z, by rw [num_y, hc]; omega, num_z, trivial⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨v, i, hv, -, hc⟩ := exists_cell h1
    exact ⟨p v, t v i, by rw [num_p, h3, hv], by rw [num_t, hc], rfl⟩
  · obtain ⟨⟨h1, h2⟩, rfl⟩ := h
    obtain ⟨v, i, -, hi, hc⟩ := exists_cell h1
    exact ⟨t v i, a, by rw [num_t, hc], num_a, by simpa only [Arc, hi] using h2⟩
  · obtain ⟨h1, rfl⟩ := h
    obtain ⟨v, i, -, hi, hc⟩ := exists_cell (h1.trans_le (Nat.le_mul_self n))
    exact ⟨t v i, z, by rw [num_t, hc], num_z, by simpa only [Arc, hi] using Nat.div_eq_of_lt h1⟩
  · exact ⟨l, a, by rw [num_l, h.1], by rw [num_a, h.2], trivial⟩
  · exact ⟨r, z, by rw [num_r, h.1], by rw [num_z, h.2], trivial⟩
  · exact ⟨r, q, by rw [num_r, h.1], by rw [num_q, h.2], trivial⟩
  · obtain ⟨⟨h1, h2⟩, rfl⟩ := h
    exact ⟨leaf ⟨c - (2 * (n * n) + n), by omega⟩, q, by rw [num_leaf]; dsimp only; omega,
      num_q, trivial⟩

private theorem arcB_of_arc {e : ℕ → ℕ → Bool} {x w : Vert n}
    (h : Arc (fun v w : Fin n => e v.val w.val = true ∨ e w.val v.val = true) x w) :
    arcB n e (num x) (num w) = true := by
  simp only [arcB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  cases x <;> cases w <;> simp only [Arc] at h
  case t.t v i w j =>
    obtain ⟨h1, h2, h3⟩ := cell v i
    obtain ⟨h4, h5, h6⟩ := cell w j
    iterate 9 apply Or.inl
    rw [num_t, num_t, h2, h3, h5, h6]
    exact ⟨⟨⟨h1, h4⟩, h.2⟩, h.1⟩
  case y.t v i w j =>
    obtain ⟨rfl, rfl⟩ := h
    iterate 8 apply Or.inl
    exact .inr ⟨(cell v i).1, rfl⟩
  case y.z v i =>
    have := (cell v i).1
    iterate 7 apply Or.inl
    rw [num_y, num_z]
    exact .inr ⟨⟨by omega, by omega⟩, rfl⟩
  case p.t v w j =>
    subst h
    obtain ⟨h4, h5, -⟩ := cell v j
    iterate 6 apply Or.inl
    rw [num_p, num_t]
    exact .inr ⟨⟨h4, by omega⟩, by rw [h5]⟩
  case t.a v i =>
    obtain ⟨h1, -, h3⟩ := cell v i
    iterate 5 apply Or.inl
    rw [num_t, num_a]
    exact .inr ⟨⟨h1, by rw [h3, h]⟩, rfl⟩
  case t.z v i =>
    iterate 4 apply Or.inl
    rw [num_t, num_z, h]
    exact .inr ⟨by simp, rfl⟩
  case l.a =>
    iterate 3 apply Or.inl
    exact .inr ⟨num_l, num_a⟩
  case r.z =>
    iterate 2 apply Or.inl
    exact .inr ⟨num_r, num_z⟩
  case r.q => exact .inl (.inr ⟨num_r, num_q⟩)
  case leaf.q j =>
    have := j.isLt
    rw [num_leaf, num_q]
    exact .inr ⟨⟨by omega, by omega⟩, rfl⟩

private theorem arcB_num {e : ℕ → ℕ → Bool} (x w : Vert n) : arcB n e (num x) (num w) = true ↔
    Arc (fun v w : Fin n => e v.val w.val = true ∨ e w.val v.val = true) x w := by
  refine ⟨fun h => ?_, arcB_of_arc⟩
  obtain ⟨x', w', hx, hw, h'⟩ := arc_of_arcB h
  rwa [num_injective hx, num_injective hw] at h'

private theorem adj_num {e : ℕ → ℕ → Bool} (x w : Vert n) :
    (Graph (order n, edges n e)).Adj (numEquiv n x) (numEquiv n w) ↔
      (gadget fun v w : Fin n => e v.val w.val = true ∨ e w.val v.val = true).Adj x w := by
  have h1 := arcB_num (e := e) x w
  have h2 := arcB_num (e := e) w x
  have h3 : ∀ x : Vert n, num x < order n := fun x => (numEquiv n x).isLt
  have h4 : num x = num w ↔ x = w := num_injective.eq_iff
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq,
    EmbeddingLike.apply_eq_iff_eq]
  change ¬x = w ∧ ((num x, num w) ∈ edges n e ∨ (num w, num x) ∈ edges n e) ↔ _
  rw [mem_edges, mem_edges, adj_iff, ← h1, ← h2, ← h4]
  constructor
  · tauto
  · intro h
    have hne : num x ≠ num w := fun he => (gadget _).ne_of_adj
      (adj_iff.2 (h.imp h1.1 h2.1)) (h4.1 he)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨hne, .inr ⟨h3 w, hlt, h.symm⟩⟩
    · exact ⟨hne, .inl ⟨h3 x, hlt, h⟩⟩

private theorem solvableFrom_map {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {G' : SimpleGraph W} (f : V ≃ W)
    (h : ∀ x y, G'.Adj (f x) (f y) ↔ G.Adj x y) {s : V} (hs : SolvableFrom G s) :
    SolvableFrom G' (f s) := by
  obtain ⟨Q, hQ, hc⟩ := hs
  refine ⟨Q.map f.toEmbedding, ?_, by rwa [Finset.card_map]⟩
  have h0 : Finset.univ.erase (f s) = (Finset.univ.erase s).map f.toEmbedding := by
    rw [Finset.map_erase, Finset.map_univ_equiv]; rfl
  rw [h0]
  refine Relation.ReflTransGen.lift (fun P : Finset V => P.map f.toEmbedding) ?_ _ _ hQ
  rintro P R ⟨x, y, z, hxy, hyz, hx, hy, hz, rfl⟩
  refine ⟨f x, f y, f z, (h _ _).2 hxy, (h _ _).2 hyz, by simpa, by simpa, by simpa, ?_⟩
  simp [Finset.map_insert, Finset.map_erase]

/-- **Correctness of the reduction.** The graph built from a relation given by `e` is solvable
exactly when the vertices can be listed so that consecutive ones are related. -/
private theorem feasible_iff {e : ℕ → ℕ → Bool} (hn : 0 < n) :
    PegSolitaireOnGraphsFeasible (order n, edges n e) ↔ ∃ u : Fin n → Fin n, u.Injective ∧
      ∀ i j : Fin n, i.val + 1 = j.val →
        (e (u i).val (u j).val = true ∨ e (u j).val (u i).val = true) := by
  constructor
  · rintro ⟨s, hs⟩
    refine path_of_solvable (H := fun v w : Fin n => e v.val w.val = true ∨ e w.val v.val = true)
      (solvableFrom_map (numEquiv n).symm (fun x w => ?_) hs)
    rw [← adj_num]; simp
  · rintro ⟨u, hu, hH⟩
    exact ⟨_, solvableFrom_map (numEquiv n) adj_num (solvable_of_path hu hH hn)⟩

/-! ### The reduction on bit strings -/

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
  Cslib.Complexity.PolynomialEncoding.BinaryNatArith
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyDelimit)
open HamiltonianPathUndirected (HamiltonianPathUndirectedInstance hamiltonianPathUndirectedDec
  HamiltonianPathUndirectedFeasible)

private theorem polyNum {f g : List Bool → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => f s + g s) ∧ IsPolyTime (fun s => f s * g s) ∧
      IsPolyTime (fun s => f s / g s) ∧ IsPolyTime (fun s => f s % g s) ∧
      IsPolyTime (fun s => decide (f s < g s)) ∧ IsPolyTime (fun s => decide (f s ≤ g s)) ∧
      IsPolyTime (fun s => decide (f s = g s)) := by
  refine ⟨PolyTime.comp2 hf hg isPolyTime_natAdd, PolyTime.comp2 hf hg isPolyTime_natMul,
    PolyTime.comp2 hf hg isPolyTime_natDiv, PolyTime.comp2 hf hg isPolyTime_natMod,
    PolyTime.comp2 hf hg isPolyTime_natLt, PolyTime.comp2 hf hg isPolyTime_natLe, ?_⟩
  simpa [decode_encodeNat] using polyNatEq (hf.comp PolyTime.natBits) (hg.comp PolyTime.natBits)

/-- The number of vertices of the raw instance `x`. -/
private def numRaw (x : List Bool) : ℕ := decodeNat (firstFrame x)

/-- The pair of numbers that a raw pair encodes. -/
private def ends (e : List Bool) : ℕ × ℕ := (decodeNat (firstFrame e), decodeNat (afterFrame e))

private theorem polyEnds : IsPolyTime (fun e => (ends e).1) ∧ IsPolyTime fun e => (ends e).2 :=
  ⟨polyFirstFrame.comp PolyTime.bitsNat, polyAfterFrame.comp PolyTime.bitsNat⟩

/-- The pair `(u, v)` in a raw edge list. -/
private def memRaw (E : List Bool) (u v : ℕ) : Bool :=
  anyF (fun c e => decide (ends e = ends c)) (delimit (encodeNat u) ++ encodeNat v) E

private theorem polyMem {E : List Bool → List Bool} {u v : List Bool → ℕ} (hE : IsPolyTime E)
    (hu : IsPolyTime u) (hv : IsPolyTime v) : IsPolyTime fun s => memRaw (E s) (u s) (v s) := by
  refine polyAnyF ?_ (polyPack (hu.comp PolyTime.natBits) (hv.comp PolyTime.natBits)) hE
  simpa only [Prod.ext_iff, Bool.decide_and, Function.comp_def] using combine Bool.and
    (polyNum (polyAfterFrame.comp polyEnds.1) (polyFirstFrame.comp polyEnds.1)).2.2.2.2.2.2
    (polyNum (polyAfterFrame.comp polyEnds.2) (polyFirstFrame.comp polyEnds.2)).2.2.2.2.2.2

private theorem polyArc {E : List Bool → List Bool} {n c d : List Bool → ℕ} (hE : IsPolyTime E)
    (hn : IsPolyTime n) (hc : IsPolyTime c) (hd : IsPolyTime d) :
    IsPolyTime fun s => arcB (n s) (memRaw (E s)) (c s) (d s) := by
  have hk (k : ℕ) : IsPolyTime fun _ : List Bool => k := PolyTime.const k
  have add {f g : List Bool → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) := (polyNum hf hg).1
  have mul {f g : List Bool → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) := (polyNum hf hg).2.1
  have dv {f g : List Bool → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) := (polyNum hf hg).2.2.1
  have md {f g : List Bool → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) := (polyNum hf hg).2.2.2.1
  have lt {f g : List Bool → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :=
    (polyNum hf hg).2.2.2.2.1
  have le {f g : List Bool → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :=
    (polyNum hf hg).2.2.2.2.2.1
  have eq {f g : List Bool → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :=
    (polyNum hf hg).2.2.2.2.2.2
  have hN := mul hn hn
  have h2 := mul (hk 2) hN
  have h3 := add (mul (hk 3) hN) hn
  have and {f g : List Bool → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :=
    combine Bool.and hf hg
  have or {f g : List Bool → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :=
    combine Bool.or hf hg
  exact or (or (or (or (or (or (or (or (or
    (and (and (and (lt hc hN) (lt hd hN)) (eq (add (dv hc hn) (hk 1)) (dv hd hn)))
      (or (polyMem hE (md hc hn) (md hd hn)) (polyMem hE (md hd hn) (md hc hn))))
    (and (lt hd hN) (eq hc (add hN hd))))
    (and (and (le hN hc) (lt hc h2)) (eq hd (add h3 (hk 4)))))
    (and (and (lt hd hN) (le h2 hc)) (eq hc (add h2 (md hd hn)))))
    (and (and (lt hc hN) (eq (add (dv hc hn) (hk 1)) hn)) (eq hd (add h3 (hk 3)))))
    (and (lt hc hn) (eq hd (add h3 (hk 4)))))
    (and (eq hc (add h3 (hk 6))) (eq hd (add h3 (hk 3)))))
    (and (eq hc (add h3 (hk 7))) (eq hd (add h3 (hk 4)))))
    (and (eq hc (add h3 (hk 7))) (eq hd (add h3 (hk 5)))))
    (and (and (le (add h2 hn) hc) (lt hc (add h3 (hk 3)))) (eq hd (add h3 (hk 5))))

private theorem ends_eq {b : List Bool} {e : ℕ × ℕ} (h : bitDecode b = some e) : ends b = e :=
  have h' := decode_pair_fields (a := e.1) (b := e.2) h
  Prod.ext (PolyTime.decodeNat_of_decode h'.1) (PolyTime.decodeNat_of_decode h'.2)

private theorem mem_iff {E : List Bool} {es : List (ℕ × ℕ)} (hE : bitDecode E = some es)
    (u v : ℕ) : memRaw E u v = decide ((u, v) ∈ es) := by
  have hc : ends (delimit (encodeNat u) ++ encodeNat v) = (u, v) := by
    simp [ends, decode_encodeNat]
  rw [memRaw, anyF_decode (Q := fun e => decide (e = (u, v))) hE fun b e hb => by
    rw [ends_eq hb, hc], Bool.eq_iff_iff]
  simp

/-- The number of edges of the raw instance `x`. -/
private def edgeCount (x : List Bool) : ℕ := (FrameMap.frameMarks (afterFrame x)).length

private theorem edgeCount_eq {x : List Bool} {es : List (ℕ × ℕ)}
    (h : bitDecode (afterFrame x) = some es) : edgeCount x = es.length := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.1 h
  rw [edgeCount, blocks_decode_sound hb, FrameMap.frameMarks_frames, List.length_replicate,
    length_eq_of_mapM_eq_some _ hm]

private theorem length_flatMap_range (f : ℕ → List Bool) (n : ℕ) :
    ((List.range n).flatMap f).length = ∑ k ∈ Finset.range n, (f k).length := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih,
      Finset.sum_range_succ]; simp

/-- The number of vertices of the raw instance `x`, cut off at `2 * edgeCount x + 1`. -/
private def size (x : List Bool) : ℕ := ((List.range (2 * edgeCount x + 1)).flatMap fun k =>
  if decide (k < numRaw x) then [false] else []).length

private theorem size_eq {x : List Bool} (h : numRaw x ≤ 2 * edgeCount x + 1) :
    size x = numRaw x := by
  rw [size, length_flatMap_range]
  simp only [decide_eq_true_eq, apply_ite List.length, List.length_singleton, List.length_nil,
    Finset.sum_boole, Nat.cast_id]
  rw [show (Finset.range (2 * edgeCount x + 1)).filter (· < numRaw x) = Finset.range (numRaw x) by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.card_range]

/-- One mark for each pair of vertices that is an entry of the raw edge list. -/
private def entries (x : List Bool) : List Bool := (List.range (size x)).flatMap fun u =>
  (List.range (size x)).flatMap fun v => if memRaw (afterFrame x) u v then [false] else []

private theorem entries_length {x : List Bool} {n : ℕ} {es : List (ℕ × ℕ)}
    (hE : bitDecode (afterFrame x) = some es) (hs : size x = n)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : (entries x).length = es.length ↔ es.Nodup := by
  have h : (entries x).length = es.toFinset.card := by
    simp only [entries, length_flatMap_range, mem_iff hE, decide_eq_true_eq, hs,
      apply_ite List.length, List.length_singleton, List.length_nil]
    rw [← Finset.sum_product', Finset.sum_boole, Nat.cast_id]
    congr 1
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hb _ h, h⟩⟩
  rw [h, List.card_toFinset]
  exact ⟨fun h => List.dedup_eq_self.1 ((List.dedup_sublist es).eq_of_length h),
    fun h => by rw [h.dedup]⟩

/-- An edge `e` of the raw edge list `E` on `N` vertices, read on `delimit N ++ E`. -/
private def edgeRaw (c e : List Bool) : Bool :=
  decide ((ends e).1 < numRaw c) && decide ((ends e).2 < numRaw c) &&
    !decide ((ends e).1 = (ends e).2) && !memRaw (afterFrame c) (ends e).2 (ends e).1

/-- The raw instance `x` is well formed and has at most `2 * edgeCount x + 1` vertices. -/
private def validRaw (x : List Bool) : Bool :=
  (bitDecode (α := HamiltonianPathUndirectedInstance) x).isSome && decide (0 < numRaw x) &&
    decide (numRaw x ≤ 2 * edgeCount x + 1) && allF edgeRaw x (afterFrame x) &&
    decide ((entries x).length = edgeCount x)

private theorem validRaw_iff {x : List Bool} {i : HamiltonianPathUndirectedInstance}
    (h : bitDecode x = some i) : validRaw x = true ↔
      HamiltonianPathUndirected.WellFormed i ∧ i.1 ≤ 2 * i.2.length + 1 := by
  obtain ⟨n, es⟩ := i
  obtain ⟨hn, hE⟩ := decode_pair_fields h
  have hn' : numRaw x = n := PolyTime.decodeNat_of_decode hn
  have hall : allF edgeRaw x (afterFrame x) = es.all fun e => decide (e.1 < n) &&
      decide (e.2 < n) && !decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ es) :=
    allF_decode hE fun b e hb => by rw [edgeRaw, ends_eq hb, hn', mem_iff hE]
  simp only [validRaw, h, Option.isSome_some, hall, hn', edgeCount_eq hE, Bool.true_and,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, HamiltonianPathUndirected.WellFormed]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have hs : size x = n := by rw [size_eq (by rw [hn', edgeCount_eq hE]; exact h2), hn']
    refine ⟨⟨h1, (entries_length hE hs fun e he => (h3 e he).1.1).1 h4, fun e he => ?_⟩, h2⟩
    obtain ⟨⟨⟨h5, h6⟩, h7⟩, h8⟩ := h3 e he
    exact ⟨h5, h6, h7, h8⟩
  · rintro ⟨⟨h1, h3, h4⟩, h2⟩
    have hs : size x = n := by rw [size_eq (by rw [hn', edgeCount_eq hE]; exact h2), hn']
    exact ⟨⟨⟨h1, h2⟩, fun e he => ⟨⟨⟨(h4 e he).1, (h4 e he).2.1⟩, (h4 e he).2.2.1⟩,
      (h4 e he).2.2.2⟩⟩, (entries_length hE hs fun e he => ⟨(h4 e he).1, (h4 e he).2.1⟩).2 h3⟩

/-- The entry `(c, d)` of the edge list of the graph, if it is one. -/
private def pairRaw (x : List Bool) (c d : ℕ) : List Bool :=
  if arcB (numRaw x) (memRaw (afterFrame x)) c d || arcB (numRaw x) (memRaw (afterFrame x)) d c
  then delimit (delimit (encodeNat c) ++ encodeNat d) else []

/-- **The reduction** on bit strings. -/
private def reduceRaw (x : List Bool) : List Bool :=
  if validRaw x then delimit (encodeNat (order (numRaw x))) ++
    (List.range (order (size x))).flatMap fun c => (List.range c).flatMap fun d => pairRaw x c d
  else []

private theorem reduceRaw_eq {x : List Bool} {i : HamiltonianPathUndirectedInstance}
    (h : bitDecode x = some i) (hv : validRaw x = true) :
    reduceRaw x = bitEncode ((order i.1, edges i.1 fun u v => decide ((u, v) ∈ i.2)) :
      PegSolitaireOnGraphsInstance) := by
  obtain ⟨n, es⟩ := i
  obtain ⟨hn, hE⟩ := decode_pair_fields h
  have hn' : numRaw x = n := PolyTime.decodeNat_of_decode hn
  have hs : size x = n := by
    rw [size_eq (by rw [hn', edgeCount_eq hE]; exact ((validRaw_iff h).1 hv).2), hn']
  have hm : memRaw (afterFrame x) = fun u v => decide ((u, v) ∈ es) :=
    funext fun u => funext fun v => mem_iff hE u v
  rw [reduceRaw, ite_eq_left hv, hs, hn']
  change _ = delimit (encodeNat (order n)) ++ bitEncode (edges n fun u v => decide ((u, v) ∈ es))
  congr 1
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, edges, List.flatMap_assoc]
  congr 1
  funext c
  rw [List.flatMap_assoc]
  congr 1
  funext d
  rw [pairRaw, hn', hm]
  split_ifs
  · rw [List.flatMap_singleton]; rfl
  · rfl

private theorem polyReduceRaw : IsPolyTime reduceRaw := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hk (k : ℕ) : IsPolyTime fun _ : List Bool => k := PolyTime.const k
  have hnum : IsPolyTime numRaw := hF.comp PolyTime.bitsNat
  have hmark : IsPolyTime fun x => FrameMap.frameMarks (afterFrame x) :=
    hA.comp (StreamScan.polyScan _ _ _)
  have hcount : IsPolyTime edgeCount := hmark.comp PolyTime.length
  have hbound := (polyNum (polyNum (hk 2) hcount).2.1 (hk 1)).1
  have hsize : PolyCount size := PolyCount.length <| polyFlatMapRange
    (((PolyCount.const 2).mul (PolyCount.length hmark)).add (.const 1))
    (polyIte (polyNum (hF.comp PolyTime.length) (hA.comp hnum)).2.2.2.2.1 (polyConst [false])
      (polyConst []))
  have hidx : IsPolyTime fun s => (firstFrame (afterFrame s)).length :=
    (hA.comp hF).comp PolyTime.length
  have hentries : IsPolyTime entries := polyFlatMapRange hsize <|
    polyFlatMapRange (hA.comp hsize) (polyIte (polyMem ((hA.comp hA).comp hA) hidx
      (hF.comp PolyTime.length)) (polyConst [false]) (polyConst []))
  have hedge : IsPolyTime fun s => edgeRaw (firstFrame s) (afterFrame s) := by
    have hu := hA.comp polyEnds.1
    have hv := hA.comp polyEnds.2
    exact combine Bool.and (combine Bool.and (combine Bool.and
      (polyNum hu (hF.comp hnum)).2.2.2.2.1 (polyNum hv (hF.comp hnum)).2.2.2.2.1)
      (polyNotB (polyNum hu hv).2.2.2.2.2.2)) (polyNotB (polyMem (hF.comp hA) hv hu))
  have hdec : PolyDecodable HamiltonianPathUndirectedInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hid : IsPolyTime fun x : List Bool => x := PolyTime.polyId
  have hvalid : IsPolyTime validRaw := combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (hdec _ hid) (polyNum (hk 0) hnum).2.2.2.2.1)
    (polyNum hnum hbound).2.2.2.2.2.1) (polyAllF hedge hid hA))
    (polyNum (hentries.comp PolyTime.length) hcount).2.2.2.2.2.2
  have horder : PolyCount fun x => order (size x) :=
    (((PolyCount.const 3).mul (hsize.mul hsize)).add hsize).add (.const 8)
  have horder' : IsPolyTime fun x => order (numRaw x) :=
    (polyNum (polyNum (polyNum (hk 3) (polyNum hnum hnum).2.1).2.1 hnum).1 (hk 8)).1
  have hd : IsPolyTime fun s => (firstFrame s).length := hF.comp PolyTime.length
  have hx := hA.comp hA
  have hpair : IsPolyTime fun s => pairRaw (afterFrame (afterFrame s))
      (firstFrame (afterFrame s)).length (firstFrame s).length :=
    polyIte (combine Bool.or (polyArc (hx.comp hA) (hx.comp hnum) hidx hd)
        (polyArc (hx.comp hA) (hx.comp hnum) hd hidx))
      ((polyPack (hidx.comp PolyTime.natBits) (hd.comp PolyTime.natBits)).comp polyDelimit)
      (polyConst [])
  exact polyIte hvalid (polyPack (horder'.comp PolyTime.natBits)
    (polyFlatMapRange horder (polyFlatMapRange (PolyCount.length hF) hpair))) (polyConst [])

/-! ### SAT reduces to SOLVABILITY OF PEG SOLITAIRE ON GRAPHS -/

/-- A Hamiltonian path as an injective listing of the vertices. -/
private theorem hamFeasible_iff {n : ℕ} {es : List (ℕ × ℕ)} :
    HamiltonianPathUndirectedFeasible (n, es) ↔ ∃ u : Fin n → Fin n, u.Injective ∧
      ∀ i j : Fin n, i.val + 1 = j.val →
        ((u i).val, (u j).val) ∈ es ∨ ((u j).val, (u i).val) ∈ es := by
  constructor
  · rintro ⟨l, hd, hl, -, ha⟩
    change l.length = n at hl
    refine ⟨fun i => l[i.val], fun i j h => Fin.ext ((hd.getElem_inj_iff).1 h), fun i j h => ?_⟩
    have := ((SimpleGraph.fromRel_adj _ _ _).1 (ha i.val (by omega))).2
    simpa only [h] using this
  · rintro ⟨u, hu, ha⟩
    refine ⟨List.ofFn u, List.nodup_ofFn.2 hu, List.length_ofFn, fun v =>
      List.mem_ofFn.2 (Finite.surjective_of_injective hu v), fun j h => ?_⟩
    have h' : j + 1 < n := by simpa using h
    rw [List.getElem_ofFn, List.getElem_ofFn]
    exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun he => absurd (Fin.val_eq_of_eq (hu he)) (by simp),
      ha ⟨j, by omega⟩ ⟨j + 1, h'⟩ rfl⟩

/-- Every vertex of a graph with a Hamiltonian path and at least two vertices is on an edge. -/
private theorem le_of_hamFeasible {n : ℕ} {es : List (ℕ × ℕ)}
    (h : HamiltonianPathUndirectedFeasible (n, es)) : n ≤ 2 * es.length + 1 := by
  obtain ⟨u, hu, ha⟩ := hamFeasible_iff.1 h
  rcases Nat.lt_or_ge n 2 with hn | hn
  · omega
  have hsub : List.range n ⊆ es.map Prod.fst ++ es.map Prod.snd := by
    intro v hv
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective hu ⟨v, List.mem_range.1 hv⟩
    have hv' : (u i).val = v := congrArg Fin.val hi
    obtain ⟨j, hj⟩ : ∃ j, ((u i).val, (u j).val) ∈ es ∨ ((u j).val, (u i).val) ∈ es := by
      by_cases hlt : i.val + 1 < n
      · exact ⟨⟨i.val + 1, hlt⟩, ha i _ rfl⟩
      · exact ⟨⟨i.val - 1, by omega⟩, (ha ⟨i.val - 1, by omega⟩ i (by simp; omega)).symm⟩
    rw [hv'] at hj
    exact List.mem_append.2 (hj.imp (fun h => List.mem_map.2 ⟨_, h, rfl⟩)
      fun h => List.mem_map.2 ⟨_, h, rfl⟩)
  have := (List.nodup_range.subperm hsub).length_le
  simp only [List.length_range, List.length_append, List.length_map] at this
  omega

private theorem reduceRaw_correct (x : List Bool) :
    hamiltonianPathUndirectedDec x = pegSolitaireOnGraphsDec (reduceRaw x) := by
  have h0 : pegSolitaireOnGraphsDec [] = false := rfl
  cases hx : bitDecode (α := HamiltonianPathUndirectedInstance) x with
  | none => simp [hamiltonianPathUndirectedDec, hx, reduceRaw, validRaw, h0]
  | some i =>
    obtain ⟨n, es⟩ := i
    cases hv : validRaw x with
    | true =>
      obtain ⟨hw, -⟩ := (validRaw_iff hx).1 hv
      rw [reduceRaw_eq hx hv, Bool.eq_iff_iff]
      simp only [hamiltonianPathUndirectedDec, pegSolitaireOnGraphsDec, hx, bitDecode_bitEncode,
        decide_eq_true_eq, hw, wellFormed_edges, true_and, feasible_iff hw.1, hamFeasible_iff]
    | false =>
      have h : ¬(HamiltonianPathUndirected.WellFormed (n, es) ∧
          HamiltonianPathUndirectedFeasible (n, es)) := fun h => by
        rw [(validRaw_iff hx).2 ⟨h.1, le_of_hamFeasible h.2⟩] at hv
        exact Bool.noConfusion hv
      simp [hamiltonianPathUndirectedDec, hx, reduceRaw, hv, h, h0]

/-- **SAT reduces to SOLVABILITY OF PEG SOLITAIRE ON GRAPHS.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Ito and Takenaga (2023), Theorem 8. -/
public theorem satDec_polyManyOneRed_pegSolitaireOnGraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec pegSolitaireOnGraphsDec :=
  HamiltonianPathUndirected.satDec_polyManyOneRed_hamiltonianPathUndirected.trans
    ⟨reduceRaw, polyReduceRaw, reduceRaw_correct⟩

end MetaMathlibExt.Complexity.NPComplete.PegSolitaireOnGraphs
