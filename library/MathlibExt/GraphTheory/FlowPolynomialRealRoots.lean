/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import MathlibExt.Combinatorics.SimpleGraph.Lattice.CycleRank
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Real roots of the flow polynomial (Open Problem Garden 135)

This module defines the flow polynomial of a finite multigraph by its subset expansion and refutes
Welsh's conjecture that all real roots of a flow polynomial that is not identically zero are at most
`4`. The flow polynomial of a cubic graph with `40` vertices and `60` edges, given explicitly below,
is negative at `41 / 10` and positive at `5`, so it has a root in between.

## The proof

* **Deletion–contraction** (`flowPolynomial_eq_flow`). The flow polynomial is computed recursively
  from a list of edges. Contracting an edge merges two classes of a relation on the vertices.
* **Six strands** (`flow_edges`, `value_eq_zero`). The graph is drawn on six strands. It has
  nineteen rungs, each of which extends two strands to new vertices and joins these, and three edges
  that finally join the ends of the strands in pairs. The contribution of what is drawn after a rung
  depends on what is drawn before it only through the partition of the strands by their ends. It is
  zero if a strand is alone in its class, because its end is then a vertex of degree one. This
  leaves at most `41` partitions.
* **Evaluation** (`run_neg`, `run_pos`). Partitions are coded by natural numbers. The kernel runs
  the recursion rung by rung on a table of at most `41` partitions with integer coefficients.

The graph was found by a computer search. The docstring of `flowRootsAtMostFour_refuted` records the
resolution in the literature, which has another graph as its witness (not read; unverified).
-/

namespace MathlibExt.GraphTheory.FlowPolynomialRealRootsOpenGardenProblem135Wanted

@[expose] public section

/-!
Source: Open Problem Garden, Real roots of the flow polynomial (node 135; D. J. A. Welsh),
http://www.openproblemgarden.org/op/real_roots_of_the_flow_polynomial. UnsolvedMath record
UM-00003221 (`OPG-135`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Graphs may have loops and parallel edges: a finite edge type `E` with an endpoint map `ends : E →
Sym2 V`. The flow polynomial is given by its subset expansion `Φ(G, x) = ∑_{A ⊆ E} (-1)^{|E \ A|}
x^{|A| + c(A) - |V|}`, `c(A)` the number of components of `(V, A)`; for a positive integer `k`,
`Φ(G, k)` is the number of nowhere-zero `ℤ/k`-flows (the expansion is the one used for Open Problem
Garden 348 in `OpenConjectures/GraphTheory/OpenGardenProblem348`). Nonzero means not identically
zero (a graph with a bridge has `Φ = 0`); a real root is a real `x` with `Φ(G, x) = 0`.
-/

variable {V E : Type}

/-- The spanning subgraph with edge set `A`, as a simple graph on `V` (loops and edge multiplicities
do not affect connectivity). -/
def spanning (ends : E → Sym2 V) (A : Finset E) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => ∃ e ∈ A, ends e = s(u, v)

/-- The flow polynomial of the graph `(V, E, ends)` (loops and parallel edges allowed) evaluated at
`x`, by its subset expansion `Φ(x) = ∑_{A ⊆ E} (-1)^{|E \ A|} x^{|A| + c(A) - |V|}`, where
`c(A)` is the number of connected components of `(V, A)`; for a positive integer `k`, `Φ(k)` is the
number of nowhere-zero `ℤ/k`-flows. -/
noncomputable def flowPolynomial [Fintype V] [Fintype E] (ends : E → Sym2 V) (x : ℝ) : ℝ :=
  ∑ A : Finset E, (-1 : ℝ) ^ (Fintype.card E - A.card) *
    x ^ (A.card + Nat.card (spanning ends A).ConnectedComponent - Fintype.card V)

/-- Welsh's conjecture: every real root of a flow polynomial that is not identically zero is at
most `4`. -/
def flowRootsAtMostFour : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (ends : E → Sym2 V),
    (∃ x : ℝ, flowPolynomial ends x ≠ 0) → ∀ x : ℝ, flowPolynomial ends x = 0 → x ≤ 4

end

open Finset SimpleGraph StatMech.Lattice

variable {V E : Type}

/-! ### Deletion–contraction -/

/-- The relation `r` after its classes of `u` and `v` are merged. -/
private def merge {α : Type} (r : α → α → Prop) (u v a b : α) : Prop :=
  r a b ∨ (r a u ∧ r v b) ∨ (r a v ∧ r u b)

open Classical in
/-- The flow polynomial at `x`, by deletion–contraction, of the multigraph whose vertices are the
classes of `r` and whose edges are the pairs in a list. A loop contributes a factor `x - 1`. -/
private noncomputable def flow {α : Type} (x : ℝ) : List (α × α) → (α → α → Prop) → ℝ
  | [], _ => 1
  | (u, v) :: L, r => if r u v then (x - 1) * flow x L r else flow x L (merge r u v) - flow x L r

private lemma flow_map {α β : Type} (x : ℝ) (f : α → β) (L : List (α × α)) (r : β → β → Prop) :
    flow x (L.map (Prod.map f f)) r = flow x L fun a b => r (f a) (f b) := by
  induction L generalizing r with
  | nil => rfl
  | cons e L ih => simp only [List.map_cons, Prod.map, flow, ih]; rfl

/-- The endpoint map given by ordered pairs of ends. -/
private def pairEnds (p : E → V × V) (e : E) : Sym2 V := s((p e).1, (p e).2)

private lemma spanning_insert [DecidableEq E] (p : E → V × V) (e : E) (A : Finset E) :
    spanning (pairEnds p) (insert e A) = edge (p e).1 (p e).2 ⊔ spanning (pairEnds p) A := by
  ext a b
  simp only [spanning, pairEnds, fromRel_adj, sup_adj, edge_adj, mem_insert, exists_eq_or_imp,
    Sym2.eq_iff]
  grind

/-- The subset expansion over the edges in `l`, on top of a graph `G`, by deletion–contraction. -/
private lemma sum_eq_flow [Finite V] [DecidableEq E] (x : ℝ) (p : E → V × V) (l : List E)
    (hl : l.Nodup) (G : SimpleGraph V) :
    ∑ A ∈ l.toFinset.powerset, (-1 : ℝ) ^ (l.length + #A) *
      x ^ (#A + Nat.card (G ⊔ spanning (pairEnds p) A).ConnectedComponent) =
    x ^ Nat.card G.ConnectedComponent * flow x (l.map p) G.Reachable := by
  induction l generalizing G with
  | nil =>
    have : spanning (pairEnds p) ∅ = ⊥ := by ext; simp [spanning]
    simp [flow, this]
  | cons e l ih =>
    obtain ⟨he, hl⟩ := List.nodup_cons.1 hl
    have hm : merge G.Reachable (p e).1 (p e).2 = (G ⊔ edge (p e).1 (p e).2).Reachable := by
      funext a b
      exact propext (reachable_sup_edge G (p e).1 (p e).2 a b).symm
    have h : ∀ A ∈ l.toFinset.powerset, (-1 : ℝ) ^ ((e :: l).length + #(insert e A)) *
        x ^ (#(insert e A) + Nat.card (G ⊔ spanning (pairEnds p) (insert e A)).ConnectedComponent) =
        x * ((-1 : ℝ) ^ (l.length + #A) * x ^ (#A + Nat.card
          (G ⊔ edge (p e).1 (p e).2 ⊔ spanning (pairEnds p) A).ConnectedComponent)) := by
      intro A hA
      rw [card_insert_of_notMem fun h => he (List.mem_toFinset.1 (mem_powerset.1 hA h)),
        spanning_insert, ← sup_assoc, List.length_cons]
      ring
    rw [List.toFinset_cons, sum_powerset_insert (by simpa using he), sum_congr rfl h, ← mul_sum,
      ih hl]
    have h' := ih hl G
    simp only [List.length_cons, add_right_comm _ 1, pow_succ _ (l.length + _), mul_neg, mul_one,
      neg_mul, sum_neg_distrib, h', List.map_cons]
    rw [show p e = ((p e).1, (p e).2) from rfl, flow]
    split_ifs with hr
    · rw [card_components_sup_edge_of_reachable _ _ _ hr, ← hm, show
        merge G.Reachable (p e).1 (p e).2 = G.Reachable from ?_]
      · ring
      · funext a b
        refine propext ⟨?_, .inl⟩
        rintro (h | ⟨h, h'⟩ | ⟨h, h'⟩)
        exacts [h, (h.trans hr).trans h', (h.trans hr.symm).trans h']
    · rw [← card_components_sup_edge_of_not_reachable _ _ _ hr, hm]
      ring

private lemma flowPolynomial_eq_flow [Fintype V] [Fintype E] {x : ℝ} (hx : x ≠ 0) (p : E → V × V)
    (l : List E) (hl : l.Nodup) (hl' : ∀ e, e ∈ l) :
    flowPolynomial (pairEnds p) x = flow x (l.map p) Eq := by
  classical
  have h := sum_eq_flow x p l hl ⊥
  have hu : l.toFinset = univ := eq_univ_of_forall fun e => List.mem_toFinset.2 (hl' e)
  have hc : l.length = Fintype.card E := by rw [← List.toFinset_card_of_nodup hl, hu, card_univ]
  rw [hu, powerset_univ, card_components_bot, Nat.card_eq_fintype_card, hc,
    show (⊥ : SimpleGraph V).Reachable = Eq from by funext a b; simp] at h
  refine mul_left_cancel₀ (pow_ne_zero (Fintype.card V) hx) (Eq.trans ?_ h)
  rw [flowPolynomial, mul_sum]
  refine sum_congr rfl fun A _ => ?_
  set H := spanning (pairEnds p) A
  have hE : H.edgeSet.ncard ≤ #A := by
    refine (Set.ncard_le_ncard (t := pairEnds p '' A) ?_).trans
      ((Set.ncard_image_le).trans_eq (Set.ncard_coe_finset A))
    intro e
    induction e with
    | _ a b =>
      rintro ⟨-, ⟨e, he, h⟩ | ⟨e, he, h⟩⟩
      exacts [⟨e, he, h⟩, ⟨e, he, h.trans Sym2.eq_swap⟩]
  have hV := card_le_edgeSet_add_components H
  rw [Nat.card_eq_fintype_card] at hV
  have hA := card_le_univ A
  rw [bot_sup_eq, show Fintype.card E + #A = (Fintype.card E - #A) + 2 * #A by omega, pow_add _ _
    (2 * _), pow_mul, neg_one_sq, one_pow, mul_one, mul_left_comm, ← pow_add,
    Nat.add_sub_cancel' (by omega)]

/-! ### Graphs drawn on six strands -/

/-- A step in drawing a graph on six strands: `extend i` joins the end of strand `i` to a new
vertex, which becomes the end of that strand, and `link i j` joins the ends of strands `i` and
`j`. -/
private inductive Step
  | extend (i : Fin 6)
  | link (i j : Fin 6)

/-- The edges drawn by a list of steps on strands with ends `d`. The new vertices are `n`, `n + 1`,
and so on. -/
private def edges : List Step → (Fin 6 → ℕ) → ℕ → List (ℕ × ℕ)
  | [], _, _ => []
  | .extend i :: w, d, n => (d i, n) :: edges w (fun k => if k = i then n else d k) (n + 1)
  | .link i j :: w, d, n => (d i, d j) :: edges w d n

/-- The relation `r` after `i` is moved to a class of its own. -/
private def isolate (r : Fin 6 → Fin 6 → Prop) (i a b : Fin 6) : Prop :=
  if a = i ∨ b = i then a = b else r a b

open Classical in
/-- The flow polynomial at `p / q` of the graph drawn by a list of steps, multiplied by `q` once for
each step. It depends on the ends of the strands before the first step only through the relation of
having the same end. -/
private noncomputable def value (p q : ℤ) : List Step → (Fin 6 → Fin 6 → Prop) → ℤ
  | [], _ => 1
  | .extend i :: w, r => q * (value p q w r - value p q w (isolate r i))
  | .link i j :: w, r =>
    if r i j then (p - q) * value p q w r else q * (value p q w (merge r i j) - value p q w r)

private lemma flow_edges {p q : ℤ} (hq : (q : ℝ) ≠ 0) (w : List Step) (d : Fin 6 → ℕ) (n : ℕ)
    (r : ℕ → ℕ → Prop) (hd : ∀ k, d k < n) (hr : ∀ a, r a a)
    (hn : ∀ a b, n ≤ a ∨ n ≤ b → r a b → a = b) :
    (q : ℝ) ^ w.length * flow (p / q) (edges w d n) r = value p q w fun a b => r (d a) (d b) := by
  induction w generalizing d n r with
  | nil => simp [edges, flow, value]
  | cons o w ih =>
    cases o with
    | extend i =>
      have hi : ¬ r (d i) n := fun h => (hd i).ne (hn _ _ (.inr le_rfl) h)
      have h1 := ih (fun k => if k = i then n else d k) (n + 1) (merge r (d i) n)
        (by grind) (fun a => .inl (hr a)) (by grind [merge])
      have h2 := ih (fun k => if k = i then n else d k) (n + 1) r (by grind) hr (by grind)
      rw [show (fun a b => merge r (d i) n (if a = i then n else d a) (if b = i then n else d b)) =
          fun a b => r (d a) (d b) by
        funext a b
        have := hd a; have := hd b; have := hd i
        grind [merge]] at h1
      rw [show (fun a b => r (if a = i then n else d a) (if b = i then n else d b)) =
          isolate (fun a b => r (d a) (d b)) i by
        funext a b
        have := hd a; have := hd b
        grind [isolate]] at h2
      simp only [edges, flow, hi, ite_false, value, List.length_cons]
      push_cast
      rw [← h1, ← h2]
      ring
    | link i j =>
      have h1 := ih d n r hd hr hn
      have h2 := ih d n (merge r (d i) (d j)) hd (fun a => .inl (hr a)) (by
        have := hd i; have := hd j
        grind [merge])
      simp only [edges, flow, value, List.length_cons]
      split_ifs with h
      · push_cast
        rw [← h1]
        field_simp
        ring
      · push_cast
        rw [← h1, show merge (fun a b => r (d a) (d b)) i j =
          fun a b => merge r (d i) (d j) (d a) (d b) from rfl, ← h2]
        ring

/-- Some step draws an edge at the end of strand `k`. -/
private def used : List Step → Fin 6 → Bool
  | [], _ => false
  | .extend i :: w, k => i = k || used w k
  | .link i j :: w, k => i = k || j = k || used w k

/-- Exactly one step draws an edge at the present end of strand `k`. -/
private def once : List Step → Fin 6 → Bool
  | [], _ => false
  | .extend i :: w, k => i = k || once w k
  | .link i j :: w, k => if i = k ∨ j = k then i ≠ j ∧ !used w k else once w k

private lemma value_congr (p q : ℤ) (w : List Step) (r s : Fin 6 → Fin 6 → Prop)
    (h : ∀ a b, used w a → used w b → (r a b ↔ s a b)) : value p q w r = value p q w s := by
  induction w generalizing r s with
  | nil => rfl
  | cons o w ih =>
    cases o with
    | extend i =>
      rw [value, value, ih r s (by grind [used]),
        ih (isolate r i) (isolate s i) (by grind [used, isolate])]
    | link i j =>
      rw [value, value, ih r s (by grind [used]),
        ih (merge r i j) (merge s i j) (by grind [used, merge]),
        propext (h i j (by simp [used]) (by simp [used]))]

/-- The flow polynomial is zero if some vertex has degree one. -/
private lemma value_eq_zero (p q : ℤ) (w : List Step) (k : Fin 6) (hk : once w k)
    (r : Fin 6 → Fin 6 → Prop) (h : isolate r k = r) : value p q w r = 0 := by
  have h' : ∀ a b, a = k ∨ b = k → (r a b ↔ a = b) := by
    intro a b hab
    rw [← h]
    simp [isolate, hab]
  induction w generalizing r with
  | nil => simp [once] at hk
  | cons o w ih =>
    cases o with
    | extend i =>
      by_cases hi : i = k
      · rw [value, hi, h, sub_self, mul_zero]
      · have : isolate (isolate r i) k = isolate r i := by funext a b; grind [isolate]
        rw [value, ih (by grind [once]) r h h', ih (by grind [once]) _ this (by grind [isolate])]
        simp
    | link i j =>
      by_cases hi : i = k ∨ j = k
      · rw [value, value_congr p q w (merge r i j) r (by grind [once, merge]),
          ite_eq_right (by grind [once])]
        simp
      · have : isolate (merge r i j) k = merge r i j := by funext a b; grind [isolate, merge]
        rw [value, ih (by grind [once]) r h h', ih (by grind [once]) _ this (by grind [merge])]
        simp

/-! ### Evaluation -/

/-- The relation on the strands whose matrix is coded, row by row, by the binary digits of `m`. -/
private def rel (m : ℕ) (a b : Fin 6) : Prop := m.testBit (6 * a + b)

/-- Row `i` of a relation. -/
private def row (m i : ℕ) : ℕ := (m >>> (6 * i)) &&& 63

/-- Column `i` of a relation, with its digits in the places `0, 6, …, 30`. -/
private def col (m i : ℕ) : ℕ := (m >>> i) &&& 0x41041041

/-- The code of a relation after the classes of `i` and `j` are merged. -/
private def mergeCode (m i j : ℕ) : ℕ := m ||| col m i * row m j ||| col m j * row m i

/-- The code of a relation after `i` is moved to a class of its own: row and column `i` are cleared,
except for the entry on the diagonal. -/
private def isolateCode (m i : ℕ) : ℕ :=
  m &&& (0xfffffffff ^^^ (63 <<< (6 * i) ||| 0x41041041 <<< i)) ||| 1 <<< (7 * i)

/-- A column times a row, as numbers, codes the product of the two as matrices. -/
private lemma testBit_col_mul_row (m : ℕ) (i j a b : Fin 6) :
    (col m i * row m j).testBit (6 * a + b) = (m.testBit (6 * a + i) && m.testBit (6 * j + b)) := by
  have hv : row m j < 64 := Nat.and_lt_two_pow (n := 6) _ (by norm_num)
  have hb : (row m j).testBit b = m.testBit (6 * j + b) := by
    have h : ∀ b : Fin 6, Nat.testBit 63 b = true := by decide
    simp [row, h b]
  have h1 : col m i % 2 ^ (6 * (a : ℕ)) * row m j < 2 ^ (6 * (a : ℕ)) := by
    have h : ∀ a : Fin 6, 0x41041041 % 2 ^ (6 * (a : ℕ)) * 63 < 2 ^ (6 * (a : ℕ)) := by decide
    refine (Nat.mul_le_mul ?_ (Nat.le_of_lt_succ hv)).trans_lt (h a)
    rw [col, Nat.and_mod_two_pow]
    exact Nat.and_le_right
  have h2 : col m i / 2 ^ (6 * (a : ℕ)) % 2 ^ 6 = (m.testBit (6 * a + i)).toNat := by
    have h : ∀ a : Fin 6, 0x41041041 / 2 ^ (6 * (a : ℕ)) % 2 ^ 6 = 1 := by decide
    rw [col, Nat.and_div_two_pow, Nat.and_mod_two_pow, h a, Nat.and_one_is_mod, add_comm,
      ← Nat.testBit_shiftRight, Nat.toNat_testBit]
    exact Nat.mod_mod_of_dvd _ (by norm_num)
  rw [← hb]
  generalize col m i = c at *
  rw [← Nat.div_add_mod c (2 ^ (6 * (a : ℕ))), add_mul, mul_assoc, Nat.testBit_two_pow_mul_add _ h1,
    ite_eq_right (by omega), Nat.add_sub_cancel_left, ← Nat.div_add_mod (c / _) (2 ^ 6), h2,
    add_mul, mul_assoc, Nat.testBit_two_pow_mul_add _ (by cases m.testBit _ <;> simp; omega),
    ite_eq_left b.2]
  cases m.testBit _ <;> simp

private lemma rel_mergeCode (m : ℕ) (i j : Fin 6) : rel (mergeCode m i j) = merge (rel m) i j := by
  funext a b
  simp only [rel, mergeCode, merge, Nat.testBit_or, testBit_col_mul_row, Bool.or_eq_true,
    Bool.and_eq_true, or_assoc]

private lemma rel_isolateCode (m : ℕ) (i : Fin 6) :
    rel (isolateCode m i) = isolate (rel m) i := by
  have h1 : ∀ i a b : Fin 6, (0xfffffffff ^^^ (63 <<< (6 * i.val) ||| 0x41041041 <<< i.val)).testBit
      (6 * a + b) = !(a = i ∨ b = i) := by decide
  have h2 : ∀ i a b : Fin 6, (1 <<< (7 * i.val)).testBit (6 * a + b) = (a = i ∧ b = i) := by decide
  funext a b
  simp only [rel, isolateCode, isolate, Nat.testBit_or, Nat.testBit_and, h1]
  grind

/-- Add `c` times a relation to a table, a list of relations with coefficients. -/
private def add (m : ℕ) (c : ℤ) : List (ℕ × ℤ) → List (ℕ × ℤ)
  | [] => [(m, c)]
  | (n, d) :: t => bif Nat.beq m n then (n, d + c) :: t else (n, d) :: add m c t

/-- Apply the recursion of `value` to `c` times the relation `m` for the given steps, and add the
resulting relations to a table. The steps `v` come next: leave out the relations on which they have
the value zero because the end of a strand has degree one. -/
private def expand (p q : ℤ) (v : List Step) :
    List Step → ℕ → ℤ → List (ℕ × ℤ) → List (ℕ × ℤ)
  | [], m, c, t =>
    bif ([0, 1, 2, 3, 4, 5] : List (Fin 6)).any fun k => once v k && Nat.beq (isolateCode m k) m
    then t else add m c t
  | .extend i :: w, m, c, t =>
    expand p q v w m (q * c) (expand p q v w (isolateCode m i) (-(q * c)) t)
  | .link i j :: w, m, c, t =>
    bif m.testBit (6 * i + j) then expand p q v w m ((p - q) * c) t
    else expand p q v w (mergeCode m i j) (q * c) (expand p q v w m (-(q * c)) t)

/-- Evaluate a table on a list of blocks of steps, block by block. -/
private def run (p q : ℤ) : List (List Step) → List (ℕ × ℤ) → ℤ
  | [], t => (t.map Prod.snd).sum
  | w :: ws, t => run p q ws (t.foldr (fun e => expand p q ws.flatten w e.1 e.2) [])

/-- The value of a table on a list of steps. -/
private noncomputable def total (p q : ℤ) (w : List Step) (t : List (ℕ × ℤ)) : ℤ :=
  (t.map fun e => e.2 * value p q w (rel e.1)).sum

private lemma total_add (p q : ℤ) (w : List Step) (m : ℕ) (c : ℤ) (t : List (ℕ × ℤ)) :
    total p q w (add m c t) = c * value p q w (rel m) + total p q w t := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    rw [total] at ih
    rw [add]
    cases h : Nat.beq m e.1
    · simp only [Bool.cond_false, total, List.map_cons, List.sum_cons, ih]
      ring
    · simp only [Bool.cond_true, total, List.map_cons, List.sum_cons, Nat.eq_of_beq_eq_true h]
      ring

private lemma total_expand (p q : ℤ) (v w : List Step) (m : ℕ) (c : ℤ) (t : List (ℕ × ℤ)) :
    total p q v (expand p q v w m c t) = c * value p q (w ++ v) (rel m) + total p q v t := by
  induction w generalizing m c t with
  | nil =>
    rw [expand]
    cases h : ([0, 1, 2, 3, 4, 5] : List (Fin 6)).any
      fun k => once v k && Nat.beq (isolateCode m k) m
    · exact total_add p q v m c t
    · obtain ⟨k, -, h⟩ := List.any_eq_true.1 h
      obtain ⟨hk, h⟩ := Bool.and_eq_true_iff.1 h
      rw [Bool.cond_true, List.nil_append, value_eq_zero p q v k hk, mul_zero, zero_add]
      rw [← rel_isolateCode, Nat.eq_of_beq_eq_true h]
  | cons o w ih =>
    cases o with
    | extend i =>
      rw [expand, ih, ih, List.cons_append, value, rel_isolateCode]
      ring
    | link i j =>
      rw [expand, List.cons_append, value]
      by_cases h : rel m i j
      · rw [ite_eq_left h, show m.testBit (6 * i + j) = true from h, Bool.cond_true, ih]
        ring
      · rw [ite_eq_right h, Bool.eq_false_of_ne_true h, Bool.cond_false, ih, ih, rel_mergeCode]
        ring

private lemma run_eq (p q : ℤ) (ws : List (List Step)) (t : List (ℕ × ℤ)) :
    run p q ws t = total p q ws.flatten t := by
  induction ws generalizing t with
  | nil => simp [run, total, value]
  | cons w ws ih =>
    rw [run, ih, List.flatten_cons]
    induction t with
    | nil => rfl
    | cons e t h => rw [List.foldr_cons, total_expand, h]; rfl

/-! ### The graph -/

/-- Extend strands `i` and `j` and join their new ends. -/
private def rung (e : Fin 6 × Fin 6) : List Step := [.extend e.1, .extend e.2, .link e.1 e.2]

/-- The steps that draw the graph: nineteen rungs, then three edges that join the ends in pairs. -/
private def steps : List (List Step) :=
  [(1, 3), (0, 2), (4, 5), (2, 3), (3, 4), (0, 3), (0, 1), (0, 4), (0, 5), (0, 2), (0, 1), (0, 3),
    (2, 3), (3, 4), (0, 4), (4, 5), (2, 4), (2, 5), (3, 4)].map rung ++
  [[.link 0 2, .link 1 4, .link 3 5]]

/-- Three strands start at each of the vertices `0` and `1`. -/
private def start : Fin 6 → ℕ := ![0, 1, 1, 0, 1, 0]

/-- The code of the relation of having the same end among the strands at the start. -/
private def startCode : ℕ := 0xa56a565a9

/-- The ends of the edges of the graph. -/
private def graph (e : Fin 60) : Fin 40 × Fin 40 :=
  let a := (edges steps.flatten start 2).getD e (0, 0)
  (Fin.ofNat 40 a.1, Fin.ofNat 40 a.2)

private lemma pow_mul_flowPolynomial {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) :
    (q : ℝ) ^ 60 * flowPolynomial (pairEnds graph) (p / q) = run p q steps [(startCode, 1)] := by
  have hg : ((List.finRange 60).map graph).map (Prod.map Fin.val Fin.val) =
      edges steps.flatten start 2 := by decide +kernel
  have hs : (fun a b => start a = start b) = rel startCode := by
    have : ∀ a b, start a = start b ↔ startCode.testBit (6 * a + b) = true := by decide
    exact funext₂ fun a b => propext (this a b)
  have hv : (Eq : Fin 40 → Fin 40 → Prop) = fun a b => a.val = b.val := by
    funext a b
    rw [Fin.ext_iff]
  have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.2 hq
  have h := flow_edges (p := p) hq' steps.flatten start 2 Eq (by decide) (fun _ => rfl)
    fun _ _ _ h => h
  rw [flowPolynomial_eq_flow (div_ne_zero (Int.cast_ne_zero.2 hp) hq') graph (List.finRange 60)
      (List.nodup_finRange 60) List.mem_finRange, run_eq, hv, ← flow_map _ Fin.val, hg,
    show 60 = steps.flatten.length from rfl, h, hs]
  simp [total]

set_option maxRecDepth 100000 in
private lemma run_neg : run 41 10 steps [(startCode, 1)] < 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma run_pos : 0 < run 5 1 steps [(startCode, 1)] := by
  decide +kernel

/--
Resolved false: Haggard, Pearce and Royle found graphs with real flow roots in `(4, ∞)`, and
Jacobsen and Salas compute the flow polynomial of the generalised Petersen graph `G(119,7)` (cubic
and bridgeless, so its flow polynomial is not identically zero), which has real roots near
`5.0000197675` and `5.1653424423`. The witness is one explicit graph with `357` edges, far beyond a
direct evaluation of the subset expansion. Source: Open Problem Garden, Real roots of the flow
polynomial (node 135; D. J. A. Welsh),
http://www.openproblemgarden.org/op/real_roots_of_the_flow_polynomial; resolution: J. L. Jacobsen
and J. Salas, Is the five-flow conjecture almost false?, J. Combin. Theory Ser. B 103 (2013),
532-565; arXiv:1009.4062, abstract: Welsh's conjecture that the flow polynomial has no real roots in
(4, ∞) was disproved by Haggard, Pearce and Royle; the flow polynomial of the generalised Petersen
graph G(119,7) has real roots Q ≈ 5.0000197675 and Q ≈ 5.1653424423. The Open Problem Garden page
records the disproof in comments by G. Royle and R. Šámal,
https://doi.org/10.1016/j.jctb.2013.06.001.
-/
public theorem flowRootsAtMostFour_refuted : ¬ flowRootsAtMostFour := by
  intro h
  -- The witness is the graph with `60` edges drawn above, not the one named in the docstring.
  let f := flowPolynomial (pairEnds graph)
  have h1 : f (41 / 10) < 0 := by
    have h := pow_mul_flowPolynomial (p := 41) (q := 10) (by decide) (by decide)
    push_cast at h
    have h' := run_neg
    rify at h'
    rw [← h] at h'
    exact neg_of_mul_neg_right h' (by positivity)
  have h2 : 0 < f 5 := by
    have h := pow_mul_flowPolynomial (p := 5) (q := 1) (by decide) (by decide)
    have h' := run_pos
    rify at h'
    simpa [← h] using h'
  have hf : Continuous f := by
    unfold f flowPolynomial
    fun_prop
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc (by norm_num : (41 / 10 : ℝ) ≤ 5) hf.continuousOn
    ⟨h1.le, h2.le⟩
  linarith [hx.1, h (Fin 40) (Fin 60) _ ⟨_, h1.ne⟩ x hx0]

end MathlibExt.GraphTheory.FlowPolynomialRealRootsOpenGardenProblem135Wanted
