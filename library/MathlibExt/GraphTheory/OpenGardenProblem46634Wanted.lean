/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`OPG-46634`), CC BY 4.0.
# Large induced forests in planar graphs

Open Problem Garden, node 46634 (Albertson–Berman conjecture, posed by M. O. Albertson and
D. M. Berman in "A conjecture on planar graphs", in *Graph Theory and Related Topics*, ed. J. A.
Bondy and U. S. R. Murty, Academic Press, 1979).

This module states the conjecture and the negation of that statement. The negation rests on a
counterexample reported in an unrefereed preprint, arXiv:2608.17350v1 (submitted 18 August 2026), in
which Heejae Jung writes in the abstract: "We disprove the conjecture with an explicit 31-vertex
plane triangulation $T$ satisfying $a(T)=15$." Here $a(T)$ is the maximum number of vertices in an
induced forest of $T$. The kernel checks the planarity of the graph and the upper bound `15`; the
claim that `15` is attained is part of the preprint's claim and is not formalized here.

Planarity is the shared straight-line planarity predicate `SimpleGraph.IsPlanar` of `MathlibExt`
(a crossing-free straight-line drawing). For finite simple graphs, planarity is equivalent to
admitting an injective crossing-free straight-line drawing (István Fáry, 1948).
An induced forest is a vertex set whose induced subgraph is acyclic.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import MathlibExt.Combinatorics.SimpleGraph.Planarity

import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Bound
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop

@[expose] public section

namespace MathlibExt.GraphTheory.OpenGardenProblem46634Wanted

/-- **The Albertson–Berman conjecture, as a statement.** The Albertson–Berman conjecture
(M. O. Albertson and D. M. Berman, 1979): every planar simple graph on `n` vertices has an induced
forest with at least `n / 2` vertices, planarity meaning a straight-line drawing in the plane with
distinct points for distinct vertices and no two edges meeting except at common endpoints (for
finite graphs equivalent to planarity by Fáry's theorem).

As of 7 December 2026, the Lean statement `conjecture_refuted`, the negation of this statement, is
proved in this library (Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom
check: only `propext`, `Classical.choice`, `Quot.sound`, as verified at commit
d24183892a69db8c643952f7d335601c241eb883). Its proof uses the counterexample reported in the
unrefereed preprint arXiv:2608.17350v1 (submitted 18 August 2026) by Heejae Jung.

Source: Open Problem Garden, Large induced forest in a planar graph (node 46634),
https://www.openproblemgarden.org/op/large_induced_forest_in_a_planar_graph. -/
def conjecture : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsPlanar →
    ∃ S : Finset V, (G.induce (S : Set V)).IsAcyclic ∧ Fintype.card V ≤ 2 * S.card

/-!
### The counterexample of Jung

H. Jung (arXiv:2608.17350) gives a plane triangulation `T` on 31 vertices (87 edges, degrees 4 to
7) whose largest induced forest has 15 vertices. Since `2 * 15 < 31`, `T` refutes `conjecture`.
Here `T` is `Jung.jungGraph`, given by adjacency bitmasks, and the two halves of the argument are
checked by the kernel.

* **Planar** (`Jung.jungGraph_planar`). A straight-line drawing with integer coordinates in
  `[0, 16384)` (the Tutte embedding of `T`, rounded to integers). For every pair of edges
  `ab`, `cd` the finite check `Jung.okPair` finds that the edges are equal, or that `c` and `d`
  lie strictly on one side of the line `ab` (or `a` and `b` of `cd`), or that they share exactly
  one endpoint and the three points involved are not collinear. Each of these cases gives
  `Segment a b ∩ Segment c d ⊆ {a, b} ∩ {c, d}` (`Jung.segment_sep`, `Jung.segment_share`).
* **No induced forest on 16 vertices** (`Jung.bound`). Vertices `0..6` form a core; the other 24
  split into two gadgets of 12 vertices (bits `7..18` and `19..30`), attached to the core only at
  the vertices in the masks `67` and `76`. A set that is acyclic meets each gadget in at most
  `g₁` (`g₂`) vertices, where `g z` depends on its attachment to the core, and the three parts
  together have at most 15 vertices (`Jung.tbl1_ok`, `Jung.tbl2_ok`, `Jung.tblC_ok`, finite
  tables over the subsets of the core and of each gadget). Every subset that is too large
  contains a short cycle from `Jung.cores`, a list of 121 vertex sets found by a search
  (untrusted) and checked by `Jung.cores_valid`: each is nonempty and every vertex has two
  neighbours in it, so the induced subgraph contains a cycle (`Jung.core_not_acyclic`: a vertex
  set with minimum degree `2` is not a forest).

Both finite checks use `decide +kernel` on natural-number bitmasks; no `native_decide` and no
custom axioms.
-/

namespace Jung

noncomputable section

/-- Adjacency bitmasks of the 31-vertex plane triangulation of H. Jung (arXiv:2608.17350),
31 bits per vertex, vertex `v` at bits `31 v`, written as a Horner sum. -/
def ADJ : Nat :=
  4594 + 2147483648 * (
  12645 + 2147483648 * (
  18350186 + 2147483648 * (
  51380340 + 2147483648 * (
  105 + 2147483648 * (
  31 + 2147483648 * (
  1052703 + 2147483648 * (
  7937 + 2147483648 * (
  25219 + 2147483648 * (
  50560 + 2147483648 * (
  100992 + 2147483648 * (
  201856 + 2147483648 * (
  141507 + 2147483648 * (
  413954 + 2147483648 * (
  303872 + 2147483648 * (
  345600 + 2147483648 * (
  429056 + 2147483648 * (
  342016 + 2147483648 * (
  253952 + 2147483648 * (
  32505860 + 2147483648 * (
  103284812 + 2147483648 * (
  207093760 + 2147483648 * (
  413663232 + 2147483648 * (
  826802176 + 2147483648 * (
  579338252 + 2147483648 * (
  1695547400 + 2147483648 * (
  1244659712 + 2147483648 * (
  1415577600 + 2147483648 * (
  1757413376 + 2147483648 * (
  1400897536 + 2147483648 * (
  1040187392))))))))))))))))))))))))))))))
/-- The adjacency bitmask of vertex `v`: bit `u` is set exactly when `u` is a neighbour of `v`. -/
def nb (v : Nat) : Nat := (ADJ >>> (31 * v)) % 2147483648

/-- Population count of the lowest `k` bits (written with the recursor so that the kernel
evaluates it quickly). -/
def pcF (k : Nat) : Nat → Nat :=
  Nat.rec (fun _ => 0) (fun _ ih m => m % 2 + ih (m / 2)) k

theorem pcF_zero (m : Nat) : pcF 0 m = 0 := rfl

theorem pcF_succ (k m : Nat) : pcF (k + 1) m = m % 2 + pcF k (m / 2) := rfl

/-- `f k` holds for every `k < n` (kernel-friendly loop). -/
def allBelow (n : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec true (fun k ih => f k && ih) n

theorem allBelow_sound (n : Nat) (f : Nat → Bool) (h : allBelow n f = true) :
    ∀ k < n, f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    have h' : (f n && allBelow n f) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
    · exact ih h'.2 k hk
    · subst hk; exact h'.1

/-- A candidate core `c` is valid: nonempty and every vertex of `c` has two neighbours in `c`. -/
def valid (c : Nat) : Bool :=
  decide (0 < pcF 31 c) &&
    (List.range 31).all fun v => !(c.testBit v) || decide (2 ≤ pcF 31 (nb v &&& c))

/-- `c` is a valid core contained in `m`. -/
def chk (m c : Nat) : Bool := valid c && ((c &&& m) == c)

/-- Vertex sets (found by a search) that are valid cores: short cycles of the graph. -/
def cores : List Nat :=
  [
   401408, 3670016, 49664, 587202560, 1275068416, 68608, 281018368, 4225, 896, 1048588, 24832,
   140509184, 137216, 25690112, 360448, 1879048192, 101711872, 259, 3200, 12290, 6815744,
   203423744, 34304, 1476395008, 458752, 1644167168, 562036736, 406847488, 311296, 99328,
   50331656, 198656, 813694976, 286720, 13107200, 1664, 70254592, 17152, 1174405120, 143360,
   6272, 17301508, 67, 51380228, 18350088, 56, 12545, 4482, 76, 4099, 16777228, 38, 51904512,
   81, 12672, 103284748, 25219, 579338252, 1024983040, 1696071680, 201856, 431232, 141443,
   826802176, 1766326272, 207093760, 1415053312, 1383071744, 303872, 337664, 113408, 16128,
   1244659712, 1400897536, 464519168, 250240, 414080, 50560, 345472, 1270874112, 342016,
   310272, 66060288, 512229388, 239599628, 1040187392, 49, 843579404, 975699980, 1244135436,
   70, 88, 101, 105, 106, 413184, 114, 116, 125059, 238211, 303747, 58499, 205955, 100992,
   346752, 412288, 428672, 912261120, 253952, 222720, 1384644620, 191488, 413663232,
   1420296192, 159232, 1688731648, 1755840512, 784334848, 338051, 652214272, 1692401664]

theorem cores_valid : cores.all valid = true := by decide +kernel

/-- Certificate that the induced subgraph on `m` has a cycle: some listed core lies inside `m`. -/
def cert (m : Nat) : Bool := cores.any fun c => (c &&& m) == c

/-- The bound on the number of vertices of an acyclic set inside gadget 1 (vertices 7 to 18),
given its attachment `z` (vertices 0, 1, 6): 5 when `z = 3`, and 6 otherwise. -/
def g1 (z : Nat) : Nat := if z = 3 then 5 else 6

/-- The bound on the number of vertices of an acyclic set inside gadget 2 (vertices 19 to 30),
given its attachment `z` (vertices 2, 3, 6): 5 when `z = 12`, and 6 otherwise. -/
def g2 (z : Nat) : Nat := if z = 12 then 5 else 6

theorem tblC_ok :
    ∀ y < 128, cert y = true ∨ pcF 31 y + g1 (y &&& 67) + g2 (y &&& 76) ≤ 15 :=
    by decide +kernel

/-- Leaf check for gadget 1 on the vertex set `m` (bit `v` set when `v` is in `m`): either `m`
has at most `g1 (m &&& 67)` vertices in gadget 1, or some listed core lies inside `m`. -/
def leaf1 (m : Nat) : Bool := !decide (g1 (m &&& 67) < pcF 31 (m &&& 524160)) || cert m

/-- Leaf check for gadget 2 on the vertex set `m` (bit `v` set when `v` is in `m`): either `m`
has at most `g2 (m &&& 76)` vertices in gadget 2, or some listed core lies inside `m`. -/
def leaf2 (m : Nat) : Bool := !decide (g2 (m &&& 76) < pcF 31 (m &&& 2146959360)) || cert m

/-- For every attachment `z` of gadget 1 (a subset of vertices 0, 1, 6) and every gadget-1 mask
in the 512-mask block number `H` (of eight), `leaf1` holds for the vertex set made of the two. -/
def chunk1 (H : Nat) : Bool :=
  allBelow 128 fun z => !((z &&& 67) == z) ||
    allBelow 8 fun h => allBelow 64 fun l => leaf1 (z + 128 * (64 * (8 * H + h) + l))

/-- For every attachment `z` of gadget 2 (a subset of vertices 2, 3, 6) and every gadget-2 mask
in the 512-mask block number `H` (of eight), `leaf2` holds for the vertex set made of the two. -/
def chunk2 (H : Nat) : Bool :=
  allBelow 128 fun z => !((z &&& 76) == z) ||
    allBelow 8 fun h => allBelow 64 fun l => leaf2 (z + 524288 * (64 * (8 * H + h) + l))
theorem chunk1_0 : chunk1 0 = true := by decide +kernel
theorem chunk1_1 : chunk1 1 = true := by decide +kernel
theorem chunk1_2 : chunk1 2 = true := by decide +kernel
theorem chunk1_3 : chunk1 3 = true := by decide +kernel
theorem chunk1_4 : chunk1 4 = true := by decide +kernel
theorem chunk1_5 : chunk1 5 = true := by decide +kernel
theorem chunk1_6 : chunk1 6 = true := by decide +kernel
theorem chunk1_7 : chunk1 7 = true := by decide +kernel
theorem chunk2_0 : chunk2 0 = true := by decide +kernel
theorem chunk2_1 : chunk2 1 = true := by decide +kernel
theorem chunk2_2 : chunk2 2 = true := by decide +kernel
theorem chunk2_3 : chunk2 3 = true := by decide +kernel
theorem chunk2_4 : chunk2 4 = true := by decide +kernel
theorem chunk2_5 : chunk2 5 = true := by decide +kernel
theorem chunk2_6 : chunk2 6 = true := by decide +kernel
theorem chunk2_7 : chunk2 7 = true := by decide +kernel

theorem chunk1_all (H : Nat) (hH : H < 8) : chunk1 H = true :=
  match H, hH with
  | 0, _ => chunk1_0
  | 1, _ => chunk1_1
  | 2, _ => chunk1_2
  | 3, _ => chunk1_3
  | 4, _ => chunk1_4
  | 5, _ => chunk1_5
  | 6, _ => chunk1_6
  | 7, _ => chunk1_7
  | k + 8, h => absurd h (by omega)

theorem chunk2_all (H : Nat) (hH : H < 8) : chunk2 H = true :=
  match H, hH with
  | 0, _ => chunk2_0
  | 1, _ => chunk2_1
  | 2, _ => chunk2_2
  | 3, _ => chunk2_3
  | 4, _ => chunk2_4
  | 5, _ => chunk2_5
  | 6, _ => chunk2_6
  | 7, _ => chunk2_7
  | k + 8, h => absurd h (by omega)

theorem tbl1_ok : ∀ z < 128, z &&& 67 = z → ∀ a < 4096,
    g1 ((z + 128 * a) &&& 67) < pcF 31 ((z + 128 * a) &&& 524160) →
      cert (z + 128 * a) = true := by
  intro z hz hza a ha hlt
  have h1 := allBelow_sound _ _ (chunk1_all (a / 512) (by omega)) z hz
  simp only [hza, beq_self_eq_true, Bool.not_true, Bool.false_or] at h1
  have h2 := allBelow_sound _ _ h1 ((a / 64) % 8) (by omega)
  have h3 := allBelow_sound _ _ h2 (a % 64) (by omega)
  have e : 64 * (8 * (a / 512) + (a / 64) % 8) + a % 64 = a := by omega
  rw [e] at h3
  simp only [leaf1, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at h3
  rcases h3 with h3 | h3
  · exact absurd hlt (by omega)
  · exact h3

theorem tbl2_ok : ∀ z < 128, z &&& 76 = z → ∀ a < 4096,
    g2 ((z + 524288 * a) &&& 76) < pcF 31 ((z + 524288 * a) &&& 2146959360) →
      cert (z + 524288 * a) = true := by
  intro z hz hza a ha hlt
  have h1 := allBelow_sound _ _ (chunk2_all (a / 512) (by omega)) z hz
  simp only [hza, beq_self_eq_true, Bool.not_true, Bool.false_or] at h1
  have h2 := allBelow_sound _ _ h1 ((a / 64) % 8) (by omega)
  have h3 := allBelow_sound _ _ h2 (a % 64) (by omega)
  have e : 64 * (8 * (a / 512) + (a / 64) % 8) + a % 64 = a := by omega
  rw [e] at h3
  simp only [leaf2, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at h3
  rcases h3 with h3 | h3
  · exact absurd hlt (by omega)
  · exact h3

/-- Abscissae of the straight-line drawing, 14 bits each, vertex `v` at bits `14 v`. -/
def PX : Nat :=
  0 + 16384 * (
  10000 + 16384 * (
  3784 + 16384 * (
  2711 + 16384 * (
  1613 + 16384 * (
  0 + 16384 * (
  3742 + 16384 * (
  3918 + 16384 * (
  4911 + 16384 * (
  4668 + 16384 * (
  4580 + 16384 * (
  4618 + 16384 * (
  4730 + 16384 * (
  5810 + 16384 * (
  5073 + 16384 * (
  4856 + 16384 * (
  4840 + 16384 * (
  5024 + 16384 * (
  5121 + 16384 * (
  3402 + 16384 * (
  3353 + 16384 * (
  3339 + 16384 * (
  3335 + 16384 * (
  3320 + 16384 * (
  3282 + 16384 * (
  3199 + 16384 * (
  3296 + 16384 * (
  3310 + 16384 * (
  3304 + 16384 * (
  3277 + 16384 * (
  3277))))))))))))))))))))))))))))))
/-- Ordinates of the straight-line drawing, packed like `PX`. -/
def PY : Nat :=
  0 + 16384 * (
  0 + 16384 * (
  4406 + 16384 * (
  4970 + 16384 * (
  4407 + 16384 * (
  10000 + 16384 * (
  2658 + 16384 * (
  287 + 16384 * (
  187 + 16384 * (
  273 + 16384 * (
  316 + 16384 * (
  378 + 16384 * (
  570 + 16384 * (
  287 + 16384 * (
  273 + 16384 * (
  303 + 16384 * (
  338 + 16384 * (
  378 + 16384 * (
  316 + 16384 * (
  4415 + 16384 * (
  4253 + 16384 * (
  4388 + 16384 * (
  4431 + 16384 * (
  4468 + 16384 * (
  4545 + 16384 * (
  4522 + 16384 * (
  4411 + 16384 * (
  4430 + 16384 * (
  4456 + 16384 * (
  4491 + 16384 * (
  4462))))))))))))))))))))))))))))))

def px (v : Nat) : Int := ((PX >>> (14 * v)) % 16384 : Nat)
def py (v : Nat) : Int := ((PY >>> (14 * v)) % 16384 : Nat)

/-- Twice the signed area of the triangle `a b c`. -/
def ori (a b c : Nat) : Int :=
  (px b - px a) * (py c - py a) - (py b - py a) * (px c - px a)

/-- `a b` is an edge. -/
def adjB (a b : Nat) : Bool := (nb a).testBit b

/-- Two edges `ab`, `cd` are the same, or separated by a line through one of them, or share
exactly one endpoint with the three points not collinear. -/
def okPair (a b c d : Nat) : Bool :=
  (a == c && b == d) || (a == d && b == c) ||
  decide (0 < ori a b c * ori a b d) || decide (0 < ori c d a * ori c d b) ||
  (a == c && decide (ori a b d ≠ 0)) || (a == d && decide (ori a b c ≠ 0)) ||
  (b == c && decide (ori a b d ≠ 0)) || (b == d && decide (ori a b c ≠ 0))

/-- For every edge `v w` with `v % 8 = r` and every edge `x y` of the graph, `okPair v w x y`
holds: the two edges are drawn without crossing. -/
def planChunk (r : Nat) : Bool :=
  allBelow 31 fun v => !(v % 8 == r) || allBelow 31 fun w => !adjB v w ||
    allBelow 31 fun x => allBelow 31 fun y => !adjB x y || okPair v w x y

/-- Distinct vertices have distinct drawing points. -/
def distinctB : Bool :=
  allBelow 31 fun v => allBelow 31 fun w => v == w || decide (px v ≠ px w) || decide (py v ≠ py w)
theorem plan_0 : planChunk 0 = true := by decide +kernel
theorem plan_1 : planChunk 1 = true := by decide +kernel
theorem plan_2 : planChunk 2 = true := by decide +kernel
theorem plan_3 : planChunk 3 = true := by decide +kernel
theorem plan_4 : planChunk 4 = true := by decide +kernel
theorem plan_5 : planChunk 5 = true := by decide +kernel
theorem plan_6 : planChunk 6 = true := by decide +kernel
theorem plan_7 : planChunk 7 = true := by decide +kernel
theorem distinct_ok : distinctB = true := by decide +kernel

theorem planAll (v w x y : Nat) (hv : v < 31) (hw : w < 31) (hx : x < 31) (hy : y < 31)
    (h1 : adjB v w = true) (h2 : adjB x y = true) : okPair v w x y = true := by
  have key : planChunk (v % 8) = true := by
    have h8 : v % 8 < 8 := Nat.mod_lt _ (by omega)
    match hr : v % 8, h8 with
    | 0, _ => exact plan_0
    | 1, _ => exact plan_1
    | 2, _ => exact plan_2
    | 3, _ => exact plan_3
    | 4, _ => exact plan_4
    | 5, _ => exact plan_5
    | 6, _ => exact plan_6
    | 7, _ => exact plan_7
    | k + 8, h => exact absurd h (by omega)
  have a1 := allBelow_sound _ _ key v hv
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_or] at a1
  have a2 := allBelow_sound _ _ a1 w hw
  simp only [h1, Bool.not_true, Bool.false_or] at a2
  have a3 := allBelow_sound _ _ a2 x hx
  have a4 := allBelow_sound _ _ a3 y hy
  simp only [h2, Bool.not_true, Bool.false_or] at a4
  exact a4

theorem distinctAll (v w : Nat) (hv : v < 31) (hw : w < 31) (hne : v ≠ w) :
    px v ≠ px w ∨ py v ≠ py w := by
  have a1 := allBelow_sound _ _ distinct_ok v hv
  have a2 := allBelow_sound _ _ a1 w hw
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at a2
  rcases a2 with (h | h) | h
  · exact absurd h hne
  · exact Or.inl h
  · exact Or.inr h


theorem symmOK : ∀ u v : Fin 31, (nb u).testBit v = true → (nb v).testBit u = true := by
  decide +kernel

theorem irreflOK : ∀ u : Fin 31, ¬ (nb u).testBit u = true := by
  decide +kernel

/-- Jung's graph has vertices 0 through 30; vertices `u` and `v` are adjacent exactly when bit `v`
of the stored adjacency mask `nb u` of `u` is set. -/
def jungGraph : SimpleGraph (Fin 31) where
  Adj u v := (nb u).testBit v = true
  symm := ⟨fun u v h => symmOK u v h⟩
  loopless := ⟨fun u h => irreflOK u h⟩

instance : DecidableRel jungGraph.Adj := fun u v =>
  inferInstanceAs (Decidable ((nb u).testBit v = true))
/-! ### Cores -/

/-- A nonempty vertex set in which every vertex has at least two neighbours induces a subgraph
that is not acyclic. -/
theorem core_not_acyclic {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj] (C : Finset V)
    (hne : C.Nonempty)
    (h : ∀ v ∈ C, 2 ≤ (C.filter (H.Adj v)).card) :
    ¬ (H.induce (C : Set V)).IsAcyclic := by
  classical
  intro hac
  set K := H.induce (C : Set V) with hK
  have : Nonempty (C : Set V) := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  have h1 := hac.ncard_edgeSet_add_one_le_card
  have hdeg : ∀ x : (C : Set V), 2 ≤ K.degree x := by
    intro x
    have hx := h x.1 x.2
    have hmap : (K.neighborFinset x).map (Function.Embedding.subtype _) = C.filter (H.Adj x.1) := by
      ext w
      simp only [SetLike.coe_sort_coe, Finset.mem_map, SimpleGraph.mem_neighborFinset, hK,
        SimpleGraph.comap_adj, Function.Embedding.subtype_apply, Subtype.exists, exists_and_left,
        exists_prop, exists_eq_right_right, Finset.mem_filter]
      exact and_comm
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    rw [← Finset.card_map (Function.Embedding.subtype _), hmap]
    exact hx
  have hsum := K.sum_degrees_eq_twice_card_edges
  have hge : ∑ _x : (C : Set V), 2 ≤ ∑ x, K.degree x := Finset.sum_le_sum fun x _ => hdeg x
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hge
  have hn : Nat.card (C : Set V) = Fintype.card (C : Set V) := Nat.card_eq_fintype_card
  have he : K.edgeSet.ncard = K.edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card']; rfl
  omega


/-! ### Bitmask subsets -/

/-- The set of vertices whose bit is set in `m`. -/
def finOf (m : ℕ) : Finset (Fin 31) := Finset.univ.filter fun v => m.testBit v = true

theorem card_filter_testBit (k m : ℕ) :
    (Finset.univ.filter (fun v : Fin k => m.testBit v = true)).card = pcF k m := by
  induction k generalizing m with
  | zero => simp [pcF_zero]
  | succ k ih =>
    have ih' := ih (m / 2)
    rw [Finset.card_filter] at ih' ⊢
    rw [Fin.sum_univ_succ]
    have hs : ∀ i : Fin k, (if m.testBit ((i.succ : Fin (k + 1)) : ℕ) = true then 1 else 0) =
        (if (m / 2).testBit i = true then 1 else 0) := fun i => by
      rw [Fin.val_succ, Nat.testBit_succ]
    simp only [hs, ih']
    rw [pcF_succ]
    have h0 : (if m.testBit ((0 : Fin (k + 1)) : ℕ) = true then 1 else 0) = m % 2 := by
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [Nat.testBit_zero, h]
    rw [h0]

theorem card_finOf (m : ℕ) : (finOf m).card = pcF 31 m := card_filter_testBit 31 m

theorem mem_finOf (m : ℕ) (v : Fin 31) : v ∈ finOf m ↔ m.testBit v = true := by
  simp [finOf]

theorem exists_mask (S : Finset (Fin 31)) : ∃ m, S = finOf m := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by ext v; simp [finOf]⟩
  | insert a S ha ih =>
    obtain ⟨m, rfl⟩ := ih
    refine ⟨m ||| 2 ^ (a : ℕ), ?_⟩
    ext v
    simp only [finOf, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff]
    tauto


theorem acyclic_mono {T C : Finset (Fin 31)} (hsub : C ⊆ T)
    (h : (jungGraph.induce (T : Set (Fin 31))).IsAcyclic) :
    (jungGraph.induce (C : Set (Fin 31))).IsAcyclic := by
  refine SimpleGraph.IsAcyclic.comap ⟨fun x => ⟨x.1, hsub x.2⟩, fun hxy => hxy⟩ ?_ h
  intro x y hxy
  exact Subtype.ext (by simpa using congrArg Subtype.val hxy)

theorem filter_adj_eq (c : ℕ) (v : Fin 31) :
    (finOf c).filter (jungGraph.Adj v) =
      Finset.univ.filter (fun w : Fin 31 => (nb v &&& c).testBit w = true) := by
  ext w
  rw [Finset.mem_filter, mem_finOf, Finset.mem_filter, Nat.testBit_and]
  have : jungGraph.Adj v w ↔ (nb v).testBit w = true := Iff.rfl
  rw [this]
  simp only [Finset.mem_univ, true_and, Bool.and_eq_true]
  exact and_comm

theorem chk_sound (m c : ℕ) (h : chk m c = true) :
    ¬ (jungGraph.induce (finOf m : Set (Fin 31))).IsAcyclic := by
  intro hac
  unfold chk at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hv, hsub⟩ := h
  unfold valid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true'] at hv
  obtain ⟨hpos, hall⟩ := hv
  have hCsub : finOf c ⊆ finOf m := by
    intro v hv
    rw [mem_finOf] at hv ⊢
    have := congrArg (fun x => Nat.testBit x v) hsub
    simp only [Nat.testBit_and, hv, Bool.true_and] at this
    exact this
  have hne : (finOf c).Nonempty := by
    rw [← Finset.card_pos, card_finOf]; exact hpos
  refine core_not_acyclic jungGraph (finOf c) hne ?_ (acyclic_mono hCsub hac)
  intro v hvC
  rw [mem_finOf] at hvC
  have h2 := hall v v.2
  rcases h2 with h2 | h2
  · rw [hvC] at h2; exact absurd h2 (by simp)
  · rw [filter_adj_eq, card_filter_testBit]; exact h2

theorem cert_sound (m : ℕ) (h : cert m = true) :
    ¬ (jungGraph.induce (finOf m : Set (Fin 31))).IsAcyclic := by
  unfold cert at h
  simp only [List.any_eq_true, beq_iff_eq] at h
  obtain ⟨c, hc, hm⟩ := h
  have hv : valid c = true := List.all_eq_true.1 cores_valid c hc
  exact chk_sound m c (by unfold chk; simp [hv, hm])

theorem key (m : ℕ) (hS : (jungGraph.induce (finOf m : Set (Fin 31))).IsAcyclic) (w X : ℕ)
    (hw : w = m &&& X) (hc : cert w = true) : False := by
  refine cert_sound w hc (acyclic_mono ?_ hS)
  intro v hv
  rw [mem_finOf] at hv ⊢
  subst hw
  rw [Nat.testBit_and] at hv
  simp only [Bool.and_eq_true] at hv
  exact hv.1

theorem piece1 (m : ℕ) (hS : (jungGraph.induce (finOf m : Set (Fin 31))).IsAcyclic) :
    pcF 31 (m &&& 524160) ≤ g1 (m &&& 67) := by
  by_contra hlt
  rw [not_le] at hlt
  set P := m &&& 524227 with hP
  have hPle : P ≤ 524227 := Nat.and_le_right
  have h1 : P % 128 = P &&& 127 := by
    have := Nat.and_two_pow_sub_one_eq_mod P 7
    norm_num at this
    exact this.symm
  have hz : P % 128 = m &&& 67 := by
    rw [h1, hP, Nat.and_assoc]
    have : (524227 &&& 127 : ℕ) = 67 := by decide
    rw [this]
  have hza : (P % 128) &&& 67 = P % 128 := by rw [hz, Nat.and_assoc, Nat.and_self]
  have hlt2 : P / 128 < 4096 := by omega
  have hzlt : P % 128 < 128 := Nat.mod_lt _ (by norm_num)
  have hdec : P % 128 + 128 * (P / 128) = P := Nat.mod_add_div P 128
  have hA : P &&& 524160 = m &&& 524160 := by
    rw [hP, Nat.and_assoc]
    have : (524227 &&& 524160 : ℕ) = 524160 := by decide
    rw [this]
  have hT : P &&& 67 = m &&& 67 := by
    rw [hP, Nat.and_assoc]
    have : (524227 &&& 67 : ℕ) = 67 := by decide
    rw [this]
  have h := tbl1_ok (P % 128) hzlt hza (P / 128) hlt2
  rw [hdec, hA, hT] at h
  exact key m hS P 524227 hP (h hlt)

theorem piece2 (m : ℕ) (hS : (jungGraph.induce (finOf m : Set (Fin 31))).IsAcyclic) :
    pcF 31 (m &&& 2146959360) ≤ g2 (m &&& 76) := by
  by_contra hlt
  rw [not_le] at hlt
  set P := m &&& 2146959436 with hP
  have hPle : P ≤ 2146959436 := Nat.and_le_right
  have h1 : P % 524288 = P &&& 524287 := by
    have := Nat.and_two_pow_sub_one_eq_mod P 19
    norm_num at this
    exact this.symm
  have hz : P % 524288 = m &&& 76 := by
    rw [h1, hP, Nat.and_assoc]
    have : (2146959436 &&& 524287 : ℕ) = 76 := by decide
    rw [this]
  have hza : (P % 524288) &&& 76 = P % 524288 := by rw [hz, Nat.and_assoc, Nat.and_self]
  have hlt2 : P / 524288 < 4096 := by omega
  have hzlt : P % 524288 < 128 := by
    rw [hz]; exact lt_of_le_of_lt Nat.and_le_right (by norm_num)
  have hdec : P % 524288 + 524288 * (P / 524288) = P := Nat.mod_add_div P 524288
  have hA : P &&& 2146959360 = m &&& 2146959360 := by
    rw [hP, Nat.and_assoc]
    have : (2146959436 &&& 2146959360 : ℕ) = 2146959360 := by decide
    rw [this]
  have hT : P &&& 76 = m &&& 76 := by
    rw [hP, Nat.and_assoc]
    have : (2146959436 &&& 76 : ℕ) = 76 := by decide
    rw [this]
  have h := tbl2_ok (P % 524288) hzlt hza (P / 524288) hlt2
  rw [hdec, hA, hT] at h
  exact key m hS P 2146959436 hP (h hlt)


theorem pc_split (m : ℕ) : pcF 31 m = pcF 31 (m &&& 127) + pcF 31 (m &&& 524160) +
    pcF 31 (m &&& 2146959360) := by
  rw [← card_finOf, ← card_finOf, ← card_finOf, ← card_finOf]
  have hcov : ∀ v : Fin 31, (127 : ℕ).testBit v = true ∨ (524160 : ℕ).testBit v = true ∨
      (2146959360 : ℕ).testBit v = true := by decide +kernel
  have hd1 : ∀ v : Fin 31, ¬ ((127 : ℕ).testBit v = true ∧ (524160 : ℕ).testBit v = true) := by
    decide +kernel
  have hd2 : ∀ v : Fin 31, ¬ ((127 : ℕ).testBit v = true ∧
      (2146959360 : ℕ).testBit v = true) := by decide +kernel
  have hd3 : ∀ v : Fin 31, ¬ ((524160 : ℕ).testBit v = true ∧
      (2146959360 : ℕ).testBit v = true) := by decide +kernel
  have e : finOf m = (finOf (m &&& 127) ∪ finOf (m &&& 524160)) ∪ finOf (m &&& 2146959360) := by
    ext v
    simp only [Finset.mem_union, mem_finOf, Nat.testBit_and, Bool.and_eq_true]
    constructor
    · intro hm
      rcases hcov v with h | h | h
      · exact Or.inl (Or.inl ⟨hm, h⟩)
      · exact Or.inl (Or.inr ⟨hm, h⟩)
      · exact Or.inr ⟨hm, h⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have d1 : Disjoint (finOf (m &&& 127)) (finOf (m &&& 524160)) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    rw [mem_finOf, Nat.testBit_and] at h1 h2
    simp only [Bool.and_eq_true] at h1 h2
    exact hd1 v ⟨h1.2, h2.2⟩
  have d2 : Disjoint (finOf (m &&& 127) ∪ finOf (m &&& 524160)) (finOf (m &&& 2146959360)) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    rw [mem_finOf, Nat.testBit_and] at h2
    simp only [Bool.and_eq_true] at h2
    rcases Finset.mem_union.1 h1 with h1 | h1
    · rw [mem_finOf, Nat.testBit_and] at h1
      simp only [Bool.and_eq_true] at h1
      exact hd2 v ⟨h1.2, h2.2⟩
    · rw [mem_finOf, Nat.testBit_and] at h1
      simp only [Bool.and_eq_true] at h1
      exact hd3 v ⟨h1.2, h2.2⟩
  rw [e, Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1]

/-- No induced forest of the triangulation has 16 vertices. -/
theorem bound (S : Finset (Fin 31)) (hS : (jungGraph.induce (S : Set (Fin 31))).IsAcyclic) :
    S.card ≤ 15 := by
  obtain ⟨m, rfl⟩ := exists_mask S
  rw [card_finOf, pc_split m]
  have h1 := piece1 m hS
  have h2 := piece2 m hS
  have hy : m &&& 127 < 128 := lt_of_le_of_lt Nat.and_le_right (by norm_num)
  rcases tblC_ok (m &&& 127) hy with hc | hc
  · exact (key m hS _ 127 rfl hc).elim
  · have e1 : (m &&& 127) &&& 67 = m &&& 67 := by
      rw [Nat.and_assoc]
      have : (127 &&& 67 : ℕ) = 67 := by decide
      rw [this]
    have e2 : (m &&& 127) &&& 76 = m &&& 76 := by
      rw [Nat.and_assoc]
      have : (127 &&& 76 : ℕ) = 76 := by decide
      rw [this]
    rw [e1, e2] at hc
    omega

open SimpleGraph

/-- Twice the signed area of a triangle of real points. -/
def ori' (a b c : ℝ × ℝ) : ℝ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

theorem ori'_swap (a b c : ℝ × ℝ) : ori' b a c = - ori' a b c := by
  unfold ori'; ring

theorem segment_comm (a b : ℝ × ℝ) : Segment a b = Segment b a := by
  have key : ∀ a b : ℝ × ℝ, Segment a b ⊆ Segment b a := by
    rintro a b p ⟨t, ht0, ht1, h1, h2⟩
    refine ⟨1 - t, by linarith, by linarith, ?_, ?_⟩
    · rw [h1]; ring
    · rw [h2]; ring
  exact Set.Subset.antisymm (key a b) (key b a)

/-- A segment cannot meet a segment lying strictly on one side of its line. -/
theorem segment_sep (a b c d : ℝ × ℝ) (h : 0 < ori' a b c * ori' a b d) :
    Segment a b ∩ Segment c d ⊆ ∅ := by
  rintro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  exfalso
  have e1 : ori' a b p = 0 := by
    unfold ori'; rw [hp1, hp2]; ring
  have e2 : ori' a b p = (1 - s) * ori' a b c + s * ori' a b d := by
    unfold ori'; rw [hq1, hq2]; ring
  have hs' : 0 ≤ 1 - s := by linarith
  rcases mul_pos_iff.1 h with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · by_cases hsh : s ≤ 1 / 2
    · nlinarith [mul_nonneg hs0 hd.le]
    · nlinarith [mul_nonneg hs' hc.le]
  · by_cases hsh : s ≤ 1 / 2
    · nlinarith [mul_nonneg hs0 (neg_nonneg.2 hd.le)]
    · nlinarith [mul_nonneg hs' (neg_nonneg.2 hc.le)]

/-- Two segments from a common point to two non-collinear points meet only at it. -/
theorem segment_share (a b d : ℝ × ℝ) (h : ori' a b d ≠ 0) :
    Segment a b ∩ Segment a d ⊆ {a} := by
  rintro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  have e1 : t * (b.1 - a.1) = s * (d.1 - a.1) := by linarith
  have e2 : t * (b.2 - a.2) = s * (d.2 - a.2) := by linarith
  have ht : t * ori' a b d = 0 := by
    unfold ori'
    linear_combination (d.2 - a.2) * e1 - (d.1 - a.1) * e2
  have ht' : t = 0 := by
    rcases mul_eq_zero.1 ht with h0 | h0
    · exact h0
    · exact absurd h0 h
  subst ht'
  refine Prod.ext ?_ ?_ <;> simp [hp1, hp2]

theorem okPair_cases (a b c d : Nat) (h : okPair a b c d = true) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) ∨ 0 < ori a b c * ori a b d ∨ 0 < ori c d a * ori c d b ∨
    (a = c ∧ ori a b d ≠ 0) ∨ (a = d ∧ ori a b c ≠ 0) ∨ (b = c ∧ ori a b d ≠ 0) ∨
    (b = d ∧ ori a b c ≠ 0) := by
  simp only [okPair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  tauto

/-- Two edges `ab`, `cd` are the same, or separated by a line through one of them, or share
exactly one endpoint with the three points not collinear. -/
def okPairP (a b c d : Fin 31) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c) ∨
  0 < ori a b c * ori a b d ∨ 0 < ori c d a * ori c d b ∨
  (a = c ∧ ori a b d ≠ 0) ∨ (a = d ∧ ori a b c ≠ 0) ∨
  (b = c ∧ ori a b d ≠ 0) ∨ (b = d ∧ ori a b c ≠ 0)

theorem planarOK (v w : Fin 31) (hvw : jungGraph.Adj v w) (x y : Fin 31) (hxy : jungGraph.Adj x y) :
    okPairP v w x y := by
  have h := okPair_cases v w x y (planAll v w x y v.2 w.2 x.2 y.2 hvw hxy)
  unfold okPairP
  simp only [Fin.ext_iff]
  exact h

theorem distinctOK (v w : Fin 31) (hne : v ≠ w) : px v ≠ px w ∨ py v ≠ py w :=
  distinctAll v w v.2 w.2 (fun h => hne (Fin.ext h))

open SimpleGraph

def pt (v : Fin 31) : ℝ × ℝ := ((px v : ℝ), (py v : ℝ))

theorem ori_cast (a b c : Fin 31) : ((ori a b c : ℤ) : ℝ) = ori' (pt a) (pt b) (pt c) := by
  simp only [ori, ori', pt]; push_cast; ring

theorem ori_pos (a b c d e f : Fin 31) (h : 0 < ori a b c * ori d e f) :
    0 < ori' (pt a) (pt b) (pt c) * ori' (pt d) (pt e) (pt f) := by
  rw [← ori_cast, ← ori_cast, ← Int.cast_mul]; exact_mod_cast h

theorem ori_ne (a b c : Fin 31) (h : ori a b c ≠ 0) : ori' (pt a) (pt b) (pt c) ≠ 0 := by
  rw [← ori_cast]; exact_mod_cast h

theorem pt_inj : Function.Injective pt := by
  intro v w h
  by_contra hne
  rcases distinctOK v w hne with h1 | h1
  · apply h1; have := congrArg Prod.fst h; simpa [pt] using this
  · apply h1; have := congrArg Prod.snd h; simpa [pt] using this

theorem jungGraph_planar : jungGraph.IsPlanar := by
  right
  refine ⟨pt, pt_inj, ?_, ?_⟩
  · intro v w hvw heq
    exact jungGraph.ne_of_adj hvw (pt_inj heq)
  · intro v w x y hvw hxy hne
    rcases planarOK v w hvw x y hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1; subst h2; exact absurd rfl hne
    · subst h1; subst h2; exact absurd (Set.pair_comm _ _) hne
    · intro p hp
      exact absurd hp (fun hp' => (segment_sep _ _ _ _ (ori_pos _ _ _ _ _ _ h)) hp')
    · intro p hp
      exact absurd ⟨hp.2, hp.1⟩ (fun hp' => (segment_sep _ _ _ _ (ori_pos _ _ _ _ _ _ h)) hp')
    · subst h1
      intro p hp
      have := segment_share _ _ _ (ori_ne _ _ _ h2) hp
      rw [Set.mem_singleton_iff] at this
      subst this; simp
    · subst h1
      intro p hp
      rw [segment_comm (pt x) (pt v)] at hp
      have := segment_share _ _ _ (ori_ne _ _ _ h2) hp
      rw [Set.mem_singleton_iff] at this
      subst this; simp
    · subst h1
      intro p hp
      rw [segment_comm (pt v) (pt w)] at hp
      have h3 : ori' (pt w) (pt v) (pt y) ≠ 0 := by
        rw [ori'_swap]; exact neg_ne_zero.2 (ori_ne _ _ _ h2)
      have := segment_share _ _ _ h3 hp
      rw [Set.mem_singleton_iff] at this
      subst this; simp
    · subst h1
      intro p hp
      rw [segment_comm (pt v) (pt w), segment_comm (pt x) (pt w)] at hp
      have h3 : ori' (pt w) (pt v) (pt x) ≠ 0 := by
        rw [ori'_swap]; exact neg_ne_zero.2 (ori_ne _ _ _ h2)
      have := segment_share _ _ _ h3 hp
      rw [Set.mem_singleton_iff] at this
      subst this; simp

end

end Jung

/--
**Negation of the Albertson–Berman conjecture, as a statement.**

The Albertson–Berman conjecture (M. O. Albertson and D. M. Berman, "A conjecture on planar graphs",
in *Graph Theory and Related Topics*, Academic Press, 1979) is `conjecture`. In the unrefereed
preprint arXiv:2608.17350v1 (submitted 18 August 2026), Heejae Jung writes in the abstract: "We
disprove the conjecture with an explicit 31-vertex plane triangulation $T$ satisfying $a(T)=15$."
Here $a(T)$ is the maximum number of vertices in an induced forest of $T$.

This theorem states `¬ conjecture` and proves it from Jung's graph `Jung.jungGraph` (31 vertices,
given by adjacency bitmasks): it is planar (`Jung.jungGraph_planar`, a kernel-checked straight-line
drawing) and no induced forest of it has more than `15` vertices (`Jung.bound`, kernel-checked
tables), while `2 * 15 < 31`. `Jung.bound` is an upper bound of `15`; that the maximum is exactly
`15` also needs an induced forest on `15` vertices, which is part of Jung's claim and is not proved
here. For finite simple graphs, planarity is equivalent to admitting an injective crossing-free
straight-line drawing (István Fáry, 1948).

As of 7 December 2026, the Lean statement
`MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.conjecture_refuted` is proved in this library
(Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`,
`Classical.choice`, `Quot.sound`, as verified at commit d24183892a69db8c643952f7d335601c241eb883).

Source: H. Jung, A 15/31 counterexample family to the Albertson-Berman conjecture,
arXiv:2608.17350v1 (submitted 18 August 2026), https://arxiv.org/abs/2608.17350v1; Open Problem
Garden, Large induced forest in a planar graph (node 46634),
https://www.openproblemgarden.org/op/large_induced_forest_in_a_planar_graph, which also records
counterexamples of M. Makarov (unrefereed preprint arXiv:2608.13964v1, 14 August 2026, which reports
39 vertices and `a(G) = 19`) and of W. Cames van Batenburg (House of Graphs 57246).
-/
theorem conjecture_refuted : ¬ conjecture := by
  intro h
  obtain ⟨S, hS, hc⟩ := h (Fin 31) Jung.jungGraph Jung.jungGraph_planar
  have h15 := Jung.bound S hS
  rw [Fintype.card_fin] at hc
  omega

end MathlibExt.GraphTheory.OpenGardenProblem46634Wanted
