/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.EvenHoleThroughVertexDefs

import CSLibExt.Computability.Complexity.Karp.ColorCorrect
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to EVEN HOLE THROUGH A GIVEN VERTEX

`satDec_polyManyOneRed_evenHoleThroughVertex`: a polynomial-time many-one reduction from SAT to
EVEN HOLE THROUGH A GIVEN VERTEX.

SAT is first reduced to 3-COLOR by `Cslib.Complexity.Karp.reduceCol`. A graph `H` on `n`
vertices is then sent to a graph built from two parallel paths between a vertex `start` and a
vertex `finish`. Each vertex `i < n` of `H` owns a layer of both paths: on the first path the
layer runs `L i - A i x - C i x - L (i + 1)`, on the second `R i - B i x - D i x - R (i + 1)`,
with one branch for each of the three colors `x`. Within a layer, `A i x` is joined to `B i y`
and `C i x` to `D i y` for `x ≠ y`. For every edge `i < j` of `H` and every color `x`, the
vertex `A j x` is joined to `A i x` and to `D i x`.

An even hole through `start` passes through one branch of every layer on both paths, and the
two branches of a layer have the same color; the chords of the edges of `H` forbid equal colors
at adjacent vertices, so the branches give a proper 3-coloring of `H`. Conversely, a proper
3-coloring selects branches that close into a chordless cycle of length `6 * n + 4` through
`start`. The target instance is emitted with bounded loops over unary counters.

Source:
D. Bienstock, "On the complexity of testing for odd holes and induced odd paths", Discrete
Mathematics 90 (1991), 85-92, doi:10.1016/0012-365X(91)90098-M, and "Corrigendum", Discrete
Mathematics 102 (1992), 109, doi:10.1016/0012-365X(92)90357-L.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EvenHoleThroughVertex

section Helpers

open ComplexityTheory BitstringEncoding Computability Turing Function TM2Program
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)
open OddHoleThroughVertex

private abbrev Color := Fin 3

-- A layer runs from L to A to C to the next L, and from R to B to D to the next R.
private inductive Node
  | start | finish
  | L (i : ℕ) | R (i : ℕ)
  | A (i : ℕ) (x : Color) | B (i : ℕ) (x : Color)
  | C (i : ℕ) (x : Color) | D (i : ℕ) (x : Color)

open Node

private def Conflict (es : List (ℕ × ℕ)) (i j : ℕ) : Prop :=
  i < j ∧ ((i, j) ∈ es ∨ (j, i) ∈ es)

variable {n : ℕ} {es : List (ℕ × ℕ)}

private inductive Step (n : ℕ) (es : List (ℕ × ℕ)) : Node → Node → Prop
  | sl : Step n es start (L 0)
  | sr : Step n es start (R 0)
  | lf : Step n es (L n) finish
  | rf : Step n es (R n) finish
  | la {i x} : i < n → Step n es (L i) (A i x)
  | rb {i x} : i < n → Step n es (R i) (B i x)
  | ac {i x} : i < n → Step n es (A i x) (C i x)
  | bd {i x} : i < n → Step n es (B i x) (D i x)
  | cl {i x} : i < n → Step n es (C i x) (L (i + 1))
  | dr {i x} : i < n → Step n es (D i x) (R (i + 1))
  | ab {i x y} : i < n → x ≠ y → Step n es (A i x) (B i y)
  | cd {i x y} : i < n → x ≠ y → Step n es (C i x) (D i y)
  | aa {i j x} : Conflict es i j → Step n es (A i x) (A j x)
  | da {i j x} : Conflict es i j → Step n es (D i x) (A j x)

-- Record the two parity classes of the image of an induced even cycle.
private structure HoleTrace (n : ℕ) (es : List (ℕ × ℕ)) where
  hit : Node → Bool → Prop
  root : hit start true
  apart : ∀ {u v p}, Step n es u v → hit u p → hit v p → False
  more : ∀ {u p}, hit u p → ∀ w : Node, ∃ v, v ≠ w ∧ hit v (!p) ∧
    (Step n es u v ∨ Step n es v u)

private def Selected (t : HoleTrace n es) (i : ℕ) (x : Color) (p : Bool) : Prop :=
  t.hit (L i) p ∧ t.hit (R i) p ∧ t.hit (A i x) (!p) ∧ t.hit (B i x) (!p) ∧
    t.hit (C i x) p ∧ t.hit (D i x) p ∧ t.hit (L (i + 1)) (!p) ∧ t.hit (R (i + 1)) (!p)

private lemma excluded (t : HoleTrace n es) {i x p} (hi : i < n) (h : Selected t i x p)
    {y q} (hne : y ≠ x) :
    ¬t.hit (A i y) q ∧ ¬t.hit (B i y) q ∧ ¬t.hit (C i y) q ∧ ¬t.hit (D i y) q := by
  obtain ⟨l, r, a, b, c, d, l', r'⟩ := h
  rcases show q = p ∨ q = (!p) by cases q <;> cases p <;> simp with rfl | rfl
  · exact ⟨t.apart (.la hi) l, t.apart (.rb hi) r, fun z => t.apart (.cd hi hne) z d,
      t.apart (.cd hi hne.symm) c⟩
  · exact ⟨fun z => t.apart (.ab hi hne) z b, t.apart (.ab hi hne.symm) a,
      fun z => t.apart (.cl hi) z l', fun z => t.apart (.dr hi) z r'⟩

private lemma noConflict (t : HoleTrace n es) {i j x p q} (e : Conflict es i j)
    (h : Selected t i x p) (a : t.hit (A j x) q) : False := by
  rcases show q = p ∨ q = (!p) by cases q <;> cases p <;> simp with rfl | rfl
  · exact t.apart (.da e) h.2.2.2.2.2.1 a
  · exact t.apart (.aa e) h.2.2.1 a

private lemma extendLayer (t : HoleTrace n es) {i p x y} (hi : i < n)
    (prev : ∀ j < i, ∃ z q, Selected t j z q)
    (l : t.hit (L i) p) (r : t.hit (R i) p)
    (a : t.hit (A i x) (!p)) (b : t.hit (B i y) (!p)) : Selected t i x p := by
  have hxy : x = y := by
    by_contra h
    exact t.apart (.ab hi h) a b
  subst y
  have d : t.hit (D i x) p := by
    obtain ⟨v, ne, hv, e⟩ := t.more b (R i)
    rw [Bool.not_not] at hv
    rcases e with e | e <;> cases e
    · exact hv
    · exact (ne rfl).elim
    · exact (t.apart (.la hi) l hv).elim
  have c : t.hit (C i x) p := by
    obtain ⟨v, ne, hv, e⟩ := t.more a (L i)
    rw [Bool.not_not] at hv
    rcases e with e | e <;> cases e
    · exact hv
    · exact (t.apart (.rb hi) r hv).elim
    · rename_i e
      exact (t.apart (.da e) d hv).elim
    · exact (ne rfl).elim
    · rename_i j e
      obtain ⟨z, q, hz⟩ := prev j e.1
      by_cases eq : x = z
      · subst z
        exact (noConflict t e hz a).elim
      · exact ((excluded t (e.1.trans hi) hz eq).1 hv).elim
    · rename_i j e
      obtain ⟨z, q, hz⟩ := prev j e.1
      by_cases eq : x = z
      · subst z
        exact (noConflict t e hz a).elim
      · exact ((excluded t (e.1.trans hi) hz eq).2.2.2 hv).elim
  have noC (z) (hc : t.hit (C i z) (!p)) : False := by
    obtain ⟨v, ne, hv, e⟩ := t.more hc (D i x)
    rw [Bool.not_not] at hv
    rcases e with e | e <;> cases e
    · exact t.apart (.cl hi) c hv
    · exact t.apart (.cd hi (fun h => ne (by rw [← h]))) c hv
    · exact t.apart (.la hi) l hv
  have rr : t.hit (R (i + 1)) (!p) := by
    obtain ⟨v, ne, hv, e⟩ := t.more d (B i x)
    rcases e with e | e <;> cases e
    · exact hv
    · rename_i e
      exact (t.apart (.aa e) a hv).elim
    · exact (ne rfl).elim
    · exact (noC _ hv).elim
  refine ⟨l, r, a, b, c, d, ?_, rr⟩
  obtain ⟨v, ne, hv, e⟩ := t.more c (A i x)
  rcases e with e | e <;> cases e
  · exact hv
  · exact (t.apart (.dr hi) hv rr).elim
  · exact (ne rfl).elim

private lemma allSelected (t : HoleTrace n es) (i : ℕ) (hi : i < n) : ∃ x p, Selected t i x p := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have prev : ∀ j < i, ∃ x p, Selected t j x p := fun j hj => ih j hj (hj.trans hi)
    cases i with
    | zero =>
      have l : t.hit (L 0) false := by
        obtain ⟨v, ne, hv, e⟩ := t.more t.root (R 0)
        rcases e with e | e <;> cases e
        · exact hv
        · exact (ne rfl).elim
      have r : t.hit (R 0) false := by
        obtain ⟨v, ne, hv, e⟩ := t.more t.root (L 0)
        rcases e with e | e <;> cases e
        · exact (ne rfl).elim
        · exact hv
      obtain ⟨u, nu, hu, eu⟩ := t.more l start
      obtain ⟨v, nv, hv, ev⟩ := t.more r start
      rcases eu with e | e <;> cases e
      · omega
      · rcases ev with e | e <;> cases e
        · omega
        · exact ⟨_, _, extendLayer t hi prev l r hu hv⟩
        · exact (nv rfl).elim
      · exact (nu rfl).elim
    | succ j =>
      obtain ⟨z, q, hz⟩ := prev j (by omega)
      obtain ⟨l, r⟩ := hz.2.2.2.2.2.2
      obtain ⟨u, nu, hu, eu⟩ := t.more l (C j z)
      obtain ⟨v, nv, hv, ev⟩ := t.more r (D j z)
      rcases eu with e | e <;> cases e
      · omega
      · rcases ev with e | e <;> cases e
        · omega
        · exact ⟨_, _, extendLayer t hi prev l r hu hv⟩
        · exact ((excluded t (by omega) hz (fun h => nv (by rw [h]))).2.2.2 hv).elim
      · exact ((excluded t (by omega) hz (fun h => nu (by rw [h]))).2.2.1 hu).elim

private lemma traceColoring (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (t : HoleTrace n es) : (edgeGraph n es).Colorable 3 := by
  have existsColor (i : ℕ) : ∃ x, i < n → ∃ p, Selected t i x p := by
    by_cases hi : i < n
    · obtain ⟨x, h⟩ := allSelected t i hi
      exact ⟨x, fun _ => h⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose f hf using existsColor
  apply (colorable_iff_exists_colProper hb).2
  refine ⟨f, ?_⟩
  rintro ⟨i, j⟩ he eq
  obtain ⟨hi, hj, ne⟩ := hb _ he
  obtain ⟨p, hp⟩ := hf i hi
  obtain ⟨q, hq⟩ := hf j hj
  change f i = f j at eq
  rw [eq] at hp
  rcases lt_or_gt_of_ne ne with h | h
  · exact noConflict t ⟨h, .inl he⟩ hp hq.2.2.1
  · exact noConflict t ⟨h, .inr he⟩ hq hp.2.2.1

private def pos (n : ℕ) : Node → ℕ
  | start => 0
  | L i => 3 * i + 1
  | A i _ => 3 * i + 2
  | C i _ => 3 * i + 3
  | finish => 3 * n + 2
  | R i => 6 * n + 3 - 3 * i
  | B i _ => 6 * n + 2 - 3 * i
  | D i _ => 6 * n + 1 - 3 * i

private def Chosen (n : ℕ) (f : ℕ → Color) : Node → Prop
  | start | finish => True
  | L i | R i => i ≤ n
  | A i x | B i x | C i x | D i x => i < n ∧ f i = x

private def Consecutive (k i j : ℕ) : Prop := i + 1 = j ∨ (i + 1 = k ∧ j = 0)

private lemma pos_unique {f : ℕ → Color} {u v : Node}
    (hu : Chosen n f u) (hv : Chosen n f v) (he : pos n u = pos n v) : u = v := by
  cases u <;> cases v <;> simp only [Chosen, pos] at hu hv he <;> try first | rfl | omega
  all_goals simp only [Node.L.injEq, Node.R.injEq, Node.A.injEq, Node.B.injEq,
    Node.C.injEq, Node.D.injEq] ; first | omega | (constructor <;> grind)

private lemma pos_exists (f : ℕ → Color) (i : Fin (6 * n + 4)) :
    ∃ v, Chosen n f v ∧ pos n v = i.val := by
  by_cases h : i.val = 0
  · exact ⟨start, trivial, h.symm⟩
  by_cases h' : i.val = 3 * n + 2
  · exact ⟨finish, trivial, h'.symm⟩
  by_cases hl : i.val < 3 * n + 2
  · let j := (i.val - 1) / 3
    rcases show i.val = 3 * j + 1 ∨ i.val = 3 * j + 2 ∨ i.val = 3 * j + 3 by
      unfold j; omega with e | e | e
    · exact ⟨L j, by simp only [Chosen]; omega, e.symm⟩
    · exact ⟨A j (f j), ⟨by omega, rfl⟩, e.symm⟩
    · exact ⟨C j (f j), ⟨by omega, rfl⟩, e.symm⟩
  · let j := (6 * n + 3 - i.val) / 3
    rcases show i.val = 6 * n + 3 - 3 * j ∨ i.val = 6 * n + 2 - 3 * j ∨
        i.val = 6 * n + 1 - 3 * j by unfold j; omega with e | e | e
    · exact ⟨R j, by simp only [Chosen]; omega, e.symm⟩
    · exact ⟨B j (f j), ⟨by omega, rfl⟩, e.symm⟩
    · exact ⟨D j (f j), ⟨by omega, rfl⟩, e.symm⟩

private def Adj (n : ℕ) (es : List (ℕ × ℕ)) (u v : Node) :=
  Step n es u v ∨ Step n es v u

private lemma nextChosen {f : ℕ → Color} {u : Node} (hu : Chosen n f u) :
    ∃ v, Chosen n f v ∧ Consecutive (6 * n + 4) (pos n u) (pos n v) ∧ Adj n es u v := by
  cases u <;> simp only [Chosen] at hu
  case start => exact ⟨L 0, Nat.zero_le _, .inl rfl, .inl .sl⟩
  case finish =>
    exact ⟨R n, le_rfl, .inl (by simp only [pos]; omega), .inr .rf⟩
  case L i =>
    rcases hu.eq_or_lt with rfl | hi
    · exact ⟨finish, trivial, .inl rfl, .inl .lf⟩
    · exact ⟨A i (f i), ⟨hi, rfl⟩, .inl rfl, .inl (.la hi)⟩
  case R i =>
    cases i with
    | zero => exact ⟨start, trivial, .inr ⟨rfl, rfl⟩, .inr .sr⟩
    | succ i =>
      exact ⟨D i (f i), ⟨hu, rfl⟩, .inl (by simp only [pos]; omega), .inr (.dr hu)⟩
  case A i x => exact ⟨C i x, hu, .inl rfl, .inl (.ac hu.1)⟩
  case B i x => exact ⟨R i, hu.1.le, .inl (by simp only [pos]; omega), .inr (.rb hu.1)⟩
  case C i x =>
    exact ⟨L (i + 1), hu.1, .inl (by simp only [pos]; omega), .inl (.cl hu.1)⟩
  case D i x => exact ⟨B i x, hu, .inl (by simp only [pos]; omega), .inr (.bd hu.1)⟩

private lemma chosenStep {f : ℕ → Color} (hf : ColProper f es)
    {u v : Node} (hu : Chosen n f u) (hv : Chosen n f v) (e : Step n es u v) :
    Consecutive (6 * n + 4) (pos n u) (pos n v) ∨
      Consecutive (6 * n + 4) (pos n v) (pos n u) := by
  have diff {i j} (h : Conflict es i j) : f i ≠ f j := by
    rcases h.2 with h | h
    · exact hf _ h
    · exact (hf _ h).symm
  cases e <;> simp only [Chosen, pos, Consecutive] at * <;> try omega
  all_goals grind

private lemma oneStep {k : ℕ} (hk : 4 ≤ k) (i j : Fin k) :
    (j - i).val = 1 ↔ Consecutive k i.val j.val := by
  unfold Consecutive
  by_cases le : i ≤ j
  · rw [Fin.sub_val_of_le le]
    omega
  · rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma circle {k : ℕ} (hk : 4 ≤ k) (i j : Fin k) :
    (SimpleGraph.cycleGraph k).Adj i j ↔
      Consecutive k i.val j.val ∨ Consecutive k j.val i.val := by
  rw [SimpleGraph.cycleGraph_adj', oneStep hk, oneStep hk, or_comm]

private lemma walkOfColoring {f : ℕ → Color} (hf : ColProper f es) (n : ℕ) :
    ∃ g : Fin (6 * n + 4) → Node, Function.Injective g ∧ g 0 = start ∧
      ∀ i j, Adj n es (g i) (g j) ↔ (SimpleGraph.cycleGraph (6 * n + 4)).Adj i j := by
  choose g hg pg using pos_exists (n := n) f
  have forward (i j : Fin (6 * n + 4)) (h : Consecutive (6 * n + 4) i.val j.val) :
      Adj n es (g i) (g j) := by
    obtain ⟨v, hv, hc, he⟩ := nextChosen (es := es) (hg i)
    rw [pg] at hc
    have eq : pos n v = pos n (g j) := by
      rw [pg]
      unfold Consecutive at hc h
      have bound : pos n v < 6 * n + 4 := by
        cases v <;> simp only [Chosen, pos] at hv ⊢ <;> omega
      omega
    rwa [pos_unique hv (hg j) eq] at he
  refine ⟨g, ?_, pos_unique (hg 0) (show Chosen n f start from trivial) (pg 0), ?_⟩
  · intro i j he
    exact Fin.ext (by rw [← pg i, ← pg j, he])
  · intro i j
    rw [circle (by omega)]
    constructor
    · rw [← pg i, ← pg j]
      rintro (e | e)
      · exact chosenStep hf (hg i) (hg j) e
      · exact (chosenStep hf (hg j) (hg i) e).symm
    · rintro (e | e)
      · exact forward i j e
      · exact Or.symm (forward j i e)

private lemma twoNeighbors {k : ℕ} (hk : 4 ≤ k) (i : Fin k) :
    ∃ j l, j ≠ l ∧ (SimpleGraph.cycleGraph k).Adj i j ∧
      (SimpleGraph.cycleGraph k).Adj i l := by
  let j : Fin k := ⟨if i.val + 1 = k then 0 else i.val + 1, by split <;> omega⟩
  let l : Fin k := ⟨if i.val = 0 then k - 1 else i.val - 1, by split <;> omega⟩
  refine ⟨j, l, ?_, (circle hk _ _).2 (.inl ?_), (circle hk _ _).2 (.inr ?_)⟩
  · simp only [ne_eq, Fin.ext_iff, j, l]
    split_ifs <;> omega
  · simp only [Consecutive, j]
    split <;> omega
  · simp only [Consecutive, l]
    split <;> omega

private lemma coloringOfWalk {k : ℕ} (hk : 4 ≤ k) (he : Even k)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (g : Fin k → Node) (inj : Function.Injective g) (x : Fin k) (hx : g x = start)
    (adj : ∀ i j, Adj n es (g i) (g j) ↔ (SimpleGraph.cycleGraph k).Adj i j) :
    (edgeGraph n es).Colorable 3 := by
  let parity (i : Fin k) := decide (i.val % 2 = x.val % 2)
  have flip (i j : Fin k) (h : (SimpleGraph.cycleGraph k).Adj i j) :
      parity j = (!parity i) := by
    rw [circle hk] at h
    unfold Consecutive at h
    obtain ⟨m, hm⟩ := he
    unfold parity
    rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  apply traceColoring hb
  refine { hit := fun u p => ∃ i, g i = u ∧ parity i = p
           root := ⟨x, hx, by simp [parity]⟩
           apart := ?_
           more := ?_ }
  · rintro _ _ _ e ⟨i, rfl, rfl⟩ ⟨j, rfl, hj⟩
    have h := flip i j ((adj i j).1 (.inl e))
    rw [hj] at h
    revert h
    cases parity i <;> simp
  · rintro _ _ ⟨i, rfl, rfl⟩ w
    obtain ⟨j, l, ne, hj, hl⟩ := twoNeighbors hk i
    by_cases eq : g j = w
    · exact ⟨g l, fun h => ne (inj (eq.trans h.symm)), ⟨l, rfl, flip i l hl⟩, (adj i l).2 hl⟩
    · exact ⟨g j, eq, ⟨j, rfl, flip i j hj⟩, (adj i j).2 hj⟩

private def label : Node → ℕ
  | start => 0
  | finish => 1
  | L i => 14 * i + 2
  | R i => 14 * i + 3
  | A i x => 14 * i + 4 + x.val
  | B i x => 14 * i + 7 + x.val
  | C i x => 14 * i + 10 + x.val
  | D i x => 14 * i + 13 + x.val

private def row : Node → ℕ
  | start | finish => 0
  | L i | R i | A i _ | B i _ | C i _ | D i _ => i

private lemma row_label (u : Node) : (label u - 2) / 14 = row u := by
  cases u <;> simp only [row, label] <;> omega

private lemma label_injective : Function.Injective label := by
  intro u v h
  have e : row u = row v := by rw [← row_label, ← row_label, h]
  cases u <;> cases v <;> simp only [label, row] at h e <;>
    first | rfl | omega | grind

private def count (n : ℕ) := 14 * n + 16

private lemma step_bound (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    {u v} (e : Step n es u v) : label u < count n ∧ label v < count n ∧ label u ≠ label v := by
  have bound {i j} (h : Conflict es i j) : i < j ∧ j < n := by
    refine ⟨h.1, ?_⟩
    rcases h.2 with h | h
    · exact (hb _ h).2.1
    · exact (hb _ h).1
  cases e <;> simp only [label, count] <;> try omega
  all_goals rename_i h; have := bound h; omega

private def Arc (n : ℕ) (es : List (ℕ × ℕ)) (a b : ℕ) : Prop :=
  ∃ u v, Step n es u v ∧ label u = a ∧ label v = b

private lemma arc_bound (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    {a b} (h : Arc n es a b) : a < count n ∧ b < count n ∧ a ≠ b ∧ ¬Arc n es b a := by
  obtain ⟨u, v, e, rfl, rfl⟩ := h
  obtain ⟨ha, hb', ne⟩ := step_bound hb e
  refine ⟨ha, hb', ne, ?_⟩
  rintro ⟨w, z, e', hw, hz⟩
  obtain rfl := label_injective hw
  obtain rfl := label_injective hz
  cases e <;> cases e'
  rename_i h h'
  exact (Nat.lt_asymm h.1 h'.1)

private abbrev Bits := List Bool

/-! ### Bounded loops over unary counters -/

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

private def output (s : Bits) := afterFrame (afterFrame (afterFrame s))

private theorem step_run (f : Bits → Bits) (x : Bits) (m : ℕ) (n k : ℕ) (p a : Bits)
    (hf : ∀ i < n, (f (delimit (unary i) ++ x)).length ≤ m)
    (hp : n * m ≤ p.length) (hk : n ≤ k) :
    output ((step f)^[k] (state (unary n) x p a)) = collect f n x ++ a := by
  induction n generalizing k p a with
  | zero =>
    rw [iterate_fixed (show step f (state (unary 0) x p a) = state (unary 0) x p a by
      simp [step, state, unary])]
    simp [output, state, collect]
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

/-! ### Adjacency in the raw edge list -/

private def adj (es : List (ℕ × ℕ)) (u v : ℕ) : Bool := decide ((u, v) ∈ es ∨ (v, u) ∈ es)

private def equalSize (x y : Bits) : Bool :=
  decide (x.length ≤ y.length) && decide (y.length ≤ x.length)

private theorem polyEqualSize {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => equalSize (a s) (b s)) :=
  IsPolyTime.combine Bool.and ((polyPair hb ha).comp polyLengthLe)
    ((polyPair ha hb).comp polyLengthLe)

private def sameEdge (c b : Bits) : Bool :=
  (equalSize (firstFrame c) (firstFrame b) && equalSize (afterFrame c) (afterFrame b)) ||
  (equalSize (firstFrame c) (afterFrame b) && equalSize (afterFrame c) (firstFrame b))

private theorem polySameEdge :
    IsPolyTime (fun s => sameEdge (firstFrame s) (afterFrame s)) := by
  have hu := polyFirstFrame.comp polyFirstFrame
  have hv := polyFirstFrame.comp polyAfterFrame
  have ha := polyAfterFrame.comp polyFirstFrame
  have hb := polyAfterFrame.comp polyAfterFrame
  exact IsPolyTime.combine Bool.or
    (IsPolyTime.combine Bool.and (polyEqualSize hu ha) (polyEqualSize hv hb))
    (IsPolyTime.combine Bool.and (polyEqualSize hu hb) (polyEqualSize hv ha))

private theorem hasEdge (u v : ℕ) (es : List (ℕ × ℕ)) :
    anyF sameEdge (rawPair (u, v)) (rawEdges es) = adj es u v := by
  rw [Bool.eq_iff_iff, adj, decide_eq_true_iff]
  simp only [anyF, rawEdges, undelimitBlocks_flatten_delimit, List.any_eq_true, List.mem_map]
  constructor
  · rintro ⟨b, ⟨⟨i, j⟩, he, rfl⟩, h⟩
    simp only [sameEdge, rawPair, firstFrame_delimit, afterFrame_delimit, equalSize, unary,
      List.length_replicate, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · left
      rwa [show u = i by omega, show v = j by omega]
    · right
      rwa [show v = i by omega, show u = j by omega]
  · rintro (h | h)
    · exact ⟨_, ⟨_, h, rfl⟩, by simp [sameEdge, equalSize]⟩
    · exact ⟨_, ⟨_, h, rfl⟩, by simp [sameEdge, rawPair, equalSize]⟩

private theorem encode_append {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  change (((xs ++ ys).map bitEncode).map delimit).flatten = _
  rw [List.map_append, List.map_append, List.flatten_append]
  rfl

private theorem length_unary (i : ℕ) : (unary i).length = i := List.length_replicate

private theorem collect_flat {α : Type} [BitstringEncoding α] (f : Bits → Bits)
    (g : ℕ → List α) (m : ℕ) (ctx : Bits)
    (hf : ∀ i, f (delimit (unary i) ++ ctx) = bitEncode (g i)) :
    collect f m ctx = bitEncode ((List.range m).flatMap g) := by
  unfold collect
  generalize List.range m = l
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons, hf, ih, List.flatMap_cons, encode_append]

private theorem length_collect (f : Bits → Bits) (m k : ℕ) (ctx : Bits)
    (hf : ∀ i, (f (delimit (unary i) ++ ctx)).length = m) :
    (collect f k ctx).length = k * m := by
  unfold collect
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [hf, add_mul]

private theorem polySelf {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => collect f (firstFrame s).length s) := by
  simpa only [comp_def, firstFrame_delimit, afterFrame_delimit] using
    (polyPack polyFirstFrame polyId).comp (polyCollect hf)

-- The second frame, a unary number.
private def pickN (t : Bits) : Bits := firstFrame (afterFrame t)

-- For `delimit a ++ (delimit (unary m) ++ r)`, a word of length `m * |a|`.
private def mulS (x : Bits) : Bits := collect pickN (firstFrame x).length (afterFrame x)

private theorem polyMulS : IsPolyTime mulS :=
  polyCollect (f := pickN) (polyAfterFrame.comp polyFirstFrame)

private theorem mulS_length (a r : Bits) (m : ℕ) :
    (mulS (delimit a ++ (delimit (unary m) ++ r))).length = m * a.length := by
  rw [mulS, firstFrame_delimit, afterFrame_delimit, length_collect pickN m, Nat.mul_comm]
  intro i
  rw [pickN, afterFrame_delimit, firstFrame_delimit, length_unary]

/-! ### The target edge list -/

-- Fields of the context `s, j, r, i, n` (unary) followed by the raw edges.
private def f1 (t : Bits) : Bits := firstFrame t
private def f2 (t : Bits) : Bits := firstFrame (afterFrame t)
private def f3 (t : Bits) : Bits := firstFrame (afterFrame (afterFrame t))
private def f4 (t : Bits) : Bits := firstFrame (afterFrame (afterFrame (afterFrame t)))
private def f5 (t : Bits) : Bits :=
  firstFrame (afterFrame (afterFrame (afterFrame (afterFrame t))))
private def f6 (t : Bits) : Bits := afterFrame (afterFrame (afterFrame (afterFrame (afterFrame t))))

private def leW (a b : Bits) : Bool := decide (a.length ≤ b.length)

-- The node at offset `r` of row `i` points to the node at offset `s` of row `j`.
private def arcW (t : Bits) : Bool :=
  leW (f3 t) (unary 0) && leW (f4 t) (f2 t) && leW (f2 t) (f4 t) && leW (unary 2) (f1 t) &&
    leW (f1 t) (unary 4) && leW (f4 t ++ unary 1) (f5 t) ||
  leW (unary 1) (f3 t) && leW (f3 t) (unary 1) && leW (f4 t) (f2 t) && leW (f2 t) (f4 t) &&
    leW (unary 5) (f1 t) && leW (f1 t) (unary 7) && leW (f4 t ++ unary 1) (f5 t) ||
  leW (unary 2) (f3 t) && leW (f3 t) (unary 7) && leW (f4 t) (f2 t) && leW (f2 t) (f4 t) &&
    leW (f3 t ++ unary 6) (f1 t) && leW (f1 t) (f3 t ++ unary 6) &&
    leW (f4 t ++ unary 1) (f5 t) ||
  leW (unary 8) (f3 t) && leW (f3 t) (unary 10) && leW (f4 t ++ unary 1) (f2 t) &&
    leW (f2 t) (f4 t ++ unary 1) && leW (f1 t) (unary 0) && leW (f4 t ++ unary 1) (f5 t) ||
  leW (unary 11) (f3 t) && leW (f3 t) (unary 13) && leW (f4 t ++ unary 1) (f2 t) &&
    leW (f2 t) (f4 t ++ unary 1) && leW (unary 1) (f1 t) && leW (f1 t) (unary 1) &&
    leW (f4 t ++ unary 1) (f5 t) ||
  leW (unary 2) (f3 t) && leW (f3 t) (unary 4) && leW (f4 t) (f2 t) && leW (f2 t) (f4 t) &&
    leW (unary 5) (f1 t) && leW (f1 t) (unary 7) &&
    (leW (f1 t) (f3 t ++ unary 2) || leW (f3 t ++ unary 4) (f1 t)) &&
    leW (f4 t ++ unary 1) (f5 t) ||
  leW (unary 8) (f3 t) && leW (f3 t) (unary 10) && leW (f4 t) (f2 t) && leW (f2 t) (f4 t) &&
    leW (unary 11) (f1 t) && leW (f1 t) (unary 13) &&
    (leW (f1 t) (f3 t ++ unary 2) || leW (f3 t ++ unary 4) (f1 t)) &&
    leW (f4 t ++ unary 1) (f5 t) ||
  leW (unary 2) (f3 t) && leW (f3 t) (unary 4) && leW (f3 t) (f1 t) && leW (f1 t) (f3 t) &&
    leW (f4 t ++ unary 1) (f2 t) && anyF sameEdge (delimit (f4 t) ++ f2 t) (f6 t) ||
  leW (unary 11) (f3 t) && leW (f3 t) (unary 13) && leW (f1 t ++ unary 9) (f3 t) &&
    leW (f3 t) (f1 t ++ unary 9) && leW (f4 t ++ unary 1) (f2 t) &&
    anyF sameEdge (delimit (f4 t) ++ f2 t) (f6 t)

private def ArcP (n : ℕ) (es : List (ℕ × ℕ)) (i r j s : ℕ) : Prop :=
  (r ≤ 0 ∧ i ≤ j ∧ j ≤ i ∧ 2 ≤ s ∧ s ≤ 4 ∧ i + 1 ≤ n) ∨
  (1 ≤ r ∧ r ≤ 1 ∧ i ≤ j ∧ j ≤ i ∧ 5 ≤ s ∧ s ≤ 7 ∧ i + 1 ≤ n) ∨
  (2 ≤ r ∧ r ≤ 7 ∧ i ≤ j ∧ j ≤ i ∧ r + 6 ≤ s ∧ s ≤ r + 6 ∧ i + 1 ≤ n) ∨
  (8 ≤ r ∧ r ≤ 10 ∧ i + 1 ≤ j ∧ j ≤ i + 1 ∧ s ≤ 0 ∧ i + 1 ≤ n) ∨
  (11 ≤ r ∧ r ≤ 13 ∧ i + 1 ≤ j ∧ j ≤ i + 1 ∧ 1 ≤ s ∧ s ≤ 1 ∧ i + 1 ≤ n) ∨
  (2 ≤ r ∧ r ≤ 4 ∧ i ≤ j ∧ j ≤ i ∧ 5 ≤ s ∧ s ≤ 7 ∧ (s ≤ r + 2 ∨ r + 4 ≤ s) ∧ i + 1 ≤ n) ∨
  (8 ≤ r ∧ r ≤ 10 ∧ i ≤ j ∧ j ≤ i ∧ 11 ≤ s ∧ s ≤ 13 ∧ (s ≤ r + 2 ∨ r + 4 ≤ s) ∧ i + 1 ≤ n) ∨
  (2 ≤ r ∧ r ≤ 4 ∧ r ≤ s ∧ s ≤ r ∧ i + 1 ≤ j ∧ adj es i j = true) ∨
  (11 ≤ r ∧ r ≤ 13 ∧ s + 9 ≤ r ∧ r ≤ s + 9 ∧ i + 1 ≤ j ∧ adj es i j = true)

private def ctxW (n : ℕ) (es : List (ℕ × ℕ)) (i r j s : ℕ) : Bits :=
  delimit (unary s) ++ (delimit (unary j) ++ (delimit (unary r) ++ (delimit (unary i) ++
    (delimit (unary n) ++ rawEdges es))))

private theorem arcW_ctx (n : ℕ) (es : List (ℕ × ℕ)) (i r j s : ℕ) :
    arcW (ctxW n es i r j s) = true ↔ ArcP n es i r j s := by
  have h := hasEdge i j es
  unfold rawPair at h
  simp only [arcW, ArcP, ctxW, f1, f2, f3, f4, f5, f6, firstFrame_delimit, afterFrame_delimit,
    leW, h, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.length_append,
    length_unary, and_assoc, or_assoc]

private def cell (n : ℕ) (es : List (ℕ × ℕ)) (i r j s : ℕ) : List (ℕ × ℕ) :=
  if arcW (ctxW n es i r j s) then [(14 * i + r + 2, 14 * j + s + 2)] else []

private def bigEdges (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range (n + 1)).flatMap fun i => (List.range 14).flatMap fun r =>
    (List.range (n + 1)).flatMap fun j => (List.range 14).flatMap fun s => cell n es i r j s

private def ends (n : ℕ) : List (ℕ × ℕ) := [(0, 2), (0, 3), (14 * n + 2, 1), (14 * n + 3, 1)]

private def makeGraph (n : ℕ) (es : List (ℕ × ℕ)) : EvenHoleThroughVertexInstance :=
  (count n, ends n ++ bigEdges n es, 0)

private theorem mem_cell {n : ℕ} {es : List (ℕ × ℕ)} {i r j s : ℕ} {e : ℕ × ℕ}
    (h : e ∈ cell n es i r j s) : e.1 = 14 * i + r + 2 ∧ e.2 = 14 * j + s + 2 := by
  unfold cell at h
  split at h
  · rw [List.mem_singleton] at h
    subst h
    exact ⟨rfl, rfl⟩
  · simp at h

private theorem mem_big {n : ℕ} {es : List (ℕ × ℕ)} {a b : ℕ} :
    (a, b) ∈ bigEdges n es ↔ ∃ i r j s, i < n + 1 ∧ r < 14 ∧ j < n + 1 ∧ s < 14 ∧
      ArcP n es i r j s ∧ a = 14 * i + r + 2 ∧ b = 14 * j + s + 2 := by
  simp only [bigEdges, cell, List.mem_flatMap, List.mem_range, ← arcW_ctx]
  constructor
  · rintro ⟨i, hi, r, hr, j, hj, s, hs, h⟩
    split at h
    · rw [List.mem_singleton, Prod.mk.injEq] at h
      exact ⟨i, r, j, s, hi, hr, hj, hs, by assumption, h.1, h.2⟩
    · simp at h
  · rintro ⟨i, r, j, s, hi, hr, hj, hs, h, rfl, rfl⟩
    exact ⟨i, hi, r, hr, j, hj, s, hs, by simp [h]⟩

private theorem nodup_fm {α β : Type} {l : List α} {f : α → List β} (hl : l.Nodup)
    (hf : ∀ i ∈ l, (f i).Nodup) (hk : ∀ i ∈ l, ∀ j ∈ l, ∀ e ∈ f i, e ∈ f j → i = j) :
    (l.flatMap f).Nodup :=
  List.nodup_flatMap.2 ⟨hf, List.Pairwise.imp_of_mem
    (fun hi hj hne => List.disjoint_left.2 fun _ he he' => hne (hk _ hi _ hj _ he he')) hl⟩

private theorem nodup_big (n : ℕ) (es : List (ℕ × ℕ)) : (bigEdges n es).Nodup := by
  refine nodup_fm List.nodup_range (fun i _ => nodup_fm List.nodup_range (fun r _ =>
    nodup_fm List.nodup_range (fun j _ => nodup_fm List.nodup_range (fun s _ => ?_) ?_) ?_) ?_) ?_
  · unfold cell
    split
    · exact List.nodup_singleton _
    · exact List.nodup_nil
  · rintro s hs s' hs' e h h'
    have := mem_cell h
    have := mem_cell h'
    have := List.mem_range.1 hs
    have := List.mem_range.1 hs'
    omega
  · rintro j - j' - e h h'
    simp only [List.mem_flatMap, List.mem_range] at h h'
    obtain ⟨s, hs, h⟩ := h
    obtain ⟨s', hs', h'⟩ := h'
    have := mem_cell h
    have := mem_cell h'
    omega
  · rintro r - r' - e h h'
    simp only [List.mem_flatMap, List.mem_range] at h h'
    obtain ⟨j, -, s, hs, h⟩ := h
    obtain ⟨j', -, s', hs', h'⟩ := h'
    have := mem_cell h
    have := mem_cell h'
    omega
  · rintro i - i' - e h h'
    simp only [List.mem_flatMap, List.mem_range] at h h'
    obtain ⟨r, hr, j, -, s, -, h⟩ := h
    obtain ⟨r', hr', j', -, s', -, h'⟩ := h'
    have := mem_cell h
    have := mem_cell h'
    omega

private theorem mem_edges (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (a b : ℕ) : (a, b) ∈ (makeGraph n es).2.1 ↔ Arc n es a b := by
  change (a, b) ∈ ends n ++ bigEdges n es ↔ _
  rw [List.mem_append, mem_big]
  constructor
  · rintro (h | ⟨i, r, j, s, hi, hr, hj, hs, h, rfl, rfl⟩)
    · simp only [ends, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨start, L 0, .sl, rfl, rfl⟩
      · exact ⟨start, R 0, .sr, rfl, rfl⟩
      · exact ⟨L n, finish, .lf, rfl, rfl⟩
      · exact ⟨R n, finish, .rf, rfl, rfl⟩
    · rcases h with h | h | h | h | h | h | h | h | h
      · refine ⟨L i, A i ⟨s - 2, by omega⟩, .la (by omega), ?_, ?_⟩ <;>
          simp only [label] <;> omega
      · refine ⟨R i, B i ⟨s - 5, by omega⟩, .rb (by omega), ?_, ?_⟩ <;>
          simp only [label] <;> omega
      · by_cases hr : r ≤ 4
        · refine ⟨A i ⟨r - 2, by omega⟩, C i ⟨r - 2, by omega⟩, .ac (by omega), ?_, ?_⟩ <;>
            simp only [label] <;> omega
        · refine ⟨B i ⟨r - 5, by omega⟩, D i ⟨r - 5, by omega⟩, .bd (by omega), ?_, ?_⟩ <;>
            simp only [label] <;> omega
      · refine ⟨C i ⟨r - 8, by omega⟩, L (i + 1), .cl (by omega), ?_, ?_⟩ <;>
          simp only [label] <;> omega
      · refine ⟨D i ⟨r - 11, by omega⟩, R (i + 1), .dr (by omega), ?_, ?_⟩ <;>
          simp only [label] <;> omega
      · refine ⟨A i ⟨r - 2, by omega⟩, B i ⟨s - 5, by omega⟩,
          .ab (by omega) (fun e => ?_), ?_, ?_⟩
        · have := congrArg Fin.val e
          simp only at this
          omega
        all_goals simp only [label]; omega
      · refine ⟨C i ⟨r - 8, by omega⟩, D i ⟨s - 11, by omega⟩,
          .cd (by omega) (fun e => ?_), ?_, ?_⟩
        · have := congrArg Fin.val e
          simp only at this
          omega
        all_goals simp only [label]; omega
      · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
        refine ⟨A i ⟨r - 2, by omega⟩, A j ⟨r - 2, by omega⟩,
          .aa ⟨by omega, of_decide_eq_true h₆⟩, ?_, ?_⟩ <;>
          simp only [label] <;> omega
      · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
        refine ⟨D i ⟨r - 11, by omega⟩, A j ⟨r - 11, by omega⟩,
          .da ⟨by omega, of_decide_eq_true h₆⟩, ?_, ?_⟩ <;>
          simp only [label] <;> omega
  · rintro ⟨u, v, e, rfl, rfl⟩
    have conflict {i j} (h : Conflict es i j) : i + 1 ≤ j ∧ j < n ∧ adj es i j = true := by
      refine ⟨h.1, ?_, decide_eq_true h.2⟩
      rcases h.2 with h | h
      · exact (hb _ h).2.1
      · exact (hb _ h).1
    cases e
    case sl => exact .inl (by simp [ends, label])
    case sr => exact .inl (by simp [ends, label])
    case lf => exact .inl (by simp [ends, label])
    case rf => exact .inl (by simp [ends, label])
    case la i x hi =>
      have := x.isLt
      exact .inr ⟨i, 0, i, x.val + 2, by omega, by omega, by omega, by omega,
        .inl (by omega),
        by simp only [label], by simp only [label]; omega⟩
    case rb i x hi =>
      have := x.isLt
      exact .inr ⟨i, 1, i, x.val + 5, by omega, by omega, by omega, by omega,
        .inr (.inl (by omega)),
        by simp only [label], by simp only [label]; omega⟩
    case ac i x hi =>
      have := x.isLt
      exact .inr ⟨i, x.val + 2, i, x.val + 8, by omega, by omega, by omega, by omega,
        .inr (.inr (.inl (by omega))),
        by simp only [label]; omega,
        by simp only [label]; omega⟩
    case bd i x hi =>
      have := x.isLt
      exact .inr ⟨i, x.val + 5, i, x.val + 11, by omega, by omega, by omega, by omega,
        .inr (.inr (.inl (by omega))),
        by simp only [label]; omega,
        by simp only [label]; omega⟩
    case cl i x hi =>
      have := x.isLt
      exact .inr ⟨i, x.val + 8, i + 1, 0, by omega, by omega, by omega, by omega,
        .inr (.inr (.inr (.inl (by omega)))),
        by simp only [label]; omega,
        by simp only [label]⟩
    case dr i x hi =>
      have := x.isLt
      exact .inr ⟨i, x.val + 11, i + 1, 1, by omega, by omega, by omega, by omega,
        .inr (.inr (.inr (.inr (.inl (by omega))))),
        by simp only [label]; omega,
        by simp only [label]⟩
    case ab i x y hi hne =>
      have := x.isLt
      have := y.isLt
      have hv : x.val ≠ y.val := fun h => hne (Fin.ext h)
      exact .inr ⟨i, x.val + 2, i, y.val + 5, by omega, by omega, by omega, by omega,
        .inr (.inr (.inr (.inr (.inr (.inl (by omega)))))),
        by simp only [label]; omega,
        by simp only [label]; omega⟩
    case cd i x y hi hne =>
      have := x.isLt
      have := y.isLt
      have hv : x.val ≠ y.val := fun h => hne (Fin.ext h)
      exact .inr ⟨i, x.val + 8, i, y.val + 11, by omega, by omega, by omega, by omega,
        .inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega))))))),
        by simp only [label]; omega,
        by simp only [label]; omega⟩
    case aa i j x h =>
      have := x.isLt
      obtain ⟨h₁, h₂, h₃⟩ := conflict h
      exact .inr ⟨i, x.val + 2, j, x.val + 2, by omega, by omega, by omega, by omega,
        .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, by omega,
          by omega, h₁, h₃⟩))))))),
        by simp only [label]; omega,
        by simp only [label]; omega⟩
    case da i j x h =>
      have := x.isLt
      obtain ⟨h₁, h₂, h₃⟩ := conflict h
      exact .inr ⟨i, x.val + 11, j, x.val + 2, by omega, by omega, by omega, by omega,
        .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨by omega, by omega, by omega,
          by omega, h₁, h₃⟩))))))),
        by simp only [label]; omega,
        by simp only [label]; omega⟩

private theorem valid_graph (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    WellFormed (makeGraph n es) := by
  refine ⟨⟨?_, ?_⟩, show 0 < 14 * n + 16 by omega⟩
  · change (ends n ++ bigEdges n es).Nodup
    refine List.nodup_append.2 ⟨?_, nodup_big n es, ?_⟩
    · simp [ends]
    · rintro ⟨x, y⟩ h ⟨x', y'⟩ h' heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      obtain ⟨i, r, j, s, -, -, -, -, -, rfl, rfl⟩ := mem_big.1 h'
      simp only [ends, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      omega
  · rintro ⟨a, b⟩ he
    obtain ⟨ha, hb', ne, rev⟩ := arc_bound hb ((mem_edges hb a b).1 he)
    exact ⟨ha, hb', ne, fun h => rev ((mem_edges hb b a).1 h)⟩

private lemma adj_labels (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    {u v : Node} {a b : Fin (makeGraph n es).1}
    (ha : a.val = label u) (hb' : b.val = label v) :
    (Graph (makeGraph n es)).Adj a b ↔ Adj n es u v := by
  rw [Graph, edgeGraph, SimpleGraph.fromRel_adj]
  simp only [mem_edges hb, ha, hb']
  constructor
  · rintro ⟨_, (⟨i, j, h, h₁, h₂⟩ | ⟨i, j, h, h₁, h₂⟩)⟩ <;>
      obtain rfl := label_injective h₁ <;> obtain rfl := label_injective h₂
    · exact .inl h
    · exact .inr h
  · rintro (h | h)
    · exact ⟨fun eq => (step_bound hb h).2.2 (ha.symm.trans ((congrArg Fin.val eq).trans hb')),
        .inl ⟨u, v, h, rfl, rfl⟩⟩
    · exact ⟨fun eq => (step_bound hb h).2.2
        (hb'.symm.trans ((congrArg Fin.val eq.symm).trans ha)), .inr ⟨v, u, h, rfl, rfl⟩⟩

private lemma goodGraph (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    EvenHoleThroughVertexFeasible (makeGraph n es) ↔ (edgeGraph n es).Colorable 3 := by
  constructor
  · rintro ⟨k, hk, he, f, x, hx⟩
    have existsLabel (i : Fin k) : ∃ v, label v = (f i).val := by
      obtain ⟨j, _, _, hj, _⟩ := twoNeighbors hk i
      have h : (Graph (makeGraph n es)).Adj (f i) (f j) := f.map_rel_iff.2 hj
      have h' := h.2
      simp only [Graph] at h'
      rcases h' with h | h
      · obtain ⟨u, _, _, hu, _⟩ := (mem_edges hb _ _).1 h
        exact ⟨u, hu⟩
      · obtain ⟨_, v, _, _, hv⟩ := (mem_edges hb _ _).1 h
        exact ⟨v, hv⟩
    choose g hg using existsLabel
    refine coloringOfWalk hk he hb g ?_ x (label_injective ((hg x).trans hx)) ?_
    · intro i j hij
      apply f.injective
      exact Fin.ext (by rw [← hg i, ← hg j, hij])
    · intro i j
      exact (adj_labels hb (hg i).symm (hg j).symm).symm.trans f.map_rel_iff
  · intro hc
    obtain ⟨c, h⟩ := (colorable_iff_exists_colProper hb).1 hc
    obtain ⟨g, inj, root, adj⟩ := walkOfColoring h n
    have bound (i : Fin (6 * n + 4)) : label (g i) < count n := by
      obtain ⟨j, _, _, hj, _⟩ := twoNeighbors (by omega) i
      rcases (adj i j).2 hj with e | e
      · exact (step_bound hb e).1
      · exact (step_bound hb e).2.1
    let f : Fin (6 * n + 4) → Fin (makeGraph n es).1 := fun i => ⟨label (g i), bound i⟩
    have inj' : Function.Injective f := by
      intro i j hij
      exact inj (label_injective (congrArg Fin.val hij))
    let emb : SimpleGraph.cycleGraph (6 * n + 4) ↪g Graph (makeGraph n es) :=
      { toFun := f
        inj' := inj'
        map_rel_iff' := by
          intro i j
          exact (adj_labels hb (a := f i) (b := f j) (u := g i) (v := g j) rfl rfl).trans
            (adj i j) }
    refine ⟨6 * n + 4, by omega, ⟨3 * n + 2, by omega⟩, emb, 0, ?_⟩
    exact congrArg label root

private lemma translateCorrect (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = evenHoleThroughVertexDec (bitEncode (makeGraph n es)) := by
  have h : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true]
  simp only [and_iff_right h, evenHoleThroughVertexDec, bitDecode_bitEncode,
    decide_eq_true_eq, valid_graph hb, goodGraph hb, true_and]

/-! ### Emitting the target instance -/

private theorem polyLeW {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun t => leW (a t) (b t) :=
  (polyPair hb ha).comp polyLengthLe

private theorem polyAnd {f g : Bits → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun t => f t && g t :=
  IsPolyTime.combine (· && ·) hf hg

private theorem polyOr {f g : Bits → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun t => f t || g t :=
  IsPolyTime.combine (· || ·) hf hg

private theorem polyLoop {f m : Bits → Bits} (hf : IsPolyTime f) (hm : IsPolyTime m) :
    IsPolyTime (fun s => collect f (m s).length s) := by
  simpa only [comp_def, firstFrame_delimit, afterFrame_delimit] using
    (polyPack hm polyId).comp (polyCollect hf)

-- A word of length `14 * |a| + |b|`.
private def code (a b : Bits) : Bits := mulS (delimit a ++ (delimit (unary 14) ++ [])) ++ b

private theorem length_code (a b : Bits) : (code a b).length = 14 * a.length + b.length := by
  rw [code, List.length_append, mulS_length]

private theorem polyCode {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun t => code (a t) (b t) :=
  polyAppend ((polyPack ha (polyPack (polyConst _) (polyConst []))).comp polyMulS) hb

-- Emit the arc between offset `r` of row `i` and offset `s` of row `j`, when there is one.
private def emit (t : Bits) : Bits :=
  if arcW t then
    delimit (delimit (bitEncode (code (f4 t) (f3 t) ++ unary 2).length) ++
      bitEncode (code (f2 t) (f1 t) ++ unary 2).length) ++ []
  else []

private def loopS (t : Bits) : Bits := collect emit (unary 14).length t

private def loopJ (t : Bits) : Bits := collect loopS (f3 t ++ unary 1).length t

private def loopR (t : Bits) : Bits := collect loopJ (unary 14).length t

private def loopI (t : Bits) : Bits := collect loopR (f1 t ++ unary 1).length t

private def endsW (t : Bits) : Bits :=
  delimit (delimit (bitEncode 0) ++ bitEncode 2) ++
    (delimit (delimit (bitEncode 0) ++ bitEncode 3) ++
    (delimit (delimit (bitEncode (code (f1 t) (unary 2)).length) ++ bitEncode 1) ++
    (delimit (delimit (bitEncode (code (f1 t) (unary 3)).length) ++ bitEncode 1) ++ [])))

private def convertGraph (t : Bits) : Bits :=
  delimit (bitEncode (code (f1 t) (unary 16)).length) ++
    (delimit (endsW t ++ loopI t) ++ bitEncode 0)

private theorem emit_eq (n : ℕ) (es : List (ℕ × ℕ)) (i r j s : ℕ) :
    emit (ctxW n es i r j s) = bitEncode (cell n es i r j s) := by
  unfold emit cell
  by_cases h : arcW (ctxW n es i r j s) = true
  · simp only [h, ↓reduceIte]
    simp only [ctxW, f1, f2, f3, f4, firstFrame_delimit, afterFrame_delimit, length_code,
      List.length_append, length_unary]
    rfl
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    rfl

private theorem convert_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    convertGraph (delimit (unary n) ++ rawEdges es) = bitEncode (makeGraph n es) := by
  have hI : loopI (delimit (unary n) ++ rawEdges es) = bitEncode (bigEdges n es) := by
    rw [loopI, f1, firstFrame_delimit, List.length_append, length_unary, length_unary]
    refine collect_flat _ _ _ _ fun i => ?_
    rw [loopR, length_unary]
    refine collect_flat _ _ _ _ fun r => ?_
    rw [loopJ, f3, afterFrame_delimit, afterFrame_delimit, firstFrame_delimit,
      List.length_append, length_unary, length_unary]
    refine collect_flat _ _ _ _ fun j => ?_
    rw [loopS, length_unary]
    refine collect_flat _ _ _ _ fun s => ?_
    exact emit_eq n es i r j s
  have hE : endsW (delimit (unary n) ++ rawEdges es) = bitEncode (ends n) := by
    simp only [endsW, f1, firstFrame_delimit, length_code, length_unary]
    rfl
  simp only [convertGraph, hI, hE, f1, firstFrame_delimit, length_code, length_unary]
  rw [← encode_append]
  rfl

private theorem poly1 : IsPolyTime f1 := polyFirstFrame

private theorem poly2 : IsPolyTime f2 := polyAfterFrame.comp polyFirstFrame

private theorem poly3 : IsPolyTime f3 := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame

private theorem poly4 : IsPolyTime f4 :=
  ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame

private theorem poly5 : IsPolyTime f5 :=
  (((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp
    polyFirstFrame

private theorem poly6 : IsPolyTime f6 :=
  (((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp
    polyAfterFrame

private theorem polyAdj : IsPolyTime fun t => anyF sameEdge (delimit (f4 t) ++ f2 t) (f6 t) :=
  polyAnyF polySameEdge (polyPack poly4 poly2) poly6

private theorem polyArcW : IsPolyTime arcW := by
  unfold arcW
  repeat' first
    | with_reducible exact polyAdj
    | with_reducible exact poly1
    | with_reducible exact poly2
    | with_reducible exact poly3
    | with_reducible exact poly4
    | with_reducible exact poly5
    | with_reducible exact polyConst _
    | with_reducible refine polyOr ?_ ?_
    | with_reducible refine polyAnd ?_ ?_
    | with_reducible refine polyLeW ?_ ?_
    | with_reducible refine polyAppend ?_ ?_

-- The two endpoints of an emitted arc.
private theorem polyFrom : IsPolyTime fun t => bitEncode (code (f4 t) (f3 t) ++ unary 2).length :=
  (polyAppend (polyCode poly4 poly3) (polyConst _)).comp polyNumber

private theorem polyTo : IsPolyTime fun t => bitEncode (code (f2 t) (f1 t) ++ unary 2).length :=
  (polyAppend (polyCode poly2 poly1) (polyConst _)).comp polyNumber

private theorem polyArcOut : IsPolyTime fun t => delimit (delimit (bitEncode (code (f4 t) (f3 t) ++
    unary 2).length) ++ bitEncode (code (f2 t) (f1 t) ++ unary 2).length) ++ [] :=
  polyPack (polyPack polyFrom polyTo) (polyConst [])

private theorem polyEmit : IsPolyTime emit :=
  polyIte polyArcW polyArcOut (polyConst [])

private theorem polyLoopI : IsPolyTime loopI := by
  have hS : IsPolyTime loopS := polyLoop polyEmit (polyConst _)
  have hJ : IsPolyTime loopJ := polyLoop hS (polyAppend poly3 (polyConst _))
  have hR : IsPolyTime loopR := polyLoop hJ (polyConst _)
  exact polyLoop hR (polyAppend poly1 (polyConst _))

private theorem polyNum (c : Bits) : IsPolyTime fun t => bitEncode (code (f1 t) c).length :=
  (polyCode poly1 (polyConst c)).comp polyNumber

private theorem polyEnds : IsPolyTime endsW :=
  polyPack (polyConst _) (polyPack (polyConst _) (polyPack (polyPack (polyNum _) (polyConst _))
    (polyPack (polyPack (polyNum _) (polyConst _)) (polyConst []))))

private theorem polyConvert : IsPolyTime convertGraph :=
  polyPack (polyNum _) (polyPack (polyAppend polyEnds polyLoopI) (polyConst _))

/-! ### The reduction -/

private def reduce (x : Bits) : Bits := convertGraph (readGraph none (reduceCol x))

private theorem polyReduce : IsPolyTime reduce := by
  have h := isPolyTime_reduceCol.comp ((polyScan readBit (fun _ => []) none).comp polyConvert)
  exact h

private theorem reduce_encodeE (x : Bits) (n : ℕ) (es : List (ℕ × ℕ))
    (h : reduceCol x = encodeE n es) : reduce x = bitEncode (makeGraph n es) := by
  rw [reduce, h, read_encodeE, convert_eq]

private theorem reduce_correct (x : Bits) :
    Cslib.CookLevin.satDec x = evenHoleThroughVertexDec (reduce x) := by
  rw [satDec_eq_col3Dec_reduceCol]
  cases hd : Cslib.CookLevin.decodeCNF x with
  | some φ =>
    have hx : reduceCol x = encodeE (colSt φ).next (colSt φ).em.reverse := by
      simp only [reduceCol, hd, toCol]
    rw [reduce_encodeE x _ _ hx, hx]
    exact translateCorrect fun e he => (colGood_colSt φ).em_lt e (List.mem_reverse.mp he)
  | none =>
    have hx : reduceCol x = encodeE 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] := by
      simp only [reduceCol, hd, noCol]
    rw [reduce_encodeE x _ _ hx, hx]
    exact translateCorrect (by decide)

end Helpers

/-- **SAT reduces to EVEN HOLE THROUGH A GIVEN VERTEX.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Bienstock (1991, 1992); Cheong and Lu (2022). -/
public theorem satDec_polyManyOneRed_evenHoleThroughVertex :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec evenHoleThroughVertexDec
    := ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.EvenHoleThroughVertex
