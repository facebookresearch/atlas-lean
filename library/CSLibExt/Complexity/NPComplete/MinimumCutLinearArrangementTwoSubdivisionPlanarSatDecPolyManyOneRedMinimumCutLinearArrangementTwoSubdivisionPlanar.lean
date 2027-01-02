/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoSubdivisionDefs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementMemNP
import CSLibExt.Complexity.NPComplete.KemenyScoreHardness
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import Mathlib.Tactic.IntervalCases

/-!
# SAT reduces to MINIMUM CUT LINEAR ARRANGEMENT (CUTWIDTH) for planar 2-subdivision graphs

In the namespace
`MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementTwoSubdivisionPlanar`, this
module holds the decision problem `minimumCutLinearArrangementTwoSubdivisionPlanarDec`, with its
well-formedness predicate `WellFormed`, and proves that SAT reduces to it.

The reduction starts from the reduction of SAT to 3-COLOR (`Cslib.Complexity.Karp.reduceCol`),
whose graphs have at least three vertices and no loops, and follows the construction of Monien and
Sudborough through a weighted tree; the proofs are derived here.

* **A 0-1 system.** A graph with `n` vertices and `m` edges is 3-colorable exactly when an exact
  cover system has a solution: one column for each vertex and color, one slack column for each edge
  and color, a row for each vertex and for each edge and color, and `n + m` further columns forced
  into the cover. Two balancing columns, two equal pivot columns and a shift of row `i` by
  `22 * (R - i)`, for `R` rows, turn it into weights `a i j` and targets `b i` such that
  every row sums to `2 * b i`, the pivot columns are the largest entries of each row, every entry
  of a row is at least every entry of a later row, and the graph is 3-colorable exactly when some
  set of columns sums to `b i` in every row `i`.
* **A weighted spider.** A center is joined to one chain for each column `j`: its edges have the
  weights `a 0 j`, and then `a i j` and `b 0 - b i + a i 0` for each later row `i`. In a layout
  with all cuts at most `b 0`, the two cuts beside the center use up the bound, so each chain lies
  on one side of the center; on each side, the cut beside the chain vertex where the edge of
  weight `b 0 - b i + a i 0` begins, nearest to the center, bounds the sum of row `i` over the
  chains of that side by `b i`. Conversely, the chains of a set of columns with sums `b i` and of
  the other columns are laid out on the two sides, level by level, from sort keys.
* **The graph.** Each edge of weight `w` uses `w` midpoint slots out of a uniform budget `wB` (the
  unused slots remain isolated padding vertices), and that padded simple graph is 2-subdivided
  (`twoSubdivisionEdges`). Cuts of a layout of the 2-subdivision bound the weighted cuts of the
  spider, and a layout of the spider extends to the subdivision vertices with the same cuts. Every
  edge of the 2-subdivision rises by one level in a straight-line drawing with consistent endpoint
  order on each level pair (`hE_nc`, `planar_final`), which is therefore crossing-free.

The map from graphs to instances is polynomial-time by
`Cslib.Complexity.PolynomialEncoding.PolyRaw`; the graph is read from its unary encoding by
`MetaMathlibExt.Complexity.NPComplete.KemenyScore.parseGraph`.

## Main results

* `satDec_polyManyOneRed_minimumCutLinearArrangementTwoSubdivisionPlanar`: SAT has a
  polynomial-time many-one reduction to `minimumCutLinearArrangementTwoSubdivisionPlanarDec`.

Source:
B. Monien and I. H. Sudborough, "Min cut is NP-complete for edge weighted trees", Theoretical
Computer Science 58(1-3) (1988), 209-229, doi:10.1016/0304-3975(88)90028-X (Min Cut is
NP-complete for planar graphs with maximum vertex degree 3);
ISGCI, Information System on Graph Classes and their Inclusions, class 2-subdivision ∩ planar
(gc_675, https://www.graphclasses.org/classes/gc_675.html), problem cutwidth decomposition, and
its note on 2-subdivision graphs (reference 1648: homeomorphic graphs have the same cutwidth);
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT44] MINIMUM CUT LINEAR ARRANGEMENT.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementTwoSubdivisionPlanar

open MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangement
  (MinimumCutLinearArrangementInstance MinimumCutLinearArrangementFeasible)

/-- Well-formedness of an instance: the parent's (the edge list describes a simple graph on
`0, ..., n - 1`, and `0 < K`), and the graph is a 2-subdivision and planar. -/
def WellFormed (i : MinimumCutLinearArrangementInstance) : Prop :=
  MinimumCutLinearArrangement.WellFormed i ∧
    IsTwoSubdivision (Cslib.Complexity.Karp.edgeGraph i.1 i.2.1) ∧
      (Cslib.Complexity.Karp.edgeGraph i.1 i.2.1).IsPlanar

open Classical in
/-- MINIMUM CUT LINEAR ARRANGEMENT for planar 2-subdivision graphs as a decision problem over
bitstrings. -/
noncomputable def minimumCutLinearArrangementTwoSubdivisionPlanarDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MinimumCutLinearArrangementInstance) x with
  | some i => decide (WellFormed i ∧ MinimumCutLinearArrangementFeasible i)
  | none => false

open Finset
open Cslib.Complexity.Karp (edgeGraph)
open SimpleGraph (Segment IsPlanar)

/-! ### The 0-1 system of a graph -/

section System

variable (n : ℕ) (es : List (ℕ × ℕ))

-- Columns: two pivots, two balancing columns, `3n` color choices, `3m` slacks and `n + m`
-- forced columns, where `m` is the number of edges.
private def Nc : ℕ := 4 + 4 * (n + es.length)

-- Rows: `n` vertex rows, `3m` edge rows and `n + m` forced rows.
private def Rc : ℕ := 2 * n + 4 * es.length

private def xc (v c : ℕ) : ℕ := 4 + 3 * v + c

private def sc (e c : ℕ) : ℕ := 4 + 3 * n + 3 * e + c

private def dc (d : ℕ) : ℕ := 4 + 3 * n + 3 * es.length + d

-- The columns with a one in row `i` of the exact cover system.
private def supp (i : ℕ) : List ℕ :=
  if i < n then [xc i 0, xc i 1, xc i 2]
  else if i < n + 3 * es.length then
    [xc (es.getD ((i - n) / 3) (0, 0)).1 ((i - n) % 3),
      xc (es.getD ((i - n) / 3) (0, 0)).2 ((i - n) % 3), sc n ((i - n) / 3) ((i - n) % 3)]
  else [dc n es (i - n - 3 * es.length)]

private def kk (i : ℕ) : ℕ := (supp n es i).length

private def base (i j : ℕ) : ℕ :=
  (if j = 0 then 4 * kk n es i + 2 else 0) + (if j = 1 then 4 * kk n es i + 2 else 0) +
    (if j = 2 then 2 * kk n es i else 0) + (if j = 3 then kk n es i + 2 else 0) +
      (supp n es i).count j

private def ac (i j : ℕ) : ℕ := base n es i j + (Rc n es - i) * 22

private def bc (i : ℕ) : ℕ := (6 * kk n es i + 3) + (Nc n es / 2) * (Rc n es - i) * 22

end System

/-! ### The spider and its graph -/

section Spider

variable (N R : ℕ) (a : ℕ → ℕ → ℕ) (b : ℕ → ℕ)

private def cl : ℕ := 2 * R - 1

private def eW (i : ℕ) : ℕ := b 0 - b i + a i 0

private def wt (j s : ℕ) : ℕ :=
  if s = 0 then a 0 j else if s % 2 = 1 then a ((s + 1) / 2) j else eW a b (s / 2)

private def dv (j t : ℕ) : ℕ := 1 + j * cl R + t

private def eu (j s : ℕ) : ℕ := if s = 0 then 0 else dv R j (s - 1)

private def ev (j s : ℕ) : ℕ := dv R j s

private def nS : ℕ := 1 + N * cl R

private def wB : ℕ := b 0 + a 0 0

private def mid (j s k : ℕ) : ℕ := nS N R + (j * cl R + s) * wB a b + k

private def hE (N R : ℕ) (a : ℕ → ℕ → ℕ) (b : ℕ → ℕ) : List (ℕ × ℕ) :=
  (List.range N).flatMap fun j => (List.range (cl R)).flatMap fun s =>
    (List.range (wt a b j s)).flatMap fun k =>
      [(eu R j s, mid N R a b j s k), (mid N R a b j s k, ev R j s)]

private def nH : ℕ := nS N R + N * cl R * wB a b

private def inst : MinimumCutLinearArrangementInstance :=
  (nH N R a b + 2 * (hE N R a b).length, twoSubdivisionEdges (nH N R a b) (hE N R a b), b 0)

private def sub3 (m : ℕ) (p : (ℕ × ℕ) × ℕ) : List (ℕ × ℕ) :=
  [(p.1.1, m + 2 * p.2), (m + 2 * p.2, m + 2 * p.2 + 1), (m + 2 * p.2 + 1, p.1.2)]

private theorem twoSub_eq (m : ℕ) (es : List (ℕ × ℕ)) :
    twoSubdivisionEdges m es = es.zipIdx.flatMap (sub3 m) := rfl

end Spider

/-! ### Cuts of the subdivided spider -/

section Cross

private def Sep (pos : ℕ → ℕ) (J x y : ℕ) : Prop :=
  (pos x ≤ J ∧ J < pos y) ∨ (pos y ≤ J ∧ J < pos x)

private instance (pos : ℕ → ℕ) (J x y : ℕ) : Decidable (Sep pos J x y) := by
  unfold Sep; infer_instance

private def cross (pos : ℕ → ℕ) (es : List (ℕ × ℕ)) (J : ℕ) : ℕ :=
  (es.filter fun e => decide (Sep pos J e.1 e.2)).length

private theorem sep_split {pos : ℕ → ℕ} {J x y z : ℕ} (h : Sep pos J x z) :
    Sep pos J x y ∨ Sep pos J y z := by
  unfold Sep at *
  omega

private theorem cross_twoSub_aux (pos : ℕ → ℕ) (J m : ℕ) (l : List ((ℕ × ℕ) × ℕ)) :
    (l.filter fun p => decide (Sep pos J p.1.1 p.1.2)).length ≤
      ((l.flatMap (sub3 m)).filter fun e => decide (Sep pos J e.1 e.2)).length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨⟨x, y⟩, j⟩ := p
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.filter_cons,
      sub3]
    by_cases h : Sep pos J x y
    · have h3 := sep_split (y := m + 2 * j) h
      have h4 : Sep pos J (m + 2 * j) y → Sep pos J (m + 2 * j) (m + 2 * j + 1) ∨
          Sep pos J (m + 2 * j + 1) y := sep_split
      simp only [h, decide_true, ↓reduceIte, List.length_cons]
      split_ifs <;> simp_all <;> omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

private theorem cross_twoSub (pos : ℕ → ℕ) (J m : ℕ) (es : List (ℕ × ℕ)) :
    (es.filter fun e => decide (Sep pos J e.1 e.2)).length ≤
      cross pos (twoSubdivisionEdges m es) J := by
  have h := cross_twoSub_aux pos J m es.zipIdx
  rw [twoSub_eq]
  have e1 : (es.filter fun e => decide (Sep pos J e.1 e.2)).length =
      (es.zipIdx.filter fun p => decide (Sep pos J p.1.1 p.1.2)).length := by
    conv_lhs => rw [← List.zipIdx_map_fst 0 es]
    rw [List.filter_map, List.length_map]
    rfl
  rw [e1]
  exact h

private theorem unit_cross (pos : ℕ → ℕ) (J u v : ℕ) (μ : ℕ → ℕ) (ks : List ℕ) :
    (if Sep pos J u v then ks.length else 0) ≤
      ((ks.flatMap fun k => [(u, μ k), (μ k, v)]).filter
        fun e => decide (Sep pos J e.1 e.2)).length := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.filter_cons,
      List.length_cons]
    by_cases h : Sep pos J u v
    · simp only [h, ↓reduceIte] at ih ⊢
      have := sep_split (y := μ k) h
      split_ifs <;> simp_all <;> omega
    · simp only [h, ↓reduceIte] at ih ⊢
      omega

end Cross

section Lower

variable (N R : ℕ) (a : ℕ → ℕ → ℕ) (b : ℕ → ℕ)

private def spiderCross (pos : ℕ → ℕ) (J : ℕ) : ℕ :=
  ∑ j ∈ range N, ∑ s ∈ range (cl R),
    if Sep pos J (eu R j s) (ev R j s) then wt a b j s else 0

private theorem spiderCross_le (pos : ℕ → ℕ) (J : ℕ) :
    spiderCross N R a b pos J ≤ cross pos (inst N R a b).2.1 J := by
  refine le_trans ?_ (cross_twoSub pos J _ _)
  unfold spiderCross hE
  rw [List.filter_flatMap, List.length_flatMap, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [List.filter_flatMap, List.length_flatMap, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  refine Finset.sum_le_sum fun s _ => ?_
  have := unit_cross pos J (eu R j s) (ev R j s) (mid N R a b j s) (List.range (wt a b j s))
  simpa using this

end Lower

/-! ### The hypotheses on the weights -/

private structure Hyp (N R : ℕ) (a : ℕ → ℕ → ℕ) (b : ℕ → ℕ) : Prop where
  hN : 2 ≤ N
  hR : 1 ≤ R
  pos : ∀ i < R, ∀ j < N, 1 ≤ a i j
  sum : ∀ i < R, ∑ j ∈ range N, a i j = 2 * b i
  col : ∀ i < R, ∀ j < N, a i j ≤ a i 0
  col1 : ∀ i < R, a i 1 = a i 0
  row : ∀ i i' j j', i < i' → i' < R → j < N → j' < N → a i' j' ≤ a i j

variable {N R : ℕ} {a : ℕ → ℕ → ℕ} {b : ℕ → ℕ}

section Basic

private theorem cl_pos (H : Hyp N R a b) : 1 ≤ cl R := by
  have := H.hR; unfold cl; omega

private theorem cl_eq : cl R = 2 * R - 1 := rfl

private theorem b_le (H : Hyp N R a b) {i : ℕ} (hi : i < R) : b i ≤ b 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact le_rfl
  · have h1 := H.sum i hi
    have h0 := H.sum 0 (by omega)
    have : ∑ j ∈ range N, a i j ≤ ∑ j ∈ range N, a 0 j :=
      Finset.sum_le_sum fun j hj => H.row 0 i j j hi0 hi (mem_range.mp hj) (mem_range.mp hj)
    omega

private theorem b0_pos (H : Hyp N R a b) : 1 ≤ b 0 := by
  have h0 := H.sum 0 H.hR
  have : ∑ j ∈ range N, 1 ≤ ∑ j ∈ range N, a 0 j :=
    Finset.sum_le_sum fun j hj => H.pos 0 H.hR j (mem_range.mp hj)
  simp at this
  have := H.hN
  omega

private theorem wt_zero (j : ℕ) : wt a b j 0 = a 0 j := by simp [wt]

private theorem wt_odd (j i : ℕ) : wt a b j (2 * i + 1) = a (i + 1) j := by
  unfold wt
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  omega

private theorem wt_even (j i : ℕ) (hi : 1 ≤ i) : wt a b j (2 * i) = eW a b i := by
  unfold wt
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1
  omega

private theorem wt_pos (H : Hyp N R a b) {j s : ℕ} (hj : j < N) (hs : s < cl R) :
    1 ≤ wt a b j s := by
  have hcl := cl_eq (R := R)
  rcases Nat.even_or_odd s with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [wt_zero]; exact H.pos 0 H.hR j hj
    · rw [show i + i = 2 * i by ring, wt_even j i hi]
      unfold eW
      have := H.pos i (by omega) 0 (by have := H.hN; omega)
      have := b_le H (i := i) (by omega)
      omega
  · rw [wt_odd]; exact H.pos (i + 1) (by omega) j hj

private theorem wt_ge (H : Hyp N R a b) {r q s : ℕ} (hr : 1 ≤ r) (hrR : r < R) (hq : q < N)
    (hs : s ≤ 2 * r - 1) : a r q ≤ wt a b q s := by
  have hN := H.hN
  rcases Nat.even_or_odd s with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [wt_zero]; exact H.row 0 r q q (by omega) hrR hq hq
    · rw [show i + i = 2 * i by ring, wt_even q i hi]
      unfold eW
      have := H.row i r 0 q (by omega) hrR (by omega) hq
      omega
  · rw [wt_odd]
    rcases Nat.lt_or_ge (i + 1) r with h | h
    · exact H.row (i + 1) r q q h hrR hq hq
    · rw [show i + 1 = r by omega]

private theorem dv_lt {j t : ℕ} (hj : j < N) (ht : t < cl R) :
    dv R j t < nS N R := by
  unfold dv nS
  have : j * cl R + t < N * cl R := by
    calc j * cl R + t < j * cl R + cl R := by omega
      _ = (j + 1) * cl R := by ring
      _ ≤ N * cl R := Nat.mul_le_mul_right _ hj
  omega

private theorem dv_ne_zero (j t : ℕ) : dv R j t ≠ 0 := by unfold dv; omega

private theorem eu_zero (j : ℕ) : eu R j 0 = 0 := by simp [eu]

private theorem eu_succ (j t : ℕ) : eu R j (t + 1) = dv R j t := by simp [eu]

private theorem ev_eq (j s : ℕ) : ev R j s = dv R j s := rfl

private theorem dv_inj (H : Hyp N R a b) {j j' t t' : ℕ} (ht : t < cl R) (ht' : t' < cl R)
    (h : dv R j t = dv R j' t') : j = j' ∧ t = t' := by
  unfold dv at h
  have h1 : j * cl R + t = j' * cl R + t' := by omega
  have hc := cl_pos H
  have e1 : (j * cl R + t) / cl R = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ht]; simp
  have e2 : (j' * cl R + t') / cl R = j' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ht']; simp
  have hj : j = j' := by rw [← e1, ← e2, h1]
  subst hj
  exact ⟨rfl, by omega⟩

private theorem nS_le_n : nS N R ≤ (inst N R a b).1 := by
  unfold inst nH; simp only; omega

end Basic

section Forward

/-- Splitting off the center edges of the spider cut. -/
private def restCross (pos : ℕ → ℕ) (J : ℕ) : ℕ :=
  ∑ j ∈ range N, ∑ s ∈ range (cl R - 1),
    if Sep pos J (eu R j (s + 1)) (ev R j (s + 1)) then wt a b j (s + 1) else 0

private theorem spiderCross_split (H : Hyp N R a b) (pos : ℕ → ℕ) (J : ℕ) :
    spiderCross N R a b pos J =
      (∑ j ∈ range N, if Sep pos J 0 (dv R j 0) then a 0 j else 0) +
        restCross (N := N) (R := R) (a := a) (b := b) pos J := by
  unfold spiderCross restCross
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : cl R = (cl R - 1) + 1 := by have := cl_pos H; omega
  rw [hc, Finset.sum_range_succ', Nat.add_sub_cancel, eu_zero, ev_eq, wt_zero]
  ring

private theorem path_cross (pos : ℕ → ℕ) {J q : ℕ} (h0 : pos 0 ≤ J) :
    ∀ t, J < pos (dv R q t) → ∃ s ≤ t, Sep pos J (eu R q s) (ev R q s) := by
  intro t
  induction t with
  | zero =>
    intro h
    refine ⟨0, le_rfl, ?_⟩
    rw [eu_zero, ev_eq]
    exact Or.inl ⟨h0, h⟩
  | succ t ih =>
    intro h
    by_cases h' : J < pos (dv R q t)
    · obtain ⟨s, hs, hsep⟩ := ih h'
      exact ⟨s, by omega, hsep⟩
    · refine ⟨t + 1, le_rfl, ?_⟩
      rw [eu_succ, ev_eq]
      exact Or.inl ⟨by omega, h⟩

private theorem right_side (H : Hyp N R a b) (pos : ℕ → ℕ)
    (hrange : ∀ v < (inst N R a b).1, pos v < (inst N R a b).1)
    (hinj : ∀ v < (inst N R a b).1, ∀ w < (inst N R a b).1, pos v = pos w → v = w)
    (hcut : ∀ J, J + 1 < (inst N R a b).1 → spiderCross N R a b pos J ≤ b 0) :
    (∑ j ∈ (range N).filter (fun j => pos 0 < pos (dv R j 0)), a 0 j = b 0) ∧
      ∀ r, 1 ≤ r → r < R →
        ∑ j ∈ (range N).filter (fun j => pos 0 < pos (dv R j 0)), a r j ≤ b r := by
  set n := (inst N R a b).1 with hn
  set pc := pos 0 with hpc
  set U := (range N).filter (fun j => pos 0 < pos (dv R j 0)) with hU
  set V := (range N).filter (fun j => pos (dv R j 0) < pos 0) with hV
  have hnS : nS N R ≤ n := nS_le_n
  have hN := H.hN
  have hcl := cl_pos H
  have hn3 : 3 ≤ n := by unfold nS at hnS; nlinarith
  have hb0 := b0_pos H
  have hdvn : ∀ j < N, ∀ t < cl R, dv R j t < n := fun j hj t ht =>
    lt_of_lt_of_le (dv_lt hj ht) hnS
  have hne : ∀ j < N, ∀ t < cl R, pos (dv R j t) ≠ pc := by
    intro j hj t ht h
    exact dv_ne_zero j t (hinj _ (hdvn j hj t ht) 0 (by omega) h)
  -- the two sides of the center
  have hUV : ∑ j ∈ U, a 0 j + ∑ j ∈ V, a 0 j = 2 * b 0 := by
    rw [← H.sum 0 H.hR, hU, hV, ← Finset.sum_union]
    · congr 1
      ext j
      simp only [mem_union, mem_filter, mem_range]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hj
        have := hne j hj 0 hcl
        omega
    · rw [Finset.disjoint_filter]; intro j _ h; omega
  have hcR : ∀ J, (∑ j ∈ range N, if Sep pos J 0 (dv R j 0) then a 0 j else 0) +
      restCross (N := N) (R := R) (a := a) (b := b) pos J = spiderCross N R a b pos J :=
    fun J => (spiderCross_split H pos J).symm
  have hSR : (∑ j ∈ range N, if Sep pos pc 0 (dv R j 0) then a 0 j else 0) = ∑ j ∈ U, a 0 j := by
    rw [hU, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := hne j (mem_range.mp hj) 0 hcl
    by_cases h : pc < pos (dv R j 0)
    · rw [ite_eq_left (show Sep pos pc 0 (dv R j 0) from Or.inl ⟨le_rfl, h⟩), ite_eq_left h]
    · rw [ite_eq_right, ite_eq_right h]
      unfold Sep; omega
  have hSL : 1 ≤ pc → (∑ j ∈ range N, if Sep pos (pc - 1) 0 (dv R j 0) then a 0 j else 0) =
      ∑ j ∈ V, a 0 j := by
    intro hpc1
    rw [hV, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := hne j (mem_range.mp hj) 0 hcl
    by_cases h : pos (dv R j 0) < pc
    · rw [ite_eq_left (show Sep pos (pc - 1) 0 (dv R j 0) from Or.inr ⟨by omega, by omega⟩),
        ite_eq_left h]
    · rw [ite_eq_right, ite_eq_right h]
      unfold Sep; omega
  have hpcn : pc < n := hrange 0 (by omega)
  have hpc1 : 1 ≤ pc := by
    by_contra h0
    have hV0 : V = ∅ := by
      rw [hV]; apply Finset.filter_false_of_mem; intro j _; omega
    have := hcut pc (by omega)
    rw [← hcR, hSR] at this
    rw [hV0, Finset.sum_empty] at hUV
    omega
  have hpc2 : pc + 1 < n := by
    by_contra h0
    have hU0 : U = ∅ := by
      rw [hU]; apply Finset.filter_false_of_mem; intro j hj
      have := hrange _ (hdvn j (mem_range.mp hj) 0 hcl)
      omega
    have := hcut (pc - 1) (by omega)
    rw [← hcR, hSL hpc1] at this
    rw [hU0, Finset.sum_empty] at hUV
    omega
  have hR1 := hcut pc hpc2
  rw [← hcR, hSR] at hR1
  have hL1 := hcut (pc - 1) (by omega)
  rw [← hcR, hSL hpc1] at hL1
  have hrest : restCross (N := N) (R := R) (a := a) (b := b) pos pc = 0 := by omega
  refine ⟨by omega, ?_⟩
  -- every chain of `U` lies to the right of the center
  have hside : ∀ j ∈ U, ∀ t < cl R, pc < pos (dv R j t) := by
    intro j hjU t
    have hj : j < N := mem_range.mp (mem_filter.mp hjU).1
    induction t with
    | zero => intro _; exact (mem_filter.mp hjU).2
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      by_contra h2
      have h3 := hne j hj (t + 1) ht
      have hsep : Sep pos pc (eu R j (t + 1)) (ev R j (t + 1)) := by
        rw [eu_succ, ev_eq]
        unfold Sep; omega
      have hle : wt a b j (t + 1) ≤ restCross (N := N) (R := R) (a := a) (b := b) pos pc := by
        unfold restCross
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hj))
        refine le_trans ?_ (Finset.single_le_sum (f := fun s =>
          if Sep pos pc (eu R j (s + 1)) (ev R j (s + 1)) then wt a b j (s + 1) else 0)
          (fun _ _ => Nat.zero_le _) (mem_range.mpr (show t < cl R - 1 by omega)))
        rw [ite_eq_left hsep]
      have := wt_pos H hj ht
      omega
  intro r hr1 hrR
  rcases Finset.eq_empty_or_nonempty U with hU0 | hUne
  · rw [hU0, Finset.sum_empty]; exact Nat.zero_le _
  obtain ⟨p, hpU, hpmin⟩ := Finset.exists_min_image U (fun j => pos (dv R j (2 * r - 1))) hUne
  have hp : p < N := mem_range.mp (mem_filter.mp hpU).1
  have ht1 : 2 * r - 1 < cl R := by unfold cl; omega
  have ht2 : 2 * r < cl R := by unfold cl; omega
  set x := dv R p (2 * r - 1) with hx
  set y := dv R p (2 * r) with hy
  have hxy : pos x ≠ pos y := by
    intro h
    have := (dv_inj H ht1 ht2 (hinj _ (hdvn p hp _ ht1) _ (hdvn p hp _ ht2) h)).2
    omega
  have hxpc : pc < pos x := hside p hpU _ ht1
  -- the cut beside `x` crossed by the heavy edge of the chain `p`
  obtain ⟨J, hJn, hJc, hJsep, hJother⟩ : ∃ J, J + 1 < n ∧ pc ≤ J ∧ Sep pos J x y ∧
      ∀ q ∈ U, q ≠ p → J < pos (dv R q (2 * r - 1)) := by
    have hother : ∀ q ∈ U, q ≠ p → pos x < pos (dv R q (2 * r - 1)) := by
      intro q hqU hqp
      have hq : q < N := mem_range.mp (mem_filter.mp hqU).1
      have h1 := hpmin q hqU
      have h2 : pos (dv R q (2 * r - 1)) ≠ pos x := by
        intro h
        exact hqp (dv_inj H ht1 ht1 (hinj _ (hdvn q hq _ ht1) _ (hdvn p hp _ ht1) h)).1
      change pos x ≤ pos (dv R q (2 * r - 1)) at h1
      omega
    have hyn := hrange y (hdvn p hp _ ht2)
    rcases Nat.lt_or_gt_of_ne hxy with h | h
    · exact ⟨pos x, by omega, by omega, Or.inl ⟨le_rfl, h⟩, hother⟩
    · refine ⟨pos x - 1, by have := hrange x (hdvn p hp _ ht1); omega, by omega,
        Or.inr ⟨by omega, by omega⟩, fun q hq hqp => ?_⟩
      have := hother q hq hqp
      omega
  have hcutJ := hcut J hJn
  -- lower bound for the cut at `J`
  have hF : ∀ q ∈ U, q ≠ p → a r q ≤ ∑ s ∈ range (cl R),
      if Sep pos J (eu R q s) (ev R q s) then wt a b q s else 0 := by
    intro q hqU hqp
    have hq : q < N := mem_range.mp (mem_filter.mp hqU).1
    obtain ⟨s, hs, hsep⟩ := path_cross pos hJc (2 * r - 1) (hJother q hqU hqp)
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (show s < cl R by omega)))
    rw [ite_eq_left hsep]
    exact wt_ge H hr1 hrR hq hs
  have hFp : eW a b r ≤ ∑ s ∈ range (cl R),
      if Sep pos J (eu R p s) (ev R p s) then wt a b p s else 0 := by
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr ht2))
    have hs : Sep pos J (eu R p (2 * r)) (ev R p (2 * r)) := by
      have e : 2 * r = (2 * r - 1) + 1 := by omega
      rw [e, eu_succ, ev_eq, ← e]
      exact hJsep
    rw [ite_eq_left hs, wt_even p r hr1]
  have hlow : eW a b r + ∑ q ∈ U.erase p, a r q ≤ spiderCross N R a b pos J := by
    unfold spiderCross
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _ : U ⊆ range N))
    rw [← Finset.add_sum_erase U _ hpU]
    exact Nat.add_le_add hFp (Finset.sum_le_sum fun q hq =>
      hF q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq))
  have hsplit := Finset.add_sum_erase U (fun q => a r q) hpU
  have hbr := b_le H hrR
  have hcol := H.col r hrR p hp
  unfold eW at hlow
  change a r p + ∑ q ∈ U.erase p, a r q = ∑ q ∈ U, a r q at hsplit
  omega

end Forward

/-! ### From a layout to a set of columns -/

variable {N R : ℕ} {a : ℕ → ℕ → ℕ} {b : ℕ → ℕ}

private theorem eu_lt {j s : ℕ} (hj : j < N) (hs : s < cl R) :
    eu R j s < (inst N R a b).1 := by
  have h1 : nS N R ≤ (inst N R a b).1 := nS_le_n
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · rw [eu_zero]; unfold nS at h1; omega
  · rw [show s = (s - 1) + 1 by omega, eu_succ]
    exact lt_of_lt_of_le (dv_lt hj (by omega)) h1

private theorem ev_lt {j s : ℕ} (hj : j < N) (hs : s < cl R) :
    ev R j s < (inst N R a b).1 :=
  lt_of_lt_of_le (dv_lt hj hs) nS_le_n

private theorem spiderCross_rev (pos : ℕ → ℕ)
    (hrange : ∀ v < (inst N R a b).1, pos v < (inst N R a b).1) (J : ℕ)
    (hJ : J + 1 < (inst N R a b).1) :
    spiderCross N R a b (fun v => (inst N R a b).1 - 1 - pos v) J =
      spiderCross N R a b pos ((inst N R a b).1 - 2 - J) := by
  unfold spiderCross
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun s hs => ?_
  have h1 := hrange _ (eu_lt (a := a) (b := b) (mem_range.mp hj) (mem_range.mp hs))
  have h2 := hrange _ (ev_lt (a := a) (b := b) (mem_range.mp hj) (mem_range.mp hs))
  have : Sep (fun v => (inst N R a b).1 - 1 - pos v) J (eu R j s) (ev R j s) ↔
      Sep pos ((inst N R a b).1 - 2 - J) (eu R j s) (ev R j s) := by
    generalize (inst N R a b).1 = n at h1 h2 hJ ⊢
    unfold Sep; simp only; omega
  by_cases h : Sep pos ((inst N R a b).1 - 2 - J) (eu R j s) (ev R j s)
  · rw [ite_eq_left h, ite_eq_left (this.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (this.mp h'))]

private theorem forward (H : Hyp N R a b)
    (hf : MinimumCutLinearArrangementFeasible (inst N R a b)) :
    ∃ U ⊆ range N, ∀ i < R, ∑ j ∈ U, a i j = b i := by
  obtain ⟨perm, hperm, hcut⟩ := hf
  set n := (inst N R a b).1 with hn
  set pos : ℕ → ℕ := fun v => perm.idxOf v with hpos
  have hmem : ∀ v < n, v ∈ perm := fun v hv => hperm.symm.subset (List.mem_range.mpr hv)
  have hlen : perm.length = n := by rw [hperm.length_eq, List.length_range]
  have hrange : ∀ v < n, pos v < n := fun v hv => by
    rw [← hlen]; exact List.idxOf_lt_length_iff.mpr (hmem v hv)
  have hinj : ∀ v < n, ∀ w < n, pos v = pos w → v = w := fun v hv w hw h =>
    (List.idxOf_inj (hmem v hv)).mp h
  have hcut' : ∀ J, J + 1 < n → spiderCross N R a b pos J ≤ b 0 := by
    intro J hJ
    refine le_trans (spiderCross_le N R a b pos J) ?_
    refine le_trans (le_of_eq ?_) (hcut J hJ)
    unfold cross
    congr 1
  have hn3 : 3 ≤ n := by
    have := (nS_le_n : nS N R ≤ (inst N R a b).1)
    have := H.hN
    have := cl_pos H
    unfold nS at *; nlinarith
  obtain ⟨hR0, hR⟩ := right_side H pos hrange hinj hcut'
  set pos' : ℕ → ℕ := fun v => n - 1 - pos v with hpos'
  have hrange' : ∀ v < n, pos' v < n := fun v hv => by
    have := hrange v hv; simp only [hpos']; omega
  have hinj' : ∀ v < n, ∀ w < n, pos' v = pos' w → v = w := fun v hv w hw h => by
    have h1 := hrange v hv; have h2 := hrange w hw
    simp only [hpos'] at h
    exact hinj v hv w hw (by omega)
  have hcut'' : ∀ J, J + 1 < n → spiderCross N R a b pos' J ≤ b 0 := by
    intro J hJ
    rw [hpos', spiderCross_rev pos hrange J hJ]
    exact hcut' _ (by omega)
  obtain ⟨hL0, hL⟩ := right_side H pos' hrange' hinj' hcut''
  set U := (range N).filter (fun j => pos 0 < pos (dv R j 0)) with hU
  set V := (range N).filter (fun j => pos' 0 < pos' (dv R j 0)) with hV
  have hcl := cl_pos H
  have hUV : U ∪ V = range N ∧ Disjoint U V := by
    have hpc := hrange 0 (by omega)
    constructor
    · ext j
      simp only [hU, hV, hpos', mem_union, mem_filter, mem_range]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hj
        have hd := hrange _ (lt_of_lt_of_le (dv_lt (R := R) hj hcl) nS_le_n)
        have hne : pos (dv R j 0) ≠ pos 0 := fun h =>
          dv_ne_zero j 0 (hinj _ (lt_of_lt_of_le (dv_lt (R := R) hj hcl) nS_le_n) 0
            (by omega) h)
        omega
    · rw [hU, hV, Finset.disjoint_filter]
      intro j hj h
      simp only [hpos']
      omega
  refine ⟨U, Finset.filter_subset _ _, fun i hi => ?_⟩
  have hsum : ∑ j ∈ U, a i j + ∑ j ∈ V, a i j = 2 * b i := by
    rw [← Finset.sum_union hUV.2, hUV.1, H.sum i hi]
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact hR0
  · have := hR i hi0 hi
    have := hL i hi0 hi
    omega

/-! ### Layouts given by sort keys -/

/-- A layout given by injective sort keys. -/
private theorem keys_feasible (n K : ℕ) (es : List (ℕ × ℕ)) (key : ℕ → ℕ)
    (hinj : ∀ v < n, ∀ w < n, key v = key w → v = w)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hcut : ∀ θ, cross key es θ ≤ K) : MinimumCutLinearArrangementFeasible (n, es, K) := by
  set le : ℕ → ℕ → Bool := fun x y => decide (key x ≤ key y) with hle
  set perm := (List.range n).mergeSort le with hperm
  have hp : perm.Perm (List.range n) := List.mergeSort_perm _ _
  have hsort : perm.Pairwise (fun x y => le x y = true) :=
    List.pairwise_mergeSort (fun x y z hxy hyz => by
      simp only [hle, decide_eq_true_eq] at *; omega)
      (fun x y => by simp only [hle, Bool.or_eq_true, decide_eq_true_eq]; omega) _
  have hnodup : perm.Nodup := hp.nodup_iff.mpr List.nodup_range
  have hlen : perm.length = n := by rw [hp.length_eq, List.length_range]
  have hmem : ∀ v, v ∈ perm ↔ v < n := fun v => by
    rw [hp.mem_iff, List.mem_range]
  refine ⟨perm, hp, fun J hJ => ?_⟩
  have hJl : J < perm.length := by omega
  have horder : ∀ v ∈ perm, (perm.idxOf v ≤ J ↔ key v ≤ key perm[J]) := by
    intro v hv
    have hi : perm.idxOf v < perm.length := List.idxOf_lt_length_iff.mpr hv
    have hget : perm[perm.idxOf v] = v := List.getElem_idxOf hi
    constructor
    · intro h
      rcases Nat.lt_or_eq_of_le h with h | h
      · have := List.Pairwise.rel_getElem_of_lt hi hJl hsort h
        rw [hget] at this
        simpa [hle] using this
      · subst h
        rw [hget]
    · intro h
      by_contra h'
      push Not at h'
      have := List.Pairwise.rel_getElem_of_lt hJl hi hsort h'
      rw [hget] at this
      simp only [hle, decide_eq_true_eq] at this
      have heq : key v = key perm[J] := le_antisymm h this
      have hvn := (hmem v).mp hv
      have hJn := (hmem perm[J]).mp (List.getElem_mem hJl)
      have h3 := hinj v hvn _ hJn heq
      have h4 : perm[perm.idxOf v] = perm[J] := hget.trans h3
      have := (List.Nodup.getElem_inj_iff hnodup).mp h4
      omega
  refine le_trans (le_of_eq ?_) (hcut (key perm[J]))
  unfold cross
  congr 1
  apply List.filter_congr
  intro e he
  obtain ⟨h1, h2⟩ := hes e he
  have o1 := horder e.1 ((hmem _).mpr h1)
  have o2 := horder e.2 ((hmem _).mpr h2)
  simp only [Sep, decide_eq_decide]
  constructor
  · rintro (⟨a1, a2⟩ | ⟨a1, a2⟩)
    · exact Or.inl ⟨o1.mp a1, by
        by_contra c; push Not at c; exact absurd (o2.mpr c) (by omega)⟩
    · exact Or.inr ⟨o2.mp a1, by
        by_contra c; push Not at c; exact absurd (o1.mpr c) (by omega)⟩
  · rintro (⟨a1, a2⟩ | ⟨a1, a2⟩)
    · exact Or.inl ⟨o1.mpr a1, by
        by_contra c; push Not at c; exact absurd (o2.mp c) (by omega)⟩
    · exact Or.inr ⟨o2.mpr a1, by
        by_contra c; push Not at c; exact absurd (o1.mp c) (by omega)⟩

/-- A path whose keys are monotone crosses each threshold at most once. -/
private def Mono4 (key : ℕ → ℕ) (p x y q : ℕ) : Prop :=
  (key p < key x ∧ key x < key y ∧ key y < key q) ∨
    (key q < key y ∧ key y < key x ∧ key x < key p)

private theorem sub3_count (key : ℕ → ℕ) (θ m : ℕ) (e : (ℕ × ℕ) × ℕ)
    (h : Mono4 key e.1.1 (m + 2 * e.2) (m + 2 * e.2 + 1) e.1.2) :
    ((sub3 m e).filter fun e => decide (Sep key θ e.1 e.2)).length =
      if Sep key θ e.1.1 e.1.2 then 1 else 0 := by
  obtain ⟨⟨p, q⟩, x⟩ := e
  simp only [Mono4] at h
  simp only [sub3, List.filter_cons, List.filter_nil, Sep]
  split_ifs <;> simp_all <;> omega

private theorem cross_twoSub_aux_eq (key : ℕ → ℕ) (θ m : ℕ) (l : List ((ℕ × ℕ) × ℕ))
    (h : ∀ e ∈ l, Mono4 key e.1.1 (m + 2 * e.2) (m + 2 * e.2 + 1) e.1.2) :
    ((l.flatMap (sub3 m)).filter fun e => decide (Sep key θ e.1 e.2)).length =
      (l.filter fun p => decide (Sep key θ p.1.1 p.1.2)).length := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append,
      sub3_count key θ m e (h e List.mem_cons_self),
      ih fun e' he' => h e' (List.mem_cons_of_mem _ he'), List.filter_cons]
    by_cases h1 : Sep key θ e.1.1 e.1.2
    · simp only [h1, decide_true, ↓reduceIte, List.length_cons]; omega
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

private theorem cross_twoSub_eq (key : ℕ → ℕ) (θ m : ℕ) (es : List (ℕ × ℕ))
    (h : ∀ x (hx : x < es.length), Mono4 key es[x].1 (m + 2 * x) (m + 2 * x + 1) es[x].2) :
    cross key (twoSubdivisionEdges m es) θ = cross key es θ := by
  unfold cross
  rw [twoSub_eq, cross_twoSub_aux_eq]
  · conv_rhs => rw [← List.zipIdx_map_fst 0 es]
    rw [List.filter_map, List.length_map]
    rfl
  · intro e he
    obtain ⟨hx, hex⟩ := List.mem_zipIdx' (show (e.1, e.2) ∈ es.zipIdx from he)
    have := h e.2 hx
    rw [← hex] at this
    exact this

private theorem unit_cross_eq (key : ℕ → ℕ) (θ u v : ℕ) (μ : ℕ → ℕ) (ks : List ℕ)
    (h : ∀ k ∈ ks, (key u < key (μ k) ∧ key (μ k) < key v) ∨
      (key v < key (μ k) ∧ key (μ k) < key u)) :
    ((ks.flatMap fun k => [(u, μ k), (μ k, v)]).filter
        fun e => decide (Sep key θ e.1 e.2)).length =
      if Sep key θ u v then ks.length else 0 := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append,
      ih fun k' hk' => h k' (List.mem_cons_of_mem _ hk')]
    have hk := h k List.mem_cons_self
    simp only [List.filter_cons, List.filter_nil, Sep, List.length_cons] at *
    split_ifs <;> simp_all <;> omega

section

variable (N R : ℕ) (a : ℕ → ℕ → ℕ) (b : ℕ → ℕ)

private theorem hE_cross_eq (key : ℕ → ℕ) (θ : ℕ)
    (h : ∀ j < N, ∀ s < cl R, ∀ k < wt a b j s,
      (key (eu R j s) < key (mid N R a b j s k) ∧ key (mid N R a b j s k) < key (ev R j s)) ∨
      (key (ev R j s) < key (mid N R a b j s k) ∧ key (mid N R a b j s k) < key (eu R j s))) :
    cross key (hE N R a b) θ = spiderCross N R a b key θ := by
  unfold cross spiderCross hE
  rw [List.filter_flatMap, List.length_flatMap, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [List.filter_flatMap, List.length_flatMap, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [unit_cross_eq key θ (eu R j s) (ev R j s) (mid N R a b j s) _
    (fun k hk => h j (mem_range.mp hj) s (mem_range.mp hs) k (List.mem_range.mp hk)),
    List.length_range]

end

/-! ### The cuts of the chains on one side -/

/-- Offset of the `t`-th chain vertex of the chain of rank `ρ` among `n'` chains on one side. -/
private def Qo (n' ρ t : ℕ) : ℕ := 2 * n' * ((t + 1) / 2) + 2 * ρ + 1 + (t + 1) % 2

/-- Offset of the inner endpoint of the `s`-th edge of the chain of rank `ρ`. -/
private def Qp (n' ρ s : ℕ) : ℕ := if s = 0 then 0 else Qo n' ρ (s - 1)

private theorem Qo_even (n' ρ u : ℕ) : Qo n' ρ (2 * u) = 2 * n' * u + 2 * ρ + 2 := by
  unfold Qo
  rw [show (2 * u + 1) / 2 = u by omega, show (2 * u + 1) % 2 = 1 by omega]

private theorem Qo_odd (n' ρ u : ℕ) : Qo n' ρ (2 * u + 1) = 2 * n' * u + 2 * n' + 2 * ρ + 1 := by
  unfold Qo
  rw [show (2 * u + 1 + 1) / 2 = u + 1 by omega, show (2 * u + 1 + 1) % 2 = 0 by omega]
  ring

private theorem Qo_lt_succ {n' : ℕ} (hn : 1 ≤ n') (ρ t : ℕ) : Qo n' ρ t < Qo n' ρ (t + 1) := by
  rcases Nat.even_or_odd t with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · rw [show u + u = 2 * u by ring, Qo_even, Qo_odd]; omega
  · rw [Qo_odd, show 2 * u + 1 + 1 = 2 * (u + 1) by ring, Qo_even]
    have : 2 * n' * (u + 1) = 2 * n' * u + 2 * n' := by ring
    omega

private theorem Qo_mono {n' : ℕ} (hn : 1 ≤ n') (ρ : ℕ) {t t' : ℕ} (h : t ≤ t') :
    Qo n' ρ t ≤ Qo n' ρ t' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (Qo_lt_succ hn ρ _).le

private theorem Qp_lt_Qo {n' : ℕ} (hn : 1 ≤ n') (ρ s : ℕ) : Qp n' ρ s < Qo n' ρ s := by
  unfold Qp
  split_ifs with h
  · subst h; rw [show (0 : ℕ) = 2 * 0 by rfl, Qo_even]; omega
  · have := Qo_lt_succ hn ρ (s - 1)
    rwa [Nat.sub_add_cancel (by omega)] at this

section Side

variable {N R : ℕ} {a : ℕ → ℕ → ℕ} {b : ℕ → ℕ}

/-- Total weight of the edges of one chain straddling the cut after offset `q`. -/
private def chainCut (n' ρ j q : ℕ) : ℕ :=
  ∑ s ∈ range (cl R), if Qp n' ρ s ≤ q ∧ q < Qo n' ρ s then wt a b j s else 0

private theorem straddle {n' : ℕ} (hn : 1 ≤ n') (ρ j q s₀ : ℕ) (h1 : Qp n' ρ s₀ ≤ q)
    (h2 : q < Qo n' ρ s₀) :
    chainCut (R := R) (a := a) (b := b) n' ρ j q = if s₀ < cl R then wt a b j s₀ else 0 := by
  unfold chainCut
  have hother : ∀ s, s ≠ s₀ → ¬ (Qp n' ρ s ≤ q ∧ q < Qo n' ρ s) := by
    intro s hs ⟨h3, h4⟩
    rcases Nat.lt_or_gt_of_ne hs with h | h
    · -- `s < s₀`: the offset of `s` is already passed
      have : Qo n' ρ s ≤ Qp n' ρ s₀ := by
        unfold Qp; rw [ite_eq_right (by omega)]; exact Qo_mono hn ρ (by omega)
      omega
    · have : Qo n' ρ s₀ ≤ Qp n' ρ s := by
        unfold Qp; rw [ite_eq_right (by omega)]; exact Qo_mono hn ρ (by omega)
      omega
  split_ifs with hs
  · rw [Finset.sum_eq_single s₀]
    · rw [ite_eq_left ⟨h1, h2⟩]
    · intro s _ hne; rw [ite_eq_right (hother s hne)]
    · intro h; exact absurd (mem_range.mpr hs) h
  · refine Finset.sum_eq_zero fun s hsr => ?_
    rw [ite_eq_right (hother s (by have := mem_range.mp hsr; omega))]

/-- Weight of the edge of row `i`, or zero beyond the last row. -/
private def aR (i j : ℕ) : ℕ := if i < R then a i j else 0

private theorem aR_succ_le (H : Hyp N R a b) (i j j' : ℕ) (hj : j < N) (hj' : j' < N) :
    aR (R := R) (a := a) (i + 1) j' ≤ aR (R := R) (a := a) i j := by
  unfold aR
  split_ifs with h1 h2
  · exact H.row i (i + 1) j j' (by omega) h1 hj hj'
  · omega
  · exact Nat.zero_le _
  · exact Nat.zero_le _

private theorem side_bound (H : Hyp N R a b) (n' : ℕ) (hn : 1 ≤ n') (c : ℕ → ℕ)
    (hc : ∀ ρ < n', c ρ < N) (hc0 : ∀ i < R, a i (c 0) = a i 0)
    (hsum : ∀ i < R, ∑ ρ ∈ range n', a i (c ρ) = b i) (q : ℕ) :
    ∑ ρ ∈ range n', chainCut (R := R) (a := a) (b := b) n' ρ (c ρ) q ≤ b 0 := by
  have hN := H.hN
  have hR := H.hR
  obtain ⟨ℓ, σ, δ, hq, hσn, hδ2⟩ : ∃ ℓ σ δ, q = 2 * n' * ℓ + 2 * σ + δ ∧ σ < n' ∧ δ < 2 := by
    refine ⟨q / (2 * n'), q % (2 * n') / 2, q % (2 * n') % 2, ?_, ?_, ?_⟩
    · have h1 : 2 * n' * (q / (2 * n')) + q % (2 * n') = q := Nat.div_add_mod q (2 * n')
      have h2 : 2 * (q % (2 * n') / 2) + q % (2 * n') % 2 = q % (2 * n') :=
        Nat.div_add_mod (q % (2 * n')) 2
      omega
    · have := Nat.mod_lt q (show 0 < 2 * n' by omega); omega
    · exact Nat.mod_lt _ (by omega)
  obtain ⟨X, hX⟩ : ∃ X, X = 2 * n' * ℓ := ⟨_, rfl⟩
  rw [← hX] at hq
  have hX1 : 1 ≤ ℓ → X = 2 * n' * (ℓ - 1) + 2 * n' := by
    intro h; rw [hX]
    have : ℓ = (ℓ - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring
  -- the cut of each chain
  have hchain : ∀ ρ < n', chainCut (R := R) (a := a) (b := b) n' ρ (c ρ) q ≤
      if ρ < σ then aR (R := R) (a := a) (ℓ + 1) (c ρ)
      else if σ < ρ ∨ δ = 0 then aR (R := R) (a := a) ℓ (c ρ)
      else if ℓ = 0 then a 0 (c ρ) else if ℓ < R then eW a b ℓ else 0 := by
    intro ρ hρ
    split_ifs with h1 h2 h3 h4
    · -- passed the level: the edge `2ℓ + 1`
      rw [straddle hn ρ (c ρ) q (2 * ℓ + 1)]
      · unfold aR; unfold cl
        split_ifs <;> first | omega | rw [wt_odd]
      · unfold Qp; rw [ite_eq_right (by omega), Nat.add_sub_cancel, Qo_even]; omega
      · rw [Qo_odd]; omega
    · -- before the level: the edge entering it
      rcases Nat.eq_zero_or_pos ℓ with h0 | h0
      · rw [straddle hn ρ (c ρ) q 0]
        · unfold aR; rw [h0, ite_eq_left (show 0 < cl R by unfold cl; omega),
            ite_eq_left (show 0 < R by omega), wt_zero]
        · unfold Qp; simp
        · rw [show (0 : ℕ) = 2 * 0 by rfl, Qo_even]
          have hX0 : X = 0 := by rw [hX, h0, Nat.mul_zero]
          omega
      · rw [straddle hn ρ (c ρ) q (2 * (ℓ - 1) + 1)]
        · unfold aR; unfold cl
          rw [wt_odd, show ℓ - 1 + 1 = ℓ by omega]
          split_ifs <;> omega
        · unfold Qp; rw [ite_eq_right (by omega), Nat.add_sub_cancel, Qo_even]
          have := hX1 h0; omega
        · rw [Qo_odd]; have := hX1 h0; omega
    · -- the vertex `c ρ` at level 0, center edge
      rw [straddle hn ρ (c ρ) q 0]
      · rw [ite_eq_left (show 0 < cl R by unfold cl; omega), wt_zero]
      · unfold Qp; simp
      · rw [show (0 : ℕ) = 2 * 0 by rfl, Qo_even]
        have hX0 : X = 0 := by rw [hX, h3, Nat.mul_zero]
        omega
    · -- inside the pair of level `ℓ`: the heavy edge
      rw [straddle hn ρ (c ρ) q (2 * ℓ)]
      · rw [ite_eq_left (show 2 * ℓ < cl R by unfold cl; omega), wt_even _ _ (by omega)]
      · unfold Qp; rw [ite_eq_right (by omega)]
        rw [show 2 * ℓ - 1 = 2 * (ℓ - 1) + 1 by omega, Qo_odd]
        have := hX1 (by omega); omega
      · rw [Qo_even]; omega
    · rw [straddle hn ρ (c ρ) q (2 * ℓ)]
      · rw [ite_eq_right (show ¬ 2 * ℓ < cl R by unfold cl; omega)]
      · unfold Qp; rw [ite_eq_right (by omega)]
        rw [show 2 * ℓ - 1 = 2 * (ℓ - 1) + 1 by omega, Qo_odd]
        have := hX1 (by omega); omega
      · rw [Qo_even]; omega
  refine le_trans (Finset.sum_le_sum fun ρ hρ => hchain ρ (mem_range.mp hρ)) ?_
  have hb := fun i (hi : i < R) => b_le H hi
  have hcol := H.col
  -- bound of the row sums
  have hrowR : ∀ i, ∑ ρ ∈ range n', aR (R := R) (a := a) i (c ρ) ≤ b 0 := by
    intro i
    unfold aR
    split_ifs with hi
    · rw [hsum i hi]; exact hb i hi
    · simp
  by_cases hδ0 : δ = 0
  · -- no heavy edge is cut
    refine le_trans (Finset.sum_le_sum fun ρ hρ => ?_) (hrowR ℓ)
    simp only [hδ0, or_true, ite_true]
    split_ifs
    · exact aR_succ_le H ℓ _ _ (hc ρ (mem_range.mp hρ)) (hc ρ (mem_range.mp hρ))
    · exact le_rfl
  rcases Nat.eq_zero_or_pos ℓ with hℓ0 | hℓ0
  · refine le_trans (Finset.sum_le_sum fun ρ hρ => ?_) (le_of_eq (hsum 0 hR))
    simp only [hδ0, or_false, hℓ0, ite_true]
    have hρN := hc ρ (mem_range.mp hρ)
    split_ifs
    · have := aR_succ_le H 0 _ _ hρN hρN
      unfold aR at this ⊢; rw [ite_eq_left (show 0 < R by omega)] at this; exact this
    · unfold aR; rw [ite_eq_left (show 0 < R by omega)]
    · exact le_rfl
  by_cases hℓR : R ≤ ℓ
  · refine le_trans (le_of_eq (Finset.sum_eq_zero fun ρ hρ => ?_)) (Nat.zero_le _)
    simp only [hδ0, or_false, ite_eq_right (show ℓ ≠ 0 by omega),
      ite_eq_right (show ¬ ℓ < R by omega)]
    unfold aR
    rw [ite_eq_right (show ¬ ℓ + 1 < R by omega), ite_eq_right (show ¬ ℓ < R by omega)]
    simp
  push Not at hℓR
  -- one heavy edge, at the chain of rank `σ`
  simp only [hδ0, or_false, ite_eq_right (show ℓ ≠ 0 by omega), ite_eq_left hℓR]
  have hsplit : ∀ f : ℕ → ℕ, ∑ ρ ∈ range n', f ρ = f 0 + ∑ ρ ∈ (range n').erase 0, f ρ :=
    fun f => (Finset.add_sum_erase _ f (mem_range.mpr hn)).symm
  have hrow := hsum ℓ hℓR
  rw [hsplit] at hrow
  rw [hc0 ℓ hℓR] at hrow
  unfold eW
  have hbℓ := hb ℓ hℓR
  -- compare termwise with the row `ℓ` away from rank `0`
  have key : (if 0 < σ then aR (R := R) (a := a) (ℓ + 1) (c 0)
        else if σ < 0 then aR (R := R) (a := a) ℓ (c 0) else b 0 - b ℓ + a ℓ 0) +
      ∑ ρ ∈ (range n').erase 0, (if ρ < σ then aR (R := R) (a := a) (ℓ + 1) (c ρ)
        else if σ < ρ then aR (R := R) (a := a) ℓ (c ρ) else b 0 - b ℓ + a ℓ 0) ≤
      b 0 - b ℓ + a ℓ 0 + ∑ ρ ∈ (range n').erase 0, a ℓ (c ρ) := by
    rcases Nat.eq_zero_or_pos σ with hσ0 | hσ0
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      refine Nat.add_le_add_left (Finset.sum_le_sum fun ρ hρ => ?_) _
      have hρ0 := Finset.ne_of_mem_erase hρ
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      unfold aR; rw [ite_eq_left hℓR]
    · rw [ite_eq_left hσ0]
      have hσmem : σ ∈ (range n').erase 0 := Finset.mem_erase.mpr ⟨by omega, mem_range.mpr hσn⟩
      rw [← Finset.add_sum_erase _ _ hσmem, ← Finset.add_sum_erase _ _ hσmem,
        ite_eq_right (lt_irrefl σ), ite_eq_right (lt_irrefl σ)]
      have h0 : aR (R := R) (a := a) (ℓ + 1) (c 0) ≤ a ℓ (c σ) := by
        have := aR_succ_le H ℓ (c σ) (c 0) (hc σ hσn) (hc 0 hn)
        unfold aR at this; rw [ite_eq_left hℓR] at this; exact this
      have hrest : ∑ ρ ∈ ((range n').erase 0).erase σ, (if ρ < σ then
          aR (R := R) (a := a) (ℓ + 1) (c ρ) else if σ < ρ then aR (R := R) (a := a) ℓ (c ρ)
          else b 0 - b ℓ + a ℓ 0) ≤ ∑ ρ ∈ ((range n').erase 0).erase σ, a ℓ (c ρ) := by
        refine Finset.sum_le_sum fun ρ hρ => ?_
        have hρσ := Finset.ne_of_mem_erase hρ
        have hρn := mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hρ))
        split_ifs with hh1 hh2
        · have := aR_succ_le H ℓ (c ρ) (c ρ) (hc ρ hρn) (hc ρ hρn)
          unfold aR at this; rw [ite_eq_left hℓR] at this; exact this
        · unfold aR; rw [ite_eq_left hℓR]
        · omega
      omega
  have hfin := hsplit (fun ρ => if ρ < σ then aR (R := R) (a := a) (ℓ + 1) (c ρ)
    else if σ < ρ then aR (R := R) (a := a) ℓ (c ρ) else b 0 - b ℓ + a ℓ 0)
  omega

end Side

/-! ### The layout of the spider -/

variable {N R : ℕ} {a : ℕ → ℕ → ℕ} {b : ℕ → ℕ}

private theorem Qo_ge_two (n' ρ t : ℕ) (hn : 1 ≤ n') : 2 ≤ Qo n' ρ t := by
  rcases Nat.even_or_odd t with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · rw [show u + u = 2 * u by ring, Qo_even]; omega
  · rw [Qo_odd]; omega

private theorem Qo_le (n' ρ t : ℕ) (hρ : ρ < n') (ht : t < 2 * R - 1) : Qo n' ρ t ≤ 2 * n' * R := by
  rcases Nat.even_or_odd t with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · rw [show u + u = 2 * u by ring, Qo_even]
    have : 2 * n' * u + 2 * n' ≤ 2 * n' * R := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  · rw [Qo_odd]
    have : 2 * n' * u + 2 * n' + 2 * n' ≤ 2 * n' * R := by
      rw [← Nat.mul_succ, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega

private theorem Qo_inj {n' ρ ρ' t t' : ℕ} (hρ : ρ < n') (hρ' : ρ' < n')
    (h : Qo n' ρ t = Qo n' ρ' t') : ρ = ρ' ∧ t = t' := by
  unfold Qo at h
  have hn : 0 < 2 * n' := by omega
  set m := (t + 1) / 2
  set m' := (t' + 1) / 2
  set e := (t + 1) % 2
  set e' := (t' + 1) % 2
  have he : e < 2 := Nat.mod_lt _ (by omega)
  have he' : e' < 2 := Nat.mod_lt _ (by omega)
  have h1 : 2 * n' * m + (2 * ρ + e) = 2 * n' * m' + (2 * ρ' + e') := by omega
  have hr : 2 * ρ + e < 2 * n' := by omega
  have hr' : 2 * ρ' + e' < 2 * n' := by omega
  have hm : m = m' := by
    have := congrArg (· / (2 * n')) h1
    rwa [Nat.mul_add_div hn, Nat.mul_add_div hn, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr',
      Nat.add_zero, Nat.add_zero] at this
  rw [hm] at h1
  have h2 : 2 * ρ + e = 2 * ρ' + e' := by omega
  have hρρ : ρ = ρ' := by omega
  have hee : e = e' := by omega
  refine ⟨hρρ, ?_⟩
  have := Nat.div_add_mod (t + 1) 2
  have := Nat.div_add_mod (t' + 1) 2
  omega

section Layout

variable (N R a b)
variable (U : Finset ℕ)

private def oU : List ℕ := (List.range N).filter (· ∈ U)
private def oV : List ℕ := (List.range N).filter (· ∉ U)

private def rk (j : ℕ) : ℕ := if j ∈ U then (oU N U).idxOf j else (oV N U).idxOf j

private def Zc : ℕ := 2 * N * R + 1

/-- Spider position: the center, chains of `U` to the right, the others to the left. -/
private def P (N R : ℕ) (U : Finset ℕ) (v : ℕ) : ℕ :=
  if v = 0 then Zc N R
  else if (v - 1) / cl R ∈ U then
    Zc N R + Qo (oU N U).length (rk N U ((v - 1) / cl R)) ((v - 1) % cl R)
  else Zc N R - Qo (oV N U).length (rk N U ((v - 1) / cl R)) ((v - 1) % cl R)

private def lft (j s : ℕ) : ℕ := if j ∈ U then eu R j s else ev R j s

private def Gk : ℕ := 5 * (N * wB a b + wB a b) + 1

private def Tk : ℕ := (hE N R a b).length + 2

private def off (j k i : ℕ) : ℕ := 1 + 5 * (j * wB a b + k) + i

/-- Decoded chain index of a mid vertex (`dS` and `dK` decode its position and unit). -/
private def dJ (v : ℕ) : ℕ := (v - nS N R) / wB a b / cl R
private def dS (v : ℕ) : ℕ := (v - nS N R) / wB a b % cl R
private def dK (v : ℕ) : ℕ := (v - nS N R) % wB a b

private def keyM (v i : ℕ) : ℕ :=
  Gk N a b * P N R U (lft R U (dJ N R a b v) (dS N R a b v)) +
    off a b (dJ N R a b v) (dK N R a b v) i

private def key (N R : ℕ) (a : ℕ → ℕ → ℕ) (b : ℕ → ℕ) (U : Finset ℕ) (v : ℕ) : ℕ :=
  if v < nS N R then Tk N R a b * (Gk N a b * P N R U v)
  else if v < nH N R a b then Tk N R a b * keyM N R a b U v 2
  else
    if nS N R ≤ ((hE N R a b).getD ((v - nH N R a b) / 2) (0, 0)).2 then
      Tk N R a b * keyM N R a b U ((hE N R a b).getD ((v - nH N R a b) / 2) (0, 0)).2
        (if dJ N R a b ((hE N R a b).getD ((v - nH N R a b) / 2) (0, 0)).2 ∈ U
          then (v - nH N R a b) % 2 else 4 - (v - nH N R a b) % 2) +
        ((v - nH N R a b) / 2 + 1)
    else
      Tk N R a b * keyM N R a b U ((hE N R a b).getD ((v - nH N R a b) / 2) (0, 0)).1
        (if dJ N R a b ((hE N R a b).getD ((v - nH N R a b) / 2) (0, 0)).1 ∈ U
          then 3 + (v - nH N R a b) % 2 else 1 - (v - nH N R a b) % 2) +
        ((v - nH N R a b) / 2 + 1)

end Layout

/-! ### Positions of the spider vertices -/

variable {N R : ℕ} {a : ℕ → ℕ → ℕ} {b : ℕ → ℕ} {U : Finset ℕ}

section Orders

private theorem mem_oU {j : ℕ} : j ∈ oU N U ↔ j < N ∧ j ∈ U := by
  simp [oU]

private theorem mem_oV {j : ℕ} : j ∈ oV N U ↔ j < N ∧ j ∉ U := by
  simp [oV]

private theorem oU_nodup : (oU N U).Nodup := List.nodup_range.filter _

private theorem oV_nodup : (oV N U).Nodup := List.nodup_range.filter _

private theorem oU_head (hN : 2 ≤ N) (h0 : 0 ∈ U) : (oU N U).getD 0 0 = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [oU, List.range_succ_eq_map, List.filter_cons, ite_eq_left (by simpa using h0)]
  rfl

private theorem oV_head (hN : 2 ≤ N) (h0 : 0 ∈ U) (h1 : 1 ∉ U) : (oV N U).getD 0 0 = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  rw [oV, List.range_succ_eq_map, List.filter_cons, ite_eq_right (by simpa using h0),
    List.range_succ_eq_map, List.map_cons, List.filter_cons, ite_eq_left (by simpa using h1)]
  rfl

private theorem rk_lt_U {j : ℕ} (hj : j < N) (hU : j ∈ U) : rk N U j < (oU N U).length := by
  unfold rk; rw [ite_eq_left hU]; exact List.idxOf_lt_length_iff.mpr (mem_oU.mpr ⟨hj, hU⟩)

private theorem rk_lt_V {j : ℕ} (hj : j < N) (hU : j ∉ U) : rk N U j < (oV N U).length := by
  unfold rk; rw [ite_eq_right hU]; exact List.idxOf_lt_length_iff.mpr (mem_oV.mpr ⟨hj, hU⟩)

private theorem rk_inj {j j' : ℕ} (hj : j < N) (hs : (j ∈ U ↔ j' ∈ U))
    (h : rk N U j = rk N U j') : j = j' := by
  unfold rk at h
  by_cases hU : j ∈ U
  · rw [ite_eq_left hU, ite_eq_left (hs.mp hU)] at h
    exact (List.idxOf_inj (mem_oU.mpr ⟨hj, hU⟩)).mp h
  · rw [ite_eq_right hU, ite_eq_right (fun h' => hU (hs.mpr h'))] at h
    exact (List.idxOf_inj (mem_oV.mpr ⟨hj, hU⟩)).mp h

private theorem oU_length_le : (oU N U).length ≤ N := by
  unfold oU; exact le_trans (List.length_filter_le _ _) (by simp)

private theorem oV_length_le : (oV N U).length ≤ N := by
  unfold oV; exact le_trans (List.length_filter_le _ _) (by simp)

/-- Reindexing a sum over one side by the ranks of its chains. -/
private theorem sum_side (p : ℕ → Prop) [DecidablePred p] (F : ℕ → ℕ → ℕ) :
    ∑ j ∈ (range N).filter p, F j (((List.range N).filter p).idxOf j) =
      ∑ ρ ∈ range ((List.range N).filter p).length,
        F (((List.range N).filter p).getD ρ 0) ρ := by
  set o := (List.range N).filter p with ho
  have hmem : ∀ j, j ∈ o ↔ j ∈ (range N).filter p := fun j => by simp [ho]
  refine Finset.sum_nbij' (fun j => o.idxOf j) (fun ρ => o.getD ρ 0) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_range.mpr (List.idxOf_lt_length_iff.mpr ((hmem j).mpr hj))
  · intro ρ hρ
    have hρ' := mem_range.mp hρ
    rw [← hmem, List.getD_eq_getElem _ _ hρ']
    exact List.getElem_mem hρ'
  · intro j hj
    have hi := List.idxOf_lt_length_iff.mpr ((hmem j).mpr hj)
    rw [List.getD_eq_getElem _ _ hi, List.getElem_idxOf hi]
  · intro ρ hρ
    have hρ' := mem_range.mp hρ
    rw [List.getD_eq_getElem _ _ hρ']
    exact (List.nodup_range.filter _).idxOf_getElem _ hρ'
  · intro j hj
    have hi := List.idxOf_lt_length_iff.mpr ((hmem j).mpr hj)
    rw [List.getD_eq_getElem _ _ hi, List.getElem_idxOf hi]

end Orders

variable {N R : ℕ} {a : ℕ → ℕ → ℕ} {b : ℕ → ℕ} {U : Finset ℕ}

section Positions

private theorem dv_decode (H : Hyp N R a b) {j t : ℕ} (ht : t < cl R) :
    (dv R j t - 1) / cl R = j ∧ (dv R j t - 1) % cl R = t := by
  have hc := cl_pos H
  unfold dv
  rw [show 1 + j * cl R + t - 1 = t + cl R * j by ring_nf; omega]
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ht, Nat.zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]

private theorem P_zero : P N R U 0 = Zc N R := by simp [P]

private theorem P_dv (H : Hyp N R a b) {j t : ℕ} (ht : t < cl R) :
    P N R U (dv R j t) = if j ∈ U then Zc N R + Qo (oU N U).length (rk N U j) t
      else Zc N R - Qo (oV N U).length (rk N U j) t := by
  obtain ⟨h1, h2⟩ := dv_decode H (j := j) ht
  unfold P
  rw [ite_eq_right (dv_ne_zero j t), h1, h2]

private theorem P_eu (H : Hyp N R a b) {j s : ℕ} (hs : s < cl R) :
    P N R U (eu R j s) = if j ∈ U then Zc N R + Qp (oU N U).length (rk N U j) s
      else Zc N R - Qp (oV N U).length (rk N U j) s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · rw [eu_zero, P_zero]; simp [Qp]
  · rw [show s = (s - 1) + 1 by omega, eu_succ, P_dv H (by omega)]
    simp [Qp]

private theorem P_ev (H : Hyp N R a b) {j s : ℕ} (hs : s < cl R) :
    P N R U (ev R j s) = if j ∈ U then Zc N R + Qo (oU N U).length (rk N U j) s
      else Zc N R - Qo (oV N U).length (rk N U j) s := by
  rw [ev_eq, P_dv H hs]

private theorem Qo_lt_Zc {n' ρ t : ℕ} (hn : n' ≤ N) (hρ : ρ < n') (ht : t < cl R) :
    Qo n' ρ t < Zc N R := by
  have := Qo_le (R := R) n' ρ t hρ ht
  have : 2 * n' * R ≤ 2 * N * R := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn)
  unfold Zc; omega

private theorem spider_bound (H : Hyp N R a b) (hU : U ⊆ range N) (h0 : 0 ∈ U) (h1 : 1 ∉ U)
    (hbal : ∀ i < R, ∑ j ∈ U, a i j = b i) (p : ℕ) :
    spiderCross N R a b (P N R U) p ≤ b 0 := by
  have hN := H.hN
  have hcl := cl_pos H
  have hUf : (range N).filter (· ∈ U) = U := by
    ext j; simp only [mem_filter, mem_range]
    exact ⟨fun h => h.2, fun h => ⟨mem_range.mp (hU h), h⟩⟩
  have hnU : 1 ≤ (oU N U).length :=
    List.length_pos_iff_exists_mem.mpr ⟨0, mem_oU.mpr ⟨by omega, h0⟩⟩
  have hnV : 1 ≤ (oV N U).length :=
    List.length_pos_iff_exists_mem.mpr ⟨1, mem_oV.mpr ⟨by omega, h1⟩⟩
  unfold spiderCross
  rw [← Finset.sum_filter_add_sum_filter_not (range N) (· ∈ U)]
  -- chains on the right
  have hR : ∀ j ∈ (range N).filter (· ∈ U), (∑ s ∈ range (cl R),
      if Sep (P N R U) p (eu R j s) (ev R j s) then wt a b j s else 0) =
      if Zc N R ≤ p then chainCut (R := R) (a := a) (b := b) (oU N U).length (rk N U j) j
        (p - Zc N R) else 0 := by
    intro j hj
    obtain ⟨hjN, hjU⟩ := mem_filter.mp hj
    have hrk := rk_lt_U (U := U) (mem_range.mp hjN) hjU
    split_ifs with hp
    · unfold chainCut
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' := mem_range.mp hs
      have hlt := Qp_lt_Qo hnU (rk N U j) s
      have : Sep (P N R U) p (eu R j s) (ev R j s) ↔
          (Qp (oU N U).length (rk N U j) s ≤ p - Zc N R ∧
            p - Zc N R < Qo (oU N U).length (rk N U j) s) := by
        unfold Sep
        rw [P_eu H hs', P_ev H hs', ite_eq_left hjU, ite_eq_left hjU]
        omega
      by_cases hc : Qp (oU N U).length (rk N U j) s ≤ p - Zc N R ∧
          p - Zc N R < Qo (oU N U).length (rk N U j) s
      · rw [ite_eq_left (this.mpr hc), ite_eq_left hc]
      · rw [ite_eq_right (fun h => hc (this.mp h)), ite_eq_right hc]
    · refine Finset.sum_eq_zero fun s hs => ?_
      have hs' := mem_range.mp hs
      rw [ite_eq_right]
      unfold Sep
      rw [P_eu H hs', P_ev H hs', ite_eq_left hjU, ite_eq_left hjU]
      omega
  have hL : ∀ j ∈ (range N).filter (fun j => ¬ j ∈ U), (∑ s ∈ range (cl R),
      if Sep (P N R U) p (eu R j s) (ev R j s) then wt a b j s else 0) =
      if p < Zc N R then chainCut (R := R) (a := a) (b := b) (oV N U).length (rk N U j) j
        (Zc N R - 1 - p) else 0 := by
    intro j hj
    obtain ⟨hjN, hjU⟩ := mem_filter.mp hj
    have hrk := rk_lt_V (U := U) (mem_range.mp hjN) hjU
    split_ifs with hp
    · unfold chainCut
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' := mem_range.mp hs
      have hlt := Qp_lt_Qo hnV (rk N U j) s
      have hZ := Qo_lt_Zc (N := N) oV_length_le hrk hs'
      have : Sep (P N R U) p (eu R j s) (ev R j s) ↔
          (Qp (oV N U).length (rk N U j) s ≤ Zc N R - 1 - p ∧
            Zc N R - 1 - p < Qo (oV N U).length (rk N U j) s) := by
        unfold Sep
        rw [P_eu H hs', P_ev H hs', ite_eq_right hjU, ite_eq_right hjU]
        omega
      by_cases hc : Qp (oV N U).length (rk N U j) s ≤ Zc N R - 1 - p ∧
          Zc N R - 1 - p < Qo (oV N U).length (rk N U j) s
      · rw [ite_eq_left (this.mpr hc), ite_eq_left hc]
      · rw [ite_eq_right (fun h => hc (this.mp h)), ite_eq_right hc]
    · refine Finset.sum_eq_zero fun s hs => ?_
      have hs' := mem_range.mp hs
      have hlt := Qp_lt_Qo hnV (rk N U j) s
      have hZ := Qo_lt_Zc (N := N) oV_length_le hrk hs'
      rw [ite_eq_right]
      unfold Sep
      rw [P_eu H hs', P_ev H hs', ite_eq_right hjU, ite_eq_right hjU]
      omega
  rw [Finset.sum_congr rfl hR, Finset.sum_congr rfl hL]
  by_cases hp : Zc N R ≤ p
  · simp only [hp, ↓reduceIte, show ¬ p < Zc N R by omega, Finset.sum_const_zero,
      Nat.add_zero]
    have e1 : ∑ j ∈ (range N).filter (· ∈ U),
        chainCut (R := R) (a := a) (b := b) (oU N U).length (rk N U j) j (p - Zc N R) =
        ∑ j ∈ (range N).filter (· ∈ U), chainCut (R := R) (a := a) (b := b)
          (oU N U).length ((oU N U).idxOf j) j (p - Zc N R) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      unfold rk; rw [ite_eq_left (mem_filter.mp hj).2]
    rw [e1]
    unfold oU
    rw [sum_side (fun j => j ∈ U)
      (fun j ρ => chainCut (R := R) (a := a) (b := b)
        ((List.range N).filter (· ∈ U)).length ρ j (p - Zc N R))]
    refine side_bound H _ hnU _ (fun ρ hρ => ?_) (fun i hi => ?_) (fun i hi => ?_) _
    · have hρ' : ρ < (oU N U).length := hρ
      have : (oU N U).getD ρ 0 ∈ oU N U := by
        rw [List.getD_eq_getElem _ _ hρ']; exact List.getElem_mem _
      exact (mem_oU.mp this).1
    · have := oU_head hN h0 (U := U); unfold oU at this; rw [this]
    · have hs : ∑ ρ ∈ range (oU N U).length, a i ((oU N U).getD ρ 0) =
          ∑ j ∈ (range N).filter (· ∈ U), a i j :=
        (sum_side (fun j => j ∈ U) (fun j _ => a i j)).symm
      rw [show (List.filter (fun x => decide (x ∈ U)) (List.range N)) = oU N U from rfl, hs,
        hUf, hbal i hi]
  · simp only [hp, ↓reduceIte, show p < Zc N R by omega, Finset.sum_const_zero,
      Nat.zero_add]
    have e1 : ∑ j ∈ (range N).filter (fun j => ¬ j ∈ U),
        chainCut (R := R) (a := a) (b := b) (oV N U).length (rk N U j) j (Zc N R - 1 - p) =
        ∑ j ∈ (range N).filter (fun j => ¬ j ∈ U), chainCut (R := R) (a := a) (b := b)
          (oV N U).length ((oV N U).idxOf j) j (Zc N R - 1 - p) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      unfold rk; rw [ite_eq_right (mem_filter.mp hj).2]
    rw [e1]
    unfold oV
    rw [sum_side (fun j => ¬ j ∈ U)
      (fun j ρ => chainCut (R := R) (a := a) (b := b)
        ((List.range N).filter (· ∉ U)).length ρ j (Zc N R - 1 - p))]
    refine side_bound H _ hnV _ (fun ρ hρ => ?_) (fun i hi => ?_) (fun i hi => ?_) _
    · have hρ' : ρ < (oV N U).length := hρ
      have : (oV N U).getD ρ 0 ∈ oV N U := by
        rw [List.getD_eq_getElem _ _ hρ']; exact List.getElem_mem _
      exact (mem_oV.mp this).1
    · have := oV_head hN h0 h1 (U := U); unfold oV at this; rw [this, H.col1 i hi]
    · have hs : ∑ ρ ∈ range (oV N U).length, a i ((oV N U).getD ρ 0) =
          ∑ j ∈ (range N).filter (fun j => ¬ j ∈ U), a i j :=
        (sum_side (fun j => ¬ j ∈ U) (fun j _ => a i j)).symm
      rw [show (List.filter (fun x => decide (x ∉ U)) (List.range N)) = oV N U from rfl, hs]
      have h2 := Finset.sum_filter_add_sum_filter_not (range N) (· ∈ U) (fun j => a i j)
      rw [hUf, hbal i hi, H.sum i hi] at h2
      omega

end Positions

/-! ### Sort keys of the vertices -/

variable {N R : ℕ} {a : ℕ → ℕ → ℕ} {b : ℕ → ℕ} {U : Finset ℕ}

private theorem lex_lt {T h₁ h₂ l₁ l₂ : ℕ} (hl : l₁ < T) (h : h₁ < h₂) :
    T * h₁ + l₁ < T * h₂ + l₂ := by
  have : T * h₁ + T ≤ T * h₂ := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
  omega

private theorem lex_eq {T h₁ h₂ l₁ l₂ : ℕ} (hl₁ : l₁ < T) (hl₂ : l₂ < T)
    (h : T * h₁ + l₁ = T * h₂ + l₂) : h₁ = h₂ ∧ l₁ = l₂ := by
  have hT : 0 < T := by omega
  have e1 : (T * h₁ + l₁) / T = h₁ := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hT, Nat.div_eq_of_lt hl₁, Nat.zero_add]
  have e2 : (T * h₂ + l₂) / T = h₂ := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hT, Nat.div_eq_of_lt hl₂, Nat.zero_add]
  have hh : h₁ = h₂ := by rw [← e1, ← e2, h]
  subst hh
  exact ⟨rfl, by omega⟩

section Keys

private theorem wB_pos (H : Hyp N R a b) : 1 ≤ wB a b := by
  have := b0_pos H; unfold wB; omega

private theorem wt_le (H : Hyp N R a b) {j s : ℕ} (hj : j < N) (hs : s < cl R) :
    wt a b j s ≤ wB a b := by
  have hN := H.hN
  have hcl := cl_eq (R := R)
  unfold wB
  rcases Nat.even_or_odd s with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [wt_zero]; have := H.col 0 H.hR j hj; omega
    · rw [show i + i = 2 * i by ring, wt_even j i hi]
      unfold eW
      have := H.row 0 i 0 0 hi (by omega) (by omega) (by omega)
      omega
  · rw [wt_odd]
    have := H.col (i + 1) (by omega) j hj
    have := H.row 0 (i + 1) 0 0 (by omega) (by omega) (by omega) (by omega)
    omega

private theorem mid_decode (H : Hyp N R a b) {j s k : ℕ} (hs : s < cl R) (hk : k < wB a b) :
    dJ N R a b (mid N R a b j s k) = j ∧ dS N R a b (mid N R a b j s k) = s ∧
      dK N R a b (mid N R a b j s k) = k := by
  have hW := wB_pos H
  have hc := cl_pos H
  have e : mid N R a b j s k - nS N R = k + wB a b * (s + cl R * j) := by
    unfold mid; ring_nf; omega
  have e1 : (mid N R a b j s k - nS N R) / wB a b = s + cl R * j := by
    rw [e, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hk, Nat.zero_add]
  unfold dJ dS dK
  rw [e1, e]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hs, Nat.zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]

private theorem mid_ge (j s k : ℕ) : nS N R ≤ mid N R a b j s k := by unfold mid; omega

private theorem mid_lt {j s k : ℕ} (hj : j < N) (hs : s < cl R) (hk : k < wB a b) :
    mid N R a b j s k < nH N R a b := by
  unfold mid nH
  have h1 : j * cl R + s < N * cl R := by
    calc j * cl R + s < j * cl R + cl R := by omega
      _ = (j + 1) * cl R := by ring
      _ ≤ N * cl R := Nat.mul_le_mul_right _ hj
  have : (j * cl R + s) * wB a b + k < N * cl R * wB a b := by
    calc (j * cl R + s) * wB a b + k < (j * cl R + s) * wB a b + wB a b := by omega
      _ = (j * cl R + s + 1) * wB a b := by ring
      _ ≤ N * cl R * wB a b := Nat.mul_le_mul_right _ h1
  omega

private theorem mem_hE {e : ℕ × ℕ} : e ∈ hE N R a b ↔ ∃ j < N, ∃ s < cl R, ∃ k < wt a b j s,
    e = (eu R j s, mid N R a b j s k) ∨ e = (mid N R a b j s k, ev R j s) := by
  unfold hE
  simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]

private theorem off_lt {j k i : ℕ} (hj : j < N) (hk : k < wB a b) (hi : i < 5) :
    off a b j k i < Gk N a b := by
  unfold off Gk
  have : j * wB a b + k < N * wB a b := by
    calc j * wB a b + k < j * wB a b + wB a b := by omega
      _ = (j + 1) * wB a b := by ring
      _ ≤ N * wB a b := Nat.mul_le_mul_right _ hj
  omega

private theorem off_inj {j j' k k' i i' : ℕ} (hk : k < wB a b) (hk' : k' < wB a b) (hi : i < 5)
    (hi' : i' < 5) (h : off a b j k i = off a b j' k' i') : j = j' ∧ k = k' ∧ i = i' := by
  unfold off at h
  have h1 : 5 * (j * wB a b + k) + i = 5 * (j' * wB a b + k') + i' := by omega
  obtain ⟨h2, h3⟩ := lex_eq hi hi' h1
  obtain ⟨h4, h5⟩ := lex_eq (T := wB a b) (h₁ := j) (h₂ := j') hk hk'
    (by rw [Nat.mul_comm, Nat.mul_comm (wB a b)]; exact h2)
  exact ⟨h4, h5, h3⟩

private theorem lft_inj (H : Hyp N R a b) {j s s' : ℕ} (hs : s < cl R) (hs' : s' < cl R)
    (h : lft R U j s = lft R U j s') : s = s' := by
  unfold lft at h
  split_ifs at h
  · rcases Nat.eq_zero_or_pos s with rfl | h0 <;> rcases Nat.eq_zero_or_pos s' with rfl | h0'
    · rfl
    · rw [eu_zero, show s' = (s' - 1) + 1 by omega, eu_succ] at h
      exact absurd h.symm (dv_ne_zero _ _)
    · rw [eu_zero, show s = (s - 1) + 1 by omega, eu_succ] at h
      exact absurd h (dv_ne_zero _ _)
    · rw [show s = (s - 1) + 1 by omega, show s' = (s' - 1) + 1 by omega, eu_succ, eu_succ] at h
      have := (dv_inj H (by omega) (by omega) h).2
      omega
  · exact (dv_inj H hs hs' h).2

private theorem P_lft_lt (H : Hyp N R a b) (h0 : 0 ∈ U) (h1 : 1 ∉ U)
    {j s : ℕ} (hj : j < N) (hs : s < cl R) :
    (j ∈ U → P N R U (eu R j s) < P N R U (ev R j s) ∧ lft R U j s = eu R j s) ∧
      (j ∉ U → P N R U (ev R j s) < P N R U (eu R j s) ∧ lft R U j s = ev R j s) := by
  have hN := H.hN
  have hnU : 1 ≤ (oU N U).length :=
    List.length_pos_iff_exists_mem.mpr ⟨0, mem_oU.mpr ⟨by omega, h0⟩⟩
  have hnV : 1 ≤ (oV N U).length :=
    List.length_pos_iff_exists_mem.mpr ⟨1, mem_oV.mpr ⟨by omega, h1⟩⟩
  constructor
  · intro hjU
    rw [P_eu H hs, P_ev H hs, ite_eq_left hjU, ite_eq_left hjU]
    have := Qp_lt_Qo hnU (rk N U j) s
    exact ⟨by omega, by unfold lft; rw [ite_eq_left hjU]⟩
  · intro hjU
    rw [P_eu H hs, P_ev H hs, ite_eq_right hjU, ite_eq_right hjU]
    have := Qp_lt_Qo hnV (rk N U j) s
    have := Qo_lt_Zc (N := N) oV_length_le (rk_lt_V hj hjU) hs
    exact ⟨by omega, by unfold lft; rw [ite_eq_right hjU]⟩

private theorem P_spider_inj (H : Hyp N R a b) (h0 : 0 ∈ U) (h1 : 1 ∉ U)
    {v w : ℕ} (hv : v < nS N R) (hw : w < nS N R) (h : P N R U v = P N R U w) : v = w := by
  have hN := H.hN
  have hc := cl_pos H
  have hnU : 1 ≤ (oU N U).length :=
    List.length_pos_iff_exists_mem.mpr ⟨0, mem_oU.mpr ⟨by omega, h0⟩⟩
  have hnV : 1 ≤ (oV N U).length :=
    List.length_pos_iff_exists_mem.mpr ⟨1, mem_oV.mpr ⟨by omega, h1⟩⟩
  -- every spider vertex is the center or a chain vertex
  have hdec : ∀ v < nS N R, v = 0 ∨ ∃ j < N, ∃ t < cl R, v = dv R j t := by
    intro v hv
    rcases Nat.eq_zero_or_pos v with h | h
    · exact Or.inl h
    · right
      refine ⟨(v - 1) / cl R, ?_, (v - 1) % cl R, Nat.mod_lt _ (by omega), ?_⟩
      · unfold nS at hv
        exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      · unfold dv; have := Nat.div_add_mod (v - 1) (cl R); rw [Nat.mul_comm] at this; omega
  have hval : ∀ j < N, ∀ t < cl R, (j ∈ U → P N R U (dv R j t) =
      Zc N R + Qo (oU N U).length (rk N U j) t) ∧ (j ∉ U → P N R U (dv R j t) =
      Zc N R - Qo (oV N U).length (rk N U j) t) := by
    intro j hj t ht
    rw [P_dv H ht]
    exact ⟨fun h => by rw [ite_eq_left h], fun h => by rw [ite_eq_right h]⟩
  have hside : ∀ j < N, ∀ t < cl R, (j ∈ U → Zc N R + 2 ≤ P N R U (dv R j t)) ∧
      (j ∉ U → P N R U (dv R j t) + 2 ≤ Zc N R) := by
    intro j hj t ht
    refine ⟨fun hjU => ?_, fun hjU => ?_⟩
    · rw [(hval j hj t ht).1 hjU]; have := Qo_ge_two (oU N U).length (rk N U j) t hnU; omega
    · rw [(hval j hj t ht).2 hjU]
      have := Qo_ge_two (oV N U).length (rk N U j) t hnV
      have := Qo_lt_Zc (N := N) oV_length_le (rk_lt_V hj hjU) ht
      omega
  rcases hdec v hv with rfl | ⟨j, hj, t, ht, rfl⟩ <;>
    rcases hdec w hw with rfl | ⟨j', hj', t', ht', rfl⟩
  · rfl
  · rw [P_zero] at h
    by_cases hU' : j' ∈ U
    · have := (hside j' hj' t' ht').1 hU'; omega
    · have := (hside j' hj' t' ht').2 hU'; omega
  · rw [P_zero] at h
    by_cases hU' : j ∈ U
    · have := (hside j hj t ht).1 hU'; omega
    · have := (hside j hj t ht).2 hU'; omega
  · by_cases hU1 : j ∈ U <;> by_cases hU2 : j' ∈ U
    · rw [(hval j hj t ht).1 hU1, (hval j' hj' t' ht').1 hU2] at h
      obtain ⟨hr, htt⟩ := Qo_inj (t := t) (t' := t') (rk_lt_U hj hU1) (rk_lt_U hj' hU2) (by omega)
      rw [rk_inj hj (by simp [hU1, hU2]) hr, htt]
    · have := (hside j hj t ht).1 hU1; have := (hside j' hj' t' ht').2 hU2; omega
    · have := (hside j hj t ht).2 hU1; have := (hside j' hj' t' ht').1 hU2; omega
    · rw [(hval j hj t ht).2 hU1, (hval j' hj' t' ht').2 hU2] at h
      have := Qo_lt_Zc (N := N) oV_length_le (rk_lt_V hj hU1) ht
      have := Qo_lt_Zc (N := N) oV_length_le (rk_lt_V hj' hU2) ht'
      obtain ⟨hr, htt⟩ := Qo_inj (t := t) (t' := t') (rk_lt_V hj hU1) (rk_lt_V hj' hU2) (by omega)
      rw [rk_inj hj (by simp [hU1, hU2]) hr, htt]

end Keys

/-! ### Values of the sort keys -/

variable {N R : ℕ} {a : ℕ → ℕ → ℕ} {b : ℕ → ℕ} {U : Finset ℕ}

section KeyValues

private theorem nS_le_nH : nS N R ≤ nH N R a b := by unfold nH; omega

private theorem key_spider {v : ℕ} (hv : v < nS N R) :
    key N R a b U v = Tk N R a b * (Gk N a b * P N R U v) + 0 := by
  unfold key; rw [ite_eq_left hv, Nat.add_zero]

private theorem key_mid (H : Hyp N R a b) {j s k : ℕ} (hj : j < N) (hs : s < cl R)
    (hk : k < wB a b) :
    key N R a b U (mid N R a b j s k) =
      Tk N R a b * (Gk N a b * P N R U (lft R U j s) + off a b j k 2) + 0 := by
  obtain ⟨d1, d2, d3⟩ := mid_decode H (j := j) hs hk
  unfold key keyM
  rw [ite_eq_right (by have := mid_ge (N := N) (R := R) (a := a) (b := b) j s k; omega),
    ite_eq_left (mid_lt hj hs hk), d1, d2, d3, Nat.add_zero]

/-- Sub-key offset inside `keyM` for the subdivision vertices of an edge (the low-order term modulo
`Tk` in `key_sub` is `x + 1`). -/
private def subIdx (x β : ℕ) : ℕ :=
  if nS N R ≤ ((hE N R a b).getD x (0, 0)).2 then
    (if dJ N R a b ((hE N R a b).getD x (0, 0)).2 ∈ U then β else 4 - β)
  else (if dJ N R a b ((hE N R a b).getD x (0, 0)).1 ∈ U then 3 + β else 1 - β)

/-- The mid vertex of an edge of `hE`. -/
private def subMid {N R : ℕ} {a : ℕ → ℕ → ℕ} {b : ℕ → ℕ} (x : ℕ) : ℕ :=
  if nS N R ≤ ((hE N R a b).getD x (0, 0)).2 then ((hE N R a b).getD x (0, 0)).2
  else ((hE N R a b).getD x (0, 0)).1

private theorem key_sub {x β : ℕ} (hβ : β < 2) :
    key N R a b U (nH N R a b + 2 * x + β) =
      Tk N R a b * keyM N R a b U (subMid (N := N) (R := R) (a := a) (b := b) x)
        (subIdx (N := N) (R := R) (a := a) (b := b) (U := U) x β) + (x + 1) := by
  have e1 : (nH N R a b + 2 * x + β - nH N R a b) / 2 = x := by omega
  have e2 : (nH N R a b + 2 * x + β - nH N R a b) % 2 = β := by omega
  have hS := nS_le_nH (N := N) (R := R) (a := a) (b := b)
  unfold key subMid subIdx
  rw [ite_eq_right (by omega), ite_eq_right (by omega), e1, e2]
  split_ifs <;> rfl

private theorem subIdx_inj {x β β' : ℕ} (hβ : β < 2) (hβ' : β' < 2)
    (h : subIdx (N := N) (R := R) (a := a) (b := b) (U := U) x β =
      subIdx (N := N) (R := R) (a := a) (b := b) (U := U) x β') : β = β' := by
  unfold subIdx at h
  split_ifs at h <;> omega

private theorem subIdx_lt (x β : ℕ) (hβ : β < 2) :
    subIdx (N := N) (R := R) (a := a) (b := b) (U := U) x β < 5 := by
  unfold subIdx; split_ifs <;> omega

/-- Description of the edge at index `x` of `hE`. -/
private theorem hE_get (H : Hyp N R a b) {x : ℕ} (hx : x < (hE N R a b).length) :
    ∃ j < N, ∃ s < cl R, ∃ k < wt a b j s,
      ((hE N R a b)[x] = (eu R j s, mid N R a b j s k) ∧
        subMid (N := N) (R := R) (a := a) (b := b) x = mid N R a b j s k ∧
        ∀ β, subIdx (N := N) (R := R) (a := a) (b := b) (U := U) x β =
          if j ∈ U then β else 4 - β) ∨
      ((hE N R a b)[x] = (mid N R a b j s k, ev R j s) ∧
        subMid (N := N) (R := R) (a := a) (b := b) x = mid N R a b j s k ∧
        ∀ β, subIdx (N := N) (R := R) (a := a) (b := b) (U := U) x β =
          if j ∈ U then 3 + β else 1 - β) := by
  obtain ⟨j, hj, s, hs, k, hk, h⟩ := mem_hE.mp (List.getElem_mem hx)
  have hkW : k < wB a b := lt_of_lt_of_le hk (wt_le H hj hs)
  obtain ⟨d1, -, -⟩ := mid_decode H (j := j) hs hkW
  have hget : (hE N R a b).getD x (0, 0) = (hE N R a b)[x] := List.getD_eq_getElem _ _ hx
  refine ⟨j, hj, s, hs, k, hk, ?_⟩
  rcases h with h | h
  · left
    have hge := mid_ge (N := N) (R := R) (a := a) (b := b) j s k
    refine ⟨h, ?_, fun β => ?_⟩
    · unfold subMid; rw [hget, h]; simp only; rw [ite_eq_left hge]
    · unfold subIdx; rw [hget, h]; simp only; rw [ite_eq_left hge, d1]
  · right
    have hlt : ¬ nS N R ≤ ev R j s := by
      have := dv_lt (R := R) hj hs; rw [ev_eq]; omega
    refine ⟨h, ?_, fun β => ?_⟩
    · unfold subMid; rw [hget, h]; simp only; rw [ite_eq_right hlt]
    · unfold subIdx; rw [hget, h]; simp only; rw [ite_eq_right hlt, d1]

private theorem keyM_mid (H : Hyp N R a b) {j s k i : ℕ} (hs : s < cl R) (hk : k < wB a b) :
    keyM N R a b U (mid N R a b j s k) i = Gk N a b * P N R U (lft R U j s) + off a b j k i := by
  obtain ⟨d1, d2, d3⟩ := mid_decode H (j := j) hs hk
  unfold keyM; rw [d1, d2, d3]

end KeyValues

/-! ### Monotone paths -/

variable {N R : ℕ} {a : ℕ → ℕ → ℕ} {b : ℕ → ℕ} {U : Finset ℕ}

private theorem Tk_pos : 0 < Tk N R a b := by unfold Tk; omega

private theorem lex_lt' {T h₁ h₂ : ℕ} (hT : 0 < T) (h : h₁ < h₂) : T * h₁ + 0 < T * h₂ + 0 := by
  have := Nat.mul_lt_mul_of_pos_left h hT; omega

section Backward

private theorem mono_unit (H : Hyp N R a b) (h0 : 0 ∈ U) (h1 : 1 ∉ U) {j s k : ℕ} (hj : j < N)
    (hs : s < cl R) (hk : k < wt a b j s) :
    (key N R a b U (eu R j s) < key N R a b U (mid N R a b j s k) ∧
      key N R a b U (mid N R a b j s k) < key N R a b U (ev R j s)) ∨
    (key N R a b U (ev R j s) < key N R a b U (mid N R a b j s k) ∧
      key N R a b U (mid N R a b j s k) < key N R a b U (eu R j s)) := by
  have hkW : k < wB a b := lt_of_lt_of_le hk (wt_le H hj hs)
  have hol := off_lt hj hkW (show 2 < 5 by omega)
  have hTk := Tk_pos (N := N) (R := R) (a := a) (b := b)
  have heu : eu R j s < nS N R := by
    have := eu_lt (N := N) (a := a) (b := b) hj hs
    rcases Nat.eq_zero_or_pos s with rfl | h
    · rw [eu_zero]; unfold nS; omega
    · rw [show s = (s - 1) + 1 by omega, eu_succ]; exact dv_lt hj (by omega)
  have hev : ev R j s < nS N R := by rw [ev_eq]; exact dv_lt hj hs
  rw [key_mid H hj hs hkW, key_spider heu, key_spider hev]
  obtain ⟨hR, hL⟩ := P_lft_lt H h0 h1 hj hs
  have hoff : 1 ≤ off a b j k 2 := by unfold off; omega
  by_cases hjU : j ∈ U
  · obtain ⟨hlt, hl⟩ := hR hjU
    rw [hl]
    left
    exact ⟨lex_lt' hTk (by omega), lex_lt' hTk (by
      have := lex_lt (T := Gk N a b) (l₂ := 0) hol hlt; omega)⟩
  · obtain ⟨hlt, hl⟩ := hL hjU
    rw [hl]
    right
    exact ⟨lex_lt' hTk (by omega), lex_lt' hTk (by
      have := lex_lt (T := Gk N a b) (l₂ := 0) hol hlt; omega)⟩

private theorem mono_sub (H : Hyp N R a b) (h0 : 0 ∈ U) (h1 : 1 ∉ U) {x : ℕ}
    (hx : x < (hE N R a b).length) :
    Mono4 (key N R a b U) (hE N R a b)[x].1 (nH N R a b + 2 * x) (nH N R a b + 2 * x + 1)
      (hE N R a b)[x].2 := by
  obtain ⟨j, hj, s, hs, k, hk, hcase⟩ := hE_get (U := U) H hx
  have hkW : k < wB a b := lt_of_lt_of_le hk (wt_le H hj hs)
  have hTk := Tk_pos (N := N) (R := R) (a := a) (b := b)
  have hx1 : x + 1 < Tk N R a b := by unfold Tk; omega
  have heu : eu R j s < nS N R := by
    rcases Nat.eq_zero_or_pos s with rfl | h
    · rw [eu_zero]; unfold nS; omega
    · rw [show s = (s - 1) + 1 by omega, eu_succ]; exact dv_lt hj (by omega)
  have hev : ev R j s < nS N R := by rw [ev_eq]; exact dv_lt hj hs
  have k0 := key_sub (N := N) (R := R) (a := a) (b := b) (U := U) (x := x) (β := 0) (by omega)
  have k1 := key_sub (N := N) (R := R) (a := a) (b := b) (U := U) (x := x) (β := 1) (by omega)
  rw [Nat.add_zero] at k0
  obtain ⟨hR, hL⟩ := P_lft_lt H h0 h1 hj hs
  have hol : ∀ i < 5, off a b j k i < Gk N a b := fun i hi => off_lt hj hkW hi
  have hos : ∀ i, off a b j k (i + 1) = off a b j k i + 1 := fun i => by unfold off; omega
  have h10 : off a b j k 1 = off a b j k 0 + 1 := hos 0
  have h21 : off a b j k 2 = off a b j k 1 + 1 := hos 1
  have h32 : off a b j k 3 = off a b j k 2 + 1 := hos 2
  have h43 : off a b j k 4 = off a b j k 3 + 1 := hos 3
  have hpos : 1 ≤ off a b j k 0 := by unfold off; omega
  unfold Mono4
  rcases hcase with ⟨he, hm, hi⟩ | ⟨he, hm, hi⟩
  · rw [he, k0, k1, hm, hi, hi, keyM_mid H hs hkW, keyM_mid H hs hkW]
    simp only
    rw [key_spider heu, key_mid H hj hs hkW]
    by_cases hjU : j ∈ U
    · obtain ⟨hlt, hl⟩ := hR hjU
      simp only [hjU, ↓reduceIte, hl]
      left
      refine ⟨lex_lt (by omega) (by omega), lex_lt hx1 (by omega), lex_lt hx1 (by omega)⟩
    · obtain ⟨hlt, hl⟩ := hL hjU
      simp only [hjU, ↓reduceIte, hl, Nat.reduceSub]
      right
      refine ⟨lex_lt (by omega) (by omega), lex_lt hx1 (by omega), lex_lt hx1 ?_⟩
      have := lex_lt (T := Gk N a b) (l₂ := 0) (hol 4 (by omega)) hlt
      omega
  · rw [he, k0, k1, hm, hi, hi, keyM_mid H hs hkW, keyM_mid H hs hkW]
    simp only
    rw [key_spider hev, key_mid H hj hs hkW]
    by_cases hjU : j ∈ U
    · obtain ⟨hlt, hl⟩ := hR hjU
      simp only [hjU, ↓reduceIte, hl, Nat.reduceAdd]
      left
      refine ⟨lex_lt (by omega) (by omega), lex_lt hx1 (by omega), lex_lt hx1 ?_⟩
      have := lex_lt (T := Gk N a b) (l₂ := 0) (hol 4 (by omega)) hlt
      omega
    · obtain ⟨hlt, hl⟩ := hL hjU
      simp only [hjU, ↓reduceIte, hl, Nat.reduceSub]
      right
      refine ⟨lex_lt (by omega) (by omega), lex_lt hx1 (by omega), lex_lt hx1 (by omega)⟩

end Backward

/-! ### From a set of columns to a layout -/

variable {N R : ℕ} {a : ℕ → ℕ → ℕ} {b : ℕ → ℕ} {U : Finset ℕ}

private theorem lft_lt {j s : ℕ} (hj : j < N) (hs : s < cl R) : lft R U j s < nS N R := by
  unfold lft
  split_ifs
  · rcases Nat.eq_zero_or_pos s with rfl | h
    · rw [eu_zero]; unfold nS; omega
    · rw [show s = (s - 1) + 1 by omega, eu_succ]; exact dv_lt hj (by omega)
  · rw [ev_eq]; exact dv_lt hj hs

/-- Every mid vertex is `mid j s k` for some position. -/
private theorem mid_cover (H : Hyp N R a b) {v : ℕ} (h1v : nS N R ≤ v) (h2v : v < nH N R a b) :
    ∃ j < N, ∃ s < cl R, ∃ k < wB a b, v = mid N R a b j s k := by
  have hW := wB_pos H
  have hc := cl_pos H
  obtain ⟨e, he_def⟩ : ∃ e, e = (v - nS N R) / wB a b := ⟨_, rfl⟩
  have he : e < N * cl R := by
    rw [he_def]
    refine (Nat.div_lt_iff_lt_mul (by omega)).mpr ?_
    unfold nH at h2v; omega
  refine ⟨e / cl R, (Nat.div_lt_iff_lt_mul (by omega)).mpr he, e % cl R, Nat.mod_lt _ (by omega),
    (v - nS N R) % wB a b, Nat.mod_lt _ (by omega), ?_⟩
  unfold mid
  have h3 : e / cl R * cl R + e % cl R = e := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have h4 : e * wB a b + (v - nS N R) % wB a b = v - nS N R := by
    rw [he_def, Nat.mul_comm]; exact Nat.div_add_mod _ _
  rw [h3]
  omega

section Backward2

private theorem key_inj (H : Hyp N R a b) (h0 : 0 ∈ U) (h1 : 1 ∉ U) {v w : ℕ}
    (hv : v < (inst N R a b).1) (hw : w < (inst N R a b).1)
    (h : key N R a b U v = key N R a b U w) : v = w := by
  have hS := nS_le_nH (N := N) (R := R) (a := a) (b := b)
  have hTk := Tk_pos (N := N) (R := R) (a := a) (b := b)
  have hG : 0 < Gk N a b := by unfold Gk; omega
  -- the three kinds of vertices
  have kind : ∀ v < (inst N R a b).1, (v < nS N R) ∨
      (∃ j < N, ∃ s < cl R, ∃ k < wB a b, v = mid N R a b j s k) ∨
      (∃ x < (hE N R a b).length, ∃ β < 2, v = nH N R a b + 2 * x + β) := by
    intro v hv
    by_cases h1v : v < nS N R
    · exact Or.inl h1v
    by_cases h2v : v < nH N R a b
    · exact Or.inr (Or.inl (mid_cover H (by omega) h2v))
    · right; right
      refine ⟨(v - nH N R a b) / 2, ?_, (v - nH N R a b) % 2, Nat.mod_lt _ (by omega), ?_⟩
      · unfold inst at hv; simp only at hv; omega
      · omega
  -- keys of mid and subdivision vertices
  have hsubkey : ∀ x < (hE N R a b).length, ∀ β < 2, ∃ j < N, ∃ s < cl R, ∃ k < wB a b,
      key N R a b U (nH N R a b + 2 * x + β) = Tk N R a b * (Gk N a b * P N R U (lft R U j s) +
        off a b j k (subIdx (N := N) (R := R) (a := a) (b := b) (U := U) x β)) + (x + 1) := by
    intro x hx β hβ
    obtain ⟨j, hj, s, hs, k, hk, hcase⟩ := hE_get (U := U) H hx
    have hkW : k < wB a b := lt_of_lt_of_le hk (wt_le H hj hs)
    refine ⟨j, hj, s, hs, k, hkW, ?_⟩
    rw [key_sub hβ]
    rcases hcase with ⟨_, hm, _⟩ | ⟨_, hm, _⟩ <;> rw [hm, keyM_mid H hs hkW]
  have hoff_pos : ∀ j k i, 1 ≤ off a b j k i := fun j k i => by unfold off; omega
  rcases kind v hv with hv' | ⟨j, hj, s, hs, k, hk, rfl⟩ | ⟨x, hx, β, hβ, rfl⟩ <;>
    rcases kind w hw with hw' | ⟨j', hj', s', hs', k', hk', rfl⟩ | ⟨x', hx', β', hβ', rfl⟩
  · rw [key_spider hv', key_spider hw'] at h
    have h2 := (lex_eq hTk hTk h).1
    have h3 := (lex_eq (T := Gk N a b) (l₁ := 0) (l₂ := 0) hG hG (by omega)).1
    exact P_spider_inj H h0 h1 hv' hw' h3
  · rw [key_spider hv', key_mid H hj' hs' hk'] at h
    have h2 := (lex_eq hTk hTk h).1
    have h3 := (lex_eq (T := Gk N a b) (l₁ := 0) hG (off_lt (i := 2) hj' hk' (by omega))
      (by omega)).2
    have := hoff_pos j' k' 2; omega
  · obtain ⟨j', hj', s', hs', k', hk', hk2⟩ := hsubkey x' hx' β' hβ'
    rw [key_spider hv', hk2] at h
    have := (lex_eq hTk (by unfold Tk; omega) h).2; omega
  · rw [key_spider hw', key_mid H hj hs hk] at h
    have h2 := (lex_eq hTk hTk h).1
    have h3 := (lex_eq (T := Gk N a b) (l₂ := 0) (off_lt (i := 2) hj hk (by omega)) hG
      (by omega)).2
    have := hoff_pos j k 2; omega
  · rw [key_mid H hj hs hk, key_mid H hj' hs' hk'] at h
    have h2 := (lex_eq hTk hTk h).1
    obtain ⟨h3, h4⟩ := lex_eq (off_lt (i := 2) hj hk (by omega))
      (off_lt (i := 2) hj' hk' (by omega)) h2
    obtain ⟨hjj, hkk, -⟩ := off_inj hk hk' (by omega) (by omega) h4
    subst hjj; subst hkk
    have := lft_inj H hs hs' (P_spider_inj H h0 h1 (lft_lt hj hs)
      (lft_lt hj hs') h3)
    rw [this]
  · obtain ⟨j', hj', s', hs', k', hk', hk2⟩ := hsubkey x' hx' β' hβ'
    rw [key_mid H hj hs hk, hk2] at h
    have := (lex_eq hTk (by unfold Tk; omega) h).2; omega
  · obtain ⟨j, hj, s, hs, k, hk, hk2⟩ := hsubkey x hx β hβ
    rw [key_spider hw', hk2] at h
    have := (lex_eq (by unfold Tk; omega) hTk h).2; omega
  · obtain ⟨j, hj, s, hs, k, hk, hk2⟩ := hsubkey x hx β hβ
    rw [key_mid H hj' hs' hk', hk2] at h
    have := (lex_eq (by unfold Tk; omega) hTk h).2; omega
  · obtain ⟨j, hj, s, hs, k, hk, hk2⟩ := hsubkey x hx β hβ
    obtain ⟨j', hj', s', hs', k', hk', hk3⟩ := hsubkey x' hx' β' hβ'
    rw [hk2, hk3] at h
    obtain ⟨h2, h3⟩ := lex_eq (by unfold Tk; omega) (by unfold Tk; omega) h
    have hxx : x = x' := by omega
    subst hxx
    have hi := subIdx_lt (N := N) (R := R) (a := a) (b := b) (U := U) x β hβ
    have hi' := subIdx_lt (N := N) (R := R) (a := a) (b := b) (U := U) x β' hβ'
    obtain ⟨-, h4⟩ := lex_eq (off_lt hj hk hi) (off_lt hj' hk' hi') h2
    obtain ⟨-, -, h5⟩ := off_inj hk hk' hi hi' h4
    rw [subIdx_inj hβ hβ' h5]

private theorem backward (H : Hyp N R a b) (h0 : 0 ∈ U) (h1 : 1 ∉ U)
    (hU : U ⊆ range N) (hbal : ∀ i < R, ∑ j ∈ U, a i j = b i) :
    MinimumCutLinearArrangementFeasible (inst N R a b) := by
  have hS := nS_le_nH (N := N) (R := R) (a := a) (b := b)
  -- endpoints of the edges
  have hHE : ∀ e ∈ hE N R a b, e.1 < nH N R a b ∧ e.2 < nH N R a b := by
    intro e he
    obtain ⟨j, hj, s, hs, k, hk, h⟩ := mem_hE.mp he
    have hkW : k < wB a b := lt_of_lt_of_le hk (wt_le H hj hs)
    have h1' := mid_lt hj hs hkW
    have h2' : eu R j s < nS N R := by
      rcases Nat.eq_zero_or_pos s with rfl | h'
      · rw [eu_zero]; unfold nS; omega
      · rw [show s = (s - 1) + 1 by omega, eu_succ]; exact dv_lt hj (by omega)
    have h3' : ev R j s < nS N R := by rw [ev_eq]; exact dv_lt hj hs
    rcases h with rfl | rfl <;> exact ⟨by simp only; omega, by simp only; omega⟩
  have hes : ∀ e ∈ (inst N R a b).2.1, e.1 < (inst N R a b).1 ∧ e.2 < (inst N R a b).1 := by
    intro e he
    simp only [inst] at he ⊢
    rw [twoSub_eq] at he
    obtain ⟨p, hp, hep⟩ := List.mem_flatMap.mp he
    obtain ⟨hx, hpe⟩ := List.mem_zipIdx' (show (p.1, p.2) ∈ (hE N R a b).zipIdx from hp)
    have hb := hHE _ (List.getElem_mem hx)
    rw [← hpe] at hb
    simp only [sub3, List.mem_cons, List.not_mem_nil, or_false] at hep
    rcases hep with rfl | rfl | rfl <;> exact ⟨by simp only; omega, by simp only; omega⟩
  refine keys_feasible _ _ _ (key N R a b U) (fun v hv w hw h => key_inj H h0 h1 hv hw h)
    hes fun θ => ?_
  rw [cross_twoSub_eq _ θ _ _ (fun x hx => mono_sub H h0 h1 hx),
    hE_cross_eq N R a b _ θ (fun j hj s hs k hk => mono_unit H h0 h1 hj hs hk)]
  refine le_trans (le_of_eq ?_) (spider_bound H hU h0 h1 hbal (θ / (Tk N R a b * Gk N a b)))
  unfold spiderCross
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun s hs => ?_
  have hj' := mem_range.mp hj
  have hs' := mem_range.mp hs
  have heu : eu R j s < nS N R := by
    rcases Nat.eq_zero_or_pos s with rfl | h'
    · rw [eu_zero]; unfold nS; omega
    · rw [show s = (s - 1) + 1 by omega, eu_succ]; exact dv_lt hj' (by omega)
  have hev : ev R j s < nS N R := by rw [ev_eq]; exact dv_lt hj' hs'
  have hD : 0 < Tk N R a b * Gk N a b := Nat.mul_pos Tk_pos (by unfold Gk; omega)
  have hiff : Sep (key N R a b U) θ (eu R j s) (ev R j s) ↔
      Sep (P N R U) (θ / (Tk N R a b * Gk N a b)) (eu R j s) (ev R j s) := by
    unfold Sep
    rw [key_spider heu, key_spider hev, Nat.add_zero, Nat.add_zero, ← Nat.mul_assoc,
      ← Nat.mul_assoc]
    simp only [Nat.le_div_iff_mul_le hD, Nat.div_lt_iff_lt_mul hD,
      Nat.mul_comm _ (Tk N R a b * Gk N a b)]
  by_cases hc : Sep (P N R U) (θ / (Tk N R a b * Gk N a b)) (eu R j s) (ev R j s)
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]

end Backward2

/-! ### Level drawings -/

private theorem seg_symm (p q : ℝ × ℝ) : Segment p q = Segment q p := by
  ext z
  constructor <;>
  · rintro ⟨t, h0, h1, hx, hy⟩
    exact ⟨1 - t, by linarith, by linarith, by rw [hx]; ring, by rw [hy]; ring⟩

/-- Two distinct segments, each joining a point on `y = ℓ` to a point on `y = ℓ + 1`,
meet only at common endpoints when their endpoints are ordered consistently. -/
private theorem level_cross (P Q P' Q' : ℝ × ℝ) (ℓ ℓ' : ℕ) (hP : P.2 = ℓ) (hQ : Q.2 = ℓ + 1)
    (hP' : P'.2 = ℓ') (hQ' : Q'.2 = ℓ' + 1)
    (hnc : ℓ = ℓ' → (P.1 ≤ P'.1 ∧ Q.1 ≤ Q'.1) ∨ (P'.1 ≤ P.1 ∧ Q'.1 ≤ Q.1))
    (hne : P ≠ P' ∨ Q ≠ Q') :
    Segment P Q ∩ Segment P' Q' ⊆ ({P, Q} : Set (ℝ × ℝ)) ∩ {P', Q'} := by
  rintro z ⟨⟨t, ht0, ht1, hx, hy⟩, ⟨t', ht0', ht1', hx', hy'⟩⟩
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [hP, hQ] at hy
  rw [hP', hQ'] at hy'
  have hzP : t = 0 → z = P := fun h => Prod.ext (by rw [hx, h]; ring) (by rw [hy, h, hP]; ring)
  have hzQ : t = 1 → z = Q := fun h => Prod.ext (by rw [hx, h]; ring) (by rw [hy, h, hQ]; ring)
  have hzP' : t' = 0 → z = P' :=
    fun h => Prod.ext (by rw [hx', h]; ring) (by rw [hy', h, hP']; ring)
  have hzQ' : t' = 1 → z = Q' :=
    fun h => Prod.ext (by rw [hx', h]; ring) (by rw [hy', h, hQ']; ring)
  rcases lt_trichotomy ℓ ℓ' with h | h | h
  · have h1 : (ℓ : ℝ) + 1 ≤ ℓ' := by exact_mod_cast h
    have e1 : t = 1 := by linarith
    have e2 : t' = 0 := by linarith
    exact ⟨Or.inr (hzQ e1), Or.inl (hzP' e2)⟩
  · subst h
    have htt : t = t' := by linarith
    subst htt
    have hPy : P.2 = P'.2 := by rw [hP, hP']
    have hQy : Q.2 = Q'.2 := by rw [hQ, hQ']
    have key : ∀ A B A' B' : ℝ, A ≤ A' → B ≤ B' →
        A + t * (B - A) = A' + t * (B' - A') → (1 - t) * (A' - A) = 0 ∧ t * (B' - B) = 0 := by
      intro A B A' B' h1 h2 h3
      have u1 : 0 ≤ (1 - t) * (A' - A) := mul_nonneg (by linarith) (by linarith)
      have u2 : 0 ≤ t * (B' - B) := mul_nonneg ht0 (by linarith)
      constructor <;> nlinarith
    have hxx : P.1 + t * (Q.1 - P.1) = P'.1 + t * (Q'.1 - P'.1) := by rw [← hx, ← hx']
    have fin : ∀ A B A' B' : ℝ, (1 - t) * (A' - A) = 0 → t * (B' - B) = 0 →
        (A = A' → P = P') → (B = B' → Q = Q') → (P = P' → Q ≠ Q') →
        (z = P ∨ z = Q) ∧ (z = P' ∨ z = Q') := by
      intro A B A' B' h1 h2 hA hB hPQ
      by_cases hAA : A = A'
      · have hPP := hA hAA
        have hBB : B ≠ B' := fun hb => hPQ hPP (hB hb)
        have : t = 0 := by
          rcases mul_eq_zero.mp h2 with h | h
          · exact h
          · exact absurd (by linarith) hBB
        exact ⟨Or.inl (hzP this), Or.inl (by rw [hzP this, hPP])⟩
      · have : t = 1 := by
          rcases mul_eq_zero.mp h1 with h | h
          · linarith
          · exact absurd (by linarith) hAA
        rw [this, one_mul] at h2
        have hQQ := hB (by linarith)
        exact ⟨Or.inr (hzQ this), Or.inr (by rw [hzQ this, hQQ])⟩
    have hA : P.1 = P'.1 → P = P' := fun h => Prod.ext h hPy
    have hB : Q.1 = Q'.1 → Q = Q' := fun h => Prod.ext h hQy
    have hPQ : P = P' → Q ≠ Q' := fun h => by
      rcases hne with h' | h'
      · exact absurd h h'
      · exact h'
    rcases hnc rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨k1, k2⟩ := key _ _ _ _ h1 h2 hxx
      exact fin _ _ _ _ k1 k2 hA hB hPQ
    · obtain ⟨k1, k2⟩ := key _ _ _ _ h1 h2 hxx.symm
      have := fin _ _ _ _ k1 k2 (fun h => hA h.symm) (fun h => hB h.symm) hPQ
      exact this
  · have h1 : (ℓ' : ℝ) + 1 ≤ ℓ := by exact_mod_cast h
    have e1 : t = 0 := by linarith
    have e2 : t' = 1 := by linarith
    exact ⟨Or.inl (hzP e1), Or.inr (hzQ' e2)⟩

/-- A drawing on integer levels, every edge going up one level, with consistently ordered
edges between equal levels, is crossing-free. -/
private theorem level_planar (n : ℕ) (es : List (ℕ × ℕ)) (gx gy : ℕ → ℕ)
    (hinj : ∀ v < n, ∀ w < n, gx v = gx w → gy v = gy w → v = w)
    (hup : ∀ e ∈ es, gy e.2 = gy e.1 + 1)
    (hnc : ∀ e ∈ es, ∀ e' ∈ es, gy e.1 = gy e'.1 →
      (gx e.1 ≤ gx e'.1 ∧ gx e.2 ≤ gx e'.2) ∨ (gx e'.1 ≤ gx e.1 ∧ gx e'.2 ≤ gx e.2)) :
    IsPlanar (edgeGraph n es) := by
  right
  set f : Fin n → ℝ × ℝ := fun v => ((gx v : ℝ), (gy v : ℝ)) with hf
  have finj : Function.Injective f := by
    intro v w h
    simp only [hf, Prod.mk.injEq, Nat.cast_inj] at h
    exact Fin.ext (hinj v v.2 w w.2 h.1 h.2)
  refine ⟨f, finj, fun v w h => fun h' => h.ne (finj h'), ?_⟩
  -- an adjacency comes from an oriented edge of the list
  have hor : ∀ v w : Fin n, (edgeGraph n es).Adj v w → ∃ p q : Fin n,
      ((p : ℕ), (q : ℕ)) ∈ es ∧ ((p = v ∧ q = w) ∨ (p = w ∧ q = v)) := by
    intro v w h
    rcases ((SimpleGraph.fromRel_adj _ v w).mp h).2 with h | h
    · exact ⟨v, w, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨w, v, h, Or.inr ⟨rfl, rfl⟩⟩
  have hcore : ∀ p q p' q' : Fin n, ((p : ℕ), (q : ℕ)) ∈ es → ((p' : ℕ), (q' : ℕ)) ∈ es →
      ({p, q} : Set (Fin n)) ≠ {p', q'} →
      Segment (f p) (f q) ∩ Segment (f p') (f q') ⊆ ({f p, f q} : Set (ℝ × ℝ)) ∩ {f p', f q'} := by
    intro p q p' q' he he' hne
    have h1 := hup _ he
    have h2 := hup _ he'
    simp only at h1 h2
    refine level_cross (f p) (f q) (f p') (f q') (gy p) (gy p') rfl ?_ rfl ?_ ?_ ?_
    · simp only [hf]; rw [h1]; push_cast; ring
    · simp only [hf]; rw [h2]; push_cast; ring
    · intro hl
      have hl' : gy p = gy p' := hl
      rcases hnc _ he _ he' hl' with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · left; exact ⟨by simp only [hf]; exact_mod_cast k1, by simp only [hf]; exact_mod_cast k2⟩
      · right; exact ⟨by simp only [hf]; exact_mod_cast k1, by simp only [hf]; exact_mod_cast k2⟩
    · by_contra hc
      push Not at hc
      apply hne
      rw [finj hc.1, finj hc.2]
  intro v w x y hvw hxy hne
  obtain ⟨p, q, he, hpq⟩ := hor v w hvw
  obtain ⟨p', q', he', hpq'⟩ := hor x y hxy
  have hs1 : Segment (f v) (f w) = Segment (f p) (f q) ∧
      ({f v, f w} : Set (ℝ × ℝ)) = {f p, f q} ∧ ({v, w} : Set (Fin n)) = {p, q} := by
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨seg_symm _ _, Set.pair_comm _ _, Set.pair_comm _ _⟩
  have hs2 : Segment (f x) (f y) = Segment (f p') (f q') ∧
      ({f x, f y} : Set (ℝ × ℝ)) = {f p', f q'} ∧ ({x, y} : Set (Fin n)) = {p', q'} := by
    rcases hpq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨seg_symm _ _, Set.pair_comm _ _, Set.pair_comm _ _⟩
  rw [hs1.1, hs1.2.1, hs2.1, hs2.2.1]
  rw [hs1.2.2, hs2.2.2] at hne
  exact hcore p q p' q' he he' hne

section Subdiv

variable (m : ℕ) (es : List (ℕ × ℕ)) (X L : ℕ → ℕ)

/-- Abscissa of the drawing of the 2-subdivision (scaled by 3). -/
private def sgx (m : ℕ) (es : List (ℕ × ℕ)) (X : ℕ → ℕ) (v : ℕ) : ℕ :=
  if v < m then 3 * X v else
    if (v - m) % 2 = 0 then
      2 * X (es.getD ((v - m) / 2) (0, 0)).1 + X (es.getD ((v - m) / 2) (0, 0)).2
    else X (es.getD ((v - m) / 2) (0, 0)).1 + 2 * X (es.getD ((v - m) / 2) (0, 0)).2

/-- Level of the drawing of the 2-subdivision (scaled by 3). -/
private def sgy (v : ℕ) : ℕ :=
  if v < m then 3 * L v else 3 * L (es.getD ((v - m) / 2) (0, 0)).1 + 1 + (v - m) % 2

variable {m es X L}

private theorem sgx_V {v : ℕ} (hv : v < m) : sgx m es X v = 3 * X v := by
  unfold sgx; simp only [hv, ↓reduceIte]

private theorem sgy_V {v : ℕ} (hv : v < m) : sgy m es L v = 3 * L v := by
  unfold sgy; simp only [hv, ↓reduceIte]

private theorem sgx_A {i : ℕ} (hi : i < es.length) :
    sgx m es X (m + 2 * i) = 2 * X es[i].1 + X es[i].2 := by
  have e0 : ¬ (m + 2 * i < m) := by omega
  have e1 : (m + 2 * i - m) / 2 = i := by omega
  have e2 : (m + 2 * i - m) % 2 = 0 := by omega
  unfold sgx
  simp only [e0, e1, e2, ↓reduceIte, List.getD_eq_getElem _ _ hi]

private theorem sgy_A {i : ℕ} (hi : i < es.length) :
    sgy m es L (m + 2 * i) = 3 * L es[i].1 + 1 := by
  have e0 : ¬ (m + 2 * i < m) := by omega
  have e1 : (m + 2 * i - m) / 2 = i := by omega
  have e2 : (m + 2 * i - m) % 2 = 0 := by omega
  unfold sgy
  simp only [e0, e1, e2, ↓reduceIte, List.getD_eq_getElem _ _ hi, Nat.add_zero]

private theorem sgx_B {i : ℕ} (hi : i < es.length) :
    sgx m es X (m + 2 * i + 1) = X es[i].1 + 2 * X es[i].2 := by
  have e0 : ¬ (m + 2 * i + 1 < m) := by omega
  have e1 : (m + 2 * i + 1 - m) / 2 = i := by omega
  have e2 : ¬ ((m + 2 * i + 1 - m) % 2 = 0) := by omega
  unfold sgx
  simp only [e0, e1, e2, ↓reduceIte, List.getD_eq_getElem _ _ hi]

private theorem sgy_B {i : ℕ} (hi : i < es.length) :
    sgy m es L (m + 2 * i + 1) = 3 * L es[i].1 + 2 := by
  have e0 : ¬ (m + 2 * i + 1 < m) := by omega
  have e1 : (m + 2 * i + 1 - m) / 2 = i := by omega
  have e2 : (m + 2 * i + 1 - m) % 2 = 1 := by omega
  unfold sgy
  simp only [e0, e1, e2, ↓reduceIte, List.getD_eq_getElem _ _ hi]

private theorem mem_twoSub {x : ℕ × ℕ} (h : x ∈ twoSubdivisionEdges m es) :
    ∃ i, ∃ hi : i < es.length, x = (es[i].1, m + 2 * i) ∨ x = (m + 2 * i, m + 2 * i + 1) ∨
      x = (m + 2 * i + 1, es[i].2) := by
  rw [twoSub_eq, List.mem_flatMap] at h
  obtain ⟨⟨e, i⟩, hm, hx⟩ := h
  rw [List.mem_zipIdx_iff_getElem?] at hm
  simp only at hm
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hm
  refine ⟨i, hi, ?_⟩
  simp only [sub3, List.mem_cons, List.not_mem_nil, or_false] at hx
  rw [he]
  exact hx

private theorem subdiv_level
    (hinj : ∀ v < m, ∀ w < m, X v = X w → L v = L w → v = w)
    (hlt : ∀ e ∈ es, e.1 < m ∧ e.2 < m)
    (hup : ∀ e ∈ es, L e.2 = L e.1 + 1)
    (hnc : ∀ e ∈ es, ∀ e' ∈ es, L e.1 = L e'.1 →
      (X e.1 ≤ X e'.1 ∧ X e.2 ≤ X e'.2) ∨ (X e'.1 ≤ X e.1 ∧ X e'.2 ≤ X e.2))
    (hnd : es.Nodup) :
    IsPlanar (edgeGraph (m + 2 * es.length) (twoSubdivisionEdges m es)) := by
  refine level_planar _ _ (sgx m es X) (sgy m es L) ?_ ?_ ?_
  · -- injectivity
    have hdec : ∀ v < m + 2 * es.length, v < m ∨
        ∃ i, ∃ hi : i < es.length, v = m + 2 * i ∨ v = m + 2 * i + 1 := by
      intro v hv
      by_cases h : v < m
      · exact Or.inl h
      · right
        refine ⟨(v - m) / 2, by omega, by omega⟩
    have hsame : ∀ i i' (hi : i < es.length) (hi' : i' < es.length),
        L es[i].1 = L es[i'].1 → X es[i].1 = X es[i'].1 → X es[i].2 = X es[i'].2 → i = i' := by
      intro i i' hi hi' h1 h2 h3
      have m1 := List.getElem_mem hi
      have m2 := List.getElem_mem hi'
      have u1 := hup _ m1
      have u2 := hup _ m2
      have a1 := hinj _ (hlt _ m1).1 _ (hlt _ m2).1 h2 h1
      have a2 := hinj _ (hlt _ m1).2 _ (hlt _ m2).2 h3 (by omega)
      exact (hnd.getElem_inj_iff).mp (Prod.ext a1 a2)
    intro v hv w hw hx hy
    rcases hdec v hv with hv' | ⟨i, hi, rfl | rfl⟩ <;>
      rcases hdec w hw with hw' | ⟨i', hi', rfl | rfl⟩
    · rw [sgx_V hv', sgx_V hw'] at hx
      rw [sgy_V hv', sgy_V hw'] at hy
      exact hinj v hv' w hw' (by omega) (by omega)
    · rw [sgy_V hv', sgy_A hi'] at hy; omega
    · rw [sgy_V hv', sgy_B hi'] at hy; omega
    · rw [sgy_V hw', sgy_A hi] at hy; omega
    · rw [sgx_A hi, sgx_A hi'] at hx
      rw [sgy_A hi, sgy_A hi'] at hy
      have := hnc _ (List.getElem_mem hi) _ (List.getElem_mem hi') (by omega)
      rw [hsame i i' hi hi' (by omega) (by omega) (by omega)]
    · rw [sgy_A hi, sgy_B hi'] at hy; omega
    · rw [sgy_V hw', sgy_B hi] at hy; omega
    · rw [sgy_B hi, sgy_A hi'] at hy; omega
    · rw [sgx_B hi, sgx_B hi'] at hx
      rw [sgy_B hi, sgy_B hi'] at hy
      have := hnc _ (List.getElem_mem hi) _ (List.getElem_mem hi') (by omega)
      rw [hsame i i' hi hi' (by omega) (by omega) (by omega)]
  · -- every edge goes up one level
    intro x hx
    obtain ⟨i, hi, rfl | rfl | rfl⟩ := mem_twoSub hx
    · have h1 := hlt _ (List.getElem_mem hi)
      simp only [sgy_V h1.1, sgy_A hi]
    · simp only [sgy_A hi, sgy_B hi]
    · have h1 := hlt _ (List.getElem_mem hi)
      have h2 := hup _ (List.getElem_mem hi)
      simp only [sgy_V h1.2, sgy_B hi]
      omega
  · -- consistent order
    intro x hx x' hx' hxy
    obtain ⟨i, hi, rfl | rfl | rfl⟩ := mem_twoSub hx <;>
      obtain ⟨i', hi', rfl | rfl | rfl⟩ := mem_twoSub hx' <;>
      have h1 := hlt _ (List.getElem_mem hi) <;>
      have h2 := hlt _ (List.getElem_mem hi') <;>
      simp only [sgx_V h1.1, sgy_V h1.1, sgx_V h1.2, sgx_V h2.1, sgy_V h2.1, sgx_V h2.2,
        sgx_A hi, sgy_A hi, sgx_B hi, sgy_B hi, sgx_A hi', sgy_A hi', sgx_B hi',
        sgy_B hi'] at hxy ⊢ <;>
      first
      | omega
      | (have := hnc _ (List.getElem_mem hi) _ (List.getElem_mem hi') (by omega); omega)

end Subdiv

/-! ### A level drawing of the subdivided spider -/

variable {N R : ℕ} {a : ℕ → ℕ → ℕ} {b : ℕ → ℕ}

section Draw

variable (N R a b)

/-- Abscissa of a vertex of `edgeGraph (nH N R a b) (hE N R a b)`: chain `j` sits at
`j * (wB + 1)`, the `k`-th mid vertex of a spider edge of chain `j` at `j * (wB + 1) + k + 1`. -/
private def Xc (N R : ℕ) (a : ℕ → ℕ → ℕ) (b : ℕ → ℕ) (v : ℕ) : ℕ :=
  if v < nS N R then (if v = 0 then 0 else (v - 1) / cl R * (wB a b + 1))
  else dJ N R a b v * (wB a b + 1) + dK N R a b v + 1

/-- Level of a vertex: the center at `0`, `dv j t` at `2 t + 2`, mid vertices of position `s`
at `2 s + 1`. -/
private def Lc (N R : ℕ) (a : ℕ → ℕ → ℕ) (b : ℕ → ℕ) (v : ℕ) : ℕ :=
  if v < nS N R then (if v = 0 then 0 else 2 * ((v - 1) % cl R) + 2)
  else 2 * dS N R a b v + 1

/-- The mid vertex of an edge of `hE`. -/
private def midOf (e : ℕ × ℕ) : ℕ := if nS N R ≤ e.1 then e.1 else e.2

end Draw

private theorem nS_pos : 0 < nS N R := by unfold nS; omega

private theorem nS_le_nH_B : nS N R ≤ nH N R a b := by unfold nH; omega

private theorem eu_lt_nS {j s : ℕ} (hj : j < N) (hs : s < cl R) : eu R j s < nS N R := by
  rcases Nat.eq_zero_or_pos s with rfl | h
  · rw [eu_zero]; exact nS_pos
  · rw [show s = (s - 1) + 1 by omega, eu_succ]; exact dv_lt hj (by omega)

private theorem dv_recon {v : ℕ} (hv : v ≠ 0) : v = dv R ((v - 1) / cl R) ((v - 1) % cl R) := by
  unfold dv
  have := Nat.div_add_mod' (v - 1) (cl R)
  omega

private theorem mid_recon {v : ℕ} (hv : nS N R ≤ v) :
    v = mid N R a b (dJ N R a b v) (dS N R a b v) (dK N R a b v) := by
  unfold mid dJ dS dK
  rw [Nat.div_add_mod']
  have := Nat.div_add_mod' (v - nS N R) (wB a b)
  omega

private theorem Xc_zero : Xc N R a b 0 = 0 := by unfold Xc; simp [nS_pos]

private theorem Lc_zero : Lc N R a b 0 = 0 := by unfold Lc; simp [nS_pos]

private theorem dv_sub (H : Hyp N R a b) {j t : ℕ} (ht : t < cl R) :
    (dv R j t - 1) / cl R = j ∧ (dv R j t - 1) % cl R = t := by
  have hc := cl_pos H
  have e : dv R j t - 1 = t + j * cl R := by unfold dv; omega
  rw [e]
  constructor
  · rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ht, Nat.zero_add]
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]

private theorem Xc_dv (H : Hyp N R a b) {j t : ℕ} (hj : j < N) (ht : t < cl R) :
    Xc N R a b (dv R j t) = j * (wB a b + 1) := by
  unfold Xc
  simp only [dv_lt hj ht, dv_ne_zero, ↓reduceIte, (dv_sub H ht).1]

private theorem Lc_dv (H : Hyp N R a b) {j t : ℕ} (hj : j < N) (ht : t < cl R) :
    Lc N R a b (dv R j t) = 2 * t + 2 := by
  unfold Lc
  simp only [dv_lt hj ht, dv_ne_zero, ↓reduceIte, (dv_sub H ht).2]

private theorem Xc_mid (H : Hyp N R a b) {j s k : ℕ} (hs : s < cl R) (hk : k < wB a b) :
    Xc N R a b (mid N R a b j s k) = j * (wB a b + 1) + k + 1 := by
  have h := mid_ge (N := N) (R := R) (a := a) (b := b) j s k
  unfold Xc
  rw [ite_eq_right (by omega), (mid_decode H hs hk).1, (mid_decode H hs hk).2.2]

private theorem Lc_mid (H : Hyp N R a b) {j s k : ℕ} (hs : s < cl R) (hk : k < wB a b) :
    Lc N R a b (mid N R a b j s k) = 2 * s + 1 := by
  have h := mid_ge (N := N) (R := R) (a := a) (b := b) j s k
  unfold Lc
  rw [ite_eq_right (by omega), (mid_decode H hs hk).2.1]

private theorem Xc_eu (H : Hyp N R a b) {j s : ℕ} (hj : j < N) (hs : s < cl R) :
    Xc N R a b (eu R j s) = if s = 0 then 0 else j * (wB a b + 1) := by
  rcases Nat.eq_zero_or_pos s with rfl | h
  · rw [eu_zero, Xc_zero]; rfl
  · rw [show s = (s - 1) + 1 by omega, eu_succ, Xc_dv H hj (by omega)]
    simp

private theorem Lc_eu (H : Hyp N R a b) {j s : ℕ} (hj : j < N) (hs : s < cl R) :
    Lc N R a b (eu R j s) = 2 * s := by
  rcases Nat.eq_zero_or_pos s with rfl | h
  · rw [eu_zero, Lc_zero]
  · rw [show s = (s - 1) + 1 by omega, eu_succ, Lc_dv H hj (by omega)]
    omega

private theorem blk (W j j' : ℕ) :
    j * (W + 1) + (W + 1) ≤ j' * (W + 1) ∨ (j = j' ∧ j * (W + 1) = j' * (W + 1)) ∨
      j' * (W + 1) + (W + 1) ≤ j * (W + 1) := by
  rcases lt_trichotomy j j' with h | rfl | h
  · left
    have := Nat.mul_le_mul_right (W + 1) (show j + 1 ≤ j' from h)
    rwa [Nat.add_mul, Nat.one_mul] at this
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · right; right
    have := Nat.mul_le_mul_right (W + 1) (show j' + 1 ≤ j from h)
    rwa [Nat.add_mul, Nat.one_mul] at this

private theorem hE_lt (H : Hyp N R a b) {e : ℕ × ℕ} (he : e ∈ hE N R a b) :
    e.1 < nH N R a b ∧ e.2 < nH N R a b := by
  obtain ⟨j, hj, s, hs, k, hk, rfl | rfl⟩ := mem_hE.mp he
  · exact ⟨lt_of_lt_of_le (eu_lt_nS hj hs) nS_le_nH_B,
      mid_lt hj hs (lt_of_lt_of_le hk (wt_le H hj hs))⟩
  · exact ⟨mid_lt hj hs (lt_of_lt_of_le hk (wt_le H hj hs)),
      lt_of_lt_of_le (dv_lt hj hs) nS_le_nH_B⟩

private theorem hE_up (H : Hyp N R a b) {e : ℕ × ℕ} (he : e ∈ hE N R a b) :
    Lc N R a b e.2 = Lc N R a b e.1 + 1 := by
  obtain ⟨j, hj, s, hs, k, hk, rfl | rfl⟩ := mem_hE.mp he
  · have hk' := lt_of_lt_of_le hk (wt_le H hj hs)
    simp only [Lc_eu H hj hs, Lc_mid H hs hk']
  · have hk' := lt_of_lt_of_le hk (wt_le H hj hs)
    simp only [ev_eq, Lc_dv H hj hs, Lc_mid H hs hk']

private theorem hE_nc (H : Hyp N R a b) {e e' : ℕ × ℕ} (he : e ∈ hE N R a b) (he' : e' ∈ hE N R a b)
    (hl : Lc N R a b e.1 = Lc N R a b e'.1) :
    (Xc N R a b e.1 ≤ Xc N R a b e'.1 ∧ Xc N R a b e.2 ≤ Xc N R a b e'.2) ∨
      (Xc N R a b e'.1 ≤ Xc N R a b e.1 ∧ Xc N R a b e'.2 ≤ Xc N R a b e.2) := by
  obtain ⟨j, hj, s, hs, k, hk, rfl | rfl⟩ := mem_hE.mp he <;>
    obtain ⟨j', hj', s', hs', k', hk', rfl | rfl⟩ := mem_hE.mp he' <;>
    have hkW := lt_of_lt_of_le hk (wt_le H hj hs) <;>
    have hkW' := lt_of_lt_of_le hk' (wt_le H hj' hs') <;>
    simp only [Lc_eu H hj hs, Lc_eu H hj' hs', Lc_mid H hs hkW, Lc_mid H hs' hkW'] at hl <;>
    simp only [ev_eq, Xc_eu H hj hs, Xc_eu H hj' hs', Xc_mid H hs hkW, Xc_mid H hs' hkW',
      Xc_dv H hj hs, Xc_dv H hj' hs'] <;>
    first
    | omega
    | (obtain rfl : s = s' := by omega
       rcases blk (wB a b) j j' with h | h | h <;> (try split_ifs) <;> omega)

private theorem Xc_inj (H : Hyp N R a b) {v w : ℕ} (hx : Xc N R a b v = Xc N R a b w)
    (hl : Lc N R a b v = Lc N R a b w) : v = w := by
  have hW := wB_pos H
  have hc := cl_pos H
  unfold Xc at hx
  unfold Lc at hl
  by_cases hv : v < nS N R <;> by_cases hw : w < nS N R <;>
    simp only [hv, hw, ↓reduceIte] at hx hl
  · by_cases hv0 : v = 0 <;> by_cases hw0 : w = 0
    · rw [hv0, hw0]
    · simp only [hv0, hw0, ↓reduceIte] at hl; omega
    · simp only [hv0, hw0, ↓reduceIte] at hl; omega
    · simp only [hv0, hw0, ↓reduceIte] at hx hl
      have hq := Nat.eq_of_mul_eq_mul_right (by omega : 0 < wB a b + 1) hx
      have hr : (v - 1) % cl R = (w - 1) % cl R := by omega
      rw [dv_recon hv0, dv_recon hw0, hq, hr]
  · split_ifs at hl
    omega
  · split_ifs at hl
    omega
  · have hS : dS N R a b v = dS N R a b w := by omega
    have hK1 : dK N R a b v < wB a b := Nat.mod_lt _ (by omega)
    have hK2 : dK N R a b w < wB a b := Nat.mod_lt _ (by omega)
    obtain ⟨hJ, hK⟩ := lex_eq (T := wB a b + 1) (h₁ := dJ N R a b v) (h₂ := dJ N R a b w)
      (l₁ := dK N R a b v + 1) (l₂ := dK N R a b w + 1) (by omega) (by omega)
      (by rw [Nat.mul_comm (wB a b + 1), Nat.mul_comm (wB a b + 1)]; omega)
    rw [mid_recon (by omega : nS N R ≤ v), mid_recon (by omega : nS N R ≤ w), hJ, hS,
      show dK N R a b v = dK N R a b w by omega]

private theorem nodup_flatMap_key {α β : Type*} {l : List α} {f : α → List β} (key : β → α)
    (hl : l.Nodup) (hf : ∀ x ∈ l, (f x).Nodup) (hk : ∀ x ∈ l, ∀ y ∈ f x, key y = x) :
    (l.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨hf, hl.pairwise_of_forall_ne fun x hx y hy hxy => ?_⟩
  change List.Disjoint (f x) (f y)
  intro z hzx hzy
  exact hxy ((hk x hx z hzx).symm.trans (hk y hy z hzy))

private theorem unit_mid {j s k : ℕ} (hj : j < N) (hs : s < cl R) {y : ℕ × ℕ}
    (hy : y ∈ [(eu R j s, mid N R a b j s k), (mid N R a b j s k, ev R j s)]) :
    midOf N R y = mid N R a b j s k := by
  have h1 := eu_lt_nS hj hs
  have h2 := mid_ge (N := N) (R := R) (a := a) (b := b) j s k
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  unfold midOf
  rcases hy with rfl | rfl
  · rw [ite_eq_right (by simp only; omega)]
  · rw [ite_eq_left (by simp only; omega)]

private theorem hE_nodup (H : Hyp N R a b) : (hE N R a b).Nodup := by
  unfold hE
  refine nodup_flatMap_key (fun e => dJ N R a b (midOf N R e)) List.nodup_range ?_ ?_
  · intro j hj
    have hj := List.mem_range.mp hj
    refine nodup_flatMap_key (fun e => dS N R a b (midOf N R e)) List.nodup_range ?_ ?_
    · intro s hs
      have hs := List.mem_range.mp hs
      refine nodup_flatMap_key (fun e => dK N R a b (midOf N R e)) List.nodup_range ?_ ?_
      · intro k hk
        have h1 := eu_lt_nS hj hs
        have h2 := mid_ge (N := N) (R := R) (a := a) (b := b) j s k
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
          not_false_eq_true, and_true, Prod.mk.injEq]
        omega
      · intro k hk y hy
        have hk := List.mem_range.mp hk
        rw [unit_mid hj hs hy]
        exact (mid_decode H hs (lt_of_lt_of_le hk (wt_le H hj hs))).2.2
    · intro s hs y hy
      have hs := List.mem_range.mp hs
      obtain ⟨k, hk, hy⟩ := List.mem_flatMap.mp hy
      have hk := List.mem_range.mp hk
      rw [unit_mid hj hs hy]
      exact (mid_decode H hs (lt_of_lt_of_le hk (wt_le H hj hs))).2.1
  · intro j hj y hy
    have hj := List.mem_range.mp hj
    obtain ⟨s, hs, hy⟩ := List.mem_flatMap.mp hy
    have hs := List.mem_range.mp hs
    obtain ⟨k, hk, hy⟩ := List.mem_flatMap.mp hy
    have hk := List.mem_range.mp hk
    rw [unit_mid hj hs hy]
    exact (mid_decode H hs (lt_of_lt_of_le hk (wt_le H hj hs))).1

/-- The final graph (the 2-subdivision of `hE`) has a crossing-free straight-line drawing. -/
private theorem planar_final (H : Hyp N R a b) :
    IsPlanar (edgeGraph (inst N R a b).1 (inst N R a b).2.1) := by
  change IsPlanar (edgeGraph (nH N R a b + 2 * (hE N R a b).length)
    (twoSubdivisionEdges (nH N R a b) (hE N R a b)))
  exact subdiv_level (fun v _ w _ hx hl => Xc_inj H hx hl) (fun e he => hE_lt H he)
    (fun e he => hE_up H he) (fun e he e' he' hl => hE_nc H he he' hl) (hE_nodup H)

/-! ### Simple edge lists -/

private theorem nodup_flatMap_of_det {α β : Type*} {l : List α} {f : α → List β} (g : β → α)
    (hl : l.Nodup) (hf : ∀ x ∈ l, (f x).Nodup) (hg : ∀ x ∈ l, ∀ e ∈ f x, g e = x) :
    (l.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨hf, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ hl
  intro x y hx hy hxy
  change List.Disjoint (f x) (f y)
  rw [List.disjoint_left]
  intro e h1 h2
  exact hxy ((hg x hx e h1).symm.trans (hg y hy e h2))

/-- The subdivided edge list is simple whenever the endpoints are in range. -/
private theorem twoSub_simple (m : ℕ) (es : List (ℕ × ℕ)) (hes : ∀ e ∈ es, e.1 < m ∧ e.2 < m) :
    (twoSubdivisionEdges m es).Nodup ∧ ∀ e ∈ twoSubdivisionEdges m es,
      e.1 < m + 2 * es.length ∧ e.2 < m + 2 * es.length ∧ e.1 ≠ e.2 ∧
        (e.2, e.1) ∉ twoSubdivisionEdges m es := by
  have hmem : ∀ e ∈ twoSubdivisionEdges m es, ∃ x < es.length,
      e = (es[x]!.1, m + 2 * x) ∨ e = (m + 2 * x, m + 2 * x + 1) ∨
        e = (m + 2 * x + 1, es[x]!.2) := by
    intro e he
    rw [twoSub_eq] at he
    obtain ⟨p, hp, hep⟩ := List.mem_flatMap.mp he
    obtain ⟨hx, hpe⟩ := List.mem_zipIdx' (show (p.1, p.2) ∈ es.zipIdx from hp)
    refine ⟨p.2, hx, ?_⟩
    have : es[p.2]! = p.1 := by rw [getElem!_pos es p.2 hx, ← hpe]
    simp only [sub3, List.mem_cons, List.not_mem_nil, or_false] at hep
    rw [this]
    exact hep
  have hb : ∀ x < es.length, es[x]!.1 < m ∧ es[x]!.2 < m := fun x hx => by
    rw [getElem!_pos es x hx]; exact hes _ (List.getElem_mem hx)
  refine ⟨?_, ?_⟩
  · rw [twoSub_eq]
    refine nodup_flatMap_of_det (fun e => (es.getD ((max e.1 e.2 - m) / 2) (0, 0),
      (max e.1 e.2 - m) / 2)) ((List.nodup_zipIdx_map_snd es).of_map _) (fun p hp => ?_)
      (fun p hp e he => ?_)
    · obtain ⟨hx, hpe⟩ := List.mem_zipIdx' (show (p.1, p.2) ∈ es.zipIdx from hp)
      have := hes p.1 (hpe ▸ List.getElem_mem hx)
      obtain ⟨⟨u, v⟩, x⟩ := p
      simp only at this
      simp only [sub3, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq, not_or, List.nodup_nil, and_true, not_false_eq_true]
      omega
    · obtain ⟨hx, hpe⟩ := List.mem_zipIdx' (show (p.1, p.2) ∈ es.zipIdx from hp)
      have hb2 := hes _ (List.getElem_mem hx)
      rw [← hpe] at hb2
      obtain ⟨⟨u, v⟩, x⟩ := p
      simp only at hb2 hpe
      have hd : (es.getD x (0, 0), x) = ((u, v), x) := by
        rw [List.getD_eq_getElem _ _ hx, hpe]
      simp only [sub3, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · rw [show (max u (m + 2 * x) - m) / 2 = x by rw [Nat.max_eq_right (by omega)]; omega, hd]
      · rw [show (max (m + 2 * x) (m + 2 * x + 1) - m) / 2 = x by
          rw [Nat.max_eq_right (by omega)]; omega, hd]
      · rw [show (max (m + 2 * x + 1) v - m) / 2 = x by rw [Nat.max_eq_left (by omega)]; omega,
          hd]
  · intro e he
    obtain ⟨x, hx, h⟩ := hmem e he
    have hbx := hb x hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases h with rfl | rfl | rfl <;> simp only <;> omega
    · rcases h with rfl | rfl | rfl <;> simp only <;> omega
    · rcases h with rfl | rfl | rfl <;> simp only <;> omega
    · intro hr
      obtain ⟨y, hy, h'⟩ := hmem _ hr
      have hby := hb y hy
      rcases h with rfl | rfl | rfl <;> rcases h' with h' | h' | h' <;>
        simp only [Prod.mk.injEq] at h' <;> omega

section

variable {N R : ℕ} {a : ℕ → ℕ → ℕ} {b : ℕ → ℕ}

/-- The mid vertex of an edge of `hE`. -/
private def midOfC (e : ℕ × ℕ) : ℕ := if nS N R ≤ e.2 then e.2 else e.1

private theorem hE_simple (H : Hyp N R a b) :
    (hE N R a b).Nodup ∧ ∀ e ∈ hE N R a b, e.1 < nH N R a b ∧ e.2 < nH N R a b ∧ e.1 ≠ e.2 ∧
      (e.2, e.1) ∉ hE N R a b := by
  have heu : ∀ {j s}, j < N → s < cl R → eu R j s < nS N R := by
    intro j s hj hs
    rcases Nat.eq_zero_or_pos s with rfl | h
    · rw [eu_zero]; unfold nS; omega
    · rw [show s = (s - 1) + 1 by omega, eu_succ]; exact dv_lt hj (by omega)
  have hev : ∀ {j s}, j < N → s < cl R → ev R j s < nS N R := by
    intro j s hj hs; rw [ev_eq]; exact dv_lt hj hs
  have hne : ∀ {j s}, s < cl R → eu R j s ≠ ev R j s := by
    intro j s hs h
    rcases Nat.eq_zero_or_pos s with rfl | h0
    · rw [eu_zero, ev_eq] at h; exact dv_ne_zero j 0 h.symm
    · rw [show s = (s - 1) + 1 by omega, eu_succ, ev_eq, Nat.sub_add_cancel h0] at h
      have := (dv_inj H (by omega) hs h).2; omega
  have hge := fun j s k => mid_ge (N := N) (R := R) (a := a) (b := b) j s k
  -- the mid vertex decodes the position of an edge
  have hmid : ∀ j < N, ∀ s < cl R, ∀ k < wt a b j s, ∀ e,
      (e = (eu R j s, mid N R a b j s k) ∨ e = (mid N R a b j s k, ev R j s)) →
      midOfC (N := N) (R := R) e = mid N R a b j s k := by
    intro j hj s hs k hk e he
    unfold midOfC
    rcases he with rfl | rfl
    · simp only; rw [ite_eq_left (hge j s k)]
    · simp only; rw [ite_eq_right (by have := hev hj hs; omega)]
  refine ⟨?_, ?_⟩
  · unfold hE
    refine nodup_flatMap_of_det (fun e => dJ N R a b (midOfC (N := N) (R := R) e))
      List.nodup_range (fun j hj => ?_) (fun j hj e he => ?_)
    · refine nodup_flatMap_of_det (fun e => dS N R a b (midOfC (N := N) (R := R) e))
        List.nodup_range (fun s hs => ?_) (fun s hs e he => ?_)
      · refine nodup_flatMap_of_det (fun e => dK N R a b (midOfC (N := N) (R := R) e))
          List.nodup_range (fun k hk => ?_) (fun k hk e he => ?_)
        · have h1 := heu (List.mem_range.mp hj) (List.mem_range.mp hs)
          have h2 := hge j s k
          refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
          rw [List.mem_singleton]
          intro h
          have := congrArg Prod.fst h
          simp only at this
          omega
        · have hk' := lt_of_lt_of_le (List.mem_range.mp hk)
            (wt_le H (List.mem_range.mp hj) (List.mem_range.mp hs))
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rw [hmid j (List.mem_range.mp hj) s (List.mem_range.mp hs) k (List.mem_range.mp hk) e he]
          exact (mid_decode H (List.mem_range.mp hs) hk').2.2
      · obtain ⟨k, hk, he'⟩ := List.mem_flatMap.mp he
        have hk' := lt_of_lt_of_le (List.mem_range.mp hk)
          (wt_le H (List.mem_range.mp hj) (List.mem_range.mp hs))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
        rw [hmid j (List.mem_range.mp hj) s (List.mem_range.mp hs) k (List.mem_range.mp hk) e he']
        exact (mid_decode H (List.mem_range.mp hs) hk').2.1
    · obtain ⟨s, hs, he1⟩ := List.mem_flatMap.mp he
      obtain ⟨k, hk, he'⟩ := List.mem_flatMap.mp he1
      have hk' := lt_of_lt_of_le (List.mem_range.mp hk)
        (wt_le H (List.mem_range.mp hj) (List.mem_range.mp hs))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
      rw [hmid j (List.mem_range.mp hj) s (List.mem_range.mp hs) k (List.mem_range.mp hk) e he']
      exact (mid_decode H (List.mem_range.mp hs) hk').1
  · intro e he
    obtain ⟨j, hj, s, hs, k, hk, h⟩ := mem_hE.mp he
    have hkW := lt_of_lt_of_le hk (wt_le H hj hs)
    have hml := mid_lt hj hs hkW
    have h1 := heu hj hs
    have h2 := hev hj hs
    have h3 := hge j s k
    have hS : nS N R ≤ nH N R a b := by unfold nH; omega
    refine ⟨by rcases h with rfl | rfl <;> simp only <;> omega,
      by rcases h with rfl | rfl <;> simp only <;> omega,
      by rcases h with rfl | rfl <;> simp only <;> omega, fun hr => ?_⟩
    obtain ⟨j', hj', s', hs', k', hk', h'⟩ := mem_hE.mp hr
    have hkW' := lt_of_lt_of_le hk' (wt_le H hj' hs')
    have h1' := heu hj' hs'
    have h2' := hev hj' hs'
    have h3' := hge j' s' k'
    have hdec : mid N R a b j s k = mid N R a b j' s' k' → j = j' ∧ s = s' := by
      intro hm
      have d := mid_decode H (j := j) hs hkW
      have d' := mid_decode H (j := j') hs' hkW'
      rw [hm] at d
      exact ⟨d.1.symm.trans d'.1, d.2.1.symm.trans d'.2.1⟩
    rcases h with rfl | rfl <;> rcases h' with h' | h' <;> simp only [Prod.mk.injEq] at h'
    · omega
    · obtain ⟨hj1, hs1⟩ := hdec h'.1
      subst hj1; subst hs1
      exact hne hs h'.2
    · obtain ⟨hj1, hs1⟩ := hdec h'.2
      subst hj1; subst hs1
      exact hne hs h'.1.symm
    · omega

end

/-! ### The rows of the 0-1 system -/

section Facts

variable {n : ℕ} {es : List (ℕ × ℕ)}

private theorem kk_le (i : ℕ) : kk n es i ≤ 3 := by
  unfold kk supp; split_ifs <;> simp

private theorem kk_pos (i : ℕ) : 1 ≤ kk n es i := by
  unfold kk supp; split_ifs <;> simp

private theorem getD_bounds (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {x : ℕ} (hx : x < es.length) :
    (es.getD x (0, 0)).1 < n ∧ (es.getD x (0, 0)).2 < n := by
  rw [List.getD_eq_getElem _ _ hx]; exact hes _ (List.getElem_mem hx)

private theorem supp_bounds (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {i : ℕ} (hi : i < Rc n es) :
    ∀ c ∈ supp n es i, 4 ≤ c ∧ c < Nc n es := by
  intro c hc
  unfold supp at hc
  unfold Rc at hi
  split_ifs at hc with h1 h2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    unfold xc at hc; unfold Nc; rcases hc with rfl | rfl | rfl <;> omega
  · have he : (i - n) / 3 < es.length := by omega
    have hb := getD_bounds hes he
    have hc3 : (i - n) % 3 < 3 := Nat.mod_lt _ (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    unfold xc sc at hc; unfold Nc; rcases hc with rfl | rfl | rfl <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    unfold dc at hc; unfold Nc; subst hc; omega

private theorem sum_count_range {l : List ℕ} {N : ℕ} (hl : ∀ c ∈ l, c < N) :
    ∑ j ∈ range N, l.count j = l.length := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.count_cons, List.length_cons, Finset.sum_add_distrib]
    rw [ih fun d hd => hl d (List.mem_cons_of_mem _ hd)]
    simp only [beq_iff_eq]
    rw [Finset.sum_ite_eq (range N) c (fun _ => 1)]
    rw [ite_eq_left (mem_range.mpr (hl c List.mem_cons_self))]

private theorem sum_count_set (U : Finset ℕ) (l : List ℕ) :
    ∑ j ∈ U, l.count j = (l.map fun c => if c ∈ U then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.count_cons, List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih,
      beq_iff_eq]
    rw [Finset.sum_ite_eq U c (fun _ => 1)]
    ring

private theorem sum_base (U : Finset ℕ) (i : ℕ) :
    ∑ j ∈ U, base n es i j =
      (if 0 ∈ U then 4 * kk n es i + 2 else 0) + (if 1 ∈ U then 4 * kk n es i + 2 else 0) +
        (if 2 ∈ U then 2 * kk n es i else 0) + (if 3 ∈ U then kk n es i + 2 else 0) +
          ((supp n es i).map fun c => if c ∈ U then 1 else 0).sum := by
  unfold base
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', sum_count_set]

end Facts

/-! ### The weights of the 0-1 system -/

variable {n : ℕ} {es : List (ℕ × ℕ)}

private theorem kk_cases (i : ℕ) : kk n es i = 3 ∨ kk n es i = 1 := by
  unfold kk supp; split_ifs <;> simp

private theorem Nc_even : 2 * (Nc n es / 2) = Nc n es := by unfold Nc; omega

private theorem count_supp_small (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {i j : ℕ} (hi : i < Rc n es)
    (hj : j < 4) : (supp n es i).count j = 0 :=
  List.count_eq_zero.mpr fun h => by have := (supp_bounds hes hi j h).1; omega

private theorem base_le (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {i : ℕ} (hi : i < Rc n es) (j : ℕ) :
    base n es i j ≤ 4 * kk n es i + 2 := by
  have hc : (supp n es i).count j ≤ kk n es i := List.count_le_length
  unfold base
  rcases Nat.lt_or_ge j 4 with hj | hj
  · rw [count_supp_small hes hi hj]
    split_ifs <;> omega
  · split_ifs <;> omega

private theorem base_zero (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {i : ℕ} (hi : i < Rc n es) :
    base n es i 0 = 4 * kk n es i + 2 := by
  unfold base; rw [count_supp_small hes hi (by omega)]; simp

private theorem base_one (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {i : ℕ} (hi : i < Rc n es) :
    base n es i 1 = 4 * kk n es i + 2 := by
  unfold base; rw [count_supp_small hes hi (by omega)]; simp

private theorem map_ind_all {S : Finset ℕ} {l : List ℕ} (h : ∀ c ∈ l, c ∈ S) :
    (l.map fun c => if c ∈ S then 1 else 0).sum = l.length := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ite_eq_left (h c List.mem_cons_self), ih fun d hd => h d (List.mem_cons_of_mem _ hd)]
    ring

private theorem sum_base_all (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {i : ℕ} (hi : i < Rc n es) :
    ∑ j ∈ range (Nc n es), base n es i j = 12 * kk n es i + 6 := by
  rw [sum_base]
  have h4 : ∀ j < 4, j ∈ range (Nc n es) := fun j hj => mem_range.mpr (by unfold Nc; omega)
  rw [ite_eq_left (h4 0 (by omega)), ite_eq_left (h4 1 (by omega)), ite_eq_left (h4 2 (by omega)),
    ite_eq_left (h4 3 (by omega))]
  rw [map_ind_all (fun c hc => mem_range.mpr (supp_bounds hes hi c hc).2)]
  unfold kk
  ring

private theorem src_hyp (hn : 1 ≤ n) (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    Hyp (Nc n es) (Rc n es) (ac n es) (bc n es) := by
  refine ⟨by unfold Nc; omega, by unfold Rc; omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j _
    unfold ac
    have : 1 ≤ Rc n es - i := by omega
    nlinarith
  · intro i hi
    unfold ac bc
    rw [Finset.sum_add_distrib, sum_base_all hes hi, Finset.sum_const, card_range, smul_eq_mul]
    have := Nc_even (n := n) (es := es)
    have e : Nc n es * ((Rc n es - i) * 22) = 2 * (Nc n es / 2 * (Rc n es - i) * 22) := by
      conv_lhs => rw [← this]
      ring
    rw [e]
    ring
  · intro i hi j _
    unfold ac
    have := base_le hes hi j
    rw [base_zero hes hi]
    omega
  · intro i hi
    unfold ac
    rw [base_zero hes hi, base_one hes hi]
  · intro i i' j j' hii hi' _ _
    unfold ac
    have h1 := base_le hes hi' j'
    have h2 := kk_le (n := n) (es := es) i'
    have h3 : (Rc n es - i') * 22 + 22 ≤ (Rc n es - i) * 22 := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega

/-! ### The columns of a coloring -/

variable {n : ℕ} {es : List (ℕ × ℕ)}

private theorem supp_vertex {i : ℕ} (hi : i < n) : supp n es i = [xc i 0, xc i 1, xc i 2] := by
  unfold supp; rw [ite_eq_left hi]

private theorem supp_edge {e c : ℕ} (he : e < es.length) (hc : c < 3) :
    supp n es (n + 3 * e + c) =
      [xc (es.getD e (0, 0)).1 c, xc (es.getD e (0, 0)).2 c, sc n e c] := by
  unfold supp
  rw [ite_eq_right (by omega), ite_eq_left (by omega),
    show (n + 3 * e + c - n) / 3 = e by omega, show (n + 3 * e + c - n) % 3 = c by omega]

private theorem supp_dummy {i : ℕ} (hi : n + 3 * es.length ≤ i) :
    supp n es i = [dc n es (i - n - 3 * es.length)] := by
  unfold supp; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem row_cases {i : ℕ} (hi : i < Rc n es) :
    i < n ∨ (∃ e < es.length, ∃ c < 3, i = n + 3 * e + c) ∨
      (n + 3 * es.length ≤ i ∧ i - n - 3 * es.length < n + es.length) := by
  unfold Rc at hi
  by_cases h1 : i < n
  · exact Or.inl h1
  by_cases h2 : i < n + 3 * es.length
  · exact Or.inr (Or.inl ⟨(i - n) / 3, by omega, (i - n) % 3, by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-- The total over a set of columns, split into the base part and the shift. -/
private theorem sum_ac (U : Finset ℕ) (i : ℕ) :
    ∑ j ∈ U, ac n es i j = ∑ j ∈ U, base n es i j + U.card * ((Rc n es - i) * 22) := by
  unfold ac; rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]

section Forward

variable (χ : ℕ → ℕ)

private def ce (e : ℕ) : ℕ := 3 - χ (es.getD e (0, 0)).1 - χ (es.getD e (0, 0)).2

private def colU {n : ℕ} {es : List (ℕ × ℕ)} (χ : ℕ → ℕ) : Finset ℕ :=
  ({0, 2} : Finset ℕ) ∪ (range n).image (fun v => xc v (χ v)) ∪
    (range es.length).image (fun e => sc n e (ce (es := es) χ e)) ∪
      (range (n + es.length)).image (dc n es)

variable {χ}

private theorem colU_card (hχ : ∀ v < n, χ v < 3) (hce : ∀ e < es.length, ce (es := es) χ e < 3) :
    (colU (n := n) (es := es) χ).card = Nc n es / 2 := by
  unfold colU
  have d1 : Disjoint (({0, 2} : Finset ℕ) ∪ (range n).image (fun v => xc v (χ v)) ∪
      (range es.length).image (fun e => sc n e (ce (es := es) χ e)))
      ((range (n + es.length)).image (dc n es)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨d, _, rfl⟩ := mem_image.mp hx'
    simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_range] at hx
    unfold dc at *
    rcases hx with ((h | h) | ⟨v, hv, h⟩) | ⟨e, he, h⟩
    · omega
    · omega
    · unfold xc at h; have := hχ v hv; omega
    · unfold sc at h; have := hce e he; omega
  have d2 : Disjoint (({0, 2} : Finset ℕ) ∪ (range n).image (fun v => xc v (χ v)))
      ((range es.length).image (fun e => sc n e (ce (es := es) χ e))) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨e, _, rfl⟩ := mem_image.mp hx'
    simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_range] at hx
    unfold sc at *
    rcases hx with (h | h) | ⟨v, hv, h⟩
    · omega
    · omega
    · unfold xc at h; have := hχ v hv; omega
  have d3 : Disjoint ({0, 2} : Finset ℕ) ((range n).image (fun v => xc v (χ v))) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨v, _, rfl⟩ := mem_image.mp hx'
    simp only [mem_insert, mem_singleton] at hx
    unfold xc at hx; omega
  rw [card_union_of_disjoint d1, card_union_of_disjoint d2, card_union_of_disjoint d3]
  rw [card_image_of_injOn, card_image_of_injOn, card_image_of_injOn]
  · simp only [card_range]
    rw [show ({0, 2} : Finset ℕ).card = 2 by rfl]
    unfold Nc; omega
  · intro x _ y _ h; unfold dc at h; exact by simpa using h
  · intro x hx y hy h
    have := hce x (mem_range.mp hx); have := hce y (mem_range.mp hy)
    simp only at h; unfold sc at h; omega
  · intro x hx y hy h
    have := hχ x (mem_range.mp hx); have := hχ y (mem_range.mp hy)
    simp only at h; unfold xc at h; omega

private theorem mem_colU_x (hχ : ∀ v < n, χ v < 3) (hce : ∀ e < es.length, ce (es := es) χ e < 3)
    {v c : ℕ} (hv : v < n) (hc : c < 3) :
    xc v c ∈ colU (n := n) (es := es) χ ↔ c = χ v := by
  unfold colU
  simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_range]
  constructor
  · rintro ((((h | h) | ⟨w, hw, h⟩) | ⟨e, he, h⟩) | ⟨d, hd, h⟩)
    · unfold xc at h; omega
    · unfold xc at h; omega
    · unfold xc at h; have := hχ w hw
      have hwv : w = v := by omega
      subst hwv; omega
    · unfold xc sc at h; have := hce e he; omega
    · unfold xc dc at h; omega
  · rintro rfl
    exact Or.inl (Or.inl (Or.inr ⟨v, hv, rfl⟩))

private theorem mem_colU_s (hχ : ∀ v < n, χ v < 3) (hce : ∀ e < es.length, ce (es := es) χ e < 3)
    {e c : ℕ} (he : e < es.length) (hc : c < 3) :
    sc n e c ∈ colU (n := n) (es := es) χ ↔ c = ce (es := es) χ e := by
  unfold colU
  simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_range]
  constructor
  · rintro ((((h | h) | ⟨w, hw, h⟩) | ⟨f, hf, h⟩) | ⟨d, hd, h⟩)
    · unfold sc at h; omega
    · unfold sc at h; omega
    · unfold xc sc at h; have := hχ w hw; omega
    · unfold sc at h; have := hce f hf
      have hfe : f = e := by omega
      subst hfe; omega
    · unfold sc dc at h; omega
  · rintro rfl
    exact Or.inl (Or.inr ⟨e, he, rfl⟩)

private theorem mem_colU_d {d : ℕ} (hd : d < n + es.length) :
    dc n es d ∈ colU (n := n) (es := es) χ := by
  unfold colU
  exact mem_union_right _ (mem_image.mpr ⟨d, mem_range.mpr hd, rfl⟩)

private theorem colU_small : 0 ∈ colU (n := n) (es := es) χ ∧ 2 ∈ colU (n := n) (es := es) χ ∧
    1 ∉ colU (n := n) (es := es) χ ∧ 3 ∉ colU (n := n) (es := es) χ := by
  unfold colU
  simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_range]
  refine ⟨by simp, by simp, ?_, ?_⟩
  · rintro ((((h | h) | ⟨w, -, h⟩) | ⟨f, -, h⟩) | ⟨d, -, h⟩) <;>
      first | omega | (unfold xc at h; omega) | (unfold sc at h; omega) | (unfold dc at h; omega)
  · rintro ((((h | h) | ⟨w, -, h⟩) | ⟨f, -, h⟩) | ⟨d, -, h⟩) <;>
      first | omega | (unfold xc at h; omega) | (unfold sc at h; omega) | (unfold dc at h; omega)

private theorem colU_sub (hχ : ∀ v < n, χ v < 3) (hce : ∀ e < es.length, ce (es := es) χ e < 3) :
    colU (n := n) (es := es) χ ⊆ range (Nc n es) := by
  intro x hx
  unfold colU at hx
  simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_range] at hx
  rw [mem_range]; unfold Nc
  rcases hx with (((h | h) | ⟨w, hw, h⟩) | ⟨f, hf, h⟩) | ⟨d, hd, h⟩
  · omega
  · omega
  · unfold xc at h; have := hχ w hw; omega
  · unfold sc at h; have := hce f hf; omega
  · unfold dc at h; omega

end Forward

/-! ### Colorings and sets of columns -/

variable {n : ℕ} {es : List (ℕ × ℕ)}

private theorem map_ind_le (U : Finset ℕ) (l : List ℕ) :
    (l.map fun c => if c ∈ U then 1 else 0).sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons c l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; split_ifs <;> omega

private theorem map_ind_compl (U : Finset ℕ) (l : List ℕ) :
    (l.map fun c => if c ∉ U then 1 else 0).sum + (l.map fun c => if c ∈ U then 1 else 0).sum =
      l.length := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]; split_ifs <;> omega

private theorem getD_adj (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) {e : ℕ}
    (he : e < es.length) :
    (es.getD e (0, 0)).1 < n ∧ (es.getD e (0, 0)).2 < n ∧
      (es.getD e (0, 0)).1 ≠ (es.getD e (0, 0)).2 ∧ es.getD e (0, 0) ∈ es := by
  rw [List.getD_eq_getElem _ _ he]
  exact ⟨(hes _ (List.getElem_mem he)).1, (hes _ (List.getElem_mem he)).2.1,
    (hes _ (List.getElem_mem he)).2.2, List.getElem_mem he⟩

private theorem col_to_U (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hcol : (edgeGraph n es).Colorable 3) :
    ∃ U ⊆ range (Nc n es), 0 ∈ U ∧ 1 ∉ U ∧ ∀ i < Rc n es, ∑ j ∈ U, ac n es i j = bc n es i := by
  obtain ⟨C⟩ := hcol
  set χ : ℕ → ℕ := fun v => if h : v < n then ((C ⟨v, h⟩ : Fin 3) : ℕ) else 0 with hχdef
  have hχ : ∀ v < n, χ v < 3 := fun v hv => by
    simp only [hχdef, dite_eq_left hv]; exact Fin.isLt _
  have hprop : ∀ e < es.length, χ (es.getD e (0, 0)).1 ≠ χ (es.getD e (0, 0)).2 := by
    intro e he
    obtain ⟨hu, hw, hne, hmem⟩ := getD_adj hes he
    have hadj : (edgeGraph n es).Adj ⟨_, hu⟩ ⟨_, hw⟩ := by
      unfold edgeGraph
      rw [SimpleGraph.fromRel_adj]
      exact ⟨fun h => hne (congrArg Fin.val h), Or.inl hmem⟩
    have := C.valid hadj
    simp only [hχdef, dite_eq_left hu, dite_eq_left hw]
    exact fun h => this (Fin.ext h)
  have hce : ∀ e < es.length, ce (es := es) χ e < 3 := fun e he => by
    have := getD_adj hes he
    have := hχ _ this.1; have := hχ _ (getD_adj hes he).2.1; have := hprop e he
    unfold ce; omega
  obtain ⟨s0, s2, s1, s3⟩ := colU_small (n := n) (es := es) (χ := χ)
  refine ⟨colU (n := n) (es := es) χ, colU_sub hχ hce, s0, s1, fun i hi => ?_⟩
  rw [sum_ac, colU_card hχ hce, sum_base, ite_eq_left s0, ite_eq_right s1, ite_eq_left s2,
    ite_eq_right s3]
  have hS : ((supp n es i).map fun c => if c ∈ colU (n := n) (es := es) χ then 1 else 0).sum =
      1 := by
    rcases row_cases hi with hv | ⟨e, he, c, hc, rfl⟩ | ⟨hd1, hd2⟩
    · rw [supp_vertex hv]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        mem_colU_x hχ hce hv (show 0 < 3 by omega), mem_colU_x hχ hce hv (show 1 < 3 by omega),
        mem_colU_x hχ hce hv (show 2 < 3 by omega)]
      have := hχ i hv
      split_ifs <;> omega
    · rw [supp_edge he hc]
      obtain ⟨hu, hw, -, -⟩ := getD_adj hes he
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        mem_colU_x hχ hce hu hc, mem_colU_x hχ hce hw hc, mem_colU_s hχ hce he hc]
      have := hχ _ hu; have := hχ _ hw; have := hprop e he
      unfold ce
      split_ifs <;> omega
    · rw [supp_dummy hd1]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        ite_eq_left (mem_colU_d (χ := χ) hd2), Nat.add_zero]
  rw [hS]
  unfold bc
  ring

private theorem U_to_col (hn : 1 ≤ n) (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (U : Finset ℕ) (hU : U ⊆ range (Nc n es))
    (hbal : ∀ i < Rc n es, ∑ j ∈ U, ac n es i j = bc n es i) : (edgeGraph n es).Colorable 3 := by
  have hes' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hes e he).1, (hes e he).2.1⟩
  have hR : 2 ≤ Rc n es := by unfold Rc; omega
  -- the number of chosen columns
  have hcard : U.card = Nc n es / 2 := by
    have h0 := hbal 0 (by omega)
    rw [sum_ac] at h0
    unfold bc at h0
    have hB : ∑ j ∈ U, base n es 0 j ≤ 12 * kk n es 0 + 6 := by
      rw [← sum_base_all hes' (show 0 < Rc n es by omega)]
      exact Finset.sum_le_sum_of_subset hU
    have hk := kk_le (n := n) (es := es) 0
    have hk1 := kk_pos (n := n) (es := es) 0
    simp only [Nat.sub_zero] at h0
    set A := Rc n es * 22 with hA
    have hA44 : 44 ≤ A := by rw [hA]; omega
    have e1 : Nc n es / 2 * Rc n es * 22 = Nc n es / 2 * A := by rw [hA]; ring
    rw [e1] at h0
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have : U.card * A + A ≤ Nc n es / 2 * A := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
      omega
    · have : Nc n es / 2 * A + A ≤ U.card * A := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
      omega
  -- every row has the target base sum
  have hrow : ∀ i < Rc n es, ∑ j ∈ U, base n es i j = 6 * kk n es i + 3 := by
    intro i hi
    have h := hbal i hi
    rw [sum_ac, hcard] at h
    unfold bc at h
    have : Nc n es / 2 * ((Rc n es - i) * 22) = Nc n es / 2 * (Rc n es - i) * 22 := by ring
    omega
  -- the chosen side of the exact cover
  set X : ℕ → Prop := fun c => if 2 ∈ U then c ∈ U else c ∉ U with hX
  have hXrow : ∀ i < Rc n es, ((supp n es i).map fun c => if X c then 1 else 0).sum = 1 := by
    intro i hi
    have h := hrow i hi
    rw [sum_base] at h
    have hle := map_ind_le U (supp n es i)
    have hcmp := map_ind_compl U (supp n es i)
    have hk := kk_cases (n := n) (es := es) i
    unfold kk at h hk
    by_cases h2 : 2 ∈ U
    · have e : ((supp n es i).map fun c => if X c then 1 else 0) =
          ((supp n es i).map fun c => if c ∈ U then 1 else 0) := by
        simp only [hX, h2, ↓reduceIte]
      rw [e]
      rw [ite_eq_left h2] at h
      split_ifs at h <;> omega
    · have e : ((supp n es i).map fun c => if X c then 1 else 0) =
          ((supp n es i).map fun c => if c ∉ U then 1 else 0) := by
        simp only [hX, h2, ↓reduceIte]
      rw [e]
      rw [ite_eq_right h2] at h
      split_ifs at h <;> omega
  set χ : ℕ → ℕ := fun v => if X (xc v 0) then 0 else if X (xc v 1) then 1 else 2 with hχdef
  have hvert : ∀ v < n, ∀ c < 3, (X (xc v c) ↔ c = χ v) := by
    intro v hv c hc
    have h := hXrow v (by unfold Rc; omega)
    rw [supp_vertex hv] at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    simp only [hχdef]
    interval_cases c <;> split_ifs at h ⊢ <;> simp_all
  have hprop : ∀ e < es.length, χ (es.getD e (0, 0)).1 ≠ χ (es.getD e (0, 0)).2 := by
    intro e he heq
    obtain ⟨hu, hw, -, -⟩ := getD_adj hes he
    have hc : χ (es.getD e (0, 0)).1 < 3 := by simp only [hχdef]; split_ifs <;> omega
    have h := hXrow (n + 3 * e + χ (es.getD e (0, 0)).1) (by unfold Rc; omega)
    rw [supp_edge he hc] at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    have h1 := (hvert _ hu _ hc).mpr rfl
    have h2 := (hvert _ hw _ hc).mpr heq
    rw [ite_eq_left h1, ite_eq_left h2] at h
    omega
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨χ v, by simp only [hχdef]; split_ifs <;> omega⟩) ?_⟩
  intro v w hvw
  unfold edgeGraph at hvw
  rw [SimpleGraph.fromRel_adj] at hvw
  obtain ⟨hne, hmem⟩ := hvw
  intro hc
  have hc' : χ v = χ w := congrArg Fin.val hc
  rcases hmem with hm | hm
  · obtain ⟨e, he, hget⟩ := List.mem_iff_getElem.mp hm
    have := hprop e he
    rw [List.getD_eq_getElem _ _ he, hget] at this
    exact this hc'
  · obtain ⟨e, he, hget⟩ := List.mem_iff_getElem.mp hm
    have := hprop e he
    rw [List.getD_eq_getElem _ _ he, hget] at this
    exact this hc'.symm

private theorem build_spec (n : ℕ) (es : List (ℕ × ℕ)) (hn : 1 ≤ n)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    ((∀ e ∈ es, e.1 < n ∧ e.2 < n) ∧ (edgeGraph n es).Colorable 3) ↔
      (WellFormed (inst (Nc n es) (Rc n es) (ac n es) (bc n es)) ∧
        MinimumCutLinearArrangementFeasible (inst (Nc n es) (Rc n es) (ac n es) (bc n es))) := by
  have hes' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hes e he).1, (hes e he).2.1⟩
  have H := src_hyp hn hes'
  have hwf : WellFormed (inst (Nc n es) (Rc n es) (ac n es) (bc n es)) := by
    obtain ⟨hnd, hsimp⟩ := hE_simple H
    obtain ⟨hnd2, hsimp2⟩ := twoSub_simple _ _
      (fun e he => ⟨(hsimp e he).1, (hsimp e he).2.1⟩)
    exact ⟨⟨⟨hnd2, hsimp2⟩, b0_pos H⟩, ⟨_, _, ⟨hnd, hsimp⟩, ⟨SimpleGraph.Iso.refl⟩⟩, planar_final H⟩
  constructor
  · rintro ⟨-, hcol⟩
    obtain ⟨U, hU, h0, h1, hbal⟩ := col_to_U hes hcol
    exact ⟨hwf, backward H h0 h1 hU hbal⟩
  · rintro ⟨-, hf⟩
    obtain ⟨U, hU, hbal⟩ := forward H hf
    exact ⟨hes', U_to_col hn hes U hU hbal⟩

/-! ### The polynomial-time map -/

section Machine

open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

open MetaMathlibExt.Complexity.NPComplete.KemenyScore
  (arcCode frames pack unary)

-- A graph whose vertex count is the length of a list.
private abbrev CountedGraph := List (List Bool) × List (ℕ × ℕ)

-- A number as a list of that many empty words. Its canonical encoding is the unary word
-- written by `KemenyScore.parseGraph`, so the output of that map is itself an encoding.
private def blanks (k : ℕ) : List (List Bool) := List.replicate k []

private theorem bitEncode_blanks (k : ℕ) : bitEncode (blanks k) = unary k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (false :: ·) ih

private theorem bitEncode_blankGraph (n : ℕ) (es : List (ℕ × ℕ)) :
    bitEncode (blanks n, es.map fun e => (blanks e.1, blanks e.2)) =
      pack (unary n) (frames arcCode es) := by
  rw [PolyRaw.encode_pair, bitEncode_blanks]
  refine congrArg (delimit (unary n) ++ ·) ?_
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, PolyRaw.encode_cons, PolyRaw.encode_pair, bitEncode_blanks,
      bitEncode_blanks, ih]
    rfl

@[fun_prop]
private theorem polyRaw_natMod {α : Type} [BitstringEncoding α] {f g : α → ℕ} (hf : PolyRaw f)
    (hg : PolyRaw g) : PolyRaw fun a => f a % g a :=
  PolyRaw.comp (PolyRaw.pair hf hg) BinaryNatArith.natMod_raw

@[fun_prop]
private theorem polyRaw_count {α : Type} [BitstringEncoding α] {l : α → List ℕ} {x : α → ℕ}
    (hl : PolyRaw l) (hx : PolyRaw x) : PolyRaw fun a => (l a).count (x a) := by
  have h : PolyRaw fun a => ((l a).filter fun c => decide (c = x a)).length := by fun_prop
  refine h.congr fun a => ?_
  rw [List.count_eq_length_filter]
  congr 1

private theorem enc_graph (g : CountedGraph) : g.1.length + g.2.length ≤ (bitEncode g).length := by
  rw [PolyRaw.encode_prod, List.length_append, length_delimit]
  have h1 := PolyRaw.length_le_encode_list g.1
  have h2 := PolyRaw.length_le_encode_list g.2
  omega

private theorem enc_fst {β γ : Type} [BitstringEncoding β] [BitstringEncoding γ] (p : β × γ) :
    (bitEncode p.1).length ≤ (bitEncode p).length := by
  rw [PolyRaw.encode_prod, List.length_append, length_delimit]
  omega

private theorem kk_le_three (n : ℕ) (es : List (ℕ × ℕ)) (i : ℕ) : kk n es i ≤ 3 := by
  unfold kk supp; split_ifs <;> simp

private theorem base_le_any (n : ℕ) (es : List (ℕ × ℕ)) (i j : ℕ) : base n es i j ≤ 17 := by
  have h1 := kk_le_three n es i
  have h2 : (supp n es i).count j ≤ 3 := le_trans List.count_le_length (by
    have := kk_le_three n es i; unfold kk at this; exact this)
  unfold base
  split_ifs <;> omega

private theorem wt_le_any (n : ℕ) (es : List (ℕ × ℕ)) (j s : ℕ) :
    wt (ac n es) (bc n es) j s ≤ 500 * (n + es.length + 1) ^ 2 := by
  have hR : Rc n es ≤ 4 * (n + es.length) := by unfold Rc; omega
  have hN : Nc n es / 2 = 2 + 2 * (n + es.length) := by unfold Nc; omega
  have ha : ∀ i j, ac n es i j ≤ 17 + 22 * (4 * (n + es.length)) := fun i j => by
    unfold ac
    have := base_le_any n es i j
    have : (Rc n es - i) * 22 ≤ 22 * (4 * (n + es.length)) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hb : bc n es 0 ≤ 21 + (2 + 2 * (n + es.length)) * (4 * (n + es.length)) * 22 := by
    unfold bc
    rw [hN]
    have := kk_le_three n es 0
    have : (2 + 2 * (n + es.length)) * (Rc n es - 0) * 22 ≤
        (2 + 2 * (n + es.length)) * (4 * (n + es.length)) * 22 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    omega
  set t := n + es.length
  have key : 17 + 22 * (4 * t) + (21 + (2 + 2 * t) * (4 * t) * 22) ≤ 500 * (t + 1) ^ 2 := by
    nlinarith
  unfold wt eW
  split_ifs
  · have := ha 0 j; nlinarith
  · have := ha ((s + 1) / 2) j; nlinarith
  · have := ha (s / 2) 0; omega

private def build (g : CountedGraph) : MinimumCutLinearArrangementInstance :=
  inst (Nc g.1.length g.2) (Rc g.1.length g.2) (ac g.1.length g.2) (bc g.1.length g.2)

private theorem poly_hE : PolyRaw fun g : CountedGraph =>
    hE (Nc g.1.length g.2) (Rc g.1.length g.2) (ac g.1.length g.2) (bc g.1.length g.2) := by
  unfold hE
  refine PolyRaw.listFlatMap (PolyRaw.range (g := fun g : CountedGraph => Nc g.1.length g.2)
    (by unfold Nc; fun_prop) (Polynomial.C 4 + Polynomial.C 4 * Polynomial.X) (fun g => ?_)) ?_
  · have := enc_graph g
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    unfold Nc; omega
  refine PolyRaw.listFlatMap (PolyRaw.range
    (g := fun p : CountedGraph × ℕ => cl (Rc p.1.1.length p.1.2))
    (by unfold cl Rc; fun_prop) (Polynomial.C 8 * Polynomial.X) (fun p => ?_)) ?_
  · have := enc_graph p.1
    have := enc_fst p
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    unfold cl Rc; omega
  refine PolyRaw.listFlatMap (PolyRaw.range
    (g := fun q : (CountedGraph × ℕ) × ℕ =>
      wt (ac q.1.1.1.length q.1.1.2) (bc q.1.1.1.length q.1.1.2) q.1.2 q.2)
    (by unfold wt eW ac bc base kk supp xc sc dc Rc Nc; fun_prop)
    (Polynomial.C 500 * (Polynomial.X + 1) ^ 2) (fun q => ?_)) ?_
  · have h1 := enc_graph q.1.1
    have h2 := enc_fst q.1
    have h3 := enc_fst q
    have h4 := wt_le_any q.1.1.1.length q.1.1.2 q.1.2 q.2
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    refine le_trans h4 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  · unfold eu ev dv mid nS wB cl ac bc base kk supp xc sc dc Rc Nc
    fun_prop

-- The instance is computed from the lists of blanks: take lengths, then build.
private theorem poly_build_lengths :
    PolyRaw fun x : List (List Bool) × List (List (List Bool) × List (List Bool)) =>
      build (x.1, x.2.map fun p => (p.1.length, p.2.length)) := by
  have lengths : PolyRaw
      fun x : List (List Bool) × List (List (List Bool) × List (List Bool)) =>
        (x.1, x.2.map fun p => (p.1.length, p.2.length)) := by
    fun_prop
  refine lengths.comp (g := build) ?_
  have edges := poly_hE
  unfold build inst
  refine PolyRaw.pair ?_ (PolyRaw.pair ?_ ?_)
  · unfold nH nS wB cl ac bc base kk supp xc sc dc Rc Nc
    fun_prop
  · simp only [twoSub_eq]
    refine PolyRaw.listFlatMapIdx edges ?_
    unfold sub3 nH nS wB cl ac bc base kk supp xc sc dc Rc Nc
    fun_prop
  · unfold bc kk supp xc sc dc Rc Nc
    fun_prop

end Machine

/-! ### The reduction -/

section Final

open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

private theorem graph_reduction :
    ∃ F : List Bool → List Bool, IsPolyTime F ∧
      ∀ (n : ℕ) (es : List (ℕ × ℕ)), 3 ≤ n → (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) →
        col3Dec (encodeE n es) =
          minimumCutLinearArrangementTwoSubdivisionPlanarDec (F (encodeE n es)) := by
  obtain ⟨p, hp, parse⟩ := KemenyScore.parseGraph
  obtain ⟨f, hf, henc⟩ := poly_build_lengths
  refine ⟨f ∘ p, hp.comp hf, ?_⟩
  intro n es hn he
  have parsed : p (encodeE n es) =
      bitEncode (blanks n, es.map fun e => (blanks e.1, blanks e.2)) :=
    (parse (n, es)).trans (bitEncode_blankGraph n es).symm
  have hb : build (blanks n, (es.map fun e => (blanks e.1, blanks e.2)).map
      fun q => (q.1.length, q.2.length)) = inst (Nc n es) (Rc n es) (ac n es) (bc n es) := by
    simp [build, blanks, List.map_map, Function.comp_def]
  rw [Function.comp_apply, parsed, henc]
  beta_reduce
  rw [hb]
  unfold minimumCutLinearArrangementTwoSubdivisionPlanarDec
  rw [bitDecode_bitEncode]
  dsimp only
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true]
  simp only [decide_eq_true_eq]
  exact build_spec n es (by omega) he

/-- **SAT reduces to MINIMUM CUT LINEAR ARRANGEMENT (CUTWIDTH) for planar 2-subdivision graphs.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Monien and Sudborough (1988); ISGCI (gc_675); Garey and
Johnson (1979), [GT44]. -/
public theorem satDec_polyManyOneRed_minimumCutLinearArrangementTwoSubdivisionPlanar :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumCutLinearArrangementTwoSubdivisionPlanarDec := by
  obtain ⟨f, hf, correct⟩ := graph_reduction
  refine ⟨f ∘ reduceCol, isPolyTime_reduceCol.comp hf, fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply]
  unfold reduceCol
  split
  · rename_i φ _
    have h := colGood_colSt φ
    exact correct _ _ h.three_le (by simpa only [List.mem_reverse] using h.em_lt)
  · unfold noCol
    exact correct _ _ (by decide) (by decide)

end Final

end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementTwoSubdivisionPlanar

end
