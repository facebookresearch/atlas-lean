/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CoveringIntegerProgrammingDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.VertexCover

/-!
# SAT reduces to COVERING INTEGER PROGRAMMING

This module proves `satDec_polyManyOneRed_coveringIntegerProgramming`: SAT reduces to COVERING
INTEGER PROGRAMMING.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CoveringIntegerProgramming

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
  (edgesOfBits cliqueToDensest edge_increasing mem_edges)

/-! ### The program of an edge list -/

-- SAT reduces to VERTEX COVER, so it suffices to reduce VERTEX COVER to COVERING INTEGER
-- PROGRAMMING. The variables of the program are the ends of the edges, the first ends of all
-- edges and then their second ends: a variable per vertex would make the program exponentially
-- long in the binary vertex count.
-- Every variable costs 1, and every edge `(u, w)` asks the variables labelled `u` or `w` to sum
-- to at least 1.
private def ends (es : List (ℕ × ℕ)) : List ℕ :=
  es.map Prod.fst ++ es.map Prod.snd

private def coeffs (labels : List ℕ) (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  labels.map fun l => if l = e.1 ∨ l = e.2 then (1, 1) else (0, 1)

private def program (es : List (ℕ × ℕ)) (k : ℕ) : CoveringIntegerProgrammingInstance :=
  ((ends es).length, es.map fun e => (coeffs (ends es) e, (1, 1)),
    (ends es).map fun _ => (1, 1), k)

private theorem wellFormed_program (es : List (ℕ × ℕ)) {k : ℕ} (hk : 0 < k) :
    WellFormed (program es k) := by
  refine ⟨fun r hr => ?_, by simp [program], fun q hq => ?_, hk⟩
  · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hr
    refine ⟨by simp [coeffs, program], fun q hq => ?_, Nat.one_pos, le_refl 1⟩
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hq
    split_ifs <;> simp [InUnit]
  · obtain ⟨l, -, rfl⟩ := List.mem_map.mp hq
    simp [InUnit]

-- The dot product with the entries of `x` read as rationals.
private theorem dot_eq_sum (a : List (ℕ × ℕ)) (x : List ℕ) :
    dot a x = (List.zipWith (fun q (m : ℕ) => toRat q * m) a x).sum := by
  have h : dot a x =
      (List.zipWith (fun q k => toRat q * k) a (x.map fun (m : ℕ) => (m : ℚ))).sum := by
    unfold dot
    congr 2
    induction x <;> simp_all
  rw [h, List.zipWith_map_right]

-- The left side of the constraint of the edge `e`: the sum of the variables labelled by an end
-- of `e`.
private theorem dot_coeffs (labels : List ℕ) (e : ℕ × ℕ) (x : List ℕ) :
    dot (coeffs labels e) x =
      (List.zipWith (fun l (m : ℕ) => if l = e.1 ∨ l = e.2 then (m : ℚ) else 0) labels x).sum := by
  rw [dot_eq_sum]
  induction labels generalizing x with
  | nil => simp [coeffs]
  | cons l labels ih =>
    cases x with
    | nil => simp [coeffs]
    | cons m x =>
      have := ih x
      simp only [coeffs, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at this ⊢
      rw [this]
      split_ifs <;> simp [toRat]

-- The cost of `x`: the sum of its entries.
private theorem dot_costs (labels : List ℕ) {x : List ℕ} (hx : x.length = labels.length) :
    dot (labels.map fun _ => (1, 1)) x = (x.sum : ℚ) := by
  rw [dot_eq_sum]
  induction labels generalizing x with
  | nil => simp_all
  | cons l labels ih =>
    cases x with
    | nil => simp at hx
    | cons m x =>
      have := ih (Nat.succ.inj hx)
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons] at this ⊢
      rw [this]
      simp [toRat]

-- A constraint met by `x` has a variable labelled by an end of its edge with a positive value.
private theorem exists_of_one_le_sum (P : ℕ → Prop) [DecidablePred P] :
    ∀ (labels x : List ℕ),
      1 ≤ (List.zipWith (fun l (m : ℕ) => if P l then (m : ℚ) else 0) labels x).sum →
        ∃ i, ∃ hi : i < labels.length, ∃ hx : i < x.length, P labels[i] ∧ 1 ≤ x[i]
  | [], _, h => by norm_num at h
  | _ :: _, [], h => by norm_num at h
  | l :: labels, m :: x, h => by
    rw [List.zipWith_cons_cons, List.sum_cons] at h
    by_cases hl : P l ∧ 1 ≤ m
    · exact ⟨0, by simp, by simp, hl⟩
    · have hhead : (if P l then (m : ℚ) else 0) ≤ 0 := by
        split_ifs with hp
        · have : m = 0 := by
            by_contra hm
            exact hl ⟨hp, Nat.one_le_iff_ne_zero.mpr hm⟩
          simp [this]
        · exact le_refl 0
      obtain ⟨i, hi, hx, hP⟩ := exists_of_one_le_sum P labels x (by linarith)
      exact ⟨i + 1, by simpa using hi, by simpa using hx, by simpa using hP⟩

-- The left side of a constraint is nonnegative.
private theorem sum_label_nonneg (P : ℕ → Prop) [DecidablePred P] :
    ∀ (labels x : List ℕ),
      0 ≤ (List.zipWith (fun l (m : ℕ) => if P l then (m : ℚ) else 0) labels x).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | l :: labels, m :: x => by
    rw [List.zipWith_cons_cons, List.sum_cons]
    have := sum_label_nonneg P labels x
    split_ifs
    · exact add_nonneg (Nat.cast_nonneg m) this
    · simpa using this

-- A variable labelled by an end of the edge is at most the left side of its constraint.
private theorem le_sum_of_label (P : ℕ → Prop) [DecidablePred P] :
    ∀ (labels x : List ℕ) (j : ℕ) (hj : j < labels.length) (hxj : j < x.length), P labels[j] →
      (x[j] : ℚ) ≤ (List.zipWith (fun l (m : ℕ) => if P l then (m : ℚ) else 0) labels x).sum
  | [], _, _, hj, _, _ => absurd hj (by simp)
  | _ :: _, [], _, _, hxj, _ => absurd hxj (by simp)
  | l :: labels, m :: x, j, hj, hxj, hP => by
    rw [List.zipWith_cons_cons, List.sum_cons]
    have hrest := sum_label_nonneg P labels x
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hP ⊢
      simp only [hP, ↓reduceIte]
      linarith
    | succ j =>
      have hhead : 0 ≤ (if P l then (m : ℚ) else 0) := by split_ifs <;> positivity
      have := le_sum_of_label P labels x j (by simpa using hj) (by simpa using hxj)
        (by simpa using hP)
      simp only [List.getElem_cons_succ]
      linarith

-- The program of `es` with bound `k` has a solution exactly when some set of at most `k` numbers
-- contains an end of every edge of `es`. A solution gives the labels of its positive variables;
-- conversely, a set gives the solution that is 1 at the first variable carrying each of its
-- members, and 0 elsewhere.
private theorem feasible_program_iff {es : List (ℕ × ℕ)} {k : ℕ} :
    CoveringIntegerProgrammingFeasible (program es k) ↔
      ∃ C : Finset ℕ, C.card ≤ k ∧ ∀ e ∈ es, e.1 ∈ C ∨ e.2 ∈ C := by
  set L := ends es with hL
  constructor
  · rintro ⟨x, hx, hrows, hcost⟩
    change x.length = L.length at hx
    have hsum : x.sum ≤ k := by
      have := (dot_costs L hx).symm.trans_le hcost
      exact_mod_cast this
    let pos := (L.zip x).filter fun p => 1 ≤ p.2
    refine ⟨(pos.map Prod.fst).toFinset, ?_, fun e he => ?_⟩
    · have hle : (pos.map Prod.snd).sum ≤ ((L.zip x).map Prod.snd).sum :=
        (List.Sublist.map Prod.snd List.filter_sublist).sum_le_sum fun _ _ => Nat.zero_le _
      rw [List.map_snd_zip (by omega)] at hle
      have hlen : pos.length ≤ (pos.map Prod.snd).sum := by
        simpa using List.length_le_sum_of_one_le (pos.map Prod.snd) fun i hi => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
          exact of_decide_eq_true (List.mem_filter.mp hp).2
      calc (pos.map Prod.fst).toFinset.card ≤ (pos.map Prod.fst).length :=
            List.toFinset_card_le _
        _ = pos.length := List.length_map _
        _ ≤ k := by omega
    · have hrow := hrows _ (List.mem_map.mpr ⟨e, he, rfl⟩)
      simp only [toRat, Nat.cast_one, div_one] at hrow
      rw [dot_coeffs] at hrow
      obtain ⟨i, hi, hxi, hP, hpos⟩ := exists_of_one_le_sum (fun l => l = e.1 ∨ l = e.2) L x hrow
      have hmem : L[i] ∈ (pos.map Prod.fst).toFinset := by
        refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨(L[i], x[i]), ?_, rfl⟩)
        refine List.mem_filter.mpr ⟨?_, decide_eq_true hpos⟩
        have := List.getElem_mem (l := L.zip x) (n := i) (by simp; omega)
        simpa using this
      rcases hP with h | h
      · exact Or.inl (h ▸ hmem)
      · exact Or.inr (h ▸ hmem)
  · rintro ⟨C, hC, hcover⟩
    -- The first positions of the members of `C` that are labels.
    let I : Finset ℕ := (C.filter (· ∈ L)).image fun v => L.idxOf v
    let x : List ℕ := List.ofFn fun i : Fin L.length => if (i : ℕ) ∈ I then 1 else 0
    have hx : x.length = L.length := List.length_ofFn
    refine ⟨x, hx, fun r hr => ?_, ?_⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      simp only [toRat, Nat.cast_one, div_one]
      rw [dot_coeffs]
      -- An end `v ∈ C` of `e` is a label; its first position carries 1.
      obtain ⟨v, hvC, hve⟩ : ∃ v ∈ C, v = e.1 ∨ v = e.2 := by
        rcases hcover e he with h | h
        · exact ⟨_, h, Or.inl rfl⟩
        · exact ⟨_, h, Or.inr rfl⟩
      have hvL : v ∈ L := by
        rw [hL, ends, List.mem_append, List.mem_map, List.mem_map]
        rcases hve with rfl | rfl
        · exact Or.inl ⟨e, he, rfl⟩
        · exact Or.inr ⟨e, he, rfl⟩
      set j := L.idxOf v
      have hj : j < L.length := List.idxOf_lt_length_iff.mpr hvL
      have hLj : L[j] = v := List.getElem_idxOf hj
      have hxj : j < x.length := by omega
      have hle := le_sum_of_label (fun l => l = e.1 ∨ l = e.2) L x j hj hxj (hLj ▸ hve)
      have hxj1 : (x[j] : ℚ) = 1 := by
        have hjI : j ∈ I := Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvC, hvL⟩, rfl⟩
        simp [x, List.getElem_ofFn, hjI]
      exact hxj1 ▸ hle
    · change dot (L.map fun _ => (1, 1)) x ≤ (k : ℚ)
      rw [dot_costs L hx]
      have hcount : x.sum ≤ C.card := by
        rw [List.sum_ofFn, Finset.sum_boole]
        calc (Finset.univ.filter fun i : Fin L.length => (i : ℕ) ∈ I).card ≤ I.card :=
              Finset.card_le_card_of_injOn (fun i => (i : ℕ)) (fun i hi => by simpa using hi)
                (fun a _ b _ h => Fin.ext h)
          _ ≤ (C.filter (· ∈ L)).card := Finset.card_image_le
          _ ≤ C.card := Finset.card_filter_le _ _
      exact_mod_cast hcount.trans hC

/-! ### Covers -/

-- For `k` at most the number `n` of vertices, some set of at most `k` numbers contains an end
-- of every edge listed by the pair bits exactly when the graph has a vertex cover of exactly `k`
-- vertices: the vertices in such a set, padded to `k` vertices, form a vertex cover.
private theorem exists_cover_iff {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) (hk : k ≤ n) :
    (∃ C : Finset ℕ, C.card ≤ k ∧ ∀ e ∈ edgesOfBits n bits, e.1 ∈ C ∨ e.2 ∈ C) ↔
      ∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n)) := by
  constructor
  · rintro ⟨C, hC, hcover⟩
    let T : Finset (Fin n) := Finset.univ.filter fun v => (v : ℕ) ∈ C
    have hT : T.card ≤ k := (Finset.card_le_card_of_injOn (fun v : Fin n => (v : ℕ))
      (fun v hv => by simpa [T] using hv) (fun a _ b _ h => Fin.ext h)).trans hC
    obtain ⟨s, hTs, -, hs⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ T) hT
      (by simpa using hk)
    have key (u w : Fin n) (huw : (u : ℕ) < w) (hbit : adjBits n bits u w = true) :
        u ∈ s ∨ w ∈ s := by
      rcases hcover _ ((mem_edges hb huw w.2).mpr hbit) with h | h
      · exact Or.inl (hTs (by simpa [T] using h))
      · exact Or.inr (hTs (by simpa [T] using h))
    refine ⟨s, hs, fun a b hab => ?_⟩
    rcases Nat.lt_or_gt_of_ne fun h => hab.1 (Fin.ext h) with h | h
    · exact key a b h hab.2
    · exact (key b a h (by rw [adjBits, min_comm, max_comm]; exact hab.2)).symm
  · rintro ⟨s, hs, hcov⟩
    refine ⟨s.map Fin.valEmbedding, by rw [Finset.card_map, hs], fun e he => ?_⟩
    obtain ⟨h1, h2⟩ := edge_increasing he
    have hadj : (toGraph n bits).Adj ⟨e.1, by omega⟩ ⟨e.2, h2⟩ :=
      ⟨fun h => absurd (congrArg Fin.val h) (Nat.ne_of_lt h1), (mem_edges hb h1 h2).mp he⟩
    rcases hcov hadj with h | h
    · exact Or.inl (Finset.mem_map.mpr ⟨_, h, rfl⟩)
    · exact Or.inr (Finset.mem_map.mpr ⟨_, h, rfl⟩)

/-! ### The reduction -/

-- An instance with bound 0, which is not well formed: a no-instance.
private def noInst : CoveringIntegerProgrammingInstance := (0, [], [], 0)

-- A graph instance `(n, es, k, _)` parsed from the input goes to the program of `es` with bound
-- `k` when `0 < k ≤ n`. For `k > n` no vertex cover has exactly `k` vertices; for `k = 0` the
-- empty set is a vertex cover exactly when there is no edge, and the program with no variable,
-- no constraint and bound 1 is a yes-instance.
private def cipOf (p : ℕ × List (ℕ × ℕ) × ℕ × ℕ) : CoveringIntegerProgrammingInstance :=
  if p.1 < p.2.2.1 then noInst
  else if p.2.2.1 = 0 then (if p.2.1.length = 0 then program [] 1 else noInst)
  else program p.2.1 p.2.2.1

private theorem polyProgram :
    PolyRaw (fun p : ℕ × List (ℕ × ℕ) × ℕ × ℕ => program p.2.1 p.2.2.1) := by
  have hes : PolyRaw (fun p : ℕ × List (ℕ × ℕ) × ℕ × ℕ => p.2.1) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have hk : PolyRaw (fun p : ℕ × List (ℕ × ℕ) × ℕ × ℕ => p.2.2.1) :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.snd) PolyRaw.fst
  have hends : PolyRaw (fun p : ℕ × List (ℕ × ℕ) × ℕ × ℕ => ends p.2.1) :=
    PolyRaw.append
      (PolyRaw.listMap (h := fun p : ℕ × List (ℕ × ℕ) × ℕ × ℕ => p.2.1)
        (f := fun (_ : ℕ × List (ℕ × ℕ) × ℕ × ℕ) (e : ℕ × ℕ) => e.1) hes
        (PolyRaw.comp PolyRaw.snd PolyRaw.fst))
      (PolyRaw.listMap (h := fun p : ℕ × List (ℕ × ℕ) × ℕ × ℕ => p.2.1)
        (f := fun (_ : ℕ × List (ℕ × ℕ) × ℕ × ℕ) (e : ℕ × ℕ) => e.2) hes
        (PolyRaw.comp PolyRaw.snd PolyRaw.snd))
  -- The coefficient of the label `r.2` in the constraint of the edge `r.1.2`.
  have hl : PolyRaw (fun r : ((ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (ℕ × ℕ)) × ℕ => r.2) := PolyRaw.snd
  have hu : PolyRaw (fun r : ((ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (ℕ × ℕ)) × ℕ => r.1.2.1) :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.fst
  have hw : PolyRaw (fun r : ((ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (ℕ × ℕ)) × ℕ => r.1.2.2) :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.snd
  have htest : PolyRaw (fun r : ((ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
      decide (r.2 = r.1.2.1) || decide (r.2 = r.1.2.2)) :=
    PolyRaw.boolOp (fun a b => a || b) (PolyRaw.comp (PolyRaw.pair hl hu) PolyRaw.natEq)
      (PolyRaw.comp (PolyRaw.pair hl hw) PolyRaw.natEq)
  have hcoef : PolyRaw (fun r : ((ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
      if r.2 = r.1.2.1 ∨ r.2 = r.1.2.2 then ((1, 1) : ℕ × ℕ) else (0, 1)) := by
    refine (PolyRaw.ite htest (PolyRaw.const ((1, 1) : ℕ × ℕ))
      (PolyRaw.const ((0, 1) : ℕ × ℕ))).congr fun r => ?_
    simp only [Bool.or_eq_true, decide_eq_true_eq]
  have hlabels : PolyRaw (fun q : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (ℕ × ℕ) => ends q.1.2.1) :=
    PolyRaw.comp (g := fun p : ℕ × List (ℕ × ℕ) × ℕ × ℕ => ends p.2.1) PolyRaw.fst hends
  have hrow : PolyRaw (fun q : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (ℕ × ℕ) =>
      (coeffs (ends q.1.2.1) q.2, ((1, 1) : ℕ × ℕ))) :=
    PolyRaw.pair
      (PolyRaw.listMap (h := fun q : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (ℕ × ℕ) => ends q.1.2.1)
        (f := fun (q : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (ℕ × ℕ)) (l : ℕ) =>
          if l = q.2.1 ∨ l = q.2.2 then ((1, 1) : ℕ × ℕ) else (0, 1)) hlabels hcoef)
      (PolyRaw.const _)
  have hrows : PolyRaw (fun p : ℕ × List (ℕ × ℕ) × ℕ × ℕ =>
      p.2.1.map fun e => (coeffs (ends p.2.1) e, ((1, 1) : ℕ × ℕ))) :=
    PolyRaw.listMap (h := fun p : ℕ × List (ℕ × ℕ) × ℕ × ℕ => p.2.1)
      (f := fun (p : ℕ × List (ℕ × ℕ) × ℕ × ℕ) (e : ℕ × ℕ) =>
        (coeffs (ends p.2.1) e, ((1, 1) : ℕ × ℕ))) hes hrow
  have hcosts : PolyRaw (fun p : ℕ × List (ℕ × ℕ) × ℕ × ℕ =>
      (ends p.2.1).map fun _ => ((1, 1) : ℕ × ℕ)) :=
    PolyRaw.listMap (h := fun p : ℕ × List (ℕ × ℕ) × ℕ × ℕ => ends p.2.1)
      (f := fun (_ : ℕ × List (ℕ × ℕ) × ℕ × ℕ) (_ : ℕ) => ((1, 1) : ℕ × ℕ)) hends (PolyRaw.const _)
  have hlen : PolyRaw (fun p : ℕ × List (ℕ × ℕ) × ℕ × ℕ => (ends p.2.1).length) :=
    PolyRaw.comp hends PolyRaw.length
  exact (PolyRaw.pair hlen (PolyRaw.pair hrows (PolyRaw.pair hcosts hk))).congr fun p => rfl

private theorem polyCipOf : PolyRaw cipOf := by
  have hn : PolyRaw (fun p : ℕ × List (ℕ × ℕ) × ℕ × ℕ => p.1) := PolyRaw.fst
  have hk : PolyRaw (fun p : ℕ × List (ℕ × ℕ) × ℕ × ℕ => p.2.2.1) :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.snd) PolyRaw.fst
  have hlen : PolyRaw (fun p : ℕ × List (ℕ × ℕ) × ℕ × ℕ => p.2.1.length) :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.fst) PolyRaw.length
  refine (PolyRaw.ite (PolyRaw.comp (PolyRaw.pair hn hk) PolyRaw.natLt) (PolyRaw.const noInst)
    (PolyRaw.ite (PolyRaw.comp (PolyRaw.pair hk (PolyRaw.const 0)) PolyRaw.natEq)
      (PolyRaw.ite (PolyRaw.comp (PolyRaw.pair hlen (PolyRaw.const 0)) PolyRaw.natEq)
        (PolyRaw.const (program [] 1)) (PolyRaw.const noInst)) polyProgram)).congr fun p => ?_
  simp only [cipOf, decide_eq_true_eq]

-- The map on bit strings: the CLIQUE-to-DENSEST-k-SUBGRAPH conversion parses the graph instance
-- (or gives the empty string, which decodes to nothing), and `cipOf` builds the program.
private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) (cliqueToDensest x)).elim noInst cipOf)

private theorem polyReduce : IsPolyTime reduce := by
  have hc : PolyCanonical (ℕ × List (ℕ × ℕ) × ℕ × ℕ) := by
    repeat' first
      | exact polyCanonical_nat
      | apply polyCanonical_prod
      | apply polyCanonical_list
  have hd : FrameLoop.PolyDecodable (ℕ × List (ℕ × ℕ) × ℕ × ℕ) := by
    repeat' first
      | exact FrameLoop.polyDecodable_nat
      | apply FrameLoop.polyDecodable_prod
      | apply FrameLoop.polyDecodable_list
  exact (Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest.comp
    (PolyRaw.decodeElim hc hd polyCipOf noInst)).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem noInst_rejected : coveringIntegerProgrammingDec (bitEncode noInst) = false := by
  simp [coveringIntegerProgrammingDec, bitDecode_bitEncode, noInst, WellFormed]

private theorem accepts_program {es : List (ℕ × ℕ)} {k : ℕ} (hk : 0 < k) :
    coveringIntegerProgrammingDec (bitEncode (program es k)) = true ↔
      ∃ C : Finset ℕ, C.card ≤ k ∧ ∀ e ∈ es, e.1 ∈ C ∨ e.2 ∈ C := by
  simp only [coveringIntegerProgrammingDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [and_iff_right (wellFormed_program es hk), feasible_program_iff]

-- For `k ≤ n`, the instance `cipOf (n, es, k, _)` is a yes-instance exactly when some set of at
-- most `k` numbers contains an end of every edge of `es`.
private theorem accepts_cipOf {n k c : ℕ} {es : List (ℕ × ℕ)} (hk : k ≤ n) :
    coveringIntegerProgrammingDec (bitEncode (cipOf (n, es, k, c))) = true ↔
      ∃ C : Finset ℕ, C.card ≤ k ∧ ∀ e ∈ es, e.1 ∈ C ∨ e.2 ∈ C := by
  simp only [cipOf, show ¬ n < k by omega, ↓reduceIte]
  split_ifs with hk0 hes
  · subst hk0
    obtain rfl := List.length_eq_zero_iff.mp hes
    rw [accepts_program Nat.one_pos]
    exact iff_of_true ⟨∅, by simp, by simp⟩ ⟨∅, by simp, by simp⟩
  · subst hk0
    rw [noInst_rejected]
    refine iff_of_false (by simp) ?_
    rintro ⟨C, hC, hcover⟩
    obtain ⟨e, he⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hes)
    obtain rfl := Finset.card_eq_zero.mp (Nat.le_zero.mp hC)
    simpa using hcover e he
  · exact accepts_program (Nat.pos_of_ne_zero hk0)

-- Input that the conversion does not parse, such as a bit string that is not a graph instance
-- with one bit per vertex pair, goes to a no-instance.
private theorem rejects_unparsed {x : List Bool} (hx : cliqueToDensest x = []) :
    coveringIntegerProgrammingDec (reduce x) = false := by
  have hnone : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) [] = none := rfl
  simpa only [reduce, hx, hnone, Option.elim_none] using noInst_rejected

private theorem reduce_correct (x : List Bool) :
    vertexCoverDec x = coveringIntegerProgrammingDec (reduce x) := by
  rcases hx : decodeKG x with _ | ⟨k, n, bits⟩
  · rw [rejects_unparsed (by simp [cliqueToDensest, hx])]
    exact kgDec_of_decodeKG_eq_none hx
  obtain rfl := decodeKG_eq_some_iff.mp hx
  by_cases hb : bits.length = (pairs n).length
  · rw [reduce, show cliqueToDensest (encodeKG k n bits) =
      bitEncode (n, edgesOfBits n bits, k, k.choose 2) by simp [cliqueToDensest, hb],
      bitDecode_bitEncode, Option.elim_some]
    refine Bool.eq_iff_iff.mpr ?_
    rw [vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hb]
    by_cases hkn : k ≤ n
    · rw [← exists_cover_iff hb hkn, accepts_cipOf hkn]
    · rw [show cipOf (n, edgesOfBits n bits, k, k.choose 2) = noInst by
        simp [cipOf, Nat.lt_of_not_le hkn], noInst_rejected]
      refine iff_of_false ?_ (by simp)
      rintro ⟨s, hs, -⟩
      exact hkn (hs ▸ (s.card_le_univ.trans_eq (Fintype.card_fin n)))
  · rw [rejects_unparsed (by simp [cliqueToDensest, hb])]
    exact Bool.eq_false_iff.mpr fun h => hb (kgDec_encodeKG_eq_true.mp h).1

/-- **SAT reduces to COVERING INTEGER PROGRAMMING.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MINIMUM COVERING INTEGER PROGRAMMING;
Srinivasan (1999); Karp (1972). -/
public theorem satDec_polyManyOneRed_coveringIntegerProgramming :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec coveringIntegerProgrammingDec :=
  (vertexCoverDec_npHard _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.CoveringIntegerProgramming
