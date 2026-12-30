/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.AchromaticNumberIntervalGraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Order.Interval.Set.Basic

/-!
# ACHROMATIC NUMBER OF INTERVAL GRAPHS belongs to NP

Proves `achromaticNumberIntervalGraphs_mem_NP`. Membership is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.AchromaticNumberIntervalGraphs

open MetaMathlibExt BitstringEncoding ComplexityTheory
open AchromaticNumber (AchromaticNumberInstance AchromaticNumberFeasible)
open IntervalGraphCompletion (IsIntervalGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod
  length_le_length_bitEncode)

-- A certificate for an instance `(n, E, K)` is a list of rows `(v, c, a, b)`, each giving the
-- vertex `v` the color `c` and the closed interval `[a, b]` with natural endpoints. Every endpoint
-- of an edge needs a row; an isolated vertex needs none.
private abbrev Row := ℕ × ℕ × ℕ × ℕ

/-! ### The decoded check -/

-- Some entry of `E` joins `u` and `v`, in either order.
private def adj (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  decide ((u, v) ∈ E) || decide ((v, u) ∈ E)

private theorem adj_iff {E : List (ℕ × ℕ)} {u v : ℕ} :
    adj E u v = true ↔ (u, v) ∈ E ∨ (v, u) ∈ E := by simp [adj]

-- Two rows of one vertex are equal. For rows of distinct vertices, the intervals (nonempty by
-- `check`) meet exactly when the vertices are adjacent, adjacent vertices have distinct colors, and
-- two distinct colors are the colors in the rows of two adjacent vertices.
private def pairOk (E : List (ℕ × ℕ)) (L : List Row) (x y : Row) : Bool :=
  if x.1 = y.1 then decide (x = y) else
    decide ((decide (x.2.2.1 ≤ y.2.2.2) && decide (y.2.2.1 ≤ x.2.2.2)) = adj E x.1 y.1) &&
      if x.2.1 = y.2.1 then !adj E x.1 y.1 else
        L.any fun z => L.any fun w =>
          decide (z.2.1 = x.2.1) && decide (w.2.1 = y.2.1) && adj E z.1 w.1

-- The edge list is well formed and its endpoints have rows. Every row has a vertex below `n`, a
-- nonempty interval and a color that is `0` or the successor of another row's color, and passes
-- `pairOk` with every row. Some row has a color `c` with `c + 1 = K`, or `K = 1` and `0 < n`.
private def check (n K : ℕ) (E : List (ℕ × ℕ)) (L : List Row) : Bool :=
  decide (E.dedup = E) &&
  (E.all fun e => decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2) &&
    !decide ((e.2, e.1) ∈ E) && (L.any fun x => decide (x.1 = e.1)) &&
    L.any fun x => decide (x.1 = e.2)) &&
  (L.all fun x => decide (x.1 < n) && decide (x.2.2.1 ≤ x.2.2.2) &&
    (decide (x.2.1 = 0) || L.any fun y => decide (y.2.1 + 1 = x.2.1)) && L.all (pairOk E L x)) &&
  (decide (K = 1) && decide (0 < n) || L.any fun x => decide (x.2.1 + 1 = K))

attribute [local fun_prop] PolyRaw.le in
private theorem polyRaw_check : PolyRaw fun z : AchromaticNumberInstance × List Row =>
    check z.1.1 z.1.2.2 z.1.2.1 z.2 := by
  unfold check pairOk adj
  fun_prop

private theorem check_iff {n K : ℕ} {E : List (ℕ × ℕ)} {L : List Row} :
    check n K E L = true ↔ E.Nodup ∧
      (∀ e ∈ E, (e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) ∧
        (∃ x ∈ L, x.1 = e.1) ∧ ∃ x ∈ L, x.1 = e.2) ∧
      (∀ x ∈ L, x.1 < n ∧ x.2.2.1 ≤ x.2.2.2 ∧ (x.2.1 = 0 ∨ ∃ y ∈ L, y.2.1 + 1 = x.2.1) ∧
        ∀ y ∈ L, pairOk E L x y = true) ∧
      (K = 1 ∧ 0 < n ∨ ∃ x ∈ L, x.2.1 + 1 = K) := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, List.dedup_eq_self, and_assoc,
    ne_eq]

private theorem icc_meet {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (Set.Icc a b ∩ Set.Icc c d).Nonempty ↔ a ≤ d ∧ c ≤ b := by
  rw [Set.Icc_inter_Icc, Set.nonempty_Icc, max_le_iff, le_min_iff, le_min_iff]
  tauto

private theorem edgeGraph_adj {n : ℕ} {E : List (ℕ × ℕ)} {u v : Fin n} (huv : u ≠ v) :
    (Cslib.Complexity.Karp.edgeGraph n E).Adj u v ↔ adj E u v = true := by
  simp [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, huv, adj_iff]

/-! ### Soundness -/

-- An instance with an accepted certificate is well formed and feasible.
private theorem sound {n K : ℕ} {E : List (ℕ × ℕ)} {L : List Row} (h : check n K E L = true) :
    WellFormed (n, E, K) ∧ AchromaticNumberFeasible (n, E, K) := by
  obtain ⟨hnd, hE, hL, hK⟩ := check_iff.1 h
  have same {x y : Row} (hx : x ∈ L) (hy : y ∈ L) (hxy : x.1 = y.1) : x = y := by
    simpa [pairOk, hxy] using (hL x hx).2.2.2 y hy
  have diff {x y : Row} (hx : x ∈ L) (hy : y ∈ L) (hxy : x.1 ≠ y.1) :
      ((x.2.2.1 ≤ y.2.2.2 ∧ y.2.2.1 ≤ x.2.2.2) ↔ adj E x.1 y.1 = true) ∧
        if x.2.1 = y.2.1 then adj E x.1 y.1 = false else
          ∃ z ∈ L, ∃ w ∈ L, z.2.1 = x.2.1 ∧ w.2.1 = y.2.1 ∧ adj E z.1 w.1 = true := by
    have h := (hL x hx).2.2.2 y hy
    rw [pairOk, ite_eq_right hxy, Bool.and_eq_true, decide_eq_true_eq, Bool.eq_iff_iff] at h
    refine ⟨by simpa using h.1, ?_⟩
    have h2 := h.2
    split_ifs at h2 ⊢ <;> simpa [and_assoc] using h2
  -- A vertex without a row takes the color `0` and a point beyond all intervals of `L`.
  obtain ⟨M, hM⟩ : ∃ M, ∀ x ∈ L, x.2.2.2 < M :=
    ⟨(L.map fun x => x.2.2.2).sum + 1, fun x hx =>
      Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_map_of_mem hx))⟩
  have hrow (v : ℕ) : ∃ r : Row, r.1 = v ∧ r.2.2.1 ≤ r.2.2.2 ∧
      (r ∈ L ∨ r.2 = (0, M + v, M + v) ∧ ∀ x ∈ L, x.1 ≠ v) := by
    by_cases hv : ∃ x ∈ L, x.1 = v
    · obtain ⟨x, hx, rfl⟩ := hv
      exact ⟨x, rfl, (hL x hx).2.1, Or.inl hx⟩
    · exact ⟨(v, 0, M + v, M + v), rfl, le_rfl, Or.inr ⟨rfl, fun x hx h => hv ⟨x, hx, h⟩⟩⟩
  choose row hrv hrle hr using hrow
  have hin {v : ℕ} (hv : ∃ x ∈ L, x.1 = v) : row v ∈ L := (hr v).resolve_right fun h => by
    obtain ⟨x, hx, hxv⟩ := hv
    exact h.2 x hx hxv
  have hends {u v : ℕ} (huv : adj E u v = true) : row u ∈ L ∧ row v ∈ L := by
    rcases adj_iff.1 huv with h | h
    · exact ⟨hin (hE _ h).2.1, hin (hE _ h).2.2⟩
    · exact ⟨hin (hE _ h).2.2, hin (hE _ h).2.1⟩
  have hrow' {x : Row} (hx : x ∈ L) : row x.1 = x := same (hin ⟨x, hx, rfl⟩) hx (hrv _)
  have hK0 : 0 < K := by
    rcases hK with h | ⟨x, -, h⟩ <;> omega
  refine ⟨⟨⟨hnd, fun e he => (hE e he).1⟩, ⟨fun v => ((row v).2.2.1 : ℝ),
    fun v => ((row v).2.2.2 : ℝ), fun v => Nat.cast_le.2 (hrle v), fun u v huv => ?_⟩, hK0⟩, ?_⟩
  · have hne : (u : ℕ) ≠ v := fun h => huv (Fin.ext h)
    rw [edgeGraph_adj huv, icc_meet (Nat.cast_le.2 (hrle u)) (Nat.cast_le.2 (hrle v)),
      Nat.cast_le, Nat.cast_le]
    by_cases huv' : row u ∈ L ∧ row v ∈ L
    · simpa only [hrv] using (diff huv'.1 huv'.2 (by simpa only [hrv] using hne)).1.symm
    · refine iff_of_false (fun h => huv' (hends h)) ?_
      rcases hr u with hu | ⟨hu, -⟩ <;> rcases hr v with hv | ⟨hv, -⟩
      · exact absurd ⟨hu, hv⟩ huv'
      · have := hM _ hu
        simp only [hv]
        omega
      · have := hM _ hv
        simp only [hu]
        omega
      · simp only [hu, hv]
        omega
  -- The colors of the rows are closed under predecessors.
  have hdown (m : ℕ) : ∀ x ∈ L, x.2.1 = m → ∀ c ≤ m, ∃ y ∈ L, y.2.1 = c := by
    induction m with
    | zero => exact fun x hx hxm c hc => ⟨x, hx, by omega⟩
    | succ m ih =>
      intro x hx hxm c hc
      rcases Nat.le_succ_iff.1 hc with hc | rfl
      · obtain ⟨y, hy, hyx⟩ := (hL x hx).2.2.1.resolve_left (by omega)
        exact ih y hy (by omega) c hc
      · exact ⟨x, hx, hxm⟩
  obtain ⟨m, hm, hmax⟩ := (insert 0 (L.map fun x => x.2.1).toFinset).exists_max_image id
    ⟨0, Finset.mem_insert_self _ _⟩
  simp only [Finset.mem_insert, List.mem_toFinset, List.mem_map, id_eq, forall_eq_or_imp,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hm hmax
  have hcol {v : ℕ} (hv : v < n) :
      ((List.range n).map fun v => (row v).2.1).getD v 0 = (row v).2.1 := by
    simp [List.getD_eq_getElem?_getD, hv]
  have hof {x : Row} (hx : x ∈ L) :
      ((List.range n).map fun v => (row v).2.1).getD x.1 0 = x.2.1 := by
    rw [hcol (hL x hx).1, hrow' hx]
  have hrows {c : ℕ} (hc : c < m + 1) : (∃ x ∈ L, x.2.1 = c) ∨ m = 0 ∧ L = [] := by
    rcases hm with rfl | ⟨x, hx, hxm⟩
    · rcases L.eq_nil_or_concat with h | ⟨l, x, rfl⟩
      · exact Or.inr ⟨rfl, h⟩
      · exact Or.inl (hdown _ x (by simp) rfl c (by omega))
    · exact Or.inl (hdown m x hx hxm c (by omega))
  refine ⟨m + 1, ?_, (List.range n).map fun v => (row v).2.1, by simp, fun v hv => ?_,
    fun c hc => ?_, fun e he => ?_, fun a ha b hb hab => ?_⟩
  · rcases hK with ⟨h, -⟩ | ⟨x, hx, h⟩
    · exact h.le.trans (by omega)
    · have := hmax.2 x hx
      change K ≤ m + 1
      omega
  · rw [hcol hv]
    rcases hr v with h | ⟨h, -⟩
    · exact Nat.lt_succ_of_le (hmax.2 _ h)
    · simp [h]
  · rcases hrows hc with ⟨x, hx, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨x.1, (hL x hx).1, hof hx⟩
    · have hn : 0 < n := (show K = 1 ∧ 0 < n by simpa using hK).2
      refine ⟨0, hn, ?_⟩
      rw [hcol hn, ((hr 0).resolve_left (by simp)).1]
      exact (Nat.lt_one_iff.1 hc).symm
  · obtain ⟨⟨h₁, h₂, h₃, -⟩, h₄, h₅⟩ := hE e he
    rw [hcol h₁, hcol h₂]
    intro heq
    have h := (diff (hin h₄) (hin h₅) (by simpa only [hrv] using h₃)).2
    rw [ite_eq_left heq, hrv, hrv, ← Bool.not_eq_true, adj_iff] at h
    exact h (Or.inl he)
  · obtain ⟨x, hx, rfl⟩ := (hrows ha).resolve_right (by omega)
    obtain ⟨y, hy, rfl⟩ := (hrows hb).resolve_right (by omega)
    have h := (diff hx hy fun h => hab (by rw [same hx hy h])).2
    rw [ite_eq_right hab] at h
    obtain ⟨z, hz, w, hw, hzx, hwy, h | h⟩ := by simpa only [adj_iff] using h
    · exact ⟨_, h, Or.inl ⟨(hof hz).trans hzx, (hof hw).trans hwy⟩⟩
    · exact ⟨_, h, Or.inr ⟨(hof hw).trans hwy, (hof hz).trans hzx⟩⟩

/-! ### Completeness -/

-- An interval graph on `Fin n` has a model by intervals `[a u, b u]` with natural endpoints at most
-- `n`: replace each real endpoint by the number of right endpoints below it. This preserves the
-- comparisons of a left with a right endpoint, hence also which intervals meet.
private theorem exists_nat_model {n : ℕ} {H : SimpleGraph (Fin n)} (h : IsIntervalGraph H) :
    ∃ a b : ℕ → ℕ, (∀ u : Fin n, a u ≤ b u ∧ b u ≤ n) ∧
      ∀ u v : Fin n, u ≠ v → (H.Adj u v ↔ a u ≤ b v ∧ a v ≤ b u) := by
  classical
  obtain ⟨l, r, hlr, hadj⟩ := h
  let rk (t : ℝ) : ℕ := (Finset.univ.filter fun w => r w < t).card
  have hrk (t : ℝ) (v : Fin n) : rk t ≤ rk (r v) ↔ t ≤ r v := by
    refine ⟨fun h => ?_, fun h => Finset.card_le_card
      (Finset.monotone_filter_right _ fun w _ hw => lt_of_lt_of_le hw h)⟩
    by_contra! hlt
    refine absurd h (not_le.2 (Finset.card_lt_card ⟨Finset.monotone_filter_right _
      fun w _ hw => lt_trans hw hlt, fun hs => ?_⟩))
    simpa using hs (Finset.mem_filter.2 ⟨Finset.mem_univ v, hlt⟩)
  refine ⟨Function.extend Fin.val (fun u => rk (l u)) 0,
    Function.extend Fin.val (fun u => rk (r u)) 0, fun u => ?_, fun u v huv => ?_⟩
  · simp only [Fin.val_injective.extend_apply, hrk]
    exact ⟨hlr u, (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)⟩
  · simp only [Fin.val_injective.extend_apply, hrk]
    rw [hadj u v huv, icc_meet (hlr u) (hlr v)]

-- A well-formed feasible instance has an accepted certificate with two rows for each edge and all
-- entries at most `n`.
private theorem complete {n K : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E, K))
    (hf : AchromaticNumberFeasible (n, E, K)) :
    ∃ L : List Row, check n K E L = true ∧ L.length = 2 * E.length ∧
      ∀ x ∈ L, x.1 ≤ n ∧ x.2.1 ≤ n ∧ x.2.2.1 ≤ n ∧ x.2.2.2 ≤ n := by
  obtain ⟨⟨hnd, hE⟩, hint, hK⟩ := hw
  obtain ⟨a, b, hab, hadj⟩ := exists_nat_model hint
  obtain ⟨q, hKq, coloring, -, hlt, hused, hprop, hcomp⟩ := hf
  dsimp only at hK hKq hlt hused hprop hcomp hE hnd hab hadj
  obtain ⟨col, hcol⟩ : ∃ col : ℕ → ℕ, ∀ v, coloring.getD v 0 = col v := ⟨_, fun _ => rfl⟩
  simp only [hcol] at hlt hused hprop hcomp
  -- Every color is used, so there are at most `n` of them.
  have hqn : q ≤ n := by
    have : Finset.range q ⊆ (Finset.range n).image col := fun c hc => by
      obtain ⟨v, hv, hvc⟩ := hused c (Finset.mem_range.1 hc)
      exact Finset.mem_image.2 ⟨v, Finset.mem_range.2 hv, hvc⟩
    simpa using (Finset.card_le_card this).trans Finset.card_image_le
  let row (u : ℕ) : Row := (u, col u, a u, b u)
  let L : List Row := E.flatMap fun e => [row e.1, row e.2]
  have hends {e : ℕ × ℕ} (he : e ∈ E) : row e.1 ∈ L ∧ row e.2 ∈ L :=
    ⟨List.mem_flatMap.2 ⟨e, he, by simp⟩, List.mem_flatMap.2 ⟨e, he, by simp⟩⟩
  have hrow {x : Row} (hx : x ∈ L) : ∃ u < n, x = row u := by
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.1 hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨_, (hE e he).1, rfl⟩
    · exact ⟨_, (hE e he).2.1, rfl⟩
  have hon {c d : ℕ} (hc : c < q) (hd : d < q) (hcd : c ≠ d) :
      ∃ z ∈ L, ∃ w ∈ L, z.2.1 = c ∧ w.2.1 = d ∧ adj E z.1 w.1 = true := by
    obtain ⟨e, he, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := hcomp c hc d hd hcd
    · exact ⟨_, (hends he).1, _, (hends he).2, h₁, h₂, adj_iff.2 (Or.inl he)⟩
    · exact ⟨_, (hends he).2, _, (hends he).1, h₂, h₁, adj_iff.2 (Or.inr he)⟩
  refine ⟨L, check_iff.2 ⟨hnd, fun e he => ⟨hE e he, ⟨_, (hends he).1, rfl⟩,
    ⟨_, (hends he).2, rfl⟩⟩, fun x hx => ?_, ?_⟩, ?_, fun x hx => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := hrow hx
    refine ⟨hu, (hab ⟨u, hu⟩).1, ?_, fun y hy => ?_⟩
    · by_cases h0 : col u = 0
      · exact Or.inl h0
      · have := hlt u hu
        obtain ⟨z, hz, -, -, hzc, -⟩ := hon (c := col u - 1) (d := col u) (by omega) this (by omega)
        exact Or.inr ⟨z, hz, by change _ = col u; omega⟩
    · obtain ⟨v, hv, rfl⟩ := hrow hy
      by_cases huv : u = v
      · simp [pairOk, huv]
      rw [pairOk, ite_eq_right huv, Bool.and_eq_true, decide_eq_true_eq, Bool.eq_iff_iff]
      have hne : (⟨u, hu⟩ : Fin n) ≠ ⟨v, hv⟩ := fun h => huv (Fin.mk.inj h)
      refine ⟨by simpa [row] using ((edgeGraph_adj hne).symm.trans (hadj _ _ hne)).symm, ?_⟩
      by_cases hc : col u = col v
      · rw [ite_eq_left hc, Bool.not_eq_true', ← Bool.not_eq_true, adj_iff]
        rintro (h | h)
        · exact hprop _ h hc
        · exact hprop _ h hc.symm
      · rw [ite_eq_right hc]
        simpa [and_assoc] using hon (hlt u hu) (hlt v hv) hc
  · by_cases h1 : K = 1
    · exact Or.inl ⟨h1, by omega⟩
    · obtain ⟨z, hz, -, -, hzc, -⟩ := hon (c := K - 1) (d := 0) (by omega) (by omega) (by omega)
      exact Or.inr ⟨z, hz, by omega⟩
  · simp [L, List.length_flatMap, mul_comm]
  · obtain ⟨u, hu, rfl⟩ := hrow hx
    have := hab ⟨u, hu⟩
    exact ⟨hu.le, (hlt u hu).le.trans hqn, this.1.trans this.2, this.2⟩

/-! ### Membership in NP -/

/-- **ACHROMATIC NUMBER OF INTERVAL GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem achromaticNumberIntervalGraphs_mem_NP :
    achromaticNumberIntervalGraphsDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_prod cn cn))))
    (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_prod dn dn))))
    (P := fun i => WellFormed i ∧ AchromaticNumberFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ h => sound h) (Polynomial.C 7 * Polynomial.X ^ 2) (fun ⟨n, E, K⟩ hi => ?_)
  · unfold achromaticNumberIntervalGraphsDec
    cases bitDecode (α := AchromaticNumberInstance) x <;> simp
  · obtain ⟨L, hL, hlen, hle⟩ := complete hi.1 hi.2
    refine ⟨L, hL, ?_⟩
    have hrow : ∀ x ∈ L, (bitEncode x).length ≤ 7 * n.size + 3 := fun x hx => by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hle x hx
      have := Nat.size_le_size h₁
      have := Nat.size_le_size h₂
      have := Nat.size_le_size h₃
      have := Nat.size_le_size h₄
      simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    have hE := length_le_length_bitEncode E
    have hN : (bitEncode (n, E, K)).length =
        2 * n.size + 1 + (2 * (bitEncode E).length + 1 + K.size) := by
      simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    generalize (bitEncode (n, E, K)).length = N at hN ⊢
    calc (bitEncode L).length ≤ L.length * (2 * (7 * n.size + 3) + 1) :=
          length_bitEncode_list_le hrow
      _ ≤ N * (7 * N) := Nat.mul_le_mul (by omega) (by omega)
      _ = 7 * N ^ 2 := by ring

end MetaMathlibExt.Complexity.NPComplete.AchromaticNumberIntervalGraphs
