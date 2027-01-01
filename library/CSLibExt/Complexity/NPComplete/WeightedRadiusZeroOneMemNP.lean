/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.WeightedRadiusZeroOneDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.Perm.Basic

/-!
# WEIGHTED RADIUS with lengths zero and one belongs to NP for `K = 1`

For a simple undirected graph on `n` vertices with one length (zero or one) per edge and
`K = 1`, pair the input lengths with a permutation of the edges. A certificate gives this
permutation, a centre and a rank for every vertex. Every noncentre must have a neighbour of
smaller rank; a unit edge may serve only when the smaller rank is below `n` and the larger one
is not. Following predecessors therefore uses at most one unit edge. Conversely, for a feasible
assignment and centre, rank each vertex by the minimum over walks from the centre of `n` times
the total weight plus the number of steps. A path of weight at most one has score below `2n`,
so the last step of a minimising walk to a noncentre passes the check.

The verifier checks the edge list directly. It compares the vertex column with the range of
the supplied table's length, not the range of a binary input. In a yes-instance every vertex
other than the centre is an edge endpoint, which bounds the size of the table constructed below.
-/

namespace MetaMathlibExt.Complexity.NPComplete.WeightedRadiusZeroOne

open MetaMathlibExt BitstringEncoding
open WeightedDiameter (WeightedDiameterInstance Graph edgeLength weightedLength)
open WeightedRadiusTrees (WeightedRadiusFeasible)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Pairs := List (ℕ × ℕ)

/-- Edges in length order, centre, and vertex-rank pairs. -/
private abbrev Certificate := Pairs × ℕ × Pairs

/-- The edge `e` with length `w` can be used to go from row `s` to row `r`. -/
private def allows (n : ℕ) (r s e : ℕ × ℕ) (w : ℕ) : Bool :=
  (decide (e = (s.1, r.1)) || decide (e = (r.1, s.1))) &&
    (decide (w = 0) || (decide (s.2 < n) && !decide (r.2 < n)))

/-- A parent has smaller rank and is joined to the child by a usable labelled edge. -/
private def parent (n : ℕ) (D : Pairs) (C : List ℕ) (r s : ℕ × ℕ) : Bool :=
  decide (s.2 < r.2) && (D.zip C).any fun p => allows n r s p.1 p.2

private theorem parent_iff {n : ℕ} {D : Pairs} {C : List ℕ} {r s : ℕ × ℕ} :
    parent n D C r s = true ↔
      s.2 < r.2 ∧ ∃ p ∈ D.zip C, (p.1 = (s.1, r.1) ∨ p.1 = (r.1, s.1)) ∧
        (p.2 = 0 ∨ s.2 < n ∧ ¬r.2 < n) := by
  simp only [parent, List.any_eq_true, allows, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]

/-- The check on decoded inputs and certificates. -/
private def check (i : WeightedDiameterInstance) (z : Certificate) : Bool :=
  let (n, E, C, K) := i
  let (D, c, R) := z
  decide (E.dedup = E) &&
    E.all (fun e => decide (e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E)) &&
    decide (K = 1) && C.all (fun w => decide (w = 0) || decide (w = 1)) &&
    decide (E.length = D.length) && decide (D.length = C.length) &&
    E.all (fun e => decide (e ∈ D)) && decide (c < n) &&
    decide (R.length = n) && decide (R.map Prod.fst = List.range R.length) &&
    R.all fun r => decide (r.1 = c) || R.any fun s => parent n D C r s

/-! ### Translating between the two orders of the labelled edges -/

private theorem reorder_left {α β : Type} {l l' : List α} {t : List β}
    (hp : l.Perm l') (hl : l'.length = t.length) :
    ∃ u, List.Perm u t ∧ (l.zip u).Perm (l'.zip t) := by
  have h : l.Perm ((l'.zip t).map Prod.fst) := by rwa [List.map_fst_zip hl.le]
  obtain ⟨z, hz, hperm⟩ := (congrFun (congrFun (List.eq_map_comp_perm Prod.fst) l)
    (l'.zip t)).mpr h
  refine ⟨z.map Prod.snd, ?_, ?_⟩
  · simpa only [List.map_snd_zip hl.ge] using hperm.map Prod.snd
  · rw [hz, ← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]
    exact hperm

private theorem reorder_right {E : Pairs} {C L : List ℕ} (hp : C.Perm L)
    (hl : E.length = L.length) : ∃ D, List.Perm D E ∧ (D.zip C).Perm (E.zip L) := by
  obtain ⟨D, hd, hz⟩ := reorder_left hp hl.symm
  exact ⟨D, hd, by simpa only [List.zip_swap] using hz.map Prod.swap⟩

/-- A matching entry of the labelled edge list is the unique match, even up to reversal. -/
private theorem length_of_entry {i : WeightedDiameterInstance} {L : List ℕ}
    (hw : WellFormed i) (hl : i.2.1.length = L.length) {a b : ℕ} {p : (ℕ × ℕ) × ℕ}
    (hp : p ∈ i.2.1.zip L) (he : p.1 = (a, b) ∨ p.1 = (b, a)) :
    edgeLength i L a b = p.2 := by
  have hn : ((i.2.1.zip L).map Prod.fst).Nodup := by
    rw [List.map_fst_zip hl.le]
    exact hw.1.1
  have hmem : ∀ q ∈ i.2.1.zip L, q.1 ∈ i.2.1 := fun q hq => (List.of_mem_zip hq).1
  have hrev := (hw.1.2.1 _ (hmem p hp)).2.2.2
  unfold edgeLength
  cases hf : (i.2.1.zip L).find? (fun q => decide (q.1 = (a, b) ∨ q.1 = (b, a))) with
  | none => exact (List.find?_eq_none.mp hf p hp (decide_eq_true he)).elim
  | some q =>
    have hq := List.mem_of_find?_eq_some hf
    have hqe := List.find?_some hf
    simp only [decide_eq_true_eq] at hqe
    have hm := hmem q hq
    have heq : p.1 = q.1 := by
      rcases he with h | h <;> rcases hqe with h' | h' <;> rw [h, h']
      all_goals exact (hrev (by rw [h]; exact h' ▸ hm)).elim
    rw [List.inj_on_of_nodup_map hn hp hq heq]
    rfl

private theorem weight_concat {i : WeightedDiameterInstance} (L : List ℕ)
    {c u v : Fin i.1} (p : (Graph i).Walk c u) (h : (Graph i).Adj u v) :
    weightedLength i L (p.concat h) = weightedLength i L p + edgeLength i L u v := by
  simp [weightedLength, SimpleGraph.Walk.darts_concat, List.concat_eq_append]

/-! ### Soundness -/

private theorem check_sound {i : WeightedDiameterInstance} {z : Certificate}
    (h : check i z = true) : WellFormed i ∧ WeightedRadiusFeasible i := by
  obtain ⟨n, E, C, K⟩ := i
  obtain ⟨D, c, R⟩ := z
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    List.any_eq_true, List.dedup_eq_self, and_assoc] at h
  obtain ⟨hnd, he, rfl, hb, hed, hdc, hsub, hc, hR, ha, hr⟩ := h
  have hw : WellFormed (n, E, C, 1) :=
    ⟨⟨hnd, he, (hed.trans hdc).symm, Nat.zero_lt_one⟩, hb, rfl⟩
  have hp : E.Perm D := (List.subperm_of_subset hnd fun e h => hsub e h).perm_of_length_le hed.ge
  obtain ⟨L, hl, hz⟩ := reorder_left hp hdc
  let i : WeightedDiameterInstance := (n, E, C, 1)
  let root : Fin n := ⟨c, hc⟩
  rw [hR] at ha
  have hbound (r) (hr : r ∈ R) : r.1 < n := by
    rw [← List.mem_range, ← ha]
    exact List.mem_map_of_mem hr
  have reach : ∀ k, ∀ r ∈ R, r.2 = k → ∀ hv : r.1 < n,
      ∃ p : (Graph i).Walk root ⟨r.1, hv⟩, weightedLength i L p ≤ 1 ∧
        (k < n → weightedLength i L p = 0) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rintro ⟨v, d⟩ hrow rfl hv
      rcases hr _ hrow with hroot | ⟨s, hs, hpar⟩
      · change v = c at hroot
        subst v
        exact ⟨.nil, by simp [weightedLength]⟩
      obtain ⟨hlt, p, hpd, hmatch, hcost⟩ := parent_iff.mp hpar
      obtain ⟨q, hq, hzero⟩ := ih _ hlt s hs rfl (hbound s hs)
      have hpe := hz.mem_iff.mpr hpd
      have hedg := (List.of_mem_zip hpe).1
      have hne := (he _ hedg).2.2.1
      have hadj : (Graph i).Adj ⟨s.1, hbound s hs⟩ ⟨v, hv⟩ := by
        simp only [Graph, i, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
          ne_eq, Fin.mk.injEq]
        rcases hmatch with hm | hm <;> rw [hm] at hedg hne
        · exact ⟨hne, Or.inl hedg⟩
        · exact ⟨Ne.symm hne, Or.inr hedg⟩
      refine ⟨q.concat hadj, ?_⟩
      rw [weight_concat, length_of_entry hw ((hed.trans hdc).trans hl.length_eq.symm) hpe hmatch]
      have hbit := hb _ (List.of_mem_zip hpd).2
      dsimp only at hcost hlt ⊢
      omega
  refine ⟨hw, L, hl, root, fun v => ?_⟩
  have hv : v.val ∈ R.map Prod.fst := by rw [ha]; exact List.mem_range.mpr v.isLt
  obtain ⟨r, hrow, heq⟩ := List.mem_map.mp hv
  obtain ⟨p, hweight, -⟩ := reach _ r hrow rfl (hbound r hrow)
  have hv' : (⟨r.1, hbound r hrow⟩ : Fin n) = v := Fin.ext heq
  rw [← hv']
  refine ⟨p.bypass, p.bypass_isPath, le_trans ?_ hweight⟩
  unfold weightedLength
  exact (p.darts_bypass_sublist_darts.map _).sum_le_sum fun _ _ => Nat.zero_le _

/-! ### Completeness -/

/-- The minimum score is below `2n`. Off the centre, the minimum at the penultimate
vertex plus the cost of the last step is at most the minimum at the given vertex. -/
private theorem ranks {i : WeightedDiameterInstance} {L : List ℕ} {c : Fin i.1}
    (hf : ∀ v, ∃ p : (Graph i).Walk c v, p.IsPath ∧ weightedLength i L p ≤ 1) :
    ∃ d : Fin i.1 → ℕ, (∀ v, d v < 2 * i.1) ∧ ∀ v, v ≠ c →
      ∃ u, (Graph i).Adj u v ∧ d u < d v ∧
        (edgeLength i L u v = 0 ∨ d u < i.1 ∧ ¬d v < i.1) := by
  classical
  let score {v : Fin i.1} (p : (Graph i).Walk c v) := i.1 * weightedLength i L p + p.length
  have hex (v : Fin i.1) : ∃ k, ∃ p : (Graph i).Walk c v, score p = k := by
    obtain ⟨p, -⟩ := hf v
    exact ⟨_, p, rfl⟩
  let d (v : Fin i.1) := Nat.find (hex v)
  have hmin {v} (p : (Graph i).Walk c v) : d v ≤ score p := Nat.find_min' (hex v) ⟨p, rfl⟩
  have hbound (v : Fin i.1) : d v < 2 * i.1 := by
    obtain ⟨p, hp, hw⟩ := hf v
    have hlen := hp.length_lt
    rw [Fintype.card_fin] at hlen
    have hm := Nat.mul_le_mul_left i.1 hw
    apply lt_of_le_of_lt (hmin p)
    unfold score
    omega
  refine ⟨d, hbound, fun v hv => ?_⟩
  obtain ⟨p, hp⟩ := Nat.find_spec (hex v)
  have ha := p.adj_penultimate (fun h => hv h.eq.symm)
  have hs : score (p.dropLast.concat ha) = d v := by rwa [SimpleGraph.Walk.concat_dropLast]
  unfold score at hs
  rw [weight_concat, SimpleGraph.Walk.length_concat, Nat.mul_add] at hs
  have hm := hmin p.dropLast
  unfold score at hm
  refine ⟨p.penultimate, ha, by omega, ?_⟩
  by_cases h : edgeLength i L p.penultimate v = 0
  · exact Or.inl h
  have hle := Nat.mul_le_mul_left i.1 (show 1 ≤ edgeLength i L p.penultimate v by omega)
  have := hbound v
  right
  omega

/-- Coverage by the centre and the endpoints bounds a binary vertex count. -/
private theorem vertex_bound {i : WeightedDiameterInstance} {c : Fin i.1}
    (ha : ∀ v, v ≠ c → ∃ u, (Graph i).Adj u v) : i.1 ≤ 2 * i.2.1.length + 1 := by
  have hsub : List.range i.1 ⊆ c.val :: (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd) := by
    intro a ha'
    have hv := List.mem_range.mp ha'
    by_cases he : a = c.val
    · exact List.mem_cons.mpr (Or.inl he)
    obtain ⟨u, hu⟩ := ha ⟨a, hv⟩ (fun h => he (congrArg Fin.val h))
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hu
    refine List.mem_cons.mpr (Or.inr (List.mem_append.mpr ?_))
    rcases hu.2 with h | h
    · exact Or.inr (List.mem_map.mpr ⟨_, h, rfl⟩)
    · exact Or.inl (List.mem_map.mpr ⟨_, h, rfl⟩)
  have h := (List.subperm_of_subset List.nodup_range hsub).length_le
  simp only [List.length_range, List.length_cons, List.length_append, List.length_map] at h
  omega

private theorem check_complete {i : WeightedDiameterInstance}
    (hw : WellFormed i) (hf : WeightedRadiusFeasible i) :
    ∃ z : Certificate, check i z = true ∧
      (bitEncode z).length ≤ 128 * ((bitEncode i).length + 1) ^ 2 := by
  classical
  obtain ⟨n, E, C, K⟩ := i
  obtain ⟨L, hl, c, hpaths⟩ := hf
  have hk : K = 1 := hw.2.2
  subst K
  have hlen : C.length = E.length := hw.1.2.2.1
  have hel := (hl.length_eq.trans hlen).symm
  obtain ⟨D, hd, hz⟩ := reorder_right hl.symm hel
  have hdc := hd.length_eq.trans hlen.symm
  obtain ⟨d, hb, hstep⟩ := ranks hpaths
  have hn : n ≤ 2 * E.length + 1 := vertex_bound (c := c) (i := (n, E, C, 1)) fun v hv => by
    obtain ⟨u, h, -⟩ := hstep v hv
    exact ⟨u, h⟩
  let row (a : ℕ) := (a, if h : a < n then d ⟨a, h⟩ else 0)
  let R := (List.range n).map row
  have hrow (v : Fin n) : row v = (v.val, d v) := by simp [row]
  have hR : R.length = n := by simp [R]
  have hc : c.val < n := c.isLt
  refine ⟨(D, c.val, R), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      List.any_eq_true, List.dedup_eq_self, and_assoc]
    refine ⟨hw.1.1, hw.1.2.1, trivial, hw.2.1, hd.length_eq.symm, hdc,
      fun _ h => hd.mem_iff.mpr h, hc, hR, ?_, ?_⟩
    · simp [R, List.map_map, row, Function.comp_def]
    · intro r hr
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
      let v : Fin n := ⟨a, List.mem_range.mp ha⟩
      change (row v).1 = c.val ∨ ∃ s ∈ R, parent n D C (row v) s = true
      by_cases hvc : v = c
      · exact Or.inl (congrArg Fin.val hvc)
      obtain ⟨u, hadj, hlt, hcost⟩ := hstep v hvc
      refine Or.inr ⟨row u, List.mem_map.mpr ⟨_, List.mem_range.mpr u.isLt, rfl⟩, ?_⟩
      rw [hrow, hrow, parent_iff]
      simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
      have hmatch : ∃ e ∈ E, e = (u.val, v.val) ∨ e = (v.val, u.val) := by
        rcases hadj.2 with h | h
        · exact ⟨_, h, Or.inl rfl⟩
        · exact ⟨_, h, Or.inr rfl⟩
      obtain ⟨e, he', hmatch⟩ := hmatch
      rw [← List.map_fst_zip hel.le] at he'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he'
      rw [length_of_entry hw hel hp hmatch] at hcost
      exact ⟨hlt, p, hz.mem_iff.mpr hp, hmatch, hcost⟩
  · let m := (bitEncode (n, E, C, 1)).length
    have hex : E.length ≤ m := by
      simp only [m, length_bitEncode_prod]
      have := length_le_length_bitEncode E
      omega
    have small (T : Pairs) (ht : T.length ≤ 2 * m + 1)
        (hb' : ∀ t ∈ T, t.1 < n ∧ t.2 < 2 * n) :
        (bitEncode T).length ≤ 40 * (m + 1) ^ 2 := by
      refine (length_bitEncode_list_le (m := 8 * (m + 1)) ?_).trans ?_
      · intro t ht'
        obtain ⟨ha, hb''⟩ := hb' t ht'
        rw [BinaryNatEncoding.bitEncode_pair_nat_length]
        have := size_le_self t.1
        have := size_le_self t.2
        omega
      · apply le_trans (Nat.mul_le_mul_right _ ht)
        nlinarith
    have bd := small D (by have := hd.length_eq; omega) fun e h => by
      obtain ⟨h₁, h₂, -⟩ := hw.1.2.1 e (hd.mem_iff.mp h)
      exact ⟨h₁, h₂.trans_le (by dsimp; omega)⟩
    have br := small R (by omega) fun r hr => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
      have hv := List.mem_range.mp ha
      simpa only [row, hv, ↓reduceDIte, true_and] using hb ⟨a, hv⟩
    change (bitEncode (D, c.val, R)).length ≤ 128 * (m + 1) ^ 2
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    have := size_le_self c.val
    nlinarith

/-! ### Polynomial time -/

attribute [local fun_prop] PolyRaw.zip in
private theorem polyCheck : PolyRaw (fun p : WeightedDiameterInstance × Certificate =>
    check p.1 p.2) := by
  simp only [check, parent, allows, ne_eq, Bool.decide_and, decide_not]
  fun_prop

/-- **WEIGHTED RADIUS with 0/1 lengths belongs to NP for `K = 1`.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem weightedRadiusZeroOne_mem_NP :
    weightedRadiusZeroOneDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_list (polyCanonical_prod cn cn)
  have dp := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ WeightedRadiusFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod cp (polyCanonical_prod (polyCanonical_list cn) cn)))
    (polyDecodable_prod dn (polyDecodable_prod dp (polyDecodable_prod (polyDecodable_list dn) dn)))
    (polyCanonical_prod cp (polyCanonical_prod cn cp))
    (polyDecodable_prod dp (polyDecodable_prod dn dp)) ?_ polyCheck
    (fun _ _ h => check_sound h) (Polynomial.C 128 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := WeightedDiameterInstance) x <;> simp [weightedRadiusZeroOneDec, hx]
  · rintro i ⟨hw, hf⟩
    simpa using check_complete hw hf

end MetaMathlibExt.Complexity.NPComplete.WeightedRadiusZeroOne
