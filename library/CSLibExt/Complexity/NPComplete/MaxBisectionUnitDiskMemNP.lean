/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaxBisectionUnitDiskDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameRows
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Tactic.Linarith

/-!
# MAXIMUM BISECTION on unit disk graphs belongs to NP

This module proves `maxBisectionUnitDisk_mem_NP`: a certificate is a bisection with `K` crossing
edges, and the check compares squared distances between rational centres as natural numbers.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaxBisectionUnitDisk

open MetaMathlibExt.Complexity.NPComplete.PlanarKMeans (RatCode point)
open MetaMathlibExt.Complexity.NPComplete.UnitDiskDominatingSet (unitDiskGraph)
open MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs

/-! ### Rational centres -/

-- The value of `a` minus the value of `b` is `(hi a b - lo a b) / (a.2 * b.2)`.
private def hi (a b : RatCode) : ℕ := a.1.1 * b.2 + b.1.2 * a.2

private def lo (a b : RatCode) : ℕ := a.1.2 * b.2 + b.1.1 * a.2

private theorem val_sub {a b : RatCode} (ha : 0 < a.2) (hb : 0 < b.2) :
    ((a.val : ℚ) : ℝ) - (b.val : ℝ) = ((hi a b : ℝ) - lo a b) / ((a.2 : ℝ) * b.2) := by
  have ha' : (a.2 : ℝ) ≠ 0 := by positivity
  have hb' : (b.2 : ℝ) ≠ 0 := by positivity
  simp only [RatCode.val, hi, lo]
  push_cast
  field_simp
  ring

private theorem val_eq_iff {a b : RatCode} (ha : 0 < a.2) (hb : 0 < b.2) :
    a.val = b.val ↔ hi a b = lo a b := by
  have hd : (a.2 : ℝ) * b.2 ≠ 0 := by positivity
  rw [← @Rat.cast_inj ℝ, ← sub_eq_zero, val_sub ha hb, div_eq_zero_iff, or_iff_left hd,
    sub_eq_zero, Nat.cast_inj]

-- Two centres are at distance at most `1`: with `u - v` and `u' - v'` the numerators of the
-- coordinate differences over `w` and `w'`, `(u - v)² w'² + (u' - v')² w² ≤ w² w'²`.
private def nearB (p q : RatCode × RatCode) : Bool :=
  let u := hi p.1 q.1
  let v := lo p.1 q.1
  let w := p.1.2 * q.1.2
  let u' := hi p.2 q.2
  let v' := lo p.2 q.2
  let w' := p.2.2 * q.2.2
  !decide (w * w * (w' * w') + (u * v + u * v) * (w' * w') + (u' * v' + u' * v') * (w * w) <
    (u * u + v * v) * (w' * w') + (u' * u' + v' * v') * (w * w))

-- Two centres coincide.
private def sameB (p q : RatCode × RatCode) : Bool :=
  decide (hi p.1 q.1 = lo p.1 q.1) && decide (hi p.2 q.2 = lo p.2 q.2)

private theorem nearB_iff {p q : RatCode × RatCode} (hp : 0 < p.1.2 ∧ 0 < p.2.2)
    (hq : 0 < q.1.2 ∧ 0 < q.2.2) : nearB p q = true ↔ dist (point p) (point q) ≤ 1 := by
  have h₁ := val_sub hp.1 hq.1
  have h₂ := val_sub hp.2 hq.2
  have hw : (0 : ℝ) < (p.1.2 : ℝ) * q.1.2 := by have := hp.1; have := hq.1; positivity
  have hw' : (0 : ℝ) < (p.2.2 : ℝ) * q.2.2 := by have := hp.2; have := hq.2; positivity
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_left zero_le_one, one_pow]
  simp only [Fin.sum_univ_two, point, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.dist_eq, sq_abs]
  rw [h₁, h₂, div_pow, div_pow, div_add_div _ _ (by positivity) (by positivity),
    div_le_one (by positivity)]
  simp only [nearB, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  rw [← @Nat.cast_le ℝ]
  push_cast
  constructor <;> intro h <;> nlinarith [h]

private theorem sameB_iff {p q : RatCode × RatCode} (hp : 0 < p.1.2 ∧ 0 < p.2.2)
    (hq : 0 < q.1.2 ∧ 0 < q.2.2) :
    sameB p q = true ↔ (p.1.val, p.2.val) = (q.1.val, q.2.val) := by
  rw [Prod.ext_iff, val_eq_iff hp.1 hq.1, val_eq_iff hp.2 hq.2]
  simp only [sameB, Bool.and_eq_true, decide_eq_true_eq]

/-! ### Certificates -/

-- A certificate `(h, S, X, N)`: the side `S` of `h` vertices, the positions in the edge list of
-- `K` edges crossing it, and a list `N` of all vertices.
private abbrev Cert : Type := ℕ × List ℕ × List ℕ × List ℕ

-- The point read at a position outside the list.
private abbrev origin : RatCode × RatCode := (((0, 0), 0), ((0, 0), 0))

-- The decoded check.
private def Valid (i : MaxCutUnitDiskGraphsInstance) (q : Cert) : Prop :=
  (∀ p ∈ i.1, 0 < p.1.2 ∧ 0 < p.2.2) ∧ i.2.1.Nodup ∧
    (∀ e ∈ i.2.1, e.1 < i.1.length ∧ e.2 < i.1.length ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    0 < i.2.2 ∧ q.2.2.2.Nodup ∧ (∀ a ∈ q.2.2.2, a < i.1.length) ∧
    q.2.2.2.length = i.1.length ∧
    (∀ e ∈ i.2.1, nearB (i.1.getD e.1 origin) (i.1.getD e.2 origin) = true) ∧
    (∀ a ∈ q.2.2.2, ∀ b ∈ q.2.2.2, a = b ∨ (sameB (i.1.getD a origin) (i.1.getD b origin) = false ∧
      (nearB (i.1.getD a origin) (i.1.getD b origin) = false ∨ (a, b) ∈ i.2.1 ∨ (b, a) ∈ i.2.1))) ∧
    q.2.1.Nodup ∧ (∀ v ∈ q.2.1, v < i.1.length) ∧ q.2.1.length = q.1 ∧
    (i.1.length = q.1 + q.1 ∨ i.1.length = q.1 + q.1 + 1) ∧
    q.2.2.1.Nodup ∧ q.2.2.1.length = i.2.2 ∧
    ∀ j ∈ q.2.2.1, j < i.2.1.length ∧
      ((i.2.1.getD j (0, 0)).1 ∈ q.2.1 ↔ (i.2.1.getD j (0, 0)).2 ∉ q.2.1)

-- Size bounds on a certificate, for the length of its encoding.
private def Small (i : MaxCutUnitDiskGraphsInstance) (q : Cert) : Prop :=
  q.1 ≤ i.1.length ∧ q.2.1.length ≤ i.1.length ∧ (∀ v ∈ q.2.1, v < i.1.length) ∧
    q.2.2.1.length ≤ i.2.1.length ∧ (∀ j ∈ q.2.2.1, j < i.2.1.length) ∧
    q.2.2.2.length = i.1.length ∧ ∀ a ∈ q.2.2.2, a < i.1.length

private theorem sound_of_valid {i : MaxCutUnitDiskGraphsInstance} {q : Cert} (h : Valid i q) :
    MaxCutUnitDiskGraphs.WellFormed i ∧ MaxBisectionUnitDiskFeasible i := by
  classical
  obtain ⟨P, E, K⟩ := i
  obtain ⟨c, S, X, N⟩ := q
  dsimp only [Valid] at h
  obtain ⟨hpos, hnd, hes, hK, hNnd, hNlt, hNlen, hnear, hpair, hSnd, hSlt, hSlen, hc, hXnd,
    hXlen, hX⟩ := h
  dsimp only [MaxCutUnitDiskGraphs.WellFormed, MaxBisectionUnitDiskFeasible,
    MaxBisectionPlanar.MaxBisectionFeasible, toMaxCut, MaxCut.WellFormed]
  have hpos' : ∀ p ∈ P, 0 < p.1.2 ∧ 0 < p.2.2 := hpos
  have hcov {a : ℕ} (ha : a < P.length) : a ∈ N :=
    Cslib.Complexity.PolynomialEncoding.FrameRows.mem_of_nodup_of_lt_of_length_le hNnd hNlt
      hNlen.ge ha
  have hget {a : ℕ} (ha : a < P.length) : P.getD a origin = P[a] := List.getD_eq_getElem _ _ ha
  refine ⟨⟨hpos, ?_, ⟨hnd, hes⟩, ?_, hK⟩, ?_⟩
  · rw [List.nodup_iff_injective_get]
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    rw [List.length_map] at ha hb
    simp only [List.get_eq_getElem, List.getElem_map] at hab
    by_contra hne
    have hne' : a ≠ b := fun h' => hne (Fin.ext h')
    rcases hpair a (hcov ha) b (hcov hb) with h' | ⟨h', -⟩
    · exact hne' h'
    · rw [hget ha, hget hb] at h'
      rw [← Bool.not_eq_true, sameB_iff (hpos' _ (List.getElem_mem _))
        (hpos' _ (List.getElem_mem _))] at h'
      exact h' hab
  · ext a b
    simp only [Cslib.Complexity.Karp.edgeGraph, unitDiskGraph, SimpleGraph.fromRel_adj,
      Fin.getElem_fin]
    refine and_congr_right fun hab => ?_
    have hpa := hpos' _ (List.getElem_mem a.isLt)
    have hpb := hpos' _ (List.getElem_mem b.isLt)
    have hab' : (a : ℕ) ≠ b := fun h' => hab (Fin.ext h')
    constructor
    · rintro (h' | h')
      · have := hnear _ h'
        rw [hget a.isLt, hget b.isLt, nearB_iff hpa hpb] at this
        exact Or.inl this
      · have := hnear _ h'
        rw [hget a.isLt, hget b.isLt, nearB_iff hpb hpa] at this
        exact Or.inr this
    · intro h'
      have hd : dist (point P[(a : ℕ)]) (point P[(b : ℕ)]) ≤ 1 :=
        h'.elim id (fun h'' => dist_comm (point P[(b : ℕ)]) (point P[(a : ℕ)]) ▸ h'')
      rcases hpair a (hcov a.isLt) b (hcov b.isLt) with h'' | ⟨-, h''⟩
      · exact absurd h'' hab'
      · rw [hget a.isLt, hget b.isLt] at h''
        rcases h'' with h'' | h''
        · rw [← Bool.not_eq_true, nearB_iff hpa hpb] at h''
          exact absurd hd h''
        · exact h''
  · refine ⟨S.toFinset, fun v hv => hSlt v (List.mem_toFinset.mp hv), ?_,
      E.filter fun e => decide ((e.1 ∈ S.toFinset ∧ e.2 ∉ S.toFinset) ∨
        (e.1 ∉ S.toFinset ∧ e.2 ∈ S.toFinset)), List.filter_sublist, ?_, fun e he => ?_⟩
    · rw [List.toFinset_card_of_nodup hSnd, hSlen]
      omega
    · have hinj : ∀ j ∈ X, ∀ j' ∈ X, E.getD j (0, 0) = E.getD j' (0, 0) → j = j' := by
        intro j hj j' hj' hjj
        rw [List.getD_eq_getElem _ _ (hX j hj).1, List.getD_eq_getElem _ _ (hX j' hj').1] at hjj
        exact (List.Nodup.getElem_inj_iff hnd).mp hjj
      have hsub : X.map (fun j => E.getD j (0, 0)) ⊆ E.filter fun e => decide
          ((e.1 ∈ S.toFinset ∧ e.2 ∉ S.toFinset) ∨ (e.1 ∉ S.toFinset ∧ e.2 ∈ S.toFinset)) := by
        intro e he
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
        obtain ⟨hjl, hjs⟩ := hX j hj
        refine List.mem_filter.mpr ⟨by rw [List.getD_eq_getElem _ _ hjl]; exact List.getElem_mem _,
          ?_⟩
        simp only [List.mem_toFinset, decide_eq_true_eq]
        tauto
      have := (hXnd.map_on hinj).length_le_of_subset hsub
      rw [List.length_map, hXlen] at this
      exact this
    · simpa using (List.mem_filter.mp he).2

-- A side of `⌊|P| / 2⌋` vertices, the positions of the first `K` edges of a cut crossing it, and
-- the list `0, …, |P| - 1`.
private theorem valid_of_feasible {i : MaxCutUnitDiskGraphsInstance}
    (hw : MaxCutUnitDiskGraphs.WellFormed i) (hf : MaxBisectionUnitDiskFeasible i) :
    ∃ q, Valid i q ∧ Small i q := by
  classical
  obtain ⟨P, E, K⟩ := i
  dsimp only [MaxCutUnitDiskGraphs.WellFormed, MaxBisectionUnitDiskFeasible,
    MaxBisectionPlanar.MaxBisectionFeasible, toMaxCut, MaxCut.WellFormed] at hw hf
  obtain ⟨hpos, hmap, ⟨hnd, hes⟩, hgraph, hK⟩ := hw
  obtain ⟨S₀, hS₀, hcard, cut, hsub, hKc, hcross⟩ := hf
  have hget {a : ℕ} (ha : a < P.length) : P.getD a origin = P[a] := List.getD_eq_getElem _ _ ha
  have hadj {a b : ℕ} (ha : a < P.length) (hb : b < P.length) (hab : a ≠ b) :
      ((a, b) ∈ E ∨ (b, a) ∈ E) ↔ dist (point P[a]) (point P[b]) ≤ 1 := by
    have h := congrArg (fun G : SimpleGraph (Fin P.length) => G.Adj ⟨a, ha⟩ ⟨b, hb⟩) hgraph
    simp only [Cslib.Complexity.Karp.edgeGraph, unitDiskGraph, SimpleGraph.fromRel_adj,
      Fin.getElem_fin, ne_eq, Fin.mk.injEq, hab, not_false_eq_true, true_and] at h
    rw [h]
    exact ⟨fun h' => h'.elim id fun h'' => dist_comm (point P[b]) (point P[a]) ▸ h'', Or.inl⟩
  have hcsub : (cut.take K).Sublist E := (List.take_sublist _ _).trans hsub
  let X := (cut.take K).map E.idxOf
  refine ⟨(P.length / 2, S₀.toList, X, List.range P.length), ?_, ?_⟩
  · refine ⟨hpos, hnd, hes, hK, List.nodup_range, fun a ha => List.mem_range.mp ha,
      List.length_range, fun e he => ?_, fun a ha b hb => ?_, S₀.nodup_toList,
      fun v hv => hS₀ v (Finset.mem_toList.mp hv), by rw [Finset.length_toList, hcard],
      by dsimp only; omega,
      ?_, ?_, fun j hj => ?_⟩
    · obtain ⟨h₁, h₂, h₃, -⟩ := hes e he
      rw [hget h₁, hget h₂, nearB_iff (hpos _ (List.getElem_mem _)) (hpos _ (List.getElem_mem _)),
        ← hadj h₁ h₂ h₃]
      exact Or.inl he
    · rw [List.mem_range] at ha hb
      by_cases hab : a = b
      · exact Or.inl hab
      · right
        rw [hget ha, hget hb]
        have hpa := hpos _ (List.getElem_mem ha)
        have hpb := hpos _ (List.getElem_mem hb)
        refine ⟨?_, ?_⟩
        · rw [← Bool.not_eq_true, sameB_iff hpa hpb]
          intro hs
          have := (List.Nodup.getElem_inj_iff hmap (i := a) (j := b) (hi := by simpa using ha)
            (hj := by simpa using hb)).mp (by simpa using hs)
          exact hab this
        · cases hn : nearB P[a] P[b]
          · exact Or.inl rfl
          · exact Or.inr ((hadj ha hb hab).mpr ((nearB_iff hpa hpb).mp hn))
    · exact (hcsub.nodup hnd).map_on fun e he e' he' h =>
        (List.idxOf_inj (hcsub.subset he)).mp h
    · rw [List.length_map, List.length_take]
      exact Nat.min_eq_left hKc
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hj
      have heE := hcsub.subset he
      have hlt : E.idxOf e < E.length := List.idxOf_lt_length_of_mem heE
      refine ⟨hlt, ?_⟩
      rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]
      have := hcross e ((List.take_sublist _ _).subset he)
      simp only [Finset.mem_toList]
      tauto
  · refine ⟨by dsimp only; omega, by dsimp only; rw [Finset.length_toList, hcard]; omega,
      fun v hv => hS₀ v (Finset.mem_toList.mp hv), ?_, fun j hj => ?_, List.length_range,
      fun a ha => List.mem_range.mp ha⟩
    · rw [List.length_map]
      exact hcsub.length_le
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hj
      exact List.idxOf_lt_length_of_mem (hcsub.subset he)

/-! ### Polynomial-time verification -/

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private instance instDecidableValid (i : MaxCutUnitDiskGraphsInstance) (q : Cert) :
    Decidable (Valid i q) := by
  unfold Valid
  infer_instance

private def check (z : MaxCutUnitDiskGraphsInstance × Cert) : Bool := decide (Valid z.1 z.2)

private theorem polyCheck : PolyRaw check := by
  unfold check Valid
  simp only [Bool.decide_and, Bool.decide_or, List.decide_forall_mem, ← List.dedup_eq_self,
    ne_eq, decide_not, Bool.decide_iff_dist, Bool.beq_eq_decide_eq, Bool.decide_eq_true,
    Bool.decide_eq_false, nearB, sameB, hi, lo]
  fun_prop

/-! ### Membership -/

open Cslib.Complexity.PolyTimeKit

-- The witness constructed by `valid_of_feasible` satisfies `Small`: its three lists have
-- lengths and entries bounded by the number of centres or edges.
private theorem length_cert_le {i : MaxCutUnitDiskGraphsInstance} {q : Cert} (hq : Small i q) :
    (bitEncode q).length ≤ 20 * ((bitEncode i).length + 1) ^ 2 := by
  obtain ⟨hc, hSl, hSb, hXl, hXb, hNl, hNb⟩ := hq
  have hm : i.1.length ≤ (bitEncode i).length ∧ i.2.1.length ≤ (bitEncode i).length := by
    rw [length_bitEncode_prod i, length_bitEncode_prod i.2]
    have := length_le_length_bitEncode i.1
    have := length_le_length_bitEncode i.2.1
    omega
  generalize (bitEncode i).length = m at hm ⊢
  have hlist {l : List ℕ} {n : ℕ} (hn : n ≤ m) (hl : l.length ≤ n) (hb : ∀ a ∈ l, a < n) :
      (bitEncode l).length ≤ m * (2 * m + 1) := by
    refine (length_bitEncode_list_le (m := m) ?_).trans (Nat.mul_le_mul_right _ (hl.trans hn))
    intro a ha
    rw [BinaryNatEncoding.length_bitEncode]
    exact (size_le_self a).trans ((hb a ha).le.trans hn)
  have h₁ := (size_le_self q.1).trans (hc.trans hm.1)
  have h₂ := hlist hm.1 hSl hSb
  have h₃ := hlist hm.2 hXl hXb
  have h₄ := hlist hm.1 hNl.le hNb
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  nlinarith

/-- **MAXIMUM BISECTION on unit disk graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem maxBisectionUnitDisk_mem_NP :
    maxBisectionUnitDiskDec ∈ Cslib.Complexity.NP := by
  have canPair := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have canRat := polyCanonical_prod canPair polyCanonical_nat
  have canList := polyCanonical_list polyCanonical_nat
  have decPair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have decRat := polyDecodable_prod decPair polyDecodable_nat
  have decList := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => MaxCutUnitDiskGraphs.WellFormed i ∧ MaxBisectionUnitDiskFeasible i)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod canRat canRat))
      (polyCanonical_prod (polyCanonical_list canPair) polyCanonical_nat))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod decRat decRat))
      (polyDecodable_prod (polyDecodable_list decPair) polyDecodable_nat))
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod canList (polyCanonical_prod canList canList)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod decList (polyDecodable_prod decList decList)))
    ?_ polyCheck (fun _ _ h => sound_of_valid (of_decide_eq_true h))
    (Polynomial.C 20 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := MaxCutUnitDiskGraphsInstance) x <;>
      simp [maxBisectionUnitDiskDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨q, hv, hs⟩ := valid_of_feasible hw hf
    exact ⟨q, decide_eq_true hv, by simpa using length_cert_le hs⟩

end MetaMathlibExt.Complexity.NPComplete.MaxBisectionUnitDisk
