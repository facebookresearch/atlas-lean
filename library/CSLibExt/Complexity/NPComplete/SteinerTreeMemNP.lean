/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SteinerTreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Steiner tree belongs to NP

The certificate lists the selected edges, and vertices with ranks. Every terminal has a rank and
every ranked vertex other than the first terminal has a neighbour of lower rank along a selected
edge. Distances in the component of the first terminal supply such ranks; only terminals and edge
endpoints need records, even when the vertex count is large in binary. The verifier uses the edges
of the instance that the certificate lists, so repeated entries and entries that are not edges of
the instance have no effect.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTree

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop Cslib.Complexity.PolyTimeKit

public abbrev Edge := ℕ × ℕ × ℕ
private abbrev Ranks := List (ℕ × ℕ)

/-! ### Ranks along the selected edges -/

@[expose] public def joins (u v : ℕ) (e : Edge) : Prop :=
  (e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u)

private def ranked (R : List ℕ) (T : List Edge) (D : Ranks) : Prop :=
  (∀ t ∈ R, ∃ d ∈ D, d.1 = t) ∧
    ∀ d ∈ D, d.1 = R.headD 0 ∨ ∃ p ∈ D, p.2 < d.2 ∧ ∃ e ∈ T, joins d.1 p.1 e

public theorem adj_iff {i : SteinerTreeInstance} {T : List Edge} {u v : Fin i.1} :
    (Graph i T).Adj u v ↔ u ≠ v ∧ ∃ e ∈ T, joins u v e := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, List.mem_map,
    Prod.mk.injEq, joins]
  grind

private theorem ranked_sound {i : SteinerTreeInstance} {T : List Edge} {D : Ranks}
    (hw : WellFormed i) (hs : T.Sublist i.2.1) (hr : ranked i.2.2.1 T D)
    (a : ℕ) (ha : a ∈ i.2.2.1) (ha' : a < i.1) (b : ℕ) (hb : b ∈ i.2.2.1) (hb' : b < i.1) :
    (Graph i T).Reachable ⟨a, ha'⟩ ⟨b, hb'⟩ := by
  have hroot : i.2.2.1.headD 0 < i.1 := by
    apply hw.2.2.2.2
    cases he : i.2.2.1 with
    | nil => simp [he] at ha
    | cons => simp
  let r : Fin i.1 := ⟨_, hroot⟩
  have reach : ∀ d ∈ D, ∀ hd : d.1 < i.1, (Graph i T).Reachable ⟨d.1, hd⟩ r := by
    intro d
    induction d using WellFounded.induction (measure (Prod.snd : ℕ × ℕ → ℕ)).wf with
    | h d ih =>
      intro hd hd'
      rcases hr.2 d hd with h | ⟨p, hp, hlt, e, he, hj⟩
      · rw [show (⟨d.1, hd'⟩ : Fin i.1) = r from Fin.ext h]
      obtain ⟨hu, hv', hne, -⟩ := hw.2.1 e (hs.subset he)
      have hp' : p.1 < i.1 := by rcases hj with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
      have hadj : (Graph i T).Adj ⟨d.1, hd'⟩ ⟨p.1, hp'⟩ := by
        refine adj_iff.mpr ⟨?_, e, he, hj⟩
        simp only [ne_eq, Fin.mk.injEq]
        rcases hj with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      exact hadj.reachable.trans (ih p hlt hp hp')
  obtain ⟨d, hd, rfl⟩ := hr.1 a ha
  obtain ⟨p, hp, rfl⟩ := hr.1 b hb
  exact (reach d hd ha').trans (reach p hp hb').symm

private theorem ranked_complete {i : SteinerTreeInstance} {T : List Edge}
    (hR : ∀ t ∈ i.2.2.1, t < i.1)
    (hr : ∀ a ∈ i.2.2.1, ∀ ha : a < i.1, ∀ b ∈ i.2.2.1, ∀ hb : b < i.1,
      (Graph i T).Reachable ⟨a, ha⟩ ⟨b, hb⟩) :
    ∃ D : Ranks, ranked i.2.2.1 T D ∧ D.length ≤ i.2.2.1.length + 2 * T.length ∧
      ∀ d ∈ D, d.1 < i.1 ∧ d.2 < i.1 := by
  classical
  by_cases hem : i.2.2.1 = []
  · exact ⟨[], by simp [ranked, hem]⟩
  have hm : i.2.2.1.headD 0 ∈ i.2.2.1 := by
    cases he : i.2.2.1 with
    | nil => contradiction
    | cons => simp
  let r : Fin i.1 := ⟨_, hR _ hm⟩
  let G := Graph i T
  let V := i.2.2.1 ++ T.map Prod.fst ++ T.map (fun e => e.2.1)
  let record (a : ℕ) : Option (ℕ × ℕ) :=
    if ha : a < i.1 then
      if G.Reachable ⟨a, ha⟩ r then some (a, G.dist ⟨a, ha⟩ r) else none
    else none
  let D := V.filterMap record
  have mem (v : Fin i.1) (hv : v.val ∈ V) (h : G.Reachable v r) :
      (v.val, G.dist v r) ∈ D :=
    List.mem_filterMap.mpr ⟨v.val, hv, by simp [record, v.isLt, h]⟩
  have spec : ∀ d ∈ D, ∃ v : Fin i.1, G.Reachable v r ∧ d = (v.val, G.dist v r) := by
    intro d hd
    obtain ⟨a, -, ha⟩ := List.mem_filterMap.mp hd
    unfold record at ha
    split_ifs at ha with hl h
    exact ⟨⟨a, hl⟩, h, (Option.some.inj ha).symm⟩
  refine ⟨D, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro t ht
    exact ⟨_, mem ⟨t, hR t ht⟩ (by simp [V, ht]) (hr t ht _ _ hm _), rfl⟩
  · intro d hd
    obtain ⟨v, h, rfl⟩ := spec d hd
    obtain ⟨w, hw⟩ := h.exists_walk_length_eq_dist
    cases w with
    | nil => exact .inl rfl
    | @cons _ u _ hadj w =>
      obtain ⟨_, e, he, hj⟩ := adj_iff.mp hadj
      have hu : u.val ∈ V := by
        rcases hj with ⟨_, h⟩ | ⟨h, _⟩
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨e, he, h⟩)
        · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, h⟩))
      refine .inr ⟨_, mem u hu w.reachable, ?_, e, he, hj⟩
      exact (SimpleGraph.dist_le w).trans_lt (by simpa using hw.le)
  · apply (List.length_filterMap_le record V).trans
    simp only [V, List.length_append, List.length_map]
    omega
  · intro d hd
    obtain ⟨v, h, rfl⟩ := spec d hd
    obtain ⟨p, hp, hl⟩ := h.exists_path_of_dist
    exact ⟨v.isLt, by simpa [hl] using hp.length_lt⟩

/-! ### The verifier -/

-- The edges of the instance that the certificate lists, in the order of the instance.
private def selected (z : SteinerTreeInstance × List Edge × Ranks) : List Edge :=
  z.1.2.1.filter fun e => decide (e ∈ z.2.1)

private def joined (u v : ℕ) (e : Edge) : Bool :=
  (decide (e.1 = u) && decide (e.2.1 = v)) || (decide (e.1 = v) && decide (e.2.1 = u))

-- The instance is well formed, the selected edges are within the budget, and the records satisfy
-- `ranked` for the terminals and the selected edges.
private def check (z : SteinerTreeInstance × List Edge × Ranks) : Bool :=
  decide (z.1.2.1.dedup = z.1.2.1) && z.1.2.1.all (fun e => decide (e.1 < z.1.1) &&
    decide (e.2.1 < z.1.1) && !decide (e.1 = e.2.1) && decide (0 < e.2.2)) &&
  z.1.2.1.all (fun e => z.1.2.1.all fun f => !joined f.1 f.2.1 e || decide (e = f)) &&
  decide (z.1.2.2.1.dedup = z.1.2.2.1) && z.1.2.2.1.all (fun t => decide (t < z.1.1)) &&
  !decide (z.1.2.2.2 < ((selected z).map fun e => e.2.2).sum) &&
  z.1.2.2.1.all (fun t => z.2.2.any fun d => decide (d.1 = t)) &&
  z.2.2.all fun d => decide (d.1 = z.1.2.2.1.headD 0) ||
    z.2.2.any fun p => decide (p.2 < d.2) && (selected z).any (joined d.1 p.1)

attribute [local fun_prop] PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  unfold check selected joined
  fun_prop

private theorem check_iff {i : SteinerTreeInstance} {c : List Edge × Ranks} :
    check (i, c) = true ↔ WellFormed i ∧ ((selected (i, c)).map fun e => e.2.2).sum ≤ i.2.2.2 ∧
      ranked i.2.2.1 (selected (i, c)) c.2 := by
  simp only [check, joined, WellFormed, ranked, joins, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq, not_lt, List.all_eq_true,
    List.any_eq_true, List.dedup_eq_self, imp_iff_not_or, and_assoc, ne_eq]

private theorem sound {i : SteinerTreeInstance} {c : List Edge × Ranks}
    (h : check (i, c) = true) : WellFormed i ∧ SteinerTreeFeasible i := by
  obtain ⟨hw, hk, hr⟩ := check_iff.mp h
  have hs : (selected (i, c)).Sublist i.2.1 := List.filter_sublist
  exact ⟨hw, _, hs, hk, hw.2.2.2.2, ranked_sound hw hs hr⟩

private theorem complete {i : SteinerTreeInstance} (h : WellFormed i ∧ SteinerTreeFeasible i) :
    ∃ c : List Edge × Ranks, check (i, c) = true ∧
      (bitEncode c).length ≤ 4 * ((bitEncode i).length + 1) ^ 2 := by
  obtain ⟨hw, T, hs, hk, hR, hr⟩ := h
  obtain ⟨D, hd, hl, hb⟩ := ranked_complete (i := i) hR hr
  have hT : selected (i, T, D) = T := by
    have h := hs.filter fun e => decide (e ∈ T)
    rw [List.filter_eq_self.mpr (by simp)] at h
    refine (h.eq_of_length_le ?_).symm
    exact ((hw.1.filter _).subperm fun e he => by simpa using (List.mem_filter.mp he).2).length_le
  refine ⟨(T, D), check_iff.mpr ⟨hw, by rwa [hT], by rwa [hT]⟩, ?_⟩
  have h₁ := length_bitEncode_sublist hs
  have h₂ := hs.length_le.trans (length_le_length_bitEncode i.2.1)
  have h₃ := length_le_length_bitEncode i.2.2.1
  have h₄ := length_bitEncode_list_le (l := D) (m := 3 * i.1.size + 1) fun d hd => by
    have := Nat.size_le_size (hb d hd).1.le
    have := Nat.size_le_size (hb d hd).2.le
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have hi := length_bitEncode_prod i
  rw [length_bitEncode_prod i.2, length_bitEncode_prod i.2.2, BinaryNatEncoding.length_bitEncode]
    at hi
  rw [length_bitEncode_prod]
  nlinarith [Nat.mul_le_mul (show D.length ≤ (bitEncode i).length + 1 by omega)
    (show 2 * (3 * i.1.size + 1) + 1 ≤ 3 * ((bitEncode i).length + 1) by omega)]

/-- **STEINER TREE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem steinerTree_mem_NP :
    steinerTreeDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ce := polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn))
  have de := polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn))
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod ce (polyCanonical_prod (polyCanonical_list cn) cn)))
    (polyDecodable_prod dn (polyDecodable_prod de (polyDecodable_prod (polyDecodable_list dn) dn)))
    (polyCanonical_prod ce (polyCanonical_list (polyCanonical_prod cn cn)))
    (polyDecodable_prod de (polyDecodable_list (polyDecodable_prod dn dn)))
    (P := fun i => WellFormed i ∧ SteinerTreeFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ => sound) (Polynomial.C 4 * (Polynomial.X + 1) ^ 2)
    fun i hi => by simpa using complete hi
  unfold steinerTreeDec
  cases bitDecode (α := SteinerTreeInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.SteinerTree
