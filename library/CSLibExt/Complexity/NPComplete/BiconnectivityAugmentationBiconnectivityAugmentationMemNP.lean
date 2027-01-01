/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BiconnectivityAugmentationDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolyTimeKit.List
import CSLibExt.Computability.Complexity.PolyTimeKit.ListBasic
import Mathlib.Data.List.Dedup
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# Biconnectivity augmentation belongs to NP

* `biconnectivityAugmentation_mem_NP` certifies the budget and biconnectivity using
  a list of added edges and rooted distance tables before and after vertex deletion.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BiconnectivityAugmentation

open BitstringEncoding ComplexityTheory DecodedInputTests
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open Cslib.Complexity (isPolyTime_id isPolyTime_const)

section Helpers

open Cslib.Complexity.Karp (edgeGraph)

private abbrev Instance := BiconnectivityAugmentationInstance
private abbrev Pairs := List (ℕ × ℕ)
private abbrev Table := ℕ × Pairs
private abbrev Certificate := Pairs × List Table
private abbrev Bits := List Bool

private def Legal (n : ℕ) (e : ℕ × ℕ) : Prop :=
  e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2

private def Edge (es : Pairs) (u v : ℕ) : Prop :=
  (u, v) ∈ es ∨ (v, u) ∈ es

/-- The deletion index `n` leaves the entire graph intact. -/
private def ValidOn (n : ℕ) (es : Pairs) (deleted : ℕ) (vertices : List ℕ) (t : Table) : Prop :=
  t.1 < n ∧ t.1 ≠ deleted ∧
    (∀ v ∈ vertices, v ≠ deleted → ∃ p ∈ t.2, p.1 = v) ∧
    ∀ p ∈ t.2, p.1 < n ∧ p.1 ≠ deleted ∧
      (p.1 = t.1 ∨ ∃ q ∈ t.2, q.2 < p.2 ∧ Edge es p.1 q.1)

private abbrev Valid (n : ℕ) (es : Pairs) (d : ℕ) := ValidOn n es d (List.range n)

private def Accepts (i : Instance) (c : Certificate) : Prop :=
  WellFormed i ∧ (∀ e ∈ c.1, Legal i.1 e) ∧
  (c.1.map fun e => weight i.2.2.1 e.1 e.2).sum ≤ i.2.2.2 ∧
  ∀ d ∈ List.range (i.1 + 1), ∃ t ∈ c.2, Valid i.1 (i.2.1 ++ c.1) d t

private theorem induced_connected {n d : ℕ} {es : Pairs} {t : Table}
    (h : Valid n es d t) (hloop : ∀ e ∈ es, e.1 ≠ e.2) :
    ((edgeGraph n es).induce {v : Fin n | v.val ≠ d}).Connected := by
  let U := {v : Fin n | v.val ≠ d}
  let G := (edgeGraph n es).induce U
  let root : U := ⟨⟨t.1, h.1⟩, h.2.1⟩
  have reach (k : ℕ) : ∀ p ∈ t.2, p.2 = k →
      ∀ v : U, v.val.val = p.1 → G.Reachable root v := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro p hp hk v hv
      rcases (h.2.2.2 p hp).2.2 with hr | ⟨q, hq, hlt, he⟩
      · have : v = root := Subtype.ext (Fin.ext (hv.trans hr))
        rw [this]
      · obtain ⟨hqn, hqd, -⟩ := h.2.2.2 q hq
        let w : U := ⟨⟨q.1, hqn⟩, hqd⟩
        have hne : p.1 ≠ q.1 := he.elim (hloop _) (fun hm => (hloop _ hm).symm)
        have ha : G.Adj v w := by
          change (edgeGraph n es).Adj v.val w.val
          rw [edgeGraph, SimpleGraph.fromRel_adj]
          refine ⟨fun eq => hne (hv.symm.trans (congrArg Fin.val eq)), ?_⟩
          change Edge es v.val.val q.1
          rwa [hv]
        exact (ih _ (hlt.trans_eq hk) q hq rfl w rfl).trans ha.symm.reachable
  have reaches (v : U) : G.Reachable root v := by
    obtain ⟨p, hp, hv⟩ := h.2.2.1 _ (List.mem_range.mpr v.val.isLt) v.property
    exact reach _ p hp rfl v hv.symm
  have : Nonempty U := ⟨root⟩
  exact ⟨fun u v => (reaches u).symm.trans (reaches v)⟩

private theorem deletion_set (n : ℕ) (S : Finset (Fin n)) (hS : S.card < 2) :
    ∃ d ≤ n, ∀ v : Fin n, v ∉ S ↔ v.val ≠ d := by
  have : S.card = 0 ∨ S.card = 1 := by omega
  rcases this with h | h
  · rw [Finset.card_eq_zero.mp h]
    exact ⟨n, le_rfl, fun v => by simp [v.isLt.ne]⟩
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h
    exact ⟨v.val, v.isLt.le, fun w => by simp [Fin.val_inj]⟩

private theorem accepts_sound {i : Instance} {c : Certificate} (h : Accepts i c) :
    WellFormed i ∧ BiconnectivityAugmentationFeasible i := by
  refine ⟨h.1, c.1, h.2.1, h.2.2.1, ?_⟩
  refine ⟨by simpa [Nat.lt_iff_add_one_le] using h.1.1, fun S hS => ?_⟩
  obtain ⟨d, hd, hset⟩ := deletion_set i.1 S hS
  obtain ⟨t, -, ht⟩ := h.2.2.2 d (List.mem_range.mpr (by omega))
  have hs : (↑S : Set (Fin i.1))ᶜ = {v | v.val ≠ d} := Set.ext hset
  rw [hs]
  apply induced_connected ht
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact (h.1.2.2.1 e he).2.2.1
  · exact (h.2.1 e he).2.2

private theorem table_of_connected {n d : ℕ} {es : Pairs}
    (hc : ((edgeGraph n es).induce {v : Fin n | v.val ≠ d}).Connected) :
    ∃ t : Table, Valid n es d t ∧ (bitEncode t).length ≤ 12 * (n + 1) ^ 2 := by
  classical
  let U := {v : Fin n | v.val ≠ d}
  let G := (edgeGraph n es).induce U
  obtain ⟨r⟩ := hc.nonempty
  let record (v : U) := (v.val.val, G.dist r v)
  let records := (Finset.univ : Finset U).toList.map record
  have hin (v : U) : record v ∈ records := List.mem_map.mpr ⟨v, by simp, rfl⟩
  have hcard : Fintype.card U ≤ n := by
    simpa using Fintype.card_le_of_injective (Subtype.val : U → Fin n) Subtype.val_injective
  refine ⟨(r.val.val, records), ⟨r.val.isLt, r.property, ?_, ?_⟩, ?_⟩
  · intro v hv hd
    let w : U := ⟨⟨v, List.mem_range.mp hv⟩, hd⟩
    exact ⟨record w, hin w, rfl⟩
  · intro p hp
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hp
    refine ⟨v.val.isLt, v.property, ?_⟩
    by_cases hv : v = r
    · exact Or.inl (congrArg (fun w : U => w.val.val) hv)
    · obtain ⟨w, ha, he⟩ := SimpleGraph.exists_parent hc hv
      rw [SimpleGraph.induce_adj, edgeGraph, SimpleGraph.fromRel_adj] at ha
      exact Or.inr ⟨record w, hin w, (Nat.lt_succ_self _).trans_eq he, ha.2⟩
  · have hrecords : records.length ≤ n := by simpa [records] using hcard
    have hdist (v : U) : G.dist r v < n := by
      obtain ⟨p, hp, he⟩ := hc.exists_path_of_dist r v
      exact he.symm.trans_lt (hp.length_lt.trans_le hcard)
    have hb := length_bitEncode_list_le (l := records) (m := 3 * n + 1) fun p hp => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hp
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      have hu := (size_le_self _).trans v.val.isLt.le
      have hv := (size_le_self _).trans (hdist v).le
      dsimp only [record]
      omega
    have hr : r.val.val.size ≤ n := Nat.size_le.mpr (r.val.isLt.trans Nat.lt_two_pow_self)
    change (delimit (bitEncode r.val.val) ++ bitEncode records).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    nlinarith

private theorem tables_of_biconnected {n : ℕ} {es : Pairs}
    (h : (edgeGraph n es).IsVertexConnected 2) :
    ∃ ts : List Table, (∀ d ∈ List.range (n + 1), ∃ t ∈ ts, Valid n es d t) ∧
      (bitEncode ts).length ≤ 25 * (n + 1) ^ 3 := by
  classical
  have row (d : Fin (n + 1)) : ∃ t, Valid n es d.val t ∧
      (bitEncode t).length ≤ 12 * (n + 1) ^ 2 := by
    apply table_of_connected
    by_cases hd : d.val < n
    · let v : Fin n := ⟨d.val, hd⟩
      have hs : {v : Fin n | v.val ≠ d.val} = (↑({v} : Finset (Fin n)) : Set (Fin n))ᶜ := by
        ext w
        simp [v, ← Fin.val_inj]
      rw [hs]
      exact h.connected_compl_singleton (by decide) v
    · have hs : {v : Fin n | v.val ≠ d.val} = Set.univ := by
        ext v
        simp [show v.val ≠ d.val by have := v.isLt; omega]
      rw [hs]
      exact (edgeGraph n es).induceUnivIso.connected_iff.mpr (h.connected (by decide))
  choose table htable hsize using row
  let ts := (List.finRange (n + 1)).map table
  refine ⟨ts, ?_, ?_⟩
  · intro d hd
    let v : Fin (n + 1) := ⟨d, List.mem_range.mp hd⟩
    exact ⟨table v, List.mem_map.mpr ⟨v, by simp, rfl⟩, htable v⟩
  · have hb := length_bitEncode_list_le (l := ts) (m := 12 * (n + 1) ^ 2) fun t ht => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp ht
      exact hsize v
    have hl : ts.length = n + 1 := by simp [ts]
    rw [hl] at hb
    calc
      _ ≤ (n + 1) * (2 * (12 * (n + 1) ^ 2) + 1) := hb
      _ ≤ 25 * (n + 1) ^ 3 := by nlinarith

private theorem accepts_complete {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : BiconnectivityAugmentationFeasible i) :
    ∃ c : Certificate, Accepts i c ∧ (bitEncode c).length ≤ 50 * (x.length + 1) ^ 3 := by
  classical
  obtain ⟨A, ha, hc, hg⟩ := hf
  let T := A.dedup
  have hm (e : ℕ × ℕ) : e ∈ T ↔ e ∈ A := List.mem_dedup
  have hlegal (e : ℕ × ℕ) (he : e ∈ T) : Legal i.1 e := ha e ((hm e).mp he)
  have hcost : (T.map fun e => weight i.2.2.1 e.1 e.2).sum ≤ i.2.2.2 :=
    ((List.dedup_sublist A).map _).sum_le_sum (fun _ _ => Nat.zero_le _) |>.trans hc
  have heq : edgeGraph i.1 (i.2.1 ++ T) = edgeGraph i.1 (i.2.1 ++ A) := by
    ext u v
    simp only [edgeGraph, SimpleGraph.fromRel_adj, List.mem_append, hm]
  obtain ⟨ts, ht, hts⟩ := tables_of_biconnected (heq ▸ hg)
  refine ⟨(T, ts), ⟨hw, hlegal, hcost, ht⟩, ?_⟩
  have hlen : T.length ≤ i.1 ^ 2 := by
    have hsub : T ⊆ (List.range i.1).product (List.range i.1) := by
      intro e he
      exact List.mem_product.mpr ⟨List.mem_range.mpr (hlegal e he).1,
        List.mem_range.mpr (hlegal e he).2.1⟩
    have h := (List.subperm_of_subset (List.nodup_dedup A) hsub).length_le
    change T.length ≤ ((List.range i.1).product (List.range i.1)).length at h
    exact h.trans_eq ((List.length_product _ _).trans (by rw [List.length_range, pow_two]))
  have hn : i.1 ≤ x.length := by
    obtain ⟨n, es, matrix, B⟩ := i
    have h₁ := (decode_pair_fields hx).2
    have h₂ := (decode_pair_fields h₁).2
    have h₃ := decoded_fst_list_length_le h₂
    have e₁ := length_afterFrame_le x
    have e₂ := length_afterFrame_le (afterFrame x)
    have hn : matrix.length = n := hw.2.2.2.1
    omega
  have hT := length_bitEncode_list_le (l := T) (m := 3 * i.1 + 1) fun e he => by
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have hu := (size_le_self _).trans (hlegal e he).1.le
    have hv := (size_le_self _).trans (hlegal e he).2.1.le
    omega
  have hb : (bitEncode T).length ≤ 9 * (i.1 + 1) ^ 3 := by
    apply hT.trans
    rw [show 2 * (3 * i.1 + 1) + 1 = 6 * i.1 + 3 by omega]
    calc
      T.length * (6 * i.1 + 3) ≤ i.1 ^ 2 * (6 * i.1 + 3) := Nat.mul_le_mul_right _ hlen
      _ ≤ 9 * (i.1 + 1) ^ 3 := by nlinarith
  change (delimit (bitEncode T) ++ bitEncode ts).length ≤ _
  rw [List.length_append, length_delimit]
  calc
    _ ≤ 50 * (i.1 + 1) ^ 3 := by nlinarith
    _ ≤ _ := by gcongr

/-! ### Polynomial-time operations on the input and certificate -/

section

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

-- Canonicalize the decoded field before applying a typed polynomial-time list operation.
private theorem readAfter [Decodable β] {f : α → β} {g : β → γ} (hf : Reads f)
    (hg : IsPolyTime g) : Reads (fun a => g (f a)) := by
  obtain ⟨F, hF, h⟩ := hf
  obtain ⟨C, hC, hc⟩ := Decodable.canon (α := β)
  obtain ⟨G, hG, he⟩ := exists_raw hg
  refine ⟨_, (hF.comp hC).comp hG, fun hs => ?_⟩
  simp only [Function.comp_apply, hc _ _ (h hs), he, bitDecode_bitEncode]

private theorem indices [Decodable β] {f : α → List β} (hf : Reads f) :
    Reads (fun a => List.range (f a).length) :=
  readAfter (g := fun l : List β => List.range l.length) hf
    (polyListRange (polyListLength isPolyTime_id) Polynomial.X
      (fun l => by simpa using length_le_length_bitEncode l))

private theorem test_legal {n : α → ℕ} {e : α → ℕ × ℕ} (hn : Reads n) (he : Reads e) :
    Checks (fun a => Legal (n a) (e a)) :=
  (Checks.lt he.fst hn).and ((Checks.lt he.snd hn).and (Checks.eq he.fst he.snd).not)

private theorem test_nodup {es : α → Pairs} (he : Reads es) :
    Checks (fun a => (es a).Nodup) := by
  suffices Checks (fun a => ∀ i ∈ List.range (es a).length, ∀ j ∈ List.range (es a).length,
      i < j → (es a).getD i (0, 0) ≠ (es a).getD j (0, 0)) by
    convert this using 1
    ext x
    simp only [List.mem_range, ne_eq, List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    constructor
    · intro h i hi j hj hij
      simpa only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] using h i j hi hj hij
    · intro h i j hi hj hij
      simpa only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] using h i hi j hj hij
  apply Checks.all (indices he)
  apply Checks.all (indices he).lift
  have ij := Reads.self (α := (α × ℕ) × ℕ)
  have a := Decoded.Readable.get he.lift.lift ij.fst.snd (0, 0)
  have b := Decoded.Readable.get he.lift.lift ij.snd (0, 0)
  apply (Checks.lt ij.fst.snd ij.snd).imp
  simp only [ne_eq, Prod.ext_iff]
  exact ((Checks.eq a.fst b.fst).and (Checks.eq a.snd b.snd)).not

private theorem readWeight {D : α → List (List ℕ)} {u v : α → ℕ}
    (hD : Reads D) (hu : Reads u) (hv : Reads v) :
    Reads (fun a => weight (D a) (u a) (v a)) :=
  Decoded.Readable.get (Decoded.Readable.get hD hu []) hv 0

private theorem test_well_formed {f : α → Instance} (i : Reads f) :
    Checks (fun a => WellFormed (f a)) := by
  have n := i.fst
  have es := i.snd.fst
  have D := i.snd.snd.fst
  have B := i.snd.snd.snd
  unfold WellFormed
  refine Checks.and (Decoded.Test.le (Reads.const 3) n) ((test_nodup es).and
    (Checks.and ?_ ?_))
  · apply Checks.all es
    have e := (Reads.self (α := α × (ℕ × ℕ))).snd
    exact (Checks.lt e.fst n.lift).and ((Checks.lt e.snd n.lift).and
      ((Checks.eq e.fst e.snd).not.and (Checks.edge es.lift e.snd e.fst).not))
  · suffices Checks (fun a =>
        let w := (f a).2.2.1
        w.length = (f a).1 ∧ (∀ row ∈ w, row.length = (f a).1) ∧
        (∀ u ∈ List.range w.length, ∀ v ∈ List.range w.length, weight w u v = weight w v u) ∧
        (∀ u ∈ List.range w.length, ∀ v ∈ List.range w.length, u ≠ v → 0 < weight w u v) ∧
        0 < (f a).2.2.2) by
      convert this using 1
      ext a
      refine and_congr_right fun hl => ?_
      simp only [List.mem_range, hl]
    refine (Checks.lengthEq D n).and (Checks.and ?_ (Checks.and ?_ (Checks.and ?_
      (Checks.lt (Reads.const 0) B))))
    · apply Checks.all D
      exact Checks.lengthEq Reads.self.snd n.lift
    · apply Checks.all (indices D)
      apply Checks.all (indices D).lift
      have uv := Reads.self (α := (α × ℕ) × ℕ)
      exact Checks.eq (readWeight D.lift.lift uv.fst.snd uv.snd)
        (readWeight D.lift.lift uv.snd uv.fst.snd)
    · apply Checks.all (indices D)
      apply Checks.all (indices D).lift
      have uv := Reads.self (α := (α × ℕ) × ℕ)
      exact (Checks.eq uv.fst.snd uv.snd).not.imp
        (Checks.lt (Reads.const 0) (readWeight D.lift.lift uv.fst.snd uv.snd))

private theorem test_valid {n d : α → ℕ} {es : α → Pairs} {vs : α → List ℕ} {t : α → Table}
    (hn : Reads n) (hd : Reads d) (he : Reads es) (hv : Reads vs) (ht : Reads t) :
    Checks (fun a => ValidOn (n a) (es a) (d a) (vs a) (t a)) := by
  have v := Reads.self (α := α × ℕ)
  have p := Reads.self (α := α × (ℕ × ℕ))
  have q := Reads.self (α := (α × (ℕ × ℕ)) × (ℕ × ℕ))
  refine (Checks.lt ht.fst hn).and ((Checks.eq ht.fst hd).not.and (Checks.and ?_ ?_))
  · apply Checks.all hv
    apply (Checks.eq v.snd hd.lift).not.imp
    apply Checks.any ht.snd.lift
    exact Checks.eq Reads.self.snd.fst Reads.self.fst.snd
  · apply Checks.all ht.snd
    refine (Checks.lt p.snd.fst hn.lift).and ((Checks.eq p.snd.fst hd.lift).not.and
      ((Checks.eq p.snd.fst ht.fst.lift).or ?_))
    apply Checks.any ht.snd.lift
    exact (Checks.lt q.snd.snd q.fst.snd.snd).and
      ((Checks.edge he.lift.lift q.fst.snd.fst q.snd.fst).or
        (Checks.edge he.lift.lift q.snd.fst q.fst.snd.fst))

end

private theorem test_certificate : Checks (fun a : Instance × Certificate => Accepts a.1 a.2) := by
  have a := Reads.self (α := Instance × Certificate)
  have n := a.fst.fst
  have es := a.fst.snd.fst
  have D := a.fst.snd.snd.fst
  have A := a.snd.fst
  have ts := a.snd.snd
  have hcost : IsPolyTime (fun z : List (List ℕ) × Pairs =>
      z.2.map fun e => weight z.1 e.1 e.2) := by
    apply polyListMap (g := fun z : List (List ℕ) × (ℕ × ℕ) => weight z.1 z.2.1 z.2.2)
      (polyFst isPolyTime_id) (polySnd isPolyTime_id)
    exact polyListGetD (polyListGetD (polyFst isPolyTime_id) (polyFst (polySnd isPolyTime_id))
      (isPolyTime_const [])) (polySnd (polySnd isPolyTime_id)) (isPolyTime_const 0)
  have costs := readAfter (D.pair A) hcost
  have edges : Reads (fun b : Instance × Certificate => b.1.2.1 ++ b.2.1) :=
    readAfter (es.pair A) (polyListAppend (polyFst isPolyTime_id) (polySnd isPolyTime_id))
  suffices Checks (fun b : Instance × Certificate => WellFormed b.1 ∧
      (∀ e ∈ b.2.1, Legal b.1.1 e) ∧
      (b.2.1.map fun e => weight b.1.2.2.1 e.1 e.2).sum ≤ b.1.2.2.2 ∧
      (∀ d ∈ List.range b.1.2.2.1.length, ∃ t ∈ b.2.2,
        ValidOn b.1.1 (b.1.2.1 ++ b.2.1) d (List.range b.1.2.2.1.length) t) ∧
      ∃ t ∈ b.2.2, ValidOn b.1.1 (b.1.2.1 ++ b.2.1) b.1.1 (List.range b.1.2.2.1.length) t) by
    convert this using 1
    ext b
    unfold Accepts
    refine and_congr_right fun hw => ?_
    rw [show b.1.2.2.1.length = b.1.1 from hw.2.2.2.1, List.range_succ, List.forall_mem_append]
    simp [Valid]
  refine (test_well_formed a.fst).and (Checks.and ?_ (Checks.and
    (Decoded.Test.le (Decoded.Readable.sum costs) a.fst.snd.snd.snd) (Checks.and ?_ ?_)))
  · apply Checks.all A
    exact test_legal n.lift Reads.self.snd
  · apply Checks.all (indices D)
    apply Checks.any ts.lift
    exact test_valid n.lift.lift Reads.self.fst.snd edges.lift.lift (indices D).lift.lift
      Reads.self.snd
  · apply Checks.any ts
    exact test_valid n.lift n.lift edges.lift (indices D).lift Reads.self.snd

end Helpers

/-- **BICONNECTIVITY AUGMENTATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem biconnectivityAugmentation_mem_NP :
    biconnectivityAugmentationDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have he := polyDecodable_list (polyDecodable_prod hn hn)
  have hI : PolyDecodable Instance :=
    polyDecodable_prod hn (polyDecodable_prod he
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list hn)) hn))
  have hC : PolyDecodable Certificate :=
    polyDecodable_prod he (polyDecodable_list (polyDecodable_prod hn he))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ BiconnectivityAugmentationFeasible i)
    (check := Accepts) hI hC (Polynomial.C 50 * (Polynomial.X + 1) ^ 3) (fun x => ?_)
    test_certificate (fun _ _ h => accepts_sound h) ?_
  · cases hx : bitDecode (α := Instance) x <;> simp [biconnectivityAugmentationDec, hx]
  · rintro x i hx ⟨hw, hf⟩
    simpa using accepts_complete hx hw hf

end MetaMathlibExt.Complexity.NPComplete.BiconnectivityAugmentation
