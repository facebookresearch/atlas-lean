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
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import Mathlib.Data.List.Dedup
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# Biconnectivity augmentation belongs to NP

* `biconnectivityAugmentation_mem_NP` certifies the budget and biconnectivity using
  a list of added edges and rooted distance tables before and after vertex deletion.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BiconnectivityAugmentation

section Helpers

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open ComplexityTheory.IsPolyTime (combine)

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
    have hb := GraphColoring.Verification.witness_length_le records n (by
      intro p hp
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hp
      exact ⟨v.val.isLt, hdist v⟩)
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
  · have hb := MaximumLeafSpanningTree.length_encode_list_le ts
      (B := 12 * (n + 1) ^ 2) (fun t ht => by
        obtain ⟨v, -, rfl⟩ := List.mem_map.mp ht
        exact hsize v)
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
  have hT := GraphColoring.Verification.witness_length_le T i.1
    (fun e he => ⟨(hlegal e he).1, (hlegal e he).2.1⟩)
  have hb : (bitEncode T).length ≤ 9 * (i.1 + 1) ^ 3 := by
    apply hT.trans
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

/-- A bit-string implementation preserving decoding, including for noncanonical payloads. -/
private def Computes (f : α → β) : Prop :=
  ∃ F : Bits → Bits, IsPolyTime F ∧
    ∀ {s a}, bitDecode s = some a → bitDecode (F s) = some (f a)

/-- A polynomial-time test on any bit string that decodes successfully. -/
private def Checks (p : α → Prop) : Prop :=
  ∃ P : Bits → Bool, IsPolyTime P ∧
    ∀ {s a}, bitDecode s = some a → (P s = true ↔ p a)

private theorem reads_pair {s t : Bits} {a : α} {b : β} (hs : bitDecode s = some a)
    (ht : bitDecode t = some b) : bitDecode (delimit s ++ t) = some (a, b) := by
  rw [GraphColoring.Verification.Top.decode_delimit_append, hs, ht]
  rfl

private theorem reads_self : Computes (id : α → α) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, id⟩

private theorem Computes.map {f : α → β} {g : β → γ}
    (hf : Computes f) (hg : Computes g) : Computes (fun a => g (f a)) := by
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨G, hG, eG⟩ := hg
  exact ⟨G ∘ F, hF.comp hG, fun hs => eG (eF hs)⟩

private theorem reads_const (b : β) : Computes (fun _ : α => b) :=
  ⟨_, polyConst (bitEncode b), fun _ => bitDecode_bitEncode b⟩

private theorem Computes.fst {f : α → β × γ} (hf : Computes f) :
    Computes (fun a => (f a).1) :=
  hf.map ⟨firstFrame, polyFirstFrame, fun h => (decode_pair_fields h).1⟩

private theorem Computes.snd {f : α → β × γ} (hf : Computes f) :
    Computes (fun a => (f a).2) :=
  hf.map ⟨afterFrame, polyAfterFrame, fun h => (decode_pair_fields h).2⟩

private theorem Computes.lift {f : α → β} (hf : Computes f) :
    Computes (fun a : α × γ => f a.1) :=
  reads_self.fst.map hf

private theorem Checks.on {p : β → Prop} {f : α → β} (hp : Checks p) (hf : Computes f) :
    Checks (fun a => p (f a)) := by
  obtain ⟨P, hP, eP⟩ := hp
  obtain ⟨F, hF, eF⟩ := hf
  exact ⟨P ∘ F, hF.comp hP, fun hs => eP (eF hs)⟩

private theorem Checks.congr {p q : α → Prop} (hp : Checks p) (h : ∀ a, p a ↔ q a) :
    Checks q := by
  obtain ⟨P, hP, eP⟩ := hp
  exact ⟨P, hP, fun hs => (eP hs).trans (h _)⟩

private theorem Checks.and {p q : α → Prop} (hp : Checks p) (hq : Checks q) :
    Checks (fun a => p a ∧ q a) := by
  obtain ⟨P, hP, eP⟩ := hp
  obtain ⟨Q, hQ, eQ⟩ := hq
  exact ⟨_, combine Bool.and hP hQ, fun hs => by rw [Bool.and_eq_true, eP hs, eQ hs]⟩

private theorem Checks.not {p : α → Prop} (hp : Checks p) : Checks (fun a => ¬p a) := by
  obtain ⟨P, hP, eP⟩ := hp
  exact ⟨_, polyNotB hP, fun hs => by simp [← eP hs]⟩

private theorem Checks.or {p q : α → Prop} (hp : Checks p) (hq : Checks q) :
    Checks (fun a => p a ∨ q a) := by
  classical
  exact (hp.not.and hq.not).not.congr fun _ => by tauto

private theorem Checks.imp {p q : α → Prop} (hp : Checks p) (hq : Checks q) :
    Checks (fun a => p a → q a) := by
  classical
  exact (hp.not.or hq).congr fun _ => by tauto

private theorem Computes.all {f : α → List β} {p : α × β → Prop}
    (hf : Computes f) (hp : Checks p) : Checks (fun a => ∀ b ∈ f a, p (a, b)) := by
  classical
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨P, hP, eP⟩ := hp
  have h := (polyPack polyFirstFrame polyAfterFrame).comp hP
  refine ⟨fun s => allF (fun c b => P (delimit c ++ b)) s (F s),
    polyAllF h ⟨Turing.idComputableInPolyTime bitEncode⟩ hF, ?_⟩
  intro s a hs
  dsimp only
  rw [allF_decode (Q := fun b => decide (p (a, b))) (eF hs)]
  · simp
  · intro r b hr
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact eP (reads_pair hs hr)

private theorem Computes.any {f : α → List β} {p : α × β → Prop}
    (hf : Computes f) (hp : Checks p) : Checks (fun a => ∃ b ∈ f a, p (a, b)) := by
  classical
  exact (hf.all hp.not).not.congr fun _ => by push Not; rfl

private theorem Computes.eq {f g : α → ℕ} (hf : Computes f) (hg : Computes g) :
    Checks (fun a => f a = g a) := by
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨G, hG, eG⟩ := hg
  refine ⟨_, polyNatEq hF hG, fun hs => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (eF hs), Option.some.inj (eG hs)]

private theorem Computes.lt {f g : α → ℕ} (hf : Computes f) (hg : Computes g) :
    Checks (fun a => f a < g a) := by
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨G, hG, eG⟩ := hg
  refine ⟨_, polyNatLt hF hG, fun hs => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (eF hs), Option.some.inj (eG hs)]

private theorem Computes.le {f g : α → ℕ} (hf : Computes f) (hg : Computes g) :
    Checks (fun a => f a ≤ g a) :=
  (hg.lt hf).not.congr fun _ => not_lt

private theorem Computes.count {f : α → List β} {g : α → ℕ} (hf : Computes f) (hg : Computes g) :
    Checks (fun a => (f a).length = g a) := by
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨G, hG, eG⟩ := hg
  refine ⟨_, polyFrameCountEq hG hF, fun hs => ?_⟩
  rw [frameCountEq_decode (eF hs), decide_eq_true_eq, Option.some.inj (eG hs)]

private theorem reads_append {xs ys : Bits} {as bs : List β}
    (hx : bitDecode xs = some as) (hy : bitDecode ys = some bs) :
    bitDecode (xs ++ ys) = some (as ++ bs) := by
  change (undelimitBlocks xs).bind (List.mapM bitDecode) = some as at hx
  obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp hx
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  rw [blocks_decode_sound hp]
  clear hp hx hm
  induction hf with
  | nil => exact hy
  | @cons s a ss l ha _ ih =>
    have ht : bitDecode ((ss.map delimit).flatten ++ ys) = some (l ++ bs) := ih
    simp only [List.map_cons, List.flatten_cons, List.cons_append, List.append_assoc,
      decode_list_delimit, ha, ht]
    rfl

private theorem Computes.append {f g : α → List β} (hf : Computes f) (hg : Computes g) :
    Computes (fun a => f a ++ g a) := by
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨G, hG, eG⟩ := hg
  exact ⟨_, StreamScan.polyAppend hF hG, fun hs => reads_append (eF hs) (eG hs)⟩

private theorem Computes.getD {f : α → List β} {g : α → ℕ} (hf : Computes f)
    (hg : Computes g) (b : β) : Computes (fun a => (f a).getD (g a) b) := by
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨G, hG, eG⟩ := hg
  refine ⟨_, polyIte (polyFrameLt hG hF) (polyFrameAt hG hF) (polyConst (bitEncode b)), ?_⟩
  intro s a hs
  dsimp only
  have he : decodeNat (G s) = g a := Option.some.inj (eG hs)
  rw [frameLt_decode (eF hs), he]
  by_cases h : g a < (f a).length
  · simp only [h, decide_true, ite_true, List.getD_eq_getElem _ _ h]
    simpa only [he] using frameAt_decode (eF hs) (show decodeNat (G s) < _ by rwa [he])
  · simp only [h, decide_false, Bool.false_eq_true, ite_false,
      List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact bitDecode_bitEncode b

private theorem marks_length {xs : Bits} {l : List β} (h : bitDecode xs = some l) :
    (FrameMap.frameMarks xs).length = l.length := by
  change (undelimitBlocks xs).bind (List.mapM bitDecode) = some l at h
  obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hp, FrameMap.frameMarks_frames, List.length_replicate,
    (List.mapM_eq_some_iff_forall₂.mp hm).length_eq]

private theorem poly_index : IsPolyTime (fun s : Bits => encodeNat s.length) := by
  convert CardinalitySubsetSum.polyFramedLength.comp polyFirstFrame using 2 with s
  simpa only [Function.comp_apply, List.append_nil] using
    (firstFrame_delimit (encodeNat s.length) []).symm

private theorem Computes.indices {f : α → List β} (hf : Computes f) :
    Computes (fun a => List.range (f a).length) := by
  obtain ⟨F, hF, eF⟩ := hf
  have hm : IsPolyTime (FrameMap.frameMarks ∘ F) :=
    hF.comp (StreamScan.polyScan FrameMap.marksStep (fun _ => []) false)
  have hi : IsPolyTime (fun s : Bits => delimit (encodeNat (firstFrame s).length)) :=
    polyFirstFrame.comp CardinalitySubsetSum.polyFramedLength
  refine ⟨_, polyTabulate hm (polyConst [])
    (f := fun idx _ => delimit (encodeNat idx.length)) hi, ?_⟩
  intro s a hs
  simp only [Function.comp_apply]
  rw [marks_length (eF hs)]
  convert bitDecode_bitEncode (List.range (f a).length) using 2
  simp only [List.length_replicate, List.flatMap_def]
  change _ = (((List.range (f a).length).map (bitEncode (α := ℕ))).map delimit).flatten
  rw [List.map_map]
  rfl

private theorem Computes.listMap {f : α → List β} {g : α × β → γ} (hf : Computes f)
    (hg : Computes g) : Computes (fun a => (f a).map (fun b => g (a, b))) := by
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨G, hG, eG⟩ := hg
  have hm : IsPolyTime (FrameMap.frameMarks ∘ F) :=
    hF.comp (StreamScan.polyScan FrameMap.marksStep (fun _ => []) false)
  have hi := polyFirstFrame.comp poly_index
  have hitem := polyFrameAt hi (polyAfterFrame.comp hF)
  let emit (idx ctx : Bits) := delimit (G (delimit ctx ++ frameAt (encodeNat idx.length) (F ctx)))
  have hemit : IsPolyTime fun s => emit (firstFrame s) (afterFrame s) :=
    ((polyPack polyAfterFrame hitem).comp hG).comp StreamScan.polyDelimit
  refine ⟨_, polyTabulate hm ⟨Turing.idComputableInPolyTime bitEncode⟩ hemit, ?_⟩
  intro s a hs
  simp only [Function.comp_apply]
  rw [marks_length (eF hs)]
  simp only [List.length_replicate, emit]
  have hd (i : ℕ) (hi : i < (f a).length) :
      bitDecode (frameAt (encodeNat i) (F s)) = some (f a)[i] := by
    simpa only [decode_encodeNat] using
      frameAt_decode (eF hs) (show decodeNat (encodeNat i) < (f a).length by simpa)
  let payload (i : ℕ) := G (delimit s ++ frameAt (encodeNat i) (F s))
  change bitDecode ((List.range (f a).length).flatMap (delimit ∘ payload)) = _
  rw [List.flatMap_def, ← List.map_map (f := payload) (g := delimit)]
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [undelimitBlocks_flatten_delimit]
  change List.mapM bitDecode _ = _
  rw [List.mapM_eq_some_iff_forall₂, List.forall₂_iff_get]
  refine ⟨by simp, fun i hi₁ hi₂ => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
  exact eG (reads_pair hs (hd i (by simpa using hi₂)))

private theorem Computes.sum {f : α → List ℕ} (hf : Computes f) :
    Computes (fun a => (f a).sum) := by
  obtain ⟨F, hF, eF⟩ := hf
  refine ⟨_, hF.comp (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp
    polyFirstFrame), fun hs => ?_⟩
  simp only [Function.comp_apply, Partition.reduceToSubsetSum, eF hs,
    Cslib.Complexity.Karp.encodeSS, firstFrame_delimit]
  exact bitDecode_bitEncode _

end

section

variable {α : Type} [BitstringEncoding α]

private theorem Computes.pairEq {f g : α → ℕ × ℕ} (hf : Computes f) (hg : Computes g) :
    Checks (fun a => f a = g a) :=
  ((hf.fst.eq hg.fst).and (hf.snd.eq hg.snd)).congr fun _ => Prod.ext_iff.symm

private theorem Computes.memPair {f g : α → ℕ} {es : α → Pairs}
    (hf : Computes f) (hg : Computes g) (he : Computes es) :
    Checks (fun a => (f a, g a) ∈ es a) := by
  refine (he.any ((reads_self.snd.fst.eq hf.lift).and
    (reads_self.snd.snd.eq hg.lift))).congr fun a => ?_
  change (∃ e ∈ es a, e.1 = f a ∧ e.2 = g a) ↔ _
  simp

private theorem Computes.legal {n : α → ℕ} {e : α → ℕ × ℕ} (hn : Computes n) (he : Computes e) :
    Checks (fun a => Legal (n a) (e a)) :=
  (he.fst.lt hn).and ((he.snd.lt hn).and (he.fst.eq he.snd).not)

private theorem Computes.nodup {es : α → Pairs} (he : Computes es) :
    Checks (fun a => (es a).Nodup) := by
  let ij := reads_self (α := (α × ℕ) × ℕ)
  have a := he.lift.lift.getD ij.fst.snd (0, 0)
  have b := he.lift.lift.getD ij.snd (0, 0)
  refine (he.indices.all (he.indices.lift.all ((ij.fst.snd.lt ij.snd).imp
    (a.pairEq b).not))).congr fun x => ?_
  simp only [id_eq, List.mem_range, ne_eq, List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj hij
    simpa only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] using h i hi j hj hij
  · intro h i hi j hj hij
    simpa only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] using h i j hi hj hij

private theorem Computes.weight {D : α → List (List ℕ)} {u v : α → ℕ}
    (hD : Computes D) (hu : Computes u) (hv : Computes v) :
    Computes (fun a => weight (D a) (u a) (v a)) :=
  (hD.getD hu []).getD hv 0

private theorem test_well_formed : Checks (WellFormed : Instance → Prop) := by
  let i := reads_self (α := Instance)
  let n := i.fst
  let es := i.snd.fst
  let D := i.snd.snd.fst
  let B := i.snd.snd.snd
  have hedge := es.all (n.lift.legal reads_self.snd |>.and
    (reads_self.snd.snd.memPair reads_self.snd.fst es.lift).not)
  have hrows := D.all (reads_self.snd.count n.lift)
  let uv := reads_self (α := (Instance × ℕ) × ℕ)
  have w := D.lift.lift.weight uv.fst.snd uv.snd
  have w' := D.lift.lift.weight uv.snd uv.fst.snd
  have hsym := D.indices.all (D.indices.lift.all (w.eq w'))
  have hpos := D.indices.all (D.indices.lift.all
    ((uv.fst.snd.eq uv.snd).not.imp ((reads_const 0).lt w)))
  refine (((reads_const 3).le n).and (es.nodup.and (hedge.and ((D.count n).and
    (hrows.and (hsym.and (hpos.and ((reads_const 0).lt B)))))))).congr fun a => ?_
  simp only [id_eq, List.mem_range, WellFormed, Legal]
  constructor
  · rintro ⟨hn, he, hd, hl, hr, hs, hp, hb⟩
    exact ⟨hn, he, fun e hm => by simpa only [and_assoc] using hd e hm, hl, hr,
      hl ▸ hs, hl ▸ hp, hb⟩
  · rintro ⟨hn, he, hd, hl, hr, hs, hp, hb⟩
    exact ⟨hn, he, fun e hm => by simpa only [and_assoc] using hd e hm, hl, hr,
      hl.symm ▸ hs, hl.symm ▸ hp, hb⟩

private theorem test_valid {n d : α → ℕ} {es : α → Pairs} {vs : α → List ℕ} {t : α → Table}
    (hn : Computes n) (hd : Computes d) (he : Computes es) (hv : Computes vs) (ht : Computes t) :
    Checks (fun a => ValidOn (n a) (es a) (d a) (vs a) (t a)) := by
  let v := reads_self (α := α × ℕ)
  let p := reads_self (α := α × (ℕ × ℕ))
  let q := reads_self (α := (α × (ℕ × ℕ)) × (ℕ × ℕ))
  have hcover := hv.all ((v.snd.eq hd.lift).not.imp
    (ht.snd.lift.any (reads_self.snd.fst.eq reads_self.fst.snd)))
  have hstep := ht.snd.all ((p.snd.fst.lt hn.lift).and ((p.snd.fst.eq hd.lift).not.and
    ((p.snd.fst.eq ht.fst.lift).or (ht.snd.lift.any
      ((q.snd.snd.lt q.fst.snd.snd).and
        ((q.fst.snd.fst.memPair q.snd.fst he.lift.lift).or
          (q.snd.fst.memPair q.fst.snd.fst he.lift.lift)))))))
  exact ((ht.fst.lt hn).and ((ht.fst.eq hd).not.and (hcover.and hstep))).congr fun a => by
    rfl

end

private theorem test_certificate : Checks (fun a : Instance × Certificate => Accepts a.1 a.2) := by
  let a := reads_self (α := Instance × Certificate)
  let n := a.fst.fst
  let es := a.fst.snd.fst
  let D := a.fst.snd.snd.fst
  let A := a.snd.fst
  let ts := a.snd.snd
  have hlegal := A.all (n.lift.legal reads_self.snd)
  have hcost := (A.listMap (D.lift.weight reads_self.snd.fst reads_self.snd.snd)).sum.le
    a.fst.snd.snd.snd
  have hall := D.indices.all (ts.lift.any (test_valid n.lift.lift reads_self.fst.snd
    (es.append A).lift.lift D.indices.lift.lift reads_self.snd))
  have hfull := ts.any (test_valid n.lift n.lift (es.append A).lift D.indices.lift reads_self.snd)
  have hcheck := (test_well_formed.on a.fst).and (hlegal.and (hcost.and (hall.and hfull)))
  refine hcheck.congr fun b => ?_
  simp only [Accepts, id_eq]
  refine and_congr_right fun hw => ?_
  rw [show b.1.2.2.1.length = b.1.1 from hw.2.2.2.1, List.range_succ, List.forall_mem_append]
  simp

private theorem verifier : ∃ V : Bits × Bits → Bool, IsPolyTime V ∧
    ∀ x w, V (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Accepts i c := by
  obtain ⟨P, hP, eP⟩ := test_certificate
  let V (a : Bits × Bits) :=
    (bitDecode (α := Instance) a.1).isSome && (bitDecode (α := Certificate) a.2).isSome &&
      P (delimit a.1 ++ a.2)
  refine ⟨V, ?_, ?_⟩
  · have hn := polyDecodable_nat
    have he := polyDecodable_list (polyDecodable_prod hn hn)
    have hI : PolyDecodable Instance :=
      polyDecodable_prod hn (polyDecodable_prod he
        (polyDecodable_prod (polyDecodable_list (polyDecodable_list hn)) hn))
    have hC : PolyDecodable Certificate :=
      polyDecodable_prod he (polyDecodable_list (polyDecodable_prod hn he))
    have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
    let hx := polyFirstFrame.comp hu
    let hw := polyAfterFrame.comp hu
    apply polyFromRaw (combine Bool.and (combine Bool.and (hI _ hx) (hC _ hw))
      ((polyPack hx hw).comp hP))
    rintro ⟨x, w⟩
    have heq : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [V, heq, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      StreamScan.unframeBits_encode]
  · intro x w
    cases hx : bitDecode (α := Instance) x with
    | none => simp [V, hx]
    | some i =>
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [V, hw]
      | some c => simpa [V, hx, hw] using eP (reads_pair hx hw)

end Helpers

/-- **BICONNECTIVITY AUGMENTATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem biconnectivityAugmentation_mem_NP :
    biconnectivityAugmentationDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, hV, eV⟩ := verifier
  refine ⟨50 * (Polynomial.X + 1) ^ 3, V, hV, fun x => ?_⟩
  cases hx : MetaMathlibExt.BitstringEncoding.bitDecode
      (α := BiconnectivityAugmentationInstance) x with
  | none => simp [biconnectivityAugmentationDec, hx, eV]
  | some i =>
    simp only [biconnectivityAugmentationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hb⟩ := accepts_complete hx hw hf
      exact ⟨MetaMathlibExt.BitstringEncoding.bitEncode c, by simpa using hb,
        (eV _ _).mpr ⟨i, c, hx, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode c, hc⟩⟩
    · rintro ⟨w, -, hw⟩
      obtain ⟨j, c, hj, -, hc⟩ := (eV x w).mp hw
      exact accepts_sound ((Option.some.inj (hj.symm.trans hx)) ▸ hc)

end MetaMathlibExt.Complexity.NPComplete.BiconnectivityAugmentation
