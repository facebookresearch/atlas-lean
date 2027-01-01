/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumFillInDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameDistinct
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameRows
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Tactic.Linarith

/-!
# MINIMUM FILL-IN belongs to NP

The binary vertex count can be exponentially larger than the input. We keep only fill edges
between original endpoints and supply ranks only for those endpoints. We test the clique rule
also for tied ranks, so any refinement of the chosen ranks gives an elimination order. Neither
sorting all vertices nor enumerating isolated vertices is part of the verifier.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumFillIn

open BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open DecodedInputTests

private abbrev Rows := List (ℕ × ℕ)
private abbrev Cert := Rows × Rows

/-! ### Certificate predicate and verifier -/

private def linked (E A : Rows) (x y : ℕ) : Prop :=
  x ≠ y ∧ (((x, y) ∈ E ∨ (x, y) ∈ A) ∨ ((y, x) ∈ E ∨ (y, x) ∈ A))

private def covered (R E : Rows) : Prop :=
  ∀ e ∈ E, (∃ t ∈ R, t.1 = e.1) ∧ (∃ t ∈ R, t.1 = e.2)

private def clique (E A R : Rows) : Prop :=
  ∀ v ∈ R, ∀ a ∈ R, ∀ b ∈ R, a.1 ≠ b.1 → ¬ a.2 < v.2 → ¬ b.2 < v.2 →
    linked E A v.1 a.1 → linked E A v.1 b.1 → linked E A a.1 b.1

private def valid (i : MinimumFillInInstance) (c : Cert) : Prop :=
  WellFormed i ∧ WellFormed (i.1, c.1, i.2.2) ∧ c.1.length ≤ i.2.2 ∧
    (∀ e ∈ c.1, (e.2, e.1) ∉ i.2.1 ∧ e ∉ i.2.1) ∧
    covered c.2 i.2.1 ∧ covered c.2 c.1 ∧ clique i.2.1 c.1 c.2

section

variable {D : Type} [BitstringEncoding D] {E A R : D → Rows} {n k x y : D → ℕ}

private theorem testLinked (e : Reads E) (a : Reads A) (u : Reads x) (v : Reads y) :
    Checks (fun d => linked (E d) (A d) (x d) (y d)) :=
  (Checks.eq u v).not.and (((Checks.edge e u v).or (Checks.edge a u v)).or
    ((Checks.edge e v u).or (Checks.edge a v u)))

private theorem testCovered (r : Reads R) (e : Reads E) :
    Checks (fun d => covered (R d) (E d)) := by
  unfold covered
  apply Checks.all e
  refine Checks.and (Checks.any r.lift ?_) (Checks.any r.lift ?_)
  · exact Checks.eq Reads.self.snd.fst Reads.self.fst.snd.fst
  · exact Checks.eq Reads.self.snd.fst Reads.self.fst.snd.snd

private theorem testEdges (u : Reads n) (e : Reads E) :
    Checks (fun d => WellFormed (n d, E d, k d)) := by
  unfold WellFormed
  apply Checks.and
  · -- Compare canonical frames, so distinct raw representations of a pair count as duplicates.
    obtain ⟨_, he, h⟩ := e
    obtain ⟨_, hC, hc⟩ :=
      polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
    refine ⟨_, polyDistinctFrames (he.comp hC), fun hs => ?_⟩
    rw [Function.comp_apply, hc _ _ (h hs), distinctFrames, FrameRows.countCheck_bitEncode,
      decide_eq_true_eq]
  · apply Checks.all e
    have z := (Reads.self (α := D × (ℕ × ℕ))).snd
    exact (Checks.lt z.fst u.lift).and ((Checks.lt z.snd u.lift).and
      ((Checks.eq z.fst z.snd).not.and (Checks.edge e.lift z.snd z.fst).not))

private theorem testClique (e : Reads E) (a : Reads A) (r : Reads R) :
    Checks (fun d => clique (E d) (A d) (R d)) := by
  unfold clique
  apply Checks.all r
  apply Checks.all r.lift
  apply Checks.all r.lift.lift
  have z := Reads.self (α := ((D × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ))
  have v := z.fst.fst.snd
  have i := z.fst.snd
  have j := z.snd
  apply Checks.imp (Checks.eq i.fst j.fst).not
  apply Checks.imp (Checks.lt i.snd v.snd).not
  apply Checks.imp (Checks.lt j.snd v.snd).not
  apply Checks.imp (testLinked e.lift.lift.lift a.lift.lift.lift v.fst i.fst)
  apply Checks.imp (testLinked e.lift.lift.lift a.lift.lift.lift v.fst j.fst)
  exact testLinked e.lift.lift.lift a.lift.lift.lift i.fst j.fst

end

private theorem testValid : Checks (fun z : MinimumFillInInstance × Cert => valid z.1 z.2) := by
  have z := Reads.self (α := MinimumFillInInstance × Cert)
  have n := z.fst.fst
  have e := z.fst.snd.fst
  have k := z.fst.snd.snd
  have a := z.snd.fst
  have r := z.snd.snd
  unfold valid
  apply Checks.and (testEdges (k := fun d => d.1.2.2) n e)
  apply Checks.and (testEdges (k := fun d => d.1.2.2) n a)
  apply Checks.and (Checks.lengthLe a k)
  refine Checks.and (Checks.all a ?_)
    ((testCovered r e).and ((testCovered r a).and (testClique e a r)))
  have t := (Reads.self (α := (MinimumFillInInstance × Cert) × (ℕ × ℕ))).snd
  exact (Checks.edge e.lift t.snd t.fst).not.and (Checks.edge e.lift t.fst t.snd).not

/-! ### From a certificate to a full ordering -/

private theorem adj_iff {i : MinimumFillInInstance} {A : Rows} {a b : Fin i.1} :
    (GraphAug i A).Adj a b ↔ linked i.2.1 A a b := by
  simp only [GraphAug, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, linked,
    List.mem_append, ne_eq, Fin.val_inj]

private theorem covered.ends {E A R : Rows} (h : covered R E) (k : covered R A)
    {u v : ℕ} (m : linked E A u v) : (∃ t ∈ R, t.1 = u) ∧ (∃ t ∈ R, t.1 = v) := by
  rcases m.2 with (m | m) | (m | m)
  · exact h _ m
  · exact k _ m
  · exact (h _ m).symm
  · exact (k _ m).symm

private theorem orderByRank {n : ℕ} (r : Fin n → ℕ) :
    ∃ l : List (Fin n), l.Perm (List.finRange n) ∧
      ∀ x y, l.idxOf x < l.idxOf y → r x ≤ r y := by
  let cmp (x y : Fin n) := decide (r x ≤ r y)
  let l := (List.finRange n).mergeSort cmp
  have perm : l.Perm (List.finRange n) := List.mergeSort_perm _ _
  have sorted : l.Pairwise (fun x y => cmp x y = true) :=
    List.pairwise_mergeSort (by simp only [cmp, decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp [cmp, le_total]) _
  refine ⟨l, perm, fun x y h => ?_⟩
  have bound (a : Fin n) : l.idxOf a < l.length :=
    List.idxOf_lt_length_iff.mpr (perm.mem_iff.mpr (List.mem_finRange a))
  have rel := List.pairwise_iff_getElem.mp sorted _ _ (bound x) (bound y) h
  simpa only [cmp, decide_eq_true_eq, List.getElem_idxOf] using rel

private theorem sound {i : MinimumFillInInstance} {c : Cert} (h : valid i c) :
    WellFormed i ∧ MinimumFillInFeasible i := by
  classical
  obtain ⟨hw, ha, hk, hd, he, hc, rule⟩ := h
  let seen (x : ℕ) := ∃ t ∈ c.2, t.1 = x
  let r (x : ℕ) := if s : seen x then (Classical.choose s).2 else 0
  have row {x : ℕ} (s : seen x) : (x, r x) ∈ c.2 := by
    obtain ⟨hm, hx⟩ := Classical.choose_spec s
    simpa only [r, dite_eq_left s, hx, Prod.mk.eta] using
      (show ((Classical.choose s).1, (Classical.choose s).2) ∈ c.2 from hm)
  obtain ⟨l, perm, mono⟩ := orderByRank (fun x : Fin i.1 => r x)
  refine ⟨hw, l, perm, c.1, ha.1, hk, fun e m => ?_, fun v a b ab va vb h₁ h₂ => ?_⟩
  · obtain ⟨u, w, ne, rev⟩ := ha.2 e m
    exact ⟨u, w, ne, rev, hd e m⟩
  · have m := adj_iff.mp h₁
    have k := adj_iff.mp h₂
    obtain ⟨sv, sa⟩ := he.ends hc m
    have sb := (he.ends hc k).2
    exact adj_iff.mpr (rule _ (row sv) _ (row sa) _ (row sb) (fun eq => ab (Fin.ext eq))
      (not_lt.mpr (mono v a va)) (not_lt.mpr (mono v b vb)) m k)

/-! ### Restricting witnesses to the input endpoints -/

private theorem complete {i : MinimumFillInInstance} (hw : WellFormed i)
    (hf : MinimumFillInFeasible i) :
    ∃ c : Cert, valid i c ∧ c.1.length ≤ (2 * i.2.1.length) ^ 2 ∧
      c.2.length ≤ 2 * i.2.1.length ∧ ∀ t ∈ c.2, t.1 < i.1 ∧ t.2 < i.1 := by
  obtain ⟨l, perm, A, nd, budget, legal, perfect⟩ := hf
  let V := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  have size : V.length = 2 * i.2.1.length := by simp [V, two_mul]
  have inRange {x : ℕ} (h : x ∈ V) : x < i.1 := by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact (hw.2 e he).1
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact (hw.2 e he).2.1
  let B := A.filter fun e => decide (e.1 ∈ V ∧ e.2 ∈ V)
  have sub : B.Sublist A := List.filter_sublist
  have ends {e : ℕ × ℕ} (m : e ∈ B) : e.1 ∈ V ∧ e.2 ∈ V :=
    of_decide_eq_true (List.mem_filter.mp m).2
  have keep {x y : Fin i.1} (hx : x.val ∈ V) (hy : y.val ∈ V) :
      linked i.2.1 B x y ↔ (GraphAug i A).Adj x y := by
    rw [adj_iff]
    simp [linked, B, hx, hy]
  let R := V.attach.map fun x => (x.val, l.idxOf (⟨x.val, inRange x.property⟩ : Fin i.1))
  have has {x : ℕ} (m : x ∈ V) : ∃ t ∈ R, t.1 = x :=
    ⟨_, List.mem_map_of_mem (a := (⟨x, m⟩ : {x // x ∈ V})) (by simp), rfl⟩
  have row {t : ℕ × ℕ} (m : t ∈ R) : ∃ x : Fin i.1, x.val ∈ V ∧ t = (x.val, l.idxOf x) := by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp m
    exact ⟨⟨x.val, inRange x.property⟩, x.property, rfl⟩
  have mem (x : Fin i.1) : x ∈ l := perm.mem_iff.mpr (List.mem_finRange x)
  have strict {x y : Fin i.1} (ne : x.val ≠ y.val) (le : ¬ l.idxOf y < l.idxOf x) :
      l.idxOf x < l.idxOf y :=
    lt_of_le_of_ne (not_lt.mp le) fun eq => ne (congrArg Fin.val ((List.idxOf_inj (mem x)).mp eq))
  have hb := nd.sublist sub
  refine ⟨(B, R), ⟨hw, ⟨hb, ?_⟩, sub.length_le.trans budget, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro e m
    obtain ⟨u, v, ne, rev, _⟩ := legal e (sub.subset m)
    exact ⟨u, v, ne, fun h => rev (sub.subset h)⟩
  · exact fun e m => (legal e (sub.subset m)).2.2.2.2
  · intro e m
    exact ⟨has (List.mem_append_left _ (List.mem_map_of_mem m)),
      has (List.mem_append_right _ (List.mem_map_of_mem m))⟩
  · exact fun _ m => ⟨has (ends m).1, has (ends m).2⟩
  · intro v mv a ma b mb
    obtain ⟨x, hx, rfl⟩ := row mv
    obtain ⟨y, hy, rfl⟩ := row ma
    obtain ⟨z, hz, rfl⟩ := row mb
    intro ne le₁ le₂ xy xz
    exact (keep hy hz).mpr (perfect x y z (fun h => ne (congrArg Fin.val h))
      (strict xy.1 le₁) (strict xz.1 le₂) ((keep hx hy).mp xy) ((keep hx hz).mp xz))
  · have hs : B ⊆ V ×ˢ V := fun _ m => List.mem_product.mpr (ends m)
    simpa only [List.length_product, size, pow_two] using hb.length_le_of_subset hs
  · simp [R, size]
  · intro t m
    obtain ⟨x, _, rfl⟩ := row m
    refine ⟨x.isLt, ?_⟩
    simpa only [perm.length_eq, List.length_finRange] using List.idxOf_lt_length_iff.mpr (mem x)

private theorem rowBits {n : ℕ} {l : Rows} (h : ∀ t ∈ l, t.1 < n ∧ t.2 < n) :
    (bitEncode l).length ≤ l.length * (6 * n.size + 3) := by
  rw [show 6 * n.size + 3 = 2 * (3 * n.size + 1) + 1 by omega]
  apply length_bitEncode_list_le
  intro t ht
  rw [BinaryNatEncoding.bitEncode_pair_nat_length]
  have := Nat.size_le_size (h t ht).1.le
  have := Nat.size_le_size (h t ht).2.le
  omega

private theorem short {x : List Bool} {i : MinimumFillInInstance} (hx : bitDecode x = some i)
    {c : Cert} (hv : valid i c) (ha : c.1.length ≤ (2 * i.2.1.length) ^ 2)
    (hr : c.2.length ≤ 2 * i.2.1.length) (ht : ∀ t ∈ c.2, t.1 < i.1 ∧ t.2 < i.1) :
    (bitEncode c).length ≤ 64 * (x.length + 1) ^ 3 := by
  have hn : i.1.size ≤ x.length := by
    have h : decodeNat (firstFrame x) = i.1 := Option.some.inj (decode_pair_fields hx).1
    rw [← h, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    refine (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans ?_
    obtain ⟨p, r, rfl, _, _⟩ := decoded_pair_parts hx
    rw [firstFrame_delimit, List.length_append, length_delimit]
    omega
  have hm : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have scale := Nat.mul_le_mul_left 2 hm
  have cost : 6 * i.1.size + 3 ≤ 6 * x.length + 3 := by omega
  have add := (rowBits (l := c.1) (n := i.1) fun e m =>
    ⟨(hv.2.1.2 e m).1, (hv.2.1.2 e m).2.1⟩).trans
      (Nat.mul_le_mul (ha.trans (Nat.pow_le_pow_left scale 2)) cost)
  have ranks := (rowBits ht).trans (Nat.mul_le_mul (hr.trans scale) cost)
  rw [length_bitEncode_prod]
  nlinarith

/-- **MINIMUM FILL-IN (CHORDAL COMPLETION) belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem minimumFillIn_mem_NP :
    minimumFillInDec ∈ Cslib.Complexity.NP := by
  classical
  have rows := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi := polyDecodable_prod polyDecodable_nat (polyDecodable_prod rows polyDecodable_nat)
  refine DecodedInputTests.mem_NP_of_checks
    (good := fun i => WellFormed i ∧ MinimumFillInFeasible i) (check := valid)
    hi (polyDecodable_prod rows rows) (Polynomial.C 64 * (Polynomial.X + 1) ^ 3)
    ?_ testValid (fun _ _ => sound) ?_
  · intro x
    cases hx : bitDecode (α := MinimumFillInInstance) x <;> simp [minimumFillInDec, hx]
  · rintro x i hx ⟨hw, hf⟩
    obtain ⟨c, hv, ha, hr, ht⟩ := complete hw hf
    exact ⟨c, hv, by simpa using short hx hv ha hr ht⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumFillIn
