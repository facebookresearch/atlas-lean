/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.SubgraphIsomorphismDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.InducedPathMemNP
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Logic.Equiv.Fintype

/-!
# SUBGRAPH ISOMORPHISM belongs to NP

The certificate records the images of the endpoints of the pattern edges, without listing
isolated vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SubgraphIsomorphism

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolyTimeKit
open DecodedInputTests

private abbrev Pairs := List (ℕ × ℕ)
private abbrev Bits := List Bool

private def Matches (t : Pairs) (e d : ℕ × ℕ) : Prop :=
  (e.1, d.1) ∈ t ∧ (e.2, d.2) ∈ t

private def Covers (g h t : Pairs) : Prop :=
  (∀ p ∈ t, ∀ q ∈ t, p.1 = q.1 ↔ p.2 = q.2) ∧
  ∀ e ∈ h, ∃ d ∈ g, Matches t e d ∨ Matches t e d.swap

-- Only rows between actual vertices are needed. Both projections of these rows are
-- injective, so a permutation of the host can realise the partial assignment.
private theorem extend {n m : ℕ} {g h t : Pairs} (hw : WellFormed (n, g, m, h))
    (hmn : m ≤ n) (ht : Covers g h t) : SubgraphIsomorphismFeasible (n, g, m, h) := by
  let R := {p : Fin n × Fin n // (p.1.val, p.2.val) ∈ t}
  let a : R → Fin n := fun p => p.val.1
  let b : R → Fin n := fun p => p.val.2
  have eq (p q : R) : a p = a q ↔ b p = b q := by
    rw [← Fin.val_inj, ← Fin.val_inj (a := b p)]
    exact ht.1 _ p.property _ q.property
  have ha : Function.Injective a := fun p q he =>
    Subtype.ext (Prod.ext he ((eq p q).mp he))
  have hb : Function.Injective b := fun p q he =>
    Subtype.ext (Prod.ext ((eq p q).mpr he) he)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair a b ha hb
  let f := σ ∘ Fin.castLE hmn
  have row (u : Fin m) {v : ℕ} (hv : v < n) (hu : (u.val, v) ∈ t) : (f u).val = v :=
    congrArg Fin.val (hσ ⟨(Fin.castLE hmn u, ⟨v, hv⟩), hu⟩)
  have inj : Function.Injective f := σ.injective.comp (Fin.castLE_injective hmn)
  refine ⟨f, inj, fun e he hu hv => ?_⟩
  obtain ⟨d, hd, hor⟩ := ht.2 e he
  obtain ⟨hx, hy, -, -⟩ := hw.2.1 d hd
  rw [GraphHost, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun heq => (hw.2.2.2 e he).2.2.1 (congrArg Fin.val (inj heq)), ?_⟩
  rcases hor with hdir | hrev
  · left
    rw [row ⟨e.1, hu⟩ hx hdir.1, row ⟨e.2, hv⟩ hy hdir.2]
    exact hd
  · right
    rw [row ⟨e.1, hu⟩ hy hrev.1, row ⟨e.2, hv⟩ hx hrev.2]
    exact hd

private theorem restrict {n m : ℕ} {g h : Pairs} (hw : WellFormed (n, g, m, h))
    (hf : SubgraphIsomorphismFeasible (n, g, m, h)) :
    m ≤ n ∧ ∃ t : Pairs, Covers g h t ∧ t.length = 2 * h.length ∧
      ∀ p ∈ t, p.1 < n ∧ p.2 < n := by
  obtain ⟨f, hinj, hadj⟩ := hf
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective f hinj
  let ends := h.map Prod.fst ++ h.map Prod.snd
  have lt (v : ℕ) (hv : v ∈ ends) : v < m := by
    rcases List.mem_append.mp hv with hl | hr
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
      exact (hw.2.2.2 e he).1
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      exact (hw.2.2.2 e he).2.1
  let verts := ends.attach.map fun v => (⟨v.val, lt _ v.property⟩ : Fin m)
  let t := verts.map fun u => (u.val, (f u).val)
  have row (u : Fin m) (hu : u.val ∈ ends) : (u.val, (f u).val) ∈ t :=
    List.mem_map.mpr ⟨u, List.mem_map.mpr ⟨⟨u.val, hu⟩, List.mem_attach .., rfl⟩, rfl⟩
  refine ⟨hmn, t, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro p hp q hq
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hp
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hq
    simp only [Fin.val_inj, hinj.eq_iff]
  · intro e he
    obtain ⟨hu, hv, -, -⟩ := hw.2.2.2 e he
    have l := row ⟨e.1, hu⟩ (List.mem_append_left _ (List.mem_map_of_mem he))
    have r := row ⟨e.2, hv⟩ (List.mem_append_right _ (List.mem_map_of_mem he))
    have edge := hadj e he hu hv
    rw [GraphHost, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at edge
    rcases edge.2 with hd | hd
    · exact ⟨_, hd, Or.inl ⟨l, r⟩⟩
    · exact ⟨_, hd, Or.inr ⟨l, r⟩⟩
  · simp [t, verts, ends, two_mul]
  · intro p hp
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hp
    exact ⟨lt_of_lt_of_le u.isLt hmn, (f u).isLt⟩

private theorem short {x : Bits} {n m : ℕ} {g h t : Pairs}
    (hx : bitDecode x = some (n, g, m, h)) (hl : t.length = 2 * h.length)
    (ht : ∀ p ∈ t, p.1 < n ∧ p.2 < n) : (bitEncode t).length ≤ 18 * (x.length + 1) ^ 2 := by
  obtain ⟨N, y, rfl, hN, hy⟩ := decoded_pair_parts hx
  obtain ⟨G, z, rfl, -, hz⟩ := decoded_pair_parts hy
  have hn : n.size ≤ N.length + 1 := by
    rw [← (Option.some.inj hN : decodeNat N = n), ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le N
  have hh := decoded_snd_list_length_le hz
  have hb : (bitEncode t).length ≤ t.length * (2 * (3 * n.size + 1) + 1) := by
    apply length_bitEncode_list_le
    intro p hp
    rw [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.length_bitEncode]
    have := Nat.size_le_size (ht p hp).1.le
    have := Nat.size_le_size (ht p hp).2.le
    omega
  apply hb.trans
  rw [hl]
  simp only [List.length_append, length_delimit]
  set L := 2 * N.length + 1 + (2 * G.length + 1 + z.length)
  calc
    _ ≤ (2 * (L + 1)) * (9 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

private def check (i : SubgraphIsomorphismInstance) (t : Pairs) : Prop :=
  WellFormed i ∧ i.2.2.1 ≤ i.1 ∧ Covers i.2.1 i.2.2.2 t

-- Executable form of the same predicate for the bit-string examples.
private def verify (z : Bits × Bits) : Bool :=
  match bitDecode (α := SubgraphIsomorphismInstance) z.1, bitDecode (α := Pairs) z.2 with
  | some i, some t =>
    letI : Decidable (WellFormed i) := by unfold WellFormed; infer_instance
    letI : Decidable (Covers i.2.1 i.2.2.2 t) := by unfold Covers Matches; infer_instance
    letI : Decidable (check i t) := by unfold check; infer_instance
    decide (check i t)
  | _, _ => false

private theorem checkPoly : Checks fun z : SubgraphIsomorphismInstance × Pairs =>
    check z.1 z.2 := by
  have i := (Reads.self (α := SubgraphIsomorphismInstance × Pairs)).fst
  have t := (Reads.self (α := SubgraphIsomorphismInstance × Pairs)).snd
  have g := i.snd.fst
  have h := i.snd.snd.snd
  unfold check Covers Matches
  apply Checks.and
  · have wf (n : ℕ) (es : Pairs) : GraphColoring.Verification.ok n n es es = true ↔
        GraphColoring.WellFormed (n, es, n) :=
      ⟨fun h => (GraphColoring.Verification.sound h).1, InducedPath.ok_self⟩
    simpa only [wf, WellFormed, GraphColoring.WellFormed, and_assoc] using
      (Checks.colour i.fst g g).and (Checks.colour i.snd.snd.fst h h)
  apply Checks.and (by simpa only [not_lt] using (Checks.lt i.fst i.snd.snd.fst).not)
  apply Checks.and
  · apply Checks.all t
    apply Checks.all t.lift
    simp only [iff_iff_implies_and_implies]
    have p := Reads.self (α := ((SubgraphIsomorphismInstance × Pairs) × ℕ × ℕ) × ℕ × ℕ)
    have a := Checks.eq p.fst.snd.fst p.snd.fst
    have b := Checks.eq p.fst.snd.snd p.snd.snd
    exact (a.imp b).and (b.imp a)
  · apply Checks.all h
    apply Checks.any g.lift
    simp only [Prod.fst_swap, Prod.snd_swap]
    exact ((Checks.edge t.lift.lift Reads.self.fst.snd.fst Reads.self.snd.fst).and
      (Checks.edge t.lift.lift Reads.self.fst.snd.snd Reads.self.snd.snd)).or
      ((Checks.edge t.lift.lift Reads.self.fst.snd.fst Reads.self.snd.snd).and
        (Checks.edge t.lift.lift Reads.self.fst.snd.snd Reads.self.snd.fst))

/-- **SUBGRAPH ISOMORPHISM belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem subgraphIsomorphism_mem_NP :
    subgraphIsomorphismDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ SubgraphIsomorphismFeasible i)
    (check := check) (fun _ h => h.comp Decodable.isSome) (fun _ h => h.comp Decodable.isSome)
    (Polynomial.C 18 * (Polynomial.X + 1) ^ 2) (fun x => ?_) checkPoly
    (fun i t h => ⟨h.1, extend h.1 h.2.1 h.2.2⟩) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := SubgraphIsomorphismInstance) x <;> simp [subgraphIsomorphismDec, hx]
  · obtain ⟨hmn, t, ht, hl, hb⟩ := restrict h.1 h.2
    exact ⟨t, ⟨h.1, hmn, ht⟩, by simpa using short hx hl hb⟩

end MetaMathlibExt.Complexity.NPComplete.SubgraphIsomorphism
