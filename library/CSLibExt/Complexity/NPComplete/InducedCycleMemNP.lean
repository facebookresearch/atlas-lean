/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.InducedCycleDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# INDUCED CYCLE belongs to NP

The certificate gives a length `m` and a table of `(position, vertex)` pairs. The verifier
checks that position zero occurs and every non-final position has its successor in the table.
It compares every two rows for equality and adjacency in both directions, including the edge
from the last position back to zero. It never enumerates a binary bound: the loops range over
explicit rows and edges. Every cycle vertex occurs among the endpoints of the input edges,
so even a graph with many isolated vertices needs only a short table.
-/

namespace MetaMathlibExt.Complexity.NPComplete.InducedCycle

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open InducedPath (InducedPathInstance)
open GraphColoring.Verification
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open DecodedInputTests
open MaximumWeightConnectedSubgraph (size_decodeNat_le)

private abbrev Table := List (ℕ × ℕ)

/-- The two positions are consecutive in the cyclic order on `m` positions. -/
private def Consecutive (m i j : ℕ) : Prop :=
  i + 1 = j ∨ j + 1 = i ∨ (i + 1 = m ∧ j = 0) ∨ (j + 1 = m ∧ i = 0)

private theorem consecutive_iff {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    Consecutive m i j ↔ (SimpleGraph.cycleGraph m).Adj i j := by
  rw [SimpleGraph.cycleGraph_adj', Consecutive]
  have h := Fin.coe_int_sub_eq_ite i j
  have h' := Fin.coe_int_sub_eq_ite j i
  split_ifs at h h' <;> omega

/-- The table covers the positions and identifies exactly the edges of the cycle. -/
private def CycleTable (n : ℕ) (E : List (ℕ × ℕ)) (m : ℕ) (R : Table) : Prop :=
  (∃ a ∈ R, a.1 = 0) ∧ ∀ a ∈ R, a.1 < m ∧ a.2 < n ∧
    (a.1 + 1 = m ∨ ∃ b ∈ R, a.1 + 1 = b.1) ∧ ∀ b ∈ R,
      (a.2 = b.2 ↔ a.1 = b.1) ∧
      (a.2 ≠ b.2 ∧ ((a.2, b.2) ∈ E ∨ (b.2, a.2) ∈ E) ↔ Consecutive m a.1 b.1)

private theorem table_sound {i : InducedPathInstance} {m : ℕ} {R : Table}
    (hk : i.2.2 ≤ m) (hm : 3 ≤ m) (h : CycleTable i.1 i.2.1 m R) : InducedCycleFeasible i := by
  have cover (j : ℕ) (hj : j < m) : ∃ v, (j, v) ∈ R := by
    induction j with
    | zero =>
      obtain ⟨⟨_, v⟩, hv, rfl⟩ := h.1
      exact ⟨v, hv⟩
    | succ j ih =>
      obtain ⟨v, hv⟩ := ih (by omega)
      obtain ⟨⟨k, w⟩, hw, he⟩ := ((h.2 _ hv).2.2.1).resolve_left (Nat.ne_of_lt hj)
      exact ⟨w, by simpa only [show j + 1 = k from he] using hw⟩
  choose v hv using fun j : Fin m => cover j j.isLt
  let f : Fin m → Fin i.1 := fun j => ⟨v j, (h.2 _ (hv j)).2.1⟩
  have hp (j k : Fin m) := (h.2 _ (hv j)).2.2.2 _ (hv k)
  refine ⟨m, hk, hm, ⟨{ toFun := f, inj' := ?_, map_rel_iff' := ?_ }⟩⟩
  · exact fun j k he => Fin.ext ((hp j k).1.mp (congrArg Fin.val he))
  · intro j k
    change f j ≠ f k ∧ ((v j, v k) ∈ i.2.1 ∨ (v k, v j) ∈ i.2.1) ↔ _
    rw [Ne, Fin.ext_iff]
    exact (hp j k).2.trans (consecutive_iff hm j k)

private theorem table_complete {i : InducedPathInstance} {m : ℕ} (hm : 3 ≤ m)
    (f : SimpleGraph.cycleGraph m ↪g InducedPath.Graph i) :
    CycleTable i.1 i.2.1 m ((List.finRange m).map fun j => (j.val, (f j).val)) := by
  have mem (j : Fin m) : (j.val, (f j).val) ∈
      (List.finRange m).map (fun j => (j.val, (f j).val)) :=
    List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  refine ⟨⟨_, mem ⟨0, by omega⟩, rfl⟩, ?_⟩
  simp only [List.forall_mem_map, List.mem_finRange, forall_const]
  refine fun j => ⟨j.isLt, (f j).isLt, ?_, fun k => ⟨?_, ?_⟩⟩
  · by_cases h : j.val + 1 = m
    · exact Or.inl h
    · exact Or.inr ⟨_, mem ⟨j.val + 1, by omega⟩, rfl⟩
  · rw [← Fin.ext_iff, ← Fin.ext_iff, f.injective.eq_iff]
  · rw [consecutive_iff hm, ← f.map_rel_iff, Ne, ← Fin.ext_iff]
    rfl

/-- All images are edge endpoints, regardless of the number of isolated vertices. -/
private theorem cycle_length_le {i : InducedPathInstance} {m : ℕ} (hm : 3 ≤ m)
    (f : SimpleGraph.cycleGraph m ↪g InducedPath.Graph i) : m ≤ 2 * i.2.1.length := by
  let ends := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  have mem (j : Fin m) : (f j).val ∈ ends := by
    obtain ⟨k, hk⟩ : ∃ k : Fin m, Consecutive m j k := by
      by_cases h : j.val + 1 < m
      · exact ⟨⟨j.val + 1, h⟩, Or.inl rfl⟩
      · exact ⟨⟨0, by omega⟩, Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))⟩
    have hadj := f.map_rel_iff.mpr ((consecutive_iff hm j k).mp hk)
    change f j ≠ f k ∧ (((f j).val, (f k).val) ∈ i.2.1 ∨
      ((f k).val, (f j).val) ∈ i.2.1) at hadj
    rcases hadj.2 with he | he
    · exact List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) he)
    · exact List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) he)
  have hcard := Fintype.card_le_of_injective (fun j => (⟨(f j).val,
    List.mem_toFinset.mpr (mem j)⟩ : ends.toFinset)) (by
      intro j k he
      exact f.injective (Fin.ext (congrArg Subtype.val he)))
  rw [Fintype.card_fin, Fintype.card_coe] at hcard
  simpa [ends, two_mul] using hcard.trans (List.toFinset_card_le _)

private theorem certificate_length {x : List Bool} {i : InducedPathInstance}
    (hx : bitDecode x = some i) {m : ℕ} (hm : 3 ≤ m)
    (f : SimpleGraph.cycleGraph m ↪g InducedPath.Graph i) :
    (bitEncode (m, (List.finRange m).map fun j => (j.val, (f j).val))).length ≤
      20 * (x.length + 1) ^ 2 := by
  have hmn := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_fin] at hmn
  have hmx := (cycle_length_le hm f).trans
    (Nat.mul_le_mul_left 2 (decoded_middle_list_length_le hx))
  have hn : i.1.size ≤ x.length + 1 := by
    obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
    rw [← show decodeNat p = i.1 from Option.some.inj hp]
    simp only [List.length_append, length_delimit]
    exact (size_decodeNat_le p).trans (by omega)
  let R := (List.finRange m).map fun j => (j.val, (f j).val)
  have hR := length_bitEncode_list_le (l := R) (m := 3 * i.1.size + 1) (by
    simp only [R, List.forall_mem_map, BinaryNatEncoding.bitEncode_pair_nat_length]
    intro j _
    have := Nat.size_le_size (j.isLt.le.trans hmn)
    have := Nat.size_le_size (f j).isLt.le
    omega)
  rw [show R.length = m by simp [R]] at hR
  rw [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  have hs := Nat.size_le_size hmn
  have hb := hR.trans (Nat.mul_le_mul hmx
    (show 2 * (3 * i.1.size + 1) + 1 ≤ 6 * (x.length + 1) + 3 by omega))
  nlinarith

/-! ### Polynomial-time checks on the graph and cycle table -/

private theorem identity_colouring {n : ℕ} {E : Table} :
    ok n n E E = true ↔ GraphColoring.WellFormed (n, E, n) := by
  refine ⟨fun h => (sound h).1, ?_⟩
  rintro ⟨hnd, he⟩
  have hr := recs_map E id
  rw [List.map_id] at hr
  simp only [ok, hr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, List.forall_mem_map, single_iff, allPairs_iff, List.pairwise_map, id_eq]
  refine ⟨⟨⟨trivial, em _⟩, fun p hp => ?_⟩, ?_⟩
  · obtain ⟨h₁, h₂, h₃, -⟩ := he p hp
    exact ⟨h₁, h₂, h₁, h₂, h₃, h₃⟩
  · refine hnd.imp_of_mem fun {a b} ha hb hab => ?_
    rw [pairOk_iff]
    exact ⟨fun h => hab (Prod.ext h.1 h.2), fun h => (he b hb).2.2.2
      ((Prod.ext h.1 h.2 : a = (b.2, b.1)) ▸ ha), id, id, id, id⟩

private def check (i : InducedPathInstance) (c : ℕ × Table) : Prop :=
  InducedPath.WellFormed i ∧ i.2.2 ≤ c.1 ∧ 3 ≤ c.1 ∧ CycleTable i.1 i.2.1 c.1 c.2

private theorem checkPoly : Checks (fun z : InducedPathInstance × ℕ × Table => check z.1 z.2) := by
  have h : Reads (fun z : InducedPathInstance × ℕ × Table => z) := Reads.self
  have hn := h.fst.fst
  have he := h.fst.snd.fst
  have hk := h.fst.snd.snd
  have hm := h.snd.fst
  have hr := h.snd.snd
  have hg := Checks.colour hn he he
  simp only [identity_colouring, GraphColoring.WellFormed] at hg
  unfold check InducedPath.WellFormed CycleTable
  apply Checks.and (hg.and ((Checks.lt (Reads.const 0) hk).and (Decoded.Test.le hk hn)))
  apply Checks.and (Decoded.Test.le hk hm)
  apply Checks.and (Decoded.Test.le (.const 3) hm)
  apply Checks.and
  · apply Checks.any hr
    exact Checks.eq Reads.self.snd.fst (Reads.const 0)
  apply Checks.all hr
  apply Checks.and (Checks.lt Reads.self.snd.fst hm.lift)
  apply Checks.and (Checks.lt Reads.self.snd.snd hn.lift)
  have ha : Reads (fun z : (InducedPathInstance × ℕ × Table) × ℕ × ℕ => z.2) := Reads.self.snd
  have hi := Decoded.Readable.add ha.fst (.const 1)
  apply Checks.and
  · apply Checks.or (Checks.eq hi hm.lift)
    apply Checks.any hr.lift
    exact Checks.eq hi.lift Reads.self.snd.fst
  apply Checks.all hr.lift
  have hb : Reads (fun z : ((InducedPathInstance × ℕ × Table) × ℕ × ℕ) × ℕ × ℕ => z.2) :=
    Reads.self.snd
  have hj := Decoded.Readable.add hb.fst (.const 1)
  have hv := Checks.eq ha.snd.lift hb.snd
  have hp := Checks.eq ha.fst.lift hb.fst
  have hadj := Checks.joins he.lift.lift ha.snd.lift hb.snd
  have hcyc := (Checks.eq hi.lift hb.fst).or ((Checks.eq hj ha.fst.lift).or
    (((Checks.eq hi.lift hm.lift.lift).and (Checks.eq hb.fst (.const 0))).or
      ((Checks.eq hj hm.lift.lift).and (Checks.eq ha.fst.lift (.const 0)))))
  simp only [iff_iff_implies_and_implies]
  exact ((hv.imp hp).and (hp.imp hv)).and ((hadj.imp hcyc).and (hcyc.imp hadj))

-- The executable bit-string version of `check` used by the verifier examples.
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode q.2).any fun c => (bitDecode q.1).any fun i =>
    @decide (check i c) (by
      unfold check InducedPath.WellFormed CycleTable Consecutive
      infer_instance)

private theorem verify_iff {x w : List Bool} {i : InducedPathInstance} {m : ℕ} {R : Table}
    (hx : bitDecode x = some i) (hw : bitDecode w = some (m, R)) :
    verify (x, w) = true ↔ InducedPath.WellFormed i ∧ i.2.2 ≤ m ∧ 3 ≤ m ∧
      CycleTable i.1 i.2.1 m R := by
  simp only [verify, hx, hw, Option.any_some, check, InducedPath.WellFormed, CycleTable,
    Consecutive, decide_eq_true_eq]

/-- **INDUCED CYCLE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem inducedCycle_mem_NP :
    inducedCycleDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hr := polyDecodable_list (polyDecodable_prod hn hn)
  refine mem_NP_of_checks (good := fun i => InducedPath.WellFormed i ∧ InducedCycleFeasible i)
    (check := check) (polyDecodable_prod hn (polyDecodable_prod hr hn))
    (polyDecodable_prod hn hr) (Polynomial.C 20 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) checkPoly (fun i c h => ?_) ?_
  · cases hx : bitDecode (α := InducedPathInstance) x <;> simp [inducedCycleDec, hx]
  · exact ⟨h.1, table_sound h.2.1 h.2.2.1 h.2.2.2⟩
  · rintro x i hx ⟨hi, m, hk, hm, ⟨f⟩⟩
    exact ⟨(m, _), ⟨hi, hk, hm, table_complete hm f⟩, by simpa using certificate_length hx hm f⟩

end MetaMathlibExt.Complexity.NPComplete.InducedCycle
