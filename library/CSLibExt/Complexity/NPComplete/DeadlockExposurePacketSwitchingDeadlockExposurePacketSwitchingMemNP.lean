/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DeadlockExposurePacketSwitchingDefs

import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.List.ProdSigma

/-!
# DEADLOCK EXPOSURE IN PACKET SWITCHING NETWORKS belongs to NP

`deadlockExposurePacketSwitching_mem_NP` uses a certificate of binary packet multiplicities.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DeadlockExposurePacketSwitching

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Instance := DeadlockExposurePacketSwitchingInstance
private abbrev PacketCount := (ℕ × ℕ) × ℕ
private abbrev Certificate := List PacketCount

private def wellCheck (i : Instance) : Bool :=
  let es := i.2.1
  let bs := i.2.2.1
  let rs := i.2.2.2.1
  let ws := i.2.2.2.2
  let keys : List (ℕ × ℕ) := ws.map fun e => (e.1, e.2.1)
  decide (es.dedup = es) &&
    (es.all fun e => decide (e.1 < i.1) && decide (e.2 < i.1) && !decide (e.1 = e.2) &&
      !decide ((e.2, e.1) ∈ es)) &&
    decide (bs.length = i.1) && bs.all (fun c => decide (0 < c)) &&
    decide (rs.dedup = rs) &&
    (rs.all fun r => !r.isEmpty && decide (r.dedup = r) && r.all (fun v => decide (v < i.1)) &&
      (r.dropLast.zip r.tail).all fun e => decide (e ∈ es) || decide ((e.2, e.1) ∈ es)) &&
    decide (keys.dedup = keys) &&
    (ws.all fun e => (List.range rs.length).any fun j =>
      decide (source i j = e.1) && decide (dest i j = e.2.1)) &&
    (List.range rs.length).all fun j => ws.any fun e =>
      decide (e.1 = source i j) && decide (e.2.1 = dest i j)

private theorem wellCheck_true (i : Instance) : wellCheck i = true ↔ WellFormed i := by
  simp only [wellCheck, WellFormed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    List.mem_range, List.isEmpty_iff, List.dedup_eq_self, List.isChain_iff_forall₂,
    List.forall₂_iff_zip, List.length_dropLast, List.length_tail, true_and, Prod.forall, and_assoc]

-- Sum the multiplicities directly. Expanding a count into individual packets is only for proofs.
private def countWhere (ps : Certificate) (p : ℕ × ℕ → Bool) : ℕ :=
  ((ps.filter fun pc => p pc.1).map Prod.snd).sum

private def occupied (i : Instance) (ps : Certificate) (v : ℕ) : ℕ :=
  countWhere ps fun q => location i q = v

private def travelling (i : Instance) (ps : Certificate) (u v : ℕ) : ℕ :=
  countWhere ps fun q => source i q.1 = u ∧ dest i q.1 = v

-- Even on malformed inputs, loop over the buffer list's indices, not the binary vertex count.
private def check (a : Instance × Certificate) : Bool :=
  let i := a.1
  let ps := a.2
  let js := List.range i.2.2.2.1.length
  wellCheck i && (ps.all fun pc => decide (0 < pc.2)) &&
    (ps.all fun pc => decide (pc.1.1 < i.2.2.2.1.length) &&
      decide (pc.1.2 < (route i pc.1.1).length)) &&
    ((List.range i.2.2.1.length).all fun v => decide (occupied i ps v ≤ buffers i v)) &&
    (js.all fun j => decide (travelling i ps (source i j) (dest i j) ≤
      window i (source i j) (dest i j))) &&
    (js.all fun j => decide (window i (source i j) (dest i j) ≤
      travelling i ps (source i j) (dest i j)) ||
      decide (buffers i (source i j) ≤ occupied i ps (source i j))) &&
    (ps.all fun pc => !decide (pc.1.2 + 1 = (route i pc.1.1).length)) &&
    ps.all fun pc =>
      let v := (route i pc.1.1).getD (pc.1.2 + 1) 0
      decide (buffers i v ≤ occupied i ps v)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.reverse PolyRaw.zip PolyRaw.tail

private theorem polyCheck : PolyRaw check := by
  unfold check
  simp only [wellCheck, occupied, travelling, countWhere, location, buffers, source, dest,
    route, window, List.dropLast_eq_take, List.getLastD_eq_getLast?, ← List.head?_reverse,
    ← List.head?_filter, ← List.head?_map, ← List.headD_eq_head?_getD]
  fun_prop

private def expand (ps : Certificate) : List (ℕ × ℕ) :=
  ps.flatMap fun q => List.replicate q.2 q.1

private theorem forall_expand {ps : Certificate} (hp : ∀ pc ∈ ps, 0 < pc.2)
    (p : ℕ × ℕ → Prop) : (∀ q ∈ expand ps, p q) ↔ ∀ pc ∈ ps, p pc.1 := by
  simp only [expand, List.mem_flatMap, List.mem_replicate]
  constructor
  · exact fun h pc hc => h _ ⟨pc, hc, (hp pc hc).ne', rfl⟩
  · rintro h _ ⟨pc, hc, _, rfl⟩
    exact h pc hc

private theorem countWhere_eq (ps : Certificate) (p : ℕ × ℕ → Bool) :
    countWhere ps p = (expand ps).countP p := by
  induction ps with
  | nil => rfl
  | cons pc ps ih =>
    cases h : p pc.1 <;> simpa [countWhere, expand, List.countP_replicate, h] using ih

private theorem check_true (i : Instance) (ps : Certificate) :
    check (i, ps) = true ↔
      WellFormed i ∧ (∀ pc ∈ ps, 0 < pc.2) ∧ IsDeadlockState i (expand ps) := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, List.mem_range, wellCheck_true, and_assoc]
  refine and_congr_right fun hw => and_congr_right fun hp => ?_
  simp only [IsDeadlockState, forall_expand hp, occupied, travelling, countWhere_eq, occupancy,
    inTransit, hw.2.1, ne_eq]

private def compress (ps : List (ℕ × ℕ)) : Certificate :=
  ps.dedup.map fun q => (q, ps.count q)

private theorem expand_compress (ps : List (ℕ × ℕ)) : (expand (compress ps)).Perm ps := by
  apply List.perm_iff_count.mpr
  intro q
  rw [List.count_eq_countP, List.count_eq_countP, ← countWhere_eq, countWhere, compress,
    List.filter_map, List.map_map]
  exact List.sum_map_count_dedup_filter_eq_countP (fun v => v == q) ps

private theorem compress_pos (ps : List (ℕ × ℕ)) :
    ∀ pc ∈ compress ps, 0 < pc.2 := by
  intro pc hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact List.count_pos_iff.mpr (List.mem_dedup.mp hq)

private theorem deadlock_perm (i : Instance) {p q : List (ℕ × ℕ)} (h : p.Perm q) :
    IsDeadlockState i p ↔ IsDeadlockState i q := by
  simp only [IsDeadlockState, occupancy, inTransit, h.mem_iff, List.Perm.countP_eq _ h]

private theorem compress_bound {i : Instance} (hw : WellFormed i)
    {ps : List (ℕ × ℕ)} (hd : IsDeadlockState i ps) :
    (bitEncode (compress ps)).length ≤
      (bitEncode i).length ^ 2 * (14 * (bitEncode i).length + 7) := by
  let n := (bitEncode i).length
  have hroute : (bitEncode i.2.2.2.1).length ≤ n := by
    simp only [n, PolyRaw.length_encode_prod]
    omega
  have hcap : (bitEncode i.2.2.1).length ≤ n := by
    simp only [n, PolyRaw.length_encode_prod]
    omega
  have indices (q : ℕ × ℕ) (hq : q ∈ ps) : q.1 < n ∧ q.2 < n ∧ location i q < i.1 := by
    obtain ⟨hr, hk⟩ := hd.1 q hq
    have hm : route i q.1 ∈ i.2.2.2.1 := by
      rw [route, List.getD_eq_getElem _ _ hr]
      exact List.getElem_mem _
    refine ⟨hr.trans_le ((PolyRaw.length_le_encode_list _).trans hroute),
      hk.trans_le ((PolyRaw.length_le_encode_list _).trans
        ((PolyRaw.length_encode_mem_le hm).trans hroute)), ?_⟩
    rw [location, List.getD_eq_getElem _ _ hk]
    exact (hw.2.2.2.2.1 _ hm).2.2.1 _ (List.getElem_mem _)
  have hcard : (compress ps).length ≤ n ^ 2 := by
    have hs : ps.dedup ⊆ List.range n ×ˢ List.range n := by
      intro q hq
      obtain ⟨hr, hk, _⟩ := indices q (List.mem_dedup.mp hq)
      exact List.mem_product.mpr ⟨List.mem_range.mpr hr, List.mem_range.mpr hk⟩
    simpa [compress, List.length_product, pow_two] using
      (List.nodup_dedup ps).length_le_of_subset hs
  refine (PolyRaw.length_encode_list_le _ (7 * n + 3) ?_).trans (Nat.mul_le_mul hcard (by omega))
  intro pc hpc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpc
  obtain ⟨hr, hk, hv⟩ := indices q (List.mem_dedup.mp hq)
  have hcount : ps.count q ≤ occupancy i ps (location i q) := by
    rw [List.count_eq_countP, occupancy]
    exact List.countP_mono_left fun v _ h => by simp [beq_iff_eq.mp h]
  have hb : buffers i (location i q) ∈ i.2.2.1 := by
    rw [buffers, List.getD_eq_getElem _ _ (show location i q < i.2.2.1.length by rwa [hw.2.1])]
    exact List.getElem_mem _
  have hc := (PolyRaw.length_encode_nat_mono (hcount.trans (hd.2.1 _ hv))).trans
    ((PolyRaw.length_encode_mem_le hb).trans hcap)
  have h₁ := Nat.size_le.mpr (hr.trans Nat.lt_two_pow_self)
  have h₂ := Nat.size_le.mpr (hk.trans Nat.lt_two_pow_self)
  simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode] at hc ⊢
  omega

/-- **DEADLOCK EXPOSURE IN PACKET SWITCHING NETWORKS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem deadlockExposurePacketSwitching_mem_NP :
    deadlockExposurePacketSwitchingDec ∈ Cslib.Complexity.NP
    := by
  have cn := polyCanonical_nat
  have ce := polyCanonical_prod cn cn
  have ci : PolyCanonical Instance :=
    polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list ce)
      (polyCanonical_prod (polyCanonical_list cn)
        (polyCanonical_prod (polyCanonical_list (polyCanonical_list cn))
          (polyCanonical_list (polyCanonical_prod cn ce)))))
  have dn := polyDecodable_nat
  have de := polyDecodable_prod dn dn
  have di : PolyDecodable Instance :=
    polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list de)
      (polyDecodable_prod (polyDecodable_list dn)
        (polyDecodable_prod (polyDecodable_list (polyDecodable_list dn))
          (polyDecodable_list (polyDecodable_prod dn de)))))
  refine mem_NP_of_polyRaw ci di (polyCanonical_list (polyCanonical_prod ce cn))
    (polyDecodable_list (polyDecodable_prod de dn))
    (P := fun i => WellFormed i ∧ DeadlockExposurePacketSwitchingFeasible i) ?_ polyCheck ?_
    (Polynomial.X ^ 2 * (14 * Polynomial.X + 7)) ?_
  · intro x
    cases h : bitDecode (α := Instance) x <;> simp [deadlockExposurePacketSwitchingDec, h]
  · intro i ps h
    obtain ⟨hw, _, hd⟩ := (check_true i ps).mp h
    exact ⟨hw, expand ps, hd⟩
  · rintro i ⟨hw, ps, hd⟩
    refine ⟨compress ps, (check_true i _).mpr ⟨hw, compress_pos ps,
      (deadlock_perm i (expand_compress ps)).mpr hd⟩, ?_⟩
    simpa using compress_bound hw hd

end MetaMathlibExt.Complexity.NPComplete.DeadlockExposurePacketSwitching
