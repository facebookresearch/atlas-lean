/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphPartitioningDefs
public import CSLibExt.Computability.Complexity.Defs

import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# GRAPH PARTITIONING belongs to NP

This module proves `graphPartitioning_mem_NP`: the decision problem `graphPartitioningDec` belongs
to `Cslib.Complexity.NP`.

An instance `(n, ws, es, K, J)` lists the vertex weights in `ws` and weighted edges `(u, v, l)` in
`es`, with all numbers encoded in binary. A certificate is a list `cs` of natural numbers, read as
block labels: vertex `v` lies in block `cs.getD v 0`. The verifier `Check` tests that the instance
is well formed, that the block of every vertex has weight at most `K`, and that the edges between
different blocks have total length at most `J`. It is a polynomial-time test on decoded values, so
`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` applies.

For a well-formed feasible instance, `check_complete` gives a certificate that passes `Check` and
has `n` labels, all below `n`: the block of a vertex is named by the least vertex in it. Its
encoding has at most `s (2 s + 1)` bits, where `s` is the length of the canonical encoding of the
instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphPartitioning

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

/-- The test of a certificate `cs` against an instance `i`: the instance is well formed, the block
of every vertex has weight at most `K`, and the edges between different blocks have total length at
most `J`, where vertex `v` has the block label `cs.getD v 0`. -/
private def Check (i : GraphPartitioningInstance) (cs : List ℕ) : Prop :=
  WellFormed i ∧
    (∀ u < i.1, ∑ v ∈ (Finset.range i.1).filter (fun v => cs.getD v 0 = cs.getD u 0),
      i.2.1.getD v 0 ≤ i.2.2.2.1) ∧
    ((i.2.2.1.filter fun e => decide (cs.getD e.1 0 ≠ cs.getD e.2.1 0)).map
      fun e => e.2.2).sum ≤ i.2.2.2.2

/-- A certificate that passes `Check` witnesses feasibility. -/
private theorem check_sound {i : GraphPartitioningInstance} {cs : List ℕ} (h : Check i cs) :
    WellFormed i ∧ GraphPartitioningFeasible i := by
  refine ⟨h.1, fun v => cs.getD v 0, fun b => ?_, h.2.2⟩
  by_cases hb : ∃ u < i.1, cs.getD u 0 = b
  · obtain ⟨u, hu, rfl⟩ := hb
    exact h.2.1 u hu
  · rw [Finset.filter_eq_empty_iff.2 fun v hv hvb => hb ⟨v, Finset.mem_range.1 hv, hvb⟩]
    exact Nat.zero_le _

/-- A well-formed feasible instance on `n` vertices has a certificate that passes `Check` and
consists of `n` labels below `n`. -/
private theorem check_complete {i : GraphPartitioningInstance} (hw : WellFormed i)
    (hf : GraphPartitioningFeasible i) :
    ∃ cs : List ℕ, Check i cs ∧ cs.length = i.1 ∧ ∀ a ∈ cs, a < i.1 := by
  obtain ⟨c, hblk, hcut⟩ := hf
  -- Replace each label `c v` by the first vertex with that label.
  let L := (List.range i.1).map c
  have hmem {v : ℕ} (hv : v < i.1) : c v ∈ L := List.mem_map_of_mem (List.mem_range.2 hv)
  let cs := L.map L.idxOf
  have hget {v : ℕ} (hv : v < i.1) : cs.getD v 0 = L.idxOf (c v) := by
    rw [List.getD_eq_getElem _ _ (by simpa [cs, L] using hv)]
    simp [cs, L]
  have hiff {u v : ℕ} (hu : u < i.1) (hv : v < i.1) :
      cs.getD u 0 = cs.getD v 0 ↔ c u = c v := by
    rw [hget hu, hget hv, List.idxOf_inj (hmem hu)]
  refine ⟨cs, ⟨hw, fun u hu => ?_, ?_⟩, by simp [cs, L], fun a ha => ?_⟩
  · rw [Finset.filter_congr fun v hv => hiff (Finset.mem_range.1 hv) hu]
    exact hblk (c u)
  · rw [List.filter_congr fun e he => decide_eq_decide.2
      (not_congr (hiff (hw.2.2.2.1 e he).1 (hw.2.2.2.1 e he).2.1))]
    exact hcut
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    simpa [L] using List.idxOf_lt_length_iff.2 hb

open Classical in
/-- The test `Check` is a raw polynomial-time map on pairs of an instance and a certificate. -/
private theorem polyRaw_check :
    PolyRaw fun z : GraphPartitioningInstance × List ℕ => decide (Check z.1 z.2) := by
  have h : PolyRaw fun z : GraphPartitioningInstance × List ℕ =>
      decide (z.1.2.1.length = z.1.1) && z.1.2.1.all (fun w => decide (0 < w)) &&
      decide ((z.1.2.2.1.map fun e => (e.1, e.2.1)).dedup =
        z.1.2.2.1.map fun e => (e.1, e.2.1)) &&
      z.1.2.2.1.all (fun e => decide (e.1 < z.1.1) && decide (e.2.1 < z.1.1) &&
        !decide (e.1 = e.2.1) && decide (0 < e.2.2) &&
        !decide ((e.2.1, e.1) ∈ z.1.2.2.1.map fun e => (e.1, e.2.1))) &&
      decide (0 < z.1.2.2.2.1) && decide (0 < z.1.2.2.2.2) &&
      (List.range z.1.2.1.length).all (fun u => decide
        (((List.range z.1.2.1.length).map fun v =>
          if z.2.getD v 0 = z.2.getD u 0 then z.1.2.1.getD v 0 else 0).sum ≤ z.1.2.2.2.1)) &&
      decide (((z.1.2.2.1.filter fun e => !decide (z.2.getD e.1 0 = z.2.getD e.2.1 0)).map
        fun e => e.2.2).sum ≤ z.1.2.2.2.2) := by
    fun_prop
  refine h.congr fun ⟨⟨n, ws, es, K, J⟩, cs⟩ => ?_
  have hsum (u : ℕ) : ∑ v ∈ (Finset.range n).filter (fun v => cs.getD v 0 = cs.getD u 0),
      ws.getD v 0 = ((List.range n).map fun v =>
        if cs.getD v 0 = cs.getD u 0 then ws.getD v 0 else 0).sum := by
    rw [Finset.sum_filter]
    rfl
  rw [Bool.eq_iff_iff]
  by_cases hn : ws.length = n
  · subst hn
    simp only [Check, WellFormed, hsum, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.dedup_eq_self, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_range, decide_not,
      ne_eq, and_assoc]
  · simp [Check, WellFormed, hn]

/-- **GRAPH PARTITIONING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem graphPartitioning_mem_NP :
    graphPartitioningDec ∈ Cslib.Complexity.NP := by
  have hc : PolyCanonical ℕ := polyCanonical_nat
  have hd : PolyDecodable ℕ := polyDecodable_nat
  classical
  refine mem_NP_of_polyRaw
    (polyCanonical_prod hc (polyCanonical_prod (polyCanonical_list hc) (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod hc (polyCanonical_prod hc hc)))
      (polyCanonical_prod hc hc))))
    (polyDecodable_prod hd (polyDecodable_prod (polyDecodable_list hd) (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod hd (polyDecodable_prod hd hd)))
      (polyDecodable_prod hd hd))))
    (polyCanonical_list hc) (polyDecodable_list hd)
    (P := fun i => WellFormed i ∧ GraphPartitioningFeasible i) (fun x => ?_) polyRaw_check
    (fun i cs h => check_sound (of_decide_eq_true h))
    (Polynomial.X * (2 * Polynomial.X + 1)) fun i ⟨hw, hf⟩ => ?_
  · unfold graphPartitioningDec
    cases bitDecode (α := GraphPartitioningInstance) x <;> simp
  · obtain ⟨cs, hcs, hlen, hlt⟩ := check_complete hw hf
    refine ⟨cs, decide_eq_true hcs, (bounded_nat_list_encode_length_le cs i.1 hlen.le hlt).trans ?_⟩
    have hn : i.1 ≤ (bitEncode i).length := by
      have h := PolyRaw.length_le_encode_list i.2.1
      rw [hw.1] at h
      obtain ⟨n, ws, r⟩ := i
      simp only [PolyRaw.encode_prod, List.length_append, length_delimit] at h ⊢
      omega
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat,
      Polynomial.eval_one]
    gcongr

end MetaMathlibExt.Complexity.NPComplete.GraphPartitioning
