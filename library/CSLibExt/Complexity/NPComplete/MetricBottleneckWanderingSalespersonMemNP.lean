/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MetricBottleneckWanderingSalespersonDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.KFacilityLocationMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolyTimeKit.NatArith
import Mathlib.Data.List.Perm.Subperm

/-!
# METRIC BOTTLENECK WANDERING SALESPERSON belongs to NP

The path doubles as the list of indices for all the checks. Its length must be `m`, it must
contain `m - 1`, and every positive entry must have a predecessor in the list. This forces the
path to be a permutation without ever looping up to a binary number supplied by the input.

A second list supplies sums of pairs of distances. For each triangle the verifier looks for a
sum in this list, checks the addition and compares the sum with the direct distance. One sum
per ordered triple suffices. The decoded tests handle noncanonical encodings as well.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MetricBottleneckWanderingSalesperson

open MetaMathlibExt BitstringEncoding
open BottleneckTravelingSalesman (dist)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open DecodedInputTests

private abbrev Instance := MetricBottleneckWanderingSalespersonInstance
private abbrev Certificate := List ℕ × List ℕ

/-- All quantifiers in the check range over lists in the instance or the certificate. -/
private def check (i : Instance) (w : Certificate) : Prop :=
  let m := i.1.1
  let d := dist i.1.2.1
  let p := w.1
  p.length = m ∧
  (∃ j ∈ p, j + 1 = m ∧ p.getD j 0 = i.2.2) ∧
  (∀ j ∈ p, 0 < j → ∃ k ∈ p, k + 1 = j) ∧
  p.getD 0 0 = i.2.1 ∧
  (∀ j ∈ p, ∀ k ∈ p, j + 1 = k → d (p.getD j 0) (p.getD k 0) ≤ i.1.2.2) ∧
  i.1.2.1.length = m ∧ (∀ row ∈ i.1.2.1, row.length = m) ∧
  (∀ a ∈ p, ∀ b ∈ p, d a b = d b a) ∧ (∀ a ∈ p, d a a = 0) ∧
  (∀ a ∈ p, ∀ b ∈ p, ¬ a = b → 0 < d a b) ∧ 0 < i.1.2.2 ∧
  (∀ a ∈ p, ∀ b ∈ p, ∀ c ∈ p, ∃ t ∈ w.2, d a b + d b c = t ∧ d a c ≤ t) ∧
  i.2.1 < m ∧ i.2.2 < m

private theorem sound {i : Instance} {w : Certificate} (h : check i w) :
    WellFormed i ∧ MetricBottleneckWanderingSalespersonFeasible i := by
  obtain ⟨hlen, ⟨last, hl, hm, hf⟩, hprev, hs, hstep, hrows, hrow, hsym, hdiag, hpos,
    hK, htri, hstart, hend⟩ := h
  have mem (a : ℕ) (ha : a < i.1.1) : a ∈ w.1 := by
    have hle : a ≤ last := by omega
    refine Nat.decreasingInduction (motive := fun j _ => j ∈ w.1) ?_ hl hle
    intro k _ ih
    obtain ⟨b, hb, he⟩ := hprev _ ih (by omega)
    exact Nat.succ.inj he ▸ hb
  refine ⟨⟨⟨by omega, hrows, hrow, fun a ha b hb => hsym a (mem a ha) b (mem b hb),
    fun a ha => hdiag a (mem a ha), fun a ha b hb => hpos a (mem a ha) b (mem b hb), hK⟩,
    ?_, hstart, hend⟩, w.1, ?_, ?_, ?_, fun j hj => hstep j (mem j (by omega)) _ (mem _ hj) rfl⟩
  · intro a ha b hb c hc
    obtain ⟨t, -, ht, hle⟩ := htri a (mem a ha) b (mem b hb) c (mem c hc)
    exact ht.symm ▸ hle
  · have sub := List.subperm_of_subset List.nodup_range fun a ha => mem a (List.mem_range.mp ha)
    exact (sub.perm_of_length_le (by simp [hlen])).symm
  · have h0 : 0 < w.1.length := by omega
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0, ← List.getD_eq_getElem _ 0 h0, hs]
  · have hlt : last < w.1.length := by omega
    rw [List.getLast?_eq_getElem?, show w.1.length - 1 = last by omega,
      List.getElem?_eq_getElem hlt, ← List.getD_eq_getElem _ 0 hlt, hf]

private def sums (d : List (List ℕ)) (p : List ℕ) : List ℕ :=
  p.flatMap fun a => p.flatMap fun b => p.map fun c => dist d a b + dist d b c

private theorem complete {i : Instance} (hw : WellFormed i)
    (hf : MetricBottleneckWanderingSalespersonFeasible i) :
    ∃ p : List ℕ, p.Perm (List.range i.1.1) ∧ check i (p, sums i.1.2.1 p) := by
  obtain ⟨⟨hm, hrows, hrow, hsym, hdiag, hpos, hK⟩, htri, hstart, hend⟩ := hw
  obtain ⟨p, hp, hs, hf, hstep⟩ := hf
  have mem (a : ℕ) : a ∈ p ↔ a < i.1.1 := hp.mem_iff.trans List.mem_range
  have hlen : p.length = i.1.1 := hp.length_eq.trans List.length_range
  have h0 : 0 < p.length := by omega
  have hl : p.length - 1 < p.length := by omega
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0, Option.some.injEq] at hs
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hl, Option.some.injEq] at hf
  refine ⟨p, hp, hlen, ⟨p.length - 1, (mem _).2 (by omega), by omega, ?_⟩, ?_, ?_, ?_,
    hrows, hrow, fun a ha b hb => hsym a ((mem a).1 ha) b ((mem b).1 hb),
    fun a ha => hdiag a ((mem a).1 ha), fun a ha b hb => hpos a ((mem a).1 ha) b ((mem b).1 hb),
    hK, ?_, hstart, hend⟩
  · exact (List.getD_eq_getElem _ _ hl).trans hf
  · intro j hj hj0
    exact ⟨j - 1, (mem _).2 (lt_of_le_of_lt (Nat.sub_le _ _) ((mem j).1 hj)), by omega⟩
  · exact (List.getD_eq_getElem _ _ h0).trans hs
  · rintro j _ _ hk rfl
    exact hstep j ((mem _).1 hk)
  · intro a ha b hb c hc
    exact ⟨_, List.mem_flatMap.2 ⟨a, ha, List.mem_flatMap.2 ⟨b, hb, List.mem_map.2 ⟨c, hc, rfl⟩⟩⟩,
      rfl, htri a ((mem _).1 ha) b ((mem _).1 hb) c ((mem _).1 hc)⟩

/-! ### Polynomial-time checks on decoded data -/

-- The decoded reads in `DecodedTests` also provide addition and lookup with a default.
private theorem tests_check : Checks (fun q : Instance × Certificate => check q.1 q.2) := by
  unfold check BottleneckTravelingSalesman.dist
  repeat' first
    | apply Checks.and
    | apply Checks.all
    | apply Checks.any
    | apply Checks.not
    | apply Checks.imp
    | apply Checks.lengthEq
    | apply Checks.eq
    | apply Checks.lt
    | apply Decoded.Reads.le
    | exact Reads.self
    | exact Reads.const _
    | apply Reads.fst
    | apply Reads.snd
    | apply Decoded.Reads.add
    | apply Decoded.Reads.getD

/-! ### Certificate size -/

open Polynomial in
private noncomputable def budget : Polynomial ℕ :=
  C 2 * (X * (C 2 * X + 1)) + 1 + X ^ 3 * (C 2 * (X + C 2) + 1)

private theorem short {x : List Bool} {i : Instance} (hx : bitDecode x = some i)
    (hw : WellFormed i) {p : List ℕ} (hp : p.Perm (List.range i.1.1)) :
    (bitEncode (p, sums i.1.2.1 p)).length ≤ budget.eval x.length := by
  have hr := (decode_pair_fields (decode_pair_fields (decode_pair_fields hx).1).2).1
  have hlen := length_frames x
  have hmid := length_frames (firstFrame x)
  have hframe := length_frames (afterFrame (firstFrame x))
  have hm : i.1.1 ≤ x.length := by
    rw [← hw.1.2.1]
    exact (decoded_list_length_le hr).trans (by omega)
  have hpLen : p.length = i.1.1 := hp.length_eq.trans List.length_range
  have hpath := bounded_nat_list_encode_length_le p x.length (hpLen.le.trans hm)
    fun a ha => lt_of_lt_of_le (List.mem_range.mp (hp.mem_iff.mp ha)) hm
  have hdist (u v : ℕ) (hu : u ∈ p) (hv : v ∈ p) : (dist i.1.2.1 u v).size ≤ x.length + 1 := by
    have hu' : u < i.1.2.1.length := by
      rw [hw.1.2.1]
      exact List.mem_range.mp (hp.mem_iff.mp hu)
    have hrow := List.getElem_mem hu'
    have hv' : v < i.1.2.1[u].length := by
      rw [hw.1.2.2.1 _ hrow]
      exact List.mem_range.mp (hp.mem_iff.mp hv)
    rw [dist, List.getD_eq_getElem _ _ hu', List.getD_eq_getElem _ _ hv']
    exact (KFacilityLocation.size_entry_le hr hrow (List.getElem_mem hv')).trans (by omega)
  have hsum := list_nat_encode_length_le (sums i.1.2.1 p) (x.length + 2) (by
    intro t ht
    simp only [sums, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := ht
    exact (Cslib.Complexity.PolyTimeKit.size_add_le _ _).trans
      (Nat.succ_le_succ (max_le (hdist a b ha hb) (hdist b c hb hc))))
  have hs : (sums i.1.2.1 p).length = i.1.1 ^ 3 := by
    simp [sums, List.length_flatMap, List.map_const', hpLen, pow_succ, Nat.mul_assoc]
  rw [hs] at hsum
  have hbound := hsum.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm 3))
  simp only [Cslib.Complexity.PolyTimeKit.length_bitEncode_prod, budget, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_pow]
  omega

/-- **METRIC BOTTLENECK WANDERING SALESPERSON belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem metricBottleneckWanderingSalesperson_mem_NP :
    metricBottleneckWanderingSalespersonDec ∈ Cslib.Complexity.NP := by
  classical
  have hlist := polyDecodable_list polyDecodable_nat
  have hpair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi : PolyDecodable Instance := polyDecodable_prod (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list hlist) polyDecodable_nat)) hpair
  refine mem_NP_of_checks
    (good := fun i => WellFormed i ∧ MetricBottleneckWanderingSalespersonFeasible i)
    hi (polyDecodable_prod hlist hlist) budget (fun x => ?_) tests_check (fun _ _ => sound) ?_
  · cases hx : bitDecode (α := Instance) x <;> simp [metricBottleneckWanderingSalespersonDec, hx]
  · rintro x i hx ⟨hw, hf⟩
    obtain ⟨p, hp, h⟩ := complete hw hf
    exact ⟨_, h, short hx hw hp⟩

end MetaMathlibExt.Complexity.NPComplete.MetricBottleneckWanderingSalesperson
