/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespanDefs

import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.OfFn

/-!
# FLOW SHOP F|p_ij=1;prec|Cmax belongs to NP

This module proves `unitFlowShopPrecedenceMakespan_mem_NP`.

A certificate for an instance `(m, P, A, K)` with `n` jobs, given by a bit string `x`, is a pair
`(D, C)`. The list `C` has one row of start times `σ 0 j, …, σ (m - 1) j` per job `j`, and `D`
lists the numbers `0, …, |x|`, so that the verifier can range over the jobs and, when `n > 0`,
over the machines. The length of the encoded pair is bounded by a polynomial in `|x|`.

The check `Accept` tests that `m > 0`, that every job has `m` unit operations, that every arc names
two jobs, and that the start times form a schedule within the bound `K`: they are below `K`, each
job runs through the machines in order, no machine starts two jobs at once, and every arc is
obeyed. Because a valid flow-shop schedule on `m > 0` machines forces `σ 0 i < σ 0 j` along every
arc `(i, j) ∈ A`, acyclicity of the precedence relation follows automatically from schedule
existence. `Accept` is polynomial-time by the rules of
`Cslib.Complexity.PolynomialEncoding.Decoded`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan

open MetaMathlibExt.BitstringEncoding Computability
open Cslib.Complexity.FramedCNF Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.Decoded Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- If `0 < m` and `σ` is a schedule of `n` jobs on `m` machines obeying the arcs `A`, then no job
precedes itself through a chain of arcs. -/
private theorem prec_acyclic_of_schedule {m n : ℕ} {A : List (ℕ × ℕ)}
    {σ : Fin m → Fin n → ℕ} (hm : 0 < m) (hσ : IsSchedule m n A σ) (j : Fin n) :
    ¬ Relation.TransGen (Prec A) j j := fun hj => by
  have h := Relation.TransGen.lift (p := (· < ·)) (σ ⟨0, hm⟩)
    (fun x y h => hσ.2.2 x y h ⟨0, hm⟩ ⟨0, hm⟩) _ _ hj
  rw [Relation.transGen_eq_self] at h
  exact lt_irrefl _ h

/-- A certificate `(D, C)`: a list `D` of numbers to range over, and the rows `C` of start times,
one row per job. -/
private abbrev Cert := List ℕ × List (List ℕ)

/-- The start time that the rows `C` give to job `j` on machine `k`, or `0` if there is none. -/
private def start (C : List (List ℕ)) (k j : ℕ) : ℕ := (C.getD j []).getD k 0

/-- The check of a certificate `(D, C)` for an instance `(m, P, A, K)`. It tests well-formedness
except for acyclicity, and that the start times in `C` form a schedule within the bound `K`; it
also requires `D` to contain the numbers through `P.length`, and those through `m` if there is a
job. -/
private def Accept (i : UnitFlowShopPrecedenceMakespanInstance) (c : Cert) : Prop :=
  0 < i.1 ∧ (∀ job ∈ i.2.1, job.length = i.1 ∧ ∀ p ∈ job, p = 1) ∧
  (∀ a ∈ i.2.2.1, a.1 < i.2.1.length ∧ a.2 < i.2.1.length) ∧
  Every c.1 i.2.1.length fun j => Every c.1 i.1 fun k =>
    start c.2 k j < i.2.2.2 ∧ (k + 1 < i.1 → start c.2 k j < start c.2 (k + 1) j) ∧
    (Every c.1 i.2.1.length fun j' => start c.2 k j = start c.2 k j' → j = j') ∧
    Every c.1 i.1 fun k' => ∀ a ∈ i.2.2.1, a.1 = j → start c.2 k j < start c.2 k' a.2

/-- An instance with an accepted certificate is well formed and has a schedule within its bound. -/
private theorem accept_sound {i : UnitFlowShopPrecedenceMakespanInstance} {c : Cert}
    (h : Accept i c) : WellFormed i ∧ UnitFlowShopPrecedenceMakespanFeasible i := by
  obtain ⟨hm, hu, ha, -, h⟩ := h
  have hs : IsSchedule i.1 i.2.1.length i.2.2.1 fun k j => start c.2 k j :=
    ⟨fun k j j' e => Fin.ext (((h j j.isLt).2 k k.isLt).2.2.1.2 j' j'.isLt e),
      fun k hk j => ((h j j.isLt).2 k k.isLt).2.1 hk,
      fun j j' e k k' => ((h j j.isLt).2 k k.isLt).2.2.2.2 k' k'.isLt _ e rfl⟩
  exact ⟨⟨hm, hu, ha, prec_acyclic_of_schedule hm hs⟩, _, hs,
    fun k j => ((h j j.isLt).2 k k.isLt).1⟩

/-- `Accept` has a polynomial-time test, correct on every encoding of an instance and a certificate
that decodes. -/
private theorem test_accept : Test fun z : UnitFlowShopPrecedenceMakespanInstance × Cert =>
    Accept z.1 z.2 := by
  have hs {Γ : Type} [BitstringEncoding Γ] {C : Γ → List (List ℕ)} {k j : Γ → ℕ}
      (hC : Readable C) (hk : Readable k) (hj : Readable j) :
      Readable fun x => start (C x) (k x) (j x) := (hC.get hj []).get hk 0
  have hi := Readable.input (Γ := UnitFlowShopPrecedenceMakespanInstance × Cert) |>.fst
  have hD := Readable.input (Γ := UnitFlowShopPrecedenceMakespanInstance × Cert) |>.snd.fst
  have hC := Readable.input (Γ := UnitFlowShopPrecedenceMakespanInstance × Cert) |>.snd.snd
  have hn := hi.snd.fst.len
  have hA := hi.snd.snd.fst
  refine (Test.lt (.const 0) hi.fst).and ((Test.all hi.snd.fst
    ((Test.eq Readable.input.snd.len hi.fst.lift).and (Test.all Readable.input.snd
      (Test.eq Readable.input.snd (.const 1))))).and ((Test.all hA
        ((Test.lt Readable.input.snd.fst hn.lift).and
          (Test.lt Readable.input.snd.snd hn.lift))).and
            (Test.every hD hn (Test.every hD.lift hi.fst.lift ?_))))
  have hj := Readable.input (Γ := ((UnitFlowShopPrecedenceMakespanInstance × Cert) × ℕ) × ℕ)
    |>.fst.snd
  have hk := Readable.input (Γ := ((UnitFlowShopPrecedenceMakespanInstance × Cert) × ℕ) × ℕ)
    |>.snd
  have ht := hs hC.lift.lift hk hj
  exact (Test.lt ht hi.snd.snd.snd.lift.lift).and
    (((Test.lt (hk.add (.const 1)) hi.fst.lift.lift).imp
      (Test.lt ht (hs hC.lift.lift (hk.add (.const 1)) hj))).and
    ((Test.every hD.lift.lift hn.lift.lift ((Test.eq ht.lift
      (hs hC.lift.lift.lift hk.lift Readable.input.snd)).imp
        (Test.eq hj.lift Readable.input.snd))).and
    (Test.every hD.lift.lift hi.fst.lift.lift (Test.all hA.lift.lift.lift
      ((Test.eq Readable.input.snd.fst hj.lift.lift).imp (Test.lt ht.lift.lift
        (hs hC.lift.lift.lift.lift Readable.input.fst.snd Readable.input.snd.snd)))))))

/-- If `x` decodes to a well-formed instance with a schedule within its bound, then the instance has
an accepted certificate whose encoding is polynomially bounded in the length of `x`. -/
private theorem complete {x : List Bool} {i : UnitFlowShopPrecedenceMakespanInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : UnitFlowShopPrecedenceMakespanFeasible i) :
    ∃ c, Accept i c ∧ (bitEncode c).length ≤ pairSize (listSize (x.length + 1) x.length)
      (listSize x.length (listSize x.length (x.length + 1))) := by
  obtain ⟨m, P, A, K⟩ := i
  obtain ⟨hm, hu, ha, -⟩ := hw
  obtain ⟨σ, ⟨hinj, hchain, hprec⟩, hK⟩ := hf
  dsimp only at hm hu ha σ hinj hchain hprec hK
  have hP : P.length ≤ x.length := decoded_middle_list_length_le hx
  have hKx : K.size ≤ x.length + 1 := by
    obtain ⟨_, r, rfl, -, h⟩ := decoded_pair_parts hx
    obtain ⟨_, r, rfl, -, h⟩ := decoded_pair_parts h
    obtain ⟨_, r, rfl, -, h⟩ := decoded_pair_parts h
    have hs := length_normalizeNat_le r
    rw [normalizeNat_eq_encode_decode, show decodeNat r = K from Option.some.inj h,
      BinaryNatEncoding.length_encodeNat] at hs
    simp only [List.length_append]
    omega
  have hmx : P ≠ [] → m ≤ x.length := by
    intro hP
    obtain ⟨job, hj⟩ := List.exists_mem_of_ne_nil P hP
    obtain ⟨_, r, rfl, -, h⟩ := decoded_pair_parts hx
    obtain ⟨p, r, rfl, h, -⟩ := decoded_pair_parts h
    have h := (List.le_sum_of_mem (List.mem_map_of_mem hj)).trans
      (sum_le_of_decode List.length (fun _ _ => decoded_list_length_le) h)
    rw [(hu job hj).1] at h
    simp only [List.length_append, length_delimit]
    omega
  let C := List.ofFn fun j : Fin P.length => List.ofFn fun k : Fin m => σ k j
  have hC {k j : ℕ} (hk : k < m) (hj : j < P.length) : start C k j = σ ⟨k, hk⟩ ⟨j, hj⟩ := by
    simp [start, C, hk, hj]
  have hD {n : ℕ} (hn : n ≤ x.length) {Q : ℕ → Prop} (h : ∀ k < n, Q k) :
      Every (List.range (x.length + 1)) n Q := ⟨fun k hk => List.mem_range.mpr (by omega), h⟩
  refine ⟨(List.range (x.length + 1), C), ⟨hm, hu, ha, hD hP fun j hj => ?_⟩, ?_⟩
  · have hmx := hmx (List.ne_nil_of_length_pos (by omega))
    refine hD hmx fun k hk => ?_
    dsimp only
    rw [hC hk hj]
    refine ⟨hK _ _, fun h => ?_, hD hP fun j' hj' e => ?_, hD hmx fun k' hk' a h e => ?_⟩
    · rw [hC h hj]; exact hchain ⟨k, hk⟩ h ⟨j, hj⟩
    · rw [hC hk hj'] at e; exact congrArg Fin.val (hinj _ e)
    · subst e
      rw [hC hk' (ha a h).2]; exact hprec ⟨a.1, hj⟩ ⟨a.2, (ha a h).2⟩ h _ _
  · refine pair_bound (list_bound (by simp) fun n hn => ?_) (list_bound (by simpa [C]) ?_)
    · rw [BinaryNatEncoding.length_bitEncode]
      exact (Cslib.Complexity.PolyTimeKit.size_le_self n).trans
        (Nat.le_of_lt_succ (List.mem_range.mp hn))
    · intro row hr
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      refine list_bound (by simpa using hmx (List.ne_nil_of_length_pos j.pos)) fun t ht => ?_
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ht
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le_size (Nat.le_of_succ_le (hK k j))).trans hKx

/-- **FLOW SHOP F|p_ij=1;prec|Cmax belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem unitFlowShopPrecedenceMakespan_mem_NP :
    unitFlowShopPrecedenceMakespanDec ∈ Cslib.Complexity.NP := by
  obtain ⟨V, hV, hv⟩ := test_accept.verifier
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)) (polyDecodable_prod
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
        polyDecodable_nat)))
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
  refine ⟨pairSize (listSize (Polynomial.X + 1) Polynomial.X)
    (listSize Polynomial.X (listSize Polynomial.X (Polynomial.X + 1))), V, hV, fun x => ?_⟩
  constructor
  · intro hy
    cases hx : bitDecode (α := UnitFlowShopPrecedenceMakespanInstance) x with
    | none => simp [unitFlowShopPrecedenceMakespanDec, hx] at hy
    | some i =>
      simp only [unitFlowShopPrecedenceMakespanDec, hx, decide_eq_true_eq] at hy
      obtain ⟨c, hc, hl⟩ := complete hx hy.1 hy.2
      exact ⟨bitEncode c, by simpa [pairSize, listSize] using hl,
        (hv _ _).mpr ⟨i, c, hx, bitDecode_bitEncode _, hc⟩⟩
  · rintro ⟨w, -, hw⟩
    obtain ⟨i, c, hx, -, hc⟩ := (hv x w).mp hw
    simpa [unitFlowShopPrecedenceMakespanDec, hx] using accept_sound hc

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan
