/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RobotFlowShopConstantTransportDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.FlowShopScheduling.Membership
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# F2;R1|t_j=T|C_max belongs to NP

This module proves `robotFlowShopConstantTransport_mem_NP`: the decision problem `F2;R1|tⱼ=T|C_max`,
a two-machine flow shop whose jobs one robot carries from the first machine to the second in the
same time `T`, belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopConstantTransport

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open FlowShopScheduling (FlowShopSchedulingInstance len)
open FlowShopScheduling.Verification (check check_iff outerD outerD_iff localD_iff pairD_iff)

private abbrev Inst := RobotFlowShopConstantTransportInstance

-- A certificate: the three-machine flow shop `M₁`, robot, `M₂` of the instance, and the start
-- times `[σ(M₁, j), σ(robot, j), σ(M₂, j)]` of every job `j`.
private abbrev Cert := FlowShopSchedulingInstance × List (List ℕ)

/-! ### The check on decoded instances -/

-- For a positive bound the certificate must carry the flow shop of the instance and pass
-- FLOW-SHOP SCHEDULING's check; for the bound `0` only jobs without work and transport fit.
private def accepts (i : Inst) (c : Cert) : Bool :=
  if i.2.2 = 0 then i.1.all fun q => decide (q.1 + i.2.1 + q.2 = 0)
  else decide (c.1 = toFlowShop i) && outerD 3 i.2.2 c.1.2.1 c.2

private theorem accepts_sound {i : Inst} {c : Cert} (h : accepts i c = true) :
    RobotFlowShopConstantTransportFeasible i := by
  obtain ⟨jobs, T, K⟩ := i
  obtain ⟨F, S⟩ := c
  unfold accepts at h
  split_ifs at h with hK
  · -- Every task has length `0`, so everything starts at time `0`.
    have hz (p : Fin 3) (j : Fin (toFlowShop (jobs, T, K)).2.1.length) :
        len (toFlowShop (jobs, T, K)) p j = 0 := by
      have hj : j.1 < jobs.length := by simpa [toFlowShop] using j.2
      have := List.all_eq_true.mp h _ (List.getElem_mem hj)
      simp only [decide_eq_true_eq] at this
      fin_cases p <;> simp [len, toFlowShop, hj] <;> omega
    refine ⟨fun _ _ => 0, fun p j => ?_, fun p j k _ => ?_, fun p _ j => ?_⟩ <;>
      simp [hz p j]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, ho⟩ := h
    obtain ⟨-, hloc, hpair⟩ := (outerD_iff 3 K _ S).mp ho
    -- Row `j` of `S` holds the three start times of job `j`.
    have hrow (j : Fin (toFlowShop (jobs, T, K)).2.1.length) :=
      (localD_iff K none _ _ 3).mp (hloc j j.2)
    refine ⟨fun p j => (S.getD j []).getD p 0, fun p j => (hrow j).2.2.1 p p.2,
      fun p j k hjk => ?_, fun p hp j => (hrow j).2.2.2.1 p hp⟩
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hlt
    · exact ((pairD_iff _ _ _ _).mp (hpair j k hlt k.2)).2.2.2 p (by rw [(hrow j).1]; exact p.2)
    · exact (((pairD_iff _ _ _ _).mp (hpair k j hlt j.2)).2.2.2 p
        (by rw [(hrow k).1]; exact p.2)).symm

private theorem accepts_complete {x : List Bool} {i : Inst} (hx : bitDecode x = some i)
    (hf : RobotFlowShopConstantTransportFeasible i) :
    ∃ c : Cert, accepts i c = true ∧ (bitEncode c).length ≤ 100 * (x.length + 1) ^ 2 := by
  obtain ⟨jobs, T, K⟩ := i
  dsimp only [RobotFlowShopConstantTransportFeasible, FlowShopScheduling.FlowShopSchedulingFeasible,
    toFlowShop] at hf
  set L := List.map (fun q => [q.1, T, q.2]) jobs with hLdef
  obtain ⟨σ, hdone, hsep, hprec⟩ := hf
  have hLlen (j : ℕ) (hj : j < L.length) : (L.getD j []).length = 3 := by
    have hj' : j < jobs.length := by simpa [hLdef] using hj
    simp [hLdef, hj']
  by_cases hK : K = 0
  · refine ⟨((0, [], 0), []), ?_, le_trans
      (show (bitEncode (((0, [], 0), []) : Cert)).length ≤ 100 by decide)
      (Nat.le_mul_of_pos_right 100 (by positivity))⟩
    simp only [accepts, hK, ↓reduceIte, List.all_eq_true, decide_eq_true_eq]
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    have hj' : j < L.length := by simpa [hLdef] using hj
    have h₀ := hdone 0 ⟨j, hj'⟩
    have h₁ := hdone 1 ⟨j, hj'⟩
    have h₂ := hdone 2 ⟨j, hj'⟩
    simp [len, hLdef, hj, hK] at h₀ h₁ h₂
    omega
  set S : List (List ℕ) := List.ofFn fun j : Fin L.length => List.ofFn fun p : Fin 3 => σ p j
    with hSdef
  have hSlen (j : ℕ) (hj : j < L.length) : (S.getD j []).length = 3 := by simp [hSdef, hj]
  have hSat (j : ℕ) (hj : j < L.length) (p : ℕ) (hp : p < 3) :
      (S.getD j []).getD p 0 = σ ⟨p, hp⟩ ⟨j, hj⟩ := by
    interval_cases p <;> simp [hSdef, hj]
  refine ⟨(toFlowShop (jobs, T, K), S), ?_, ?_⟩
  · simp only [accepts, hK, ↓reduceIte, decide_true, Bool.true_and]
    refine (outerD_iff 3 K L S).mpr ⟨by simp [hSdef], fun j hj => ?_, fun j k hjk hk => ?_⟩
    · refine (localD_iff K none _ _ 3).mpr ⟨hLlen j hj, hSlen j hj, fun p hp => ?_,
        fun p hp => ?_, fun v hv => by cases hv⟩
      · rw [hSat j hj p hp]
        exact hdone ⟨p, hp⟩ ⟨j, hj⟩
      · rw [hSat j hj p (by omega), hSat j hj (p + 1) hp]
        exact hprec ⟨p, by omega⟩ hp ⟨j, hj⟩
    · have hj : j < L.length := by omega
      refine (pairD_iff _ _ _ _).mpr ⟨by rw [hSlen j hj, hLlen j hj],
        by rw [hLlen k hk, hLlen j hj], by rw [hSlen k hk, hLlen j hj], fun p hp => ?_⟩
      rw [hLlen j hj] at hp
      rw [hSat j hj p hp, hSat k hk p hp]
      exact hsep ⟨p, hp⟩ ⟨j, hj⟩ ⟨k, hk⟩ (fun e => by simp at e; omega)
  · -- Every number of the certificate is at most `K`, and there are at most `|x|` jobs.
    have hn : L.length ≤ x.length := by
      simpa [hLdef] using Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le hx
    have hs : K.size ≤ x.length + 1 := by
      have e : decodeNat (afterFrame (afterFrame x)) = K :=
        Option.some.inj (decode_pair_fields (decode_pair_fields hx).2).2
      have h := MinimumEquivalentDigraph.size_decodeNat_le (afterFrame (afterFrame x))
      rw [e] at h
      have e₁ := length_afterFrame_le (afterFrame x)
      have e₂ := length_afterFrame_le x
      omega
    have hrows (rows : List (List ℕ)) (h : ∀ r ∈ rows, r.length = 3 ∧ ∀ a ∈ r, a ≤ K) :
        (bitEncode rows).length ≤ rows.length * (12 * K.size + 7) := by
      have h' := MinimumEquivalentDigraph.length_encode_list_le rows (3 * (2 * K.size + 1))
        fun r hr => by
          have := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le r K.size
            fun a ha => Nat.size_le_size ((h r hr).2 a ha)
          rwa [(h r hr).1] at this
      rwa [show 2 * (3 * (2 * K.size + 1)) + 1 = 12 * K.size + 7 by omega] at h'
    have hL : (bitEncode L).length ≤ L.length * (12 * K.size + 7) := hrows L fun r hr => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
      have hrow : L[j] = L.getD j [] := (List.getD_eq_getElem _ _ hj).symm
      refine ⟨by rw [hrow, hLlen j hj], fun a ha => ?_⟩
      rw [hrow] at ha
      obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp ha
      rw [hLlen j hj] at hp
      have := hdone ⟨p, hp⟩ ⟨j, hj⟩
      simp only [len] at this
      rw [List.getD_eq_getElem _ _ (by rw [hLlen j hj]; exact hp)] at this
      omega
    have hS : (bitEncode S).length ≤ S.length * (12 * K.size + 7) := hrows S fun r hr => by
      simp only [hSdef, List.mem_ofFn] at hr
      obtain ⟨j, rfl⟩ := hr
      refine ⟨by simp, fun a ha => ?_⟩
      simp only [List.mem_ofFn] at ha
      obtain ⟨p, rfl⟩ := ha
      have := hdone p j
      omega
    have hSL : S.length = L.length := by simp [hSdef]
    have h3 : (bitEncode (3 : ℕ)).length = 2 := by decide
    change (delimit (delimit (bitEncode (3 : ℕ)) ++ (delimit (bitEncode L) ++ bitEncode K)) ++
      bitEncode S).length ≤ _
    simp only [List.length_append, length_delimit, h3, BinaryNatEncoding.length_bitEncode]
    have a : L.length * (12 * K.size + 7) ≤ x.length * (12 * (x.length + 1) + 7) :=
      Nat.mul_le_mul hn (by omega)
    rw [hSL] at hS
    have hL' := hL.trans a
    have hS' := hS.trans a
    nlinarith

/-! ### The check on raw bit strings -/

-- A raw instance is `δ(J) δ(T) K` with the raw jobs `J`, a raw job is `δ(p₁) p₂`, and a raw
-- certificate is `δ(δ(m) δ(L) D) S`.

-- The raw job `q` has no work and the raw transport time `t` is `0`: all three numerals are empty.
private def idleJob (t q : List Bool) : Bool :=
  (firstFrame q ++ t ++ afterFrame q).isEmpty

-- The raw row `r` lists exactly three task lengths, those of the raw job `q` with the raw
-- transport time `t` between them, compared by value.
private def rowOfJob (t r q : List Bool) : Bool :=
  frameCountEq (encodeNat 3) r &&
    decide (decodeNat (frameAt (encodeNat 0) r) = decodeNat (firstFrame q)) &&
    decide (decodeNat (frameAt (encodeNat 1) r) = decodeNat t) &&
    decide (decodeNat (frameAt (encodeNat 2) r) = decodeNat (afterFrame q))

-- The raw flow shop `F` has three processors, the bound of the raw instance `x` as deadline, and
-- the rows of the jobs of `x`.
private def shopOf (x F : List Bool) : Bool :=
  decide (decodeNat (firstFrame F) = 3) &&
    decide (decodeNat (afterFrame (afterFrame F)) = decodeNat (afterFrame (afterFrame x))) &&
    all2 rowOfJob (firstFrame (afterFrame x)) (firstFrame (afterFrame F)) (firstFrame x)

private def fitsRaw (x w : List Bool) : Bool :=
  (bitDecode (α := Inst) x).isSome && (bitDecode (α := Cert) w).isSome &&
    if (afterFrame (afterFrame x)).isEmpty then
      allF idleJob (firstFrame (afterFrame x)) (firstFrame x)
    else shopOf x (firstFrame w) && check (firstFrame w) (afterFrame w)

private theorem fitsRaw_eq {x w : List Bool} {i : Inst} {c : Cert} (hx : bitDecode x = some i)
    (hw : bitDecode w = some c) : fitsRaw x w = accepts i c := by
  obtain ⟨jobs, T, K⟩ := i
  obtain ⟨⟨m, L, D⟩, S⟩ := c
  obtain ⟨hJ, hTK⟩ := decode_pair_fields hx
  obtain ⟨hT, hK⟩ := decode_pair_fields hTK
  obtain ⟨hF, hS⟩ := decode_pair_fields hw
  obtain ⟨hm, hLD⟩ := decode_pair_fields hF
  obtain ⟨hL, hD⟩ := decode_pair_fields hLD
  -- Rows listed alongside the jobs are the jobs' rows exactly when the row list is their image.
  have zip_iff (rows : List (List ℕ)) (js : List (ℕ × ℕ)) :
      (rows.length = js.length ∧ ∀ p ∈ rows.zip js, p.1 = [p.2.1, T, p.2.2]) ↔
        rows = js.map fun q => [q.1, T, q.2] := by
    rw [show (rows = js.map fun q => [q.1, T, q.2]) ↔
        List.Forall₂ (· = ·) rows (js.map fun q => [q.1, T, q.2]) by rw [List.forall₂_eq_eq_eq],
      List.forall₂_map_right_iff, List.forall₂_iff_zip]
    simp only [Prod.forall]
  have eT : decodeNat (firstFrame (afterFrame x)) = T := Option.some.inj hT
  have eK : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  -- The two numerals of a raw job.
  have hq {q : List Bool} {a : ℕ × ℕ} (h : bitDecode q = some a) :
      decodeNat (firstFrame q) = a.1 ∧ decodeNat (afterFrame q) = a.2 :=
    ⟨Option.some.inj (decode_pair_fields h).1, Option.some.inj (decode_pair_fields h).2⟩
  have eidle : allF idleJob (firstFrame (afterFrame x)) (firstFrame x) =
      jobs.all fun q => decide (q.1 + T + q.2 = 0) :=
    allF_decode hJ fun q a ha => by
      rw [idleJob, ← (hq ha).1, ← (hq ha).2, ← eT, Bool.eq_iff_iff, List.isEmpty_iff,
        decide_eq_true_eq]
      simp only [List.append_eq_nil_iff, Nat.add_eq_zero_iff, decodeNat_eq_zero_iff, and_assoc]
  -- A decoded row matches a decoded job exactly when it is the job's row.
  have erow : all2 rowOfJob (firstFrame (afterFrame x)) (firstFrame (afterFrame (firstFrame w)))
      (firstFrame x) = decide (L = jobs.map fun q => [q.1, T, q.2]) := by
    rw [all2_decode (Q := fun r q => decide (r = [q.1, T, q.2])) hL hJ fun r q row a hr ha => by
      rw [rowOfJob, frameCountEq_decode hr, decode_encodeNat, (hq ha).1, (hq ha).2, eT]
      by_cases h3 : row.length = 3
      · obtain ⟨u, v, z, rfl⟩ := List.length_eq_three.mp h3
        have f (k : ℕ) (hk : k < 3) : decodeNat (frameAt (encodeNat k) r) = [u, v, z][k] := by
          have h := frameAt_decode hr (j := encodeNat k) (by simpa using hk)
          simp only [decode_encodeNat] at h
          exact Option.some.inj h
        rw [f 0 (by omega), f 1 (by omega), f 2 (by omega)]
        simp [Bool.and_assoc]
      · have hne : row ≠ [a.1, T, a.2] := fun e => h3 (by simp [e])
        simp [h3, hne]]
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, List.all_eq_true]
    simp only [decide_eq_true_eq]
    exact zip_iff L jobs
  have eshop : shopOf x (firstFrame w) = decide ((m, L, D) = toFlowShop (jobs, T, K)) := by
    rw [shopOf, (Option.some.inj hm : decodeNat (firstFrame (firstFrame w)) = m),
      (Option.some.inj hD : decodeNat (afterFrame (afterFrame (firstFrame w))) = D), eK, erow,
      Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, toFlowShop, Prod.mk.injEq]
    tauto
  have echeck : check (firstFrame w) (afterFrame w) =
      (decide (0 < m) && decide (0 < D) && outerD m D L S) := by
    rw [Bool.eq_iff_iff, check_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨m', L', D', S', e₁, e₂, h₁, h₂, ho⟩
      rw [hF] at e₁
      obtain ⟨rfl, rfl, rfl⟩ : m = m' ∧ L = L' ∧ D = D' := by simpa using e₁
      obtain rfl : S' = S := Option.some.inj (e₂.symm.trans hS)
      exact ⟨⟨h₁, h₂⟩, ho⟩
    · rintro ⟨⟨h₁, h₂⟩, ho⟩
      exact ⟨m, L, D, S, hF, hS, h₁, h₂, ho⟩
  have e0 : (afterFrame (afterFrame x)).isEmpty = decide (K = 0) := by
    rw [← eK, Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, decodeNat_eq_zero_iff]
  unfold fitsRaw accepts
  rw [hx, hw, e0]
  by_cases hK0 : K = 0
  · simp [hK0, eidle]
  · simp only [Option.isSome_some, Bool.true_and, hK0, decide_false, Bool.false_eq_true,
      ↓reduceIte, eshop, echeck]
    by_cases hE : (m, L, D) = toFlowShop (jobs, T, K)
    · obtain ⟨rfl, -, rfl⟩ : m = 3 ∧ L = _ ∧ D = K := by simpa [toFlowShop] using hE
      simp [hE, Nat.pos_of_ne_zero hK0]
    · simp [hE]

/-! ### The raw check is polynomial-time -/

private theorem polyFitsRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => fitsRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hk (k : ℕ) : IsPolyTime fun _ : List Bool => encodeNat k :=
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst _
  have hdx : IsPolyTime fun s => (bitDecode (α := Inst) (X s)).isSome :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat) X hX
  have hdw : IsPolyTime fun s => (bitDecode (α := Cert) (W s)).isSome :=
    polyDecodable_prod (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)) polyDecodable_nat))
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)) W hW
  -- `idleJob` read on `δ(t) q`, and `rowOfJob` read on `δ(t) δ(r) q`.
  have hidle : IsPolyTime fun s => idleJob (firstFrame s) (afterFrame s) :=
    (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
      (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend (hA.comp hF) hF)
      (hA.comp hA)).comp polyIsEmpty
  have hr : IsPolyTime fun s => firstFrame (afterFrame s) := hA.comp hF
  have hq : IsPolyTime fun s => afterFrame (afterFrame s) := hA.comp hA
  have hrow : IsPolyTime fun s =>
      rowOfJob (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyFrameCountEq (hk 3) hr)
      (polyNatEq (polyFrameAt (hk 0) hr) (hq.comp hF)))
      (polyNatEq (polyFrameAt (hk 1) hr) hF))
      (polyNatEq (polyFrameAt (hk 2) hr) (hq.comp hA))
  have hshop : IsPolyTime fun s => shopOf (X s) (firstFrame (W s)) := by
    have h3 : IsPolyTime fun s => decide (decodeNat (firstFrame (firstFrame (W s))) = 3) := by
      simpa using polyNatEq ((hW.comp hF).comp hF) (hk 3)
    exact combine Bool.and (combine Bool.and h3
      (polyNatEq (((hW.comp hF).comp hA).comp hA) ((hX.comp hA).comp hA)))
      (polyAll2 hrow ((hX.comp hA).comp hF) (((hW.comp hF).comp hA).comp hF) (hX.comp hF))
  have hcheck : IsPolyTime fun s => check (firstFrame (W s)) (afterFrame (W s)) :=
    (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair (hW.comp hF) (hW.comp hA)).comp
      FlowShopScheduling.Verification.isPolyTime_check
  exact combine Bool.and (combine Bool.and hdx hdw)
    (polyIteB (((hX.comp hA).comp hA).comp polyIsEmpty)
      (polyAllF hidle ((hX.comp hA).comp hF) (hX.comp hF)) (combine Bool.and hshop hcheck))

/-! ### Membership in NP -/

/-- **F2;R1|t_j=T|C_max belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem robotFlowShopConstantTransport_mem_NP :
    robotFlowShopConstantTransportDec ∈ Cslib.Complexity.NP := by
  classical
  have hv : IsPolyTime fun q : List Bool × List Bool => fitsRaw q.1 q.2 := by
    have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
      Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
    refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
      (polyFitsRaw (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)) fun q => ?_
    obtain ⟨x, w⟩ := q
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode]
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 2, fun q => fitsRaw q.1 q.2, hv, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [robotFlowShopConstantTransportDec, hx, fitsRaw]
  | some i =>
    simp only [robotFlowShopConstantTransportDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨-, hf⟩
      obtain ⟨c, hc, hb⟩ := accepts_complete hx hf
      refine ⟨bitEncode c, by simpa using hb, ?_⟩
      rw [fitsRaw_eq hx (bitDecode_bitEncode c)]
      exact hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [fitsRaw, hw] at hv
      | some c =>
        rw [fitsRaw_eq hx hw] at hv
        exact ⟨trivial, accepts_sound hv⟩

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopConstantTransport
