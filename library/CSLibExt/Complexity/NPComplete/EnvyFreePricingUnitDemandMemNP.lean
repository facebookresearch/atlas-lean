/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EnvyFreePricingUnitDemandDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SSVerifierSum
import Mathlib.Algebra.BigOperators.Fin

/-!
# ENVY-FREE PRICING for unit-demand consumers with unlimited supply belongs to NP

By the definition of the demand set, a consumer with valuations `v(0), …, v(m-1)` may buy item `j`
at prices `p₀, …, p_{m-1}` exactly when its utility level `u = v(j) - pⱼ` is nonnegative and
`v(j') ≤ pⱼ' + u` for every item `j'`, and may buy nothing exactly when `v(j') ≤ pⱼ'` for every
item `j'`, the same inequalities with `u = 0`. A certificate lists

* the prices `p₀, …, p_{m-1}`;
* for each consumer, whether it buys, the item `j` it buys, its utility level `u`, and one number
  `tⱼ'` per item `j'`;
* the payment of each consumer, and a revenue `S`.

The check `check` asks that every valuation row has `m` entries; that `tⱼ' = pⱼ' + u` and
`v(j') ≤ tⱼ'` for every consumer and item; that a consumer that buys item `j` has `j < m` and
`v(j) = tⱼ` and pays `pⱼ`; that a consumer that buys nothing has `u = 0` and pays `0`; that the
payments sum to `S`; and that the revenue bound is at most `S`.

* `check_sound`: a passing certificate gives a well-formed instance, prices and an envy-free
  allocation whose revenue is at least the bound.
* `check_complete`: prices and an envy-free allocation of a well-formed instance whose revenue is
  at least the bound give a passing certificate (`certOf`), which lists no prices when there is no
  consumer.
* `capped`: if every valuation is at most `K`, lowering every price above `K` to `K` keeps an
  envy-free allocation envy-free and keeps every payment, since no consumer buys an item priced
  above all valuations. For a well-formed instance decoded from a bit string `x` and
  `K = 2 ^ (|x| + 1)`, the certificate has at most `100 (|x| + 1)²` bits (`length_certOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`). The SUBSET-SUM verifier
  `Cslib.Complexity.Karp.SSVerify.ssCheck` decides the sums `pⱼ' + u = tⱼ'` and the sum of the
  payments. `checkRaw_eq` relates the raw check to `check`.
* `envyFreePricing_mem_NP`: ENVY-FREE PRICING for unit-demand consumers with unlimited supply
  belongs to NP.

The layout follows `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`. Sibling
membership proofs carry the same generic glue (the SUBSET-SUM verifier as an adder and as a sum
check, the normalization of framed numbers, and the decoding and length bounds); it is kept private
here so that maintainers can fold the copies into one shared lemma later.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EnvyFreePricingUnitDemand

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.Karp (encodeSS)
open Cslib.Complexity.Karp.SSVerify (ssCheck pick)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)

/-! ### Sums decided by the SUBSET-SUM verifier -/

-- `addEq`, `addEq_iff` and `polyAddEq` are adapted from the private `guard`, `guard_iff` and
-- `polyGuard` of `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`, which decide a sum the same way.
/-- Whether the values `a`, `b` and `c` of three raw binary payloads satisfy `a + b = c`, decided
by the SUBSET-SUM verifier on the instance with numbers `a` and `b` and target `c`, both numbers
selected. -/
private def addEq (a b c : List Bool) : Bool :=
  ssCheck (delimit (normalizeNat c) ++ (delimit (normalizeNat a) ++ delimit (normalizeNat b)))
    [true, true]

private theorem addEq_iff (a b c : List Bool) :
    addEq a b c = true ↔ decodeNat a + decodeNat b = decodeNat c := by
  have he : delimit (normalizeNat c) ++ (delimit (normalizeNat a) ++ delimit (normalizeNat b)) =
      encodeSS [decodeNat a, decodeNat b] (decodeNat c) := by
    simp [encodeSS, normalizeNat_eq_encode_decode]
  rw [addEq, he, Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
  simp [pick]

-- Adapted from the private `normList` and `normList_frames` of
-- `CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership`.
/-- On a raw list of frames, normalize the binary payload of every frame. -/
private def normList : List Bool → List Bool :=
  blocks [] (fun b => [true, b]) (fun l => if l = some false then [true, true, false] else [false])

private theorem normList_frames (ps : List (List Bool)) :
    normList (ps.map delimit).flatten = (ps.map fun p => delimit (normalizeNat p)).flatten := by
  have hd (p : List Bool) : delimit p = p.flatMap (fun b => [true, b]) ++ [false] := by
    have h := Cslib.Complexity.PolynomialEncoding.FrameMap.delimit_append p []
    rw [List.append_nil] at h
    exact h
  induction ps with
  | nil => simp [normList]
  | cons p ps ih =>
    unfold normList at ih ⊢
    rw [List.map_cons, List.flatten_cons, blocks_frame, ih, List.map_cons, List.flatten_cons,
      List.nil_append]
    congr 1
    unfold normalizeNat
    split
    · simp [hd, List.flatMap_append]
    · simp [hd]

-- `sumEq`, `sumEq_frames` and `polySumEq` are adapted from the private `cntOK`, `cntOK_frames`,
-- `own_frames` and `polyCntOK` of `CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership`,
-- which run the SUBSET-SUM verifier on normalized frames.
/-- Whether the values of the frame payloads of a raw list of frames `Q` sum to the value of the
payload `S`, decided by the SUBSET-SUM verifier with every number selected. -/
private def sumEq (Q S : List Bool) : Bool :=
  ssCheck (delimit (normalizeNat S) ++ normList Q) (marks [true] Q)

private theorem sumEq_frames (ps : List (List Bool)) (S : List Bool) :
    sumEq (ps.map delimit).flatten S = decide ((ps.map decodeNat).sum = decodeNat S) := by
  have h₁ : delimit (normalizeNat S) ++ normList (ps.map delimit).flatten =
      encodeSS (ps.map decodeNat) (decodeNat S) := by
    rw [normList_frames, ← Cslib.Complexity.PolynomialEncoding.encode_decoded_nat_blocks,
      normalizeNat_eq_encode_decode]
    change _ = delimit (encodeNat (decodeNat S)) ++ _
    congr 1
    change (((ps.map decodeNat).map bitEncode).map delimit).flatten = _
    simp [List.flatMap_def, Function.comp_def]
  have h₂ : marks [true] (ps.map delimit).flatten =
      List.replicate (ps.map decodeNat).length true := by
    rw [marks_frames, List.flatten_replicate_singleton, List.length_map]
  rw [sumEq, h₁, h₂, Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode,
    Cslib.Complexity.SSVerifierSum.pick_all _ _ le_rfl, decide_eq_true_iff]

-- Adapted from the normalization step of the private `polyQOK` of
-- `CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership`.
private theorem polyNorm {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => delimit (normalizeNat (f s)) :=
  (hf.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat).comp polyDelimit

private theorem polyAddEq {a b c : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) : IsPolyTime fun s => addEq (a s) (b s) (c s) :=
  (polyPair (polyAppend (polyNorm hc) (polyAppend (polyNorm ha) (polyNorm hb)))
    (polyConst [true, true])).comp Cslib.Complexity.Karp.isPolyTime_ssCheck

-- Adapted from the private `polyCntOK` of
-- `CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership`.
private theorem polySumEq {Q S : List Bool → List Bool} (hQ : IsPolyTime Q) (hS : IsPolyTime S) :
    IsPolyTime fun s => sumEq (Q s) (S s) :=
  (polyPair (polyAppend (polyNorm hS) (hQ.comp (polyBlocks _ _ _)))
    (hQ.comp (polyBlocks _ _ _))).comp Cslib.Complexity.Karp.isPolyTime_ssCheck

/-! ### The check on decoded instances -/

/-- A consumer's certificate `(b, j, u, ts)`: whether the consumer buys an item, the item it buys,
its utility level, and one number per item, which the check compares with the price of that item
plus `u`. -/
private abbrev ConsumerCert := Bool × ℕ × ℕ × List ℕ

/-- A certificate `(prices, S, qs, cs)`: the prices, the revenue, the payment of each consumer, and
the consumers' certificates. -/
private abbrev Certificate := List ℕ × ℕ × List ℕ × List ConsumerCert

/-- The check of a consumer with valuations `row` against the prices and its certificate
`(b, j, u, ts)`: `ts` has one entry per price, that price plus `u`, and one entry per valuation, at
least that valuation; if `b`, then `j` is below the number of valuations and the valuation at `j` is
the entry of `ts` at `j`; otherwise `u = 0`. -/
private def consumerOk (prices row : List ℕ) (cc : ConsumerCert) : Bool :=
  (decide (prices.length = cc.2.2.2.length) &&
      (prices.zip cc.2.2.2).all fun p => decide (p.1 + cc.2.2.1 = p.2)) &&
    (decide (row.length = cc.2.2.2.length) &&
      (row.zip cc.2.2.2).all fun p => decide (p.1 ≤ p.2)) &&
    if cc.1 then
      decide (cc.2.1 < row.length) && decide (row.getD cc.2.1 0 = cc.2.2.2.getD cc.2.1 0)
    else decide (cc.2.2.1 = 0)

/-- The check of the payment `q` of a consumer with certificate `(b, j, u, ts)`: if `b`, the price
at `j`, read as `0` past the end of the prices; otherwise `0`. -/
private def paidOk (prices : List ℕ) (cc : ConsumerCert) (q : ℕ) : Bool :=
  if cc.1 then decide (q = prices.getD cc.2.1 0) else decide (q = 0)

/-- The check of a certificate `(prices, S, qs, cs)` against a decoded instance `(m, rows, R)`:
every row has `m` entries; the rows and `cs` pair up, and each pair passes `consumerOk`; `cs` and
`qs` pair up, and each pair passes `paidOk`; `qs` sums to `S`; and `R ≤ S`. -/
private def check (i : EnvyFreePricingInstance) (T : Certificate) : Bool :=
  i.2.1.all (fun row => decide (row.length = i.1)) &&
    (decide (i.2.1.length = T.2.2.2.length) &&
      (i.2.1.zip T.2.2.2).all fun p => consumerOk T.1 p.1 p.2) &&
    (decide (T.2.2.2.length = T.2.2.1.length) &&
      (T.2.2.2.zip T.2.2.1).all fun p => paidOk T.1 p.1 p.2) &&
    decide (T.2.2.1.sum = T.2.1) && decide (i.2.2 ≤ T.2.1)

private theorem consumerOk_spec {prices row : List ℕ} {b : Bool} {j u : ℕ} {ts : List ℕ}
    (h : consumerOk prices row (b, j, u, ts) = true) :
    prices.length = row.length ∧ (∀ k, row.getD k 0 ≤ prices.getD k 0 + u) ∧
      (b = true → j < row.length ∧ row.getD j 0 = prices.getD j 0 + u) ∧ (b = false → u = 0) := by
  simp only [consumerOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hpl, hpt⟩, hrl, hrt⟩, hb⟩ := h
  have hpt' := (List.forall₂_iff_get (R := fun a b => a + u = b)).mp
    (List.forall₂_iff_zip.mpr ⟨hpl, fun hab => hpt _ hab⟩)
  have hrt' := (List.forall₂_iff_get (R := fun a b => a ≤ b)).mp
    (List.forall₂_iff_zip.mpr ⟨hrl, fun hab => hrt _ hab⟩)
  have ht (k : ℕ) : prices.getD k 0 + u = ts.getD k 0 ∨ ts.length ≤ k := by
    by_cases hk : k < ts.length
    · left
      have := hpt'.2 k (by omega) hk
      simp only [List.get_eq_getElem] at this
      rw [List.getD_eq_getElem _ _ (show k < prices.length by omega), List.getD_eq_getElem _ _ hk]
      exact this
    · exact Or.inr (by omega)
  have hle (k : ℕ) : row.getD k 0 ≤ prices.getD k 0 + u := by
    by_cases hk : k < ts.length
    · have h₁ := hrt'.2 k (by omega) hk
      have h₂ := ht k
      simp only [List.get_eq_getElem] at h₁
      rw [List.getD_eq_getElem _ _ (show k < row.length by omega)]
      rcases h₂ with h₂ | h₂
      · rw [h₂, List.getD_eq_getElem _ _ hk]
        exact h₁
      · omega
    · rw [List.getD_eq_default _ _ (show row.length ≤ k by omega)]
      exact Nat.zero_le _
  refine ⟨by omega, hle, fun hbt => ?_, fun hbf => ?_⟩
  · simp only [hbt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨hj, hv⟩ := hb
    refine ⟨hj, ?_⟩
    rw [hv]
    rcases ht j with h₂ | h₂
    · exact h₂.symm
    · omega
  · simpa [hbf] using hb

/-- **Soundness.** A passing certificate gives a well-formed instance with prices and an envy-free
allocation whose revenue is at least the bound. -/
private theorem check_sound {i : EnvyFreePricingInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ EnvyFreePricingFeasible i := by
  obtain ⟨m, rows, R⟩ := i
  obtain ⟨prices, S, qs, cs⟩ := T
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hwf, hlen, hcons⟩, hqlen, hpaid⟩, hsum⟩, hR⟩ := h
  have hcons' := (List.forall₂_iff_get
    (R := fun row cc => consumerOk prices row cc = true)).mp
    (List.forall₂_iff_zip.mpr ⟨hlen, fun hab => hcons _ hab⟩)
  have hpaid' := (List.forall₂_iff_get (R := fun cc q => paidOk prices cc q = true)).mp
    (List.forall₂_iff_zip.mpr ⟨hqlen, fun hab => hpaid _ hab⟩)
  refine ⟨hwf, ?_⟩
  -- The allocation: consumer `c` buys item `j` when its certificate says so.
  let sel : ConsumerCert → Option (Fin m) := fun cc =>
    if hc : cc.1 = true ∧ cc.2.1 < m then some ⟨cc.2.1, hc.2⟩ else none
  let a : Fin rows.length → Option (Fin m) := fun c => sel (cs.getD c default)
  -- Each consumer's certificate meets the demand condition, and its payment is its price.
  have key (c : Fin rows.length) :
      InDemandSet (rows.get c) (fun j => prices.getD j 0) (a c) ∧
        (a c).elim 0 (fun j => prices.getD j 0) = qs.getD c 0 := by
    have hcl : (c : ℕ) < cs.length := by omega
    have hql : (c : ℕ) < qs.length := by omega
    have hok := hcons'.2 c c.2 hcl
    have hpd := hpaid'.2 c hcl hql
    have hrow : (rows.get c).length = m := hwf _ (List.get_mem _ _)
    simp only [List.get_eq_getElem] at hok hpd hrow ⊢
    have hcs : cs.getD c default = cs[(c : ℕ)] := List.getD_eq_getElem _ _ hcl
    have hqs : qs.getD c 0 = qs[(c : ℕ)] := List.getD_eq_getElem _ _ hql
    simp only [a, hcs, hqs]
    generalize cs[(c : ℕ)] = cc at hok hpd ⊢
    generalize qs[(c : ℕ)] = q at hpd ⊢
    obtain ⟨b, j, u, ts⟩ := cc
    obtain ⟨-, hle, hbt, hbf⟩ := consumerOk_spec hok
    cases b with
    | true =>
      obtain ⟨hj, hv⟩ := hbt rfl
      rw [hrow] at hj
      simp only [paidOk, ↓reduceIte, decide_eq_true_eq] at hpd
      simp only [sel, hj, and_self, ↓reduceDIte, Option.elim, hpd, and_true]
      refine ⟨?_, fun j' => ?_⟩
      · simp only [utility]
        omega
      · simp only [utility]
        have := hle j'
        omega
    | false =>
      have hu := hbf rfl
      simp only [paidOk, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hpd
      simp only [sel, Bool.false_eq_true, false_and, ↓reduceDIte, Option.elim, hpd, and_true]
      intro j'
      simp only [utility]
      have := hle j'
      omega
  refine ⟨fun j => prices.getD j 0, a, fun c => (key c).1, ?_⟩
  calc R ≤ S := hR
    _ = qs.sum := hsum.symm
    _ = ∑ c : Fin rows.length, qs.getD c 0 := by
      rw [hlen, hqlen]
      simp [Fin.sum_univ_getElem]
    _ = _ := Finset.sum_congr rfl fun c _ => (key c).2.symm

/-! ### The certificate of prices and an allocation -/

/-- The certificate of prices `p` and an allocation `a`, empty when there is no consumer. -/
private def certOf (i : EnvyFreePricingInstance) (p : Fin i.1 → ℕ)
    (a : Fin i.2.1.length → Option (Fin i.1)) : Certificate :=
  if i.2.1 = [] then ([], 0, [], []) else
    (List.ofFn p, (List.ofFn fun c => (a c).elim 0 p).sum, List.ofFn fun c => (a c).elim 0 p,
      List.ofFn fun c => ((a c).isSome, (a c).elim 0 (fun j => (j : ℕ)),
        (a c).elim 0 (fun j => (i.2.1.get c).getD j 0 - p j),
        List.ofFn fun j => p j + (a c).elim 0 (fun j => (i.2.1.get c).getD j 0 - p j)))

private theorem ofFn_getD {m : ℕ} (f : Fin m → ℕ) (l : Fin m) : (List.ofFn f).getD l 0 = f l := by
  simp

private theorem consumerOk_of {prices row ts : List ℕ} {b : Bool} {j u : ℕ}
    (hpl : prices.length = ts.length)
    (hpt : ∀ k (h₁ : k < prices.length) (h₂ : k < ts.length), prices[k] + u = ts[k])
    (hrl : row.length = ts.length)
    (hrt : ∀ k (h₁ : k < row.length) (h₂ : k < ts.length), row[k] ≤ ts[k])
    (hbt : b = true → j < row.length ∧ row.getD j 0 = ts.getD j 0) (hbf : b = false → u = 0) :
    consumerOk prices row (b, j, u, ts) = true := by
  simp only [consumerOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨hpl, fun x hx => ?_⟩, hrl, fun x hx => ?_⟩, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_zip, Nat.lt_min] at hk
    rw [List.getElem_zip]
    exact hpt k hk.1 hk.2
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_zip, Nat.lt_min] at hk
    rw [List.getElem_zip]
    exact hrt k hk.1 hk.2
  · cases b with
    | true =>
      obtain ⟨hj, hv⟩ := hbt rfl
      simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hj, hv⟩
    | false => simp [hbf rfl]

/-- **Completeness.** Prices and an envy-free allocation of a well-formed instance whose revenue
is at least the bound give a passing certificate. -/
private theorem check_complete {i : EnvyFreePricingInstance} (hwf : WellFormed i)
    {p : Fin i.1 → ℕ} {a : Fin i.2.1.length → Option (Fin i.1)}
    (hd : ∀ c, InDemandSet (i.2.1.get c) p (a c)) (hrev : i.2.2 ≤ ∑ c, (a c).elim 0 p) :
    check i (certOf i p a) = true := by
  obtain ⟨m, rows, R⟩ := i
  dsimp only at p a hd hrev ⊢
  by_cases hnil : rows = []
  · subst hnil
    have hR : R = 0 := by simpa using hrev
    simp [certOf, check, hR]
  -- The demand condition of consumer `k`.
  have hcons (k : ℕ) (hk : k < rows.length) :
      consumerOk (List.ofFn p) rows[k] ((a ⟨k, hk⟩).isSome, (a ⟨k, hk⟩).elim 0 (fun j => (j : ℕ)),
        (a ⟨k, hk⟩).elim 0 (fun j => rows[k].getD j 0 - p j),
        List.ofFn fun j => p j + (a ⟨k, hk⟩).elim 0 (fun j => rows[k].getD j 0 - p j)) = true := by
    have hrow : rows[k].length = m := hwf _ (List.getElem_mem _)
    have hdk := hd ⟨k, hk⟩
    simp only [List.get_eq_getElem] at hdk
    -- the valuation at each position is at most the price there plus the utility level
    have hle (j' : Fin m) :
        rows[k].getD j' 0 ≤ p j' + (a ⟨k, hk⟩).elim 0 (fun j => rows[k].getD j 0 - p j) := by
      cases ha : a ⟨k, hk⟩ with
      | none =>
        rw [ha] at hdk
        have := hdk j'
        simp only [utility] at this
        simp only [Option.elim]
        omega
      | some j =>
        rw [ha] at hdk
        have h₀ := hdk.1
        have h₁ := hdk.2 j'
        simp only [utility] at h₀ h₁
        simp only [Option.elim]
        omega
    refine consumerOk_of (by simp) (fun l h₁ h₂ => by simp) (by simp [hrow])
      (fun l h₁ h₂ => ?_) (fun hb => ?_) (fun hb => ?_)
    · rw [List.getElem_ofFn]
      have := hle ⟨l, by omega⟩
      rwa [List.getD_eq_getElem _ _ h₁] at this
    · obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hb
      rw [hj] at hdk
      have h₀ := hdk.1
      simp only [utility] at h₀
      simp only [hj, Option.elim, hrow, j.2, true_and, ofFn_getD]
      omega
    · cases ha : a ⟨k, hk⟩ with
      | none => rfl
      | some j => simp [ha] at hb
  -- The payment of consumer `k`.
  have hpaid (k : ℕ) (hk : k < rows.length) :
      paidOk (List.ofFn p) ((a ⟨k, hk⟩).isSome, (a ⟨k, hk⟩).elim 0 (fun j => (j : ℕ)),
        (a ⟨k, hk⟩).elim 0 (fun j => rows[k].getD j 0 - p j),
        List.ofFn fun j => p j + (a ⟨k, hk⟩).elim 0 (fun j => rows[k].getD j 0 - p j))
        ((a ⟨k, hk⟩).elim 0 p) = true := by
    cases ha : a ⟨k, hk⟩ with
    | none => simp [paidOk]
    | some j =>
      simp [paidOk]
  have h₁ : rows.all (fun row => decide (row.length = m)) = true := by
    rw [List.all_eq_true]
    exact fun row hrow => decide_eq_true (hwf row hrow)
  have h₂ : (rows.zip (List.ofFn fun c : Fin rows.length => ((a c).isSome,
      (a c).elim 0 (fun j => (j : ℕ)), (a c).elim 0 (fun j => (rows.get c).getD j 0 - p j),
      List.ofFn fun j => p j + (a c).elim 0 (fun j => (rows.get c).getD j 0 - p j)))).all
        (fun x => consumerOk (List.ofFn p) x.1 x.2) = true := by
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_zip, List.length_ofFn, Nat.min_self] at hk
    rw [List.getElem_zip, List.getElem_ofFn]
    exact hcons k hk
  have h₃ : ((List.ofFn fun c : Fin rows.length => ((a c).isSome,
      (a c).elim 0 (fun j => (j : ℕ)), (a c).elim 0 (fun j => (rows.get c).getD j 0 - p j),
      List.ofFn fun j => p j + (a c).elim 0 (fun j => (rows.get c).getD j 0 - p j))).zip
        (List.ofFn fun c => (a c).elim 0 p)).all
        (fun x => paidOk (List.ofFn p) x.1 x.2) = true := by
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_zip, List.length_ofFn, Nat.min_self] at hk
    rw [List.getElem_zip, List.getElem_ofFn, List.getElem_ofFn]
    exact hpaid k hk
  have h₄ : R ≤ (List.ofFn fun c => (a c).elim 0 p).sum := by
    rw [List.sum_ofFn]
    exact hrev
  simp only [certOf, hnil, ↓reduceIte, check, h₁, h₂, h₃, List.length_ofFn, decide_true,
    Bool.and_self, h₄]

/-! ### Lowering the prices to a bound on the valuations -/

/-- **Capping the prices.** If every valuation is at most `K`, lowering every price above `K` to
`K` keeps an envy-free allocation envy-free and keeps every consumer's payment. -/
private theorem capped {i : EnvyFreePricingInstance} {K : ℕ}
    (hK : ∀ (c : Fin i.2.1.length) (j : Fin i.1), (i.2.1.get c).getD j 0 ≤ K)
    {p : Fin i.1 → ℕ} {a : Fin i.2.1.length → Option (Fin i.1)}
    (hd : ∀ c, InDemandSet (i.2.1.get c) p (a c)) (c : Fin i.2.1.length) :
    InDemandSet (i.2.1.get c) (fun j => min (p j) K) (a c) ∧
      (a c).elim 0 (fun j => min (p j) K) = (a c).elim 0 p := by
  have hdc := hd c
  cases ha : a c with
  | none =>
    rw [ha] at hdc
    refine ⟨fun j' => ?_, rfl⟩
    have h₁ := hdc j'
    have h₂ := hK c j'
    simp only [utility] at h₁ ⊢
    omega
  | some j =>
    rw [ha] at hdc
    obtain ⟨h₀, h₁⟩ := hdc
    have hj := hK c j
    simp only [utility] at h₀ h₁
    have hpj : min (p j) K = p j := by omega
    refine ⟨⟨?_, fun j' => ?_⟩, by simp [hpj]⟩
    · simp only [utility, hpj]
      omega
    · have h₂ := h₁ j'
      have h₃ := hK c j'
      simp only [utility, hpj]
      omega

/-! ### The check on raw bit strings -/

/-- `consumerOk` on raw bit strings: the prices `P`, the consumer's valuations `r` and its
certificate `cc = delimit [b] ++ delimit j ++ delimit u ++ ts`. -/
private def consumerOkRaw (P r cc : List Bool) : Bool :=
  all2 (fun u p t => addEq p u t) (firstFrame (afterFrame (afterFrame cc))) P
      (afterFrame (afterFrame (afterFrame cc))) &&
    all2 (fun _ v t => !decide (decodeNat t < decodeNat v)) [] r
      (afterFrame (afterFrame (afterFrame cc))) &&
    if (firstFrame cc).headD false then
      frameLt (firstFrame (afterFrame cc)) r &&
        decide (decodeNat (frameAt (firstFrame (afterFrame cc)) r) =
          decodeNat (frameAt (firstFrame (afterFrame cc))
            (afterFrame (afterFrame (afterFrame cc)))))
    else (firstFrame (afterFrame (afterFrame cc))).isEmpty

/-- `paidOk` on raw bit strings: the prices `P`, a consumer's certificate `cc` and its payment
`q`. -/
private def paidOkRaw (P cc q : List Bool) : Bool :=
  if (firstFrame cc).headD false then
    decide (decodeNat q = decodeNat (frameAt (firstFrame (afterFrame cc)) P))
  else q.isEmpty

/-- `check` on a raw instance `x = delimit m ++ delimit rows ++ R` and a raw certificate
`w = delimit prices ++ delimit S ++ delimit qs ++ cs`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF frameCountEq (firstFrame x) (firstFrame (afterFrame x)) &&
    all2 consumerOkRaw (firstFrame w) (firstFrame (afterFrame x))
      (afterFrame (afterFrame (afterFrame w))) &&
    all2 paidOkRaw (firstFrame w) (afterFrame (afterFrame (afterFrame w)))
      (firstFrame (afterFrame (afterFrame w))) &&
    sumEq (firstFrame (afterFrame (afterFrame w))) (firstFrame (afterFrame w)) &&
    !decide (decodeNat (firstFrame (afterFrame w)) < decodeNat (afterFrame (afterFrame x)))

-- `verify`, `checkRaw_eq`, `verify_of_decode`, `verify_of_decode_none_left`,
-- `verify_of_decode_none_right`, `polyCheckRaw` and `polyVerify` are adapted from the private
-- declarations of the same names in `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`,
-- and the proof of `envyFreePricing_mem_NP` from that of `conjunctiveBooleanQuery_mem_NP` there.
/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := EnvyFreePricingInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem isEmpty_eq (p : List Bool) : p.isEmpty = decide (decodeNat p = 0) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decodeNat_eq_zero_iff, List.isEmpty_iff]

private theorem not_decide_lt (a b : ℕ) : (!decide (a < b)) = decide (b ≤ a) := by
  rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_iff, Nat.not_lt]

private theorem decodeNat_frameAt {x : List Bool} {as : List ℕ} (h : bitDecode x = some as)
    (j : List Bool) : decodeNat (frameAt j x) = as.getD (decodeNat j) 0 := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [frameAt, hb]
  exact (List.getD_map bs [] decodeNat).symm

private theorem sumEq_decode {Q : List Bool} {qs : List ℕ} (h : bitDecode Q = some qs)
    (S : List Bool) : sumEq Q S = decide (qs.sum = decodeNat S) := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb, sumEq_frames]

private theorem consumerOkRaw_eq {P r cc : List Bool} {prices row : List ℕ} {c : ConsumerCert}
    (hP : bitDecode P = some prices) (hr : bitDecode r = some row) (hc : bitDecode cc = some c) :
    consumerOkRaw P r cc = consumerOk prices row c := by
  obtain ⟨b, j, u, ts⟩ := c
  obtain ⟨hb, h₁⟩ := decode_pair_fields hc
  obtain ⟨hj, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hu, hts⟩ := decode_pair_fields h₂
  have hpt := all2_decode (c := firstFrame (afterFrame (afterFrame cc)))
    (P := fun u p t => addEq p u t) (Q := fun a t => decide (a + u = t)) hP hts
    fun x y a t hx hy => by
      rw [Bool.eq_iff_iff, addEq_iff, decide_eq_true_iff, Option.some.inj hx,
        Option.some.inj hy, Option.some.inj hu]
  have hrt := all2_decode (c := []) (P := fun _ v t => !decide (decodeNat t < decodeNat v))
    (Q := fun v t => decide (v ≤ t)) hr hts
    fun x y v t hx hy => by
      rw [Option.some.inj hx, Option.some.inj hy, not_decide_lt]
  rw [consumerOkRaw, hpt, hrt, bool_eq_of_decode hb, List.headD_cons, frameLt_decode hr,
    decodeNat_frameAt hr, decodeNat_frameAt hts, Option.some.inj hj, isEmpty_eq,
    Option.some.inj hu]
  rfl

private theorem paidOkRaw_eq {P cc q : List Bool} {prices : List ℕ} {c : ConsumerCert} {n : ℕ}
    (hP : bitDecode P = some prices) (hc : bitDecode cc = some c)
    (hq : bitDecode (α := ℕ) q = some n) : paidOkRaw P cc q = paidOk prices c n := by
  obtain ⟨b, j, u, ts⟩ := c
  obtain ⟨hb, h₁⟩ := decode_pair_fields hc
  obtain ⟨hj, -⟩ := decode_pair_fields h₁
  rw [paidOkRaw, bool_eq_of_decode hb, List.headD_cons, decodeNat_frameAt hP,
    Option.some.inj hj, isEmpty_eq, Option.some.inj hq]
  rfl

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : EnvyFreePricingInstance} {T : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) : checkRaw x w = check i T := by
  obtain ⟨m, rows, R⟩ := i
  obtain ⟨prices, S, qs, cs⟩ := T
  obtain ⟨hm, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hrows, hR⟩ := decode_pair_fields hx₁
  obtain ⟨hP, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hS, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hqs, hcs⟩ := decode_pair_fields hw₂
  rw [checkRaw, check,
    allF_decode (Q := fun row => decide (row.length = m)) hrows
      (fun b row hb => by rw [frameCountEq_decode hb, Option.some.inj hm]),
    all2_decode hrows hcs (fun r cc row c hr hc => consumerOkRaw_eq hP hr hc),
    all2_decode hcs hqs (fun cc q c n hc hq => paidOkRaw_eq hP hc hq),
    sumEq_decode hqs, Option.some.inj hS, Option.some.inj hR, not_decide_lt]

private theorem verify_of_decode {x w : List Bool} {i : EnvyFreePricingInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    verify (x, w) = check i T := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := EnvyFreePricingInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  -- one consumer, read on `delimit P ++ delimit r ++ cc`
  have hP := hF
  have hr := hA.comp hF
  have hcc := hA.comp hA
  have hb := polyHead (hcc.comp hF)
  have hj := (hcc.comp hA).comp hF
  have hu := ((hcc.comp hA).comp hA).comp hF
  have hts := ((hcc.comp hA).comp hA).comp hA
  have hAdd : IsPolyTime fun s => (fun u p t => addEq p u t) (firstFrame s)
      (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAddEq (hA.comp hF) hF (hA.comp hA)
  have hLe : IsPolyTime fun s => (fun (_ v t : List Bool) => !decide (decodeNat t < decodeNat v))
      (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNotB (polyNatLt (hA.comp hA) (hA.comp hF))
  have hCons : IsPolyTime fun s => consumerOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (polyAll2 hAdd hu hP hts)
      (polyAll2 hLe (polyConst []) hr hts))
      (polyIteB hb (combine Bool.and (polyFrameLt hj hr)
        (polyNatEq (polyFrameAt hj hr) (polyFrameAt hj hts))) (hu.comp polyIsEmpty))
  -- one payment, read on `delimit P ++ delimit cc ++ q`
  have hc' := hA.comp hF
  have hq := hA.comp hA
  have hPaid : IsPolyTime fun s => paidOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyIteB (polyHead (hc'.comp hF)) (polyNatEq hq (polyFrameAt ((hc'.comp hA).comp hF) hF))
      (hq.comp polyIsEmpty)
  -- the whole check
  have hM := hX.comp hF
  have hRows := (hX.comp hA).comp hF
  have hR := (hX.comp hA).comp hA
  have hPr := hW.comp hF
  have hS := (hW.comp hA).comp hF
  have hQs := ((hW.comp hA).comp hA).comp hF
  have hCs := ((hW.comp hA).comp hA).comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyAllF (P := frameCountEq) (polyFrameCountEq hF hA) hM hRows)
    (polyAll2 hCons hPr hRows hCs)) (polyAll2 hPaid hPr hCs hQs)) (polySumEq hQs hS))
    (polyNotB (polyNatLt hS hR))

/-- The verifier is polynomial-time computable, with respect to the canonical bitstring encodings of
pairs of bit strings and of Booleans. -/
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable EnvyFreePricingInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)) polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
      polyDecodable_nat (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_list (polyDecodable_prod polyDecodable_bool (polyDecodable_prod
          polyDecodable_nat (polyDecodable_prod polyDecodable_nat
            (polyDecodable_list polyDecodable_nat)))))))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### The certificate is short -/

-- Adapted from the private `size_decodeNat_le` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

-- The same statement as the private `csp_s2_gen_pair` of
-- `CSLibExt.Computability.Complexity.Karp.BinaryCspCorrect`.
private theorem length_bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]

private theorem length_bitEncode_list {α : Type} [BitstringEncoding α] (l : List α) :
    (bitEncode l).length = (l.map fun a => 2 * (bitEncode a).length + 1).sum := by
  change (((l.map bitEncode).map delimit).flatten).length = _
  simp [List.length_flatten, List.map_map, Function.comp_def, length_delimit]

/-- If a bit string `x` decodes as an instance, the number of consumers and the total number of
valuations are at most `|x|`, and every valuation has at most `|x| + 1` bits. -/
private theorem decode_bounds {x : List Bool} {i : EnvyFreePricingInstance}
    (hx : bitDecode x = some i) :
    i.2.1.length ≤ x.length ∧ (i.2.1.map List.length).sum ≤ x.length ∧
      ∀ row ∈ i.2.1, ∀ v ∈ row, v.size ≤ x.length + 1 := by
  obtain ⟨m, rows, R⟩ := i
  obtain ⟨Mp, x₁, rfl, -, h₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Rp, Rr, rfl, hR, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h₁
  have hlen : Rp.length ≤ (delimit Mp ++ (delimit Rp ++ Rr)).length := by
    simp only [List.length_append, length_delimit]
    omega
  refine ⟨(Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hR).trans hlen,
    (sum_le_of_decode List.length
      (fun b a hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb) hR).trans
      hlen, ?_⟩
  have hs := sum_le_of_decode (fun row : List ℕ => (row.map fun v => v.size - 1).sum)
    (fun b row hb => sum_le_of_decode (fun v => v.size - 1) (fun c v hc => by
      have h := size_decodeNat_le c
      rw [Option.some.inj hc] at h
      omega) hb) hR
  intro row hrow v hv
  have h₁ : v.size - 1 ≤ (row.map fun v => v.size - 1).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hv)
  have h₂ : (row.map fun v => v.size - 1).sum ≤
      (rows.map fun row => (row.map fun v => v.size - 1).sum).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hrow)
  omega

/-- If a bit string `x` decodes as an instance, every valuation, read as `0` past the end of its
row, is below `2 ^ (|x| + 1)`. -/
private theorem valuation_lt {x : List Bool} {i : EnvyFreePricingInstance}
    (hx : bitDecode x = some i) (c : Fin i.2.1.length) (j : ℕ) :
    (i.2.1.get c).getD j 0 < 2 ^ (x.length + 1) := by
  obtain ⟨-, -, hs⟩ := decode_bounds hx
  by_cases hj : j < (i.2.1.get c).length
  · rw [List.getD_eq_getElem _ _ hj]
    exact Nat.size_le.mp (hs _ (List.get_mem _ _) _ (List.getElem_mem hj))
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Nat.two_pow_pos _

/-- **The certificate is short.** If a bit string `x` decodes as a well-formed instance and every
price is at most `2 ^ (|x| + 1)`, the certificate of the prices and any allocation has at most
`100 (|x| + 1)²` bits. -/
private theorem length_certOf_le {x : List Bool} {i : EnvyFreePricingInstance}
    (hx : bitDecode x = some i) (hwf : WellFormed i) {p : Fin i.1 → ℕ}
    (hp : ∀ j, p j ≤ 2 ^ (x.length + 1)) (a : Fin i.2.1.length → Option (Fin i.1)) :
    (bitEncode (certOf i p a)).length ≤ 100 * (x.length + 1) ^ 2 := by
  obtain ⟨hn, hsum, -⟩ := decode_bounds hx
  have hv := valuation_lt hx
  obtain ⟨m, rows, R⟩ := i
  dsimp only at p a hp hn hsum hv hwf ⊢
  generalize x.length = N at hn hsum hv hp ⊢
  have h1 : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  by_cases hnil : rows = []
  · subst hnil
    have : (bitEncode (certOf (m, [], R) p a)).length = 3 := by
      simp only [certOf, ↓reduceIte]
      rfl
    omega
  -- the number of consumers times the number of items is at most `N`
  have hnm : rows.length * m ≤ N := by
    have : (rows.map List.length).sum = rows.length * m := by
      rw [List.map_congr_left (g := fun _ => m) (fun row hrow => hwf row hrow), List.map_const',
        List.sum_replicate, smul_eq_mul]
    omega
  have hn1 : 1 ≤ rows.length := List.length_pos_iff.mpr hnil
  have hm : m ≤ N := le_trans (Nat.le_mul_of_pos_left m hn1) hnm
  have hsz {a b k : ℕ} (h : a ≤ b) (hb : b < 2 ^ k) : a.size ≤ k :=
    Nat.size_le.mpr (lt_of_le_of_lt h hb)
  have hK2 : 2 ^ (N + 1) < 2 ^ (2 * N + 3) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hK3 : 2 ^ (N + 1) + 2 ^ (N + 1) < 2 ^ (2 * N + 3) := by
    have : 2 ^ (N + 2) < 2 ^ (2 * N + 3) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [pow_succ] at this
    omega
  -- the utility level of a consumer is below `2 ^ (N + 1)`
  have hu (c : Fin rows.length) :
      (a c).elim 0 (fun j => (rows.get c).getD j 0 - p j) < 2 ^ (N + 1) := by
    cases a c with
    | none => exact Nat.two_pow_pos _
    | some j =>
      have := hv c j
      simp only [Option.elim]
      omega
  -- the payment of a consumer is at most `2 ^ (N + 1)`
  have hq (c : Fin rows.length) : (a c).elim 0 p ≤ 2 ^ (N + 1) := by
    cases a c with
    | none => exact Nat.zero_le _
    | some j => exact hp j
  have hP : (bitEncode (List.ofFn p)).length ≤ m * (2 * (2 * N + 3) + 1) := by
    have h := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le (List.ofFn p)
      (2 * N + 3) (fun y hy => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
        exact hsz (hp j) hK2)
    simpa using h
  have hQ : (bitEncode (List.ofFn fun c => (a c).elim 0 p)).length ≤
      rows.length * (2 * (2 * N + 3) + 1) := by
    have h := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le
      (List.ofFn fun c => (a c).elim 0 p) (2 * N + 3) (fun y hy => by
        obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hy
        exact hsz (hq c) hK2)
    simpa using h
  have hS : (bitEncode (List.ofFn fun c => (a c).elim 0 p).sum).length ≤ 2 * N + 3 := by
    rw [BinaryNatEncoding.length_bitEncode]
    refine hsz (b := rows.length * 2 ^ (N + 1)) ?_ ?_
    · rw [List.sum_ofFn]
      calc ∑ c, (a c).elim 0 p ≤ ∑ _c : Fin rows.length, 2 ^ (N + 1) :=
            Finset.sum_le_sum fun c _ => hq c
        _ = rows.length * 2 ^ (N + 1) := by simp
    · calc rows.length * 2 ^ (N + 1) < 2 ^ N * 2 ^ (N + 1) :=
            Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt hn Nat.lt_two_pow_self)
              (Nat.two_pow_pos _)
        _ = 2 ^ (2 * N + 1) := by rw [← pow_add]; ring_nf
        _ ≤ 2 ^ (2 * N + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hC : (bitEncode (List.ofFn fun c : Fin rows.length => ((a c).isSome,
      (a c).elim 0 (fun j => (j : ℕ)), (a c).elim 0 (fun j => (rows.get c).getD j 0 - p j),
      List.ofFn fun j => p j + (a c).elim 0 (fun j => (rows.get c).getD j 0 - p j)))).length ≤
      rows.length * (2 * (4 * (2 * N + 3) + 5 + m * (2 * (2 * N + 3) + 1)) + 1) := by
    rw [length_bitEncode_list]
    calc _ ≤ (List.map (fun a => 2 * (bitEncode a).length + 1) (List.ofFn fun c : Fin rows.length =>
          ((a c).isSome, (a c).elim 0 (fun j => (j : ℕ)),
            (a c).elim 0 (fun j => (rows.get c).getD j 0 - p j),
            List.ofFn fun j => p j + (a c).elim 0 (fun j => (rows.get c).getD j 0 - p j)))).length •
          (2 * (4 * (2 * N + 3) + 5 + m * (2 * (2 * N + 3) + 1)) + 1) := by
          refine List.sum_le_length_nsmul _ _ fun y hy => ?_
          obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
          obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hy'
          rw [length_bitEncode_pair, length_bitEncode_pair, length_bitEncode_pair,
            BinaryNatEncoding.length_bitEncode, BinaryNatEncoding.length_bitEncode]
          have hb1 : (bitEncode (a c).isSome).length = 1 := rfl
          have hj : ((a c).elim 0 fun j => (j : ℕ)).size ≤ 2 * N + 3 := by
            refine hsz (b := N) ?_ (lt_of_lt_of_le Nat.lt_two_pow_self
              (Nat.pow_le_pow_right (by norm_num) (by omega)))
            cases a c with
            | none => exact Nat.zero_le _
            | some j => exact le_trans j.2.le hm
          have hu' : ((a c).elim 0 fun j => (rows.get c).getD j 0 - p j).size ≤ 2 * N + 3 :=
            hsz le_rfl (lt_trans (hu c) hK2)
          have hts : (bitEncode (List.ofFn fun j => p j +
              (a c).elim 0 (fun j => (rows.get c).getD j 0 - p j))).length ≤
              m * (2 * (2 * N + 3) + 1) := by
            have h := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le
              (List.ofFn fun j => p j + (a c).elim 0 (fun j => (rows.get c).getD j 0 - p j))
              (2 * N + 3) (fun y hy => by
                obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
                exact hsz (b := 2 ^ (N + 1) + 2 ^ (N + 1))
                  (Nat.add_le_add (hp j) (hu c).le) hK3)
            simpa using h
          omega
      _ = _ := by simp
  simp only [certOf, hnil, ↓reduceIte]
  rw [length_bitEncode_pair, length_bitEncode_pair, length_bitEncode_pair]
  have hA : 2 * (m * (2 * (2 * N + 3) + 1)) ≤ 2 * (N * (4 * N + 7)) := by
    have := Nat.mul_le_mul_right (2 * (2 * N + 3) + 1) hm
    nlinarith
  have hB : 2 * (rows.length * (2 * (2 * N + 3) + 1)) ≤ 2 * (N * (4 * N + 7)) := by
    have := Nat.mul_le_mul_right (2 * (2 * N + 3) + 1) hn
    nlinarith
  have hD : rows.length * (2 * (4 * (2 * N + 3) + 5 + m * (2 * (2 * N + 3) + 1)) + 1) ≤
      N * (16 * N + 35) + 2 * N * (4 * N + 7) := by
    have h₁ := Nat.mul_le_mul_right (16 * N + 35) hn
    have h₂ := Nat.mul_le_mul_right (2 * (4 * N + 7)) hnm
    nlinarith
  nlinarith

/-! ### Membership in NP -/

/-- **ENVY-FREE PRICING for unit-demand consumers with unlimited supply belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem envyFreePricing_mem_NP :
    envyFreePricingDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := EnvyFreePricingInstance) x with
  | none =>
    simp [envyFreePricingDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [envyFreePricingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hwf, p, a, hd, hrev⟩
      have hcap := capped (fun c j => (valuation_lt hx c j).le) hd
      refine ⟨bitEncode (certOf i (fun j => min (p j) (2 ^ (x.length + 1))) a), ?_, ?_⟩
      · simpa using length_certOf_le hx hwf (fun j => min_le_right _ _) a
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        refine check_complete hwf (fun c => (hcap c).1) ?_
        calc i.2.2 ≤ ∑ c, (a c).elim 0 p := hrev
          _ = _ := Finset.sum_congr rfl fun c _ => (hcap c).2.symm
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some T =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.EnvyFreePricingUnitDemand
