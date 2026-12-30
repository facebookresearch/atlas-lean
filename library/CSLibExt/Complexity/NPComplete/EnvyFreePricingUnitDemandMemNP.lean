/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EnvyFreePricingUnitDemandDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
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
* `checkPoly`: the decoded-input tests pair each consumer's certificate with its valuations and
  payment. They read prices by index and sum the payments on every successful decoding.
* `envyFreePricing_mem_NP`: ENVY-FREE PRICING for unit-demand consumers with unlimited supply
  belongs to NP.

The layout follows `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EnvyFreePricingUnitDemand

open MetaMathlibExt BitstringEncoding DecodedInputTests
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_bool
  length_bitEncode_list_le)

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

/-! ### Polynomial-time checks on decoded certificates -/

variable {α : Type} [encα : BitstringEncoding α]

private theorem checksBuys {c : α → ConsumerCert} (hc : Reads c) :
    Checks (fun x => (c x).1 = true) := by
  obtain ⟨_, hp, hd⟩ := hc.fst
  exact ⟨_, polyHead hp, fun h => by rw [bool_eq_of_decode (hd h), List.headD_cons]⟩

private theorem checksConsumer {prices row : α → List ℕ} {c : α → ConsumerCert}
    (hp : Reads prices) (hr : Reads row) (hc : Reads c) :
    Checks (fun x => consumerOk (prices x) (row x) (c x) = true) := by
  have hj := hc.snd.fst
  have hu := hc.snd.snd.fst
  have ht := hc.snd.snd.snd
  have hb := checksBuys hc
  simp only [consumerOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, ite_eq_iff']
  refine Checks.and (Checks.and ?_ ?_) ?_
  · have pricesOk := BusRouting.Reads.zip hp ht (p := fun x p t => p + (c x).2.2.1 = t)
      (Checks.eq (Decoded.Reads.add Reads.self.snd.fst hu.lift) Reads.self.snd.snd)
    simpa only [List.forall₂_iff_zip, Prod.forall] using! pricesOk
  · have valuesOk := BusRouting.Reads.zip hr ht (p := fun _ v t => v ≤ t)
      (Decoded.Reads.le Reads.self.snd.fst Reads.self.snd.snd)
    simpa only [List.forall₂_iff_zip, Prod.forall] using! valuesOk
  · exact (hb.imp (Checks.and (Decoded.Reads.ltLen hj hr)
      (Checks.eq (Decoded.Reads.getD hr hj 0) (Decoded.Reads.getD ht hj 0)))).and
        (hb.not.imp (Checks.eq hu (Reads.const 0)))

private theorem checksPaid {prices : α → List ℕ} {c : α → ConsumerCert} {q : α → ℕ}
    (hp : Reads prices) (hc : Reads c) (hq : Reads q) :
    Checks (fun x => paidOk (prices x) (c x) (q x) = true) := by
  have hb := checksBuys hc
  simp only [paidOk, ite_eq_iff', decide_eq_true_eq]
  exact (hb.imp (Checks.eq hq (Decoded.Reads.getD hp hc.snd.fst 0))).and
    (hb.not.imp (Checks.eq hq (Reads.const 0)))

private theorem checkPoly :
    Checks (fun z : EnvyFreePricingInstance × Certificate => check z.1 z.2 = true) := by
  have h := Reads.self (α := EnvyFreePricingInstance × Certificate)
  have rows := h.fst.snd.fst
  have prices := h.snd.fst
  have revenue := h.snd.snd.fst
  have payments := h.snd.snd.snd.fst
  have certs := h.snd.snd.snd.snd
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine Checks.and (Checks.and (Checks.and (Checks.and ?_ ?_) ?_)
    (Checks.eq (Decoded.Reads.total payments) revenue)) (Decoded.Reads.le h.fst.snd.snd revenue)
  · apply Checks.all rows
    exact Checks.lengthEq Reads.self.snd h.fst.fst.lift
  · have consumersOk := BusRouting.Reads.zip rows certs
      (p := fun z row c => consumerOk z.2.1 row c = true)
      (checksConsumer prices.lift Reads.self.snd.fst Reads.self.snd.snd)
    simpa only [List.forall₂_iff_zip, Prod.forall] using! consumersOk
  · have paymentsOk := BusRouting.Reads.zip certs payments
      (p := fun z c q => paidOk z.2.1 c q = true)
      (checksPaid prices.lift Reads.self.snd.fst Reads.self.snd.snd)
    simpa only [List.forall₂_iff_zip, Prod.forall] using! paymentsOk

/-! ### The certificate is short -/

/-- If a bit string `x` decodes as an instance, the number of consumers and the total number of
valuations are at most `|x|`, and every valuation has at most `|x| + 1` bits. -/
private theorem decode_bounds {x : List Bool} {i : EnvyFreePricingInstance}
    (hx : bitDecode x = some i) :
    i.2.1.length ≤ x.length ∧ (i.2.1.map List.length).sum ≤ x.length ∧
      ∀ row ∈ i.2.1, ∀ v ∈ row, v.size ≤ x.length + 1 := by
  have hR := (decode_pair_fields (decode_pair_fields hx).2).1
  have hlen : (firstFrame (afterFrame x)).length ≤ x.length := by
    have := length_frames (afterFrame x)
    have := length_afterFrame_le x
    omega
  refine ⟨decoded_middle_list_length_le hx,
    (sum_le_of_decode List.length (fun _ _ hb => decoded_list_length_le hb) hR).trans hlen, ?_⟩
  have hs := sum_le_of_decode (fun row : List ℕ => (row.map fun v => v.size - 1).sum)
    (fun b row hb => sum_le_of_decode (fun v => v.size - 1) (fun c v hc => by
      have h := MinimumEquivalentDigraph.size_decodeNat_le c
      rw [Option.some.inj hc] at h
      omega) hb) hR
  intro row hrow v hv
  have h₁ : v.size - 1 ≤ (row.map fun v => v.size - 1).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hv)
  have h₂ : (row.map fun v => v.size - 1).sum ≤
      (i.2.1.map fun row => (row.map fun v => v.size - 1).sum).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hrow)
  exact Nat.sub_le_iff_le_add.mp (h₁.trans (h₂.trans (hs.trans hlen)))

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
    refine le_trans (length_bitEncode_list_le
      (m := 4 * (2 * N + 3) + 5 + m * (2 * (2 * N + 3) + 1)) ?_) (by simp)
    intro y hy
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hy
    simp only [length_bitEncode_prod, length_bitEncode_bool, BinaryNatEncoding.length_bitEncode]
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
  simp only [certOf, hnil, ↓reduceIte, length_bitEncode_prod]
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
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hi : PolyDecodable EnvyFreePricingInstance :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list hl) hn)
  have hr : PolyDecodable ConsumerCert :=
    polyDecodable_prod polyDecodable_bool (polyDecodable_prod hn (polyDecodable_prod hn hl))
  have hc : PolyDecodable Certificate := polyDecodable_prod hl
    (polyDecodable_prod hn (polyDecodable_prod hl (polyDecodable_list hr)))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ EnvyFreePricingFeasible i)
    (check := fun i c => check i c = true) hi hc (Polynomial.C 100 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) checkPoly (fun _ _ h => check_sound h) ?_
  · cases hx : bitDecode (α := EnvyFreePricingInstance) x <;> simp [envyFreePricingDec, hx]
  · rintro x i hx ⟨hwf, p, a, hd, hrev⟩
    have hcap := capped (fun c j => (valuation_lt hx c j).le) hd
    refine ⟨certOf i (fun j => min (p j) (2 ^ (x.length + 1))) a,
      check_complete hwf (fun c => (hcap c).1) ?_, ?_⟩
    · calc i.2.2 ≤ ∑ c, (a c).elim 0 p := hrev
        _ = _ := Finset.sum_congr rfl fun c _ => (hcap c).2.symm
    · simpa using length_certOf_le hx hwf (fun j => min_le_right _ _) a

end MetaMathlibExt.Complexity.NPComplete.EnvyFreePricingUnitDemand
