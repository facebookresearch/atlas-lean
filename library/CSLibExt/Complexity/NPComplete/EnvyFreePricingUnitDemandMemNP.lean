/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EnvyFreePricingUnitDemandDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# ENVY-FREE PRICING for unit-demand consumers with unlimited supply belongs to NP

A certificate lists prices and consumer choices, with missing entries read as zero. The verifier
checks that every valuation row `v` has the declared length `m`. For the chosen index `j`, it
checks `pⱼ ≤ v(j)` and `v(k) + pⱼ ≤ v(j) + pₖ` for every `k < m`. These are the demand conditions
without integer subtraction. An index past the end of the row means no purchase: its valuation
is zero, so the first test forces its payment to be zero too. The verifier compares the sum of
the payments with the revenue bound. Its loops use the actual row counts and lengths, not the
possibly much larger item count declared by a malformed instance.

For a well-formed instance of canonical encoded length `N`, every valuation is below `2 ^ N`.
Given prices and an envy-free allocation meeting the revenue bound, `capped` shows that capping
prices at `2 ^ N` keeps this allocation envy-free and preserves each payment. With these prices,
`certOf` constructs a passing certificate of at most `10 (N + 1)²` bits. It omits the prices if
there are no consumers, since then no row witnesses the number of items. `mem_NP_of_polyRaw`
handles decoding and canonicalization for the polynomial-time test `check`.

The layout follows `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EnvyFreePricingUnitDemand

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded instances -/

/-- Lists of prices and consumer choices, both read with default zero. -/
private abbrev Certificate := List ℕ × List ℕ

/-- Check that the chosen index `j` gives nonnegative utility at least as large as that of
any item in the valuation row, reading out-of-range prices and valuations as zero. -/
private def consumerOk (prices row : List ℕ) (j : ℕ) : Bool :=
  decide (prices.getD j 0 ≤ row.getD j 0) &&
    (List.range row.length).all fun k =>
      decide (row.getD k 0 + prices.getD j 0 ≤ row.getD j 0 + prices.getD k 0)

/-- Check the row lengths, the demand conditions at every consumer's choice and the revenue
bound against the sum of the chosen prices. Missing choices and prices default to zero. -/
private def check (i : EnvyFreePricingInstance) (T : Certificate) : Bool :=
  i.2.1.all (fun row => decide (row.length = i.1)) &&
    (List.range i.2.1.length).all (fun c => consumerOk T.1 (i.2.1.getD c []) (T.2.getD c 0)) &&
    decide (i.2.2 ≤ ((List.range i.2.1.length).map fun c => T.1.getD (T.2.getD c 0) 0).sum)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem checkPoly :
    PolyRaw (fun z : EnvyFreePricingInstance × Certificate => check z.1 z.2) := by
  unfold check consumerOk
  fun_prop

private theorem check_iff (i : EnvyFreePricingInstance) (T : Certificate) :
    check i T = true ↔ WellFormed i ∧
      (∀ c : Fin i.2.1.length, consumerOk T.1 (i.2.1.get c) (T.2.getD c 0) = true) ∧
      i.2.2 ≤ ∑ c : Fin i.2.1.length, T.1.getD (T.2.getD c 0) 0 := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range,
    and_assoc, WellFormed, Fin.forall_iff, List.get_eq_getElem]
  rw [← List.map_coe_finRange_eq_range, List.map_map, Fin.sum_univ_def]
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  exact forall_congr' fun c => forall_congr' fun hc => by rw [List.getD_eq_getElem _ _ hc]

/-- **Soundness.** A passing certificate gives a well-formed instance with prices and an envy-free
allocation whose revenue is at least the bound. -/
private theorem check_sound {i : EnvyFreePricingInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ EnvyFreePricingFeasible i := by
  obtain ⟨hwf, hcons, hrev⟩ := (check_iff i T).mp h
  let p : Fin i.1 → ℕ := fun j => T.1.getD j 0
  let a : Fin i.2.1.length → Option (Fin i.1) := fun c =>
    if hj : T.2.getD c 0 < i.1 then some ⟨_, hj⟩ else none
  have key (c : Fin i.2.1.length) : InDemandSet (i.2.1.get c) p (a c) ∧
      (a c).elim 0 p = T.1.getD (T.2.getD c 0) 0 := by
    have hc := hcons c
    have hrow := hwf _ (List.get_mem _ c)
    simp only [consumerOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      hrow] at hc
    obtain ⟨hpay, hbest⟩ := hc
    dsimp only [a, p]
    split
    · refine ⟨⟨?_, fun k => ?_⟩, rfl⟩
      · simp only [utility]
        omega
      · have := hbest k k.isLt
        simp only [utility]
        omega
    · have hz := List.getD_eq_default (i.2.1.get c) 0 (n := T.2.getD c 0) (by omega)
      refine ⟨fun k => ?_, ?_⟩
      · have := hbest k k.isLt
        simp only [utility]
        omega
      · simp only [Option.elim]
        omega
  exact ⟨hwf, p, a, fun c => (key c).1,
    hrev.trans_eq (Finset.sum_congr rfl fun c _ => (key c).2.symm)⟩

/-! ### The certificate of prices and an allocation -/

/-- Encode prices and an allocation using the item count for no purchase and omitting the
prices when there are no consumers. -/
private def certOf (i : EnvyFreePricingInstance) (p : Fin i.1 → ℕ)
    (a : Fin i.2.1.length → Option (Fin i.1)) : Certificate :=
  (if i.2.1 = [] then [] else List.ofFn p, List.ofFn fun c => (a c).elim i.1 Fin.val)

/-- **Completeness.** Prices and an envy-free allocation of a well-formed instance whose revenue
is at least the bound give a passing certificate. -/
private theorem check_complete {i : EnvyFreePricingInstance} (hwf : WellFormed i)
    {p : Fin i.1 → ℕ} {a : Fin i.2.1.length → Option (Fin i.1)}
    (hd : ∀ c, InDemandSet (i.2.1.get c) p (a c)) (hrev : i.2.2 ≤ ∑ c, (a c).elim 0 p) :
    check i (certOf i p a) = true := by
  have key (c : Fin i.2.1.length) :
      consumerOk (certOf i p a).1 (i.2.1.get c) ((certOf i p a).2.getD c 0) = true ∧
        (a c).elim 0 p = (certOf i p a).1.getD ((certOf i p a).2.getD c 0) 0 := by
    have hne : i.2.1 ≠ [] := List.length_pos_iff.mp (Nat.zero_lt_of_lt c.isLt)
    have hrow := hwf _ (List.get_mem _ c)
    have hc := hd c
    have hchoice : (certOf i p a).2.getD c 0 = (a c).elim i.1 Fin.val := by simp [certOf]
    have hprice (j : Fin i.1) : (certOf i p a).1.getD j 0 = p j := by simp [certOf, hne]
    rw [hchoice]
    simp only [consumerOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, hrow]
    cases ha : a c with
    | none =>
      rw [ha] at hc
      have hz : (certOf i p a).1.getD i.1 0 = 0 :=
        List.getD_eq_default _ _ (by simp [certOf, hne])
      simp only [Option.elim, hz, List.getD_eq_default _ _ hrow.le, and_true]
      refine ⟨le_rfl, fun k hk => ?_⟩
      have := hc ⟨k, hk⟩
      simp only [utility] at this
      rw [hprice ⟨k, hk⟩]
      omega
    | some j =>
      rw [ha] at hc
      obtain ⟨hpay, hbest⟩ := hc
      simp only [Option.elim, hprice j, and_true]
      refine ⟨?_, fun k hk => ?_⟩
      · simp only [utility] at hpay
        omega
      · have := hbest ⟨k, hk⟩
        simp only [utility] at this
        rw [hprice ⟨k, hk⟩]
        omega
  exact (check_iff _ _).mpr ⟨hwf, fun c => (key c).1,
    hrev.trans_eq (Finset.sum_congr rfl fun c _ => (key c).2)⟩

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

/-! ### Encoded length of the constructed witness -/

open PolyRaw (length_encode_fst_le length_encode_snd_le length_encode_mem_le
  length_le_encode_list length_encode_list_le length_encode_nat_mono)

/-- For any instance of canonical encoded length `N`, every entry of a consumer's valuation
row, read as zero past the end, is below `2 ^ N`. -/
private theorem valuation_lt (i : EnvyFreePricingInstance) (c : Fin i.2.1.length) (j : ℕ) :
    (i.2.1.get c).getD j 0 < 2 ^ (bitEncode i).length := by
  have h := PolyRaw.length_encode_getD_le (i.2.1.get c) j 0
  rw [BinaryNatEncoding.length_bitEncode, BinaryNatEncoding.length_bitEncode, Nat.size_zero,
    Nat.add_zero] at h
  exact Nat.size_le.mp (h.trans ((length_encode_mem_le (List.get_mem _ _)).trans
    ((length_encode_fst_le i.2).trans (length_encode_snd_le i))))

/-- For a well-formed instance of canonical encoded length `N`, prices at most `2 ^ N` and
any allocation, the certificate constructed by `certOf` uses at most `10 (N + 1)²` bits. -/
private theorem length_certOf_le {i : EnvyFreePricingInstance} (hwf : WellFormed i)
    {p : Fin i.1 → ℕ} (hp : ∀ j, p j ≤ 2 ^ (bitEncode i).length)
    (a : Fin i.2.1.length → Option (Fin i.1)) :
    (bitEncode (certOf i p a)).length ≤ 10 * ((bitEncode i).length + 1) ^ 2 := by
  let N := (bitEncode i).length
  have hrows := (length_encode_fst_le i.2).trans (length_encode_snd_le i)
  have hn := (length_le_encode_list i.2.1).trans hrows
  have hprices : (bitEncode (certOf i p a).1).length ≤ N * (2 * (N + 1) + 1) := by
    simp only [certOf]
    split
    · exact Nat.zero_le _
    rename_i hnil
    obtain ⟨row, hrow⟩ := List.exists_mem_of_ne_nil _ hnil
    have hm := (length_le_encode_list row).trans ((length_encode_mem_le hrow).trans hrows)
    rw [hwf _ hrow] at hm
    refine (length_encode_list_le _ (N + 1) ?_).trans (Nat.mul_le_mul_right _ (by simpa using hm))
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    refine (length_encode_nat_mono (hp j)).trans ?_
    rw [BinaryNatEncoding.length_bitEncode, Nat.size_pow]
  have hchoices : (bitEncode (certOf i p a).2).length ≤ N * (2 * N + 1) := by
    simp only [certOf]
    refine (length_encode_list_le _ N ?_).trans (Nat.mul_le_mul_right _ (by simpa using hn))
    intro x hx
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hx
    refine (length_encode_nat_mono (b := i.1) ?_).trans (length_encode_fst_le i)
    cases a c with
    | none => exact le_rfl
    | some j => exact j.isLt.le
  rw [PolyRaw.length_encode_prod]
  change _ ≤ 10 * (N + 1) ^ 2
  nlinarith only [hprices, hchoices]

/-! ### Membership in NP -/

/-- **ENVY-FREE PRICING for unit-demand consumers with unlimited supply belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem envyFreePricing_mem_NP :
    envyFreePricingDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list cn
  have dl := polyDecodable_list dn
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cl) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dl) dn))
    (polyCanonical_prod cl cl) (polyDecodable_prod dl dl)
    (P := fun i => WellFormed i ∧ EnvyFreePricingFeasible i)
    (fun x => ?_) checkPoly (fun _ _ h => check_sound h)
    (Polynomial.C 10 * (Polynomial.X + 1) ^ 2) ?_
  · cases hx : bitDecode (α := EnvyFreePricingInstance) x <;> simp [envyFreePricingDec, hx]
  · rintro i ⟨hwf, p, a, hd, hrev⟩
    have hcap := capped (fun c j => (valuation_lt i c j).le) hd
    refine ⟨certOf i (fun j => min (p j) (2 ^ (bitEncode i).length)) a,
      check_complete hwf (fun c => (hcap c).1) ?_, ?_⟩
    · exact hrev.trans_eq (Finset.sum_congr rfl fun c _ => (hcap c).2.symm)
    · simpa using length_certOf_le hwf (fun j => min_le_right _ _) a

end MetaMathlibExt.Complexity.NPComplete.EnvyFreePricingUnitDemand
