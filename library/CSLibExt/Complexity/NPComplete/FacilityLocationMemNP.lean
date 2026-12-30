/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FacilityLocationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# FACILITY LOCATION belongs to NP

A certificate for an instance with opening costs $o_0, \dots, o_{n-1}$, assignment-cost rows
$D_0, \dots, D_{m-1}$ and budget $B$ is the list $a_0, \dots, a_{m-1}$ of the facilities that
serve the clients. The check `check` asks that every row of $D$ has $n$ entries, that the
certificate has $m$ entries, all below $n$, and that the opening costs of the distinct facilities
in the certificate and the assignment costs $D_{c,a_c}$ sum to at most $B$. Costs are only added,
never enumerated, so the certificate stays short when the costs are large.

* `check_sound`, `exists_check`: a passing certificate gives a well-formed instance with a plan
  within the budget, and a well-formed instance with such a plan has a passing certificate.
* `polyCheck`: the check is polynomial-time.
* `length_encode_certificate_le`: on an instance whose encoding has $N$ bits, a passing
  certificate has an encoding of at most $N (2 N + 1)$ bits.
* `facilityLocation_mem_NP`: FACILITY LOCATION belongs to NP, by
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FacilityLocation

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open FrameLoop (PolyDecodable polyDecodable_nat polyDecodable_prod polyDecodable_list)

/-- The check of a certificate against an instance: for an instance `(o, D, B)` and a list `a`,
the rows of `D` are as long as `o`, the list `a` is as long as `D` with entries below the length
of `o`, and the opening costs of the distinct entries of `a` and the assignment costs sum to at
most `B`. -/
private def check (x : FacilityLocationInstance × List ℕ) : Bool :=
  x.1.2.1.all (fun row => decide (row.length = x.1.1.length)) &&
    decide (x.2.length = x.1.2.1.length) && x.2.all (fun f => decide (f < x.1.1.length)) &&
    decide ((x.2.dedup.map fun f => x.1.1.getD f 0).sum +
      ((List.range x.1.2.1.length).map fun c => (x.1.2.1.getD c []).getD (x.2.getD c 0) 0).sum ≤
        x.1.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyCheck : PolyRaw check := by
  unfold check
  fun_prop

private theorem check_iff {i : FacilityLocationInstance} {a : List ℕ} :
    check (i, a) = true ↔ WellFormed i ∧ a.length = i.2.1.length ∧ (∀ f ∈ a, f < i.1.length) ∧
      (a.dedup.map fun f => i.1.getD f 0).sum +
        ∑ c ∈ Finset.range i.2.1.length, (i.2.1.getD c []).getD (a.getD c 0) 0 ≤ i.2.2 := by
  simp only [check, WellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc]
  rfl

/-- The entries of a list are its values at the positions below its length. -/
private theorem mem_iff_getD {a : List ℕ} {f : ℕ} :
    f ∈ a ↔ ∃ c < a.length, a.getD c 0 = f := by
  rw [List.mem_iff_getElem]
  exact exists_congr fun c => ⟨fun ⟨h, e⟩ => ⟨h, by rw [List.getD_eq_getElem _ _ h, e]⟩,
    fun ⟨h, e⟩ => ⟨h, by rw [← e, List.getD_eq_getElem _ _ h]⟩⟩

/-- **Soundness.** An instance with a passing certificate is well-formed and has a plan within the
budget. -/
private theorem check_sound {i : FacilityLocationInstance} {a : List ℕ}
    (h : check (i, a) = true) : WellFormed i ∧ FacilityLocationFeasible i := by
  obtain ⟨hw, hl, ha, hs⟩ := check_iff.1 h
  have hmem (c : ℕ) (hc : c < i.2.1.length) : a.getD c 0 ∈ a :=
    mem_iff_getD.2 ⟨c, hl ▸ hc, rfl⟩
  exact ⟨hw, a, hl, fun c hc => ha _ (hmem c hc), a.dedup, a.nodup_dedup,
    fun f hf => hl ▸ mem_iff_getD.1 (List.mem_dedup.1 hf),
    fun c hc => List.mem_dedup.2 (hmem c hc), hs⟩

/-- **Completeness.** A well-formed instance with a plan within the budget has a passing
certificate. -/
private theorem exists_check {i : FacilityLocationInstance} (hw : WellFormed i)
    (hf : FacilityLocationFeasible i) : ∃ a : List ℕ, check (i, a) = true := by
  obtain ⟨a, hl, ha, used, hnd, hused, hcov, hs⟩ := hf
  have hmem (f : ℕ) : f ∈ a ↔ ∃ c < i.2.1.length, a.getD c 0 = f := hl ▸ mem_iff_getD
  have hp : a.dedup.Perm used := (List.perm_ext_iff_of_nodup a.nodup_dedup hnd).2 fun f => by
    rw [List.mem_dedup, hmem]
    exact ⟨fun ⟨c, hc, e⟩ => e ▸ hcov c hc, hused f⟩
  refine ⟨a, check_iff.2 ⟨hw, hl, fun f hf => ?_, ?_⟩⟩
  · obtain ⟨c, hc, rfl⟩ := (hmem f).1 hf
    exact ha c hc
  · rwa [(hp.map _).sum_eq]

/-- **The certificate is short.** If a certificate passes the check of an instance whose encoding
has `N` bits, then its encoding has at most `N * (2 * N + 1)` bits. -/
private theorem length_encode_certificate_le {i : FacilityLocationInstance} {a : List ℕ}
    (h : check (i, a) = true) :
    (bitEncode a).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨-, hl, ha, -⟩ := check_iff.1 h
  have hn := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
  have hm := (PolyRaw.length_le_encode_list i.2.1).trans
    ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
  refine (PolyRaw.length_encode_list_le a _ fun f hf => ?_).trans
    (Nat.mul_le_mul_right _ (hl ▸ hm))
  rw [BinaryNatEncoding.length_bitEncode]
  exact (Nat.size_le.2 Nat.lt_two_pow_self).trans ((ha f hf).le.trans hn)

/-- **FACILITY LOCATION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem facilityLocation_mem_NP :
    facilityLocationDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (α := FacilityLocationInstance)
    (P := fun i => WellFormed i ∧ FacilityLocationFeasible i)
    (polyCanonical_prod hc (polyCanonical_prod (polyCanonical_list hc) polyCanonical_nat))
    (polyDecodable_prod hd (polyDecodable_prod (polyDecodable_list hd) polyDecodable_nat)) hc hd
    (fun x => ?_) polyCheck (fun _ _ => check_sound) (Polynomial.X * (2 * Polynomial.X + 1))
    fun i h => ?_
  · cases h : bitDecode (α := FacilityLocationInstance) x <;> simp [facilityLocationDec, h]
  · obtain ⟨a, ha⟩ := exists_check h.1 h.2
    exact ⟨a, ha, by simpa using length_encode_certificate_le ha⟩

end MetaMathlibExt.Complexity.NPComplete.FacilityLocation
