/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumCardinalityKeyDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Databases.ClosureCertificates

/-!
# MINIMUM CARDINALITY KEY belongs to NP

This module proves `minimumCardinalityKey_mem_NP`: the decision problem MINIMUM CARDINALITY KEY
belongs to NP.

A certificate for an instance with `n` attributes, dependencies `F` and bound `M` is a list `C` of
pairs of an attribute and a rank. The check `check` asks that the instance is well formed, that at
least `n - M` distinct attributes are listed in `C`, and that each pair `(c, r)` of `C` has a
dependency of `F` with `c` on its right side for which every pair of `C` with an attribute of the
left side has a rank below `r`. The attributes that `C` does not list are then a key.

* `check_sound`: a passing certificate gives a well-formed instance with a key of at most `M`
  attributes.
* `check_complete`: a well-formed instance with a key of at most `M` attributes has an accepted
  certificate of at most `2 |x|²` bits, where `x` is the canonical encoding of the instance. The
  certificate that the proof builds lists the attributes outside the key with the ranks of a ranking
  of the attribute closure of the key (`Cslib.Databases.exists_attrClosure_rank`).
* `minimumCardinalityKey_mem_NP`: MINIMUM CARDINALITY KEY belongs to NP, by
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` applied to `check`.

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCardinalityKey

open MetaMathlibExt BitstringEncoding Cslib.Databases
open Cslib.Complexity.PolynomialEncoding FrameLoop Cslib.Complexity.PolyTimeKit

/-- The check of a certificate against a decoded instance `(n, F, M)`: the instance is well formed,
at least `n - M` distinct attributes are listed in `C`, and each pair `q` of `C` has a dependency
of `F` with the attribute of `q` on its right side for which every pair of `C` with an attribute of
the left side has a smaller rank than `q`. -/
private def check : MinimumCardinalityKeyInstance → List (ℕ × ℕ) → Bool
  | (n, F, M), C =>
    (F.all fun p => p.1.all (fun a => decide (a < n)) && p.2.all fun a => decide (a < n)) &&
      decide (0 < M) && !decide ((C.map fun q => q.1).dedup.length + M < n) &&
      C.all fun q => F.any fun p => decide (q.1 ∈ p.2) && p.1.all fun a =>
        C.all fun t => !decide (t.1 = a) || decide (t.2 < q.2)

private theorem check_eq_true {n : ℕ} {F : List (List ℕ × List ℕ)} {M : ℕ} {C : List (ℕ × ℕ)} :
    check (n, F, M) C = true ↔ WellFormed (n, F, M) ∧ n ≤ (C.map fun q => q.1).dedup.length + M ∧
      ∀ q ∈ C, ∃ p ∈ F, q.1 ∈ p.2 ∧ ∀ a ∈ p.1, ∀ t ∈ C, t.1 = a → t.2 < q.2 := by
  simp only [check, WellFormed, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    and_assoc, imp_iff_not_or]

/-- **Soundness.** A passing certificate gives a well-formed instance with a key of at most `M`
attributes. -/
private theorem check_sound {n : ℕ} {F : List (List ℕ × List ℕ)} {M : ℕ} {C : List (ℕ × ℕ)}
    (h : check (n, F, M) C = true) :
    WellFormed (n, F, M) ∧ MinimumCardinalityKeyFeasible (n, F, M) := by
  obtain ⟨hw, hcard, hC⟩ := check_eq_true.mp h
  refine ⟨hw, (attrs n (C.map fun q => q.1))ᶜ, ?_, isSuperkey_iff_attrClosure.mpr
    (Finset.eq_univ_iff_forall.mpr fun x => ?_)⟩
  · -- at least `n - M` attributes are listed in `C`
    have hle : (C.map fun q => q.1).dedup.length ≤ (attrs n (C.map fun q => q.1)).card := by
      rw [← List.card_toFinset, ← Finset.card_map Fin.valEmbedding]
      refine Finset.card_le_card fun a ha => ?_
      have ha' := List.mem_toFinset.mp ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha'
      obtain ⟨p, hp, hqp, -⟩ := hC q hq
      exact Finset.mem_map.mpr ⟨⟨q.1, (hw.1 p hp).2 _ hqp⟩, by simpa [attrs] using ha', rfl⟩
    rw [Finset.card_compl, Fintype.card_fin]
    dsimp only
    omega
  · -- the pairs of `C` form a ranked derivation from the attributes that `C` does not list
    by_cases hx : (x : ℕ) ∈ C.map fun q => q.1
    · obtain ⟨⟨_, k⟩, hq, rfl⟩ := List.mem_map.mp hx
      refine mem_attrClosure_of_ranked (R := fun (a : Fin n) k => ((a : ℕ), k) ∈ C)
        (fun a k ha => ?_) hq
      obtain ⟨p, hp, hap, hl⟩ := hC _ ha
      refine ⟨⟨attrs n p.1, attrs n p.2⟩, List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩),
        by simpa [attrs] using hap, fun b hb => ?_⟩
      by_cases hbC : ∃ r, ((b : ℕ), r) ∈ C
      · obtain ⟨r, hr⟩ := hbC
        exact Or.inr ⟨r, hl b (by simpa [attrs] using hb) _ hr rfl, hr⟩
      · exact Or.inl (by simpa [attrs] using hbC)
    · exact subset_attrClosure _ _ (by simpa [attrs] using hx)

/-- **Completeness.** A well-formed instance with a key of at most `M` attributes has an accepted
certificate of at most `2 |x|²` bits, where `x` is the canonical encoding of the instance. -/
private theorem check_complete {n : ℕ} {F : List (List ℕ × List ℕ)} {M : ℕ}
    (hw : WellFormed (n, F, M)) (hf : MinimumCardinalityKeyFeasible (n, F, M)) :
    ∃ C, check (n, F, M) C = true ∧
      (bitEncode C).length ≤ 2 * (bitEncode (n, F, M)).length ^ 2 := by
  classical
  obtain ⟨K, hK, hsk⟩ := hf
  obtain ⟨r, hr₁, hr⟩ := exists_attrClosure_rank (deps (n, F, M)) K
  -- every attribute outside `K` is derived by a dependency from attributes of smaller rank
  have hd : ∀ a : Fin n, a ∉ K →
      ∃ p ∈ F, (a : ℕ) ∈ p.2 ∧ ∀ b : Fin n, (b : ℕ) ∈ p.1 → r b < r a := by
    intro a ha
    obtain ⟨g, hg, hag, hl⟩ :=
      hr a (isSuperkey_iff_attrClosure.mp hsk ▸ Finset.mem_univ a) ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg)
    exact ⟨p, hp, by simpa [attrs] using hag, fun b hb => (hl b (by simpa [attrs] using hb)).2⟩
  -- the certificate lists the attributes outside `K` on right sides, with their ranks
  let g : ℕ → ℕ × ℕ := fun a => (a, if h : a < n then r ⟨a, h⟩ else 0)
  let C := ((F.flatMap Prod.snd).filter fun a => decide (∃ h : a < n, (⟨a, h⟩ : Fin n) ∉ K)).map g
  have hC : ∀ q ∈ C, ∃ a : Fin n, a ∉ K ∧ q = (↑a, r a) := by
    intro q hq
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
    obtain ⟨h, haK⟩ := of_decide_eq_true (List.mem_filter.mp ha).2
    exact ⟨⟨a, h⟩, haK, by simp [g, h]⟩
  refine ⟨C, check_eq_true.mpr ⟨hw, ?_, fun q hq => ?_⟩, ?_⟩
  · -- `C` lists every attribute outside `K`
    have hsub : Kᶜ.map Fin.valEmbedding ⊆ (C.map fun q => q.1).toFinset := by
      intro c hc
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hc
      have haK := Finset.mem_compl.mp ha
      obtain ⟨p, hp, hap, -⟩ := hd a haK
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨g a, List.mem_map.mpr ⟨a, List.mem_filter.mpr
        ⟨List.mem_flatMap.mpr ⟨p, hp, hap⟩, decide_eq_true ⟨a.isLt, haK⟩⟩, rfl⟩, rfl⟩)
    have := Finset.card_le_card hsub
    rw [Finset.card_map, Finset.card_compl, Fintype.card_fin, List.card_toFinset] at this
    dsimp only at hK this
    omega
  · obtain ⟨a, haK, rfl⟩ := hC q hq
    obtain ⟨p, hp, hap, hl⟩ := hd a haK
    refine ⟨p, hp, hap, fun b hb t ht htb => ?_⟩
    obtain ⟨b', -, rfl⟩ := hC t ht
    exact hl b' (by simpa [← htb] using hb)
  · -- each pair of this `C` takes at most `3 b + 1` bits, where `b` is the number of bits of `n`,
    -- and `C` has at most as many pairs as the encoding of `F` has bits
    have hlen : C.length ≤ (bitEncode F).length := by
      refine (List.length_map _).le.trans ((List.length_filter_le _ _).trans ?_)
      rw [List.length_flatMap]
      exact sum_le_of_decode (fun p => p.2.length) (fun _ _ h => decoded_snd_list_length_le h)
        (bitDecode_bitEncode F)
    have hb := length_bitEncode_list_le (l := C) (m := 3 * n.size + 1) fun q hq => by
      obtain ⟨a, -, rfl⟩ := hC q hq
      have h₁ := Nat.size_le_size a.isLt.le
      have h₂ := Nat.size_le_size (hr₁ a)
      rw [Fintype.card_fin] at h₂
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      dsimp only at h₂ ⊢
      omega
    have hL := length_bitEncode_prod (n, F, M)
    have hL' := length_bitEncode_prod (F, M)
    rw [BinaryNatEncoding.length_bitEncode] at hL
    dsimp only at hL hL'
    refine hb.trans ((Nat.mul_le_mul_right _ hlen).trans ?_)
    nlinarith

/-! ### Membership in NP -/

/-- **MINIMUM CARDINALITY KEY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumCardinalityKey_mem_NP :
    minimumCardinalityKeyDec ∈ Cslib.Complexity.NP := by
  classical
  have hV : PolyRaw (fun z : MinimumCardinalityKeyInstance × List (ℕ × ℕ) => check z.1 z.2) := by
    simp only [check]
    fun_prop
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MinimumCardinalityKeyFeasible i)
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hc hc)) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hd hd)) polyDecodable_nat))
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
    (fun x => ?_) hV (fun _ _ => check_sound) (Polynomial.C 2 * Polynomial.X ^ 2)
    fun _ ⟨hw, hf⟩ => by simpa using check_complete hw hf
  cases hx : bitDecode (α := MinimumCardinalityKeyInstance) x <;>
    simp [minimumCardinalityKeyDec, hx]

end MetaMathlibExt.Complexity.NPComplete.MinimumCardinalityKey
