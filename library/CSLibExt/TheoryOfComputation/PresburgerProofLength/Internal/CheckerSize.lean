/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.PresburgerProofLength.Internal.Checker
public import MathlibExt.Computability.BinaryNatEncoding
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.TheoryOfComputation.PresburgerProofLength.Internal.CheckerPolyTime
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The size of a proof as the checker reads it

The list of lines that the checker reads for a proof `p` is at most polynomially longer than the
binary code of `p`.
-/

@[expose] public section

namespace Cslib.Logic.PresburgerProofLength.Internal

open FirstOrder FirstOrder.Language
open MetaMathlibExt MetaMathlibExt.BitstringEncoding Computability
open Cslib.Logic.FischerRabinWanted Cslib.Logic.PresburgerProofLengthWanted
open Cslib.Complexity.PolynomialEncoding.PolyRaw

/-! ### Lengths of codes -/

private theorem length_encNat (n : ℕ) : 2 * n.size + 1 ≤ (encNat n).length := by
  have h : n.size ≤ ((Nat.toDigits 2 n).map (· == '1')).length := by
    rw [digits_eq]
    split_ifs with h
    · simp [h]
    · rw [List.length_reverse, ← BinaryNatEncoding.length_bitEncode, encode_nat]
  simp only [encNat, List.length_append, List.length_replicate, List.length_singleton]
  omega

private theorem length_le_flatMap {β γ : Type*} {f : β → List γ} {l : List β} {x : β}
    (hx : x ∈ l) : (f x).length ≤ (l.flatMap f).length := by
  rw [List.length_flatMap]
  exact List.single_le_sum (by simp) _ (List.mem_map_of_mem hx)

private theorem length_le_length_flatMap {β γ : Type*} {f : β → List γ} {l : List β}
    (h : ∀ x ∈ l, 1 ≤ (f x).length) : l.length ≤ (l.flatMap f).length := by
  rw [List.length_flatMap]
  simpa using List.length_le_sum_of_one_le (l.map fun x => (f x).length) (by simpa using h)

/-! ### Symbols -/

/- The symbol has a tag up to `8` and at most `M` bound variables in scope, and its two numbers have
no more binary digits than its code. -/
private def Small (M : ℕ) (t : Tok) : Prop :=
  t.1 ≤ 8 ∧ t.2.1.size ≤ (bits t).length ∧ t.2.2.1.size ≤ (bits t).length ∧ t.2.2.2 ≤ M

private theorem one_le_bits (t : Tok) : 1 ≤ (bits t).length := by
  unfold bits
  split_ifs <;> simp

private theorem small_tokT {M n : ℕ} (hn : n ≤ M) (t : RawLang.Term (ℕ ⊕ Fin n)) :
    ∀ y ∈ tokT t, Small M y := by
  induction t with
  | var x =>
    rcases x with x | i
    · have := length_encNat x
      simp [tokT, Small, bits, hn]
      omega
    · have := length_encNat (n - 1 - i.val)
      simp [tokT, Small, bits, hn]
      omega
  | @func k c ts ih =>
    rw [tokT, List.forall_mem_cons, List.forall_mem_flatMap]
    refine ⟨?_, fun i _ => ih i⟩
    have h1 := length_encNat k
    have h2 := length_encNat c
    simp [Small, bits]
    omega

private theorem small_tokF {M : ℕ} {n : ℕ} (φ : RawLang.BoundedFormula ℕ n) :
    n + (encodeExtendedFormula rawCode rawCode φ).length ≤ M → ∀ y ∈ tokF φ, Small M y := by
  induction φ with
  | falsum => intro h; simp [tokF, Small, bits]; omega
  | equal s t =>
    intro h
    rw [tokF, List.forall_mem_cons, List.forall_mem_append]
    simp only [encodeExtendedFormula, List.length_append] at h
    refine ⟨?_, small_tokT (by omega) s, small_tokT (by omega) t⟩
    simp [Small, bits]
    omega
  | @rel n k r ts =>
    intro h
    rw [tokF, List.forall_mem_cons, List.forall_mem_flatMap]
    refine ⟨?_, fun i _ => small_tokT (by omega) (ts i)⟩
    have h1 := length_encNat k
    have h2 := length_encNat r
    simp [Small, bits]
    omega
  | imp φ ψ hφ hψ =>
    intro h
    rw [tokF, List.forall_mem_cons, List.forall_mem_append]
    simp only [encodeExtendedFormula, List.length_append] at h
    refine ⟨?_, hφ (by omega), hψ (by omega)⟩
    simp [Small, bits]
    omega
  | all φ ih =>
    intro h
    rw [tokF, List.forall_mem_cons]
    simp only [encodeExtendedFormula, List.length_append, List.length_cons, List.length_nil] at h
    refine ⟨?_, ih (by omega)⟩
    simp [Small, bits]
    omega

/- A list of small symbols has a short encoding. -/
private theorem length_encode_toks {M : ℕ} {u : List Tok} (h : ∀ y ∈ u, Small M y)
    (hM : (u.flatMap bits).length ≤ M) : (bitEncode u).length ≤ M * (10 * M + 25) := by
  have h1 : ∀ y ∈ u, (bitEncode y).length ≤ 5 * M + 12 := by
    intro y hy
    obtain ⟨h2, h3, h4, h5⟩ := h y hy
    have h6 := length_le_flatMap (f := bits) hy
    have h7 : y.2.2.2.size ≤ y.2.2.2 := Nat.size_le.2 Nat.lt_two_pow_self
    have h8 : y.1.size ≤ 4 := Nat.size_le.2 (by omega)
    simp only [length_encode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  refine (length_encode_list_le u _ h1).trans (Nat.mul_le_mul ?_ (by omega))
  exact (length_le_length_flatMap fun y _ => one_le_bits y).trans hM

private theorem length_encode_tokF {M n : ℕ} (φ : RawLang.BoundedFormula ℕ n)
    (h : n + (encodeExtendedFormula rawCode rawCode φ).length ≤ M) :
    (bitEncode (tokF φ)).length ≤ M * (10 * M + 25) :=
  length_encode_toks (small_tokF φ h) (by rw [flatMap_bits_tokF]; omega)

private theorem length_encode_tokT₀ {M : ℕ} (t : RawLang.Term ℕ)
    (h : (encodeFreeTerm (L := RawLang) rawCode t).length ≤ M) :
    (bitEncode (tokT₀ t)).length ≤ M * (10 * M + 25) :=
  length_encode_toks (small_tokT (Nat.zero_le _) _) (by rwa [tokT₀, flatMap_bits_tokT])

/-! ### Lines and proofs -/

private theorem size_le_four {n : ℕ} (h : n ≤ 8) : n.size ≤ 4 := Nat.size_le.2 (by omega)

private theorem length_encode_ruleNums (ρ : ProofRule RawLang) :
    (bitEncode (ruleNums ρ)).length ≤
      5 * (encodeProofRule (L := RawLang) rawCode rawCode ρ).length + 20 := by
  have h0 : ∀ r ≤ 8, r.size ≤ 4 := fun r hr => size_le_four hr
  cases ρ with
  | hypothesis i =>
    have := length_encNat i
    simp only [ruleNums, encodeProofRule, length_encode_prod, BinaryNatEncoding.length_bitEncode,
      List.length_append, Nat.size_zero]
    omega
  | theory σ =>
    have := h0 1 (by omega)
    simp only [ruleNums, length_encode_prod, BinaryNatEncoding.length_bitEncode, Nat.size_zero]
    omega
  | impIntro φ ψ i =>
    have := length_encNat i
    have := h0 2 (by omega)
    simp only [ruleNums, encodeProofRule, length_encode_prod, BinaryNatEncoding.length_bitEncode,
      List.length_append, Nat.size_zero]
    omega
  | impElim φ i j =>
    have := length_encNat i
    have := length_encNat j
    have := h0 3 (by omega)
    simp only [ruleNums, encodeProofRule, length_encode_prod, BinaryNatEncoding.length_bitEncode,
      List.length_append, Nat.size_zero]
    omega
  | reductio i =>
    have := length_encNat i
    have := h0 4 (by omega)
    simp only [ruleNums, encodeProofRule, length_encode_prod, BinaryNatEncoding.length_bitEncode,
      List.length_append, Nat.size_zero]
    omega
  | allIntro φ x i =>
    have := length_encNat i
    have := length_encNat x
    have := h0 5 (by omega)
    simp only [ruleNums, encodeProofRule, length_encode_prod, BinaryNatEncoding.length_bitEncode,
      List.length_append, Nat.size_zero]
    omega
  | allElim φ t i =>
    have := length_encNat i
    have := h0 6 (by omega)
    simp only [ruleNums, encodeProofRule, length_encode_prod, BinaryNatEncoding.length_bitEncode,
      List.length_append, Nat.size_zero]
    omega
  | reflexivity t =>
    have := h0 7 (by omega)
    simp only [ruleNums, length_encode_prod, BinaryNatEncoding.length_bitEncode, Nat.size_zero]
    omega
  | substitution φ s t i j =>
    have := length_encNat i
    have := length_encNat j
    have := h0 8 (by omega)
    simp only [ruleNums, encodeProofRule, length_encode_prod, BinaryNatEncoding.length_bitEncode,
      List.length_append, Nat.size_zero]
    omega

private theorem length_encode_ruleToks {M : ℕ} (ρ : ProofRule RawLang)
    (h : (encodeProofRule (L := RawLang) rawCode rawCode ρ).length < M) :
    (bitEncode (ruleToks ρ)).length ≤ 5 * (M * (10 * M + 25)) + 2 := by
  have h0 : (bitEncode ([] : List Tok)).length = 0 := rfl
  cases ρ with
  | hypothesis i => simp only [ruleToks, length_encode_prod, h0]; omega
  | theory σ => simp only [ruleToks, length_encode_prod, h0]; omega
  | impIntro φ ψ i =>
    simp only [encodeProofRule, List.length_append] at h
    have h1 := length_encode_tokF (M := M) φ (by omega)
    have h2 := length_encode_tokF (M := M) ψ (by omega)
    simp only [ruleToks, length_encode_prod, h0]
    omega
  | impElim φ i j =>
    simp only [encodeProofRule, List.length_append] at h
    have h1 := length_encode_tokF (M := M) φ (by omega)
    simp only [ruleToks, length_encode_prod, h0]
    omega
  | reductio i => simp only [ruleToks, length_encode_prod, h0]; omega
  | allIntro φ x i =>
    simp only [encodeProofRule, List.length_append] at h
    have h1 := length_encode_tokF (M := M) φ (by omega)
    simp only [ruleToks, length_encode_prod, h0]
    omega
  | allElim φ t i =>
    simp only [encodeProofRule, List.length_append] at h
    have h1 := length_encode_tokF (M := M) φ (by omega)
    have h2 := length_encode_tokT₀ (M := M) t (by omega)
    simp only [ruleToks, length_encode_prod, h0]
    omega
  | reflexivity t =>
    simp only [encodeProofRule, List.length_append] at h
    have h2 := length_encode_tokT₀ (M := M) t (by omega)
    simp only [ruleToks, length_encode_prod, h0]
    omega
  | substitution φ s t i j =>
    simp only [encodeProofRule, List.length_append] at h
    have h1 := length_encode_tokF (M := M) φ (by omega)
    have h2 := length_encode_tokT₀ (M := M) s (by omega)
    have h3 := length_encode_tokT₀ (M := M) t (by omega)
    simp only [ruleToks, length_encode_prod]
    omega

private theorem one_le_length_encNat (n : ℕ) : 1 ≤ (encNat n).length := by
  have := length_encNat n
  omega

private theorem one_le_length_encodeFormula {n : ℕ} (φ : RawLang.BoundedFormula ℕ n) :
    1 ≤ (encodeExtendedFormula rawCode rawCode φ).length := by
  cases φ <;> simp [encodeExtendedFormula]

private theorem length_encode_line {M : ℕ} (hM : 100 ≤ M) (l : ProofLine RawLang)
    (h : (encodeProofLine (L := RawLang) rawCode rawCode l).length < M) :
    (bitEncode (toLine l)).length ≤ 40 * M ^ 4 := by
  simp only [encodeProofLine, List.length_append] at h
  obtain ⟨K, hK⟩ : ∃ K, K = M * (10 * M + 25) := ⟨_, rfl⟩
  have h1 := length_encode_ruleNums l.rule
  have h2 := length_encode_ruleToks (M := M) l.rule (by omega)
  have h3 := length_encode_tokF (M := M) l.conclusion (by omega)
  have h4 : ∀ x ∈ l.hypotheses.map tokF, (bitEncode x).length ≤ K := by
    intro x hx
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.1 hx
    have := length_le_flatMap (f := encodeExtendedFormula (L := RawLang) rawCode rawCode) hφ
    rw [hK]
    exact length_encode_tokF φ (by omega)
  have h5 := length_encode_list_le _ K h4
  have h6 : l.hypotheses.length ≤ M := by
    have := length_le_length_flatMap (f := encodeExtendedFormula (L := RawLang) rawCode rawCode)
      (l := l.hypotheses) fun φ _ => one_le_length_encodeFormula φ
    omega
  rw [List.length_map] at h5
  replace h5 := h5.trans (Nat.mul_le_mul_right _ h6)
  rw [← hK] at h2 h3
  have h7 : (bitEncode (toLine l)).length ≤ 4 * (M * (2 * K + 1)) + 7 * K + 10 * M + 50 := by
    rw [toLine, length_encode_prod (seqTok _, _), length_encode_prod (ruleNums _, _),
      length_encode_prod (seqTok _)]
    simp only [seqTok, ProofLine.sequent]
    omega
  refine h7.trans ?_
  have h8 : K ≤ M ^ 3 := by
    rw [hK, show M ^ 3 = M * (M * M) by ring]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  have h9 : M * K ≤ M ^ 4 := by
    rw [show M ^ 4 = M * M ^ 3 by ring]
    exact Nat.mul_le_mul_left _ h8
  have h10 : M ^ 3 ≤ M ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have h11 : M ≤ M ^ 4 := Nat.le_self_pow (by omega) M
  have h12 : M * (2 * K + 1) = 2 * (M * K) + M := by ring
  omega

/- The list of lines that the checker reads for a proof is polynomially bounded in the length of the
proof. -/
theorem length_encode_toLine (p : List (ProofLine RawLang)) :
    (bitEncode (p.map toLine)).length ≤
      (proofLength (L := RawLang) rawCode rawCode p + 100) ^ 6 := by
  obtain ⟨M, hM⟩ : ∃ M, M = proofLength (L := RawLang) rawCode rawCode p + 100 := ⟨_, rfl⟩
  rw [← hM]
  rw [proofLength, List.length_append] at hM
  have h1 : ∀ l ∈ p, (bitEncode (toLine l)).length ≤ 40 * M ^ 4 := fun l hl => by
    have := length_le_flatMap (f := encodeProofLine (L := RawLang) rawCode rawCode) hl
    exact length_encode_line (by omega) l (by omega)
  have h2 : p.length ≤ M := by
    have := length_le_length_flatMap (f := encodeProofLine (L := RawLang) rawCode rawCode) (l := p)
      fun l _ => by
        have := one_le_length_encNat l.hypotheses.length
        simp only [encodeProofLine, List.length_append]
        omega
    omega
  have h3 := length_encode_list_le (p.map toLine) (40 * M ^ 4) (by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    exact h1 l hl)
  rw [List.length_map] at h3
  refine h3.trans ((Nat.mul_le_mul_right _ h2).trans ?_)
  have h4 : 1 ≤ M ^ 4 := Nat.one_le_pow _ _ (by omega)
  calc M * (2 * (40 * M ^ 4) + 1) ≤ M * (100 * M ^ 4) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ M * (M * M ^ 4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = M ^ 6 := by ring

end Cslib.Logic.PresburgerProofLength.Internal
