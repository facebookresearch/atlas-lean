/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CoveringIntegerProgrammingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Tactic.Positivity

/-!
# COVERING INTEGER PROGRAMMING belongs to NP

The certificate of an instance `(n, rows, c, K)` is a vector `x` of natural numbers. For a list `a`
of encoded rationals `(pⱼ, qⱼ)` with positive denominators, let `D = ∏ qⱼ`. Then `D * (a · x)` is
the natural number `∑ pⱼ * xⱼ * (D / qⱼ)`, so the verifier compares `Aᵢ · x` with `bᵢ` and `c · x`
with `K` in natural-number arithmetic. It also checks that the instance is well-formed and that `x`
has length `n`.

A feasible `x` may have long entries. In a well-formed instance, let `B` be a natural number with
`p * q' ≤ B` for every `bᵢ = p / q` and every denominator `q'` in row `i`. Replacing each entry
`xⱼ` by `min xⱼ B` does not increase `c · x`, and it keeps `A x ≥ b`: an entry that decreases
becomes `B`, and if `Aᵢⱼ > 0` for such an entry, then `Aᵢⱼ * B ≥ bᵢ`; if there is no such entry,
then `Aᵢ · x` does not change. With `B = 2 ^ N`, where `N` is the length of the encoding of the
instance, a yes-instance has an accepted certificate of encoded length at most `N * (2 * N + 3)`.

The certificate and polynomial-time verifier are derived here for the decision problem defined in
`CSLibExt.Complexity.NPComplete.CoveringIntegerProgrammingDefs`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CoveringIntegerProgramming

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open FrameLoop (PolyDecodable polyDecodable_nat polyDecodable_prod polyDecodable_list)

/-! ### Basic properties of `dot` -/

private theorem dot_nil_left (x : List ℕ) : dot [] x = 0 := by
  simp [dot]

private theorem dot_nil_right (a : List (ℕ × ℕ)) : dot a [] = 0 := by
  simp [dot]

private theorem dot_cons (q : ℕ × ℕ) (a : List (ℕ × ℕ)) (k : ℕ) (x : List ℕ) :
    dot (q :: a) (k :: x) = toRat q * (k : ℚ) + dot a x := by
  simp [dot]

private theorem toRat_nonneg (q : ℕ × ℕ) : 0 ≤ toRat q := by
  unfold toRat; positivity

private theorem dot_nonneg (a : List (ℕ × ℕ)) (x : List ℕ) : 0 ≤ dot a x := by
  induction a generalizing x with
  | nil => simp [dot_nil_left]
  | cons q a ih =>
    cases x with
    | nil => simp [dot_nil_right]
    | cons k x =>
      rw [dot_cons]
      exact add_nonneg (mul_nonneg (toRat_nonneg q) k.cast_nonneg) (ih x)

/-! ### Clamping a feasible solution -/

/-- Replacing every entry of `x` by its minimum with `B` does not increase `dot a x`. -/
private theorem dot_clamp_le (a : List (ℕ × ℕ)) (x : List ℕ) (B : ℕ) :
    dot a (x.map (min · B)) ≤ dot a x := by
  induction a generalizing x with
  | nil => simp [dot_nil_left]
  | cons q a ih =>
    cases x with
    | nil => simp [dot_nil_right]
    | cons k x =>
      rw [List.map_cons, dot_cons, dot_cons]
      exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.min_le_left k B)
        (toRat_nonneg q)) (ih x)

/-- Let `a` be a list of encoded rationals with positive denominators and let `b` be an encoded
rational with a positive denominator, such that the numerator of `b` times each denominator in `a`
is at most `B`. When every entry of `x` is replaced by its minimum with `B`, the value of `dot a x`
becomes at least `b` or does not change. -/
private theorem le_dot_clamp {a : List (ℕ × ℕ)} {b : ℕ × ℕ} {B : ℕ}
    (ha : ∀ q ∈ a, 0 < q.2 ∧ b.1 * q.2 ≤ B) (hb : 0 < b.2) (x : List ℕ) :
    toRat b ≤ dot a (x.map (min · B)) ∨ dot a (x.map (min · B)) = dot a x := by
  induction a generalizing x with
  | nil => simp [dot_nil_left]
  | cons q a ih =>
    cases x with
    | nil => simp [dot_nil_right]
    | cons k x =>
      rw [List.map_cons, dot_cons, dot_cons]
      obtain ⟨⟨hq, hB⟩, ha⟩ := List.forall_mem_cons.1 ha
      rcases ih ha x with h | h
      · exact .inl (h.trans (le_add_of_nonneg_left
          (mul_nonneg (toRat_nonneg q) (Nat.cast_nonneg _))))
      · rcases le_total k B with hk | hk
        · exact .inr (by rw [Nat.min_eq_left hk, h])
        · rcases Nat.eq_zero_or_pos q.1 with h0 | h0
          · exact .inr (by simp [toRat, h0, h])
          · refine .inl (le_add_of_le_of_nonneg ?_ (dot_nonneg _ _))
            rw [Nat.min_eq_right hk, toRat, toRat, div_mul_eq_mul_div,
              div_le_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hq)]
            exact_mod_cast hB.trans ((Nat.le_mul_of_pos_left B h0).trans
              (Nat.le_mul_of_pos_right _ hb))

/-! ### The verifier -/

/-- The product of the second components of a list of pairs: the product of the denominators of a
list of encoded rationals. -/
private def denom (a : List (ℕ × ℕ)) : ℕ := (a.map Prod.snd).prod

/-- The sum of `pⱼ * xⱼ * (denom a / qⱼ)`, with division of natural numbers, over the positions `j`
of both `a` and `x`, where `(pⱼ, qⱼ)` is the entry of `a` and `xⱼ` is the entry of `x`. -/
private def scaledDot (a : List (ℕ × ℕ)) (x : List ℕ) : ℕ :=
  ((a.zip x).map fun p => p.1.1 * p.2 * (denom a / p.1.2)).sum

private theorem denom_pos {a : List (ℕ × ℕ)} (ha : ∀ q ∈ a, InUnit q) : 0 < denom a :=
  List.prod_pos (by simpa using fun q p h => (ha (p, q) h).1)

/-- If every entry of `a` encodes a rational in `[0, 1]`, then `scaledDot a x` is `dot a x` times
the product of the denominators. -/
private theorem scaledDot_eq {a : List (ℕ × ℕ)} (ha : ∀ q ∈ a, InUnit q) (x : List ℕ) :
    (scaledDot a x : ℚ) = dot a x * denom a := by
  have hdot : dot a x = ((a.zip x).map fun p => toRat p.1 * (p.2 : ℚ)).sum := by
    simp [dot, List.zip, List.map_zipWith, ← List.map_eq_flatMap, List.zipWith_map_right]
  rw [scaledDot, hdot, Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  have hq := (List.of_mem_zip hp).1
  have h0 : (p.1.2 : ℚ) ≠ 0 := by exact_mod_cast (ha _ hq).1.ne'
  obtain ⟨e, he⟩ : p.1.2 ∣ denom a := List.dvd_prod (List.mem_map_of_mem hq)
  rw [Function.comp_apply, he, Nat.mul_div_cancel_left e (ha _ hq).1, toRat]
  push_cast
  field_simp

/-- The test for `InUnit`. -/
private def inUnit (q : ℕ × ℕ) : Bool := decide (0 < q.2) && decide (q.1 ≤ q.2)

/-- The test for `WellFormed`. -/
private def wellFormed (i : CoveringIntegerProgrammingInstance) : Bool :=
  (i.2.1.all fun r => decide (r.1.length = i.1) && r.1.all inUnit && decide (0 < r.2.2) &&
    decide (r.2.2 ≤ r.2.1)) &&
  decide (i.2.2.1.length = i.1) && i.2.2.1.all inUnit && decide (0 < i.2.2.2)

/-- The check of a certificate `x` against an instance: the instance is well-formed, `x` has one
entry for each variable, and the constraints and the cost bound hold after multiplication by the
products of the denominators. -/
private def check (z : CoveringIntegerProgrammingInstance × List ℕ) : Bool :=
  wellFormed z.1 && decide (z.2.length = z.1.1) &&
    (z.1.2.1.all fun r => decide (r.2.1 * denom r.1 ≤ scaledDot r.1 z.2 * r.2.2)) &&
    decide (scaledDot z.1.2.2.1 z.2 ≤ z.1.2.2.2 * denom z.1.2.2.1)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.listProd

private theorem polyRaw_check : PolyRaw check := by
  have hz {α : Type} [BitstringEncoding α] {f : α → List (ℕ × ℕ)} {g : α → List ℕ}
      (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => (f a).zip (g a) :=
    (hf.pair hg).comp PolyRaw.zip
  unfold check wellFormed inUnit scaledDot denom
  fun_prop

/-- The check accepts `x` exactly when the instance is well-formed and `x` is a solution of it. -/
private theorem check_iff {i : CoveringIntegerProgrammingInstance} {x : List ℕ} :
    check (i, x) = true ↔ WellFormed i ∧ x.length = i.1 ∧
      (∀ r ∈ i.2.1, toRat r.2 ≤ dot r.1 x) ∧ dot i.2.2.1 x ≤ (i.2.2.2 : ℚ) := by
  have hw : wellFormed i = true ↔ WellFormed i := by
    simp [wellFormed, WellFormed, inUnit, InUnit, and_assoc]
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, hw, and_assoc]
  refine and_congr_right fun hw => and_congr_right fun _ => and_congr
    (forall₂_congr fun r hr => ?_) ?_
  · obtain ⟨-, hu, hb, -⟩ := hw.1 r hr
    have hD : (0 : ℚ) < denom r.1 := by exact_mod_cast denom_pos hu
    rw [toRat, div_le_iff₀ (by exact_mod_cast hb), ← mul_le_mul_iff_left₀ hD, mul_right_comm,
      ← scaledDot_eq hu]
    exact_mod_cast Iff.rfl
  · have hD : (0 : ℚ) < denom i.2.2.1 := by exact_mod_cast denom_pos hw.2.2.1
    rw [← mul_le_mul_iff_left₀ hD, ← scaledDot_eq hw.2.2.1]
    exact_mod_cast Iff.rfl

/-! ### Membership in NP -/

/-- A well-formed feasible instance has a certificate that the check accepts and whose encoding has
length at most `N * (2 * N + 3)`, where `N` is the length of the encoding of the instance. -/
private theorem complete {i : CoveringIntegerProgrammingInstance} (hw : WellFormed i)
    (hf : CoveringIntegerProgrammingFeasible i) : ∃ x : List ℕ, check (i, x) = true ∧
      (bitEncode x).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 3) := by
  obtain ⟨x, hx, hr, hc⟩ := hf
  obtain ⟨N, hN⟩ : ∃ N, N = (bitEncode i).length := ⟨_, rfl⟩
  have hi := hN
  simp only [PolyRaw.length_encode_prod] at hi
  have hn : x.length ≤ N := by
    rw [hx, ← hw.2.1]
    exact (PolyRaw.length_le_encode_list _).trans (by omega)
  rw [← hN]
  refine ⟨x.map (min · (2 ^ N)), check_iff.2 ⟨hw, by simp [hx], fun r h => ?_,
    (dot_clamp_le _ _ _).trans hc⟩, ?_⟩
  · refine (le_dot_clamp (fun q hq => ⟨((hw.1 r h).2.1 q hq).1, ?_⟩) (hw.1 r h).2.2.1 x).elim id
      fun he => he ▸ hr r h
    have h₁ := PolyRaw.length_encode_mem_le h
    have h₂ := PolyRaw.length_encode_mem_le hq
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode] at h₁ h₂
    calc r.2.1 * q.2 ≤ 2 ^ r.2.1.size * 2 ^ q.2.size :=
          Nat.mul_le_mul (Nat.lt_size_self _).le (Nat.lt_size_self _).le
      _ ≤ 2 ^ N := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by omega) (by omega)
  · refine (PolyRaw.length_encode_list_le _ (N + 1) fun k hk => ?_).trans ?_
    · obtain ⟨m, -, rfl⟩ := List.mem_map.1 hk
      rw [BinaryNatEncoding.length_bitEncode, Nat.size_le]
      exact (Nat.min_le_right _ _).trans_lt (Nat.pow_lt_pow_succ (by omega))
    · rw [List.length_map]
      exact Nat.mul_le_mul hn (by omega)

/-- **COVERING INTEGER PROGRAMMING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem coveringIntegerProgramming_mem_NP :
    coveringIntegerProgrammingDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have dn := polyDecodable_nat
  have hp := polyCanonical_prod hn hn
  have dp := polyDecodable_prod dn dn
  have hi : PolyCanonical CoveringIntegerProgrammingInstance := polyCanonical_prod hn
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod (polyCanonical_list hp) hp))
      (polyCanonical_prod (polyCanonical_list hp) hn))
  have di : PolyDecodable CoveringIntegerProgrammingInstance := polyDecodable_prod dn
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod (polyDecodable_list dp) dp))
      (polyDecodable_prod (polyDecodable_list dp) dn))
  refine mem_NP_of_polyRaw hi di (polyCanonical_list hn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ CoveringIntegerProgrammingFeasible i) (fun s => ?_) polyRaw_check
    (fun i x h => ?_) (.X * (2 * .X + 3)) fun i h => ?_
  · cases h : bitDecode (α := CoveringIntegerProgrammingInstance) s <;>
      simp [coveringIntegerProgrammingDec, h]
  · exact ⟨(check_iff.1 h).1, x, (check_iff.1 h).2⟩
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.CoveringIntegerProgramming
