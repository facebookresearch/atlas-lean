/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressionsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# CODE GENERATION WITH ADDRESS EXPRESSIONS belongs to NP

The certificate for an instance `(g, B, C, M)` with a feasible assignment `f` is the list
`f(I₁), …, f(Iₙ)` of addresses. The check (`check`) tests the conditions of the problem on such a
list with natural numbers only: for `g(Iᵢ) = Iⱼ - k`, where `h(Iᵢ)` may be negative, it compares
`f(Iᵢ) + k` with `f(Iⱼ)` (`short`).

* `check_iff`: a list passes the check exactly when the instance is well formed and the assignment
  that the list gives satisfies the conditions of the problem other than being one-to-one, which
  follows because it is strictly increasing.
* `codeGenerationWithAddressExpressions_mem_NP`: CODE GENERATION WITH ADDRESS EXPRESSIONS belongs
  to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressions

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- The condition `-C < a - h < B` on natural numbers `a` and `h`, without subtraction. -/
private def near (B C a h : ℕ) : Bool := decide (h < a + C) && decide (a < h + B)

/-- The one-byte condition `-C < a - h < B` for an instruction at address `a` with expression
`e = (t, j, k)`, where `h` is `b`, `b + k`, `b - k` or `k` for `t = 0`, `1`, `2` or any other `t`.
For `t = 2` the number `k` is added to `a` instead of subtracted from `b`. -/
private def short (B C a b : ℕ) (e : ℕ × ℕ × ℕ) : Bool :=
  if e.1 = 0 then near B C a b else if e.1 = 1 then near B C a (b + e.2.2)
  else if e.1 = 2 then near B C (a + e.2.2) b else near B C a e.2.2

/-- The check of a certificate `z.2`, which lists the addresses of the instructions in order,
against the instance `z.1 = (g, B, C, M)`. It asks that `z.1` is well formed and that the address of
every instruction is between `1` and `M`, is below the addresses of all later instructions, and
either satisfies the one-byte condition or is below `M` with no instruction at the next address. An
address that `z.2` leaves out counts as `0`, and further entries of `z.2` are ignored. -/
private def check (z : CodeGenerationWithAddressExpressionsInstance × List ℕ) : Bool :=
  z.1.1.all (fun e => decide (e.1 = 0 ∧ e.2.1 < z.1.1.length ∧ e.2.2 = 0) ||
      (decide (e.1 = 1 ∧ e.2.1 < z.1.1.length ∧ 0 < e.2.2) ||
        (decide (e.1 = 2 ∧ e.2.1 < z.1.1.length ∧ 0 < e.2.2) ||
          decide (e.1 = 3 ∧ e.2.1 = 0 ∧ 0 < e.2.2)))) &&
    decide (0 < z.1.2.1 ∧ 0 < z.1.2.2.1 ∧ 0 < z.1.2.2.2) &&
    (List.range z.1.1.length).all fun x =>
      decide (1 ≤ z.2.getD x 0 ∧ z.2.getD x 0 ≤ z.1.2.2.2) &&
      (List.range z.1.1.length).all (fun y => !decide (x < y) ||
        decide (z.2.getD x 0 < z.2.getD y 0)) &&
      (short z.1.2.1 z.1.2.2.1 (z.2.getD x 0)
          (if (z.1.1.getD x (0, 0, 0)).2.1 < z.1.1.length then
            z.2.getD (z.1.1.getD x (0, 0, 0)).2.1 0 else 0) (z.1.1.getD x (0, 0, 0)) ||
        (decide (z.2.getD x 0 + 1 ≤ z.1.2.2.2) &&
          (List.range z.1.1.length).all fun y => !decide (z.2.getD y 0 = z.2.getD x 0 + 1)))

attribute [local fun_prop] PolyRaw.le in
private theorem polyRaw_check : PolyRaw check := by
  unfold check short near
  fun_prop

/-- For the assignment `f` that sends each index to its entry of the list `F`, or to `0` when there
is none, `short` decides the condition `-C < f(Iₓ) - h(Iₓ) < B` of `addressValue` on any list `g` of
expressions, well formed or not. -/
private theorem short_iff (g : List (ℕ × ℕ × ℕ)) (F : List ℕ) (B C : ℕ) (x : Fin g.length) :
    short B C (F.getD x 0) (if (g.getD x (0, 0, 0)).2.1 < g.length then
        F.getD (g.getD x (0, 0, 0)).2.1 0 else 0) (g.getD x (0, 0, 0)) = true ↔
      -(C : ℤ) < (F.getD x 0 : ℤ) - addressValue g (fun y => F.getD y 0) x ∧
        (F.getD x 0 : ℤ) - addressValue g (fun y => F.getD y 0) x < B := by
  have hx : g.getD x (0, 0, 0) = g[x] := by simp
  rw [hx]
  simp only [short, near, addressValue]
  split_ifs <;> simp only [Bool.and_eq_true, decide_eq_true_eq] <;> omega

/-- A list `F` passes the check against `i = (g, B, C, M)` exactly when `i` is well formed and the
assignment `f` that sends each index to its entry of `F`, or to `0` when there is none, takes values
between `1` and `M`, is strictly increasing, and has `-C < f(Iₓ) - h(Iₓ) < B`, or `f(Iₓ) + 1` at
most `M` and outside the range of `f`, for every `x`. -/
private theorem check_iff {i : CodeGenerationWithAddressExpressionsInstance} {F : List ℕ} :
    check (i, F) = true ↔ WellFormed i ∧
      ∀ x : Fin i.1.length, (1 ≤ F.getD x 0 ∧ F.getD x 0 ≤ i.2.2.2) ∧
        (∀ y : Fin i.1.length, x < y → F.getD x 0 < F.getD y 0) ∧
        ((-(i.2.2.1 : ℤ) < (F.getD x 0 : ℤ) - addressValue i.1 (fun y => F.getD y 0) x ∧
            (F.getD x 0 : ℤ) - addressValue i.1 (fun y => F.getD y 0) x < (i.2.1 : ℤ)) ∨
          (F.getD x 0 + 1 ≤ i.2.2.2 ∧
            F.getD x 0 + 1 ∉ Set.range fun y : Fin i.1.length => F.getD y 0)) := by
  simp only [← short_iff, check, WellFormed, IsAddressExpr, Fin.forall_iff, Fin.mk_lt_mk,
    Set.mem_range, Fin.exists_iff, not_exists, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, and_assoc, ← imp_iff_not_or]

/-- **CODE GENERATION WITH ADDRESS EXPRESSIONS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem codeGenerationWithAddressExpressions_mem_NP :
    codeGenerationWithAddressExpressionsDec ∈ Cslib.Complexity.NP := by
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod c (polyCanonical_prod c c)))
      (polyCanonical_prod c (polyCanonical_prod c c)))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod d (polyDecodable_prod d d)))
      (polyDecodable_prod d (polyDecodable_prod d d)))
    (polyCanonical_list c) (polyDecodable_list d)
    (P := fun i => WellFormed i ∧ CodeGenerationWithAddressExpressionsFeasible i) (fun x => ?_)
    polyRaw_check (fun i F h => ?_) (Polynomial.X * (2 * Polynomial.X + 1)) fun i ⟨hw, hf⟩ => ?_
  · unfold codeGenerationWithAddressExpressionsDec
    cases bitDecode (α := CodeGenerationWithAddressExpressionsInstance) x <;> simp
  · obtain ⟨hw, h⟩ := check_iff.1 h
    have hmono : StrictMono fun x : Fin i.1.length => F.getD x 0 := fun x => (h x).2.1
    exact ⟨hw, _, fun x => (h x).1, hmono.injective, hmono, fun x => (h x).2.2⟩
  · obtain ⟨f, hb, -, hmono, hc⟩ := hf
    have hF (x : Fin i.1.length) : (List.ofFn f).getD x 0 = f x := by simp
    refine ⟨List.ofFn f, check_iff.2 ⟨hw, fun x => ?_⟩, ?_⟩
    · simp only [hF]
      exact ⟨hb x, hmono x, hc x⟩
    · -- Every address is at most `M`, so its encoding is no longer than that of `M`.
      have hM : (bitEncode i.2.2.2).length ≤ (bitEncode i).length :=
        (PolyRaw.length_encode_snd_le i.2.2).trans
          ((PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i))
      have hn := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
      simpa using (PolyRaw.length_encode_list_le _ _ (List.forall_mem_ofFn_iff.2 fun x =>
        (PolyRaw.length_encode_nat_mono (hb x).2).trans hM)).trans
          (Nat.mul_le_mul_right _ (by simpa using hn))

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressions
