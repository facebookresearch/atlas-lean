/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-! Tests for the operations of typed verifiers, and membership of the composite numbers in NP. -/

open MetaMathlibExt.BitstringEncoding Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open PolyRaw (fst snd comp const pair natLt natEq boolOp)

example : PolyRaw (fun n : ℕ => n % 3) := BinaryNatGcd.mod2 PolyRaw.id (const 3)

example : PolyRaw (fun p : ℕ × ℕ => p.1 ^ p.2 % 101) :=
  PolyRaw.natPowMod fst snd (const 101) fun _ => by decide

-- The modulus may depend on the input.
example : PolyRaw (fun p : ℕ × ℕ => 2 ^ p.1 % (p.2 + 1)) :=
  PolyRaw.natPowMod (const 2) fst (comp snd PolyRaw.succ) fun _ => Nat.succ_ne_zero _

example : PolyRaw (fun l : List ℕ => l.sum % l.prod) :=
  BinaryNatGcd.mod2 PolyRaw.id.listSum PolyRaw.id.listProd

-- All entries are below the first component, and some entry equals it.
example : PolyRaw (fun p : ℕ × List ℕ => p.2.all fun n => decide (n < p.1)) :=
  PolyRaw.all_comp (p := fun p n => decide (n < p.1)) snd (comp (pair snd (comp fst fst)) natLt)

example : PolyRaw (fun p : ℕ × List ℕ => p.2.any fun n => decide (n = p.1)) :=
  PolyRaw.any_comp (p := fun p n => decide (n = p.1)) snd (comp (pair snd (comp fst fst)) natEq)

-- The list is strictly increasing.
example : PolyRaw (fun l : List ℕ => decide (l.Pairwise fun m n => decide (m < n) = true)) :=
  PolyRaw.listPairwise (R := fun _ m n => decide (m < n)) PolyRaw.id
    (comp (pair (comp fst snd) snd) natLt)

open Classical in
-- The composite numbers, with two factors above `1` as a certificate.
example : (fun x => decide (∃ a b, 1 < a ∧ 1 < b ∧ a * b = Computability.decodeNat x)) ∈ NP := by
  have hV : PolyRaw (fun x : ℕ × (ℕ × ℕ) =>
      ([x.2.1, x.2.2].all fun a => decide (1 < a)) && decide ([x.2.1, x.2.2].prod = x.1)) := by
    have hl : PolyRaw (fun x : ℕ × (ℕ × ℕ) => [x.2.1, x.2.2]) :=
      PolyRaw.cons (comp snd fst) (PolyRaw.singleton (comp snd snd))
    have h₁ : PolyRaw (fun y : (ℕ × (ℕ × ℕ)) × ℕ => decide (1 < y.2)) :=
      comp (f := fun y : (ℕ × (ℕ × ℕ)) × ℕ => (1, y.2)) (pair (const 1) snd) natLt
    exact boolOp (· && ·) (PolyRaw.all_comp (p := fun _ a => decide (1 < a)) hl h₁)
      (comp (pair hl.listProd fst) natEq)
  refine mem_NP_of_polyRaw polyCanonical_nat polyDecodable_nat
    (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
    (P := fun n => ∃ a b, 1 < a ∧ 1 < b ∧ a * b = n) (fun x => ?_) hV ?_
    (3 * Polynomial.X + 1) ?_
  · simp only [decide_eq_true_eq]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨n, hn, h⟩ => Option.some.inj hn ▸ h⟩
  · rintro n ⟨a, b⟩ h
    simp only [List.all_cons, List.all_nil, List.prod_cons, List.prod_nil, Bool.and_eq_true,
      Bool.and_true, mul_one, decide_eq_true_eq] at h
    exact ⟨a, b, h.1.1, h.1.2, h.2⟩
  · rintro _ ⟨a, b, ha, hb, rfl⟩
    refine ⟨(a, b), by simp [ha, hb], ?_⟩
    have h₁ := Nat.size_le_size (Nat.le_mul_of_pos_right a (by omega : 0 < b))
    have h₂ := Nat.size_le_size (Nat.le_mul_of_pos_left b (by omega : 0 < a))
    rw [MetaMathlibExt.BinaryNatEncoding.bitEncode_pair_nat_length,
      MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat]
    omega
