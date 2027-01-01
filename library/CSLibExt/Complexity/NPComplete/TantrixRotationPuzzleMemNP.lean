/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TantrixRotationPuzzleDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Tactic.IntervalCases

/-!
# TANTRIX ROTATION PUZZLE belongs to NP

A certificate is a list of natural numbers, read as one rotation per tile, in the order of the
tiles; a missing entry is read as `0`. The verifier checks that the instance is well formed and
that the colors at the joint edge of any two neighbouring tiles agree under these rotations.

* `tantrixRotationPuzzle_mem_NP`: TANTRIX ROTATION PUZZLE belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzle

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- For `e < 6`, the point `q` is the neighbour of `p` across edge `e`: `q = p + edgeDir e`, with
-- `1` added on both sides so that every offset is a natural number.
private abbrev Adj (e : ℕ) (p q : ℕ × ℕ) : Prop :=
  q.1 + 1 = p.1 + [2, 2, 1, 0, 0, 1].getD e 0 ∧ q.2 + 1 = p.2 + [2, 1, 0, 0, 1, 2].getD e 0

private theorem adj_iff {e : ℕ} (he : e < 6) (p q : ℕ × ℕ) :
    Adj e p q ↔ (q.1 : ℤ) = p.1 + (edgeDir e).1 ∧ (q.2 : ℤ) = p.2 + (edgeDir e).2 := by
  interval_cases e <;> simp [Adj, edgeDir] <;> omega

-- What the verifier checks for an instance `z.1` and a list `z.2` of rotations.
private abbrev Valid (z : TantrixRotationPuzzleInstance × List ℕ) : Prop :=
  WellFormed z.1 ∧ ∀ j ∈ List.range z.1.length, ∀ k ∈ List.range z.1.length, ∀ e ∈ List.range 6,
    Adj e (z.1.getD j ((0, 0), [])).1 (z.1.getD k ((0, 0), [])).1 →
      colorAt (z.1.getD j ((0, 0), [])).2 (z.2.getD j 0) e =
        colorAt (z.1.getD k ((0, 0), [])).2 (z.2.getD k 0) ((e + 3) % 6)

-- A well-formed instance with a solution has a valid list of rotations, those of the solution
-- modulo `6`, whose encoding is at most `7` times as long as that of the instance.
private theorem complete {i : TantrixRotationPuzzleInstance} (hw : WellFormed i)
    (hf : TantrixRotationPuzzleFeasible i) :
    ∃ T : List ℕ, Valid (i, T) ∧ (bitEncode T).length ≤ 7 * (bitEncode i).length := by
  obtain ⟨rot, hrot⟩ := hf
  refine ⟨(List.range i.length).map (rot · % 6), ⟨hw, fun j hj k hk e he h => ?_⟩, ?_⟩
  · rw [List.mem_range] at hj hk he
    have hc := hrot j hj k hk e he ((adj_iff he _ _).mp h).1 ((adj_iff he _ _).mp h).2
    simpa [colorAt, hj, hk] using hc
  · have h₁ := list_nat_encode_length_le ((List.range i.length).map (rot · % 6)) 3 fun a ha => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.size_le.mpr ((Nat.mod_lt _ (by decide)).trans (by decide : 6 < 2 ^ 3))
    have h₂ := PolyRaw.length_le_encode_list i
    simp only [List.length_map, List.length_range] at h₁
    omega

/-! ### Membership -/

attribute [local fun_prop] BinaryNatGcd.mod2

/-- **TANTRIX ROTATION PUZZLE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem tantrixRotationPuzzle_mem_NP :
    tantrixRotationPuzzleDec ∈ Cslib.Complexity.NP := by
  classical
  have test : PolyRaw fun z => decide (Valid z) := by
    simp only [Valid, Adj, WellFormed, IsTantrixTile, colorAt, ← List.dedup_eq_self,
      List.count_eq_length_filter, beq_eq_decide, ↓List.decide_forall_mem, Bool.decide_and,
      decide_implies, decide_not, dite_eq_ite]
    fun_prop
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ TantrixRotationPuzzleFeasible i)
    (polyCanonical_list (polyCanonical_prod (polyCanonical_prod cn cn) (polyCanonical_list cn)))
    (polyDecodable_list (polyDecodable_prod (polyDecodable_prod dn dn) (polyDecodable_list dn)))
    (polyCanonical_list cn) (polyDecodable_list dn) (fun x => ?_) test (fun i T h => ?_)
    (Polynomial.C 7 * Polynomial.X) ?_
  · unfold tantrixRotationPuzzleDec
    cases bitDecode (α := TantrixRotationPuzzleInstance) x <;> simp
  · obtain ⟨hw, hT⟩ := of_decide_eq_true h
    exact ⟨hw, (T.getD · 0), fun j hj k hk e he hx hy => hT j (List.mem_range.mpr hj) k
      (List.mem_range.mpr hk) e (List.mem_range.mpr he) ((adj_iff he _ _).mpr ⟨hx, hy⟩)⟩
  · rintro i ⟨hw, hf⟩
    obtain ⟨T, hT, hl⟩ := complete hw hf
    exact ⟨T, decide_eq_true hT, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzle
