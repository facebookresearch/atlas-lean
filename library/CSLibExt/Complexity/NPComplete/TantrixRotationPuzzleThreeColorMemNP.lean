/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TantrixRotationPuzzleThreeTwoColorsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# The three-color Tantrix rotation puzzle belongs to NP

A certificate is a list of rotation amounts, one in `0, …, 5` for each placed tile in
instance order. The verifier reads an amount only modulo `6` and a missing amount as `0`, so it
does not check the length of the list or the size of its entries.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzleThreeTwoColors

open MetaMathlibExt BitstringEncoding
open TantrixRotationPuzzle
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Tile := (ℕ × ℕ) × List ℕ

/-! ### The verifier -/

private def EdgeMatch (e : ℕ) (a b : Tile) (r s : ℕ) : Prop :=
  (b.1.1 : ℤ) = a.1.1 + (edgeDir e).1 → (b.1.2 : ℤ) = a.1.2 + (edgeDir e).2 →
    colorAt a.2 r e = colorAt b.2 s ((e + 3) % 6)

private instance instDecidableEdgeMatch (e : ℕ) (a b : Tile) (r s : ℕ) :
    Decidable (EdgeMatch e a b r s) := by
  unfold EdgeMatch
  infer_instance

private def Check (i : TantrixRotationPuzzleInstance) (rs : List ℕ) : Prop :=
  WellFormedThree i ∧ ∀ j ∈ List.range i.length, ∀ k ∈ List.range i.length, ∀ e ∈ List.range 6,
    EdgeMatch e (i.getD j ((0, 0), [])) (i.getD k ((0, 0), [])) (rs.getD j 0) (rs.getD k 0)

private instance instDecidableCheck (i : TantrixRotationPuzzleInstance) (rs : List ℕ) :
    Decidable (Check i rs) := by
  unfold Check WellFormedThree WellFormed IsTantrixTile
  infer_instance

private theorem sound {i : TantrixRotationPuzzleInstance} {rs : List ℕ} (h : Check i rs) :
    WellFormedThree i ∧ TantrixRotationPuzzleFeasible i :=
  ⟨h.1, (rs.getD · 0), fun j hj k hk e he =>
    h.2 j (List.mem_range.mpr hj) k (List.mem_range.mpr hk) e (List.mem_range.mpr he)⟩

private theorem colorAt_reduce (s : List ℕ) (r e : ℕ) :
    colorAt s (r % 6) e = colorAt s r e := by
  unfold colorAt
  rw [Nat.add_mod e (r % 6), Nat.mod_mod, ← Nat.add_mod]

private theorem complete {i : TantrixRotationPuzzleInstance} (hw : WellFormedThree i)
    (hf : TantrixRotationPuzzleFeasible i) :
    ∃ rs, Check i rs ∧ (bitEncode rs).length ≤ 7 * (bitEncode i).length := by
  obtain ⟨r, hr⟩ := hf
  refine ⟨(List.range i.length).map (r · % 6), ⟨hw, fun j hj k hk e he => ?_⟩, ?_⟩
  · rw [List.mem_range] at hj hk he
    simpa [EdgeMatch, hj, hk, colorAt_reduce] using hr j hj k hk e he
  · refine (list_nat_encode_length_le _ 3 fun d hd => ?_).trans ?_
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hd
      exact Nat.size_le.mpr (by omega)
    · have := PolyRaw.length_le_encode_list i
      simp only [List.length_map, List.length_range]
      omega

/-! ### Membership in NP -/

attribute [local fun_prop] BinaryNatGcd.mod2

@[local fun_prop]
private theorem polyEdges {α : Type} [BitstringEncoding α] {a b : α → Tile} {r s : α → ℕ}
    (ha : PolyRaw a) (hb : PolyRaw b) (hr : PolyRaw r) (hs : PolyRaw s) :
    PolyRaw fun x => (List.range 6).all fun e => decide (EdgeMatch e (a x) (b x) (r x) (s x)) := by
  -- Moving the negative part of the offset `d` to the other side leaves natural numbers only.
  have offset (u v : ℕ) (d : ℤ) : (v : ℤ) = u + d ↔ v + (-d).toNat = u + d.toNat := by omega
  refine (PolyRaw.all_comp (p := fun _ t => t) (PolyRaw.map_const (List.range 6)
    (f := fun e x => decide (EdgeMatch e (a x) (b x) (r x) (s x))) fun e _ => ?_)
    PolyRaw.snd).congr fun x => List.all_map
  simp only [EdgeMatch, offset, Decidable.imp_iff_not_or, colorAt, Bool.decide_or, decide_not]
  fun_prop

private theorem polyCheck : PolyRaw fun q : TantrixRotationPuzzleInstance × List ℕ =>
    decide (Check q.1 q.2) := by
  simp only [Check, WellFormedThree, WellFormed, IsTantrixTile, ← List.dedup_eq_self,
    List.count_eq_length_filter, beq_eq_decide, Bool.decide_and, decide_not,
    List.decide_forall_mem]
  fun_prop

/-- **The three-color Tantrix rotation puzzle (3-TRP) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem threeColor_mem_NP : threeColorDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := TantrixRotationPuzzleInstance) (β := List ℕ)
    (polyCanonical_list (polyCanonical_prod (polyCanonical_prod cn cn) (polyCanonical_list cn)))
    (polyDecodable_list (polyDecodable_prod (polyDecodable_prod dn dn) (polyDecodable_list dn)))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormedThree i ∧ TantrixRotationPuzzleFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => sound (of_decide_eq_true h)) (7 * Polynomial.X) fun i h => ?_
  · cases h : bitDecode (α := TantrixRotationPuzzleInstance) x <;> simp [threeColorDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzleThreeTwoColors
