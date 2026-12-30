/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Witness
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.KAnonymityMemNP
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# Verifying a rectilinear arborescence certificate in polynomial time

The verifier checks the grid edges on the canonical encoding of the decoded data.
It sums the edge lengths in binary with `PolyRaw.listSumNat`, so the certificate
needs no running totals.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Witness

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop PolyRaw

private theorem nextRaw : PolyRaw (fun t : List ℕ × ℕ × ℕ => next t.1 t.2.1 t.2.2) := by
  have hp := PolyRaw.all_comp (l := fun t : List ℕ × ℕ × ℕ => t.1)
    (p := fun t a => !(decide (t.2.1 < a) && decide (a < t.2.2))) fst
    (boolOp (fun b c => !(b && c)) (comp (pair (comp fst snd_fst) snd) natLt)
      (comp (pair snd (comp fst snd_snd)) natLt))
  exact boolOp Bool.and (comp snd natLt) hp

private theorem nodesRaw : PolyRaw nodes :=
  cons (const (0, 0)) (listMap (f := fun _ (e : GridEdge) => e.2) PolyRaw.id (comp snd snd))

private theorem xsRaw : PolyRaw xs :=
  cons (const 0) (listMap (f := fun _ (p : Point) => p.1) fst (comp snd fst))

private theorem ysRaw : PolyRaw ys :=
  cons (const 0) (listMap (f := fun _ (p : Point) => p.2) fst (comp snd snd))

private theorem goodRaw : PolyRaw (fun p : Input × GridEdge => good p.1 p.2) := by
  have hfrom : PolyRaw (fun p : Input × GridEdge => p.2.1) := snd_fst
  have hto : PolyRaw (fun p : Input × GridEdge => p.2.2) := snd_snd
  have hi : PolyRaw (fun p : Input × GridEdge => p.1.1) := comp fst fst
  have hpts : PolyRaw (fun p : Input × GridEdge => nodes p.1.2) := comp (comp fst snd) nodesRaw
  have x₁ := hfrom.comp fst
  have y₁ := hfrom.comp snd
  have x₂ := hto.comp fst
  have y₂ := hto.comp snd
  exact boolOp Bool.and (PolyRaw.decide_mem hfrom hpts)
    (boolOp Bool.or
      (boolOp Bool.and (comp (pair y₁ y₂) natEq)
        (comp (pair (hi.comp xsRaw) (pair x₁ x₂)) nextRaw))
      (boolOp Bool.and (comp (pair x₁ x₂) natEq)
        (comp (pair (hi.comp ysRaw) (pair y₁ y₂)) nextRaw)))

private theorem checkRaw : PolyRaw check := by
  have pts : PolyRaw (fun q : Input => nodes q.2) := comp snd nodesRaw
  have terminals := PolyRaw.all_comp (l := fun q : Input => q.1.1)
    (p := fun q p => decide (p ∈ nodes q.2)) (comp fst fst)
    (PolyRaw.decide_mem snd (comp (comp fst snd) nodesRaw))
  have coords := PolyRaw.all_comp (l := fun q : Input => nodes q.2)
    (p := fun q p => decide (p.1 ∈ xs q.1) && decide (p.2 ∈ ys q.1)) pts
    (boolOp Bool.and
      (PolyRaw.decide_mem snd_fst (comp (comp fst fst) xsRaw))
      (PolyRaw.decide_mem snd_snd (comp (comp fst fst) ysRaw)))
  have unique : PolyRaw (fun ps : List Point => decide ps.Nodup) := by
    obtain ⟨test, ht, hc⟩ := MinimumEquivalentDigraph.exists_polyNodupPairs
    refine ⟨_, polyBit ht, fun ps => ?_⟩
    rw [encode_bool, Bool.eq_iff_iff.mpr ((hc _ ps (bitDecode_bitEncode ps)).trans
      decide_eq_true_iff.symm)]
  have step : PolyRaw distStep := natAdd (natSub snd_fst (comp fst fst))
    (natSub snd_snd (comp fst snd))
  have total : PolyRaw (fun q : Input => (q.2.map distStep).sum) :=
    comp (listMap (f := fun _ e => distStep e) snd (comp snd step)) PolyRaw.listSumNat
  have bound : PolyRaw (fun q : Input => q.1.2) := comp fst snd
  have positive := comp (pair (const 0) bound) natLt
  have graph := boolOp Bool.and (boolOp Bool.and (boolOp Bool.and positive terminals) coords)
    (comp pts unique)
  exact boolOp (fun b c => b && !c)
    (boolOp Bool.and graph (PolyRaw.all_comp (p := good) snd goodRaw))
    (comp (pair bound total) natLt)

/-- The rectilinear Steiner arborescence decision problem belongs to NP. -/
public theorem membership : rectilinearSteinerArborescenceDec ∈ NP := by
  classical
  have hL (x : List Bool) : rectilinearSteinerArborescenceDec x = true ↔
      ∃ i : Inst, bitDecode x = some i ∧ WellFormed i ∧
        RectilinearSteinerArborescenceFeasible i := by
    rw [rectilinearSteinerArborescenceDec]
    cases hx : bitDecode (α := Inst) x <;> simp
  have hpt := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi : PolyDecodable Inst := polyDecodable_prod (polyDecodable_list hpt) polyDecodable_nat
  have he : PolyDecodable Cert := polyDecodable_list (polyDecodable_prod hpt hpt)
  have hcp := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hcan : PolyCanonical Input := polyCanonical_prod
    (polyCanonical_prod (polyCanonical_list hcp) polyCanonical_nat)
    (polyCanonical_list (polyCanonical_prod hcp hcp))
  let R (x w : List Bool) := (bitDecode (α := Input) (delimit x ++ w)).elim false check
  have hraw := decodeElim hcan (polyDecodable_prod hi he) checkRaw false
  refine DirectedTwoDisjointConnectingPaths.mem_NP_of_check (check := fun i es => check (i, es))
    (R := R) hL ?_ hi he (fun hx hw => (polyPack hx hw).comp hraw)
    ((Polynomial.X + 1) ^ 2 * (Polynomial.C 18 * Polynomial.X + Polynomial.C 9)) ?_ ?_
  · intro x w i c hx hw
    simp only [R, KAnonymity.bitDecode_pair, hx, hw]
    rfl
  · intro i c hc
    obtain ⟨hw, htree⟩ := (check_iff _ _).mp hc
    exact ⟨hw, (feasible_iff _).mpr ⟨c, htree⟩⟩
  · intro x i hx h
    obtain ⟨es, ht⟩ := (feasible_iff _).mp h.2
    refine ⟨es, (check_iff _ _).mpr ⟨h.1, ht⟩, ?_⟩
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C] using short hx ht

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Witness
