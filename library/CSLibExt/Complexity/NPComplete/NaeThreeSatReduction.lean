/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.NaeThreeSat
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Data.List.Enum
import Mathlib.Data.List.GetD

/-!
# SAT reduces to NOT-ALL-EQUAL 3-SAT

SAT reduces in polynomial time to NOT-ALL-EQUAL 3-SAT, preserving the decision on every bit string.

## References

* [M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness* (NOT-ALL-EQUAL 3-SAT, LO3)][garey1979computers] (not read; unverified).
* [T. J. Schaefer, *The complexity of satisfiability problems*
  (problem NP2)][schaefer1978complexity].
-/

namespace MetaMathlibExt.Complexity.NPComplete.NaeThreeSat

open Cslib.Logic.LegacyPL Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

private abbrev Lit := ℕ × Bool

-- Singletons on a three-literal clause; `dropTakeOne` acts directly on their encodings.
private def slot (c : CNFClause) (j : ℕ) : CNFClause := (c.drop j).take 1

private def gadget (n : ℕ) (p : CNFClause × ℕ) : CNF :=
  let y := n + 1 + p.2
  [slot p.1 0 ++ slot p.1 1 ++ [(y, true)], (y, false) :: slot p.1 2 ++ [(n, true)]]

private def transform (s : NaeThreeSatInstance) : NaeThreeSatInstance :=
  (s.1 + 1 + s.2.length, s.2.zipIdx.flatMap (gadget s.1))

private theorem gadget_three (n i : ℕ) (a b c : Lit) :
    gadget n ([a, b, c], i) =
      [[a, b, (n + 1 + i, true)], [(n + 1 + i, false), c, (n, true)]] := rfl

private theorem forall_gadgets {s : NaeThreeSatInstance} {P : CNFClause → Prop} :
    (∀ d ∈ (transform s).2, P d) ↔
      ∀ i (hi : i < s.2.length), ∀ d ∈ gadget s.1 (s.2[i], i), P d :=
  List.forall_mem_flatMap.trans List.forall_mem_zipIdx'

private theorem well_transform {s : NaeThreeSatInstance} (hw : WellFormed s) :
    WellFormed (transform s) := by
  unfold WellFormed
  rw [forall_gadgets]
  intro i hi
  obtain ⟨hlen, hb⟩ := hw _ (List.getElem_mem hi)
  obtain ⟨a, b, c, he⟩ := List.length_eq_three.mp hlen
  rw [he] at hb ⊢
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true] at hb
  rw [gadget_three]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true,
    List.length_cons, List.length_nil, transform]
  grind

private def value (v : ℕ → Bool) (l : Lit) : Bool := v l.1 == l.2

private abbrev nae (v : ℕ → Bool) (d : CNFClause) :=
  d.Satisfies v ∧ ∃ l ∈ d, ¬ CNFLiteral.Satisfies v l

private abbrev mixed (a b c : Bool) : Prop :=
  (a = true ∨ b = true ∨ c = true) ∧ (a = false ∨ b = false ∨ c = false)

private theorem nae_three {v : ℕ → Bool} {a b c : Lit} :
    nae v [a, b, c] ↔ mixed (value v a) (value v b) (value v c) := by
  simp [nae, mixed, value, CNFLiteral.Satisfies, CNFClause.Satisfies]

private theorem gadget_sat {v : ℕ → Bool} {n i : ℕ} {a b c : Lit} :
    (∀ d ∈ gadget n ([a, b, c], i), nae v d) ↔
      mixed (value v a) (value v b) (v (n + 1 + i)) ∧
      mixed (!(v (n + 1 + i))) (value v c) (v n) := by
  rw [gadget_three]
  simp [nae_three, value]

private theorem extend_bits (a b c : Bool) (h : a || b || c) :
    mixed a b (!(a || b)) ∧ mixed (!(!(a || b))) c false := by decide +revert

private theorem recover_bits (a b c y z : Bool) (h₁ : mixed a b y) (h₂ : mixed (!y) c z) :
    (a ^^ z) || (b ^^ z) || (c ^^ z) := by decide +revert

private def wire (v : ℕ → Bool) (c : CNFClause) : Bool :=
  !(value v (c.getD 0 default) || value v (c.getD 1 default))

private theorem sat_three {v : ℕ → Bool} {a b c : Lit} :
    CNFClause.Satisfies v [a, b, c] ↔ (value v a || value v b || value v c) := by
  simp [value, CNFClause.Satisfies, CNFLiteral.Satisfies, or_assoc]

private theorem extend_assignment {s : NaeThreeSatInstance} (hw : WellFormed s)
    (hs : MonotoneThreeSat.MonotoneThreeSatFeasible s) : NaeThreeSatFeasible (transform s) := by
  obtain ⟨xs, hx, hs⟩ := hs
  let v := fun j => xs.getD j false
  let ys := xs ++ false :: s.2.map (wire v)
  let w := fun j => ys.getD j false
  have old {l : Lit} (hl : l.1 < s.1) : value w l = value v l := by
    unfold value
    rw [show w l.1 = v l.1 from List.getD_append _ _ _ _ (hx.symm ▸ hl)]
  have anchor : w s.1 = false := by simp [w, ys, hx]
  have fresh (i : ℕ) (hi : i < s.2.length) : w (s.1 + 1 + i) = wire v s.2[i] := by
    change (xs ++ _).getD _ _ = _
    rw [List.getD_append_right _ _ _ _ (by omega), hx, show s.1 + 1 + i - s.1 = i + 1 by omega]
    simp [List.getD_eq_getElem?_getD, hi]
  refine ⟨ys, by simp [ys, hx, transform]; omega, forall_gadgets.mpr ?_⟩
  intro i hi
  have hc := List.getElem_mem (l := s.2) hi
  obtain ⟨hlen, hb⟩ := hw _ hc
  obtain ⟨a, b, c, he⟩ := List.length_eq_three.mp hlen
  rw [he] at hb ⊢
  apply (gadget_sat (v := w)).mpr
  have hf := fresh i hi
  rw [he] at hf
  rw [old (hb a (by simp)), old (hb b (by simp)), old (hb c (by simp)), anchor, hf]
  apply extend_bits
  exact (sat_three (v := v)).mp (he ▸ hs _ hc)

private theorem restrict_assignment {s : NaeThreeSatInstance} (hw : WellFormed s)
    (hs : NaeThreeSatFeasible (transform s)) : MonotoneThreeSat.MonotoneThreeSatFeasible s := by
  obtain ⟨ys, _, hs⟩ := hs
  let w := fun j => ys.getD j false
  let z := w s.1
  let xs := (List.range s.1).map (fun j => w j ^^ z)
  let v := fun j => xs.getD j false
  have old {l : Lit} (hl : l.1 < s.1) : value v l = (value w l ^^ z) := by
    have hv : v l.1 = (w l.1 ^^ z) := by simp [v, xs, List.getD_eq_getElem?_getD, hl]
    simp only [value, hv]
    generalize w l.1 = u, l.2 = b
    cases u <;> cases b <;> cases z <;> rfl
  refine ⟨xs, by simp [xs], List.forall_mem_iff_getElem.mpr ?_⟩
  intro i hi
  obtain ⟨hlen, hb⟩ := hw _ (List.getElem_mem hi)
  obtain ⟨a, b, c, he⟩ := List.length_eq_three.mp hlen
  have hg := (forall_gadgets (P := nae w)).mp hs i hi
  rw [he] at hb hg ⊢
  obtain ⟨h₁, h₂⟩ := (gadget_sat (v := w)).mp hg
  apply (sat_three (v := v)).mpr
  rw [old (hb a (by simp)), old (hb b (by simp)), old (hb c (by simp))]
  exact recover_bits _ _ _ _ _ h₁ h₂

private theorem poly_transform : PolyRaw transform := by
  have add : PolyRaw (fun p : ℕ × ℕ => p.1 + p.2) := BinaryNatArith.natAdd_raw
  have bound : PolyRaw (fun s : NaeThreeSatInstance => s.1 + 1 + s.2.length) :=
    ((PolyRaw.fst.comp PolyRaw.succ).pair (PolyRaw.snd.comp PolyRaw.length)).comp add
  refine bound.pair (PolyRaw.listFlatMapIdx (f := fun s p => gadget s.1 p) PolyRaw.snd ?_)
  let Row := NaeThreeSatInstance × CNFClause × ℕ
  have anchor : PolyRaw (fun p : Row => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have wireIdx : PolyRaw (fun p : Row => p.1.1 + 1 + p.2.2) :=
    ((anchor.comp PolyRaw.succ).pair (PolyRaw.snd.comp PolyRaw.snd)).comp add
  have lit (j : ℕ) : PolyRaw (fun p : Row => slot p.2.1 j) :=
    ((PolyRaw.snd.comp PolyRaw.fst).pair (PolyRaw.const j)).comp PolyRaw.dropTakeOne
  exact PolyRaw.cons (((lit 0).append (lit 1)).append (wireIdx.pair (PolyRaw.const true)).singleton)
    ((PolyRaw.cons (wireIdx.pair (PolyRaw.const false))
      ((lit 2).append (anchor.pair (PolyRaw.const true)).singleton)).singleton)

private def unpack (x : List Bool) : NaeThreeSatInstance :=
  (bitDecode x).elim (0, [[]]) transform

private theorem poly_unpack : IsPolyTime unpack := by
  apply PolyRaw.decodeElim _ _ poly_transform
  · exact polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat polyCanonical_bool)))
  · open FrameLoop in
    exact polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat polyDecodable_bool)))

/-- **SAT reduces to NOT-ALL-EQUAL 3-SAT.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability: A Guide to the Theory of NP-Completeness* (1979), NOT-ALL-EQUAL 3-SAT; T. J.
Schaefer, "The complexity of satisfiability problems" (1978). -/
public theorem satDec_polyManyOneRed_naeThreeSat :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec naeThreeSatDec := by
  apply Karp.satDec_polyManyOneRed_sat3Dec.trans
  obtain ⟨f, hf, he, wf⟩ := MonotoneThreeSat.exists_sat3Dec_reduction_wellFormed
  refine ⟨fun x => bitEncode (unpack (f x)), (hf.comp poly_unpack).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  rw [he x]
  unfold MonotoneThreeSat.monotoneThreeSatDec naeThreeSatDec unpack
  rw [bitDecode_bitEncode]
  cases hd : bitDecode (α := NaeThreeSatInstance) (f x) with
  | none => simp [WellFormed]
  | some s =>
    have hm := wf x s hd
    have hw : WellFormed s := fun c hc => ⟨(hm c hc).1, (hm c hc).2.1⟩
    exact decide_eq_decide.mpr ⟨fun h => ⟨well_transform hw, extend_assignment hw h.2⟩,
      fun h => ⟨hm, restrict_assignment hw h.2⟩⟩

end MetaMathlibExt.Complexity.NPComplete.NaeThreeSat
