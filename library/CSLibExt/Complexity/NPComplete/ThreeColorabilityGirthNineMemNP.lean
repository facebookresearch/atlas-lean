/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityGirthNineDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.FixedKColorability
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# 3-colorability of graphs of girth at least nine belongs to NP

Keep the sparse certificate and verifier for fixed three-colorability. In addition, for each
edge `ab`, search for a walk of length at most seven from `b` to `a` avoiding that edge. Such a
walk shortens to a path, which closes with `ab` to give a cycle of length at most eight. Conversely,
removing the first edge of a short cycle gives such a walk, possibly in reverse.

At every step the search scans the edge list rather than enumerating the vertices. The depth is
fixed, so the frame loops take polynomial time even for a large binary count of isolated vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityGirthNine

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability SimpleGraph
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open GraphColoring (Graph GraphColoringInstance)

/-! ### Walks avoiding one edge -/

-- From `x` to `a` in at most `k` steps, without using the edge between `a` and `b`.
private def detour (E : List (ℕ × ℕ)) (a b : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x = a)
  | k + 1, x => decide (x = a) || E.any fun e =>
      decide (s(a, b) ≠ s(e.1, e.2)) &&
        ((decide (x = e.1) && detour E a b k e.2) || (decide (x = e.2) && detour E a b k e.1))

private theorem detour_iff {i : GraphColoringInstance} (hw : GraphColoring.WellFormed i)
    (a b : Fin i.1) (k : ℕ) (x : Fin i.1) :
    detour i.2.1 a b k x = true ↔
      ∃ p : (Graph i).Walk x a, p.length ≤ k ∧ s(a, b) ∉ p.edges := by
  induction k generalizing x with
  | zero =>
    rw [detour, decide_eq_true_eq, ← Fin.ext_iff]
    constructor
    · rintro rfl
      exact ⟨.nil, le_rfl, by simp⟩
    · rintro ⟨p, hp, -⟩
      cases p with
      | nil => rfl
      | cons => simp at hp
  | succ k ih =>
    simp only [detour, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]
    constructor
    · rintro (heq | ⟨⟨u, v⟩, he, hne, hstep⟩)
      · obtain rfl := Fin.ext heq
        exact ⟨.nil, Nat.zero_le _, by simp⟩
      obtain ⟨hu, hv, huv, -⟩ := hw.2 (u, v) he
      let y : Fin i.1 := ⟨u, hu⟩
      let z : Fin i.1 := ⟨v, hv⟩
      have hadj : (Graph i).Adj y z := ⟨fun h => huv (congrArg Fin.val h), Or.inl he⟩
      have hd : s(a, b) ≠ s(y, z) := by
        simpa only [ne_eq, Sym2.eq_iff, Fin.ext_iff, y, z] using hne
      rcases hstep with ⟨hx, hq⟩ | ⟨hx, hq⟩
      · have : x = y := Fin.ext hx
        subst x
        obtain ⟨p, hp, hd'⟩ := (ih z).mp hq
        exact ⟨.cons hadj p, Nat.succ_le_succ hp, by simp [hd, hd']⟩
      · have : x = z := Fin.ext hx
        subst x
        obtain ⟨p, hp, hd'⟩ := (ih y).mp hq
        have hdRev : s(a, b) ≠ s(z, y) := by rwa [Sym2.eq_swap (a := z)]
        exact ⟨.cons hadj.symm p, Nat.succ_le_succ hp, by simp [hdRev, hd']⟩
    · rintro ⟨p, hp, hd⟩
      cases p with
      | nil => exact Or.inl rfl
      | @cons _ y _ hxy q =>
        rw [Walk.length_cons, Nat.succ_le_succ_iff] at hp
        rw [Walk.edges_cons, List.mem_cons, not_or] at hd
        have hne : s(a.val, b.val) ≠ s(x.val, y.val) := by
          simpa only [ne_eq, Sym2.eq_iff, Fin.ext_iff] using hd.1
        have hq := (ih y).mpr ⟨q, hp, hd.2⟩
        change x ≠ y ∧ ((x.val, y.val) ∈ i.2.1 ∨ (y.val, x.val) ∈ i.2.1) at hxy
        right
        rcases hxy.2 with he | he
        · exact ⟨_, he, hne, Or.inl ⟨rfl, hq⟩⟩
        · rw [Sym2.eq_swap (a := x.val)] at hne
          exact ⟨_, he, hne, Or.inr ⟨rfl, hq⟩⟩

public def shortCycle (E : List (ℕ × ℕ)) : Bool := E.any fun e => detour E e.1 e.2 7 e.2

public theorem shortCycle_iff {i : GraphColoringInstance} (hw : GraphColoring.WellFormed i) :
    shortCycle i.2.1 = false ↔ 9 ≤ (Graph i).egirth := by
  rw [← Bool.not_eq_true, shortCycle, List.any_eq_true, le_egirth]
  constructor
  · intro h a w hc
    cases w with
    | nil => exact absurd .nil hc.not_nil
    | @cons _ b _ hab p =>
      have hd := ((Walk.cons_isCycle_iff p hab).mp hc).2
      rw [Walk.length_cons]
      norm_cast
      by_contra! hlen
      apply h
      change a ≠ b ∧ ((a.val, b.val) ∈ i.2.1 ∨ (b.val, a.val) ∈ i.2.1) at hab
      rcases hab.2 with he | he
      · exact ⟨_, he, (detour_iff hw a b 7 b).mpr ⟨p, by omega, hd⟩⟩
      · rw [Sym2.eq_swap] at hd
        exact ⟨_, he, (detour_iff hw b a 7 a).mpr
          ⟨p.reverse, by rw [Walk.length_reverse]; omega, by simpa using hd⟩⟩
  · rintro hg ⟨⟨u, v⟩, he, h⟩
    obtain ⟨hu, hv, huv, -⟩ := hw.2 (u, v) he
    let a : Fin i.1 := ⟨u, hu⟩
    let b : Fin i.1 := ⟨v, hv⟩
    have hab : (Graph i).Adj a b := ⟨fun e => huv (congrArg Fin.val e), Or.inl he⟩
    obtain ⟨p, hp, hd⟩ := (detour_iff hw a b 7 b).mp h
    have hc := (Walk.cons_isCycle_iff p.bypass hab).mpr
      ⟨p.bypass_isPath, fun hm => hd (p.edges_bypass_subset_edges hm)⟩
    have hlen := hg a _ hc
    rw [Walk.length_cons] at hlen
    norm_cast at hlen
    have := p.length_bypass_le_length
    omega

/-! ### Searching the encoded edge list -/

-- Read an endpoint pair and an edge list without checking their syntax. The fixed-color
-- verifier already rejects any input that does not decode.
private def edgePayload (e : List Bool) : ℕ × ℕ :=
  (decodeNat (firstFrame e), decodeNat (afterFrame e))

public def edgeFrames (s : List Bool) : List (ℕ × ℕ) :=
  ((undelimitBlocks s).getD []).map edgePayload

public theorem edgeFrames_eq {s : List Bool} {E : List (ℕ × ℕ)} (h : bitDecode s = some E) :
    edgeFrames s = E := by
  change (undelimitBlocks s).bind (List.mapM bitDecode) = some E at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  simp only [edgeFrames, hb, Option.getD_some]
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
  refine (List.mapM_eq_some_iff_forall₂.mp hm).imp ?_
  intro e p he
  obtain ⟨h₁, h₂⟩ := decode_pair_fields he
  exact Prod.ext (Option.some.inj h₁) (Option.some.inj h₂)

-- Each iteration receives the same context and the two decoded endpoints of its edge.
private theorem polyAnyEdge (P : List Bool → ℕ × ℕ → Bool)
    (hP : IsPolyTime fun s => P (firstFrame s) (edgePayload (afterFrame s)))
    {c E : List Bool → List Bool} (hc : IsPolyTime c) (hE : IsPolyTime E) :
    IsPolyTime fun s => (edgeFrames (E s)).any (P (c s)) := by
  have h := polyAnyF (P := fun t e => P t (edgePayload e)) hP hc hE
  convert h using 2 with s
  unfold edgeFrames anyF
  cases undelimitBlocks (E s) with
  | none => rfl
  | some bs => exact List.any_map

private theorem polyDifferentEdge {a b u v : List Bool → List Bool}
    (ha : IsPolyTime a) (hb : IsPolyTime b) (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => decide (s(decodeNat (a s), decodeNat (b s)) ≠
      s(decodeNat (u s), decodeNat (v s))) := by
  have h := polyNotB (combine Bool.or (combine Bool.and (polyNatEq ha hu) (polyNatEq hb hv))
    (combine Bool.and (polyNatEq ha hv) (polyNatEq hb hu)))
  convert h using 2 with s
  simp [ne_eq]

private theorem polyDetour (k : ℕ) {E a b x : List Bool → List Bool}
    (hE : IsPolyTime E) (ha : IsPolyTime a) (hb : IsPolyTime b) (hx : IsPolyTime x) :
    IsPolyTime fun s => detour (edgeFrames (E s)) (decodeNat (a s)) (decodeNat (b s)) k
      (decodeNat (x s)) := by
  induction k generalizing E a b x with
  | zero => exact polyNatEq hx ha
  | succ k ih =>
    -- Pack the forbidden edge, current vertex and original list for each recursive call.
    let step := fun (t : List Bool) (e : ℕ × ℕ) =>
      let i := decodeNat (firstFrame t)
      let j := decodeNat (firstFrame (afterFrame t))
      let y := decodeNat (firstFrame (afterFrame (afterFrame t)))
      let es := edgeFrames (afterFrame (afterFrame (afterFrame t)))
      decide (s(i, j) ≠ s(e.1, e.2)) &&
        ((decide (y = e.1) && detour es i j k e.2) || (decide (y = e.2) && detour es i j k e.1))
    have hF := polyFirstFrame
    have hA := polyAfterFrame
    have hi := hF.comp hF
    have hj := (hF.comp hA).comp hF
    have hy := ((hF.comp hA).comp hA).comp hF
    have hes := ((hF.comp hA).comp hA).comp hA
    have hu := hA.comp hF
    have hv := hA.comp hA
    have hstep : IsPolyTime fun s => step (firstFrame s) (edgePayload (afterFrame s)) :=
      combine Bool.and (polyDifferentEdge hi hj hu hv) (combine Bool.or
        (combine Bool.and (polyNatEq hy hu) (ih hes hi hj hv))
        (combine Bool.and (polyNatEq hy hv) (ih hes hi hj hu)))
    have h := combine Bool.or (polyNatEq hx ha)
      (polyAnyEdge step hstep (polyPack ha (polyPack hb (polyPack hx hE))) hE)
    simpa only [step, firstFrame_delimit, afterFrame_delimit, detour] using h

@[expose] public def girthTest (s : List Bool) : Bool :=
  !shortCycle (edgeFrames (firstFrame (afterFrame s)))

public theorem polyGirthTest : IsPolyTime girthTest := by
  have hE := polyAfterFrame.comp polyFirstFrame
  have hv := polyAfterFrame.comp polyAfterFrame
  exact polyNotB (polyAnyEdge (fun t e => detour (edgeFrames t) e.1 e.2 7 e.2)
    (polyDetour 7 polyFirstFrame hE hv hv) hE hE)

/-! ### Restricting fixed three-colorability -/

open FixedKColorability (fixedKColorabilityDec fixedKColorabilityDec_mem_NP)

private theorem decision_eq (x : List Bool) :
    threeColorabilityGirthNineDec x = (fixedKColorabilityDec 3 x && girthTest x) := by
  classical
  delta threeColorabilityGirthNineDec fixedKColorabilityDec
  cases hx : bitDecode (α := GraphColoringInstance) x with
  | none => rfl
  | some i =>
    have hE := (decode_pair_fields (decode_pair_fields hx).2).1
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
      WellFormed, FixedKColorability.WellFormed, girthTest, edgeFrames_eq hE, Bool.not_eq_true']
    by_cases hw : GraphColoring.WellFormed i
    · rw [shortCycle_iff hw]
      tauto
    · simp [hw]

/-- **3-COLORABILITY OF GRAPHS OF GIRTH AT LEAST 9 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem threeColorabilityGirthNine_mem_NP :
    threeColorabilityGirthNineDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, R, hR, hiff⟩ := fixedKColorabilityDec_mem_NP 3
  refine ⟨p, fun q => R q && girthTest q.1,
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyCombinePair hR
      (Cslib.Complexity.isPolyTime_fst.comp polyGirthTest), fun x => ?_⟩
  simp only [decision_eq, Bool.and_eq_true, hiff, ← and_assoc, exists_and_right]

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityGirthNine
