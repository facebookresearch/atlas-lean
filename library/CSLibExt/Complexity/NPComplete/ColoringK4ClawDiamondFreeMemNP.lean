/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ColoringK4ClawDiamondFreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Logics.Propositional.CookReckhowProperties
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# GRAPH K-COLORABILITY on (K_4, claw, diamond)-free graphs belongs to NP

`coloringK4ClawDiamondFree_mem_NP`: GRAPH K-COLORABILITY restricted to `(K_4, claw, diamond)`-free
graphs belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ColoringK4ClawDiamondFree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open GraphColoring (GraphColoringInstance Graph)
open GraphColoring.Verification (gcCheck)

/-! ### The edge list as numbers -/

-- `u` is an endpoint of an edge of the list `es`.
private def Touches (es : List (ℕ × ℕ)) (u : ℕ) : Prop :=
  ∃ e ∈ es, e.1 = u ∨ e.2 = u

-- `u` and `v` are joined by an edge of the list `es`, listed in either order.
private def Joined (es : List (ℕ × ℕ)) (u v : ℕ) : Prop :=
  (u, v) ∈ es ∨ (v, u) ∈ es

-- The adjacency table of a graph on `Fin 4`.
private abbrev Table := Fin 4 → Fin 4 → Bool

-- The numbers `f` are distinct and joined by edges of `es` exactly where the table `T` says.
private def Fits (T : Table) (es : List (ℕ × ℕ)) (f : Fin 4 → ℕ) : Prop :=
  ∀ i j, (f i = f j ↔ i = j) ∧ (Joined es (f i) (f j) ↔ T i j = true)

private theorem joined_iff_adj {a : GraphColoringInstance} (hw : GraphColoring.WellFormed a)
    (u v : Fin a.1) : Joined a.2.1 u v ↔ (Graph a).Adj u v := by
  simp only [Joined, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun h => ⟨fun huv => ?_, h⟩, And.right⟩
  subst huv
  rcases h with h | h <;> exact (hw.2 _ h).2.2.1 rfl

private theorem lt_of_touches {a : GraphColoringInstance} (hw : GraphColoring.WellFormed a)
    {u : ℕ} (hu : Touches a.2.1 u) : u < a.1 := by
  obtain ⟨e, he, rfl | rfl⟩ := hu
  exacts [(hw.2 e he).1, (hw.2 e he).2.1]

-- For a graph `H` on `Fin 4` with table `T` and no isolated vertex, an induced copy of `H` in
-- the graph of a well-formed instance is the same as four endpoints of listed edges that fit `T`.
private theorem fits_iff_isIndContained {H : SimpleGraph (Fin 4)} {T : Table}
    (hT : ∀ i j, H.Adj i j ↔ T i j = true) (hH : ∀ i, ∃ j, T i j = true)
    {a : GraphColoringInstance} (hw : GraphColoring.WellFormed a) :
    (∃ f : Fin 4 → ℕ, (∀ i, Touches a.2.1 (f i)) ∧ Fits T a.2.1 f) ↔
      H.IsIndContained (Graph a) := by
  constructor
  · rintro ⟨f, hf, hfit⟩
    let g : Fin 4 → Fin a.1 := fun i => ⟨f i, lt_of_touches hw (hf i)⟩
    have hg : Function.Injective g := fun i j h => (hfit i j).1.mp (congrArg Fin.val h)
    refine ⟨⟨⟨g, hg⟩, fun {i j} => ?_⟩⟩
    change (Graph a).Adj (g i) (g j) ↔ H.Adj i j
    rw [← joined_iff_adj hw, hT]
    exact (hfit i j).2
  · rintro ⟨g⟩
    refine ⟨fun i => (g i).val, fun i => ?_, fun i j =>
      ⟨Fin.val_injective.eq_iff.trans g.injective.eq_iff, ?_⟩⟩
    · obtain ⟨j, hij⟩ := hH i
      rcases (joined_iff_adj hw _ _).mpr (g.map_rel_iff.mpr ((hT i j).mpr hij)) with h | h
      · exact ⟨_, h, Or.inl rfl⟩
      · exact ⟨_, h, Or.inr rfl⟩
    · rw [joined_iff_adj hw, g.map_rel_iff, hT]

/-! ### Checks on the raw edge list -/

-- One frame `e` of the edge list holds the pair of numbers packed in `c`, in either order.
private def holds (c e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat (firstFrame c)) &&
      decide (decodeNat (afterFrame e) = decodeNat (afterFrame c)) ||
    decide (decodeNat (firstFrame e) = decodeNat (afterFrame c)) &&
      decide (decodeNat (afterFrame e) = decodeNat (firstFrame c))

-- An edge of the raw edge list `es` joins the numbers encoded by `u` and `v`.
private def adj (es u v : List Bool) : Bool :=
  anyF holds (delimit u ++ v) es

-- Some endpoint of an edge of the raw edge list `es` passes `P`.
private def anyEnd (es : List Bool) (P : List Bool → Bool) : Bool :=
  anyF (fun _ e => P (firstFrame e) || P (afterFrame e)) [] es

-- The endpoints `w` are distinct and joined by edges of `es` exactly where `T` says.
private def fits (T : Table) (es : List Bool) (w : Fin 4 → List Bool) : Bool :=
  (List.finRange 4).all fun i => (List.finRange 4).all fun j =>
    (decide (decodeNat (w i) = decodeNat (w j)) == decide (i = j)) &&
      (adj es (w i) (w j) == T i j)

-- Some four endpoints of edges of `es` fit `T`.
private def spans (T : Table) (es : List Bool) : Bool :=
  anyEnd es fun a => anyEnd es fun b => anyEnd es fun c => anyEnd es fun d =>
    fits T es ![a, b, c, d]

private theorem adj_iff {E : List Bool} {es : List (ℕ × ℕ)} (hd : bitDecode E = some es)
    (u v : List Bool) : adj E u v = true ↔ Joined es (decodeNat u) (decodeNat v) := by
  classical
  unfold adj
  rw [anyF_decode (Q := fun e => decide (e = (decodeNat u, decodeNat v) ∨
    e = (decodeNat v, decodeNat u))) hd, List.any_eq_true]
  · simp only [decide_eq_true_eq, Joined]
    constructor
    · rintro ⟨e, he, rfl | rfl⟩
      exacts [Or.inl he, Or.inr he]
    · rintro (h | h)
      exacts [⟨_, h, Or.inl rfl⟩, ⟨_, h, Or.inr rfl⟩]
  · rintro b ⟨x, y⟩ hb
    obtain ⟨hx, hy⟩ := decode_pair_fields hb
    simp only [holds, firstFrame_delimit, afterFrame_delimit]
    rw [Option.some.inj hx, Option.some.inj hy]
    simp only [Prod.mk.injEq, Bool.decide_or, Bool.decide_and]

private theorem anyEnd_iff {E : List Bool} {es : List (ℕ × ℕ)} {P : List Bool → Bool}
    {Q : ℕ → Prop} (hd : bitDecode E = some es) (hP : ∀ u, P u = true ↔ Q (decodeNat u)) :
    anyEnd E P = true ↔ ∃ u, Touches es u ∧ Q u := by
  classical
  unfold anyEnd
  rw [anyF_decode (Q := fun e => decide (Q e.1 ∨ Q e.2)) hd, List.any_eq_true]
  · simp only [decide_eq_true_eq, Touches]
    constructor
    · rintro ⟨e, he, h | h⟩
      exacts [⟨_, ⟨e, he, Or.inl rfl⟩, h⟩, ⟨_, ⟨e, he, Or.inr rfl⟩, h⟩]
    · rintro ⟨u, ⟨e, he, rfl | rfl⟩, h⟩
      exacts [⟨e, he, Or.inl h⟩, ⟨e, he, Or.inr h⟩]
  · rintro b ⟨x, y⟩ hb
    obtain ⟨hx, hy⟩ := decode_pair_fields hb
    rw [Bool.eq_iff_iff, Bool.or_eq_true, hP, hP, decide_eq_true_eq, Option.some.inj hx,
      Option.some.inj hy]

private theorem fits_iff (T : Table) {E : List Bool} {es : List (ℕ × ℕ)}
    (hd : bitDecode E = some es) (w : Fin 4 → List Bool) :
    fits T E w = true ↔ Fits T es fun i => decodeNat (w i) := by
  have key (i j : Fin 4) : ((decide (decodeNat (w i) = decodeNat (w j)) == decide (i = j)) &&
      (adj E (w i) (w j) == T i j)) = true ↔ (decodeNat (w i) = decodeNat (w j) ↔ i = j) ∧
      (Joined es (decodeNat (w i)) (decodeNat (w j)) ↔ T i j = true) := by
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq, decide_eq_decide, Bool.eq_iff_iff, adj_iff hd]
  simp only [fits, Fits, List.all_eq_true, List.mem_finRange, forall_const, key]

private theorem spans_iff (T : Table) {E : List Bool} {es : List (ℕ × ℕ)}
    (hd : bitDecode E = some es) :
    spans T E = true ↔ ∃ f : Fin 4 → ℕ, (∀ i, Touches es (f i)) ∧ Fits T es f := by
  have h : spans T E = true ↔ ∃ a, Touches es a ∧ ∃ b, Touches es b ∧ ∃ c, Touches es c ∧
      ∃ d, Touches es d ∧ Fits T es ![a, b, c, d] := by
    refine anyEnd_iff hd fun a => anyEnd_iff hd fun b => anyEnd_iff hd fun c =>
      anyEnd_iff hd fun d => ?_
    rw [fits_iff T hd]
    have hw : (fun i => decodeNat ((![a, b, c, d] : Fin 4 → List Bool) i)) =
        ![decodeNat a, decodeNat b, decodeNat c, decodeNat d] := by
      funext i
      fin_cases i <;> rfl
    rw [hw]
  rw [h]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, d, hd', hf⟩
    refine ⟨![a, b, c, d], fun i => ?_, hf⟩
    fin_cases i <;> assumption
  · rintro ⟨f, hf, hfit⟩
    refine ⟨f 0, hf 0, f 1, hf 1, f 2, hf 2, f 3, hf 3, ?_⟩
    have hf4 : (![f 0, f 1, f 2, f 3] : Fin 4 → ℕ) = f := by
      funext i
      fin_cases i <;> rfl
    rwa [hf4]

private theorem spans_eq_false_iff {H : SimpleGraph (Fin 4)} {T : Table}
    (hT : ∀ i j, H.Adj i j ↔ T i j = true) (hH : ∀ i, ∃ j, T i j = true)
    {a : GraphColoringInstance} (hw : GraphColoring.WellFormed a) {E : List Bool}
    (hd : bitDecode E = some a.2.1) :
    spans T E = false ↔ ¬ H.IsIndContained (Graph a) := by
  rw [← Bool.not_eq_true, spans_iff T hd, fits_iff_isIndContained hT hH hw]

/-! ### Polynomial time -/

-- A conjunction over a fixed list of polynomial-time tests is polynomial-time.
private theorem polyAll {α : Type} (L : List α) {f : α → List Bool → Bool}
    (hf : ∀ i ∈ L, IsPolyTime (f i)) : IsPolyTime fun s => L.all fun i => f i s := by
  induction L with
  | nil => exact Cslib.Complexity.isPolyTime_const true
  | cons i L ih =>
    exact IsPolyTime.combine Bool.and (hf i (by simp))
      (ih fun j hj => hf j (List.mem_cons_of_mem i hj))

private theorem polyAdj {es u v : List Bool → List Bool} (hes : IsPolyTime es)
    (hu : IsPolyTime u) (hv : IsPolyTime v) : IsPolyTime fun s => adj (es s) (u s) (v s) := by
  -- In `holds c e`, the frame `e` is read through `afterFrame` and the pair `c` through
  -- `firstFrame`.
  have e₁ := polyAfterFrame.comp polyFirstFrame
  have e₂ := polyAfterFrame.comp polyAfterFrame
  have c₁ := polyFirstFrame.comp polyFirstFrame
  have c₂ := polyFirstFrame.comp polyAfterFrame
  have hh : IsPolyTime fun s => holds (firstFrame s) (afterFrame s) :=
    IsPolyTime.combine Bool.or
      (IsPolyTime.combine Bool.and (polyNatEq e₁ c₁) (polyNatEq e₂ c₂))
      (IsPolyTime.combine Bool.and (polyNatEq e₁ c₂) (polyNatEq e₂ c₁))
  exact polyAnyF (P := holds) hh (polyPack hu hv) hes

-- The body `P` reads the input through its first argument, so the scans can be nested.
private theorem polyAnyEnd {es : List Bool → List Bool} {P : List Bool → List Bool → Bool}
    (hes : IsPolyTime es)
    (hP : ∀ c u : List Bool → List Bool, IsPolyTime c → IsPolyTime u →
      IsPolyTime fun s => P (c s) (u s)) :
    IsPolyTime fun s => anyEnd (es s) (P s) := by
  have h := polyAnyF (P := fun s e => P s (firstFrame e) || P s (afterFrame e))
    (IsPolyTime.combine Bool.or (hP _ _ polyFirstFrame (polyAfterFrame.comp polyFirstFrame))
      (hP _ _ polyFirstFrame (polyAfterFrame.comp polyAfterFrame)))
    (c := id) ⟨Turing.idComputableInPolyTime bitEncode⟩ hes
  simpa only [anyEnd, anyF, id_eq] using h

private theorem polyFits (T : Table) {es a b c d : List Bool → List Bool} (hes : IsPolyTime es)
    (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c) (hd : IsPolyTime d) :
    IsPolyTime fun s => fits T (es s) ![a s, b s, c s, d s] := by
  have hw (i : Fin 4) : IsPolyTime fun s => (![a s, b s, c s, d s] : Fin 4 → List Bool) i := by
    fin_cases i
    exacts [ha, hb, hc, hd]
  refine polyAll _ fun i _ => polyAll _ fun j _ => ?_
  exact IsPolyTime.combine Bool.and
    (IsPolyTime.combine (· == ·) (polyNatEq (hw i) (hw j))
      (Cslib.Complexity.isPolyTime_const _))
    (IsPolyTime.combine (· == ·) (polyAdj hes (hw i) (hw j))
      (Cslib.Complexity.isPolyTime_const _))

private theorem polySpans (T : Table) {es : List Bool → List Bool} (hes : IsPolyTime es) :
    IsPolyTime fun s => spans T (es s) := by
  unfold spans
  refine polyAnyEnd hes fun c₁ a h₁ ha => ?_
  refine polyAnyEnd (h₁.comp hes) fun c₂ b h₂ hb => ?_
  refine polyAnyEnd (h₂.comp (h₁.comp hes)) fun c₃ c h₃ hc => ?_
  refine polyAnyEnd (h₃.comp (h₂.comp (h₁.comp hes))) fun c₄ d h₄ hd => ?_
  exact polyFits T (h₄.comp (h₃.comp (h₂.comp (h₁.comp hes))))
    (h₄.comp (h₃.comp (h₂.comp ha))) (h₄.comp (h₃.comp hb)) (h₄.comp hc) hd

/-! ### The three forbidden graphs -/

-- `K_4`: all distinct vertices are adjacent.
private def k4Table : Table := fun i j => i != j

-- The claw with centre `0`: exactly one of the two vertices is `0`.
private def clawTable : Table := fun i j => (i == 0) != (j == 0)

-- The diamond: all distinct vertices are adjacent except `0` and `1`.
private def diamondTable : Table := fun i j => i != j && i.val + j.val != 1

private theorem k4_adj (i j : Fin 4) : (⊤ : SimpleGraph (Fin 4)).Adj i j ↔ k4Table i j = true := by
  simp [k4Table]

private theorem claw_adj (i j : Fin 4) :
    (SimpleGraph.starGraph (0 : Fin 4)).Adj i j ↔ clawTable i j = true := by
  rw [SimpleGraph.starGraph_adj]
  fin_cases i <;> fin_cases j <;> simp [clawTable]

private theorem diamond_adj (i j : Fin 4) : diamond.Adj i j ↔ diamondTable i j = true := by
  fin_cases i <;> fin_cases j <;> simp [diamond, diamondTable]

private def clawIso :
    completeBipartiteGraph (Fin 1) (Fin 3) ≃g SimpleGraph.starGraph (0 : Fin 4) where
  toEquiv := finSumFinEquiv
  map_rel_iff' {a b} := by
    rw [claw_adj, completeBipartiteGraph_adj]
    rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;> decide

/-! ### The verifier -/

-- The verifier runs the GRAPH K-COLORABILITY verifier `gcCheck` on the certificate and checks
-- the class conditions, which need no certificate: `K` is positive and no four endpoints of
-- listed edges span a `K_4`, an induced claw or an induced diamond. Every vertex of these three
-- graphs has a neighbour, so a copy of one of them in the graph of an instance uses only
-- endpoints of listed edges, and the checks never enumerate the vertices, whose number is written
-- in binary.
private def restriction (x : List Bool) : Bool :=
  decide (0 < decodeNat (afterFrame (afterFrame x))) &&
      !spans k4Table (firstFrame (afterFrame x)) &&
    !spans clawTable (firstFrame (afterFrame x)) && !spans diamondTable (firstFrame (afterFrame x))

private theorem polyRestriction : IsPolyTime restriction := by
  have hE := polyAfterFrame.comp polyFirstFrame
  have hK := polyAfterFrame.comp polyAfterFrame
  exact IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and
    (polyNatLt (Cslib.Complexity.isPolyTime_const []) hK) (polyNotB (polySpans k4Table hE)))
    (polyNotB (polySpans clawTable hE))) (polyNotB (polySpans diamondTable hE))

private theorem restriction_iff {x : List Bool} {a : GraphColoringInstance}
    (hx : bitDecode x = some a) (hw : GraphColoring.WellFormed a) :
    restriction x = true ↔ 0 < a.2.2 ∧ (Graph a).CliqueFree 4 ∧
      ¬ (completeBipartiteGraph (Fin 1) (Fin 3)).IsIndContained (Graph a) ∧
      ¬ diamond.IsIndContained (Graph a) := by
  obtain ⟨-, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  have hfree (H : SimpleGraph (Fin 4)) (T : Table) (hT : ∀ i j, H.Adj i j ↔ T i j = true)
      (hH : ∀ i, ∃ j, T i j = true) :=
    spans_eq_false_iff hT hH hw he
  have hclaw : (completeBipartiteGraph (Fin 1) (Fin 3)).IsIndContained (Graph a) ↔
      (SimpleGraph.starGraph (0 : Fin 4)).IsIndContained (Graph a) :=
    ⟨fun h => clawIso.symm.isIndContained.trans h, fun h => clawIso.isIndContained.trans h⟩
  have hk4 : (Graph a).CliqueFree 4 ↔ ¬ (⊤ : SimpleGraph (Fin 4)).IsIndContained (Graph a) := by
    rw [SimpleGraph.top_isIndContained_iff_top_isContained, iff_not_comm,
      SimpleGraph.not_cliqueFree_iff_top_isContained]
  simp only [restriction, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    (Option.some.inj hk : decodeNat (afterFrame (afterFrame x)) = a.2.2),
    hfree _ _ k4_adj (by decide), hfree _ _ claw_adj (by decide),
    hfree _ _ diamond_adj (by decide), hclaw, hk4, and_assoc]

private theorem decision_iff (x : List Bool) : coloringK4ClawDiamondFreeDec x = true ↔
    GraphColoring.graphColoringDec x = true ∧ restriction x = true := by
  unfold coloringK4ClawDiamondFreeDec GraphColoring.graphColoringDec
  cases hx : bitDecode (α := GraphColoringInstance) x with
  | none => simp
  | some a =>
    simp only [decide_eq_true_eq]
    unfold WellFormed
    by_cases hw : GraphColoring.WellFormed a
    · rw [restriction_iff hx hw]
      tauto
    · simp [hw]

/-- **GRAPH K-COLORABILITY on `(K_4, claw, diamond)`-free graphs belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem coloringK4ClawDiamondFree_mem_NP :
    coloringK4ClawDiamondFreeDec ∈ Cslib.Complexity.NP := by
  refine ⟨GraphColoring.Verification.witnessBound, fun q => gcCheck q.1 q.2 && restriction q.1,
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyCombinePair
      GraphColoring.Verification.isPolyTime_gcCheck
      (Cslib.Complexity.isPolyTime_fst.comp polyRestriction), fun x => ?_⟩
  simp only [decision_iff, GraphColoring.Verification.graphColoringDec_iff, Bool.and_eq_true,
    ← and_assoc, exists_and_right]

end MetaMathlibExt.Complexity.NPComplete.ColoringK4ClawDiamondFree
