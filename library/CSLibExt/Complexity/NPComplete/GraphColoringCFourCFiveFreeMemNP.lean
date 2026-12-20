/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.GraphColoringCFourCFiveFreeDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Logics.Propositional.CookReckhowProperties
import Mathlib.Data.Fin.Tuple.Basic

/-!
# GRAPH K-COLORABILITY on (C₄, C₅)-free graphs belongs to NP

Keep the sparse certificate for unrestricted graph coloring. In addition to checking the
color bound, search for each forbidden induced cycle among tuples of edge endpoints. Every
vertex of a cycle is incident to an edge, so this suffices even when the binary vertex count
is exponentially larger than the edge list. Each tuple coordinate adds just one frame loop,
and the number of coordinates is fixed independently of the input.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringCFourCFiveFree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open GraphColoring (GraphColoringInstance Graph)

private abbrev Bits := List Bool

-- Package a Boolean implementation with its specification so that the tuple search can be
-- stated directly in terms of natural numbers, without choosing encodings for its variables.
private def Test (P : Bits → Prop) : Prop :=
  ∃ t : Bits → Bool, IsPolyTime t ∧ ∀ s, t s = true ↔ P s

variable {P Q : Bits → Prop}

private theorem Test.congr (h : Test P) (he : ∀ s, P s ↔ Q s) : Test Q := by
  obtain ⟨t, ht, hs⟩ := h
  exact ⟨t, ht, fun s => (hs s).trans (he s)⟩

private theorem Test.const (p : Prop) : Test (fun _ => p) := by
  classical
  exact ⟨_, Cslib.Complexity.isPolyTime_const (decide p), fun _ => decide_eq_true_iff⟩

private theorem Test.and (hp : Test P) (hq : Test Q) : Test (fun s => P s ∧ Q s) := by
  obtain ⟨p, h₁, h₂⟩ := hp
  obtain ⟨q, h₃, h₄⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.and h₁ h₃, fun s => by rw [Bool.and_eq_true, h₂, h₄]⟩

private theorem Test.or (hp : Test P) (hq : Test Q) : Test (fun s => P s ∨ Q s) := by
  obtain ⟨p, h₁, h₂⟩ := hp
  obtain ⟨q, h₃, h₄⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.or h₁ h₃, fun s => by rw [Bool.or_eq_true, h₂, h₄]⟩

private theorem Test.iff (hp : Test P) (hq : Test Q) : Test (fun s => P s ↔ Q s) := by
  obtain ⟨p, h₁, h₂⟩ := hp
  obtain ⟨q, h₃, h₄⟩ := hq
  exact ⟨_, IsPolyTime.combine (· == ·) h₁ h₃, fun s => by
    rw [beq_iff_eq, Bool.eq_iff_iff, h₂, h₄]⟩

private theorem Test.not (hp : Test P) : Test (fun s => ¬ P s) := by
  obtain ⟨p, h₁, h₂⟩ := hp
  exact ⟨_, polyNotB h₁, fun s => by simp only [← h₂, Bool.not_eq_true, Bool.not_eq_true']⟩

private theorem Test.eq {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    Test (fun s => decodeNat (u s) = decodeNat (v s)) :=
  ⟨_, polyNatEq hu hv, fun _ => decide_eq_true_iff⟩

private theorem Test.all {k : ℕ} {R : Bits → Fin k → Prop} (h : ∀ i, Test (fun s => R s i)) :
    Test (fun s => ∀ i, R s i) := by
  induction k with
  | zero => exact (Test.const True).congr fun s => by simp
  | succ k ih =>
    exact ((h 0).and (ih (R := fun s i => R s i.succ) fun i => h i.succ)).congr
      fun _ => Fin.forall_fin_succ.symm

/-! ## Quantification over edge endpoints -/

-- Total projections for use on arbitrary bit strings. The coloring verifier rejects malformed
-- instances separately, so only their agreement with successful decoding matters here.
private def readEdge (b : Bits) : ℕ × ℕ := (decodeNat (firstFrame b), decodeNat (afterFrame b))

private def edges (x : Bits) : List (ℕ × ℕ) :=
  ((undelimitBlocks x).getD []).map readEdge

private theorem edges_decode {x : Bits} {es : List (ℕ × ℕ)} (h : bitDecode x = some es) :
    edges x = es := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some es at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [edges, hb, Option.getD_some, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
  apply (List.mapM_eq_some_iff_forall₂.mp hm).imp
  rintro b ⟨a, d⟩ hd
  obtain ⟨ha, hd'⟩ := decode_pair_fields hd
  exact Prod.ext (Option.some.inj ha) (Option.some.inj hd')

private theorem Test.edge {E : Bits → Bits} (hE : IsPolyTime E) (R : Bits → ℕ × ℕ → Prop)
    (h : Test (fun s => R (firstFrame s) (readEdge (afterFrame s)))) :
    Test (fun s => ∃ e ∈ edges (E s), R s e) := by
  obtain ⟨t, ht, hs⟩ := h
  have hid : IsPolyTime (fun s : Bits => s) := isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst
  refine ⟨_, polyAnyF (P := fun c b => t (delimit c ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp ht) hid hE, fun s => ?_⟩
  cases hb : undelimitBlocks (E s) <;> simp [anyF, edges, hb, hs]

private def Endpoint (es : List (ℕ × ℕ)) (u : ℕ) : Prop :=
  ∃ e ∈ es, u = e.1 ∨ u = e.2

private theorem Test.endpoint {E : Bits → Bits} (hE : IsPolyTime E) (R : Bits → ℕ → Prop)
    (h : ∀ u : Bits → Bits, IsPolyTime u → Test (fun s => R (firstFrame s) (decodeNat (u s)))) :
    Test (fun s => ∃ u, Endpoint (edges (E s)) u ∧ R s u) := by
  refine (Test.edge hE (fun s e => R s e.1 ∨ R s e.2)
    ((h _ (polyAfterFrame.comp polyFirstFrame)).or
      (h _ (polyAfterFrame.comp polyAfterFrame)))).congr fun s => ?_
  constructor
  · rintro ⟨e, he, h₁ | h₂⟩
    · exact ⟨_, ⟨e, he, Or.inl rfl⟩, h₁⟩
    · exact ⟨_, ⟨e, he, Or.inr rfl⟩, h₂⟩
  · rintro ⟨_, ⟨e, he, rfl | rfl⟩, hr⟩
    · exact ⟨e, he, Or.inl hr⟩
    · exact ⟨e, he, Or.inr hr⟩

-- At each level the first frame holds the old input and the remaining bits hold one edge.
-- The body can therefore read the old input and all previously bound coordinates in polynomial
-- time. Induction is on a fixed arity, not on a number read from the input.
private theorem Test.tuple {k : ℕ} {E : Bits → Bits} (hE : IsPolyTime E)
    (R : Bits → (Fin k → ℕ) → Prop)
    (h : ∀ c : Bits → Bits, IsPolyTime c → ∀ v : Fin k → Bits → Bits, (∀ i, IsPolyTime (v i)) →
      Test (fun s => R (c s) (fun i => decodeNat (v i s)))) :
    Test (fun s => ∃ f, (∀ i, Endpoint (edges (E s)) (f i)) ∧ R s f) := by
  induction k generalizing E with
  | zero =>
    have hid : IsPolyTime (fun s : Bits => s) := isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst
    refine (h _ hid Fin.elim0 (fun i => i.elim0)).congr fun s => ?_
    constructor
    · exact fun hr => ⟨_, fun i => i.elim0, hr⟩
    · rintro ⟨f, -, hr⟩
      rwa [← Subsingleton.elim f (fun i => decodeNat ((Fin.elim0 i : Bits → Bits) s))]
  | succ k ih =>
    refine (Test.endpoint hE (fun s a => ∃ f : Fin k → ℕ,
      (∀ i, Endpoint (edges (E s)) (f i)) ∧ R s (Fin.cons a f)) ?_).congr ?_
    · intro u hu
      apply ih (polyFirstFrame.comp hE) (fun s f => R (firstFrame s) (Fin.cons (decodeNat (u s)) f))
      intro c hc v hv
      let w : Fin (k + 1) → Bits → Bits := Fin.cons (u ∘ c) v
      have hw : ∀ i, IsPolyTime (w i) := Fin.forall_fin_succ.mpr ⟨hc.comp hu, hv⟩
      refine (h _ (hc.comp polyFirstFrame) w hw).congr fun s => ?_
      have he : (fun i => decodeNat (w i s)) =
          (Fin.cons (decodeNat (u (c s))) (fun i => decodeNat (v i s)) : Fin (k + 1) → ℕ) := by
        funext i
        cases i using Fin.cases <;> rfl
      rw [he]
      rfl
    · intro s
      simp only [Fin.exists_fin_succ_pi, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
        and_assoc, exists_and_left]

/-! ## Checking all pairs of coordinates -/

private theorem Test.pairMem {E u v : Bits → Bits} (hE : IsPolyTime E)
    (hu : IsPolyTime u) (hv : IsPolyTime v) :
    Test (fun s => (decodeNat (u s), decodeNat (v s)) ∈ edges (E s)) := by
  refine (Test.edge hE (fun s e => e.1 = decodeNat (u s) ∧ e.2 = decodeNat (v s))
    ((Test.eq (polyAfterFrame.comp polyFirstFrame) (polyFirstFrame.comp hu)).and
      (Test.eq (polyAfterFrame.comp polyAfterFrame) (polyFirstFrame.comp hv)))).congr fun s => ?_
  constructor
  · rintro ⟨⟨a, b⟩, he, ha, hb⟩
    rwa [← ha, ← hb]
  · exact fun he => ⟨_, he, rfl, rfl⟩

private def Linked (es : List (ℕ × ℕ)) (u v : ℕ) : Prop :=
  u ≠ v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es)

private def Matches {k : ℕ} (H : SimpleGraph (Fin k)) (es : List (ℕ × ℕ)) : Prop :=
  ∃ f : Fin k → ℕ, (∀ i, Endpoint es (f i)) ∧
    ∀ i j, (f i = f j ↔ i = j) ∧ (Linked es (f i) (f j) ↔ H.Adj i j)

private theorem testMatches {k : ℕ} (H : SimpleGraph (Fin k)) {E : Bits → Bits}
    (hE : IsPolyTime E) : Test (fun s => Matches H (edges (E s))) := by
  apply Test.tuple hE (fun s f => ∀ i j, (f i = f j ↔ i = j) ∧
    (Linked (edges (E s)) (f i) (f j) ↔ H.Adj i j))
  intro c hc v hv
  apply Test.all
  intro i
  apply Test.all
  intro j
  have heq := Test.eq (hv i) (hv j)
  have h₁ := Test.pairMem (hc.comp hE) (hv i) (hv j)
  have h₂ := Test.pairMem (hc.comp hE) (hv j) (hv i)
  exact (heq.iff (Test.const (i = j))).and
    ((heq.not.and (h₁.or h₂)).iff (Test.const (H.Adj i j)))

private theorem linked_iff (a : GraphColoringInstance) (u v : Fin a.1) :
    Linked a.2.1 u.val v.val ↔ (Graph a).Adj u v := by
  simp only [Linked, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    ne_eq, Fin.ext_iff]

private theorem matches_iff {k : ℕ} {H : SimpleGraph (Fin k)} (hH : ∀ i, ∃ j, H.Adj i j)
    {a : GraphColoringInstance} (ha : GraphColoring.WellFormed a) :
    Matches H a.2.1 ↔ H.IsIndContained (Graph a) := by
  constructor
  · rintro ⟨f, hf, h⟩
    have hlt (i) : f i < a.1 := by
      obtain ⟨e, he, hi⟩ := hf i
      rcases hi with hi | hi
      · rw [hi]; exact (ha.2 e he).1
      · rw [hi]; exact (ha.2 e he).2.1
    let g : Fin k → Fin a.1 := fun i => ⟨f i, hlt i⟩
    have hinj : Function.Injective g := fun i j hij => (h i j).1.mp (congrArg Fin.val hij)
    exact ⟨⟨⟨g, hinj⟩, fun {i j} => (linked_iff a (g i) (g j)).symm.trans (h i j).2⟩⟩
  · rintro ⟨g⟩
    refine ⟨fun i => (g i).val, ?_, fun i j => ⟨Fin.ext_iff.symm.trans g.injective.eq_iff,
      (linked_iff a (g i) (g j)).trans g.map_rel_iff⟩⟩
    intro i
    obtain ⟨j, hij⟩ := hH i
    rcases ((linked_iff a (g i) (g j)).mpr (g.map_rel_iff.mpr hij)).2 with h | h
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩

private theorem cycle_matches {a : GraphColoringInstance} (ha : GraphColoring.WellFormed a)
    (k : ℕ) : Matches (SimpleGraph.cycleGraph (k + 2)) a.2.1 ↔
      (SimpleGraph.cycleGraph (k + 2)).IsIndContained (Graph a) := by
  apply matches_iff _ ha
  intro i
  exact ⟨i - 1, by rw [← SimpleGraph.mem_neighborSet, SimpleGraph.cycleGraph_neighborSet]; simp⟩

/-! ## Restricting the graph coloring verifier -/

private def Restriction (x : Bits) : Prop :=
  let n := decodeNat (firstFrame x)
  let es := edges (firstFrame (afterFrame x))
  let K := decodeNat (afterFrame (afterFrame x))
  (0 < K ∧ K ≤ n) ∧ ¬ Matches (SimpleGraph.cycleGraph 4) es ∧
    ¬ Matches (SimpleGraph.cycleGraph 5) es

private theorem testRestriction : Test Restriction := by
  have hE := polyAfterFrame.comp polyFirstFrame
  have hK := polyAfterFrame.comp polyAfterFrame
  have hpos : Test (fun s => 0 < decodeNat (afterFrame (afterFrame s))) :=
    ⟨_, polyNatLt (Cslib.Complexity.isPolyTime_const []) hK, fun _ => decide_eq_true_iff⟩
  have hlt : Test (fun s => decodeNat (firstFrame s) < decodeNat (afterFrame (afterFrame s))) :=
    ⟨_, polyNatLt polyFirstFrame hK, fun _ => decide_eq_true_iff⟩
  exact (hpos.and (hlt.not.congr fun _ => not_lt)).and
    ((testMatches (SimpleGraph.cycleGraph 4) hE).not.and
      (testMatches (SimpleGraph.cycleGraph 5) hE).not)

private theorem decision_iff (x : Bits) : graphColoringCFourCFiveFreeDec x = true ↔
    GraphColoring.graphColoringDec x = true ∧ Restriction x := by
  unfold graphColoringCFourCFiveFreeDec GraphColoring.graphColoringDec
  cases hx : bitDecode (α := GraphColoringInstance) x with
  | none => simp
  | some a =>
    obtain ⟨hn, hr⟩ := decode_pair_fields hx
    obtain ⟨he, hk⟩ := decode_pair_fields hr
    simp only [decide_eq_true_eq]
    simp only [WellFormed, Restriction, edges_decode he,
      (Option.some.inj hn : decodeNat (firstFrame x) = a.1),
      (Option.some.inj hk : decodeNat (afterFrame (afterFrame x)) = a.2.2)]
    by_cases hw : GraphColoring.WellFormed a
    · rw [cycle_matches hw 2, cycle_matches hw 3]
      tauto
    · simp [hw]

/-- **GRAPH K-COLORABILITY ON (C₄, C₅)-FREE GRAPHS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem graphColoringCFourCFiveFree_mem_NP :
    graphColoringCFourCFiveFreeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, V, hV, hv⟩ := GraphColoring.Verification.graphColoringDec_mem_NP
  obtain ⟨t, ht, hs⟩ := testRestriction
  refine ⟨p, fun q => V q && t q.1,
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyCombinePair hV
      (Cslib.Complexity.isPolyTime_fst.comp ht), fun x => ?_⟩
  simp only [decision_iff, hv, Bool.and_eq_true, hs, ← and_assoc, exists_and_right]

end MetaMathlibExt.Complexity.NPComplete.GraphColoringCFourCFiveFree
