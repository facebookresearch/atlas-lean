/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFreeDefs
import CSLibExt.Complexity.NPComplete.FixedKColorability
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Three-colorability of graphs without induced K₄, claws or diamonds

`threeColorabilityK4ClawDiamondFree_mem_NP` uses the fixed three-color verifier.
A three-coloring excludes K₄. Every vertex of a claw or diamond lies on an edge,
so the two induced subgraph tests only need to enumerate listed endpoints.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFree

open GraphColoring (GraphColoringInstance Graph)
open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open FixedKColorability (fixedKColorabilityDec fixedKColorabilityDec_mem_NP)

section Helpers

private abbrev Bits := List Bool

private def Fast (P : Bits → Prop) : Prop :=
  ∃ f : Bits → Bool, IsPolyTime f ∧ ∀ s, f s = true ↔ P s

private theorem fastConst (p : Prop) : Fast (fun _ => p) := by
  classical
  exact ⟨_, polyHead (polyConst [decide p]), fun _ => decide_eq_true_iff⟩

private theorem Fast.and {P Q : Bits → Prop} (hp : Fast P) (hq : Fast Q) :
    Fast (fun s => P s ∧ Q s) := by
  obtain ⟨f, hf, h⟩ := hp
  obtain ⟨g, hg, k⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.and hf hg, fun s => by simp [h, k]⟩

private theorem Fast.or {P Q : Bits → Prop} (hp : Fast P) (hq : Fast Q) :
    Fast (fun s => P s ∨ Q s) := by
  obtain ⟨f, hf, h⟩ := hp
  obtain ⟨g, hg, k⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.or hf hg, fun s => by simp [h, k]⟩

private theorem Fast.neg {P : Bits → Prop} (hp : Fast P) : Fast (fun s => ¬ P s) := by
  obtain ⟨f, hf, h⟩ := hp
  exact ⟨_, polyNotB hf, fun s => by simp [← h]⟩

private theorem Fast.iffConst {P : Bits → Prop} (hp : Fast P) (q : Prop) :
    Fast (fun s => P s ↔ q) := by
  by_cases h : q
  · simpa only [h, iff_true] using hp
  · simpa only [h, iff_false] using hp.neg

private theorem fastAll {α : Type} [Finite α] {P : Bits → α → Prop}
    (h : ∀ i, Fast (fun s => P s i)) : Fast (fun s => ∀ i, P s i) := by
  classical
  have := Fintype.ofFinite α
  suffices ∀ t : Finset α, Fast (fun s => ∀ i ∈ t, P s i) by simpa using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using fastConst True
  | @insert a t _ ih => simpa using (h a).and ih

private def Number (v : Bits → ℕ) : Prop :=
  ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ s, decodeNat (f s) = v s

private theorem Number.eq {u v : Bits → ℕ} (hu : Number u) (hv : Number v) :
    Fast (fun s => u s = v s) := by
  obtain ⟨f, hf, h⟩ := hu
  obtain ⟨g, hg, k⟩ := hv
  exact ⟨_, polyNatEq hf hg, fun s => by simp [h, k]⟩

private def readEdge (b : Bits) : ℕ × ℕ :=
  (decodeNat (firstFrame b), decodeNat (afterFrame b))

private def edges (x : Bits) : List (ℕ × ℕ) :=
  ((undelimitBlocks x).getD []).map readEdge

private theorem map_readEdge {bs : List Bits} {es : List (ℕ × ℕ)}
    (h : List.Forall₂ (fun a b => bitDecode a = some b) bs es) : bs.map readEdge = es := by
  induction h with
  | nil => rfl
  | @cons b e _ _ he _ ih =>
    obtain ⟨u, v⟩ := e
    obtain ⟨hu, hv⟩ := decode_pair_fields he
    have hr : readEdge b = (u, v) :=
      Prod.ext (Option.some.inj hu) (Option.some.inj hv)
    rw [List.map_cons, hr, ih]

private theorem edges_decode {x : Bits} {es : List (ℕ × ℕ)} (h : bitDecode x = some es) :
    edges x = es := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some es at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  simp only [edges, hb, Option.getD_some]
  exact map_readEdge (List.mapM_eq_some_iff_forall₂.mp hm)

private theorem polySelf : IsPolyTime (fun x : Bits => x) := by
  have h := polyDelimit.comp polyFirstFrame
  convert h using 2 with x
  simpa only [Function.comp_apply, List.append_nil] using (firstFrame_delimit x []).symm

private theorem fastEdge {xs : Bits → Bits} (hx : IsPolyTime xs)
    {P : Bits → ℕ × ℕ → Prop}
    (h : Fast (fun s => P (firstFrame s) (readEdge (afterFrame s)))) :
    Fast (fun s => ∃ e ∈ edges (xs s), P s e) := by
  obtain ⟨f, hf, k⟩ := h
  let test := fun c b => f (delimit c ++ b)
  refine ⟨_, polyAnyF (P := test) ((polyPack polyFirstFrame polyAfterFrame).comp hf)
    polySelf hx, fun s => ?_⟩
  cases hb : undelimitBlocks (xs s) <;> simp [anyF, edges, hb, test, k]

private def incident (es : List (ℕ × ℕ)) (v : ℕ) : Prop :=
  ∃ e ∈ es, v = e.1 ∨ v = e.2

private theorem fastVertex {xs : Bits → Bits} (hx : IsPolyTime xs)
    {P : Bits → ℕ → Prop}
    (h : ∀ c : Bits → Bits, IsPolyTime c → ∀ v, Number v → Fast (fun s => P (c s) (v s))) :
    Fast (fun s => ∃ v, incident (edges (xs s)) v ∧ P s v) := by
  have he : Fast (fun s => ∃ e ∈ edges (xs s), P s e.1 ∨ P s e.2) := by
    apply fastEdge hx
    exact (h _ polyFirstFrame _ ⟨_, polyAfterFrame.comp polyFirstFrame, fun _ => rfl⟩).or
      (h _ polyFirstFrame _ ⟨_, polyAfterFrame.comp polyAfterFrame, fun _ => rfl⟩)
  convert he using 2 with s
  constructor
  · rintro ⟨v, ⟨e, he, rfl | rfl⟩, hv⟩
    · exact ⟨e, he, .inl hv⟩
    · exact ⟨e, he, .inr hv⟩
  · rintro ⟨e, he, hp | hp⟩
    · exact ⟨_, ⟨e, he, .inl rfl⟩, hp⟩
    · exact ⟨_, ⟨e, he, .inr rfl⟩, hp⟩

private theorem Number.pre {v : Bits → ℕ} (hv : Number v) {c : Bits → Bits}
    (hc : IsPolyTime c) : Number (fun s => v (c s)) := by
  obtain ⟨f, hf, h⟩ := hv
  exact ⟨_, hc.comp hf, fun s => h (c s)⟩

private theorem fastTuple (n : ℕ) {xs : Bits → Bits} (hx : IsPolyTime xs)
    {P : Bits → (Fin n → ℕ) → Prop}
    (h : ∀ c : Bits → Bits, IsPolyTime c → ∀ f : Bits → Fin n → ℕ,
      (∀ i, Number (fun s => f s i)) → Fast (fun s => P (c s) (f s))) :
    Fast (fun s => ∃ f, (∀ i, incident (edges (xs s)) (f i)) ∧ P s f) := by
  induction n generalizing xs with
  | zero =>
    have hp := h _ polySelf (fun _ => Fin.elim0) (fun i => Fin.elim0 i)
    convert hp using 2 with s
    constructor
    · rintro ⟨f, _, hf⟩
      rwa [Subsingleton.elim f (Fin.elim0 : Fin 0 → ℕ)] at hf
    · exact fun hf => ⟨_, fun i => Fin.elim0 i, hf⟩
  | succ n ih =>
    have step : Fast (fun s => ∃ v, incident (edges (xs s)) v ∧
        ∃ f : Fin n → ℕ, (∀ i, incident (edges (xs s)) (f i)) ∧ P s (Fin.cons v f)) := by
      apply fastVertex hx
      intro c hc v hv
      apply ih (hc.comp hx)
      intro d hd f hf
      apply h _ (hd.comp hc)
      exact Fin.cases (hv.pre hd) hf
    convert step using 2 with s
    constructor
    · rintro ⟨f, hf, hp⟩
      refine ⟨f 0, hf 0, fun i => f i.succ, fun i => hf _, ?_⟩
      convert hp using 1
      exact Fin.cons_self_tail f
    · rintro ⟨v, hv, f, hf, hp⟩
      exact ⟨Fin.cons v f, Fin.cases hv hf, hp⟩

private theorem fastMem {xs : Bits → Bits} (hx : IsPolyTime xs)
    {u v : Bits → ℕ} (hu : Number u) (hv : Number v) :
    Fast (fun s => (u s, v s) ∈ edges (xs s)) := by
  have h : Fast (fun s => ∃ e ∈ edges (xs s), u s = e.1 ∧ v s = e.2) := by
    apply fastEdge hx
    exact ((hu.pre polyFirstFrame).eq
      ⟨_, polyAfterFrame.comp polyFirstFrame, fun _ => rfl⟩).and
      ((hv.pre polyFirstFrame).eq ⟨_, polyAfterFrame.comp polyAfterFrame, fun _ => rfl⟩)
  convert h using 2 with s
  exact ⟨fun hm => ⟨_, hm, rfl, rfl⟩, fun ⟨⟨a, b⟩, hm, ha, hb⟩ => by
    rw [ha, hb]
    exact hm⟩

private def occurs (H : SimpleGraph (Fin 4)) (es : List (ℕ × ℕ)) : Prop :=
  ∃ f : Fin 4 → ℕ, (∀ i, incident es (f i)) ∧ ∀ i j,
    (f i = f j ↔ i = j) ∧
    ((f i ≠ f j ∧ ((f i, f j) ∈ es ∨ (f j, f i) ∈ es)) ↔ H.Adj i j)

private theorem fastOccurs (H : SimpleGraph (Fin 4)) {xs : Bits → Bits} (hx : IsPolyTime xs) :
    Fast (fun s => occurs H (edges (xs s))) := by
  unfold occurs
  apply fastTuple 4 hx
  intro c hc f hf
  apply fastAll
  intro i
  apply fastAll
  intro j
  have he := (hf i).eq (hf j)
  have hm := (fastMem (hc.comp hx) (hf i) (hf j)).or (fastMem (hc.comp hx) (hf j) (hf i))
  exact (he.iffConst (i = j)).and ((he.neg.and hm).iffConst (H.Adj i j))

private theorem occurs_iff (i : GraphColoringInstance) (hw : GraphColoring.WellFormed i)
    (H : SimpleGraph (Fin 4)) (hn : ∀ a, ∃ b, H.Adj a b) :
    occurs H i.2.1 ↔ H.IsIndContained (Graph i) := by
  constructor
  · rintro ⟨f, hf, h⟩
    have bound (a) : f a < i.1 := by
      obtain ⟨e, he, ha⟩ := hf a
      rcases ha with ha | ha
      · exact ha.symm ▸ (hw.2 e he).1
      · exact ha.symm ▸ (hw.2 e he).2.1
    let g : Fin 4 → Fin i.1 := fun a => ⟨f a, bound a⟩
    refine ⟨⟨⟨g, fun a b hab => (h a b).1.mp (congrArg Fin.val hab)⟩, ?_⟩⟩
    intro a b
    change (g a ≠ g b ∧ (((g a).val, (g b).val) ∈ i.2.1 ∨
      ((g b).val, (g a).val) ∈ i.2.1)) ↔ H.Adj a b
    rw [Ne, Fin.ext_iff]
    exact (h a b).2
  · rintro ⟨g⟩
    refine ⟨fun a => (g a).val, ?_, fun a b => ⟨?_, ?_⟩⟩
    · intro a
      obtain ⟨b, hb⟩ := hn a
      have hadj : (Graph i).Adj (g a) (g b) := g.map_rel_iff.mpr hb
      rcases hadj.2 with he | he
      · exact ⟨_, he, .inl rfl⟩
      · exact ⟨_, he, .inr rfl⟩
    · rw [← Fin.ext_iff, g.injective.eq_iff]
    · rw [Ne, ← Fin.ext_iff]
      exact g.map_rel_iff

private abbrev claw := SimpleGraph.starGraph (0 : Fin 4)

private abbrev diamond := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}

private theorem claw_incident : ∀ a, ∃ b, claw.Adj a b := by
  simp only [claw, SimpleGraph.starGraph_adj]
  decide

private theorem diamond_incident : ∀ a, ∃ b, diamond.Adj a b := by
  simp only [diamond, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Set.mem_singleton_iff]
  decide

private def edgeField (x : Bits) := firstFrame (afterFrame x)

private def allowed (x : Bits) : Prop :=
  ¬ occurs claw (edges (edgeField x)) ∧ ¬ occurs diamond (edges (edgeField x))

private theorem fastAllowed : Fast allowed := by
  have h : IsPolyTime edgeField := polyAfterFrame.comp polyFirstFrame
  exact (fastOccurs claw h).neg.and (fastOccurs diamond h).neg

private theorem accepted (x : Bits) :
    threeColorabilityK4ClawDiamondFreeDec x = true ↔
      fixedKColorabilityDec 3 x = true ∧ allowed x := by
  classical
  cases hd : bitDecode (α := GraphColoringInstance) x with
  | none => simp [threeColorabilityK4ClawDiamondFreeDec, fixedKColorabilityDec, hd]
  | some i =>
    have he : edges (edgeField x) = i.2.1 :=
      edges_decode (decode_pair_fields (decode_pair_fields hd).2).1
    have h1 : threeColorabilityK4ClawDiamondFreeDec x = true ↔
        WellFormed i ∧ GraphColoring.GraphColoringFeasible i := by
      unfold threeColorabilityK4ClawDiamondFreeDec
      rw [hd]
      exact decide_eq_true_iff
    have h2 : fixedKColorabilityDec 3 x = true ↔
        FixedKColorability.WellFormed 3 i ∧ GraphColoring.GraphColoringFeasible i := by
      unfold fixedKColorabilityDec
      rw [hd]
      exact decide_eq_true_iff
    rw [h1, h2]
    simp only [WellFormed, FixedKColorability.WellFormed, allowed, he]
    constructor
    · rintro ⟨⟨hw, hk, _, hc, hdia⟩, hf⟩
      exact ⟨⟨⟨hw, hk⟩, hf⟩, mt (occurs_iff i hw claw claw_incident).mp hc,
        mt (occurs_iff i hw diamond diamond_incident).mp hdia⟩
    · rintro ⟨⟨⟨hw, hk⟩, hf⟩, hc, hdia⟩
      have hcol : (Graph i).Colorable 3 := hk ▸ hf
      exact ⟨⟨hw, hk, hcol.cliqueFree (by decide), mt (occurs_iff i hw claw claw_incident).mpr hc,
        mt (occurs_iff i hw diamond diamond_incident).mpr hdia⟩, hf⟩

end Helpers

/-- **3-COLORABILITY OF (K4, CLAW, DIAMOND)-FREE GRAPHS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem threeColorabilityK4ClawDiamondFree_mem_NP :
    threeColorabilityK4ClawDiamondFreeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, R, hR, hs⟩ := fixedKColorabilityDec_mem_NP 3
  obtain ⟨test, ht, htest⟩ := fastAllowed
  refine ⟨p, fun q => R q && test q.1,
    polyCombinePair hR (Cslib.Complexity.isPolyTime_fst.comp ht), fun x => ?_⟩
  rw [accepted, hs x, ← htest]
  constructor
  · rintro ⟨⟨w, hw, hRw⟩, hc⟩
    exact ⟨w, hw, by simp [hRw, hc]⟩
  · rintro ⟨w, hw, h⟩
    rw [Bool.and_eq_true] at h
    exact ⟨⟨w, hw, h.1⟩, h.2⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFree
