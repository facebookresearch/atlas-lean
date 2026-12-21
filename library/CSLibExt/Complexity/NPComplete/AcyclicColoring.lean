/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphColoringDefs
public import MathlibExt.GraphTheory.AcyclicColoringSubquadratic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# ACYCLIC COLORING belongs to NP

In addition to the endpoint colors checked by the GRAPH COLORING verifier, a certificate
lists cuts. Each edge must cross a cut that no other edge using its two colors crosses.
This makes every edge a bridge in the corresponding two-color graph. Conversely, deleting
a bridge gives such a cut: list the endpoints reachable from its first end after deletion.
Only endpoints of listed edges need to be recorded, regardless of the binary vertex count.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.AcyclicColoring

open GraphColoring (GraphColoringInstance Graph)
open MathlibExt.GraphTheory.AcyclicChromaticMaxDegreeErdosProblem797Wanted (IsAcyclicColoring)

/-- Well-formedness of an instance: well-formed for GRAPH COLORING (the edge list describes a
simple graph on `Fin n`), and `0 < K`. -/
def WellFormed (i : GraphColoringInstance) : Prop :=
  GraphColoring.WellFormed i ∧ 0 < i.2.2

/-- The graph has an acyclic coloring with `K` colors: a proper coloring by `Fin K` in which
every two color classes induce a forest. -/
def AcyclicColoringFeasible (i : GraphColoringInstance) : Prop :=
  ∃ f : Fin i.1 → Fin i.2.2, IsAcyclicColoring (Graph i) f

open Classical in
/-- ACYCLIC COLORING as a decision problem over bitstrings. -/
noncomputable def acyclicColoringDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := GraphColoringInstance) x with
  | some i => decide (WellFormed i ∧ AcyclicColoringFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory SimpleGraph
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open GraphColoring.Verification

private abbrev Pair := ℕ × ℕ
private abbrev Cert := List Pair × List (List ℕ)

private def paint (f : ℕ → ℕ) (e : Pair) : Pair := (f e.1, f e.2)

private def Within (c d : Pair) : Prop :=
  (d.1 = c.1 ∨ d.1 = c.2) ∧ (d.2 = c.1 ∨ d.2 = c.2)

/-- A cut separating the ends of `e` in its two-color graph with `e` deleted. -/
private def Cut (E : List Pair) (f : ℕ → ℕ) (e : Pair) (S : List ℕ) : Prop :=
  e.1 ∈ S ∧ e.2 ∉ S ∧ ∀ d ∈ E, d ≠ e → Within (paint f e) (paint f d) → (d.1 ∈ S ↔ d.2 ∈ S)

private def ends (E : List Pair) : List ℕ := E.map Prod.fst ++ E.map Prod.snd

section Cuts

variable {n K : ℕ} {E : List (ℕ × ℕ)} {f : ℕ → ℕ} {g : Fin n → Fin K}

private theorem exists_cut (hw : GraphColoring.WellFormed (n, E, K))
    (hg : IsAcyclicColoring (Graph (n, E, K)) g) (hf : ∀ v : Fin n, f v = g v)
    (e : Pair) (he : e ∈ E) : ∃ S, S.Sublist (ends E) ∧ Cut E f e S := by
  classical
  obtain ⟨hu, hv, huv, hrev⟩ := hw.2 e he
  let u : Fin n := ⟨e.1, hu⟩
  let v : Fin n := ⟨e.2, hv⟩
  let A : Set (Fin n) := {z | g z = g u ∨ g z = g v}
  let a : A := ⟨u, Or.inl rfl⟩
  let b : A := ⟨v, Or.inr rfl⟩
  let G := (Graph (n, E, K)).induce A
  have hab : G.Adj a b := ⟨fun h => huv (congrArg Fin.val h), Or.inl he⟩
  have hb : G.IsBridge s(a, b) := isAcyclic_iff_forall_adj_isBridge.mp (hg.2 _ _) hab
  let H := G.deleteEdges {s(a, b)}
  let S := (ends E).filter fun x => decide (∃ z : A, z.val.val = x ∧ H.Reachable a z)
  have mem (z : A) (hz : z.val.val ∈ ends E) : z.val.val ∈ S ↔ H.Reachable a z := by
    simp only [S, List.mem_filter, hz, true_and, decide_eq_true_eq]
    exact ⟨fun ⟨y, hy, hr⟩ => (show y = z from Subtype.ext (Fin.ext hy)) ▸ hr,
      fun h => ⟨z, rfl, h⟩⟩
  have left (d : Pair) (hd : d ∈ E) : d.1 ∈ ends E :=
    List.mem_append_left _ (List.mem_map_of_mem hd)
  have right (d : Pair) (hd : d ∈ E) : d.2 ∈ ends E :=
    List.mem_append_right _ (List.mem_map_of_mem hd)
  refine ⟨S, List.filter_sublist, (mem a (left e he)).2 .rfl,
    fun h => hb ((mem b (right e he)).1 h), ?_⟩
  intro d hd hne hc
  obtain ⟨hx, hy, hxy, -⟩ := hw.2 d hd
  let x : Fin n := ⟨d.1, hx⟩
  let y : Fin n := ⟨d.2, hy⟩
  have inA (z : Fin n) (h : f z = f u ∨ f z = f v) : z ∈ A := by
    rw [hf, hf, hf] at h
    exact h.imp Fin.ext Fin.ext
  let p : A := ⟨x, inA x hc.1⟩
  let q : A := ⟨y, inA y hc.2⟩
  have hpq : H.Adj p q := by
    refine deleteEdges_adj.mpr ⟨⟨fun h => hxy (congrArg Fin.val h), Or.inl hd⟩, ?_⟩
    change s(p, q) ≠ s(a, b)
    intro h
    rcases Sym2.eq_iff.mp h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact hne (Prod.ext (congrArg (fun z : A => z.val.val) hp)
        (congrArg (fun z : A => z.val.val) hq))
    · have eq : d = (e.2, e.1) := Prod.ext (congrArg (fun z : A => z.val.val) hp)
        (congrArg (fun z : A => z.val.val) hq)
      exact hrev (eq ▸ hd)
  exact (mem p (left d hd)).trans <| Iff.trans
    ⟨fun h => h.trans hpq.reachable, fun h => h.trans hpq.symm.reachable⟩ (mem q (right d hd)).symm

private theorem acyclic_of_cuts (hf : ∀ v : Fin n, f v = g v)
    (proper : ∀ u v, (Graph (n, E, K)).Adj u v → g u ≠ g v)
    (cuts : ∀ e ∈ E, ∃ S, Cut E f e S) : IsAcyclicColoring (Graph (n, E, K)) g := by
  refine ⟨proper, fun i j => ?_⟩
  let A : Set (Fin n) := {z | g z = i ∨ g z = j}
  let G := (Graph (n, E, K)).induce A
  have bridge (a b : A) (hab : G.Adj a b) (he : (a.val.val, b.val.val) ∈ E) :
      G.IsBridge s(a, b) := by
    obtain ⟨S, ha, hb, hS⟩ := cuts _ he
    have hne := proper a.val b.val hab
    have colors (z : A) : f z.val = f a.val ∨ f z.val = f b.val := by
      rw [hf, hf, hf]
      have h₁ : g a.val = i ∨ g a.val = j := a.property
      have h₂ : g b.val = i ∨ g b.val = j := b.property
      have h₃ : g z.val = i ∨ g z.val = j := z.property
      grind
    let H := G.deleteEdges {s(a, b)}
    have step (p q : A) (hpq : H.Adj p q) : p.val.val ∈ S ↔ q.val.val ∈ S := by
      have hdiff : s(p, q) ≠ s(a, b) := (deleteEdges_adj.mp hpq).2
      have aux (x y : A) (h : (x.val.val, y.val.val) ∈ E) (hne' : s(x, y) ≠ s(a, b)) :
          x.val.val ∈ S ↔ y.val.val ∈ S := by
        refine hS _ h (fun heq => hne' ?_) ⟨colors x, colors y⟩
        have hx : x = a := Subtype.ext (Fin.ext (congrArg Prod.fst heq))
        have hy : y = b := Subtype.ext (Fin.ext (congrArg Prod.snd heq))
        rw [hx, hy]
      rcases (deleteEdges_adj.mp hpq).1.2 with h | h
      · exact aux p q h hdiff
      · exact (aux q p h (by rwa [Sym2.eq_swap])).symm
    rw [isBridge_iff]
    intro hr
    apply hb
    have stay (z : A) (h : H.Reachable a z) : z.val.val ∈ S := by
      rw [reachable_iff_reflTransGen] at h
      induction h with
      | refl => exact ha
      | tail _ h ih => exact (step _ _ h).mp ih
    exact stay b hr
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro a b hab
  rcases hab.2 with h | h
  · exact bridge a b hab h
  · rw [Sym2.eq_swap]
    exact bridge b a hab.symm h

end Cuts

/-! ### Relating the GRAPH COLORING records to endpoint colors -/

private theorem ok_of_paint {n K : ℕ} {E : List Pair} {f : ℕ → ℕ}
    (hw : WellFormed (n, E, K)) (hlt : ∀ u < n, f u < K)
    (hne : ∀ e ∈ E, f e.1 ≠ f e.2) : ok n K E (E.map (paint f)) = true := by
  obtain ⟨⟨hnd, hE⟩, hK⟩ := hw
  simp only [ok, recs_map, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.length_map, List.all_eq_true, allPairs_iff, List.pairwise_map]
  refine ⟨⟨⟨trivial, Or.inr (Nat.ne_of_gt hK)⟩, ?_⟩, ?_⟩
  · intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hu, hv, h, -⟩ := hE e he
    exact (single_iff ..).mpr ⟨hu, hv, hlt _ hu, hlt _ hv, h, hne _ he⟩
  · refine hnd.imp_of_mem fun {e d} he hd h => (pairOk_iff ..).mpr ?_
    dsimp only [paint]
    refine ⟨fun h' => h (Prod.ext h'.1 h'.2), ?_, congrArg f, congrArg f, congrArg f, congrArg f⟩
    rintro ⟨h₁, h₂⟩
    exact (hE d hd).2.2.2 ((show e = (d.2, d.1) from Prod.ext h₁ h₂) ▸ he)

private theorem paint_of_ok {n K : ℕ} {E C : List Pair} (hK : 0 < K) (h : ok n K E C = true) :
    ∃ f : ℕ → ℕ, C = E.map (paint f) ∧ (∀ u, f u < K) ∧ ∀ e ∈ E, f e.1 ≠ f e.2 := by
  simp only [ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hl, -⟩, hs⟩, hp⟩ := h
  let f := colorOf (recs E C)
  refine ⟨f, ?_, colorOf_lt hs hK, ?_⟩
  · have proj : (recs E C).map (fun r => r.2.2) = C := by
      clear hs hp f
      induction E generalizing C with
      | nil => cases C <;> simp_all [recs]
      | cons e E ih =>
        cases C with
        | nil => simp at hl
        | cons c C => simpa [recs] using ih (C := C) (by simpa using hl)
    conv_rhs => rw [← map_recs E C hl, List.map_map]
    refine proj.symm.trans ?_
    exact List.map_congr_left fun r hr => Prod.ext (colorOf_rec hs hp hr).1.symm
      (colorOf_rec hs hp hr).2.symm
  · intro e he
    obtain ⟨r, hr, hu, hv⟩ := mem_es hl he
    obtain ⟨ha, hb⟩ := colorOf_rec hs hp hr
    rw [← hu, ← hv, show f r.1 = _ from ha, show f r.2.1 = _ from hb]
    exact ((single_iff ..).mp (hs r hr)).2.2.2.2.2

/-! ### Checking the cuts directly on the raw frames -/

private abbrev Bits := List Bool

private def member (x S : Bits) : Bool :=
  anyF (fun a b => decide (decodeNat a = decodeNat b)) x S

private def inPalette (c x : Bits) : Bool :=
  decide (decodeNat x = decodeNat (firstFrame c)) || decide (decodeNat x = decodeNat (afterFrame c))

/-- With context `(e,c,S)`, test that edge `d` with colors `b` is `e`, uses another
color, or stays on one side of the cut `S`. -/
private def other (ctx d b : Bits) : Bool :=
  let e := firstFrame ctx
  let c := firstFrame (afterFrame ctx)
  let S := afterFrame (afterFrame ctx)
  (decide (decodeNat (firstFrame d) = decodeNat (firstFrame e)) &&
    decide (decodeNat (afterFrame d) = decodeNat (afterFrame e))) ||
    !(inPalette c (firstFrame b) && inPalette c (afterFrame b)) ||
    (member (firstFrame d) S == member (afterFrame d) S)

/-- With context `((e,c),(E,C))`, check `S` against `e` and every edge in `E`. -/
private def testCut (ctx S : Bits) : Bool :=
  let e := firstFrame (firstFrame ctx)
  let c := afterFrame (firstFrame ctx)
  member (firstFrame e) S && !member (afterFrame e) S &&
    all2 other (delimit e ++ (delimit c ++ S)) (firstFrame (afterFrame ctx))
      (afterFrame (afterFrame ctx))

/-- With context `(cuts,(E,C))`, look for a cut for the given edge and colors. -/
private def findCut (ctx e c : Bits) : Bool :=
  anyF testCut (delimit (delimit e ++ c) ++ afterFrame ctx) (firstFrame ctx)

private def testAll (E C cuts : Bits) : Bool :=
  all2 findCut (delimit cuts ++ (delimit E ++ C)) E C

private def verify (q : Bits × Bits) : Bool :=
  let x := q.1
  let w := q.2
  (bitDecode (α := Cert) w).isSome && gcCheck x (firstFrame w) &&
    decide (0 < decodeNat (afterFrame (afterFrame x))) &&
    testAll (firstFrame (afterFrame x)) (firstFrame w) (afterFrame w)

private theorem member_spec {S : List ℕ} {s : Bits} (hs : bitDecode s = some S) (x : Bits) :
    member x s = true ↔ decodeNat x ∈ S := by
  unfold member
  rw [anyF_decode (Q := fun n => decide (decodeNat x = n)) hs fun b n h => by
    rw [show decodeNat b = n from Option.some.inj h]]
  simp

private theorem other_spec {s e c d b : Bits} {S : List ℕ} {u v r t : Pair}
    (hs : bitDecode s = some S) (he : bitDecode e = some u) (hc : bitDecode c = some v)
    (hd : bitDecode d = some r) (hb : bitDecode b = some t) :
    other (delimit e ++ (delimit c ++ s)) d b = true ↔
      (r ≠ u → Within v t → (r.1 ∈ S ↔ r.2 ∈ S)) := by
  obtain ⟨hu, hu'⟩ := decode_pair_fields he
  obtain ⟨hv, hv'⟩ := decode_pair_fields hc
  obtain ⟨hr, hr'⟩ := decode_pair_fields hd
  obtain ⟨ht, ht'⟩ := decode_pair_fields hb
  simp only [other, firstFrame_delimit, afterFrame_delimit, inPalette, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, beq_iff_eq,
    Bool.eq_iff_iff (a := member _ _) (b := member _ _),
    member_spec hs, Option.some.inj hu, Option.some.inj hu', Option.some.inj hv,
    Option.some.inj hv', Option.some.inj hr, Option.some.inj hr', Option.some.inj ht,
    Option.some.inj ht', decide_eq_true_eq, Within, ne_eq, Prod.ext_iff]
  tauto

/-- Lockstep iteration over edges and their colors can be read as quantification over edges. -/
private theorem all_painted {E : List Pair} {f : ℕ → ℕ} {es cs ctx : Bits}
    {P : Bits → Bits → Bits → Bool} (Q : Pair → Pair → Prop) (he : bitDecode es = some E)
    (hc : bitDecode cs = some (E.map (paint f)))
    (h : ∀ e c u v, bitDecode e = some u → bitDecode c = some v → (P ctx e c = true ↔ Q u v)) :
    all2 P ctx es cs = true ↔ ∀ e ∈ E, Q e (paint f e) := by
  classical
  rw [all2_decode (Q := fun u v => decide (Q u v)) he hc fun e c u v hu hv =>
    Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact h e c u v hu hv)]
  have hz : E.zip (E.map (paint f)) = E.map (fun e => (e, paint f e)) := by
    clear he hc
    induction E with
    | nil => rfl
    | cons e E ih => simp [ih]
  simp [hz, List.all_eq_true]

private theorem testCut_spec {E : List Pair} {f : ℕ → ℕ} {es cs e c s : Bits}
    {u v : Pair} {S : List ℕ} (he : bitDecode es = some E)
    (hc : bitDecode cs = some (E.map (paint f))) (hu : bitDecode e = some u)
    (hv : bitDecode c = some v) (hs : bitDecode s = some S) :
    testCut (delimit (delimit e ++ c) ++ (delimit es ++ cs)) s = true ↔
      u.1 ∈ S ∧ u.2 ∉ S ∧ ∀ d ∈ E, d ≠ u → Within v (paint f d) → (d.1 ∈ S ↔ d.2 ∈ S) := by
  obtain ⟨hl, hr⟩ := decode_pair_fields hu
  simp only [testCut, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, member_spec hs, Option.some.inj hl,
    Option.some.inj hr, and_assoc]
  rw [all_painted (fun d b => d ≠ u → Within v b → (d.1 ∈ S ↔ d.2 ∈ S)) he hc
    fun _ _ _ _ hd hb => other_spec hs hu hv hd hb]

private theorem testAll_spec {E : List Pair} {f : ℕ → ℕ} {es cs ss : Bits} {L : List (List ℕ)}
    (he : bitDecode es = some E) (hc : bitDecode cs = some (E.map (paint f)))
    (hl : bitDecode ss = some L) :
    testAll es cs ss = true ↔ ∀ e ∈ E, ∃ S ∈ L, Cut E f e S := by
  classical
  let Q (u v : Pair) (S : List ℕ) := u.1 ∈ S ∧ u.2 ∉ S ∧
    ∀ d ∈ E, d ≠ u → Within v (paint f d) → (d.1 ∈ S ↔ d.2 ∈ S)
  refine all_painted (fun u v => ∃ S ∈ L, Q u v S) he hc ?_
  intro e c u v hu hv
  simp only [findCut, firstFrame_delimit, afterFrame_delimit]
  rw [anyF_decode (Q := fun S => decide (Q u v S)) hl fun s S hs => Bool.eq_iff_iff.mpr (by
    rw [decide_eq_true_eq]; exact testCut_spec he hc hu hv hs)]
  simp

/-! ### Running time -/

private theorem polyMember {x s : Bits → Bits} (hx : IsPolyTime x) (hs : IsPolyTime s) :
    IsPolyTime fun z => member (x z) (s z) :=
  polyAnyF (P := fun a b => decide (decodeNat a = decodeNat b))
    (polyNatEq polyFirstFrame polyAfterFrame) hx hs

private theorem polyPalette {c x : Bits → Bits} (hc : IsPolyTime c) (hx : IsPolyTime x) :
    IsPolyTime fun z => inPalette (c z) (x z) :=
  combine Bool.or (polyNatEq hx (hc.comp polyFirstFrame)) (polyNatEq hx (hc.comp polyAfterFrame))

private theorem polyOther : IsPolyTime fun z =>
    other (firstFrame z) (firstFrame (afterFrame z)) (afterFrame (afterFrame z)) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have e := F.comp F
  have c := (F.comp A).comp F
  have s := (F.comp A).comp A
  have d := A.comp F
  have b := A.comp A
  exact combine Bool.or (combine Bool.or
    (combine Bool.and (polyNatEq (d.comp F) (e.comp F)) (polyNatEq (d.comp A) (e.comp A)))
    (polyNotB (combine Bool.and (polyPalette c (b.comp F)) (polyPalette c (b.comp A)))))
    (combine (fun u v => u == v) (polyMember (d.comp F) s) (polyMember (d.comp A) s))

private theorem polyTestCut : IsPolyTime fun z => testCut (firstFrame z) (afterFrame z) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have e := (F.comp F).comp F
  have c := (F.comp F).comp A
  have ec := F.comp A
  exact combine Bool.and (combine Bool.and (polyMember (e.comp F) A)
    (polyNotB (polyMember (e.comp A) A)))
    (polyAll2 polyOther (polyPack e (polyPack c A)) (ec.comp F) (ec.comp A))

private theorem polyFindCut : IsPolyTime fun z =>
    findCut (firstFrame z) (firstFrame (afterFrame z)) (afterFrame (afterFrame z)) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  exact polyAnyF polyTestCut (polyPack (polyPack (A.comp F) (A.comp A)) (F.comp A)) (F.comp F)

private theorem polyVerify : IsPolyTime verify := by
  have un : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have X := polyFirstFrame.comp un
  have W := polyAfterFrame.comp un
  have E := (X.comp polyAfterFrame).comp polyFirstFrame
  have K := (X.comp polyAfterFrame).comp polyAfterFrame
  have C := W.comp polyFirstFrame
  have L := W.comp polyAfterFrame
  have dec : PolyDecodable Cert := polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
    (polyDecodable_list (polyDecodable_list polyDecodable_nat))
  have gc := (StreamScan.polyPair X C).comp isPolyTime_gcCheck
  have pos := polyNatLt (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) K
  have cuts := polyAll2 polyFindCut (polyPack L (polyPack E C)) E C
  have h := combine Bool.and (combine Bool.and (combine Bool.and (dec _ W) gc) pos) cuts
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h ?_
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode]
  rfl

/-! ### Size of the certificate -/

private theorem cert_bound {n K : ℕ} {E : List Pair} {x : Bits} {f : ℕ → ℕ} {S : Pair → List ℕ}
    (hx : bitDecode x = some (n, E, K)) (hw : GraphColoring.WellFormed (n, E, K))
    (hf : ∀ u < n, f u < K) (hS : ∀ e ∈ E, (S e).Sublist (ends E)) :
    (bitEncode (E.map (paint f), E.map S)).length ≤ 40 * (x.length + 1) ^ 3 := by
  have hm := decoded_middle_list_length_le hx
  have hsize : n.size ≤ x.length + 1 ∧ K.size ≤ x.length + 1 := by
    obtain ⟨N, r, rfl, hn, hr⟩ := decoded_pair_parts hx
    obtain ⟨es, k, rfl, -, hk⟩ := decoded_pair_parts hr
    rw [← show decodeNat N = n from Option.some.inj hn,
      ← show decodeNat k = K from Option.some.inj hk]
    simp only [← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, List.length_append]
    have := Cslib.Complexity.FramedCNF.length_normalizeNat_le N
    have := Cslib.Complexity.FramedCNF.length_normalizeNat_le k
    rw [length_delimit]
    omega
  have hcut (e : Pair) (he : e ∈ E) : (bitEncode (S e)).length ≤ 6 * (x.length + 1) ^ 2 := by
    have hl := (hS e he).length_le
    simp only [ends, List.length_append, List.length_map] at hl
    refine (list_nat_encode_length_le _ n.size ?_).trans (by nlinarith [hsize.1])
    intro v hv
    apply Nat.size_le_size
    rcases List.mem_append.mp ((hS e he).subset hv) with h | h
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
      exact (hw.2 d hd).1.le
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
      exact (hw.2 d hd).2.1.le
  have hcolor (e : Pair) (he : e ∈ E) :
      (bitEncode (paint f e)).length ≤ 3 * (x.length + 1) + 1 := by
    have h₁ := Nat.size_le_size (hf _ (hw.2 e he).1).le
    have h₂ := Nat.size_le_size (hf _ (hw.2 e he).2.1).le
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    dsimp only [paint]
    omega
  -- Charge the two framed lists together, one color pair and one cut per edge.
  have cost (D : List Pair) (hD : D ⊆ E) :
      2 * (bitEncode (D.map (paint f))).length + (bitEncode (D.map S)).length ≤
        D.length * (39 * (x.length + 1) ^ 2) := by
    induction D with
    | nil => exact Nat.zero_le _
    | cons e D ih =>
      have he : e ∈ E := hD (by simp)
      have ht := ih (fun _ h => hD (List.mem_cons_of_mem _ h))
      change 2 * (delimit (bitEncode (paint f e)) ++ bitEncode (D.map (paint f))).length +
        (delimit (bitEncode (S e)) ++ bitEncode (D.map S)).length ≤ _
      rw [List.length_append, List.length_append, length_delimit, length_delimit,
        List.length_cons, Nat.add_mul]
      nlinarith [hcolor e he, hcut e he]
  change (delimit (bitEncode (E.map (paint f))) ++ bitEncode (E.map S)).length ≤ _
  rw [List.length_append, length_delimit]
  have h := (cost E (by exact fun _ h => h)).trans (Nat.mul_le_mul_right _ hm)
  nlinarith [Nat.zero_le (x.length ^ 3)]

/-! ### Correctness for arbitrary inputs -/

private theorem accept {n K : ℕ} {E : List Pair} {x : Bits}
    (hx : bitDecode x = some (n, E, K)) (hw : WellFormed (n, E, K))
    (hfeas : AcyclicColoringFeasible (n, E, K)) :
    ∃ w : Bits, w.length ≤ 40 * (x.length + 1) ^ 3 ∧ verify (x, w) = true := by
  classical
  obtain ⟨g, hg⟩ := hfeas
  let f := fun u : ℕ => if h : u < n then (g ⟨u, h⟩).val else 0
  have hf (v : Fin n) : f v = g v := by simp [f]
  have hlt (u : ℕ) (hu : u < n) : f u < K := by
    simpa only [f, dite_eq_left hu] using (g ⟨u, hu⟩).isLt
  have hne (e : Pair) (he : e ∈ E) : f e.1 ≠ f e.2 := by
    obtain ⟨hu, hv, h, -⟩ := hw.1.2 e he
    simp only [f, dite_eq_left hu, dite_eq_left hv]
    exact fun eq => hg.1 ⟨e.1, hu⟩ ⟨e.2, hv⟩ ⟨fun eq' => h (congrArg Fin.val eq'),
      Or.inl he⟩ (Fin.ext eq)
  choose! S hsub hcut using exists_cut hw.1 hg hf
  let C := E.map (paint f)
  let L := E.map S
  refine ⟨bitEncode (C, L), cert_bound hx hw.1 hlt hsub, ?_⟩
  obtain ⟨hE, hK⟩ := decode_pair_fields (decode_pair_fields hx).2
  have hk : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  have hpair : bitEncode (C, L) = delimit (bitEncode C) ++ bitEncode L := rfl
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and, Bool.and_eq_true]
  rw [hpair, firstFrame_delimit, afterFrame_delimit, gcCheck, hx, bitDecode_bitEncode, hk]
  exact ⟨⟨ok_of_paint hw hlt hne, decide_eq_true hw.2⟩,
    (testAll_spec hE (bitDecode_bitEncode (E.map (paint f))) (bitDecode_bitEncode L)).mpr
      fun e he => ⟨S e, List.mem_map_of_mem he, hcut e he⟩⟩

private theorem sound_verify {n K : ℕ} {E : List Pair} {x w : Bits}
    (hx : bitDecode x = some (n, E, K)) (h : verify (x, w) = true) :
    WellFormed (n, E, K) ∧ AcyclicColoringFeasible (n, E, K) := by
  simp only [verify, Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨C, L⟩, hw⟩, hgc⟩, hk⟩, ht⟩ := h
  obtain ⟨hC, hL⟩ := decode_pair_fields hw
  obtain ⟨hE, hK⟩ := decode_pair_fields (decode_pair_fields hx).2
  have hpos : 0 < K := (show decodeNat (afterFrame (afterFrame x)) = K from
    Option.some.inj hK) ▸ hk
  rw [gcCheck, hx, hC] at hgc
  change ok n K E C = true at hgc
  obtain ⟨f, rfl, hlt, hne⟩ := paint_of_ok hpos hgc
  have cuts := (testAll_spec hE hC hL).mp ht
  let g : Fin n → Fin K := fun v => ⟨f v, hlt _⟩
  refine ⟨⟨(sound hgc).1, hpos⟩, g, acyclic_of_cuts (f := f) (fun _ => rfl) ?_ ?_⟩
  · intro u v huv heq
    rcases huv.2 with he | he
    · exact hne _ he (congrArg Fin.val heq)
    · exact hne _ he (congrArg Fin.val heq.symm)
  · intro e he
    obtain ⟨S, -, hs⟩ := cuts e he
    exact ⟨S, hs⟩

/-- **ACYCLIC COLORING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem acyclicColoring_mem_NP :
    acyclicColoringDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := GraphColoringInstance) x with
  | none => simp [acyclicColoringDec, hx, verify, gcCheck]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [acyclicColoringDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hg⟩
      simpa using accept hx hw hg
    · rintro ⟨w, -, h⟩
      exact sound_verify hx h

end MetaMathlibExt.Complexity.NPComplete.AcyclicColoring
