/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.InducedSubgraph
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# POLARITY OF (2K₂, C₅)-FREE GRAPHS belongs to NP

The certificate lists vertices of the complete multipartite part `A`; every other vertex goes to
the cluster part. For completeness it suffices to list edge endpoints in `A`: an isolated vertex
is a component of its own in the cluster part. The binary vertex count is therefore only compared,
never unrolled. Soundness uses the intersection of the list with `Fin n`, so it needs no check
that entries are distinct, in range or incident with an edge.

The identity coloring check, edge lookup and raw verifier construction adapt the corresponding
steps of `CSLibExt.Complexity.NPComplete.AllKSimplicialRecognitionMemNP`.

The verifier checks well-formedness with the GRAPH COLORING verifier, using the edge list as the
certificate of the identity coloring, and the two forbidden induced subgraphs with the sparse test
`GraphColoring.exists_isPolyTime_isIndContained`, which applies since neither `2K₂` nor `C₅` has
an isolated vertex. For the partition it checks two local conditions on listed edges:

* for every edge `uv` with `u, v ∈ A` and every `w ∈ A`, the vertex `w` is adjacent to `u` or to
  `v`; this is the transitivity of non-adjacency on `A`;
* for every two edges `ab` and `bd` with `a ≠ d` and `a, b, d ∉ A`, the pair `ad` is an edge. By
  induction on walks, every two distinct vertices in one component of the rest are then adjacent.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFree

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open GraphColoring.Verification (gcCheck ok)
open PolarityTriangleFree (IsPolar)

private abbrev Bits := List Bool
private abbrev Edges := List (ℕ × ℕ)

/-! ## The certificate conditions -/

-- `u` and `v` are listed as an edge, in either orientation.
private def Linked (es : Edges) (u v : ℕ) : Prop := (u, v) ∈ es ∨ (v, u) ∈ es

-- An edge inside the multipartite part sees every vertex of that part from one of its ends.
private def Multipartite (es : Edges) (as : List ℕ) (e : ℕ × ℕ) : Prop :=
  e.1 ∈ as → e.2 ∈ as → ∀ w ∈ as, Linked es e.1 w ∨ Linked es e.2 w

-- Two edges `ab` and `cd` with `b = c` and all three vertices outside the multipartite part
-- close a triangle unless `a = d`.
private def Shortcut (es : Edges) (as : List ℕ) (a b c d : ℕ) : Prop :=
  b = c → a ≠ d → a ∉ as → b ∉ as → d ∉ as → Linked es a d

private def Cluster (es : Edges) (as : List ℕ) (e f : ℕ × ℕ) : Prop :=
  Shortcut es as e.1 e.2 f.1 f.2 ∧ Shortcut es as e.2 e.1 f.1 f.2 ∧
    Shortcut es as e.1 e.2 f.2 f.1 ∧ Shortcut es as e.2 e.1 f.2 f.1

private def Rules (es : Edges) (as : List ℕ) : Prop :=
  (∀ e ∈ es, Multipartite es as e) ∧ ∀ e ∈ es, ∀ f ∈ es, Cluster es as e f

private theorem linked_comm {es : Edges} {u v : ℕ} : Linked es u v ↔ Linked es v u := Or.comm

private theorem linked_of_cluster {es : Edges} {as : List ℕ}
    (h : ∀ e ∈ es, ∀ f ∈ es, Cluster es as e f) {a b d : ℕ} (hab : Linked es a b)
    (hbd : Linked es b d) (had : a ≠ d) (ha : a ∉ as) (hb : b ∉ as) (hd : d ∉ as) :
    Linked es a d := by
  rcases hab with hab | hab <;> rcases hbd with hbd | hbd
  · exact (h _ hab _ hbd).1 rfl had ha hb hd
  · exact (h _ hab _ hbd).2.2.1 rfl had ha hb hd
  · exact (h _ hab _ hbd).2.1 rfl had ha hb hd
  · exact (h _ hab _ hbd).2.2.2 rfl had ha hb hd

private theorem adj_iff {n : ℕ} {es : Edges} (hw : GraphColoring.WellFormed (n, es, n))
    (u v : Fin n) : (Graph (n, es)).Adj u v ↔ Linked es u v := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, Linked]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  rcases h with h | h <;> exact (hw.2 _ h).2.2.1 rfl

/-! ## Soundness and completeness -/

-- The listed vertices form the multipartite part; all other vertices, the cluster part.
private theorem polar_of_rules {n : ℕ} {es : Edges} {as : List ℕ}
    (hw : GraphColoring.WellFormed (n, es, n)) (h : Rules es as) : IsPolar (Graph (n, es)) := by
  refine ⟨{v | v.val ∈ as}, ⟨fun a b c hab hbc hac => ?_⟩, ?_⟩
  · have hm : Linked es a.1 b.1 ∨ Linked es c.1 b.1 := by
      rcases (adj_iff hw a.1 c.1).mp (SimpleGraph.induce_adj.mp hac) with he | he
      · exact h.1 _ he a.2 c.2 _ b.2
      · exact (h.1 _ he c.2 a.2 _ b.2).symm
    rcases hm with hm | hm
    · exact hab (SimpleGraph.induce_adj.mpr ((adj_iff hw a.1 b.1).mpr hm))
    · exact hbc (SimpleGraph.induce_adj.mpr ((adj_iff hw b.1 c.1).mpr (linked_comm.mp hm)))
  · intro u v hne hr
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact (hne rfl).elim
    | @tail a b _ hab ih =>
      by_cases ha : u = a
      · subst ha
        exact hab
      · have hua := (adj_iff hw u.1 a.1).mp (SimpleGraph.induce_adj.mp (ih ha))
        have hab' := (adj_iff hw a.1 b.1).mp (SimpleGraph.induce_adj.mp hab)
        refine SimpleGraph.induce_adj.mpr ((adj_iff hw u.1 b.1).mpr ?_)
        exact linked_of_cluster h.2 hua hab' (fun he => hne (Subtype.ext (Fin.ext he))) u.2 a.2
          b.2

-- The certificate lists the endpoints of edges that lie in the multipartite part.
private theorem rules_of_polar {n : ℕ} {es : Edges} (hw : GraphColoring.WellFormed (n, es, n))
    (hp : IsPolar (Graph (n, es))) :
    ∃ as : List ℕ, Rules es as ∧ as.length ≤ 2 * es.length ∧ ∀ a ∈ as, a < n := by
  classical
  obtain ⟨S, hS, hC⟩ := hp
  let ends : List ℕ := es.flatMap fun e => [e.1, e.2]
  have lt {v : ℕ} (hv : v ∈ ends) : v < n := by
    obtain ⟨e, he, hv⟩ := List.mem_flatMap.mp hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact (hw.2 e he).1
    · exact (hw.2 e he).2.1
  have fst {e : ℕ × ℕ} (he : e ∈ es) : e.1 ∈ ends := List.mem_flatMap.mpr ⟨e, he, by simp⟩
  have snd {e : ℕ × ℕ} (he : e ∈ es) : e.2 ∈ ends := List.mem_flatMap.mpr ⟨e, he, by simp⟩
  let as := ends.filter fun v => decide (∃ h : v < n, (⟨v, h⟩ : Fin n) ∈ S)
  have mem {v : ℕ} (hv : v ∈ ends) : v ∈ as ↔ (⟨v, lt hv⟩ : Fin n) ∈ S := by
    simp only [as, List.mem_filter, hv, true_and, decide_eq_true_eq]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨lt hv, h⟩⟩
  have key {a b d : ℕ} (ha : a ∈ ends) (hb : b ∈ ends) (hd : d ∈ ends) (hab : Linked es a b)
      (hbd : Linked es b d) (had : a ≠ d) (ha' : a ∉ as) (hb' : b ∉ as) (hd' : d ∉ as) :
      Linked es a d := by
    let x : ↥(Sᶜ) := ⟨⟨a, lt ha⟩, fun h => ha' ((mem ha).mpr h)⟩
    let y : ↥(Sᶜ) := ⟨⟨b, lt hb⟩, fun h => hb' ((mem hb).mpr h)⟩
    let z : ↥(Sᶜ) := ⟨⟨d, lt hd⟩, fun h => hd' ((mem hd).mpr h)⟩
    have hxy : ((Graph (n, es)).induce Sᶜ).Adj x y :=
      SimpleGraph.induce_adj.mpr ((adj_iff hw x.1 y.1).mpr hab)
    have hyz : ((Graph (n, es)).induce Sᶜ).Adj y z :=
      SimpleGraph.induce_adj.mpr ((adj_iff hw y.1 z.1).mpr hbd)
    have hxz : x ≠ z := fun h => had (congrArg (fun t : ↥(Sᶜ) => t.1.val) h)
    exact (adj_iff hw x.1 z.1).mp
      (SimpleGraph.induce_adj.mp (hC x z hxz (hxy.reachable.trans hyz.reachable)))
  refine ⟨as, ⟨?_, ?_⟩, ?_, fun a ha => lt (List.mem_filter.mp ha).1⟩
  · intro e he h₁ h₂ w hw'
    have hwe := (List.mem_filter.mp hw').1
    by_contra hc
    rw [not_or] at hc
    let x : ↥S := ⟨⟨e.1, lt (fst he)⟩, (mem (fst he)).mp h₁⟩
    let y : ↥S := ⟨⟨w, lt hwe⟩, (mem hwe).mp hw'⟩
    let z : ↥S := ⟨⟨e.2, lt (snd he)⟩, (mem (snd he)).mp h₂⟩
    have hxy : ¬ ((Graph (n, es)).induce S).Adj x y :=
      fun h => hc.1 ((adj_iff hw x.1 y.1).mp (SimpleGraph.induce_adj.mp h))
    have hyz : ¬ ((Graph (n, es)).induce S).Adj y z :=
      fun h => hc.2 (linked_comm.mp ((adj_iff hw y.1 z.1).mp (SimpleGraph.induce_adj.mp h)))
    exact @IsTrans.trans _ _ hS x y z hxy hyz
      (SimpleGraph.induce_adj.mpr ((adj_iff hw x.1 z.1).mpr (Or.inl he)))
  · intro e he f hf
    refine ⟨fun hbc had ha hb hd => ?_, fun hbc had ha hb hd => ?_,
      fun hbc had ha hb hd => ?_, fun hbc had ha hb hd => ?_⟩
    · exact key (fst he) (snd he) (snd hf) (Or.inl he) (Or.inl (by rw [hbc]; exact hf)) had ha hb
        hd
    · exact key (snd he) (fst he) (snd hf) (Or.inr he) (Or.inl (by rw [hbc]; exact hf)) had ha hb
        hd
    · exact key (fst he) (snd he) (fst hf) (Or.inl he) (Or.inr (by rw [hbc]; exact hf)) had ha hb
        hd
    · exact key (snd he) (fst he) (fst hf) (Or.inr he) (Or.inr (by rw [hbc]; exact hf)) had ha hb
        hd
  · refine (List.length_filter_le _ _).trans ?_
    simp [ends, List.length_flatMap, Nat.mul_comm]

/-! ## The verifier on raw bits -/

-- In the identity coloring, the two colors recorded for each edge are its endpoints.
private theorem identity_ok (n : ℕ) (es : Edges) :
    ok n n es es = true ↔ GraphColoring.WellFormed (n, es, n) := by
  open GraphColoring.Verification in
    constructor
    · exact fun h => (sound h).1
    · intro hw
      have hrec : recs es es = es.map fun e => (e.1, e.2, e.1, e.2) := by
        simpa using recs_map es id
      simp only [ok, hrec, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
        List.all_eq_true, allPairs_iff, List.pairwise_map]
      refine ⟨⟨⟨trivial, em _⟩, ?_⟩, ?_⟩
      · intro r hr
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
        obtain ⟨hu, hv, hn, -⟩ := hw.2 e he
        exact (single_iff ..).mpr ⟨hu, hv, hu, hv, hn, hn⟩
      · refine hw.1.imp_of_mem fun {a b} ha hb hn => (pairOk_iff ..).mpr ?_
        exact ⟨fun h => hn (Prod.ext h.1 h.2), fun h => (hw.2 a ha).2.2.2
          ((show b = (a.2, a.1) from Prod.ext h.2.symm h.1.symm) ▸ hb), id, id, id, id⟩

private theorem edge_fields {s : Bits} {p : ℕ × ℕ} (h : bitDecode s = some p) :
    decodeNat (firstFrame s) = p.1 ∧ decodeNat (afterFrame s) = p.2 :=
  ⟨Option.some.inj (decode_pair_fields h).1, Option.some.inj (decode_pair_fields h).2⟩

-- The key holds the two vertices whose adjacency is tested.
private def edgeIs (key e : Bits) : Bool :=
  let a := decodeNat (firstFrame key)
  let b := decodeNat (afterFrame key)
  let u := decodeNat (firstFrame e)
  let v := decodeNat (afterFrame e)
  (decide (u = a) && decide (v = b)) || (decide (u = b) && decide (v = a))

private def linked (E a b : Bits) : Bool := anyF edgeIs (delimit a ++ b) E

private def member (A v : Bits) : Bool :=
  anyF (fun c r => decide (decodeNat r = decodeNat c)) v A

-- `c` holds the edge list followed by an edge `uv`; `w` is a listed vertex.
private def seen (c w : Bits) : Bool :=
  linked (firstFrame c) (firstFrame (afterFrame c)) w ||
    linked (firstFrame c) (afterFrame (afterFrame c)) w

-- `c` holds the edge list followed by the certificate; `e` is an edge.
private def multipartite (c e : Bits) : Bool :=
  !member (afterFrame c) (firstFrame e) || !member (afterFrame c) (afterFrame e) ||
    allF seen (delimit (firstFrame c) ++ e) (afterFrame c)

private def closes (E A a b c d : Bits) : Bool :=
  !decide (decodeNat b = decodeNat c) || decide (decodeNat a = decodeNat d) || member A a ||
    member A b || member A d || linked E a d

-- `z` holds the edge list and the certificate, then the outer edge; `f` is the inner edge.
private def pair (z f : Bits) : Bool :=
  let E := firstFrame (firstFrame z)
  let A := afterFrame (firstFrame z)
  let e := afterFrame z
  closes E A (firstFrame e) (afterFrame e) (firstFrame f) (afterFrame f) &&
    closes E A (afterFrame e) (firstFrame e) (firstFrame f) (afterFrame f) &&
    closes E A (firstFrame e) (afterFrame e) (afterFrame f) (firstFrame f) &&
    closes E A (afterFrame e) (firstFrame e) (afterFrame f) (firstFrame f)

private def cluster (c e : Bits) : Bool := allF pair (delimit c ++ e) (firstFrame c)

private def verify (t₁ t₂ : Bits → Bool) (q : Bits × Bits) : Bool :=
  let N := firstFrame q.1
  let E := afterFrame q.1
  let G := delimit N ++ (delimit E ++ N)
  (bitDecode (α := PolarityTwoKTwoCFiveFreeInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) q.2).isSome && gcCheck G E && !t₁ G && !t₂ G &&
    allF multipartite (delimit E ++ q.2) E && allF cluster (delimit E ++ q.2) E

private theorem linked_iff {E : Bits} {es : Edges} (he : bitDecode E = some es) (a b : Bits) :
    linked E a b = true ↔ Linked es (decodeNat a) (decodeNat b) := by
  unfold linked Linked
  rw [anyF_decode (Q := fun e => decide (e = (decodeNat a, decodeNat b) ∨
    e = (decodeNat b, decodeNat a))) he]
  · simp [List.any_eq_true, and_or_left, exists_or]
  · intro s e h
    obtain ⟨hs, ht⟩ := edge_fields h
    simp [edgeIs, hs, ht, Prod.ext_iff]

private theorem member_iff {A : Bits} {as : List ℕ} (h : bitDecode A = some as) (v : Bits) :
    member A v = true ↔ decodeNat v ∈ as := by
  unfold member
  rw [anyF_decode (Q := fun a => decide (a = decodeNat v)) h]
  · simp [List.any_eq_true]
  · intro r a hr
    rw [show decodeNat r = a from Option.some.inj hr]

private theorem member_false {A : Bits} {as : List ℕ} (h : bitDecode A = some as) (v : Bits) :
    member A v = false ↔ decodeNat v ∉ as := by
  rw [← Bool.not_eq_true, member_iff h]

private theorem multipartite_iff {E A : Bits} {es : Edges} {as : List ℕ}
    (he : bitDecode E = some es) (ha : bitDecode A = some as) :
    allF multipartite (delimit E ++ A) E = true ↔ ∀ e ∈ es, Multipartite es as e := by
  classical
  rw [allF_decode (Q := fun e => decide (Multipartite es as e)) he]
  · simp only [List.all_eq_true, decide_eq_true_eq]
  · intro s e hs
    obtain ⟨h₁, h₂⟩ := edge_fields hs
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    simp only [multipartite, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true,
      Bool.not_eq_true', member_false ha, h₁, h₂]
    rw [allF_decode (Q := fun w => decide (Linked es e.1 w ∨ Linked es e.2 w)) ha]
    · simp only [List.all_eq_true, decide_eq_true_eq, Multipartite]
      constructor
      · rintro ((h | h) | h) h₁ h₂
        exacts [(h h₁).elim, (h h₂).elim, h]
      · intro h
        by_cases h₁ : e.1 ∈ as
        · by_cases h₂ : e.2 ∈ as
          · exact Or.inr (h h₁ h₂)
          · exact Or.inl (Or.inr h₂)
        · exact Or.inl (Or.inl h₁)
    · intro r w hr
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      simp only [seen, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true, linked_iff he,
        h₁, h₂, show decodeNat r = w from Option.some.inj hr]

private theorem closes_iff {E A : Bits} {es : Edges} {as : List ℕ}
    (he : bitDecode E = some es) (ha : bitDecode A = some as) (a b c d : Bits) :
    closes E A a b c d = true ↔
      Shortcut es as (decodeNat a) (decodeNat b) (decodeNat c) (decodeNat d) := by
  simp only [closes, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, member_iff ha, linked_iff he, Shortcut]
  constructor
  · rintro (((((h | h) | h) | h) | h) | h) hb hd ha' hb' hd'
    exacts [(h hb).elim, (hd h).elim, (ha' h).elim, (hb' h).elim, (hd' h).elim, h]
  · intro h
    by_contra hc
    simp only [not_or, not_not] at hc
    exact hc.2 (h hc.1.1.1.1.1 hc.1.1.1.1.2 hc.1.1.1.2 hc.1.1.2 hc.1.2)

private theorem cluster_iff {E A : Bits} {es : Edges} {as : List ℕ}
    (he : bitDecode E = some es) (ha : bitDecode A = some as) :
    allF cluster (delimit E ++ A) E = true ↔ ∀ e ∈ es, ∀ f ∈ es, Cluster es as e f := by
  classical
  rw [allF_decode (Q := fun e => decide (∀ f ∈ es, Cluster es as e f)) he]
  · simp only [List.all_eq_true, decide_eq_true_eq]
  · intro s e hs
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    simp only [cluster, firstFrame_delimit]
    rw [allF_decode (Q := fun f => decide (Cluster es as e f)) he]
    · simp only [List.all_eq_true, decide_eq_true_eq]
    · intro r f hr
      obtain ⟨h₁, h₂⟩ := edge_fields hs
      obtain ⟨h₃, h₄⟩ := edge_fields hr
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      simp only [pair, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
        closes_iff he ha, h₁, h₂, h₃, h₄, Cluster, and_assoc]

-- `t` decides whether `H` is an induced subgraph on encodings of well-formed GRAPH COLORING
-- instances.
private def Detects {α : Type} (H : SimpleGraph α) (t : Bits → Bool) : Prop :=
  ∀ x (i : GraphColoring.GraphColoringInstance), bitDecode x = some i →
    GraphColoring.WellFormed i → (t x = true ↔ H.IsIndContained (GraphColoring.Graph i))

private theorem verify_iff {t₁ t₂ : Bits → Bool}
    (h₁ : Detects (SimpleGraph.pathGraph 2 ⊕g SimpleGraph.pathGraph 2) t₁)
    (h₂ : Detects (SimpleGraph.cycleGraph 5) t₂) {x w : Bits} {n : ℕ} {es : Edges}
    {as : List ℕ} (hx : bitDecode x = some (n, es)) (hw : bitDecode w = some as) :
    verify t₁ t₂ (x, w) = true ↔ WellFormed (n, es) ∧ Rules es as := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  have hg : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame x) ++ (delimit (afterFrame x) ++ firstFrame x)) = some (n, es, n) := by
    simp only [bitDecode_prod_eq, undelimit_delimit, Option.bind_some, hn, he, Option.map_some]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, gcCheck, hg, he, Bool.and_eq_true,
    Bool.not_eq_true', identity_ok, multipartite_iff he hw, cluster_iff he hw]
  constructor
  · rintro ⟨⟨⟨⟨hwf, ht₁⟩, ht₂⟩, hm⟩, hc⟩
    have d₁ := h₁ _ _ hg hwf
    have d₂ := h₂ _ _ hg hwf
    refine ⟨⟨hwf, fun hP => ?_, fun hP => ?_⟩, hm, hc⟩
    · rw [d₁.mpr hP] at ht₁
      exact Bool.noConfusion ht₁
    · rw [d₂.mpr hP] at ht₂
      exact Bool.noConfusion ht₂
  · rintro ⟨⟨hwf, hP₁, hP₂⟩, hm, hc⟩
    have d₁ := h₁ _ _ hg hwf
    have d₂ := h₂ _ _ hg hwf
    exact ⟨⟨⟨⟨hwf, Bool.eq_false_iff.mpr fun ht => hP₁ (d₁.mp ht)⟩,
      Bool.eq_false_iff.mpr fun ht => hP₂ (d₂.mp ht)⟩, hm⟩, hc⟩

/-! ## Polynomial time -/

private theorem polyLinked {E a b : Bits → Bits} (hE : IsPolyTime E) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => linked (E s) (a s) (b s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hedge : IsPolyTime fun s => edgeIs (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (A.comp F) (F.comp F)) (polyNatEq (A.comp A) (F.comp A)))
      (combine Bool.and (polyNatEq (A.comp F) (F.comp A)) (polyNatEq (A.comp A) (F.comp F)))
  unfold linked
  exact polyAnyF (P := edgeIs) hedge (polyPack ha hb) hE

private theorem polyMember {A v : Bits → Bits} (hA : IsPolyTime A) (hv : IsPolyTime v) :
    IsPolyTime fun s => member (A s) (v s) := by
  unfold member
  exact polyAnyF (P := fun c r => decide (decodeNat r = decodeNat c))
    (polyNatEq polyAfterFrame polyFirstFrame) hv hA

private theorem polyMultipartite :
    IsPolyTime fun s => multipartite (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hseen : IsPolyTime fun s => seen (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyLinked (F.comp F) ((F.comp A).comp F) A)
      (polyLinked (F.comp F) ((F.comp A).comp A) A)
  exact combine Bool.or (combine Bool.or (polyNotB (polyMember (F.comp A) (A.comp F)))
    (polyNotB (polyMember (F.comp A) (A.comp A))))
    (polyAllF hseen (polyPack (F.comp F) A) (F.comp A))

private theorem polyCloses {E A a b c d : Bits → Bits} (hE : IsPolyTime E) (hA : IsPolyTime A)
    (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c) (hd : IsPolyTime d) :
    IsPolyTime fun s => closes (E s) (A s) (a s) (b s) (c s) (d s) :=
  combine Bool.or (combine Bool.or (combine Bool.or (combine Bool.or (combine Bool.or
    (polyNotB (polyNatEq hb hc)) (polyNatEq ha hd)) (polyMember hA ha)) (polyMember hA hb))
    (polyMember hA hd)) (polyLinked hE ha hd)

private theorem polyCluster : IsPolyTime fun s => cluster (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hE := (F.comp F).comp F
  have hA := (F.comp F).comp A
  have e₁ := (F.comp A).comp F
  have e₂ := (F.comp A).comp A
  have f₁ := A.comp F
  have f₂ := A.comp A
  have hpair : IsPolyTime fun s => pair (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyCloses hE hA e₁ e₂ f₁ f₂)
      (polyCloses hE hA e₂ e₁ f₁ f₂)) (polyCloses hE hA e₁ e₂ f₂ f₁))
      (polyCloses hE hA e₂ e₁ f₂ f₁)
  exact polyAllF hpair (polyPack F A) (F.comp F)

private theorem polyVerify {t₁ t₂ : Bits → Bool} (ht₁ : IsPolyTime t₁) (ht₂ : IsPolyTime t₂) :
    IsPolyTime (verify t₁ t₂) := by
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have input := polyFirstFrame.comp unframe
  have witness := polyAfterFrame.comp unframe
  have n := input.comp polyFirstFrame
  have edges := input.comp polyAfterFrame
  have pairs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have valid := combine Bool.and (polyDecodable_prod polyDecodable_nat pairs _ input)
    (polyDecodable_list polyDecodable_nat _ witness)
  have hG := polyPack n (polyPack edges n)
  have graph := (polyPair hG edges).comp GraphColoring.Verification.isPolyTime_gcCheck
  have multi := polyAllF polyMultipartite (polyPack edges witness) edges
  have clus := polyAllF polyCluster (polyPack edges witness) edges
  refine polyFromRaw (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and valid graph) (polyNotB (hG.comp ht₁))) (polyNotB (hG.comp ht₂))) multi)
    clus) ?_
  rintro ⟨x, w⟩
  change verify t₁ t₂ (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)),
    unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = _
  rw [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, unframeBits_encode]

/-! ## Membership in NP -/

private theorem twoKTwo_adj (a : Fin 2 ⊕ Fin 2) :
    ∃ b, (SimpleGraph.pathGraph 2 ⊕g SimpleGraph.pathGraph 2).Adj a b := by
  have h (u : Fin 2) : ∃ v, (SimpleGraph.pathGraph 2).Adj u v := by
    refine ⟨1 - u, SimpleGraph.pathGraph_adj.mpr ?_⟩
    revert u
    decide
  rcases a with u | u
  · obtain ⟨v, hv⟩ := h u
    exact ⟨Sum.inl v, SimpleGraph.sum_adj_inl.mpr hv⟩
  · obtain ⟨v, hv⟩ := h u
    exact ⟨Sum.inr v, SimpleGraph.sum_adj_inr.mpr hv⟩

private theorem pentagon_adj (i : Fin 5) : ∃ j, (SimpleGraph.cycleGraph 5).Adj i j := by
  refine ⟨i + 1, SimpleGraph.cycleGraph_adj.mpr (Or.inr ?_)⟩
  revert i
  decide

/-- **POLARITY OF (2K₂, C₅)-FREE GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem polarityTwoKTwoCFiveFree_mem_NP :
    polarityTwoKTwoCFiveFreeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨t₁, ht₁, h₁⟩ := GraphColoring.exists_isPolyTime_isIndContained
    (SimpleGraph.pathGraph 2 ⊕g SimpleGraph.pathGraph 2) twoKTwo_adj
  obtain ⟨t₂, ht₂, h₂⟩ := GraphColoring.exists_isPolyTime_isIndContained
    (SimpleGraph.cycleGraph 5) pentagon_adj
  refine ⟨Polynomial.C 6 * (Polynomial.X + 1) ^ 2, verify t₁ t₂, polyVerify ht₁ ht₂,
    fun x => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  constructor
  · intro h
    cases hx : bitDecode (α := PolarityTwoKTwoCFiveFreeInstance) x with
    | none => simp [polarityTwoKTwoCFiveFreeDec, hx] at h
    | some i =>
      obtain ⟨n, es⟩ := i
      simp only [polarityTwoKTwoCFiveFreeDec, hx, decide_eq_true_eq] at h
      obtain ⟨as, hr, hlen, hlt⟩ := rules_of_polar h.1.1 h.2
      refine ⟨bitEncode as, ?_, (verify_iff h₁ h₂ hx (bitDecode_bitEncode as)).mpr ⟨h.1, hr⟩⟩
      have hb := list_nat_encode_length_le as n.size fun a ha => Nat.size_le_size (hlt a ha).le
      have hE := decoded_snd_list_length_le hx
      have hn : n.size ≤ x.length + 1 := by
        have eq : decodeNat (firstFrame x) = n := Option.some.inj (decode_pair_fields hx).1
        rw [← eq, ← BinaryNatEncoding.length_encodeNat,
          ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
        exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans (by
          have := length_frames x
          omega)
      have hm : as.length * (2 * n.size + 1) ≤ (2 * x.length) * (2 * (x.length + 1) + 1) :=
        Nat.mul_le_mul (hlen.trans (by omega)) (by omega)
      nlinarith
  · rintro ⟨w, -, hv⟩
    have hd := hv
    simp only [verify, Bool.and_eq_true, Option.isSome_iff_exists] at hd
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨n, es⟩, hx⟩, ⟨as, hw⟩⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hd
    obtain ⟨hi, hr⟩ := (verify_iff h₁ h₂ hx hw).mp hv
    simp only [polarityTwoKTwoCFiveFreeDec, hx, decide_eq_true_eq]
    exact ⟨hi, polar_of_rules hi.1 hr⟩

end MetaMathlibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFree
