/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.GraphColoringTwoKTwoNetFreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# GRAPH K-COLORABILITY on (2K₂, net)-free graphs belongs to NP

The vertex count is binary, so enumerating all vertices need not take polynomial time.
Neither forbidden graph has isolated vertices: every image of a vertex under an embedding
must occur in the edge list. We search only those endpoints, with one nested frame scan per
vertex of the fixed pattern. The verifier checks the two exclusions and the bounds on K in
addition to the ordinary sparse GRAPH COLORING certificate, with no extra witness bits.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringTwoKTwoNetFree

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open GraphColoring (GraphColoringInstance Graph graphColoringDec)

/-! ## Polynomial tests with a decoded edge list -/

-- `E` locates the edge list in the current input, which may also hold endpoints chosen by
-- outer scans. The unrestricted coloring verifier already rejects all decoding failures.
private def Checks (E : Bits → Bits) (P : Bits → List (ℕ × ℕ) → Prop) : Prop :=
  ∃ b : Bits → Bool, IsPolyTime b ∧ ∀ s es, bitDecode (E s) = some es → (b s = true ↔ P s es)

variable {E : Bits → Bits} {P Q : Bits → List (ℕ × ℕ) → Prop}

private theorem Checks.congr (h : Checks E P) (he : ∀ s es, P s es ↔ Q s es) : Checks E Q := by
  obtain ⟨b, hb, h⟩ := h
  exact ⟨b, hb, fun s es hd => (h s es hd).trans (he s es)⟩

private theorem Checks.and (hp : Checks E P) (hq : Checks E Q) :
    Checks E fun s es => P s es ∧ Q s es := by
  obtain ⟨p, hp, hp'⟩ := hp
  obtain ⟨q, hq, hq'⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.and hp hq, fun s es hd => by
    simp only [Bool.and_eq_true, hp' s es hd, hq' s es hd]⟩

private theorem Checks.or (hp : Checks E P) (hq : Checks E Q) :
    Checks E fun s es => P s es ∨ Q s es := by
  obtain ⟨p, hp, hp'⟩ := hp
  obtain ⟨q, hq, hq'⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.or hp hq, fun s es hd => by
    simp only [Bool.or_eq_true, hp' s es hd, hq' s es hd]⟩

private theorem Checks.not (hp : Checks E P) : Checks E fun s es => ¬ P s es := by
  obtain ⟨p, hp, hp'⟩ := hp
  exact ⟨_, polyNotB hp, fun s es hd => by simp [← hp' s es hd]⟩

private theorem Checks.iffConst (hp : Checks E P) (A : Prop) :
    Checks E fun s es => (P s es ↔ A) := by
  by_cases h : A
  · exact hp.congr fun _ _ => by simp [h]
  · exact hp.not.congr fun _ _ => by simp [h]

private theorem Checks.each {V : Type} [Finite V] {R : V → Bits → List (ℕ × ℕ) → Prop}
    (h : ∀ v, Checks E (R v)) : Checks E fun s es => ∀ v, R v s es := by
  classical
  let := Fintype.ofFinite V
  suffices ∀ S : Finset V, Checks E fun s es => ∀ v ∈ S, R v s es from
    (this Finset.univ).congr fun _ _ => by simp
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨_, polyHead (polyConst [true]), fun _ _ _ => by simp⟩
  | insert v _ _ ih => exact ((h v).and ih).congr fun _ _ => by rw [Finset.forall_mem_insert]

private theorem Checks.eqNat {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    Checks E fun s _ => decodeNat (a s) = decodeNat (b s) :=
  ⟨_, polyNatEq ha hb, fun _ _ _ => decide_eq_true_iff⟩

-- Pack the old input and each edge together, so an inner test can read both.
private theorem Checks.someEdge (hE : IsPolyTime E) (R : Bits → List (ℕ × ℕ) → ℕ × ℕ → Prop)
    (h : Checks (E ∘ firstFrame) fun t es => R (firstFrame t) es
      (decodeNat (firstFrame (afterFrame t)), decodeNat (afterFrame (afterFrame t)))) :
    Checks E fun s es => ∃ e ∈ es, R s es e := by
  classical
  obtain ⟨b, hb, hs⟩ := h
  let test := fun c e => b (delimit c ++ e)
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAnyF (P := test) ((polyPack polyFirstFrame polyAfterFrame).comp hb) hid hE, ?_⟩
  intro s es hd
  rw [anyF_decode (Q := fun e => decide (R s es e)) hd]
  · simp [List.any_eq_true]
  · rintro e ⟨u, v⟩ he
    obtain ⟨hu, hv⟩ := decode_pair_fields he
    have hu' : decodeNat (firstFrame e) = u := Option.some.inj hu
    have hv' : decodeNat (afterFrame e) = v := Option.some.inj hv
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simpa [test, hu', hv'] using hs (delimit s ++ e) es (by simp [hd])

private theorem Checks.memEdge (hE : IsPolyTime E) {a b : Bits → Bits}
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    Checks E fun s es => (decodeNat (a s), decodeNat (b s)) ∈ es := by
  have h := Checks.someEdge hE (fun s _ e => decodeNat (a s) = e.1 ∧ decodeNat (b s) = e.2)
    ((Checks.eqNat (polyFirstFrame.comp ha) (polyAfterFrame.comp polyFirstFrame)).and
      (Checks.eqNat (polyFirstFrame.comp hb) (polyAfterFrame.comp polyAfterFrame)))
  exact h.congr fun _ _ => by simp

/-! ## Searching for a fixed pattern -/

variable {V : Type} (H : SimpleGraph V)

-- The two equivalences impose injectivity and preservation of adjacency in both directions.
private def Matches (f : V → ℕ) (es : List (ℕ × ℕ)) : Prop :=
  ∀ u v, (f u = f v ↔ u = v) ∧
    ((f u ≠ f v ∧ ((f u, f v) ∈ es ∨ (f v, f u) ∈ es)) ↔ H.Adj u v)

private theorem checks_matches [Finite V] (hE : IsPolyTime E) (g : V → Bits → Bits)
    (hg : ∀ v, IsPolyTime (g v)) :
    Checks E fun s es => Matches H (fun v => decodeNat (g v s)) es := by
  unfold Matches
  refine Checks.each fun u => Checks.each fun v => ?_
  have he := Checks.eqNat (E := E) (hg u) (hg v)
  have ha := (Checks.memEdge hE (hg u) (hg v)).or (Checks.memEdge hE (hg v) (hg u))
  exact (he.iffConst (u = v)).and ((he.not.and ha).iffConst (H.Adj u v))

-- Choose images for S among the endpoints; the other images have already been assigned by g.
private def Search (S : Finset V) (g : V → ℕ) (es : List (ℕ × ℕ)) : Prop :=
  ∃ f : V → ℕ, (∀ v ∈ S, ∃ e ∈ es, f v = e.1 ∨ f v = e.2) ∧
    (∀ v ∉ S, f v = g v) ∧ Matches H f es

private theorem search_insert [DecidableEq V] {v : V} {S : Finset V} (hv : v ∉ S)
    (g : V → ℕ) (es : List (ℕ × ℕ)) :
    Search H (insert v S) g es ↔ ∃ e ∈ es,
      Search H S (Function.update g v e.1) es ∨ Search H S (Function.update g v e.2) es := by
  constructor
  · rintro ⟨f, h, hg, hm⟩
    obtain ⟨e, he, hve⟩ := h v (Finset.mem_insert_self ..)
    have hf : Search H S (Function.update g v (f v)) es := by
      refine ⟨f, fun u hu => h u (Finset.mem_insert_of_mem hu), ?_, hm⟩
      intro u hu
      by_cases huv : u = v
      · simp [huv]
      · rw [Function.update_of_ne huv]
        exact hg u (by simp [huv, hu])
    refine ⟨e, he, ?_⟩
    rcases hve with h₁ | h₂
    · exact Or.inl (h₁ ▸ hf)
    · exact Or.inr (h₂ ▸ hf)
  · rintro ⟨e, he, h⟩
    suffices ∀ z, (z = e.1 ∨ z = e.2) → Search H S (Function.update g v z) es →
        Search H (insert v S) g es from
      h.elim (this _ (.inl rfl)) (this _ (.inr rfl))
    rintro z hz ⟨f, hf, hg, hm⟩
    refine ⟨f, (Finset.forall_mem_insert ..).mpr ⟨⟨e, he, ?_⟩, hf⟩, ?_, hm⟩
    · rwa [hg v hv, Function.update_self]
    · intro u hu
      simp only [Finset.mem_insert, not_or] at hu
      rw [hg u hu.2, Function.update_of_ne hu.1]

private theorem checks_search [Finite V] (S : Finset V) (hE : IsPolyTime E)
    (g : V → Bits → Bits) (hg : ∀ v, IsPolyTime (g v)) :
    Checks E fun s es => Search H S (fun v => decodeNat (g v s)) es := by
  classical
  induction S using Finset.induction_on generalizing E g with
  | empty =>
    apply (checks_matches H hE g hg).congr
    intro s es
    constructor
    · exact fun hm => ⟨_, by simp, fun _ _ => rfl, hm⟩
    · rintro ⟨f, -, hf, hm⟩
      rwa [show (fun v => decodeNat (g v s)) = f from funext fun v => (hf v (by simp)).symm]
  | @insert v S hv ih =>
    let R := fun (s : Bits) es (z : ℕ) =>
      Search H S (Function.update (fun u => decodeNat (g u s)) v z) es
    have step (a : Bits → Bits) (ha : IsPolyTime a) :
        Checks (E ∘ firstFrame) fun t es => R (firstFrame t) es (decodeNat (a t)) := by
      let g' := Function.update (fun u => g u ∘ firstFrame) v a
      have hg' : ∀ u, IsPolyTime (g' u) := by
        intro u
        by_cases huv : u = v
        · simpa [g', huv] using ha
        · simpa [g', huv] using polyFirstFrame.comp (hg u)
      apply (ih (polyFirstFrame.comp hE) g' hg').congr
      intro t es
      have he : (fun u => decodeNat (g' u t)) =
          Function.update (fun u => decodeNat (g u (firstFrame t))) v (decodeNat (a t)) := by
        funext u
        by_cases huv : u = v <;> simp [g', huv]
      rw [he]
    have h := Checks.someEdge hE (fun s es e => R s es e.1 ∨ R s es e.2)
      ((step _ (polyAfterFrame.comp polyFirstFrame)).or
        (step _ (polyAfterFrame.comp polyAfterFrame)))
    exact h.congr fun _ _ => (search_insert H hv _ _).symm

-- On a well-formed graph the endpoints are all in range. Conversely, the hypothesis on H
-- guarantees that the image of each pattern vertex really is an endpoint.
private theorem search_iff [Fintype V] (hne : ∀ v, ∃ w, H.Adj v w)
    {i : GraphColoringInstance} (hw : GraphColoring.WellFormed i) :
    Search H Finset.univ (fun _ => 0) i.2.1 ↔ H.IsIndContained (Graph i) := by
  constructor
  · rintro ⟨f, hf, -, hm⟩
    have hlt (v : V) : f v < i.1 := by
      obtain ⟨e, he, h⟩ := hf v (Finset.mem_univ _)
      obtain ⟨hu, hv, -⟩ := hw.2 e he
      rcases h with h | h <;> rwa [h]
    let g : V → Fin i.1 := fun v => ⟨f v, hlt v⟩
    refine ⟨⟨⟨g, fun u v h => (hm u v).1.mp (congrArg Fin.val h)⟩, ?_⟩⟩
    intro u v
    change (Graph i).Adj (g u) (g v) ↔ H.Adj u v
    simpa only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq,
      Fin.ext_iff, g] using (hm u v).2
  · rintro ⟨g⟩
    refine ⟨fun v => (g v).val, ?_, by simp, ?_⟩
    · intro v _
      obtain ⟨w, hw⟩ := hne v
      have ha := g.map_adj_iff.mpr hw
      change g v ≠ g w ∧ (((g v).val, (g w).val) ∈ i.2.1 ∨
        ((g w).val, (g v).val) ∈ i.2.1) at ha
      rcases ha.2 with h | h
      · exact ⟨_, h, Or.inl rfl⟩
      · exact ⟨_, h, Or.inr rfl⟩
    · intro u v
      refine ⟨⟨fun h => g.injective (Fin.ext h), fun h => h ▸ rfl⟩, ?_⟩
      simpa only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq,
        Fin.ext_iff] using (g.map_adj_iff (v := u) (w := v))

private theorem twoKTwo_neighbors : ∀ v, ∃ w, twoKTwo.Adj v w := by
  have h : ∀ v : Fin 2, ∃ w, (SimpleGraph.pathGraph 2).Adj v w := by
    simp only [SimpleGraph.pathGraph_adj]
    decide
  rintro (v | v)
  · obtain ⟨w, hw⟩ := h v
    exact ⟨.inl w, SimpleGraph.sum_adj_inl.mpr hw⟩
  · obtain ⟨w, hw⟩ := h v
    exact ⟨.inr w, SimpleGraph.sum_adj_inr.mpr hw⟩

private theorem net_neighbors : ∀ v, ∃ w, net.Adj v w := by
  simp only [net, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  decide

/-! ## Adding the restrictions to the coloring verifier -/

private theorem restriction_test : ∃ b : Bits → Bool, IsPolyTime b ∧ ∀ x,
    graphColoringTwoKTwoNetFreeDec x = true ↔ graphColoringDec x = true ∧ b x = true := by
  let edges := firstFrame ∘ afterFrame
  let colors := afterFrame ∘ afterFrame
  have hE : IsPolyTime edges := polyAfterFrame.comp polyFirstFrame
  have hK : IsPolyTime colors := polyAfterFrame.comp polyAfterFrame
  have bounds : Checks edges fun x _ =>
      0 < decodeNat (colors x) ∧ ¬ decodeNat (firstFrame x) < decodeNat (colors x) :=
    Checks.and ⟨_, polyNatLt (polyConst []) hK, fun _ _ _ => decide_eq_true_iff⟩
      (Checks.not ⟨_, polyNatLt polyFirstFrame hK, fun _ _ _ => decide_eq_true_iff⟩)
  have noTwo := (checks_search twoKTwo Finset.univ hE (fun _ _ => []) (fun _ => polyConst [])).not
  have noNet := (checks_search net Finset.univ hE (fun _ _ => []) (fun _ => polyConst [])).not
  obtain ⟨b, hb, htest⟩ := bounds.and (noTwo.and noNet)
  refine ⟨b, hb, fun x => ?_⟩
  unfold graphColoringTwoKTwoNetFreeDec graphColoringDec
  cases hd : bitDecode (α := GraphColoringInstance) x with
  | none => simp
  | some i =>
    simp only [decide_eq_true_eq]
    unfold WellFormed
    by_cases hw : GraphColoring.WellFormed i
    · obtain ⟨hn, hr⟩ := decode_pair_fields hd
      obtain ⟨he, hk⟩ := decode_pair_fields hr
      have hn' : decodeNat (firstFrame x) = i.1 := Option.some.inj hn
      have hk' : decodeNat (colors x) = i.2.2 := Option.some.inj hk
      have ht : b x = true ↔ (0 < i.2.2 ∧ i.2.2 ≤ i.1) ∧
          ¬ twoKTwo.IsIndContained (Graph i) ∧ ¬ net.IsIndContained (Graph i) := by
        rw [← search_iff twoKTwo twoKTwo_neighbors hw, ← search_iff net net_neighbors hw]
        simpa only [hn', hk', not_lt, show decodeNat [] = 0 from rfl] using htest x i.2.1 he
      rw [ht]
      tauto
    · simp [hw]

/-- **GRAPH K-COLORABILITY ON (2K₂, NET)-FREE GRAPHS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem graphColoringTwoKTwoNetFree_mem_NP :
    graphColoringTwoKTwoNetFreeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨b, hb, htest⟩ := restriction_test
  obtain ⟨p, v, hv, hv'⟩ := GraphColoring.Verification.graphColoringDec_mem_NP
  refine ⟨p, _, Cslib.Complexity.PolynomialEncoding.StreamScan.polyCombinePair hv
    (Cslib.Complexity.isPolyTime_fst.comp hb), ?_⟩
  intro x
  rw [htest, hv']
  simp only [Function.comp_apply, Bool.and_eq_true, ← and_assoc, exists_and_right]

end MetaMathlibExt.Complexity.NPComplete.GraphColoringTwoKTwoNetFree
