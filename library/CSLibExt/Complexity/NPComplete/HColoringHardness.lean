/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HColoringDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Combinatorics.SimpleGraph.AlgebraicGraphTheory.Homomorphisms
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to H-COLORING for every fixed non-bipartite H

`satDec_polyManyOneRed_hColoring` starts from the reduction to three-coloring. Intermediate
instances are lists of edges with binary vertex names. The last step removes repeated undirected
edges and supplies a vertex bound, so no step needs to enumerate isolated vertices.

For a core, a power of the target graph implements any edge constraint preserved by its
idempotent operations. In a smallest counterexample, this rules out a proper preserved subset
containing a triangle. A three-step walk creates triangles, and a gadget with a pinned triangle
then forces the non-neighbors of each vertex to be independent. Three such sets cover the graph.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HColoring

open SimpleGraph Cslib.CookLevin Cslib.Complexity.Karp
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons)
open GraphColoring.Hardness (bitEncode_append)

private abbrev Edge := ℕ × ℕ
private abbrev Bits := List Bool

variable {V W : Type} {G : SimpleGraph V} {F : SimpleGraph W}

private def Fits (G : SimpleGraph V) (es : List Edge) : Prop :=
  ∃ c : ℕ → V, ∀ e ∈ es, G.Adj (c e.1) (c e.2)

private def Hard (G : SimpleGraph V) : Prop :=
  ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ x, ∃ es : List Edge,
    f x = bitEncode es ∧ (satDec x = true ↔ Fits G es)

private theorem Fits.map {es : List Edge} (h : Fits G es) (f : G →g F) : Fits F es := by
  obtain ⟨c, hc⟩ := h
  exact ⟨f ∘ c, fun e he => f.map_adj (hc e he)⟩

private theorem Hard.transfer (h : Hard G) (f : G →g F) (g : F →g G) : Hard F := by
  obtain ⟨p, hp, h⟩ := h
  refine ⟨p, hp, fun x => ?_⟩
  obtain ⟨es, he, hs⟩ := h x
  exact ⟨es, he, hs.trans ⟨(·.map f), (·.map g)⟩⟩

open GraphColoring.Hardness GraphColoring.Transducer in
private theorem hard_three : Hard (⊤ : SimpleGraph (Fin 3)) := by
  refine ⟨_, ((isPolyTime_reduceCol.comp isPolyTime_convF).comp polyAfterFrame).comp
    polyFirstFrame, fun x => ?_⟩
  obtain ⟨n, es, h, hb⟩ := reduceCol_range x
  have he : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hm := (gad_good n es n le_rfl he).2
  refine ⟨gad n es, ?_, ?_⟩
  · simp only [Function.comp_apply, h, convF_encodeE]
    change firstFrame (afterFrame (delimit (bitEncode (n + 3 * es.length)) ++
      (delimit (bitEncode (gad n es)) ++ bitEncode (3 : ℕ)))) = _
    rw [afterFrame_delimit, firstFrame_delimit]
  · rw [satDec_eq_col3Dec_reduceCol, h, col3Dec_encodeE_eq_true, and_iff_right he,
      ← colorable_target_iff hb]
    change (edgeGraph (n + 3 * es.length) (gad n es)).Colorable 3 ↔ _
    rw [colorable_iff_exists_colProper (fun e h =>
      ⟨(hm e h).2.1, (hm e h).2.2.1, (hm e h).2.2.2.1⟩)]
    rfl

/-! ### Polynomial-time substitution on edge lists -/

-- The first frame holds the unprocessed edges. Only these, not the accumulated output,
-- are passed to the emitter.
private def advance (emit : Bits → Bits) (s : Bits) : Bits :=
  let r := firstFrame s
  if r.isEmpty then s else delimit (afterFrame r) ++ (afterFrame s ++ emit r)

private theorem advance_bound {emit : Bits → Bits} {p : Polynomial ℕ}
    (hp : ∀ r, (emit r).length ≤ p.eval r.length) (s : Bits) (i : ℕ) :
    (firstFrame ((advance emit)^[i] s)).length ≤ s.length ∧
      ((advance emit)^[i] s).length ≤ s.length + i * (p.eval s.length + 1) := by
  induction i with
  | zero => simp; have := length_frames s; omega
  | succ i ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul]
    generalize (advance emit)^[i] s = t at *
    have h := length_frames t
    have hr := length_frames (firstFrame t)
    have he := (hp _).trans (TM2Composition.eval_mono p ih.1)
    simp only [advance]
    split
    · exact ⟨ih.1, by omega⟩
    · simp only [firstFrame_delimit, List.length_append, length_delimit]
      omega

private theorem edge_pass (g : List Edge → List Edge) (emit : Bits → Bits)
    (hp : IsPolyTime emit) (h₀ : g [] = [])
    (hs : ∀ e es, emit (bitEncode (e :: es)) ++ bitEncode (g es) = bitEncode (g (e :: es))) :
    ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ es, f (bitEncode es) = bitEncode (g es) := by
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime _⟩
  have ha : IsPolyTime (advance emit) := polyIte (polyFirstFrame.comp polyIsEmpty) hid
    (polyPack (polyFirstFrame.comp polyAfterFrame) (polyAppend polyAfterFrame
      (polyFirstFrame.comp hp)))
  obtain ⟨p, hq⟩ := hp.length_bound
  have hl := ha.iterate_of_length_bound (Polynomial.C 3 * (Polynomial.X +
      (Polynomial.X + 1) * (p + 1))) (by
    intro s i hi
    rw [length_bitEncode_bits, length_bitEncode_bits]
    rw [length_bitEncode_bits] at hi
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
    have := (advance_bound hq s i).2
    have := Nat.mul_le_mul hi (Nat.add_le_add_right
      (TM2Composition.eval_mono p (show s.length ≤ 3 * s.length by omega)) 1)
    omega)
  have run (es : List Edge) (acc : Bits) (n : ℕ) (hn : es.length ≤ n) :
      (advance emit)^[n] (delimit (bitEncode es) ++ acc) =
        delimit [] ++ (acc ++ bitEncode (g es)) := by
    induction es generalizing acc n with
    | nil =>
      rw [h₀, show bitEncode ([] : List Edge) = [] by rfl,
        Function.iterate_fixed (show advance emit (delimit [] ++ acc) = delimit [] ++ acc
          by simp [advance]), List.append_nil]
    | cons e es ih =>
      cases n with
      | zero => simp at hn
      | succ n =>
        have step : advance emit (delimit (bitEncode (e :: es)) ++ acc) =
            delimit (bitEncode es) ++ (acc ++ emit (bitEncode (e :: es))) := by
          have ne : (bitEncode (e :: es)).isEmpty = false := by
            rw [bitEncode_cons]; cases bitEncode e <;> rfl
          simp only [advance, firstFrame_delimit, afterFrame_delimit, ne, Bool.false_eq_true,
            ite_false]
          rw [bitEncode_cons, afterFrame_delimit]
        rw [Function.iterate_succ_apply, step, ih _ n (by simpa using hn), List.append_assoc,
          hs]
  refine ⟨_, (polyDelimit.comp hl).comp polyAfterFrame, fun es => ?_⟩
  have hle := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le
    (bitDecode_bitEncode es)
  simp only [Function.comp_apply]
  rw [← List.append_nil (delimit (bitEncode es)), run _ [] _ (by
    simp only [length_bitEncode_bits, List.length_append, length_delimit]; omega),
    afterFrame_delimit, List.nil_append]

/-! ### Fixed edge gadgets -/

-- A slot denotes a port (shared according to the input vertex), a pin (shared globally),
-- or a private vertex (shared only by identical copies of the same edge).
private abbrev Slot (V X : Type) := Bool ⊕ V ⊕ X
private abbrev Site (V X : Type) := ℕ ⊕ V ⊕ (Edge × X)
private abbrev Tag (V X : Type) := Option (V ⊕ X)

variable {X : Type}

private def place (e : Edge) : Slot V X → Site V X
  | .inl b => .inl (if b then e.1 else e.2)
  | .inr (.inl v) => .inr (.inl v)
  | .inr (.inr x) => .inr (.inr (e, x))

-- The final one makes the name a canonical binary numeral, even for an empty payload.
private def number (s : Bits) := Computability.decodeNat (s ++ [true])

private theorem number_code (s : Bits) : bitEncode (number s) = s ++ [true] := by
  apply (Cslib.Complexity.SatVerifier.encodeNat_decodeNat_eq_iff _).2
  exact Or.inr (by simp)

private def dataOf : Site V X → Tag V X × Edge
  | .inl u => (none, u, 0)
  | .inr (.inl v) => (some (.inl v), 0, 0)
  | .inr (.inr (e, x)) => (some (.inr x), e)

private def label (t : Tag V X → ℕ) (s : Site V X) : ℕ :=
  number (bitEncode (t (dataOf s).1, (dataOf s).2))

private theorem label_inj {t : Tag V X → ℕ} (ht : Function.Injective t) :
    Function.Injective (label t) := by
  intro s s' h
  have he := congrArg bitEncode h
  simp only [label, number_code, List.append_cancel_right_eq] at he
  have eq := congrArg (bitDecode (α := ℕ × Edge)) he
  simp only [bitDecode_bitEncode, Option.some.injEq, Prod.mk.injEq, ht.eq_iff] at eq
  rcases s with u | v | ⟨e, x⟩ <;> rcases s' with w | z | ⟨f, y⟩ <;>
    simp_all only [dataOf, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, Option.some.injEq,
      and_true, true_and, reduceCtorEq, false_and]

private theorem poly_label (t : Tag V X → ℕ) (s : Slot V X) :
    ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ e : Edge,
      f (bitEncode e) = bitEncode (label t (place e s)) := by
  rcases s with b | v | x
  · have side : IsPolyTime (if b then firstFrame else afterFrame) := by
      cases b
      · exact polyAfterFrame
      · exact polyFirstFrame
    refine ⟨_, polyAppend (polyPack (polyConst (bitEncode (t none)))
      (polyPack side (polyConst (bitEncode (0 : ℕ))))) (polyConst [true]), fun e => ?_⟩
    rw [label, number_code, show bitEncode e = delimit (bitEncode e.1) ++ bitEncode e.2 from rfl]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, firstFrame_delimit,
      afterFrame_delimit] <;> rfl
  · exact ⟨_, polyConst (bitEncode (label t (.inr (.inl v)))), fun _ => rfl⟩
  · have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime _⟩
    refine ⟨_, polyAppend (polyPack (polyConst (bitEncode (t (some (.inr x))))) hid)
      (polyConst [true]), fun e => ?_⟩
    rw [label, number_code]
    rfl

private def copyEdges (t : Tag V X → ℕ) (σ : X → Slot V X) (ps : List (X × X))
    (e : Edge) : List Edge :=
  ps.map fun p => (label t (place e (σ p.1)), label t (place e (σ p.2)))

private theorem poly_copies (t : Tag V X → ℕ) (σ : X → Slot V X) (ps : List (X × X)) :
    ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ es : List Edge,
      f (bitEncode es) = bitEncode (es.flatMap (copyEdges t σ ps)) := by
  have emit : ∃ b : Bits → Bits, IsPolyTime b ∧ ∀ e : Edge,
      b (bitEncode e) = bitEncode (copyEdges t σ ps e) := by
    induction ps with
    | nil => exact ⟨_, polyConst [], fun _ => rfl⟩
    | cons p ps ih =>
      obtain ⟨b, hb, h⟩ := ih
      obtain ⟨f, hf, h₁⟩ := poly_label t (σ p.1)
      obtain ⟨g, hg, h₂⟩ := poly_label t (σ p.2)
      refine ⟨_, polyPack (polyPack hf hg) hb, fun e => ?_⟩
      simp only [h₁, h₂, h, copyEdges, List.map_cons, bitEncode_cons]
      rfl
  obtain ⟨b, hb, h⟩ := emit
  refine edge_pass _ _ (polyFirstFrame.comp hb) rfl (fun e es => ?_)
  rw [Function.comp_apply, bitEncode_cons, firstFrame_delimit, h, List.flatMap_cons,
    bitEncode_append]

private theorem hard_of_gadget [Finite V] [Finite X] (σ : X → Slot V X) (P : X → X → Prop)
    (spec : ∀ es, Fits F es ↔ ∃ c : Site V X → V,
      ∀ e ∈ es, ∀ x y, P x y → G.Adj (c (place e (σ x))) (c (place e (σ y))))
    (h : Hard F) (v : V) : Hard G := by
  classical
  obtain ⟨_, ⟨t⟩⟩ := Finite.exists_equiv_fin (Tag V X)
  let tag := fun z => (t z).val
  have hi : Function.Injective (label tag) := label_inj (Fin.val_injective.comp t.injective)
  let _ := Fintype.ofFinite X
  let ps := (Finset.univ.filter fun p : X × X => P p.1 p.2).toList
  have mem (x y : X) : (x, y) ∈ ps ↔ P x y := by simp [ps]
  obtain ⟨f, hf, he⟩ := poly_copies tag σ ps
  obtain ⟨g, hg, hs⟩ := h
  refine ⟨_, hg.comp hf, fun x => ?_⟩
  obtain ⟨es, h₁, h₂⟩ := hs x
  refine ⟨_, by rw [Function.comp_apply, h₁, he], h₂.trans ((spec es).trans ?_)⟩
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨Function.extend (label tag) c (fun _ => v), fun e he' => ?_⟩
    obtain ⟨a, ha, hp⟩ := List.mem_flatMap.mp he'
    obtain ⟨⟨u, w⟩, hw, rfl⟩ := List.mem_map.mp hp
    simp only [hi.extend_apply]
    exact hc a ha u w ((mem u w).mp hw)
  · rintro ⟨c, hc⟩
    refine ⟨c ∘ label tag, fun e he' u w hw => ?_⟩
    exact hc _ (List.mem_flatMap.mpr ⟨e, he', List.mem_map.mpr ⟨(u, w), (mem u w).mpr hw, rfl⟩⟩)

/-! ### Realizing preserved relations on a core -/

-- An idempotent operation on the target that preserves adjacency coordinatewise.
private structure Op (G : SimpleGraph V) (I : Type) where
  val : (I → V) → V
  fix : ∀ v, val (fun _ => v) = v
  edge : ∀ {x y}, (∀ i, G.Adj (x i) (y i)) → G.Adj (val x) (val y)

private def Stable (G : SimpleGraph V) (S : V → Prop) : Prop :=
  ∀ {I : Type} (f : Op G I) {x : I → V}, (∀ i, S (x i)) → S (f.val x)

private def StableEdges (G H : SimpleGraph V) : Prop :=
  ∀ {I : Type} (f : Op G I) {x y : I → V}, (∀ i, H.Adj (x i) (y i)) →
    H.Adj (f.val x) (f.val y)

variable [Fintype V] {H : SimpleGraph V}

-- The pins in any solution give an endomorphism. On a core its inverse also preserves edges.
private theorem undo_pins (hc : G.IsCore) (p : G →g G) :
    ∃ q : G →g G, ∀ x, q (p x) = x := by
  let e := Equiv.ofBijective p (hc p)
  let S := {a : V × V | G.Adj a.1 a.2}
  let b := Equiv.prodCongr e e
  have hm : Set.MapsTo b S S := fun _ h => p.map_adj h
  have onto := ((S.toFinite.injOn_iff_bijOn_of_mapsTo hm).mp b.injective.injOn).surjOn
  refine ⟨⟨e.symm, ?_⟩, e.symm_apply_apply⟩
  intro x y h
  obtain ⟨z, hz, he⟩ := onto (show (x, y) ∈ S from h)
  change b.symm (x, y) ∈ S
  rwa [← he, b.symm_apply_apply]

-- One coordinate for each ordered edge of H. The two projections are ports; the constant
-- tuples form a single copy of G shared across all edges. Projection at an edge gives the
-- forward coloring. Reading a coloring of one copy gives an operation in the reverse direction.
private theorem hard_of_stable (hc : G.IsCore) (hs : StableEdges G H)
    {a b : V} (hab : H.Adj a b) (h : Hard H) : Hard G := by
  classical
  let I := {e : V × V // H.Adj e.1 e.2}
  let X := I → V
  let l : X := fun i => i.val.1
  let r : X := fun i => i.val.2
  let k (v : V) : X := fun _ => v
  let i : I := ⟨(a, b), hab⟩
  let j : I := ⟨(b, a), hab.symm⟩
  have hrl : r ≠ l := fun he => hab.ne (congrFun he.symm i)
  have hkl (v) : k v ≠ l := fun he => hab.ne ((congrFun he i).symm.trans (congrFun he j))
  have hkr (v) : k v ≠ r := fun he => hab.ne ((congrFun he j).symm.trans (congrFun he i))
  let σ (x : X) : Slot V X := if x = l then .inl true else if x = r then .inl false
    else if h : ∃ v, x = k v then .inr (.inl h.choose) else .inr (.inr x)
  have sk (v) : σ (k v) = .inr (.inl v) := by
    have hv : ∃ w, k v = k w := ⟨v, rfl⟩
    simp only [σ, hkl v, hkr v, ite_false, dite_eq_left hv]
    rw [show hv.choose = v from (congrFun hv.choose_spec i).symm]
  let P (x y : X) := ∀ t, G.Adj (x t) (y t)
  refine hard_of_gadget σ P ?_ h a
  intro es
  constructor
  · rintro ⟨c, he⟩
    let idx (e : Edge) : I := if m : e ∈ es then ⟨(c e.1, c e.2), he e m⟩ else i
    let d : Site V X → V := Sum.elim c (Sum.elim id fun p => p.2 (idx p.1))
    have eval (e) (m : e ∈ es) (x : X) : d (place e (σ x)) = x (idx e) := by
      dsimp only [σ]
      split
      · subst x; simp [place, d, l, idx, m]
      split
      · subst x; simp [place, d, r, idx, m]
      split
      · rename_i hx
        exact (congrFun hx.choose_spec (idx e)).symm
      · rfl
    refine ⟨d, fun e m x y hp => ?_⟩
    rw [eval e m, eval e m]
    exact hp _
  · rintro ⟨d, hd⟩
    by_cases hn : es = []
    · exact ⟨fun _ => a, by simp [hn]⟩
    obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil _ hn
    let pin (v : V) := d (.inr (.inl v))
    have hp : ∀ {v w}, G.Adj v w → G.Adj (pin v) (pin w) := by
      intro v w hv
      have h' := hd e₀ he₀ (k v) (k w) (fun _ => hv)
      rw [sk, sk] at h'
      exact h'
    obtain ⟨q, hq⟩ := undo_pins hc ⟨pin, hp⟩
    refine ⟨fun u => q (d (.inl u)), fun e m => ?_⟩
    let f : Op G I := {
      val := fun x => q (d (place e (σ x)))
      fix := fun v => by rw [sk]; exact hq v
      edge := fun {x y} hxy => q.map_adj (hd e m x y hxy) }
    have hr := hs f (x := l) (y := r) (fun t => t.property)
    change H.Adj (q (d (place e (σ l)))) (q (d (place e (σ r)))) at hr
    rw [show σ l = .inl true by simp [σ], show σ r = .inl false by simp [σ, hrl]] at hr
    exact hr

/-! ### Minimal counterexamples -/

private def Bad (G : SimpleGraph V) : Prop := ¬G.IsBipartite ∧ ¬Hard G

private def Smaller (V : Type) [Fintype V] : Prop :=
  ∀ {U : Type} [Fintype U], Fintype.card U < Fintype.card V → ∀ K : SimpleGraph U, ¬Bad K

private theorem Bad.core (h : Bad G) (sm : Smaller V) : G.IsCore := by
  classical
  intro p
  apply Function.Surjective.bijective_of_finite
  by_contra hn
  obtain ⟨a, ha⟩ := not_forall.mp hn
  let S := Set.range p
  have lt : Fintype.card S < Fintype.card V := by
    apply Fintype.card_lt_of_injective_of_notMem (fun x : S => x.val) Subtype.val_injective
      (b := a)
    rintro ⟨x, rfl⟩
    exact ha x.property
  let q : G →g G.induce S := ⟨Set.rangeFactorization p, fun {_ _} e => p.map_adj e⟩
  exact sm lt (G.induce S) ⟨fun hb => h.1 (.of_hom q hb),
    fun hh => h.2 (hh.transfer (Embedding.induce S).toHom q)⟩

omit [Fintype V] in
private theorem edge_of_nonbip (hn : ¬G.IsBipartite) : ∃ a b, G.Adj a b := by
  by_contra! h
  exact hn ⟨Coloring.mk (fun _ => 0) (fun {a b} hab => (h a b hab).elim)⟩

private theorem Bad.replace (h : Bad G) (sm : Smaller V) (hs : StableEdges G H)
    (hn : ¬H.IsBipartite) : Bad H := by
  obtain ⟨a, b, hab⟩ := edge_of_nonbip hn
  exact ⟨hn, fun hh => h.2 (hard_of_stable (h.core sm) hs hab hh)⟩

omit [Fintype V] in
private theorem nonbip_of_triangle {a b c : V} (ab : G.Adj a b) (ac : G.Adj a c)
    (bc : G.Adj b c) : ¬G.IsBipartite := by
  rintro ⟨d⟩
  exact (show ∀ i j k : Fin 2, i ≠ j → i ≠ k → j ≠ k → False by decide)
    (d a) (d b) (d c) (d.valid ab) (d.valid ac) (d.valid bc)

-- A proper closed subset with a triangle would give a smaller target. Isolated vertices
-- outside the subset have no effect on an edge-list instance.
private theorem Bad.spans (h : Bad G) (sm : Smaller V) {S : V → Prop} (hs : Stable G S)
    {a b c : V} (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c)
    (ha : S a) (hb : S b) (hc : S c) : ∀ v, S v := by
  classical
  intro v
  by_contra hv
  let K : SimpleGraph V := {
    Adj := fun x y => S x ∧ S y ∧ G.Adj x y
    symm := ⟨fun _ _ e => ⟨e.2.1, e.1, e.2.2.symm⟩⟩
    loopless := ⟨fun _ e => e.2.2.ne rfl⟩ }
  have stable : StableEdges G K := fun f _ _ e =>
    ⟨hs f (fun i => (e i).1), hs f (fun i => (e i).2.1), f.edge (fun i => (e i).2.2)⟩
  have bad := h.replace sm stable (nonbip_of_triangle (G := K) (a := a) (b := b) (c := c)
    ⟨ha, hb, ab⟩ ⟨ha, hc, ac⟩ ⟨hb, hc, bc⟩)
  let p : K →g K := ⟨fun x => if S x then x else a, fun {x y} e => by
    rw [ite_eq_left e.1, ite_eq_left e.2.1]; exact e⟩
  have eq : p v = p a := by change (if S v then v else a) = if S a then a else a; simp [hv]
  exact hv ((bad.core sm p).1 eq ▸ ha)

private def Triangular (G : SimpleGraph V) : Prop :=
  ∀ ⦃a b⦄, G.Adj a b → ∃ c, G.Adj a c ∧ G.Adj b c

-- If every walk of length three can be shortened to an edge, so can any odd walk.
omit [Fintype V] in
private theorem odd_adj (short : ∀ {x y u v}, G.Adj x u → G.Adj u v → G.Adj v y → G.Adj x y)
    {x y : V} (p : G.Walk x y) (ho : Odd p.length) : G.Adj x y := by
  match p with
  | .nil => simp at ho
  | .cons e .nil => exact e
  | .cons e (.cons d r) =>
    apply short e d
    exact odd_adj short r (by simp only [Nat.odd_iff, Walk.length_cons] at ho ⊢; omega)
termination_by p.length
decreasing_by simp

-- Maximize the edge set first to obtain a triangle, then keep just the triangular edges.
private theorem triangular_bad (sm : Smaller V) (hex : ∃ G : SimpleGraph V, Bad G) :
    ∃ H : SimpleGraph V, Bad H ∧ Triangular H := by
  classical
  obtain ⟨G, h, maxG⟩ := exists_maximal_of_wellFoundedGT Bad hex
  have tri : ∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := by
    by_contra! nt
    let K : SimpleGraph V := {
      Adj := fun x y => ∃ u v, G.Adj x u ∧ G.Adj u v ∧ G.Adj v y
      symm := ⟨by rintro x y ⟨u, v, xu, uv, vy⟩; exact ⟨v, u, vy.symm, uv.symm, xu.symm⟩⟩
      loopless := ⟨by rintro x ⟨u, v, xu, uv, vx⟩; exact nt x u v xu vx.symm uv⟩ }
    have le : G ≤ K := fun {x y} e => ⟨y, x, e, e.symm, e⟩
    have st : StableEdges G K := by
      intro I f x y e
      change ∀ i, ∃ u v, G.Adj (x i) u ∧ G.Adj u v ∧ G.Adj v (y i) at e
      choose u v hu hv hw using e
      exact ⟨f.val u, f.val v, f.edge hu, f.edge hv, f.edge hw⟩
    have back := maxG (h.replace sm st (fun hb => h.1 (Colorable.mono_left le hb))) le
    apply h.1
    refine isBipartite_iff_forall_walk_even_length.mpr fun x p => Nat.not_odd_iff_even.mp ?_
    exact fun ho => (odd_adj (fun e d r => back ⟨_, _, e, d, r⟩) p ho).ne rfl
  obtain ⟨a, b, c, ab, ac, bc⟩ := tri
  let H : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z
    symm := ⟨by rintro x y ⟨e, z, u, v⟩; exact ⟨e.symm, z, v, u⟩⟩
    loopless := ⟨fun _ e => e.1.ne rfl⟩ }
  have st : StableEdges G H := by
    intro I f x y e
    choose z u v using fun i => (e i).2
    exact ⟨f.edge (fun i => (e i).1), f.val z, f.edge u, f.edge v⟩
  refine ⟨H, h.replace sm st (nonbip_of_triangle (G := H) (a := a) (b := b) (c := c)
    ⟨ab, c, ac, bc⟩ ⟨ac, b, ab, bc.symm⟩ ⟨bc, a, ab.symm, ac.symm⟩), ?_⟩
  rintro x y ⟨e, z, u, v⟩
  exact ⟨z, ⟨u, y, e, v.symm⟩, ⟨v, x, e.symm, u.symm⟩⟩

/-! ### A triangle with one pinned vertex -/

private def Near (G : SimpleGraph V) (S : V → Prop) (x : V) : Prop :=
  ∃ u, S u ∧ G.Adj x u

private def Bridge (G : SimpleGraph V) (a x y : V) : Prop :=
  ∃ u v, G.Adj a u ∧ G.Adj a v ∧ G.Adj u v ∧ G.Adj x u ∧ G.Adj y v

-- The possible loops of the bridge with pin a.
private def Shared (G : SimpleGraph V) (a x : V) : Prop := Bridge G a x x

private def Overlap (G : SimpleGraph V) (a b : V) : Prop :=
  ∃ x, Shared G a x ∧ Shared G b x

section
omit [Fintype V]

private theorem stable_adj (G : SimpleGraph V) (a : V) : Stable G (G.Adj a) := by
  intro I f x h
  rw [← f.fix a]
  exact f.edge h

private theorem Stable.near {S : V → Prop} (hs : Stable G S) : Stable G (Near G S) := by
  intro I f x h
  unfold Near at h
  choose u hu he using h
  exact ⟨f.val u, hs f hu, f.edge he⟩

private theorem Bridge.symm {a x y : V} (h : Bridge G a x y) : Bridge G a y x := by
  obtain ⟨u, v, au, av, uv, xu, yv⟩ := h
  exact ⟨v, u, av, au, uv.symm, yv, xu⟩

private theorem Shared.symm {a x : V} (h : Shared G a x) : Shared G x a := by
  obtain ⟨u, v, au, av, uv, xu, xv⟩ := h
  exact ⟨u, v, xu, xv, uv, au, av⟩

private theorem Op.bridge {I : Type} (f : Op G I) {a x y : I → V}
    (h : ∀ i, Bridge G (a i) (x i) (y i)) : Bridge G (f.val a) (f.val x) (f.val y) := by
  unfold Bridge at h
  choose u v au av uv xu yv using h
  exact ⟨f.val u, f.val v, f.edge au, f.edge av, f.edge uv, f.edge xu, f.edge yv⟩

private theorem stable_shared (G : SimpleGraph V) (a : V) : Stable G (Shared G a) := by
  intro I f x h
  unfold Shared
  rw [← f.fix a]
  exact f.bridge h

private theorem stable_overlap (G : SimpleGraph V) (a : V) : Stable G (Overlap G a) := by
  intro I f x h
  unfold Overlap at h
  choose y ha hx using h
  exact ⟨f.val y, stable_shared G a f ha, f.bridge hx⟩

end

-- Any preserved set containing an edge has a neighborhood containing a triangle.
private theorem Bad.dominates (h : Bad G) (sm : Smaller V) (ht : Triangular G)
    {S : V → Prop} (hs : Stable G S) {x y : V} (hx : S x) (hy : S y) (e : G.Adj x y) :
    ∀ v, Near G S v := by
  obtain ⟨z, xz, yz⟩ := ht e
  exact h.spans sm hs.near e xz yz ⟨y, hy, e⟩ ⟨x, hx, e.symm⟩ ⟨x, hx, xz.symm⟩

private theorem Bad.common (h : Bad G) (sm : Smaller V) (ht : Triangular G) (a b : V) :
    ∃ v, G.Adj a v ∧ G.Adj b v := by
  obtain ⟨x, y, xy⟩ := edge_of_nonbip h.1
  obtain ⟨u, _, au⟩ := h.dominates sm ht (S := fun _ => True) (by intro I f v h; trivial)
    (x := x) (y := y) trivial trivial xy a
  obtain ⟨v, av, uv⟩ := ht au
  exact h.dominates sm ht (stable_adj G a) au av uv b

-- For an edge xy, each vertex of a triangle on xy works as the pin. Thus every pin works.
private theorem Bad.bridge (h : Bad G) (sm : Smaller V) (ht : Triangular G)
    {x y : V} (e : G.Adj x y) (a : V) : Bridge G a x y := by
  obtain ⟨z, xz, yz⟩ := ht e
  have stable : Stable G (fun v => Bridge G v x y) := by
    intro I f v hv
    rw [← f.fix x, ← f.fix y]
    exact f.bridge hv
  exact h.spans sm (S := fun v => Bridge G v x y) stable e xz yz ⟨y, z, e, xz, yz, e, yz⟩
    ⟨z, x, yz, e.symm, xz.symm, xz, e.symm⟩ ⟨y, x, yz.symm, xz.symm, e.symm, e, e.symm⟩ a

private theorem Bad.bridge_self (h : Bad G) (sm : Smaller V) (ht : Triangular G) (a b : V) :
    Bridge G a a b := by
  obtain ⟨v, av, bv⟩ := h.common sm ht a b
  obtain ⟨u, au, vu⟩ := ht av
  exact ⟨u, v, au, av, vu.symm, au, bv⟩

-- If the two sets of loops were disjoint, intersecting the two bridges would add the edge
-- between their pins without introducing a loop. Every added edge has an old common neighbor.
private theorem overlap_of_nonedge (sm : Smaller V)
    (maxG : Maximal (fun K => Bad K ∧ Triangular K) G) {a b : V} (ne : ¬G.Adj a b) :
    Overlap G a b := by
  classical
  obtain ⟨⟨h, ht⟩, hm⟩ := maxG
  by_contra hn
  let K : SimpleGraph V := {
    Adj := fun x y => Bridge G a x y ∧ Bridge G b x y
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun x e => hn ⟨x, e.1, e.2⟩⟩ }
  have le : G ≤ K := fun {_ _} e => ⟨h.bridge sm ht e a, h.bridge sm ht e b⟩
  have st : StableEdges G K := by
    intro I f x y e
    change Bridge G a (f.val x) (f.val y) ∧ Bridge G b (f.val x) (f.val y)
    rw [← f.fix a, ← f.fix b]
    exact ⟨f.bridge (fun i => (e i).1), f.bridge (fun i => (e i).2)⟩
  have tr : Triangular K := by
    intro x y _
    obtain ⟨v, xv, yv⟩ := h.common sm ht x y
    exact ⟨v, le xv, le yv⟩
  have back : K ≤ G := hm ⟨h.replace sm st (fun hb => h.1 (Colorable.mono_left le hb)), tr⟩ le
  exact ne (back ⟨h.bridge_self sm ht a b, (h.bridge_self sm ht b a).symm⟩)

-- A neighborhood cannot contain a triangle: it would have to contain its own center.
private theorem Bad.no_four (h : Bad G) (sm : Smaller V) {a x u v : V}
    (ax : G.Adj a x) (au : G.Adj a u) (av : G.Adj a v) (xu : G.Adj x u)
    (xv : G.Adj x v) (uv : G.Adj u v) : False :=
  (h.spans sm (stable_adj G a) xu xv uv ax au av a).ne rfl

-- First the vertices sharing an edge in their common neighborhood with a are independent.
-- Consequently Overlap a consists of non-neighbors of a, so the same argument applies again.
private theorem Bad.independent (h : Bad G) (sm : Smaller V) (ht : Triangular G)
    {a x y : V} (hx : Overlap G a x) (hy : Overlap G a y) (e : G.Adj x y) : False := by
  have disjoint {u v : V} (hu : Shared G u v) (adj : G.Adj u v) : False := by
    obtain ⟨s, t, us, ut, st, vs, vt⟩ := hu
    exact h.no_four sm adj us ut vs vt st
  obtain ⟨z, ⟨w, aw, zw⟩, az⟩ := h.dominates sm ht (stable_overlap G a) hx hy e a
  obtain ⟨v, wv, adj⟩ := h.dominates sm ht (stable_shared G w) aw.symm zw.symm az w
  exact disjoint wv adj

private theorem bad_impossible (sm : Smaller V)
    (maxG : Maximal (fun K => Bad K ∧ Triangular K) G) : False := by
  classical
  obtain ⟨h, ht⟩ := maxG.1
  obtain ⟨a, b, ab⟩ := edge_of_nonbip h.1
  obtain ⟨c, ac, bc⟩ := ht ab
  let t : Fin 3 → V := ![a, b, c]
  have map : ∀ i j, i ≠ j → G.Adj (t i) (t j) := by
    intro i j ne
    fin_cases i <;> fin_cases j <;>
      first | exact (ne rfl).elim | exact ab | exact ab.symm | exact ac | exact ac.symm
            | exact bc | exact bc.symm
  have cover (x : V) : ∃ i, ¬G.Adj (t i) x := by
    by_contra! all
    exact h.no_four sm (all 0).symm (all 1).symm (all 2).symm ab ac bc
  choose color miss using cover
  have proper : ∀ {x y}, G.Adj x y → color x ≠ color y := by
    intro x y xy eq
    have mx := miss x
    rw [eq] at mx
    exact h.independent sm ht (overlap_of_nonedge sm maxG mx)
      (overlap_of_nonedge sm maxG (miss y)) xy
  exact h.2 (hard_three.transfer ⟨t, fun {i j} => map i j⟩ (Coloring.mk color proper))

omit [Fintype V] in
private theorem hard_nonbip [Finite V] (hn : ¬G.IsBipartite) : Hard G := by
  classical
  let _ := Fintype.ofFinite V
  suffices aux : ∀ n, ∀ {U : Type} [Fintype U], Fintype.card U = n →
      ∀ K : SimpleGraph U, ¬Bad K by
    exact by_contra fun h => aux _ rfl G ⟨hn, h⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U inst eq K bad
    have sm : Smaller U := by
      intro W fw hw
      exact ih _ (eq ▸ hw) rfl
    obtain ⟨_, hm⟩ := exists_maximal_of_wellFoundedGT _ (triangular_bad sm ⟨K, bad⟩)
    exact bad_impossible sm hm

/-! ### Returning to the specified encoding -/

-- Keep loops: they are unsatisfiable in the intermediate model and malformed in the output.
private def orient (e : Edge) : Edge := if e.1 < e.2 then e else e.swap

private def clean (es : List Edge) := (es.map orient).dedup

private theorem poly_orient : ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ es : List Edge,
    f (bitEncode es) = bitEncode (es.map orient) := by
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime _⟩
  have hp := polyIte (polyNatLt polyFirstFrame polyAfterFrame) hid
    (polyPack polyAfterFrame polyFirstFrame)
  refine edge_pass _ _ ((polyFirstFrame.comp hp).comp polyDelimit) rfl (fun e es => ?_)
  rw [List.map_cons, bitEncode_cons, bitEncode_cons]
  have hd (n : ℕ) : Computability.decodeNat (bitEncode n) = n :=
    Option.some.inj (bitDecode_bitEncode n)
  rw [show bitEncode e = delimit (bitEncode e.1) ++ bitEncode e.2 by rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, hd,
    decide_eq_true_eq, orient]
  split <;> rfl

private def equalPair (x y : Bits) :=
  decide (Computability.decodeNat (firstFrame x) = Computability.decodeNat (firstFrame y)) &&
    decide (Computability.decodeNat (afterFrame x) = Computability.decodeNat (afterFrame y))

private theorem poly_dedup : ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ es : List Edge,
    f (bitEncode es) = bitEncode es.dedup := by
  have hp : IsPolyTime fun x => equalPair (firstFrame x) (afterFrame x) :=
    IsPolyTime.combine Bool.and
      (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
      (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))
  refine edge_pass _ _ (polyIte (polyAnyF hp polyFirstFrame polyAfterFrame)
    (polyConst []) (polyFirstFrame.comp polyDelimit)) rfl (fun e es => ?_)
  have same (s : Bits) (a : Edge) (ha : bitDecode s = some a) :
      equalPair (bitEncode e) s = decide (e = a) := by
    obtain ⟨h₁, h₂⟩ := decode_pair_fields ha
    obtain ⟨h₃, h₄⟩ := decode_pair_fields (bitDecode_bitEncode e)
    rw [equalPair, Option.some.inj h₁, Option.some.inj h₂, Option.some.inj h₃, Option.some.inj h₄]
    simp [Prod.ext_iff]
  simp only [bitEncode_cons, firstFrame_delimit, afterFrame_delimit, Function.comp_apply]
  rw [anyF_decode (bitDecode_bitEncode es) same, List.dedup_cons]
  simp only [List.any_eq_true, decide_eq_true_eq, show (∃ x ∈ es, e = x) ↔ e ∈ es by simp]
  split
  · rfl
  · rw [bitEncode_cons]

private def output (es : List Edge) : HColoringInstance :=
  (2 ^ (bitEncode es).length, es)

private theorem poly_output : ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ es : List Edge,
    f (bitEncode es) = bitEncode (output (clean es)) := by
  obtain ⟨f, hf, h⟩ := poly_orient
  obtain ⟨g, hg, h'⟩ := poly_dedup
  have p := hf.comp hg
  refine ⟨_, polyPack (polyAppend (p.comp (polySize Polynomial.X)) (polyConst [true])) p,
    fun es => ?_⟩
  change _ = delimit (Computability.encodeNat (2 ^ (bitEncode (clean es)).length)) ++
    bitEncode (clean es)
  simp only [Function.comp_apply, h, h', clean, Polynomial.eval_X, Emit3.encodeNat_two_pow]

private theorem bounded {es : List Edge} {e : Edge} (he : e ∈ es) :
    e.1 < (output es).1 ∧ e.2 < (output es).1 := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem he
  change e.1 < 2 ^ _ ∧ e.2 < 2 ^ _
  rw [← Nat.size_le, ← Nat.size_le, bitEncode_append, bitEncode_cons]
  simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length]
  omega

omit [Fintype V] in
private theorem fits_clean (es : List Edge) : Fits G (clean es) ↔ Fits G es := by
  unfold Fits
  apply exists_congr
  intro c
  simp only [clean, List.mem_dedup, List.forall_mem_map]
  apply forall_congr'
  intro e
  unfold orient
  split
  · rfl
  · exact forall_congr' fun _ => G.adj_comm _ _

private theorem output_correct {m : ℕ} {hs : List Edge} (hH : ValidPattern m hs)
    (es : List Edge) :
    hColoringDec m hs (bitEncode (output (clean es))) = true ↔ Fits (edgeGraph m hs) es := by
  obtain ⟨x, _, _⟩ := edge_of_nonbip hH.2
  simp only [hColoringDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [← fits_clean es]
  constructor
  · rintro ⟨_, c, hc⟩
    change Fin (output (clean es)).1 → Fin m at c
    refine ⟨fun v => if h : v < (output (clean es)).1 then c ⟨v, h⟩ else x, fun e he => ?_⟩
    obtain ⟨h₁, h₂⟩ := bounded he
    simp only [h₁, h₂, dite_true]
    exact hc e he h₁ h₂
  · rintro ⟨c, hc⟩
    refine ⟨⟨List.nodup_dedup _, ?_, hH.1⟩, fun i => c i.val, fun e he _ _ => hc e he⟩
    have lt (e : Edge) (he : e ∈ clean es) : e.1 < e.2 := by
      have ne : e.1 ≠ e.2 := fun eq => (hc e he).ne (congrArg c eq)
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp he)
      by_cases hu : u.1 < u.2 <;> simp [orient, hu] at ne ⊢
      omega
    intro e he
    obtain ⟨h₁, h₂⟩ := bounded he
    exact ⟨h₁, h₂, (lt e he).ne, fun h => (lt e he).not_ge (lt _ h).le⟩

/-- **SAT reduces to H-COLORING for every fixed non-bipartite `H`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Hell and Nešetřil (1990). -/
public theorem satDec_polyManyOneRed_hColoring (m : ℕ) (hs : List (ℕ × ℕ))
    (hH : ValidPattern m hs) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (hColoringDec m hs) := by
  obtain ⟨f, hf, h⟩ := hard_nonbip hH.2
  obtain ⟨g, hg, he⟩ := poly_output
  refine ⟨_, hf.comp hg, fun x => ?_⟩
  obtain ⟨es, h₁, h₂⟩ := h x
  rw [Function.comp_apply, h₁, he, Bool.eq_iff_iff, output_correct hH]
  exact h₂

end MetaMathlibExt.Complexity.NPComplete.HColoring
