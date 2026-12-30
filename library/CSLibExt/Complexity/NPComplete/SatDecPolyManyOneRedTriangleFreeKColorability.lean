/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TriangleFreeKColorabilityDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Combinatorics.Graph.MycielskiTheorem

/-!
# SAT and triangle-free graph coloring

The hardness half for a fixed number of colors. The graph, well-formedness conditions and
bit-string encoding are those of `TriangleFreeKColorabilityDefs`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TriangleFreeKColorability

open GraphColoring (GraphColoringInstance)
open BitstringEncoding
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding

private abbrev Edges := List (ℕ × ℕ)

private def Paintable {V : Type} (k : ℕ) (es : List (V × V)) : Prop :=
  ∃ c : V → Fin k, ∀ e ∈ es, c e.1 ≠ c e.2

-- The internal edges `pins` are colorable, but every coloring agrees at `a` and `b`.
-- Both the internal edges and the pair (a, b) are oriented edges of H.
private structure Pattern (k d : ℕ) where
  H : SimpleGraph (Fin d)
  free : H.CliqueFree 3
  pins : List (Fin d × Fin d)
  nodup : pins.Nodup
  edges : ∀ e ∈ pins, e.1 < e.2 ∧ H.Adj e.1 e.2
  a : Fin d
  b : Fin d
  lt : a < b
  adj : H.Adj a b
  paint : Paintable k pins
  force : ∀ c : Fin d → Fin k, (∀ e ∈ pins, c e.1 ≠ c e.2) → c a = c b

-- Stop as soon as deleting the next edge makes the remaining list colorable.
private theorem pattern_of_unpaintable {k d : ℕ} (hk : 3 ≤ k) {H : SimpleGraph (Fin d)}
    (hf : H.CliqueFree 3) {es : List (Fin d × Fin d)} (hn : es.Nodup)
    (he : ∀ e ∈ es, e.1 < e.2 ∧ H.Adj e.1 e.2) (hu : ¬Paintable k es) :
    Nonempty (Pattern k d) := by
  induction es with
  | nil => exact (hu ⟨fun _ => ⟨0, by omega⟩, by simp⟩).elim
  | cons e es ih =>
    have ht := fun f h => he f (List.mem_cons_of_mem e h)
    by_cases hp : Paintable k es
    · obtain ⟨hl, ha⟩ := he e List.mem_cons_self
      refine ⟨⟨H, hf, es, (List.nodup_cons.mp hn).2, ht, e.1, e.2, hl, ha, hp, ?_⟩⟩
      intro c hc
      by_contra hne
      apply hu
      refine ⟨c, fun f h => ?_⟩
      rcases List.mem_cons.mp h with rfl | h
      · exact hne
      · exact hc f h
    · exact ih (List.nodup_cons.mp hn).2 ht hp

private theorem exists_pattern (k : ℕ) (hk : 3 ≤ k) : ∃ d, Nonempty (Pattern k d) := by
  classical
  obtain ⟨V, inst, G, hf, hχ⟩ := mycielski_theorem.{0, 0, 0}.2 (k + 1)
  let e := (Fintype.equivFin V).symm
  let H := G.comap e
  have iso : H ≃g G := SimpleGraph.Iso.comap e G
  let s := Finset.univ.filter fun p : Fin (Fintype.card V) × Fin (Fintype.card V) =>
    p.1 < p.2 ∧ H.Adj p.1 p.2
  have mem (p) : p ∈ s.toList ↔ p.1 < p.2 ∧ H.Adj p.1 p.2 := by simp [s]
  refine ⟨_, pattern_of_unpaintable hk (hf.comap iso.symm.isContained') s.nodup_toList
    (fun p h => (mem p).mp h) ?_⟩
  rintro ⟨c, hc⟩
  have hcol : H.Colorable k := by
    refine ⟨SimpleGraph.Coloring.mk c fun {u v} huv => ?_⟩
    rcases lt_or_gt_of_ne huv.ne with h | h
    · exact hc (u, v) ((mem _).mpr ⟨h, huv⟩)
    · exact (hc (v, u) ((mem _).mpr ⟨h, huv.symm⟩)).symm
  rw [← SimpleGraph.chromaticNumber_congr iso] at hχ
  exact (Nat.not_succ_le_self k) (Nat.cast_le.mp (hχ.trans hcol.chromaticNumber_le))

variable {k d : ℕ}

private def label (u : ℕ) (p : Fin d) := u * d + p.val

-- One copy per vertex. Each input edge (u, v) joins port a in copy u to port b in copy v.
private def wires (P : Pattern k d) (n : ℕ) (es : Edges) : Edges :=
  ((List.range n).flatMap fun u => P.pins.map (Prod.map (label u) (label u))) ++
    es.map fun e => (label e.1 P.a, label e.2 P.b)

private def output (P : Pattern k d) (n : ℕ) (es : Edges) : GraphColoringInstance :=
  (n * d, wires P n es, k)

private def Good (n : ℕ) (es : Edges) : Prop :=
  es.Nodup ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2

private theorem label_lt {i n : ℕ} (hi : i < n) (p : Fin d) : label i p < n * d := by
  have h := Nat.mul_le_mul_right d hi
  rw [Nat.succ_mul] at h
  exact lt_of_lt_of_le (Nat.add_lt_add_left p.isLt _) h

private theorem label_inj {i j : ℕ} {p q : Fin d} (h : label i p = label j q) :
    i = j ∧ p = q := by
  have hpq : p = q := by
    apply Fin.ext
    simpa only [label, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.isLt,
      Nat.mod_eq_of_lt q.isLt] using congrArg (· % d) h
  subst q
  exact ⟨Nat.eq_of_mul_eq_mul_right (by have := p.isLt; omega) (Nat.add_right_cancel h), rfl⟩

private theorem wires_nodup (P : Pattern k d) {n : ℕ} {es : Edges} (h : Good n es) :
    (wires P n es).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_flatMap.mpr ⟨fun u _ => P.nodup.map ?_, ?_⟩,
    h.1.map ?_, ?_⟩
  · intro x y he
    exact Prod.ext (label_inj (congrArg Prod.fst he)).2 (label_inj (congrArg Prod.snd he)).2
  · refine List.pairwise_lt_range.imp ?_
    intro i j hij e hi hj
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hi
    obtain ⟨q, _, he⟩ := List.mem_map.mp hj
    exact hij.ne (label_inj (congrArg Prod.fst he)).1.symm
  · intro x y he
    exact Prod.ext (label_inj (congrArg Prod.fst he)).1 (label_inj (congrArg Prod.snd he)).1
  · intro x hx y hy he
    obtain ⟨i, _, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨e, he', rfl⟩ := List.mem_map.mp hy
    exact (h.2 e he').2.2 ((label_inj (congrArg Prod.fst he)).1.symm.trans
      (label_inj (congrArg Prod.snd he)).1)

private def port (P : Pattern k d) (u : ℕ) : Fin d :=
  ⟨u % d, Nat.mod_lt _ (by have := P.a.isLt; omega)⟩

private theorem port_label (P : Pattern k d) (u : ℕ) (p : Fin d) : port P (label u p) = p := by
  exact Fin.ext ((Nat.mul_add_mod_self_right u d p.val).trans (Nat.mod_eq_of_lt p.isLt))

private theorem wires_spec (P : Pattern k d) {n : ℕ} {es : Edges} (h : Good n es)
    {e : ℕ × ℕ} (he : e ∈ wires P n es) :
    e.1 < n * d ∧ e.2 < n * d ∧ port P e.1 < port P e.2 ∧ P.H.Adj (port P e.1) (port P e.2) := by
  rcases List.mem_append.mp he with hi | hc
  · obtain ⟨i, hi', hx⟩ := List.mem_flatMap.mp hi
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have hu := List.mem_range.mp hi'
    simp only [Prod.map, port_label]
    exact ⟨label_lt hu _, label_lt hu _, P.edges p hp⟩
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hu, hv, -⟩ := h.2 f hf
    simp only [port_label]
    exact ⟨label_lt hu _, label_lt hv _, P.lt, P.adj⟩

private theorem output_good (P : Pattern k d) {n : ℕ} {es : Edges} (h : Good n es) :
    WellFormed k (output P n es) := by
  refine ⟨⟨wires_nodup P h, fun e he => ?_⟩, rfl, ?_⟩
  · obtain ⟨hu, hv, hl, -⟩ := wires_spec P h he
    exact ⟨hu, hv, fun eq => hl.ne (congrArg (port P) eq),
      fun hr => hl.not_ge (wires_spec P h hr).2.2.1.le⟩
  · have proj {i j : Fin (n * d)} (hij : (edgeGraph (n * d) (wires P n es)).Adj i j) :
        P.H.Adj (port P i) (port P j) := by
      obtain ⟨-, he | he⟩ := (SimpleGraph.fromRel_adj _ _ _).mp hij
      · exact (wires_spec P h he).2.2.2
      · exact (wires_spec P h he).2.2.2.symm
    intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := SimpleGraph.is3Clique_iff.mp hs
    exact P.free _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨proj hxy, proj hxz, proj hyz⟩)

private theorem output_iff (P : Pattern k d) {n : ℕ} {es : Edges} (h : Good n es) :
    GraphColoring.GraphColoringFeasible (output P n es) ↔ Paintable k es := by
  obtain ⟨c, hc⟩ := P.paint
  change (edgeGraph (n * d) (wires P n es)).Colorable k ↔ _
  constructor
  · rintro ⟨C⟩
    let g := Function.extend Fin.val (⇑C) (fun _ => c P.a)
    have hg (e) (he : e ∈ wires P n es) : g e.1 ≠ g e.2 := by
      obtain ⟨hu, hv, hl, -⟩ := wires_spec P h he
      let u : Fin (n * d) := ⟨e.1, hu⟩
      let v : Fin (n * d) := ⟨e.2, hv⟩
      change g u.val ≠ g v.val
      rw [show g u.val = C u from Fin.val_injective.extend_apply _ _ _,
        show g v.val = C v from Fin.val_injective.extend_apply _ _ _]
      exact C.valid ((SimpleGraph.fromRel_adj _ _ _).mpr
        ⟨fun eq => hl.ne (congrArg (fun x : Fin (n * d) => port P x) eq), Or.inl he⟩)
    have same (i : ℕ) (hi : i < n) : g (label i P.a) = g (label i P.b) := by
      refine P.force (fun p => g (label i p)) fun e he =>
        hg (label i e.1, label i e.2) (List.mem_append_left _ ?_)
      exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨e, he, rfl⟩⟩
    refine ⟨fun u => g (label u P.a), fun e he => ?_⟩
    dsimp only
    rw [same e.2 (h.2 e he).2.1]
    exact hg (label e.1 P.a, label e.2 P.b)
      (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))
  · rintro ⟨f, hf⟩
    -- Permute a single coloring independently in each copy to realize the prescribed color.
    let g (v : ℕ) := Equiv.swap (c P.a) (f (v / d)) (c (port P v))
    have g_label (i : ℕ) (p : Fin d) : g (label i p) = Equiv.swap (c P.a) (f i) (c p) := by
      have hd : 0 < d := by have := p.isLt; omega
      have hi : label i p / d = i := by
        rw [label, Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt p.isLt, Nat.add_zero]
      simp only [g, hi, port_label]
    have hg (e) (he : e ∈ wires P n es) : g e.1 ≠ g e.2 := by
      rcases List.mem_append.mp he with hi | ho
      · obtain ⟨i, _, hx⟩ := List.mem_flatMap.mp hi
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        simp only [Prod.map, g_label]
        exact (Equiv.swap _ _).injective.ne (hc p hp)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ho
        simp only [g_label, ← P.force c hc, Equiv.swap_apply_left]
        exact hf p hp
    refine ⟨SimpleGraph.Coloring.mk (fun i => g i) fun {i j} hij => ?_⟩
    exact ((SimpleGraph.fromRel_adj _ _ _).mp hij).2.elim (hg _) (fun he => (hg _ he).symm)

-- Each new vertex is adjacent to every earlier vertex.
private def enlarge (n : ℕ) (es : Edges) : ℕ → Edges
  | 0 => es
  | m + 1 => enlarge n es m ++ (List.range (n + m)).map fun v => (n + m, v)

private theorem enlarge_good {n : ℕ} {es : Edges} (h : Good n es) (m : ℕ) :
    Good (n + m) (enlarge n es m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [enlarge]
    constructor
    · refine List.nodup_append.mpr ⟨ih.1, List.nodup_range.map (fun _ _ he =>
        congrArg Prod.snd he), ?_⟩
      intro e he f hf eq
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
      exact (ih.2 e he).1.ne (congrArg Prod.fst eq)
    · intro e he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨h₁, h₂, h₃⟩ := ih.2 e he
        exact ⟨Nat.lt_succ_of_lt h₁, Nat.lt_succ_of_lt h₂, h₃⟩
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
        have hv' := List.mem_range.mp hv
        exact ⟨Nat.lt_succ_self _, Nat.lt_succ_of_lt hv', hv'.ne'⟩

private theorem enlarge_iff {n : ℕ} {es : Edges} (h : Good n es) (m : ℕ) :
    Paintable (m + 3) (enlarge n es m) ↔ Paintable 3 es := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← ih, enlarge]
    have bounds := (enlarge_good h m).2
    constructor
    · rintro ⟨c, hc⟩
      -- The new color cannot occur below the new vertex.
      have avoid (i : ℕ) (hi : i < n + m) : c i ≠ c (n + m) :=
        (hc (n + m, i) (List.mem_append_right _
          (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))).symm
      let f := (c (n + m)).succAbove
      let g := Function.invFun f
      have recover (i : ℕ) (hi : i < n + m) : f (g (c i)) = c i :=
        Function.invFun_eq (Fin.exists_succAbove_eq (avoid i hi))
      refine ⟨fun i => g (c i), fun e he eq => ?_⟩
      obtain ⟨hu, hv, -⟩ := bounds e he
      exact hc e (List.mem_append_left _ he)
        ((recover e.1 hu).symm.trans ((congrArg f eq).trans (recover e.2 hv)))
    · rintro ⟨c, hc⟩
      refine ⟨Function.update (fun i => (c i).castSucc) (n + m) (Fin.last (m + 3)),
        fun e he => ?_⟩
      rcases List.mem_append.mp he with he | he
      · obtain ⟨hu, hv, -⟩ := bounds e he
        rw [Function.update_of_ne hu.ne, Function.update_of_ne hv.ne]
        exact Fin.castSucc_injective _ |>.ne (hc e he)
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
        simp only [Function.update_self, Function.update_of_ne (List.mem_range.mp hi).ne]
        exact (Fin.castSucc_ne_last _).symm

-- Retain the unary input as a size bound, so no loop needs a binary vertex count as fuel.
private abbrev Input := List Bool × GraphColoringInstance

private def width (i : Input) := 4 * i.1.length

private def convert {m : ℕ} (P : Pattern (m + 3) d) (i : Input) : GraphColoringInstance :=
  output P (width i + m) (enlarge (width i) i.2.2.1 m)

private theorem poly_count (m : ℕ) : PolyRaw (fun i : Input => width i + m) :=
  ((PolyRaw.const 4).natMul (PolyRaw.fst.comp PolyRaw.length)).natAdd (PolyRaw.const m)

private theorem poly_vertices (m : ℕ) : PolyRaw (fun i : Input => List.range (width i + m)) := by
  apply (poly_count m).range (Polynomial.C 4 * Polynomial.X + Polynomial.C m)
  intro i
  have hl := PolyRaw.length_le_encode_list i.1
  rw [PolyRaw.encode_prod, List.length_append, length_delimit]
  simp only [width, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

private theorem poly_enlarge (m : ℕ) : PolyRaw (fun i : Input => enlarge (width i) i.2.2.1 m) := by
  induction m with
  | zero => exact PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst)
  | succ m ih =>
    exact ih.append ((poly_vertices m).listMap (f := fun i v => (width i + m, v))
      ((PolyRaw.fst.comp (poly_count m)).pair PolyRaw.snd))

private theorem poly_label {α : Type} [BitstringEncoding α] {u : α → ℕ} (hu : PolyRaw u)
    (p : Fin d) : PolyRaw (fun x => label (u x) p) :=
  (hu.natMul (PolyRaw.const d)).natAdd (PolyRaw.const p.val)

private theorem poly_convert {m : ℕ} (P : Pattern (m + 3) d) : PolyRaw (convert P) := by
  have pins (l : List (Fin d × Fin d)) : PolyRaw (fun x : Input × ℕ =>
      l.map (Prod.map (label x.2) (label x.2))) := by
    induction l with
    | nil => exact PolyRaw.nil
    | cons e l ih =>
      exact ((poly_label PolyRaw.snd e.1).pair (poly_label PolyRaw.snd e.2)).cons ih
  have blocks := (poly_vertices m).listFlatMap
    (f := fun _ u => P.pins.map (Prod.map (label u) (label u))) (pins P.pins)
  have links := (poly_enlarge m).listMap (f := fun _ e => (label e.1 P.a, label e.2 P.b))
    ((poly_label (PolyRaw.snd.comp PolyRaw.fst) P.a).pair
      (poly_label (PolyRaw.snd.comp PolyRaw.snd) P.b))
  exact ((poly_count m).natMul (PolyRaw.const d)).pair
    ((blocks.append links).pair (PolyRaw.const (m + 3)))

open GraphColoring.Hardness in
private theorem convert_correct {m : ℕ} (P : Pattern (m + 3) d) {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    triangleFreeKColorabilityDec (m + 3) (bitEncode (convert P (encodeE n es, target n es))) =
      col3Dec (encodeE n es) := by
  let i : Input := (encodeE n es, target n es)
  have hsize : n + 3 * es.length ≤ width i := by
    change n + 3 * es.length ≤ 4 * (encodeE n es).length
    clear hb
    induction es with
    | nil => simp [encodeE]; omega
    | cons e es ih =>
      simp only [encodeE, List.flatMap_cons, List.length_append, List.length_replicate,
        List.length_cons] at ih ⊢
      omega
  have hw := wellFormed_target (n := n) (es := es) (fun e he =>
    ⟨(hb e he).1, (hb e he).2.1⟩)
  have hb' (e) (he : e ∈ i.2.2.1) :
      e.1 < i.2.1 ∧ e.2 < i.2.1 ∧ e.1 ≠ e.2 := by
    obtain ⟨hu, hv, hn, -⟩ := hw.2 e he
    exact ⟨hu, hv, hn⟩
  have hg : Good (width i) i.2.2.1 := by
    refine ⟨hw.1, fun e he => ?_⟩
    obtain ⟨hu, hv, hn⟩ := hb' e he
    exact ⟨hu.trans_le hsize, hv.trans_le hsize, hn⟩
  have h := enlarge_good hg m
  apply Bool.eq_iff_iff.mpr
  rw [← graphColoringDec_target hb]
  simp only [triangleFreeKColorabilityDec, GraphColoring.graphColoringDec,
    bitDecode_bitEncode, decide_eq_true_eq, hw, true_and]
  change WellFormed (m + 3) (convert P i) ∧ GraphColoring.GraphColoringFeasible (convert P i) ↔
    (edgeGraph i.2.1 i.2.2.1).Colorable 3
  rw [convert, and_iff_right (output_good P h), output_iff P h, enlarge_iff hg,
    colorable_iff_exists_colProper hb']
  rfl

/-- **SAT reduces to K-COLORABILITY OF TRIANGLE-FREE GRAPHS for every fixed `K ≥ 3`.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT4]; Maffray and Preissmann
(1996); Kamiński and Lozin (2007), Theorem 2.3. -/
public theorem satDec_polyManyOneRed_triangleFreeKColorability (k : ℕ) (hk : 3 ≤ k) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (triangleFreeKColorabilityDec k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  obtain ⟨d, ⟨P⟩⟩ := exists_pattern (m + 3) hk
  obtain ⟨F, hF, he⟩ := poly_convert P
  have hp := FrameLoop.polyPack (Complexity.KeyTheorems.PHCollapse.polyEncode (α := List Bool))
    GraphColoring.Transducer.isPolyTime_convF
  refine ⟨F ∘ _ ∘ reduceCol, (isPolyTime_reduceCol.comp hp).comp hF, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hx,
    GraphColoring.Hardness.convF_encodeE]
  rw [← PolyRaw.encode_pair, he]
  exact (convert_correct P hb).symm

end MetaMathlibExt.Complexity.NPComplete.TriangleFreeKColorability
