/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThreeColorabilityLineGraphsDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# SAT reduces to three-colorability of line graphs

Starting with the three-coloring instances produced by the SAT reduction, write one Boolean
variable for each vertex and color. A chain of switches carries its truth value as the equality
pattern of two edge colors. Each clause connects three contacts in series: a false literal passes
the same color through, while a true one allows a change. The two ends must differ. The output
is the line graph of this network, so vertex colors there are edge colors here.

A site `(v, t)` indexes the switch at time `t` on the strip of variable `v`. Each strip has
18 switches per clause, including unused switches, so a contact can be located by the clause
index and literal position alone. Only variables appearing in the clauses have strips. Repeated
occurrences emit the same edges, which `clean` removes before numbering the line graph.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityLineGraphs

open BitstringEncoding Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open PolyRaw (pair fst snd snd_fst snd_snd natAdd natMul const singleton cons listMap listFlatMap)

private abbrev Color := Fin 3
private abbrev Site := ℕ × ℕ
private abbrev Pin := Site × ℕ
private abbrev Edge := Pin × Pin

private def Link (L : List Edge) (a b : Pin) : Prop := (a, b) ∈ L ∨ (b, a) ∈ L

private def Paint (L : List Edge) (c : Pin → Pin → Color) : Prop :=
  (∀ a b, Link L a b → c a b = c b a) ∧ ∀ a b d, Link L a b → Link L a d → c a b = c a d → b = d

private theorem flipLink {L : List Edge} {a b : Pin} (h : Link L a b) : Link L b a := h.symm

/-! ### Numbering root edges and emitting their line graph -/

private def key (e : Edge) : Sym2 Pin := s(e.1, e.2)

private def insertEdge (L : List Edge) (e : Edge) :=
  if L.any (fun f => decide (key f = key e)) then L else e :: L

private def clean (L : List Edge) := L.foldl insertEdge []

private theorem clean_spec (L : List Edge) : ((clean L).map key).Nodup ∧
    ∀ p, p ∈ (clean L).map key ↔ p ∈ L.map key := by
  suffices ∀ A : List Edge, (A.map key).Nodup → ((L.foldl insertEdge A).map key).Nodup ∧
      ∀ p, p ∈ (L.foldl insertEdge A).map key ↔ p ∈ A.map key ∨ p ∈ L.map key by
    simpa [clean] using this [] (by simp)
  induction L with
  | nil => simp
  | cons e L ih =>
    intro A ha
    have h : A.any (fun f => decide (key f = key e)) = true ↔ key e ∈ A.map key := by
      simp
    rw [List.foldl_cons, insertEdge, if_congr h rfl rfl]
    split
    · rename_i he
      refine ⟨(ih A ha).1, fun p => ?_⟩
      rw [(ih A ha).2, List.map_cons, List.mem_cons]
      by_cases hpe : p = key e
      · subst p
        simp [he]
      · simp [hpe]
    · rename_i he
      have hn : ((e :: A).map key).Nodup := by simp [he, ha]
      refine ⟨(ih _ hn).1, fun p => ?_⟩
      rw [(ih _ hn).2]
      simp only [List.map_cons, List.mem_cons]
      tauto

private abbrev Index := Edge × ℕ

private def meet (e f : Edge) : Bool :=
  decide (e.1 = f.1) || decide (e.1 = f.2) || decide (e.2 = f.1) || decide (e.2 = f.2)

private theorem meet_iff (e f : Edge) : meet e f = true ↔ ∃ x, x ∈ key e ∧ x ∈ key f := by
  simp only [meet, Bool.or_eq_true, decide_eq_true_eq, key, Sym2.mem_iff, or_and_right,
    exists_or, exists_eq_left]
  tauto

private def lineEdges (L : List Edge) :=
  (((L.zipIdx ×ˢ L.zipIdx).filter fun p => decide (p.1.2 < p.2.2) && meet p.1.1 p.2.1).map
    fun p => (p.1.2, p.2.2))

private def output (L : List Edge) : ThreeColorabilityLineGraphsInstance :=
  ((clean L).length, lineEdges (clean L))

private theorem mem_line (L : List Edge) (i j : ℕ) :
    (i, j) ∈ lineEdges L ↔ i < j ∧ ∃ hi : i < L.length, ∃ hj : j < L.length,
      meet L[i] L[j] = true := by
  have hp (p : Index × Index) : p ∈ L.zipIdx ×ˢ L.zipIdx ↔
      p.1 ∈ L.zipIdx ∧ p.2 ∈ L.zipIdx := List.mem_product
  simp only [lineEdges, List.mem_map, List.mem_filter, hp, Bool.and_eq_true,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨e, i⟩, f, j⟩, ⟨⟨he, hf⟩, hlt, hm⟩, rfl, rfl⟩
    change (e, i) ∈ L.zipIdx at he
    change (f, j) ∈ L.zipIdx at hf
    obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp he)
    obtain ⟨hj, hf'⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hf)
    refine ⟨hlt, hi, hj, ?_⟩
    change L[i] = e at he'
    change L[j] = f at hf'
    rw [he', hf']
    exact hm
  · rintro ⟨hlt, hi, hj, hm⟩
    exact ⟨((L[i], i), (L[j], j)), ⟨⟨List.mem_zipIdx_iff_getElem?.mpr
      (List.getElem?_eq_getElem hi), List.mem_zipIdx_iff_getElem?.mpr
      (List.getElem?_eq_getElem hj)⟩, hlt, hm⟩, rfl, rfl⟩

private theorem line_wf (L : List Edge) : GraphColoring.WellFormed (L.length, lineEdges L, 3) := by
  constructor
  · have hn : (L.zipIdx.map Prod.snd ×ˢ L.zipIdx.map Prod.snd).Nodup :=
      (List.nodup_zipIdx_map_snd L).product (List.nodup_zipIdx_map_snd L)
    have he : (L.zipIdx ×ˢ L.zipIdx).map (fun p => (p.1.2, p.2.2)) =
        (L.zipIdx.map Prod.snd ×ˢ L.zipIdx.map Prod.snd) := by
      change ((L.zipIdx.flatMap fun a => L.zipIdx.map (Prod.mk a)).map _) =
        (L.zipIdx.map Prod.snd).flatMap (fun a => (L.zipIdx.map Prod.snd).map (Prod.mk a))
      simp only [List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]
    rw [← he] at hn
    exact hn.sublist ((List.filter_sublist).map _)
  · rintro ⟨i, j⟩ hij
    obtain ⟨hlt, hi, hj, -⟩ := (mem_line L i j).mp hij
    exact ⟨hi, hj, hlt.ne, fun h => hlt.not_ge ((mem_line L j i).mp h).1.le⟩

private theorem line_adj (L : List Edge) (i j : Fin L.length) :
    (edgeGraph L.length (lineEdges L)).Adj i j ↔
      i ≠ j ∧ ∃ x, x ∈ key (L.get i) ∧ x ∈ key (L.get j) := by
  rw [edgeGraph, SimpleGraph.fromRel_adj, mem_line, mem_line]
  simp only [meet_iff, List.get_eq_getElem]
  constructor
  · rintro ⟨hne, ⟨_, _, _, h⟩ | ⟨_, _, _, x, hx, hy⟩⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, x, hy, hx⟩
  · rintro ⟨hne, x, hx, hy⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨hne, .inl ⟨h, i.isLt, j.isLt, x, hx, hy⟩⟩
    · exact ⟨hne, .inr ⟨h, j.isLt, i.isLt, x, hy, hx⟩⟩

private theorem line_correct (L : List Edge) (hl : ∀ e ∈ L, e.1 ≠ e.2) :
    WellFormed (output L) ∧ (ThreeColorabilityLineGraphsFeasible (output L) ↔ ∃ c, Paint L c) := by
  classical
  let E := clean L
  let f (i : Fin E.length) := key (E.get i)
  have hi : Function.Injective f := by
    intro i j h
    have hk : E.Nodup := List.Nodup.of_map _ (clean_spec L).1
    exact hk.injective_get (List.inj_on_of_nodup_map (clean_spec L).1
      (List.get_mem E i) (List.get_mem E j) h)
  have hr (p : Sym2 Pin) : (∃ i, f i = p) ↔ p ∈ L.map key := by
    rw [← (clean_spec L).2, List.mem_map]
    simp only [List.mem_iff_get, f, E]
    exact ⟨fun ⟨i, h⟩ => ⟨_, ⟨i, rfl⟩, h⟩, fun ⟨_, ⟨i, rfl⟩, h⟩ => ⟨i, h⟩⟩
  have reach (a b : Pin) : Link L a b ↔ ∃ i, f i = s(a,b) := by
    rw [hr, List.mem_map]
    simp only [Link, Prod.exists, key, Sym2.eq_iff]
    grind
  have getLink (i : Fin E.length) : Link L (E.get i).1 (E.get i).2 :=
    (reach ..).mpr ⟨i, rfl⟩
  refine ⟨⟨line_wf E, ?_⟩, ?_⟩
  · let r := Fintype.equivFin (Set.range (fun p : Fin E.length × Bool =>
      if p.2 then (E.get p.1).1 else (E.get p.1).2))
    let a := fun i => r ⟨(E.get i).1, (i, true), rfl⟩
    let b := fun i => r ⟨(E.get i).2, (i, false), rfl⟩
    let g := fun i => s(a i, b i)
    let H := SimpleGraph.fromEdgeSet (Set.range g)
    have hm (i) : g i ∈ H.edgeSet := by
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      refine ⟨⟨i, rfl⟩, ?_⟩
      intro h
      have he : a i = b i := Sym2.mk_isDiag_iff.mp h
      simp only [a, b, r.injective.eq_iff, Subtype.ext_iff] at he
      rcases getLink i with hh | hh
      · exact hl _ hh he
      · exact hl _ hh he.symm
    let k (i) : H.edgeSet := ⟨g i, hm i⟩
    have hk : Function.Injective k := by
      intro i j h
      apply hi
      have : g i = g j := congrArg Subtype.val h
      simpa only [f, key, g, Sym2.eq_iff, a, b, r.injective.eq_iff, Subtype.ext_iff] using this
    have hs : Function.Surjective k := by
      rintro ⟨e, he⟩
      rw [SimpleGraph.edgeSet_fromEdgeSet] at he
      obtain ⟨i, rfl⟩ := he.1
      exact ⟨i, rfl⟩
    refine ⟨_, H, ⟨{ toEquiv := Equiv.ofBijective k ⟨hk, hs⟩, map_rel_iff' := ?_ }⟩⟩
    intro i j
    change H.lineGraph.Adj (k i) (k j) ↔ (edgeGraph E.length (lineEdges E)).Adj i j
    refine Iff.trans ?_ (line_adj E i j).symm
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    refine and_congr (not_congr (@Function.Injective.eq_iff _ _ _ hk i j)) ?_
    simp only [k, g, key, Sym2.mem_iff, or_and_right, exists_or, exists_eq_left,
      a, b, r.injective.eq_iff, Subtype.ext_iff]
  · change (edgeGraph E.length (lineEdges E)).Colorable 3 ↔ _
    constructor
    · rintro ⟨C⟩
      let d := Function.extend f (fun i => C i) (fun _ => 0)
      refine ⟨fun a b => d s(a,b), fun a b _ => congrArg d (Sym2.eq_swap), ?_⟩
      intro a b z hb hz he
      obtain ⟨i, hi'⟩ := (reach ..).mp hb
      obtain ⟨j, hj'⟩ := (reach ..).mp hz
      change d s(a,b) = d s(a,z) at he
      rw [← hi', ← hj', show d (f i) = C i from hi.extend_apply ..,
        show d (f j) = C j from hi.extend_apply ..] at he
      by_contra h
      apply C.valid ((line_adj E i j).mpr ?_) he
      change i ≠ j ∧ ∃ x, x ∈ f i ∧ x ∈ f j
      rw [hi', hj']
      refine ⟨?_, a, by simp, by simp⟩
      rintro rfl
      rcases Sym2.eq_iff.mp (hi'.symm.trans hj') with h' | h'
      · exact h h'.2
      · exact h (h'.2.trans h'.1)
    · rintro ⟨c, hc, hd⟩
      refine ⟨SimpleGraph.Coloring.mk (fun i => c (E.get i).1 (E.get i).2) ?_⟩
      intro i j hij he
      obtain ⟨hne, x, hx, hy⟩ := (line_adj E i j).mp hij
      apply hne
      apply hi
      have ha := getLink i
      have hb := getLink j
      change c (E.get i).1 (E.get i).2 = c (E.get j).1 (E.get j).2 at he
      simp only [f, key, Sym2.eq_iff]
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with h | h
      · rw [h] at ha he
        exact .inl ⟨h, hd _ _ _ ha hb he⟩
      · rw [hc _ _ hb, h] at he
        rw [h] at ha
        exact .inr ⟨h, hd _ _ _ ha (flipLink hb) he⟩
      · rw [hc _ _ ha, h] at he
        have hh := flipLink ha
        rw [h] at hh
        exact .inr ⟨hd _ _ _ hh hb he, h⟩
      · rw [hc _ _ ha, hc _ _ hb, h] at he
        have hh := flipLink ha
        rw [h] at hh
        exact .inl ⟨hd _ _ _ hh (flipLink hb) he, h⟩

/-! ### A switch and its five external edges -/

private def Tri (a b c : Color) := a ≠ b ∧ a ≠ c ∧ b ≠ c

private def third (a b : Color) : Color := -(a + b)

private theorem tri_iff : ∀ a b c : Color, Tri a b c ↔ a ≠ b ∧ c = third a b := by
  unfold Tri third
  decide

-- The internal edges, in order, are 34, 57, 68, 79, 85, 96, 38, 49.
private def Local (a b c d e x y z w u v p q : Color) :=
  Tri x p c ∧ Tri x q b ∧ Tri y u a ∧ Tri z v e ∧ Tri y w d ∧ Tri z u p ∧ Tri w v q

-- An unequal pair determines the residual color, and the other pair is equal.
private def Turn (a b c d e : Color) :=
  (a = b ∧ Tri c d e) ∨ (c = d ∧ Tri a b e)

private theorem switch_out : ∀ x y z w u v p q : Color,
    x ≠ p → x ≠ q → y ≠ u → z ≠ v → y ≠ w → Tri z u p → Tri w v q →
    Turn (third y u) (third x q) (third x p) (third y w) (third z v) := by
  unfold Turn Tri third
  decide +kernel

private theorem local_turn {a b c d e x y z w u v p q : Color}
    (h : Local a b c d e x y z w u v p q) : Turn a b c d e := by
  obtain ⟨h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h
  obtain ⟨h₃, rfl⟩ := (tri_iff ..).mp h₃
  obtain ⟨h₄, rfl⟩ := (tri_iff ..).mp h₄
  obtain ⟨h₅, rfl⟩ := (tri_iff ..).mp h₅
  obtain ⟨h₆, rfl⟩ := (tri_iff ..).mp h₆
  obtain ⟨h₇, rfl⟩ := (tri_iff ..).mp h₇
  exact switch_out _ _ _ _ _ _ _ _ h₃.1 h₄.1 h₅.1 h₆.1 h₇.1 h₈ h₉

private theorem switch_in : ∀ a b c d e : Color, Turn a b c d e → ∃ x y : Color,
    let p := third x c
    let q := third x b
    let u := third y a
    let w := third y d
    Local a b c d e x y (third u p) w u (third w q) p q := by
  unfold Turn Local Tri third
  decide +kernel

/-! ### Graph coloring as clauses with a common sign -/

private abbrev Clause := Bool × ℕ × ℕ × ℕ

private def Holds (b : ℕ → Bool) (q : Clause) : Prop :=
  b q.2.1 = q.1 ∨ b q.2.2.1 = q.1 ∨ b q.2.2.2 = q.1

private def positive (u : ℕ) : Clause := (true, 3 * u, 3 * u + 1, 3 * u + 2)

private def negative (u v k : ℕ) : Clause := (false, 3 * u + k, 3 * v + k, 3 * v + k)

private def clauses (es : List (ℕ × ℕ)) : List Clause :=
  es.flatMap fun e => [positive e.1, positive e.2, negative e.1 e.2 0,
    negative e.1 e.2 1, negative e.1 e.2 2]

private theorem clauses_iff (es : List (ℕ × ℕ)) :
    (∃ b, ∀ q ∈ clauses es, Holds b q) ↔ ∃ c, ColProper c es := by
  simp only [clauses, List.forall_mem_flatMap, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true]
  constructor
  · rintro ⟨b, hb⟩
    let c (u : ℕ) : Color := if b (3 * u) then 0 else if b (3 * u + 1) then 1 else 2
    have hc (u) (h : Holds b (positive u)) : b (3 * u + (c u).val) = true := by
      simp only [Holds, positive] at h
      unfold c
      split <;> [skip; split] <;> simp_all
    refine ⟨c, fun e he eq => ?_⟩
    obtain ⟨hu, hv, h₀, h₁, h₂⟩ := hb e he
    have ha := hc _ hu
    have hd := hc _ hv
    rw [eq] at ha
    have hn : ∀ k : Color, Holds b (negative e.1 e.2 k.val) := by
      intro k
      fin_cases k
      · exact h₀
      · exact h₁
      · exact h₂
    simpa [Holds, negative, ha, hd] using hn (c e.2)
  · rintro ⟨c, hc⟩
    let b (x : ℕ) := decide ((c (x / 3)).val = x % 3)
    have hb (u k : ℕ) (hk : k < 3) : b (3 * u + k) = decide ((c u).val = k) := by
      simp only [b, show (3 * u + k) / 3 = u by omega, show (3 * u + k) % 3 = k by omega]
    have hp (u : ℕ) : Holds b (positive u) := by
      have hz : b (3 * u) = decide ((c u).val = 0) := hb u 0 (by decide)
      simp only [Holds, positive, hz, hb u 1 (by decide), hb u 2 (by decide),
        decide_eq_true_eq]
      have := (c u).isLt
      omega
    refine ⟨b, fun e he => ⟨hp _, hp _, ?_⟩⟩
    have hn (k : ℕ) (hk : k < 3) : Holds b (negative e.1 e.2 k) := by
      simp only [Holds, negative, hb _ k hk, decide_eq_false_iff_not]
      have h := hc e he
      omega
    exact ⟨hn 0 (by decide), hn 1 (by decide), hn 2 (by decide)⟩

/-! ### Wiring -/

private def inside : List (ℕ × ℕ) :=
  [(3, 4), (5, 7), (6, 8), (7, 9), (8, 5), (9, 6), (3, 8), (4, 9)]

private def next (s : Site) : Site := (s.1, s.2 + 1)

-- Edges out of 3 and 7 become the next switch's inputs at 5 and 4. At the two ends of the
-- strip these pairs terminate in leaves. An unused port at 6 needs no external edge: the two
-- internal colors already determine the third.
private def links (s : Site) : List Edge :=
  [((s, 3), (next s, 5)), ((s, 7), (next s, 4))]

private def unitEdges (s : Site) : List Edge :=
  (inside.map fun e => ((next s, e.1), (next s, e.2))) ++ links s ++ links (next s)

private def vars (Q : List Clause) : List ℕ := Q.flatMap fun q => [q.2.1, q.2.2.1, q.2.2.2]

private def strips (Q : List Clause) : List Edge :=
  (vars Q).flatMap fun v => (List.range (18 * Q.length)).flatMap fun t => unitEdges (v, t)

-- The first switch of a contact lies at an even time for positive clauses and an odd time
-- for negative ones. The three contacts have disjoint neighborhoods of connector pairs.
private def start (j : ℕ) (b : Bool) := 18 * j + if b then 2 else 3

private def tap (v t : ℕ) : Pin := ((v, t), 6)

private def stop (j : ℕ) : Pin := ((0, j), 0)

private def chain (q : Clause) (j : ℕ) : List Edge :=
  let t := start j q.1
  [(stop j, tap q.2.1 t), (tap q.2.1 (t + 1), tap q.2.2.1 (t + 6)),
    (tap q.2.2.1 (t + 7), tap q.2.2.2 (t + 12)), (tap q.2.2.2 (t + 13), stop j)]

private def wires (Q : List Clause) : List Edge := Q.zipIdx.flatMap fun p => chain p.1 p.2

private def root (Q : List Clause) := strips Q ++ wires Q

private theorem start_bounds (j : ℕ) (b : Bool) :
    18 * j + 2 ≤ start j b ∧ start j b ≤ 18 * j + 3 := by
  unfold start
  split <;> omega

private theorem loopless (Q : List Clause) : ∀ e ∈ root Q, e.1 ≠ e.2 := by
  simp only [root, List.forall_mem_append, strips, wires, List.forall_mem_flatMap]
  constructor
  · intro v _ t _
    simp [unitEdges, links, inside]
  · intro p _
    simp [chain, stop, tap]

private theorem strip_mem {Q : List Clause} {v t : ℕ} (hv : v ∈ vars Q) (ht : t < 18 * Q.length) :
    unitEdges (v, t) ⊆ root Q := fun _ he => List.mem_append_left _ <|
  List.mem_flatMap.mpr ⟨v, hv, List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht, he⟩⟩

private theorem wire_mem {Q : List Clause} {q : Clause} {j : ℕ} (hj : (q, j) ∈ Q.zipIdx) :
    chain q j ⊆ root Q := fun _ he => List.mem_append_right _ <|
  List.mem_flatMap.mpr ⟨_, hj, he⟩

/-! ### Reading a satisfying assignment -/

private def left (c : Pin → Pin → Color) (s : Site) := c (s, 3) (next s, 5)
private def right (c : Pin → Pin → Color) (s : Site) := c (s, 7) (next s, 4)
private def residual (c : Pin → Pin → Color) (s : Site) := third (c (s, 6) (s, 8)) (c (s, 6) (s, 9))

section
variable {L : List Edge} {c : Pin → Pin → Color}

private theorem tri_of (hc : Paint L c) {a b d e : Pin}
    (hb : Link L a b) (hd : Link L a d) (he : Link L a e)
    (h₁ : b ≠ d) (h₂ : b ≠ e) (h₃ : d ≠ e) : Tri (c a b) (c a d) (c a e) :=
  ⟨fun h => h₁ (hc.2 _ _ _ hb hd h), fun h => h₂ (hc.2 _ _ _ hb he h),
    fun h => h₃ (hc.2 _ _ _ hd he h)⟩

private theorem switch_turn (hc : Paint L c) (s : Site) (h : unitEdges s ⊆ L) :
    Turn (left c s) (right c s) (left c (next s)) (right c (next s)) (residual c (next s)) ∧
      ∀ a : Pin, (a.2 = 6 ∨ a.2 = 0) → Link L (next s, 6) a →
        c (next s, 6) a = residual c (next s) := by
  let t := next s
  have h₁ : Link L (t, 3) (t, 4) := Or.inl (h (by simp [unitEdges, inside, t]))
  have h₂ : Link L (t, 5) (t, 7) := Or.inl (h (by simp [unitEdges, inside, t]))
  have h₃ : Link L (t, 6) (t, 8) := Or.inl (h (by simp [unitEdges, inside, t]))
  have h₄ : Link L (t, 7) (t, 9) := Or.inl (h (by simp [unitEdges, inside, t]))
  have h₅ : Link L (t, 8) (t, 5) := Or.inl (h (by simp [unitEdges, inside, t]))
  have h₆ : Link L (t, 9) (t, 6) := Or.inl (h (by simp [unitEdges, inside, t]))
  have h₇ : Link L (t, 3) (t, 8) := Or.inl (h (by simp [unitEdges, inside, t]))
  have h₈ : Link L (t, 4) (t, 9) := Or.inl (h (by simp [unitEdges, inside, t]))
  have ha : Link L (s, 3) (t, 5) := Or.inl (h (by simp [unitEdges, links, t]))
  have hb : Link L (s, 7) (t, 4) := Or.inl (h (by simp [unitEdges, links, t]))
  have hd : Link L (t, 3) (next t, 5) := Or.inl (h (by simp [unitEdges, links, t]))
  have he : Link L (t, 7) (next t, 4) := Or.inl (h (by simp [unitEdges, links, t]))
  constructor
  · apply local_turn (x := c (t, 3) (t, 4)) (y := c (t, 5) (t, 7)) (z := c (t, 6) (t, 8))
      (w := c (t, 7) (t, 9)) (u := c (t, 8) (t, 5)) (v := c (t, 6) (t, 9))
      (p := c (t, 3) (t, 8)) (q := c (t, 4) (t, 9))
    unfold Local left right residual
    rw [show next s = t from rfl]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact tri_of hc h₁ h₇ hd (by simp) (by simp) (by simp)
    · rw [hc.1 _ _ h₁, hc.1 _ _ hb]
      exact tri_of hc (flipLink h₁) h₈ (flipLink hb) (by simp) (by simp) (by simp)
    · rw [hc.1 _ _ h₅, hc.1 _ _ ha]
      exact tri_of hc h₂ (flipLink h₅) (flipLink ha) (by simp) (by simp) (by simp)
    · exact (tri_iff ..).mpr ⟨fun eq => (show (t, 8) ≠ (t, 9) by simp)
        (hc.2 _ _ _ h₃ (flipLink h₆) eq), rfl⟩
    · rw [hc.1 _ _ h₂]
      exact tri_of hc (flipLink h₂) h₄ he (by simp) (by simp) (by simp)
    · rw [hc.1 _ _ h₃, hc.1 _ _ h₇]
      exact tri_of hc (flipLink h₃) h₅ (flipLink h₇) (by simp) (by simp) (by simp)
    · rw [hc.1 _ _ h₄, ← hc.1 _ _ h₆, hc.1 _ _ h₈]
      exact tri_of hc (flipLink h₄) h₆ (flipLink h₈) (by simp) (by simp) (by simp)
  · intro a htag hl
    exact ((tri_iff ..).mp (tri_of hc h₃ (flipLink h₆) hl (by simp)
      (by intro hh; subst a; simp at htag) (by intro hh; subst a; simp at htag))).2

private theorem alternating {a b c d e : Color} (h : Turn a b c d e) : c = d ↔ a ≠ b := by
  rcases h with ⟨h, k⟩ | ⟨h, k⟩ <;> have := k.1 <;> tauto

end

private def parity (t : ℕ) : Bool := decide (t % 2 = 0)

private theorem parity_next (t : ℕ) : parity (t + 1) = !parity t := by
  apply Bool.eq_iff_iff.mpr
  simp [parity]
  omega

private theorem parity_start (j : ℕ) (b : Bool) :
    parity (start j b) = b ∧ parity (start j b + 6) = b ∧ parity (start j b + 12) = b := by
  cases b <;> simp [start, parity] <;> omega

private def readBit (c : Pin → Pin → Color) (v : ℕ) := decide (left c (v, 0) = right c (v, 0))

section
variable {Q : List Clause} {c : Pin → Pin → Color} {v t : ℕ}

private theorem phase (hc : Paint (root Q) c) (hv : v ∈ vars Q) (ht : t ≤ 18 * Q.length) :
    left c (v, t) = right c (v, t) ↔ readBit c v = parity t := by
  induction t with
  | zero => simp [readBit, parity]
  | succ t ih =>
    have h := alternating (switch_turn hc (v, t) (strip_mem hv ht)).1
    change left c (v, t + 1) = right c (v, t + 1) ↔ _ at h
    rw [h, ne_eq, ih (by omega), parity_next]
    cases readBit c v <;> cases parity t <;> decide

private theorem contact (hc : Paint (root Q) c) (hv : v ∈ vars Q) (hp : 0 < t)
    (ht : t < 18 * Q.length) (hf : readBit c v ≠ parity t) (a b : Pin)
    (ha : a.2 = 6 ∨ a.2 = 0) (hb : b.2 = 6 ∨ b.2 = 0)
    (h₁ : (a, tap v t) ∈ root Q) (h₂ : (tap v (t + 1), b) ∈ root Q) :
    c a (tap v t) = c (tap v (t + 1)) b := by
  have hne := mt (phase hc hv ht.le).mp hf
  cases t with
  | zero => omega
  | succ t =>
    obtain ⟨hin, rin⟩ := switch_turn hc (v, t) (strip_mem hv (by omega))
    obtain ⟨hout, rout⟩ := switch_turn hc (v, t + 1) (strip_mem hv ht)
    have hi : Tri (left c (v, t + 1)) (right c (v, t + 1)) (residual c (v, t + 1)) :=
      hin.elim And.right (fun h => (hne h.1).elim)
    have ho : Tri (left c (v, t + 1)) (right c (v, t + 1)) (residual c (v, t + 2)) :=
      hout.elim (fun h => (hne h.1).elim) And.right
    exact (hc.1 _ _ (.inl h₁)).trans ((rin a ha (.inr h₁)).trans
      (((tri_iff ..).mp hi).2.trans (((tri_iff ..).mp ho).2.symm.trans (rout b hb (.inl h₂)).symm)))

private theorem sound (hc : Paint (root Q) c) : ∀ q ∈ Q, Holds (readBit c) q := by
  intro q hq
  obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp hq
  have hz : (q, j) ∈ Q.zipIdx := List.mem_zipIdx_iff_getElem?.mpr
    ((List.getElem?_eq_getElem hj).trans (congrArg some eq))
  have hv : ∀ v ∈ [q.2.1, q.2.2.1, q.2.2.2], v ∈ vars Q :=
    fun _ h => List.mem_flatMap.mpr ⟨q, hq, h⟩
  have hw : ∀ e ∈ chain q j, e ∈ root Q := fun _ he => wire_mem hz he
  simp only [chain, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hw
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hw
  by_contra h
  simp only [Holds, not_or] at h
  obtain ⟨p₁, p₂, p₃⟩ := parity_start j q.1
  have := start_bounds j q.1
  have step₁ := contact hc (hv q.2.1 (by simp)) (t := start j q.1) (by omega) (by omega)
    (p₁.symm ▸ h.1) _ _ (.inr rfl) (.inl rfl) h₀ h₁
  have step₂ := contact hc (hv q.2.2.1 (by simp)) (t := start j q.1 + 6) (by omega) (by omega)
    (p₂.symm ▸ h.2.1) _ _ (.inl rfl) (.inl rfl) h₁ h₂
  have step₃ := contact hc (hv q.2.2.2 (by simp)) (t := start j q.1 + 12) (by omega) (by omega)
    (p₃.symm ▸ h.2.2) _ _ (.inl rfl) (.inr rfl) h₂ h₃
  have he := hc.2 _ _ _ (.inl h₀) (.inr h₃)
    (step₁.trans (step₂.trans (step₃.trans (hc.1 _ _ (.inl h₃)))))
  simp [tap] at he

end

/-! ### Extending a satisfying assignment to the connector pairs -/

-- At a true literal switch from color 0 to 1 if that change has not happened already.
private def afterOne (b : ℕ → Bool) (q : Clause) : Color := if b q.2.1 = q.1 then 1 else 0

private def afterTwo (b : ℕ → Bool) (q : Clause) : Color :=
  if b q.2.2.1 = q.1 then 1 else afterOne b q

private def missing (Q : List Clause) (b : ℕ → Bool) (t : ℕ) : Color :=
  let j := t / 18
  let q := Q[j]?.getD default
  let a := start j q.1
  if t ≤ a then 0 else if t ≤ a + 6 then afterOne b q else if t ≤ a + 12 then afterTwo b q else 1

private def prev (s : Site) : Site := (s.1, if s.2 = 0 then 1 else s.2 - 1)

private theorem prev_next (s : Site) : prev (next s) = s := by simp [prev, next]

-- At each switch exactly one incident connector pair is unequal. Its missing color must be
-- the residual. If that pair joins both ends of a contact, the contact must pass its color
-- through. Otherwise the two ends take their colors from separate pairs.
private def signal (Q : List Clause) (b : ℕ → Bool) (s : Site) : Color :=
  if b s.1 = parity s.2 then missing Q b (prev s).2 else missing Q b s.2

private def pairA (Q : List Clause) (b : ℕ → Bool) (s : Site) : Color :=
  if b s.1 = parity s.2 then 0 else missing Q b s.2 + 1

private def pairB (Q : List Clause) (b : ℕ → Bool) (s : Site) : Color :=
  if b s.1 = parity s.2 then 0 else missing Q b s.2 + 2

private theorem signal_turn (Q : List Clause) (b : ℕ → Bool) (s : Site) :
    Turn (pairA Q b (prev s)) (pairB Q b (prev s)) (pairA Q b s) (pairB Q b s) (signal Q b s) := by
  have hp : parity (prev s).2 = !parity s.2 := by
    obtain ⟨v, _ | t⟩ := s
    · rfl
    · simp [prev, parity_next]
  have ht : ∀ z : Color, Tri (z + 1) (z + 2) z := by unfold Tri; decide
  simp only [pairA, pairB, signal, hp, show (prev s).1 = s.1 from rfl]
  cases b s.1 <;> cases parity s.2 <;> simp [Turn, ht]

private theorem signal_spec {Q : List Clause} {b : ℕ → Bool} (hb : ∀ q ∈ Q, Holds b q)
    {q : Clause} {j : ℕ} (hj : (q, j) ∈ Q.zipIdx) :
    let t := start j q.1
    signal Q b (q.2.1, t) = 0 ∧ signal Q b (q.2.1, t + 1) = afterOne b q ∧
    signal Q b (q.2.2.1, t + 6) = afterOne b q ∧ signal Q b (q.2.2.1, t + 7) = afterTwo b q ∧
    signal Q b (q.2.2.2, t + 12) = afterTwo b q ∧ signal Q b (q.2.2.2, t + 13) = 1 := by
  have hget : Q[j]? = some q := List.mem_zipIdx_iff_getElem?.mp hj
  have hq := hb q (List.mem_of_getElem? hget)
  let t := start j q.1
  have hbound : 18 * j + 2 ≤ t ∧ t ≤ 18 * j + 3 := start_bounds ..
  have hm (u : ℕ) (hu : t - 1 ≤ u) (hu' : u ≤ t + 13) : missing Q b u =
      if u ≤ t then 0 else if u ≤ t + 6 then afterOne b q else
      if u ≤ t + 12 then afterTwo b q else 1 := by
    unfold missing
    simp only [show u / 18 = j by omega, hget, Option.getD_some, t]
  have step (v a : ℕ) (ha : parity a = q.1) (l r : Color)
      (h₁ : missing Q b (prev (v, a)).2 = l) (h₂ : missing Q b a = l)
      (h₃ : missing Q b (a + 1) = r) (h₄ : b v ≠ q.1 → l = r) :
      signal Q b (v, a) = l ∧ signal Q b (v, a + 1) = r := by
    simp only [signal, parity_next, ha, h₁, h₂, h₃, ite_self]
    change _ ∧ (if b v = !q.1 then missing Q b a else r) = r
    split
    · rename_i he
      exact ⟨trivial, h₂.trans (h₄ (by rw [he]; simp))⟩
    · exact ⟨trivial, rfl⟩
  obtain ⟨p₁, p₂, p₃⟩ := parity_start j q.1
  have first := step q.2.1 t p₁ 0 (afterOne b q) (by
    simp only [prev, ite_eq_right (show t ≠ 0 by omega)]
    rw [hm _ (by omega) (by omega), ite_eq_left (by omega)])
    (by rw [hm _ (by omega) (by omega)]; simp)
    (by rw [hm _ (by omega) (by omega)]; simp) (fun h => by simp [afterOne, h])
  have second := step q.2.2.1 (t + 6) p₂ (afterOne b q) (afterTwo b q) (by
    simp only [prev, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      Nat.add_one_sub_one]
    rw [hm _ (by omega) (by omega)]
    split_ifs <;> first | rfl | omega)
    (by rw [hm _ (by omega) (by omega)]; simp)
    (by rw [hm _ (by omega) (by omega)]; simp) (fun h => by simp [afterTwo, h])
  have last := step q.2.2.2 (t + 12) p₃ (afterTwo b q) 1 (by
    simp only [prev, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      Nat.add_one_sub_one]
    rw [hm _ (by omega) (by omega)]
    split_ifs <;> first | rfl | omega)
    (by rw [hm _ (by omega) (by omega)]; simp)
    (by rw [hm _ (by omega) (by omega)]; simp) (by
      intro h
      rcases hq with he | he | he
      · simp [afterTwo, afterOne, he]
      · simp [afterTwo, he]
      · exact (h he).elim)
  exact ⟨first.1, first.2, second.1, second.2, last⟩

/-! ### Coloring each switch -/

-- Slot zero stands for the external edge at a port. Other slots refer to neighbors in the
-- same switch. There is no external edge at 8 or 9.
private def slots : ℕ → List ℕ
  | 3 => [4, 8, 0]
  | 4 => [3, 9, 0]
  | 5 => [7, 8, 0]
  | 6 => [8, 9, 0]
  | 7 => [5, 9, 0]
  | 8 => [6, 5, 3]
  | 9 => [7, 6, 4]
  | _ => []

private def row (i j : ℕ) (x y z : Color) (k : ℕ) := if k = i then x else if k = j then y else z

private def Valid (f : ℕ → ℕ → Color) (a b c d e : Color) : Prop :=
  f 5 0 = a ∧ f 4 0 = b ∧ f 3 0 = c ∧ f 7 0 = d ∧ f 6 0 = e ∧
  (∀ p ∈ inside, f p.1 p.2 = f p.2 p.1) ∧ ∀ i, ((slots i).map (f i)).Nodup

private theorem extend_turn {a b c d e : Color} (h : Turn a b c d e) : ∃ f, Valid f a b c d e := by
  obtain ⟨x, y, hxy⟩ := switch_in a b c d e h
  let p := third x c
  let q := third x b
  let u := third y a
  let w := third y d
  let z := third u p
  let v := third w q
  let f : ℕ → ℕ → Color
    | 3 => row 4 8 x p c
    | 4 => row 3 9 x q b
    | 5 => row 7 8 y u a
    | 6 => row 8 9 z v e
    | 7 => row 5 9 y w d
    | 8 => row 6 5 z u p
    | 9 => row 7 6 w v q
    | _ => fun _ => 0
  refine ⟨f, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp [inside, f, row]
  · have hd (x y z : Color) (ht : Tri x y z) : [x, y, z].Nodup := by
      simp [ht.1, ht.2.1, ht.2.2]
    obtain ⟨h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := hxy
    intro i
    match i with
    | 3 => exact hd _ _ _ h₃
    | 4 => exact hd _ _ _ h₄
    | 5 => exact hd _ _ _ h₅
    | 6 => exact hd _ _ _ h₆
    | 7 => exact hd _ _ _ h₇
    | 8 => exact hd _ _ _ h₈
    | 9 => exact hd _ _ _ h₉
    | 0 | 1 | 2 | _ + 10 => exact List.nodup_nil

-- Except at the degree-two stop, a clause edge is the only one at its residual port.
private theorem wire_unique {Q : List Clause} {s : Site} {a d : Pin}
    (ha : Link (wires Q) (s, 6) a) (hd : Link (wires Q) (s, 6) d) : a = d := by
  have h (z : Pin) (hz : Link (wires Q) (s, 6) z) :
      ∃ q j, (q, j) ∈ Q.zipIdx ∧ Link (chain q j) (s, 6) z ∧ s.2 / 18 = j := by
    have hw : ∃ q j, (q, j) ∈ Q.zipIdx ∧ Link (chain q j) (s, 6) z := by
      rcases hz with h | h <;> obtain ⟨⟨q, j⟩, hj, hm⟩ := List.mem_flatMap.mp h
      · exact ⟨q, j, hj, .inl hm⟩
      · exact ⟨q, j, hj, .inr hm⟩
    obtain ⟨q, j, hj, hl⟩ := hw
    refine ⟨q, j, hj, hl, ?_⟩
    have := start_bounds j q.1
    simp only [Link, chain, stop, tap, List.mem_cons, Prod.mk.injEq, OfNat.ofNat_ne_zero,
      and_false, false_and, and_true, List.not_mem_nil, or_false, false_or, or_self] at hl
    rcases hl with ((h | h | h) | h | h | h) <;> simp [h.1, h.2] <;> omega
  obtain ⟨q, j, hj, h₁, rfl⟩ := h a ha
  obtain ⟨q', k, hk, h₂, rfl⟩ := h d hd
  have hget : Q[s.2 / 18]? = some q := List.mem_zipIdx_iff_getElem?.mp hj
  have hget' : Q[s.2 / 18]? = some q' := List.mem_zipIdx_iff_getElem?.mp hk
  have he := Option.some.inj (hget.symm.trans hget')
  subst q'
  simp [Link, chain, tap, stop] at h₁ h₂
  grind only

private def slot (a b : Pin) : ℕ :=
  match a.2, b.2 with
  | 3, 5 | 5, 3 | 7, 4 | 4, 7 | 6, 6 => 0
  | _, j => j

private def Fits (Q : List Clause) (a b : Pin) : Prop :=
  if a.2 = 0 then Link (wires Q) a b else
    slot a b ∈ slots a.2 ∧
    if slot a b ≠ 0 then b = (a.1, slot a b) else
    if a.2 = 6 then Link (wires Q) a b else
    b = match a.2 with
    | 3 => (next a.1, 5)
    | 7 => (next a.1, 4)
    | 5 => (prev a.1, 3)
    | _ => (prev a.1, 7)

private theorem fits {Q : List Clause} {a b : Pin} (h : Link (root Q) a b) : Fits Q a b := by
  have aux : ∀ e ∈ root Q, Fits Q e.1 e.2 ∧ Fits Q e.2 e.1 := by
    simp only [root, List.forall_mem_append, strips, List.forall_mem_flatMap]
    constructor
    · intro v _ t _
      simp [unitEdges, inside, links, Fits, slot, slots, prev_next]
    · rintro ⟨a, b⟩ he
      have hl : Link (wires Q) a b := .inl he
      have hr := flipLink hl
      obtain ⟨⟨q, j⟩, _, hm⟩ := List.mem_flatMap.mp he
      simp only [chain, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [Fits, slot, slots, show ∀ v t, (tap v t).2 = 6 from fun _ _ => rfl,
          show ∀ j, (stop j).2 = 0 from fun _ => rfl, hl, hr]
  exact h.elim (fun he => (aux _ he).1) (fun he => (aux _ he).2)

private theorem slot_inj {Q : List Clause} {a b d : Pin} (ha : a.2 ≠ 0)
    (hb : Fits Q a b) (hd : Fits Q a d) (he : slot a b = slot a d) : b = d := by
  simp only [Fits, ite_eq_right ha, he] at hb hd
  by_cases h : slot a d ≠ 0
  · simp only [ite_eq_left h] at hb hd
    exact hb.2.trans hd.2.symm
  simp only [ite_eq_right h] at hb hd
  obtain ⟨_, hb⟩ := hb
  obtain ⟨_, hd⟩ := hd
  by_cases hi : a.2 = 6
  · simp only [ite_eq_left hi] at hb hd
    obtain ⟨s, i⟩ := a
    change i = 6 at hi
    subst i
    exact wire_unique hb hd
  simp only [ite_eq_right hi] at hb hd
  exact hb.trans hd.symm

private theorem stop_inj {Q : List Clause} {b : ℕ → Bool} (hb : ∀ q ∈ Q, Holds b q)
    {s : Site} {a d : Pin} (ha : Link (wires Q) (s, 0) a) (hd : Link (wires Q) (s, 0) d)
    (he : signal Q b a.1 = signal Q b d.1) : a = d := by
  have aux (z : Pin) (hz : Link (wires Q) (s, 0) z) :
      ∃ q, (q, s.2) ∈ Q.zipIdx ∧
        (z = tap q.2.1 (start s.2 q.1) ∨ z = tap q.2.2.2 (start s.2 q.1 + 13)) := by
    rcases hz with h | h <;> obtain ⟨⟨q, j⟩, hj, hm⟩ := List.mem_flatMap.mp h <;>
      simp only [chain, stop, tap, List.mem_cons, Prod.mk.injEq, and_true, OfNat.zero_ne_ofNat,
        and_false, false_and, List.not_mem_nil, or_self, or_false, false_or] at hm <;>
      obtain ⟨rfl, rfl⟩ := hm
    · exact ⟨q, hj, Or.inl rfl⟩
    · exact ⟨q, hj, Or.inr rfl⟩
  obtain ⟨q, hq, h₁⟩ := aux a ha
  obtain ⟨r, hr, h₂⟩ := aux d hd
  have hget : Q[s.2]? = some q := List.mem_zipIdx_iff_getElem?.mp hq
  have hget' : Q[s.2]? = some r := List.mem_zipIdx_iff_getElem?.mp hr
  have hqr := Option.some.inj (hget.symm.trans hget')
  subst r
  obtain ⟨h₀, _, _, _, _, h₃⟩ := signal_spec hb hq
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> first | rfl | simp [tap, h₀, h₃] at he

private theorem complete {Q : List Clause} {b : ℕ → Bool} (hb : ∀ q ∈ Q, Holds b q) :
    ∃ c, Paint (root Q) c := by
  choose f hf using fun s => extend_turn (signal_turn Q b s)
  let c (a z : Pin) := if a.2 = 0 then signal Q b z.1 else f a.1 a.2 (slot a z)
  have hin (s : Site) : ∀ e ∈ links s, c e.1 e.2 = c e.2 e.1 := by
    obtain ⟨_, _, h₃, h₇, _⟩ := hf s
    obtain ⟨h₅, h₄, _⟩ := hf (next s)
    simp [links, c, slot, h₃, h₇, h₅, h₄, prev_next]
  have hsym : ∀ e ∈ root Q, c e.1 e.2 = c e.2 e.1 := by
    simp only [root, List.forall_mem_append, strips, wires, List.forall_mem_flatMap]
    constructor
    · intro v _ t _
      simp only [unitEdges, List.forall_mem_append, List.forall_mem_map]
      refine ⟨⟨?_, hin _⟩, hin _⟩
      have hi := (hf (next (v, t))).2.2.2.2.2.1
      simpa [inside, c, slot] using hi
    · rintro ⟨q, j⟩ hj
      obtain ⟨_, h₁, h₂, h₃, h₄, _⟩ := signal_spec hb hj
      have h₆ (s) := (hf s).2.2.2.2.1
      simp [chain, c, tap, stop, slot, h₆, h₁, h₂, h₃, h₄]
  refine ⟨c, fun a d h => h.elim (fun he => hsym _ he) (fun he => (hsym _ he).symm), ?_⟩
  intro a x y hx hy he
  have h₁ := fits hx
  have h₂ := fits hy
  by_cases h : a.2 = 0
  · obtain ⟨s, i⟩ := a
    change i = 0 at h
    subst i
    exact stop_inj hb h₁ h₂ he
  apply slot_inj h h₁ h₂
  simp only [Fits, ite_eq_right h] at h₁ h₂
  simp only [c, ite_eq_right h] at he
  exact List.inj_on_of_nodup_map ((hf a.1).2.2.2.2.2.2 a.2) h₁.1 h₂.1 he

/-! ### Polynomial time on the canonical encodings -/

section
variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem firstRaw {f : α → β × γ} (hf : PolyRaw f) : PolyRaw (fun x => (f x).1) :=
  hf.comp fst

private theorem secondRaw {f : α → β × γ} (hf : PolyRaw f) : PolyRaw (fun x => (f x).2) :=
  hf.comp snd

private theorem filterRaw {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw (fun q : α × β => p q.1 q.2)) : PolyRaw (fun x => (l x).filter (p x)) := by
  refine (listFlatMap (f := fun x y => if p x y then [y] else []) hl
    (PolyRaw.ite hp (singleton snd) PolyRaw.nil)).congr fun x => ?_
  induction l x with
  | nil => rfl
  | cons y ys ih => cases hy : p x y <;> simp [hy, ih]

private theorem eqPin {f g : α → Pin} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => decide (f x = g x)) := by
  have h₁ := (pair (firstRaw (firstRaw hf)) (firstRaw (firstRaw hg))).comp PolyRaw.natEq
  have h₂ := (pair (secondRaw (firstRaw hf)) (secondRaw (firstRaw hg))).comp PolyRaw.natEq
  have h₃ := (pair (secondRaw hf) (secondRaw hg)).comp PolyRaw.natEq
  refine (PolyRaw.boolOp and (PolyRaw.boolOp and h₁ h₂) h₃).congr fun x => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Prod.ext_iff]

private theorem eqKey {f g : α → Edge} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => decide (key (f x) = key (g x))) := by
  refine (PolyRaw.boolOp or (PolyRaw.boolOp and (eqPin (firstRaw hf) (firstRaw hg))
    (eqPin (secondRaw hf) (secondRaw hg))) (PolyRaw.boolOp and (eqPin (firstRaw hf) (secondRaw hg))
    (eqPin (secondRaw hf) (firstRaw hg)))).congr fun x => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, key, Sym2.eq_iff]

private theorem meetRaw {f g : α → Edge} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => meet (f x) (g x)) :=
  PolyRaw.boolOp or (PolyRaw.boolOp or (PolyRaw.boolOp or (eqPin (firstRaw hf) (firstRaw hg))
    (eqPin (firstRaw hf) (secondRaw hg))) (eqPin (secondRaw hf) (firstRaw hg)))
      (eqPin (secondRaw hf) (secondRaw hg))

end

private theorem cleanRaw : PolyRaw clean := by
  have hp : PolyRaw (fun p : List Edge × Edge => p.1.any fun f => decide (key f = key p.2)) := by
    have hf := filterRaw (p := fun (p : List Edge × Edge) f => decide (key f = key p.2))
      fst (eqKey snd (secondRaw fst))
    refine ((pair (const 0) (hf.comp PolyRaw.length)).comp PolyRaw.natLt).congr fun x => ?_
    apply Bool.eq_iff_iff.mpr
    simp [List.length_pos_iff]
  have hi : PolyRaw (fun p : List Edge × Edge => insertEdge p.1 p.2) :=
    PolyRaw.ite hp fst (cons snd fst)
  have bound (A L : List Edge) : (bitEncode (L.foldl insertEdge A)).length ≤
      (bitEncode A).length + (bitEncode L).length := by
    induction L generalizing A with
    | nil => simp
    | cons e L ih =>
      refine (ih (insertEdge A e)).trans ?_
      unfold insertEdge
      split <;> simp only [PolyRaw.encode_cons, List.length_append] <;> omega
  have h := PolyRaw.foldl hi Polynomial.X (fun A L => by
    rw [Polynomial.eval_X, PolyRaw.encode_pair, List.length_append, length_delimit]
    exact (bound A L).trans (by omega))
  exact (pair PolyRaw.nil PolyRaw.id).comp h

private theorem lineRaw : PolyRaw lineEdges := by
  have prod : PolyRaw (fun L : List Edge => L.zipIdx ×ˢ L.zipIdx) := by
    refine listFlatMap (f := fun (L : List Edge) i => L.zipIdx.map (Prod.mk i)) PolyRaw.zipIdx ?_
    exact listMap (f := fun (p : List Edge × Index) => Prod.mk p.2) (fst.comp PolyRaw.zipIdx)
      (pair (secondRaw fst) snd)
  have hp := filterRaw (p := fun (_ : List Edge) (p : Index × Index) =>
      decide (p.1.2 < p.2.2) && meet p.1.1 p.2.1) prod
    (PolyRaw.boolOp and ((pair (secondRaw snd_fst) (secondRaw snd_snd)).comp PolyRaw.natLt)
      (meetRaw (firstRaw snd_fst) (firstRaw snd_snd)))
  exact listMap (f := fun _ p => (p.1.2, p.2.2)) hp (pair (secondRaw snd_fst) (secondRaw snd_snd))

private theorem outputRaw : PolyRaw output :=
  pair (cleanRaw.comp PolyRaw.length) (cleanRaw.comp lineRaw)

private theorem clausesRaw : PolyRaw clauses := by
  have hp : PolyRaw positive := by
    have hu : PolyRaw (fun u : ℕ => 3 * u) := natMul (const 3) PolyRaw.id
    exact pair (const true) (pair hu (pair (natAdd hu (const 1)) (natAdd hu (const 2))))
  have hn (k : ℕ) : PolyRaw (fun e : ℕ × ℕ => negative e.1 e.2 k) := by
    have hv : PolyRaw (fun e : ℕ × ℕ => 3 * e.2 + k) := natAdd (natMul (const 3) snd) (const k)
    exact pair (const false) (pair (natAdd (natMul (const 3) fst) (const k)) (pair hv hv))
  exact listFlatMap (f := fun (_ : List (ℕ × ℕ)) (e : ℕ × ℕ) =>
    [positive e.1, positive e.2, negative e.1 e.2 0, negative e.1 e.2 1, negative e.1 e.2 2])
    PolyRaw.id (cons (snd_fst.comp hp) (cons (snd_snd.comp hp)
      (cons (snd.comp (hn 0)) (cons (snd.comp (hn 1)) (singleton (snd.comp (hn 2)))))))

private theorem unitRaw : PolyRaw unitEdges := by
  have hn : PolyRaw next := pair fst (snd.comp PolyRaw.succ)
  have hl : PolyRaw links := cons (pair (pair PolyRaw.id (const 3)) (pair hn (const 5)))
    (singleton (pair (pair PolyRaw.id (const 7)) (pair hn (const 4))))
  have hi := listMap (f := fun (s : Site) (e : ℕ × ℕ) => ((next s, e.1), (next s, e.2)))
    (const inside) (pair (pair (fst.comp hn) snd_fst) (pair (fst.comp hn) snd_snd))
  exact (hi.append hl).append (hn.comp hl)

private theorem stripsRaw : PolyRaw strips := by
  have hv : PolyRaw vars := listFlatMap (f := fun (_ : List Clause) (q : Clause) =>
    [q.2.1, q.2.2.1, q.2.2.2]) PolyRaw.id (cons (firstRaw snd_snd)
      (cons (firstRaw (secondRaw snd_snd)) (singleton (secondRaw (secondRaw snd_snd)))))
  have hr : PolyRaw (fun Q : List Clause => List.range (18 * Q.length)) := by
    refine PolyRaw.range (natMul (const 18) PolyRaw.length) (Polynomial.C 18 * Polynomial.X) ?_
    intro Q
    simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] using
      Nat.mul_le_mul_left 18 (PolyRaw.length_le_encode_list Q)
  refine listFlatMap (f := fun (Q : List Clause) v =>
    (List.range (18 * Q.length)).flatMap fun t => unitEdges (v, t)) hv ?_
  exact listFlatMap (f := fun (q : List Clause × ℕ) t => unitEdges (q.2, t)) (fst.comp hr)
    ((pair (secondRaw fst) snd).comp unitRaw)

private theorem chainRaw : PolyRaw (fun p : Clause × ℕ => chain p.1 p.2) := by
  have ht : PolyRaw (fun p : Clause × ℕ => start p.2 p.1.1) :=
    natAdd (natMul (const 18) snd) (PolyRaw.ite (firstRaw fst) (const 2) (const 3))
  have hs : PolyRaw (fun p : Clause × ℕ => stop p.2) := pair (pair (const 0) snd) (const 0)
  have hv : PolyRaw (fun p : Clause × ℕ => p.1.2) := secondRaw fst
  have hp {v t : Clause × ℕ → ℕ} (h : PolyRaw v) (k : PolyRaw t) :
      PolyRaw (fun p => tap (v p) (t p)) := pair (pair h k) (const 6)
  exact cons (pair hs (hp (firstRaw hv) ht))
    (cons (pair (hp (firstRaw hv) (natAdd ht (const 1)))
      (hp (firstRaw (secondRaw hv)) (natAdd ht (const 6))))
    (cons (pair (hp (firstRaw (secondRaw hv)) (natAdd ht (const 7)))
      (hp (secondRaw (secondRaw hv)) (natAdd ht (const 12))))
    (singleton (pair (hp (secondRaw (secondRaw hv)) (natAdd ht (const 13))) hs))))

private def reduce (g : GraphColoring.GraphColoringInstance) := output (root (clauses g.2.1))

private theorem reduceRaw : PolyRaw reduce := by
  have hw : PolyRaw wires := PolyRaw.listFlatMapIdx (f := fun (_ : List Clause) p =>
    chain p.1 p.2) PolyRaw.id (snd.comp chainRaw)
  exact ((snd_fst.comp clausesRaw).comp (stripsRaw.append hw)).comp outputRaw

open GraphColoring (GraphColoringInstance graphColoringDec)
open GraphColoring.Hardness GraphColoring.Transducer

private theorem reduce_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hw : GraphColoring.WellFormed (n, es, 3)) :
    graphColoringDec (bitEncode ((n, es, 3) : GraphColoringInstance)) =
      threeColorabilityLineGraphsDec (bitEncode (reduce (n, es, 3))) := by
  have he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := fun e h =>
    ⟨(hw.2 e h).1, (hw.2 e h).2.1, (hw.2 e h).2.2.1⟩
  obtain ⟨h, iff⟩ := line_correct (root (clauses es)) (loopless _)
  rw [Bool.eq_iff_iff]
  simp only [graphColoringDec, threeColorabilityLineGraphsDec, bitDecode_bitEncode,
    decide_eq_true_eq, reduce, h, hw, true_and, iff]
  change (edgeGraph n es).Colorable 3 ↔ _
  rw [colorable_iff_exists_colProper he, ← clauses_iff]
  exact ⟨fun ⟨_, hb⟩ => complete hb, fun ⟨c, hc⟩ => ⟨readBit c, sound hc⟩⟩

/-- **SAT reduces to 3-COLORABILITY OF LINE GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Holyer (1981); Garey and Johnson (1979), [GT4] (parent
problem); ISGCI, class "line". -/
public theorem satDec_polyManyOneRed_threeColorabilityLineGraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeColorabilityLineGraphsDec := by
  obtain ⟨F, hF, henc⟩ := reduceRaw
  refine ⟨F ∘ convF ∘ reduceCol, (isPolyTime_reduceCol.comp isPolyTime_convF).comp hF, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hw := wellFormed_target (n := n) (es := es) fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hx, convF_encodeE,
    henc, ← graphColoringDec_target hb]
  exact reduce_correct hw

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityLineGraphs
