/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinMaxMulticenterUnitPlanarDegreeThreeDefs
import CSLibExt.Complexity.NPComplete.MinMaxMulticenterMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.PlanarGrid.SmallDrawing
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Tactic.Ring

/-!
# Certifying planarity for unit MIN-MAX MULTICENTER

A certificate is a pair. Its first part is checked by a verifier of the unrestricted problem on the
same instance, together with that verifier's bound on the length of a certificate. Its second part
is a list of points with natural coordinates and certifies planarity: the vertex `v` takes the entry
at position `v`, or `(0, 0)` when there is none.

The check of the points asks that different vertices have different points, that the points of three
different vertices never lie on a line, and that of every two edges without a common end one lies
strictly on one side of the line through the other. It compares sums of products of natural numbers.
By the results in the folder `MathlibExt/Combinatorics/SimpleGraph/PlanarGrid` such points give a
crossing-free drawing, and every planar graph on `n` vertices has such points with coordinates of at
most `6 * (n + 3) ^ 2 + 2` bits. A well-formed instance lists one weight for each vertex, so its
number of vertices is at most the length of its encoding. The neighbors of a vertex are counted by
testing every vertex against the list of edges.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinMaxMulticenterUnitPlanarDegreeThree

open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding
  FrameLoop StreamScan
open MinMaxMulticenter (MinMaxMulticenterInstance Graph MinMaxMulticenterFeasible)
open SimpleGraph.PlanarGrid (General Separate bitBound small_drawing disjoint_iff)

private abbrev Inst := MinMaxMulticenterInstance

/-- A certificate of the unrestricted problem and a list of points with natural coordinates. -/
private abbrev Cert := List Bool × List (ℕ × ℕ)

private def adjacent (i : Inst) (a b : ℕ) : Prop :=
  a ≠ b ∧ ∃ e ∈ i.2.1, (e.1 = a ∧ e.2.1 = b) ∨ (e.1 = b ∧ e.2.1 = a)

private lemma adj_iff (i : Inst) (a b : Fin i.1) :
    (Graph i).Adj a b ↔ adjacent i a b := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, adjacent,
    List.mem_map, Prod.mk.injEq, ne_eq, Fin.val_inj, ← exists_or, ← and_or_left]

/-- The vertices of an instance with one weight per vertex. -/
private def vertices (i : Inst) : List ℕ := List.range i.2.2.1.length

private lemma forall_vertices {i : Inst} (hn : i.2.2.1.length = i.1) (Q : ℕ → Prop) :
    (∀ a ∈ vertices i, Q a) ↔ ∀ a : Fin i.1, Q a := by
  simp [vertices, hn, Fin.forall_iff]

/-! ### The drawing -/

/-- A point with natural coordinates as a point of the real plane. -/
private abbrev pt (p : ℕ × ℕ) : ℝ × ℝ := (p.1, p.2)

/-- Twice the signed area of a triangle. -/
private noncomputable def turn (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The sum of the positive terms of `turn (pt p) (pt q) (pt r)` when it is multiplied out. The
negative terms add up to `area p r q`. -/
private def area (p q r : ℕ × ℕ) : ℕ := p.1 * q.2 + q.1 * r.2 + r.1 * p.2

private lemma turn_eq (p q r : ℕ × ℕ) :
    turn (pt p) (pt q) (pt r) = (area p q r : ℝ) - area p r q := by
  simp only [turn, area, Nat.cast_add, Nat.cast_mul]
  ring

/-- The points `r` and `s` lie strictly on the same side of the line through `p` and `q`. -/
private def Same (p q r s : ℕ × ℕ) : Prop :=
  area p q r * area p s q + area p r q * area p q s <
    area p q r * area p q s + area p r q * area p s q

private lemma same_iff (p q r s : ℕ × ℕ) :
    Same p q r s ↔ 0 < turn (pt p) (pt q) (pt r) * turn (pt p) (pt q) (pt s) := by
  rw [turn_eq, turn_eq, Same, ← Nat.cast_lt (α := ℝ), ← sub_pos]
  push_cast
  ring_nf

/-- The point of the vertex `v` in the list `P`, or `(0, 0)` when `P` is too short. -/
private def point (P : List (ℕ × ℕ)) (v : ℕ) : ℕ × ℕ := P.getD v (0, 0)

/-- For an instance with one weight per vertex: different vertices have different points, the points
of three different vertices never lie on a line, and of every two edges without a common end one
lies strictly on one side of the line through the other. -/
private def Drawn (i : Inst) (P : List (ℕ × ℕ)) : Prop :=
  (∀ a ∈ vertices i, ∀ b ∈ vertices i, a ≠ b → point P a ≠ point P b ∧
    ∀ c ∈ vertices i, a ≠ c → b ≠ c →
      area (point P a) (point P b) (point P c) ≠ area (point P a) (point P c) (point P b)) ∧
  ∀ a ∈ vertices i, ∀ b ∈ vertices i, adjacent i a b →
    ∀ c ∈ vertices i, ∀ d ∈ vertices i, adjacent i c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      Same (point P a) (point P b) (point P c) (point P d) ∨
        Same (point P c) (point P d) (point P a) (point P b)

private lemma drawn_iff {i : Inst} (hn : i.2.2.1.length = i.1) (P : List (ℕ × ℕ)) :
    Drawn i P ↔ General (fun v : Fin i.1 => pt (point P v)) ∧
      Separate (fun v : Fin i.1 => pt (point P v)) (Graph i) := by
  have hpt : Function.Injective pt := fun a b h => by simpa [Prod.ext_iff] using h
  have hne (p q r : ℕ × ℕ) : area p q r ≠ area p r q ↔ turn (pt p) (pt q) (pt r) ≠ 0 := by
    rw [turn_eq, sub_ne_zero, ne_eq, ne_eq, Nat.cast_inj]
  simp only [Drawn, forall_vertices hn, ← adj_iff, ne_eq, Fin.val_inj]
  simp only [← ne_eq, hne]
  have hg : (∀ a b : Fin i.1, a ≠ b → point P a ≠ point P b ∧ ∀ c : Fin i.1, a ≠ c → b ≠ c →
      turn (pt (point P a)) (pt (point P b)) (pt (point P c)) ≠ 0) ↔
        General (fun v : Fin i.1 => pt (point P v)) :=
    ⟨fun h => ⟨fun a b e => by_contra fun hab => (h a b hab).1 (hpt e),
      fun a b c hab => (h a b hab).2 c⟩,
    fun h a b hab => ⟨fun e => h.inj.ne hab (congrArg pt e), fun c => @h.pos a b c hab⟩⟩
  rw [hg]
  refine and_congr_right fun hg => ?_
  have key {a b c d : Fin i.1} (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
      (hbc : b ≠ c) (hbd : b ≠ d) :=
    (disjoint_iff (hg.pos hab hac hbc) (hg.pos hab had hbd) (hg.pos hcd hac.symm had.symm)
      (hg.pos hcd hbc.symm hbd.symm)).trans (or_congr (same_iff ..) (same_iff ..)).symm
  exact ⟨fun h a b c d hab hcd hac had hbc hbd =>
      (key hab.ne hcd.ne hac had hbc hbd).mpr (h a b hab c d hcd hac had hbc hbd),
    fun h a b hab c d hcd hac had hbc hbd =>
      (key hab.ne hcd.ne hac had hbc hbd).mp (h hab hcd hac had hbc hbd)⟩

private lemma Drawn.isPlanar {i : Inst} (hn : i.2.2.1.length = i.1) {P : List (ℕ × ℕ)}
    (h : Drawn i P) : (Graph i).IsPlanar :=
  have ⟨hg, hs⟩ := (drawn_iff hn P).mp h
  .inr ⟨_, hg.inj, fun _ _ h => hg.inj.ne h.ne, hs.clear hg⟩

private lemma exists_drawn {i : Inst} (hn : i.2.2.1.length = i.1) (h : (Graph i).IsPlanar) :
    ∃ P, Drawn i P ∧ (bitEncode P).length ≤ i.1 * (36 * (i.1 + 3) ^ 2 + 15) := by
  obtain ⟨x, y, hb, hg, hc⟩ := small_drawing h
  rw [Fintype.card_fin] at hb
  let P := List.ofFn fun v => (x v, y v)
  have e : (fun v : Fin i.1 => pt (point P v)) = fun v => ((x v : ℝ), (y v : ℝ)) := by
    funext v
    simp [point, P, List.getD_eq_getElem?_getD]
  refine ⟨P, (drawn_iff hn P).mpr (e ▸ ⟨hg, hc.separate hg.inj⟩),
    (PolyRaw.length_encode_list_le P (3 * bitBound i.1 + 1) fun q hq => ?_).trans_eq
      (by rw [List.length_ofFn, bitBound]; ring)⟩
  obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hq
  have := hb v
  simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  omega

/-! ### The check -/

open Classical in
/-- For an instance with one weight per vertex: the weights and lengths are `1`, every vertex has at
most three neighbors, and the points in `P` satisfy `Drawn`. -/
private def Check (i : Inst) (P : List (ℕ × ℕ)) : Prop :=
  (∀ w ∈ i.2.2.1, w = 1) ∧ (∀ e ∈ i.2.1, e.2.2 = 1) ∧
    (∀ v ∈ vertices i, ((vertices i).filter fun u => decide (adjacent i v u)).length ≤ 3) ∧
    Drawn i P

open Classical in
private lemma ncard_neighborSet {i : Inst} (hn : i.2.2.1.length = i.1) (v : Fin i.1) :
    ((Graph i).neighborSet v).ncard =
      ((vertices i).filter fun u => decide (adjacent i v u)).length := by
  rw [vertices, ← List.toFinset_card_of_nodup (List.nodup_range.filter _), ← Set.ncard_coe_finset,
    ← Set.ncard_image_of_injective _ Fin.val_injective]
  congr 1
  ext u
  simp only [Set.mem_image, SimpleGraph.mem_neighborSet, adj_iff, hn, List.coe_toFinset,
    List.mem_filter, List.mem_range, decide_eq_true_eq, Set.mem_ofPred_eq]
  exact ⟨fun ⟨a, h, e⟩ => e ▸ ⟨a.isLt, h⟩, fun ⟨h, k⟩ => ⟨⟨u, h⟩, k, rfl⟩⟩

attribute [local fun_prop] PolyRaw.le

open Classical in
private lemma polyRaw_check : PolyRaw fun z : Inst × List (ℕ × ℕ) => decide (Check z.1 z.2) := by
  have imp (p q : Prop) [Decidable p] [Decidable q] [Decidable (p → q)] :
      decide (p → q) = (!decide p || decide q) := by simp [imp_iff_not_or]
  unfold Check Drawn Same area point adjacent vertices
  simp only [List.decide_forall_mem, List.decide_exists_mem, Bool.decide_and, Bool.decide_or, imp,
    ne_eq]
  fun_prop

/-- **MIN-MAX MULTICENTER belongs to NP with unit weights and lengths on planar graphs of maximum
degree 3.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem minMaxMulticenterUnitPlanarDegreeThree_mem_NP :
    minMaxMulticenterUnitPlanarDegreeThreeDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨p, R, hR, spec⟩ := MinMaxMulticenter.minMaxMulticenter_mem_NP
  have general (i : Inst) : MinMaxMulticenter.WellFormed i ∧ MinMaxMulticenterFeasible i ↔
      ∃ w, w.length ≤ p.eval (bitEncode i).length ∧ R (bitEncode i, w) = true := by
    simp [← spec, MinMaxMulticenter.minMaxMulticenterDec]
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ct := polyCanonical_prod cn (polyCanonical_prod cn cn)
  have dt := polyDecodable_prod dn (polyDecodable_prod dn dn)
  -- The unrestricted verifier runs on the encoding of the instance. By `general`, its answer
  -- implies feasibility only for a certificate within its length bound, so `V` checks this bound.
  let V (z : Inst × Cert) : Bool := R (bitEncode z.1, z.2.1) &&
    decide (z.2.1.length ≤ p.eval (bitEncode z.1).length) && decide (Check z.1 z.2.2)
  have hV : PolyRaw V := by
    have hr : PolyRaw fun z : Inst × Cert => R (bitEncode z.1, z.2.1) :=
      ⟨fun x => [R (firstFrame x, unframeBits (firstFrame (afterFrame x)))],
        polyBit ((polyPair polyFirstFrame ((polyAfterFrame.comp polyFirstFrame).comp
          (polyBlocks _ _ _))).comp hR), fun z => by
            simp [PolyRaw.encode_prod, PolyRaw.encode_bool, unframeBits_encode]⟩
    have hn : PolyRaw fun z : Inst × Cert => (bitEncode z.1).length :=
      PolyRaw.fst.comp PolyRaw.encLen
    have hc : PolyRaw fun z : Inst × Cert => decide (Check z.1 z.2.2) :=
      (PolyRaw.fst.pair (PolyRaw.snd.comp PolyRaw.snd)).comp polyRaw_check
    exact (hr.and_comp (.le (by fun_prop) (.polyEval p hn))).and_comp hc
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MinMaxMulticenterFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list ct)
      (polyCanonical_prod (polyCanonical_list cn) ct)))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dt)
      (polyDecodable_prod (polyDecodable_list dn) dt)))
    (polyCanonical_prod (polyCanonical_list polyCanonical_bool)
      (polyCanonical_list (polyCanonical_prod cn cn)))
    (polyDecodable_prod (polyDecodable_list polyDecodable_bool)
      (polyDecodable_list (polyDecodable_prod dn dn)))
    (fun x => ?_) hV (fun i z h => ?_)
    (6 * p + 1 + .X * (36 * (.X + 3) ^ 2 + 15)) fun i ⟨hi, hf⟩ => ?_
  · unfold minMaxMulticenterUnitPlanarDegreeThreeDec
    cases bitDecode (α := Inst) x <;> simp
  · simp only [V, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h, hl⟩, h₁, h₂, hd, hP⟩ := h
    obtain ⟨hi, hf⟩ := (general i).mpr ⟨_, hl, h⟩
    refine ⟨⟨hi, h₁, h₂, hP.isPlanar hi.2.1, fun v => ?_⟩, hf⟩
    rw [ncard_neighborSet hi.2.1]
    exact (forall_vertices hi.2.1 _).mp hd v
  · obtain ⟨hi, h₁, h₂, hG, hd⟩ := hi
    obtain ⟨w, hl, h⟩ := (general i).mp ⟨hi, hf⟩
    obtain ⟨P, hP, hlen⟩ := exists_drawn hi.2.1 hG
    refine ⟨(w, P), ?_, ?_⟩
    · have : Check i P := ⟨h₁, h₂, (forall_vertices hi.2.1 _).mpr fun v =>
        (ncard_neighborSet hi.2.1 v).symm.trans_le (hd v), hP⟩
      simp [V, h, hl, this]
    · have hw := PolyRaw.length_encode_list_le w 1 fun _ _ => le_rfl
      have hn : i.1 ≤ (bitEncode i).length := by
        have := PolyRaw.length_le_encode_list i.2.2.1
        rw [hi.2.1] at this
        simp only [PolyRaw.length_encode_prod]
        omega
      have hB : i.1 * (36 * (i.1 + 3) ^ 2 + 15) ≤
          (bitEncode i).length * (36 * ((bitEncode i).length + 3) ^ 2 + 15) := by gcongr
      rw [PolyRaw.length_encode_prod]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
      omega

end MetaMathlibExt.Complexity.NPComplete.MinMaxMulticenterUnitPlanarDegreeThree
