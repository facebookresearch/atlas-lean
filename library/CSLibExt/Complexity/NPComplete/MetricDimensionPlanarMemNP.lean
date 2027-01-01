/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MetricDimensionDefs
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
import CSLibExt.Complexity.NPComplete.Internal.GraphFrames
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import MathlibExt.Combinatorics.SimpleGraph.PlanarGrid.SmallDrawing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# METRIC DIMENSION on planar graphs belongs to NP

The decision problem asks for a resolving set of size at most `K` in a connected planar
simple graph on `n` vertices, with `0 < K ≤ n`. Malformed inputs are rejected.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MetricDimensionPlanar

public section

/-- Well-formedness of an instance: the instance is a well-formed METRIC DIMENSION instance (a
simple edge list whose graph is connected, and `0 < K ≤ |V|`), and its graph is planar. -/
def WellFormed (i : MetricDimension.MetricDimensionInstance) : Prop :=
  MetricDimension.WellFormed i ∧ (MetricDimension.Graph i).IsPlanar

open Classical in
/-- METRIC DIMENSION on planar graphs as a decision problem over bitstrings. -/
noncomputable def metricDimensionPlanarDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MetricDimension.MetricDimensionInstance) x with
  | some i => decide (WellFormed i ∧ MetricDimension.MetricDimensionFeasible i)
  | none => false

end

open MetricDimension (Graph MetricDimensionInstance MetricDimensionFeasible)
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open SimpleGraph.PlanarGrid
open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung renaming ori' → turn

-- The certificate consists of coordinates in vertex order, a table of distances and a list
-- of landmarks. Vertex loops use the coordinate list's length, not the binary input count.
private abbrev Pixel := ℕ × ℕ
private abbrev Cert := List Pixel × List (List ℕ) × List ℕ
private abbrev Input := MetricDimensionInstance × Cert

private def requires (p q : Bool) : Bool := if p then q else true

private def linked (i : MetricDimensionInstance) (u v : ℕ) : Bool :=
  !decide (u = v) && (decide ((u, v) ∈ i.2.1) || decide ((v, u) ∈ i.2.1))

private def xy (c : Cert) (v : ℕ) : Pixel := c.1.getD v (0, 0)

private def entry (c : Cert) (s v : ℕ) : ℕ := (c.2.1.getD s []).getD v 0

-- The difference of the two cyclic sums is the signed double area.
private def cyclic (a b c : Pixel) : ℕ := a.1 * b.2 + b.1 * c.2 + c.1 * a.2

private def turnBit (a b c : Pixel) : Bool := decide (cyclic a c b < cyclic a b c)

private def uncut (a b c d : Pixel) : Bool :=
  decide (turnBit a b c = turnBit a b d) || decide (turnBit c d a = turnBit c d b)

private def positions (c : Cert) : Bool :=
  let vs := List.range c.1.length
  vs.all fun a => vs.all fun b => requires (!decide (a = b))
    (!decide (xy c a = xy c b) && vs.all fun d =>
      requires (!decide (a = d) && !decide (b = d))
        (!decide (cyclic (xy c a) (xy c b) (xy c d) = cyclic (xy c a) (xy c d) (xy c b))))

private def crossingsFree (q : Input) : Bool :=
  let vs := List.range q.2.1.length
  vs.all fun a => vs.all fun b => vs.all fun c => vs.all fun d =>
    requires (linked q.1 a b && linked q.1 c d && !decide (a = c) && !decide (a = d) &&
      !decide (b = c) && !decide (b = d))
      (uncut (xy q.2 a) (xy q.2 b) (xy q.2 c) (xy q.2 d))

private def metricTest (q : Input) : Bool :=
  let vs := List.range q.2.1.length
  vs.all fun s => decide (entry q.2 s s = 0) && vs.all fun v =>
    requires (!decide (v = s))
      (vs.any fun u => linked q.1 v u && decide (entry q.2 s u < entry q.2 s v)) &&
    vs.all fun u => requires (linked q.1 v u) (decide (entry q.2 s v < entry q.2 s u + 2))

private def distinguishes (q : Input) : Bool :=
  let vs := List.range q.2.1.length
  decide (q.2.2.2.length < q.1.2.2 + 1) &&
    vs.all fun u => vs.all fun v => requires (!decide (u = v))
      (vs.any fun w => decide (w ∈ q.2.2.2) && !decide (entry q.2 u w = entry q.2 w v))

private def shape (q : Input) : Bool :=
  decide (q.2.1.length = q.1.1) && decide (0 < q.1.2.2) && !decide (q.1.1 < q.1.2.2) &&
    decide (q.1.2.1.dedup = q.1.2.1) && q.1.2.1.all fun e =>
      decide (e.1 < q.1.1) && decide (e.2 < q.1.1) && !decide (e.1 = e.2) &&
        !decide ((e.2, e.1) ∈ q.1.2.1)

private def verify (q : Input) : Bool :=
  shape q && positions q.2 && crossingsFree q && metricTest q && distinguishes q

private theorem verify_polyRaw : PolyRaw verify := by
  have h₁ : PolyRaw shape := by unfold shape; fun_prop
  have h₂ : PolyRaw positions := by unfold positions requires xy cyclic; fun_prop
  have h₃ : PolyRaw crossingsFree := by
    unfold crossingsFree requires linked uncut turnBit cyclic xy
    fun_prop
  have h₄ : PolyRaw metricTest := by unfold metricTest requires linked entry; fun_prop
  have h₅ : PolyRaw distinguishes := by unfold distinguishes requires entry; fun_prop
  exact PolyRaw.and_comp (PolyRaw.and_comp (PolyRaw.and_comp
    (PolyRaw.and_comp h₁ (PolyRaw.snd.comp h₂)) h₃) h₄) h₅

private theorem requires_iff (p q : Bool) : requires p q = true ↔ (p = true → q = true) := by
  cases p <;> simp [requires]

private theorem every {n : ℕ} (p : ℕ → Bool) :
    (List.range n).all p = true ↔ ∀ v : Fin n, p v.val = true := by
  simp only [List.all_eq_true, List.mem_range, Fin.forall_iff]

private theorem someVertex {n : ℕ} (p : ℕ → Bool) :
    (List.range n).any p = true ↔ ∃ v : Fin n, p v.val = true := by
  simp [List.any_eq_true, Fin.exists_iff]

private theorem linked_iff (i : MetricDimensionInstance) (u v : Fin i.1) :
    linked i u.val v.val = true ↔ (Graph i).Adj u v := by
  simp [linked, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, Fin.val_inj]

/-! ### Certifying the drawing -/

private def plane (p : Pixel) : Point := (p.1, p.2)

private theorem turn_value (a b c : Pixel) :
    turn (plane a) (plane b) (plane c) = (cyclic a b c : ℝ) - cyclic a c b := by
  simp [turn, plane, cyclic]
  ring

private theorem positions_iff {i : MetricDimensionInstance} {c : Cert} (hlen : c.1.length = i.1) :
    positions c = true ↔ General (fun v : Fin i.1 => plane (xy c v.val)) := by
  have diff (a b : Pixel) : a ≠ b ↔ plane a ≠ plane b := by
    simp [plane, Ne, Prod.ext_iff]
  have nonzero (a b d : Pixel) : cyclic a b d ≠ cyclic a d b ↔
      turn (plane a) (plane b) (plane d) ≠ 0 := by
    rw [turn_value, sub_ne_zero, Ne, Ne, Nat.cast_inj]
  simp only [positions, hlen, every, requires_iff, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Fin.val_inj, and_imp]
  constructor
  · intro h
    exact ⟨fun a b e => by_contra fun ab => (diff _ _).mp (h a b ab).1 e,
      fun a b d ab ad bd => (nonzero _ _ _).mp ((h a b ab).2 d ad bd)⟩
  · intro h a b ab
    exact ⟨(diff _ _).mpr (h.inj.ne ab), fun d ad bd =>
      (nonzero _ _ _).mpr (h.pos ab ad bd)⟩

private theorem uncut_iff (a b c d : Pixel)
    (ac : turn (plane a) (plane b) (plane c) ≠ 0)
    (ad : turn (plane a) (plane b) (plane d) ≠ 0)
    (ca : turn (plane c) (plane d) (plane a) ≠ 0)
    (cb : turn (plane c) (plane d) (plane b) ≠ 0) :
    uncut a b c d = true ↔ ∀ ⦃z⦄, z ∈ SimpleGraph.Segment (plane a) (plane b) →
      z ∉ SimpleGraph.Segment (plane c) (plane d) := by
  have sign (x y z : Pixel) : turnBit x y z = true ↔ 0 < turn (plane x) (plane y) (plane z) := by
    rw [turnBit, decide_eq_true_eq, turn_value, sub_pos, Nat.cast_lt]
  have same {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : (0 < x ↔ 0 < y) ↔ 0 < x * y := by
    rw [mul_pos_iff]
    rcases lt_or_gt_of_ne hx with h | h <;> rcases lt_or_gt_of_ne hy with k | k <;>
      simp [h, k, h.asymm, k.asymm]
  rw [disjoint_iff ac ad ca cb, uncut, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    Bool.eq_iff_iff, sign, sign, Bool.eq_iff_iff, sign, sign, same ac ad, same ca cb]

private theorem crossingsFree_iff {i : MetricDimensionInstance} {c : Cert}
    (hlen : c.1.length = i.1) (hg : General (fun v : Fin i.1 => plane (xy c v.val))) :
    crossingsFree (i, c) = true ↔ Separate (fun v : Fin i.1 => plane (xy c v.val)) (Graph i) := by
  simp only [crossingsFree, hlen, every, requires_iff, Bool.and_eq_true, linked_iff,
    Bool.not_eq_true', decide_eq_false_iff_not, Fin.val_inj, and_imp]
  constructor
  · intro h a b d e ab de ad ae bd be
    exact (uncut_iff _ _ _ _ (hg.pos ab.ne ad bd) (hg.pos ab.ne ae be)
      (hg.pos de.ne ad.symm ae.symm) (hg.pos de.ne bd.symm be.symm)).mp
      (h a b d e ab de ad ae bd be)
  · intro h a b d e ab de ad ae bd be
    exact (uncut_iff _ _ _ _ (hg.pos ab.ne ad bd) (hg.pos ab.ne ae be)
      (hg.pos de.ne (Ne.symm ad) (Ne.symm ae)) (hg.pos de.ne (Ne.symm bd) (Ne.symm be))).mpr
      (h ab de ad ae bd be)

/-! ### Certifying connectivity and all distances -/

-- Descending labels give a walk to the source of length at most the label. The edge
-- inequalities give the opposite bound along any shortest walk.
private theorem metricTest_iff {i : MetricDimensionInstance} {c : Cert} (hlen : c.1.length = i.1)
    (hn : 0 < i.1) : metricTest (i, c) = true ↔ (Graph i).Connected ∧
      ∀ s v : Fin i.1, entry c s.val v.val = (Graph i).dist s v := by
  simp only [metricTest, hlen, every, someVertex, requires_iff, Bool.and_eq_true, linked_iff,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Fin.val_inj]
  constructor
  · intro h
    have upper (s v : Fin i.1) : ∃ p : (Graph i).Walk v s, p.length ≤ entry c s.val v.val := by
      induction v using (measure fun v : Fin i.1 => entry c s.val v.val).wf.induction with
      | h v ih =>
        by_cases e : v = s
        · subst v
          exact ⟨.nil, Nat.zero_le _⟩
        obtain ⟨u, hu, he⟩ := ((h s).2 v).1 e
        obtain ⟨p, hp⟩ := ih u he
        exact ⟨.cons hu p, Nat.succ_le_of_lt (hp.trans_lt he)⟩
    have conn : (Graph i).Connected := by
      have : Nonempty (Fin i.1) := ⟨⟨0, hn⟩⟩
      exact ⟨fun u v => (upper v u).elim fun p _ => ⟨p⟩⟩
    refine ⟨conn, fun s v => le_antisymm ?_ ?_⟩
    · obtain ⟨p, hp⟩ := conn.exists_walk_length_eq_dist v s
      rw [SimpleGraph.dist_comm, ← hp]
      clear hp
      induction p with
      | @nil t => exact (h t).1.le
      | @cons v u t hv p ih =>
        have he := ((h t).2 v).2 u hv
        rw [SimpleGraph.Walk.length_cons]
        omega
    · obtain ⟨p, hp⟩ := upper s v
      rw [SimpleGraph.dist_comm]
      exact (SimpleGraph.dist_le p).trans hp
  · rintro ⟨hc, he⟩ s
    refine ⟨(he s s).trans SimpleGraph.dist_self, fun v => ⟨fun hv => ?_, fun u hu => ?_⟩⟩
    · obtain ⟨u, hu, hstep⟩ := SimpleGraph.exists_parent hc hv
      exact ⟨u, hu, by rw [he, he, ← hstep]; omega⟩
    · rw [he, he]
      have htri := hc.dist_triangle (u := s) (v := u) (w := v)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hu.symm] at htri
      omega

private theorem distinguishes_iff {i : MetricDimensionInstance} {c : Cert}
    (hlen : c.1.length = i.1) (he : ∀ s v : Fin i.1, entry c s.val v.val = (Graph i).dist s v) :
    distinguishes (i, c) = true ↔ c.2.2.length ≤ i.2.2 ∧
      ∀ u v : Fin i.1, u ≠ v → ∃ w : Fin i.1, w.val ∈ c.2.2 ∧
        (Graph i).dist u w ≠ (Graph i).dist w v := by
  simp only [distinguishes, hlen, every, someVertex, requires_iff, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Fin.val_inj, he,
    Nat.lt_succ_iff]

private theorem shape_iff (i : MetricDimensionInstance) (c : Cert) :
    shape (i, c) = true ↔ c.1.length = i.1 ∧ 0 < i.2.2 ∧ i.2.2 ≤ i.1 ∧
      (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) := by
  simp only [shape, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.dedup_eq_self, List.all_eq_true, and_assoc]

private theorem sound (i : MetricDimensionInstance) (c : Cert) (h : verify (i, c) = true) :
    WellFormed i ∧ MetricDimensionFeasible i := by
  simp only [verify, Bool.and_eq_true, shape_iff] at h
  obtain ⟨⟨⟨⟨⟨hlen, hk, hkn, hedges⟩, hp⟩, hx⟩, hd⟩, hr⟩ := h
  have hg := (positions_iff hlen).mp hp
  have hs := (crossingsFree_iff hlen hg).mp hx
  obtain ⟨hc, he⟩ := (metricTest_iff hlen (hk.trans_le hkn)).mp hd
  obtain ⟨hb, hres⟩ := (distinguishes_iff hlen he).mp hr
  let S := Finset.univ.filter fun v : Fin i.1 => v.val ∈ c.2.2
  refine ⟨⟨⟨hedges, hc, hk, hkn⟩, Or.inr ⟨_, hg.inj, fun _ _ e => hg.inj.ne e.ne,
    hs.clear hg⟩⟩, S, ?_, fun u v huv => ?_⟩
  · exact le_trans (Finset.card_le_card_of_injOn Fin.val (fun v hv => List.mem_toFinset.mpr
      (Finset.mem_filter.mp hv).2) (fun _ _ _ _ h => Fin.ext h))
      ((List.toFinset_card_le c.2.2).trans hb)
  · obtain ⟨w, hw, hne⟩ := hres u v huv
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩, hne⟩

/-! ### Short certificates -/

open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_list_le)

private theorem complete (i : MetricDimensionInstance)
    (h : WellFormed i ∧ MetricDimensionFeasible i) :
    ∃ c : Cert, verify (i, c) = true ∧
      (bitEncode c).length ≤ 100 * ((bitEncode i).length + 4) ^ 3 := by
  obtain ⟨⟨⟨hedges, hc, hk, hkn⟩, hp⟩, S, hS, hr⟩ := h
  obtain ⟨x, y, hb, hg, hj⟩ := small_drawing hp
  rw [Fintype.card_fin] at hb
  let ps := List.ofFn fun v : Fin i.1 => (x v, y v)
  let ds := List.ofFn fun s : Fin i.1 => List.ofFn fun v : Fin i.1 => (Graph i).dist s v
  let ws := S.toList.map Fin.val
  let c : Cert := (ps, ds, ws)
  have hlen : c.1.length = i.1 := by simp [c, ps]
  have hwl : ws.length ≤ i.2.2 := by simpa [ws] using hS
  refine ⟨c, ?_, ?_⟩
  · have he (s v : Fin i.1) : entry c s.val v.val = (Graph i).dist s v := by
      simp [entry, c, ds, List.getD]
    have hxy : (fun v : Fin i.1 => plane (xy c v.val)) =
        (fun v : Fin i.1 => ((x v : ℝ), (y v : ℝ))) := by
      funext v
      simp [plane, xy, c, ps, List.getD]
    have hgen : General (fun v : Fin i.1 => plane (xy c v.val)) := hxy.symm ▸ hg
    simp only [verify, Bool.and_eq_true]
    refine ⟨⟨⟨⟨(shape_iff i c).mpr ⟨hlen, hk, hkn, hedges⟩, (positions_iff hlen).mpr hgen⟩,
      (crossingsFree_iff hlen hgen).mpr ?_⟩, (metricTest_iff hlen (hk.trans_le hkn)).mpr
        ⟨hc, he⟩⟩, (distinguishes_iff hlen he).mpr ⟨hwl, ?_⟩⟩
    · rw [hxy]
      exact hj.separate hg.inj
    · intro u v huv
      obtain ⟨w, hw, hd⟩ := hr u v huv
      exact ⟨w, List.mem_map.mpr ⟨w, Finset.mem_toList.mpr hw, rfl⟩, hd⟩
  · have hps : (bitEncode ps).length ≤ i.1 * (2 * (3 * bitBound i.1 + 1) + 1) := by
      have hsize (p : Pixel) (h : p ∈ ps) : (bitEncode p).length ≤ 3 * bitBound i.1 + 1 := by
        obtain ⟨v, rfl⟩ := List.mem_ofFn.mp h
        rw [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode,
          BinaryNatEncoding.length_bitEncode]
        have := hb v
        dsimp only
        omega
      simpa only [ps, List.length_ofFn] using length_bitEncode_list_le hsize
    have hds : (bitEncode ds).length ≤ i.1 * (2 * (i.1 * (2 * i.1 + 1)) + 1) := by
      have hrow (r : List ℕ) (h : r ∈ ds) : (bitEncode r).length ≤ i.1 * (2 * i.1 + 1) := by
        obtain ⟨s, rfl⟩ := List.mem_ofFn.mp h
        refine bounded_nat_list_encode_length_le _ _ (by simp) fun d hd => ?_
        obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hd
        obtain ⟨p, hpath, hdist⟩ := hc.exists_path_of_dist s v
        simpa [hdist, Nat.card_eq_fintype_card] using hpath.length_lt_natCard
      simpa only [ds, List.length_ofFn] using length_bitEncode_list_le hrow
    have hws := bounded_nat_list_encode_length_le ws i.1 (hwl.trans hkn) fun w hw => by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
      exact v.isLt
    have hn := Internal.GraphFrames.vertices_le_of_connected hc
    have hE : i.2.1.length ≤ (bitEncode i).length := decoded_middle_list_length_le
      (bitDecode_bitEncode i)
    calc
      (bitEncode c).length ≤ 100 * (i.1 + 3) ^ 3 := by
        simp only [c, length_bitEncode_prod]
        unfold bitBound at hps
        nlinarith only [hps, hds, hws, Nat.zero_le i.1, Nat.zero_le (i.1 ^ 2),
          Nat.zero_le (i.1 ^ 3)]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

open FrameLoop (polyDecodable_nat polyDecodable_list polyDecodable_prod)

/-- **METRIC DIMENSION on planar graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem metricDimensionPlanar_mem_NP :
    metricDimensionPlanarDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have dn := polyDecodable_nat
  have hp := polyCanonical_list (polyCanonical_prod hn hn)
  have dp := polyDecodable_list (polyDecodable_prod dn dn)
  have hl := polyCanonical_list hn
  have dl := polyDecodable_list dn
  refine mem_NP_of_polyRaw (polyCanonical_prod hn (polyCanonical_prod hp hn))
    (polyDecodable_prod dn (polyDecodable_prod dp dn))
    (polyCanonical_prod hp (polyCanonical_prod (polyCanonical_list hl) hl))
    (polyDecodable_prod dp (polyDecodable_prod (polyDecodable_list dl) dl))
    (P := fun i => WellFormed i ∧ MetricDimensionFeasible i) (fun x => ?_) verify_polyRaw sound
    (100 * (Polynomial.X + 4) ^ 3) (fun i h => ?_)
  · cases hd : bitDecode (α := MetricDimensionInstance) x <;> simp [metricDimensionPlanarDec, hd]
  · simpa using complete i h

end MetaMathlibExt.Complexity.NPComplete.MetricDimensionPlanar
