/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Constructions.TriangleChamberDisk
public import MathlibExt.Topology.Constructions.TriangleSortedGeometry
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # The surface obtained by pairwise affine gluing of triangle sides -/

public noncomputable section
open Set Function Topology Convexity
universe u
namespace TriangleSurface

structure AffinePairing (T : Type u) where
  partner : T × Fin 3 → T × Fin 3
  invol : Involutive partner
  distinct (d) : partner d ≠ d
  endpoints : T × Fin 3 → Equiv.Perm (Fin 2)
  reverse (d) : endpoints (partner d) = (endpoints d).symm

namespace AffinePairing
variable {T : Type u} (P : AffinePairing T)
local notation "Δ" => StdSimplex ℝ (Fin 3)
local notation "Perm" => Equiv.Perm (Fin 3)
local notation "Labels" => T × Perm
local notation "Tiles" => Σ _ : T, Δ
local notation "Chips" => Σ _ : Labels, Δ

-- Extend an endpoint matching by sending the omitted corner to the omitted corner. Only
-- the restriction to the side (zero weight on that corner) is used in the quotient.
def extendSide (d : T × Fin 3) : Perm :=
  ((finSuccEquiv' d.2).trans (P.endpoints d).optionCongr).trans (finSuccEquiv' (P.partner d).2).symm

lemma extend_omitted (d : T × Fin 3) : P.extendSide d d.2 = (P.partner d).2 := by simp [extendSide]
lemma extend_endpoint (d : T × Fin 3) (i : Fin 2) : P.extendSide d (d.2.succAbove i) =
    (P.partner d).2.succAbove (P.endpoints d i) := by simp [extendSide]

private lemma extend_back (d : T × Fin 3) (i : Fin 3) :
    P.extendSide (P.partner d) (P.extendSide d i) = i := by
  cases i using Fin.succAboveCases d.2
  · rw [extend_omitted, extend_omitted, P.invol d]
  · rename_i i
    rw [extend_endpoint, extend_endpoint, P.invol d, P.reverse d, Equiv.symm_apply_apply]

inductive Seam : Tiles → Tiles → Prop
  | side (d : T × Fin 3) (w : Δ) (hz : w.weights d.2 = 0) :
    Seam ⟨d.1, w⟩ ⟨(P.partner d).1, w.map (P.extendSide d)⟩

abbrev Space := Quot P.Seam

def point (t : T) : C(Δ, P.Space) :=
  ⟨fun w ↦ Quot.mk _ ⟨t, w⟩, continuous_quot_mk.comp continuous_sigmaMk⟩

lemma side_glued (d : T × Fin 3) (w : Δ) (hz : w.weights d.2 = 0) :
    P.point d.1 w = P.point (P.partner d).1 (w.map (P.extendSide d)) := Quot.sound (.side d w hz)

lemma paired_parameter (d : T × Fin 3) (w : StdSimplex ℝ (Fin 2)) :
    P.point d.1 (w.map d.2.succAbove) = P.point (P.partner d).1
      ((w.map (P.endpoints d)).map (P.partner d).2.succAbove) := by
  have hz : (w.map d.2.succAbove).weights d.2 = 0 := by
    rw [StdSimplex.weights_map]; apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨j, h⟩; exact Fin.succAbove_ne _ _ h
  rw [P.side_glued d _ hz, StdSimplex.map_map, StdSimplex.map_map]
  apply congrArg (P.point _); apply congrArg (fun f ↦ w.map f)
  exact funext (P.extend_endpoint d)

private def cross (k : Fin 3) (v : Labels) : Labels :=
  if k = 0 then (v.1, (Equiv.swap 0 1).trans v.2)
  else if k = 1 then (v.1, (Equiv.swap 1 2).trans v.2)
  else let d := (v.1, v.2 2); ((P.partner d).1, v.2.trans (P.extendSide d))

private lemma cross2 (t : T) (p : Perm) : P.cross 2 (t, p) =
    ((P.partner (t, p 2)).1, p.trans (P.extendSide (t, p 2))) := rfl

private lemma cross_back (k : Fin 3) : Involutive (P.cross k) := by
  rintro ⟨t, p⟩; fin_cases k
  · refine Prod.ext rfl ?_; apply Equiv.ext; intro i
    change p (Equiv.swap 0 1 (Equiv.swap 0 1 i)) = p i; simp
  · refine Prod.ext rfl ?_; apply Equiv.ext; intro i
    change p (Equiv.swap 1 2 (Equiv.swap 1 2 i)) = p i; simp
  · change P.cross 2 (P.cross 2 (t, p)) = (t, p)
    rw [cross2, cross2]; let d := (t, p 2)
    have e : ((P.partner d).1, (p.trans (P.extendSide d)) 2) = P.partner d :=
      Prod.ext rfl (P.extend_omitted d)
    change ((P.partner ((P.partner d).1, (p.trans (P.extendSide d)) 2)).1, _) = _
    rw [e, P.invol]; refine Prod.ext rfl ?_; apply Equiv.ext; intro i; exact P.extend_back d (p i)

private lemma cross_free (k : Fin 3) (x : Labels) : P.cross k x ≠ x := by
  obtain ⟨t, p⟩ := x; intro h; fin_cases k
  · have e := congrArg (fun x : Labels ↦ x.2 0) h
    exact (by decide : (1 : Fin 3) ≠ 0) (p.injective e)
  · have e := congrArg (fun x : Labels ↦ x.2 1) h
    exact (by decide : (2 : Fin 3) ≠ 1) (p.injective e)
  · let d := (t, p 2); apply P.distinct d; refine Prod.ext ?_ ?_
    · exact congrArg (fun v : Labels ↦ v.1) h
    · exact (P.extend_omitted d).symm.trans (congrArg (fun x : Labels ↦ x.2 2) h)

def chambers : Chambers Labels where
  across i := (P.cross_back i).toPerm _
  back := P.cross_back
  other := P.cross_free

lemma chamber_sides (t : T) (p : Perm) :
    P.chambers.across 0 (t, p) = (t, (Equiv.swap 0 1).trans p) ∧
    P.chambers.across 1 (t, p) = (t, (Equiv.swap 1 2).trans p) ∧
    P.chambers.across 2 (t, p) =
      ((P.partner (t, p 2)).1, p.trans (P.extendSide (t, p 2))) := ⟨rfl, rfl, rfl⟩

private lemma inner_wall (p : Perm) (w : Δ) (b : Bool) (hz : w.weights (if b then 1 else 0) = 0) :
    SortedTriangle.raw ((if b then Equiv.swap 1 2 else Equiv.swap 0 1).trans p) w =
      SortedTriangle.raw p w := by
  let s : Perm := if b then Equiv.swap 1 2 else Equiv.swap 0 1
  apply StdSimplex.ext; apply Finsupp.ext; intro i
  obtain ⟨j, rfl⟩ := (s.trans p).surjective i
  rw [SortedTriangle.raw_apply]; change _ = (SortedTriangle.raw p w).weights (p (s j))
  rw [SortedTriangle.raw_apply]; cases b <;> fin_cases j <;> simp_all [s, Equiv.swap_apply_def]

private def flatten : C(P.chambers.Space, P.Space) := by
  let f (x : Chips) := P.point x.1.1 (SortedTriangle.raw x.1.2 x.2)
  have ok {x y : Chips} (h : P.chambers.Join x y) : f x = f y := by
    cases h with | seam c w i hz =>
      obtain ⟨t, p⟩ := c; fin_cases i
      · exact congrArg (P.point t) (inner_wall p w false hz).symm
      · exact congrArg (P.point t) (inner_wall p w true hz).symm
      · change P.point t (SortedTriangle.raw p w) =
          P.point (P.partner (t, p 2)).1 (SortedTriangle.raw (p.trans (P.extendSide (t, p 2))) w)
        rw [SortedTriangle.reindex]; apply P.side_glued (t, p 2)
        change w.weights 2 = 0 at hz
        rw [SortedTriangle.raw_apply]; simpa using hz
  exact ⟨Quot.lift f (fun _ _ ↦ ok), continuous_quot_lift _ (continuous_sigma fun k ↦
    (P.point k.1).continuous.comp (SortedTriangle.raw_continuous k.2))⟩

private def encode (t : T) (w : Δ) : P.chambers.Space :=
  let p := (SortedTriangle.covering w).choose
  P.chambers.point (t, p) (SortedTriangle.covering w).choose_spec.choose

private lemma wall_path (t : T) (v : Δ) {p q : Perm}
    (path : Relation.EqvGen (fun p q : Perm ↦ ∃ b : Bool, v.weights (if b then 1 else 0) = 0 ∧
      q = (if b then Equiv.swap 1 2 else Equiv.swap 0 1).trans p) p q) :
    P.chambers.Walk (fun i ↦ v.weights i = 0) (t, p) (t, q) := by
  induction path with
  | rel a b e =>
    obtain ⟨k, hz, rfl⟩ := e
    exact Relation.EqvGen.rel _ _ ⟨if k then 1 else 0, hz, by cases k <;> rfl⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih jh => exact Relation.EqvGen.trans _ _ _ ih jh

private lemma encode_raw (t : T) (p : Perm) (w : Δ) :
    P.encode t (SortedTriangle.raw p w) = P.chambers.point (t, p) w := by
  let W := SortedTriangle.raw p w; let q := (SortedTriangle.covering W).choose
  let v := (SortedTriangle.covering W).choose_spec.choose
  have hv : SortedTriangle.raw q v = W := (SortedTriangle.covering W).choose_spec.choose_spec
  obtain ⟨eq, path⟩ := SortedTriangle.fiber hv; change P.chambers.point (t, q) v = _
  apply (P.chambers.point_eq ..).mpr; refine ⟨eq, ?_⟩
  exact P.wall_path t v path

private lemma continuous_encode (t : T) : Continuous (P.encode t) := by
  let f (x : Σ _ : Perm, Δ) := SortedTriangle.raw x.1 x.2
  have onto : Surjective f := by
    intro w; obtain ⟨p, u, hu⟩ := SortedTriangle.covering w; exact ⟨⟨p, u⟩, hu⟩
  let _ : T2Space Δ := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 3)).t2Space
  have quo : IsQuotientMap f :=
    .of_surjective_continuous onto (continuous_sigma fun p ↦ SortedTriangle.raw_continuous p)
  apply quo.continuous_iff.mpr; apply continuous_sigma; intro p
  change Continuous (fun w ↦ P.encode t (SortedTriangle.raw p w))
  simpa only [encode_raw] using (P.chambers.point (t, p)).continuous

private def pack : C(P.Space, P.chambers.Space) := by
  let f (x : Tiles) := P.encode x.1 x.2
  have ok {x y : Tiles} (h : P.Seam x y) : f x = f y := by
    cases h with | side d w hz =>
      obtain ⟨p, u, hu, hi, zu⟩ := SortedTriangle.covered_side w d.2 hz
      change P.encode d.1 w = P.encode (P.partner d).1 (w.map (P.extendSide d))
      rw [←hu,←SortedTriangle.reindex, encode_raw, encode_raw]
      have hc : P.chambers.across 2 (d.1, p) = ((P.partner d).1, p.trans (P.extendSide d)) := by
        change P.cross 2 (d.1, p) = _; rw [cross2, hi]
      simpa only [hc] using P.chambers.paired (d.1, p) u 2 zu
  exact ⟨Quot.lift f (fun _ _ ↦ ok), continuous_quot_lift _ (continuous_sigma P.continuous_encode)⟩

/-- **The six-chamber presentation realizes the original affine triangle gluing.**

Cut each triangle $t$ into the six chambers $(t, p)$ indexed by the permutations $p$ of its
vertices. Across an internal wall interchange the adjacent ranks; across an external side
apply its prescribed endpoint matching. Then `chamberHomeo` is the homeomorphism from this
chamber quotient onto the original quotient of the whole triangles that sends the point
with weights $w$ in the chamber $(t, p)$ to the point of triangle $t$ with weights
$w_0 + w_1/2 + w_2/3$, $w_1/2 + w_2/3$ and $w_2/3$ at its vertices $p(0)$, $p(1)$, $p(2)$:
it puts each chamber back in its place in its triangle.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 10(a), printed p. 131. -/
def chamberHomeo : P.chambers.Space ≃ₜ P.Space where
  toFun := P.flatten
  invFun := P.pack
  left_inv x := by
    obtain ⟨⟨t, p⟩, w, rfl⟩ := P.chambers.reps x
    exact P.encode_raw t p w
  right_inv x := by
    induction x using Quot.inductionOn with | _ x =>
      obtain ⟨t, w⟩ := x; obtain ⟨p, u, rfl⟩ := SortedTriangle.covering w
      change P.flatten (P.encode t (SortedTriangle.raw p u)) = P.point t _
      rw [encode_raw]; rfl
  continuous_toFun := P.flatten.continuous
  continuous_invFun := P.pack.continuous

lemma chamber_triangle (t : T) (p : Perm) (w : Δ) :
    P.chamberHomeo (P.chambers.point (t, p) w) = P.point t (SortedTriangle.raw p w) := by
  unfold chamberHomeo flatten; rfl

lemma marked_sector (p : Perm) {root : Labels} (q : (P.chambers.ends p).Tour root)
    (i : Fin q.length) (b : Bool) (r t : unitInterval) :
    ∃ z : Metric.closedBall (0 : ℂ) 1,
      z.val = (r.val : ℂ) * ((AddCircle.homeomorphCircle
        (by exact_mod_cast q.pos.ne' : (q.length : ℝ) ≠ 0) (Angle.coord i b t) : Circle) : ℂ) ∧
      P.chamberHomeo (P.chambers.discMap p q z) = P.point (P.chambers.row p q i b).1
        (SortedTriangle.raw (P.chambers.row p q i b).2 (capWeights p r t)) := by
  obtain ⟨z, hz, he⟩ := P.chambers.disk_sector p q i b r t
  refine ⟨z, hz, ?_⟩; rw [he]; exact P.chamber_triangle _ _ _

-- The complex plane used for polar coordinates is the ordinary real coordinate plane.
lemma local_plane [Finite T] (x : P.Space) :
    ∃ e : OpenPartialHomeomorph P.Space (ℝ × ℝ), x ∈ e.source := by
  obtain ⟨e, hx⟩ := P.chambers.chart_cover (P.chamberHomeo.symm x)
  let f := P.chamberHomeo.symm.transOpenPartialHomeomorph e
  let g := Complex.equivRealProdCLM.toHomeomorph
  refine ⟨f.trans g.toOpenPartialHomeomorph, ?_⟩
  exact ⟨hx, Set.mem_univ _⟩

instance surfaceHausdorff [Finite T] : T2Space P.Space :=
  P.chamberHomeo.symm.isEmbedding.t2Space

instance surfaceSecondCountable [Finite T] : SecondCountableTopology P.Space :=
  P.chamberHomeo.symm.isEmbedding.secondCountableTopology

instance surfaceCompact [Finite T] : CompactSpace P.Space := inferInstanceAs (CompactSpace (Quot _))

@[instance_reducible]
def surfaceAtlas [Finite T] : ChartedSpace (ℝ × ℝ) P.Space where
  atlas := Set.range (fun x ↦ (P.local_plane x).choose)
  chartAt x := (P.local_plane x).choose
  mem_chart_source x := (P.local_plane x).choose_spec
  chart_mem_atlas x := ⟨x, rfl⟩

/-- **The quotient of finitely many triangles by paired sides is a topological surface.**

Pair all side occurrences in a finite family of closed real triangles by affine
bijections between distinct occurrences. The topological quotient is compact, Hausdorff
and second countable, with a charted-space structure modeled on the real plane. Different
sides of the same triangle may be partners; connectedness and orientability are not required.

Source: Posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 10(a), printed p. 131, for the local-plane conclusion. The compactness and
separation and countability readouts are derived here. -/
lemma is_surface [Finite T] : CompactSpace P.Space ∧ T2Space P.Space ∧
    SecondCountableTopology P.Space ∧ Nonempty (ChartedSpace (ℝ × ℝ) P.Space) :=
  ⟨inferInstance, inferInstance, inferInstance, ⟨P.surfaceAtlas⟩⟩

end AffinePairing
end TriangleSurface
