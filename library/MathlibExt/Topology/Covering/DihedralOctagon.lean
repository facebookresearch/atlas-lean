/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.DihedralPresentations
public import MathlibExt.Topology.Covering.CyclicWedge
public import MathlibExt.Topology.Covering.SquareGridCommutator
public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.VanKampenSurjectivity
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.Homeomorph.Quotient
public import MathlibExt.Topology.Covering.Lemmas
public import MathlibExt.Topology.Covering.NumberOfSheets
public import Mathlib.Tactic

/-! # The dihedral eight-sheeted cover of the figure eight

The base is the union of the two circle axes. Corners of the covering graph are labelled by
symmetries of a square. The forward petal steps multiply by the two generating reflections
on the right. With the corners in cyclic order, each adjacent pair is connected by two
separate intervals. One projects forwards and the other backwards when parametrized in the
same clockwise direction.

Constructing this covering from its normal subgroup is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 12, printed p. 80.
-/
public section
noncomputable section
open Set Function Topology DihedralGroup
namespace OctagonCover
local notation "T" => UnitAddCircle
local notation "B" => Set.Elem (CyclicWedgeCover.base (0:T))
local notation "I" => unitInterval
local notation "D" => DihedralGroup 4

abbrev origin : B := GridComb.hub

abbrev axis : Bool → C(T, B) := GridComb.axis

private lemma axis_zero (k : Bool) : axis k 0 = origin := by cases k <;> rfl

private def turn : Path (0 : T) 0 :=
  (AddCircle.zsmulLoop 1 0 1).cast (by simp) (by simp)

private lemma turn_at (t : I) : turn t = (t.val : T) := by
  change (((1 : ℤ) • (t.val * 1 : ℝ) + 0 : ℝ) : T) = (t.val : T); simp

abbrev petal (k : Bool) : Path origin origin := GridComb.petal k

lemma petal_at (k : Bool) (t : I) : petal k t = axis k (t.val : T) :=
  GridComb.petal_at k t

private def raw (p : Bool × I) :=
  petal p.1 p.2

private lemma qraw : IsQuotientMap raw := by
  have c : Continuous raw :=
    continuous_prod_of_discrete_left.mpr fun k ↦ (petal k).continuous
  apply c.isClosedMap.isQuotientMap c; rintro ⟨⟨x, y⟩, xy⟩
  have rep (v : T) : ∃ t : I, (t.val : T) = v := by
    let a := AddCircle.equivIco 1 0 v
    exact ⟨⟨a.val, a.property.1, by simpa using a.property.2.le⟩, AddCircle.coe_equivIco⟩
  rcases xy with h | h
  · change x = 0 at h; subst x; obtain ⟨t, e⟩ := rep y
    exact ⟨(true, t), (petal_at ..).trans (Subtype.ext (Prod.ext rfl e))⟩
  · change y = 0 at h; subst y; obtain ⟨t, e⟩ := rep x
    exact ⟨(false, t), (petal_at ..).trans (Subtype.ext (Prod.ext e rfl))⟩

private lemma interior_inj (p q : Bool × I) (eq : raw p = raw q) (hn : raw p ≠ origin) :
    p = q := by
  obtain ⟨k, t⟩ := p; obtain ⟨l, u⟩ := q
  have one_ne (j : Bool) (v : I) (h : raw (j, v) ≠ origin) : v ≠ 1 := fun e ↦
    h (e ▸ (petal j).target)
  have inj (e : (t.val : T) = (u.val : T)) : t = u := by
    apply Subtype.ext
    apply
      (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 1) (a := 0) (x := t.val) (y := u.val) _
            _).mp
        e
    · exact
        ⟨t.2.1, by simpa using lt_of_le_of_ne t.2.2 (fun e ↦ one_ne k t hn (Subtype.ext e))⟩
    · exact
        ⟨u.2.1, by
          simpa using lt_of_le_of_ne u.2.2 (fun e ↦ one_ne l u (eq ▸ hn) (Subtype.ext e))⟩
  change petal k t = petal l u at eq; rw [petal_at, petal_at] at eq
  cases k <;> cases l
  · exact Prod.ext rfl (inj (congrArg (fun x : B ↦ x.val.1) eq))
  · have he : (t.val : T) = 0 := congrArg (fun x : B ↦ x.val.1) eq
    exact (hn ((petal_at false t).trans (Subtype.ext (Prod.ext he rfl)))).elim
  · have he : (t.val : T) = 0 := congrArg (fun x : B ↦ x.val.2) eq
    exact (hn ((petal_at true t).trans (Subtype.ext (Prod.ext rfl he)))).elim
  · exact Prod.ext rfl (inj (congrArg (fun x : B ↦ x.val.2) eq))

private lemma at_vertex (k : Bool) (t : I) : petal k t = origin ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro e; by_cases h : t = 1
    · exact Or.inr h
    left; apply Subtype.ext
    apply
      (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 1) (a := 0) (x := t.val) (y := (0 : ℝ))
          ⟨t.2.1, by simpa using lt_of_le_of_ne t.2.2 (fun z ↦ h (Subtype.ext z))⟩
          (by norm_num)).mp
    rw [petal_at] at e; cases k
    · exact congrArg (fun x : B ↦ x.val.1) e
    · exact congrArg (fun x : B ↦ x.val.2) e
  · rintro (rfl | rfl)
    · exact (petal k).source
    · exact (petal k).target

abbrev mirror (k : Bool) : D :=
  if k then sr 1 else sr 0

private lemma mirror_sq (k : Bool) : mirror k * mirror k = 1 := by cases k <;> simp [mirror]

private lemma mirror_inv (k : Bool) : (mirror k)⁻¹ = mirror k :=
  inv_eq_of_mul_eq_one_left (mirror_sq k)

private def half : I :=
  ⟨1 / 2, by norm_num, by norm_num⟩

-- The vertex chart cuts both petals at their midpoints. The other chart deletes the
-- common vertex. On each incoming half-petal their labels differ by its reflection.
private def zone (d : Bool) : Set B :=
  if d then {origin}ᶜ else (range (fun j ↦ petal j half))ᶜ

private lemma open_zone (d : Bool) : IsOpen (zone d) := by
  cases d
  · exact (finite_range _).isClosed.isOpen_compl
  · exact isClosed_singleton.isOpen_compl

private lemma zone_zero : origin ∈ zone false := by
  rintro ⟨j, e⟩
  rcases (at_vertex j _).mp e with h | h <;> have w := congrArg Subtype.val h <;>
    norm_num [half] at w

private lemma zone_raw_left (k : Bool) (t : I) (hn : t ≠ half) : petal k t ∈ zone false := by
  rintro ⟨l, e⟩
  have ne : raw (l, half) ≠ origin := fun h ↦
    zone_zero (show origin ∈ range (fun j ↦ petal j half) from ⟨l, h⟩)
  exact hn (congrArg (fun p : Bool × I ↦ p.2) (interior_inj (l, half) (k, t) e ne)).symm

private lemma zone_raw_right (k : Bool) (t : I) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    petal k t ∈ zone true := fun e ↦ ((at_vertex k t).mp e).elim h0 h1

private def crossing (p : Bool × I) : D :=
  if p.2.val < 1 / 2 then 1 else mirror p.1

private def twist (x : B) : D :=
  crossing (qraw.surjective x).choose

private lemma twist_at (p : Bool × I) (h : raw p ≠ origin) : twist (raw p) = crossing p :=
  congrArg crossing
    (interior_inj _ p (qraw.surjective _).choose_spec
      (fun e ↦ h ((qraw.surjective _).choose_spec.symm.trans e)))

local instance topD : TopologicalSpace D :=
  ⊥

private local instance discD : DiscreteTopology D :=
  ⟨rfl⟩

private lemma twist_cont : ContinuousOn twist (zone false ∩ zone true) := by
  let V := zone false ∩ zone true
  have Q :=
    qraw.restrictPreimage_isOpen ((open_zone false).inter (open_zone true) : IsOpen V)
  apply continuousOn_iff_continuous_domRestrict.mpr; apply Q.continuous_iff.mpr
  have ht : Continuous (fun p : raw ⁻¹' V ↦ p.val.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have ci : Continuous (fun p : raw ⁻¹' V ↦ mirror p.val.1) :=
    (continuous_of_discreteTopology : Continuous mirror).comp
      (continuous_fst.comp continuous_subtype_val)
  apply
    Continuous.congr (f := fun p : raw ⁻¹' V ↦ crossing p.val) ?_
      (fun p ↦ (twist_at _ p.property.2).symm)
  apply continuous_iff_continuousAt.mpr; intro p
  have ne : p.val.2.val ≠ 1 / 2 := by
    intro e; have eq : p.val.2 = half := Subtype.ext e
    exact p.property.1 ⟨p.val.1, congrArg (petal p.val.1) eq.symm⟩
  rcases lt_or_gt_of_ne ne with h | h
  · apply (continuousAt_const (y := (1 : D))).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt ht (continuous_const (y := (1 / 2 : ℝ)))).mem_nhds h] with q
      hq
    exact ite_eq_left hq
  · apply ci.continuousAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt (continuous_const (y := (1 / 2 : ℝ))) ht).mem_nhds h] with q
      hq
    exact ite_eq_right (not_lt.mpr hq.le)

private def change (i j : Bool) (x : B) (g : D) :=
  if i = j then g else g * twist x

private lemma twist_sq (x : B) : twist x * twist x = 1 := by
  unfold twist crossing; split_ifs
  · exact one_mul _
  · exact mirror_sq _

def core : FiberBundleCore Bool B D where
  baseSet := zone
  isOpen_baseSet := open_zone
  indexAt x := decide (x ≠ origin)
  mem_baseSet_at x := by
    by_cases e : x = origin
    · subst x; simpa using zone_zero
    · simp [e, zone]
  coordChange := change
  coordChange_self := by simp [change]
  coordChange_comp := by
    intro i j k x _ g
    cases i <;> cases j <;> cases k <;> simp [change, mul_assoc, twist_sq]
  continuousOn_coordChange := by
    have c :
      ContinuousOn (fun p : B × D ↦ p.2 * twist p.1) ((zone false ∩ zone true) ×ˢ univ) :=
      continuous_snd.continuousOn.mul
        (twist_cont.comp continuous_fst.continuousOn (fun _ h ↦ h.1))
    intro i j; cases i <;> cases j
    · exact continuous_snd.continuousOn
    · exact c
    · change
        ContinuousOn (fun p : B × D ↦ p.2 * twist p.1) ((zone true ∩ zone false) ×ˢ univ)
      rw [inter_comm (zone true)]; exact c
    · exact continuous_snd.continuousOn

local notation "Space" => FiberBundleCore.TotalSpace core
def project (x : Space) :=
  core.proj x

lemma covering : IsCoveringMap project :=
  FiberBundle.isCoveringMap (F := D) (E := core.Fiber)

private def chart (d : Bool) (x : Space) :=
  core.localTriv d x

private def plant (d : Bool) (p : B × D) : Space :=
  (core.localTriv d).toOpenPartialHomeomorph.symm p

private lemma coordinates (i j : Bool) (p : B × D) (hi : p.1 ∈ zone i) (hj : p.1 ∈ zone j) :
    chart j (plant i p) = (p.1, change i j p.1 p.2) :=
  Prod.ext rfl (core.coordChange_comp i _ j p.1 ⟨⟨hi, core.mem_baseSet_at _⟩, hj⟩ _)

private lemma plant_chart (d : Bool) (x : Space) (h : project x ∈ zone d) :
    plant d (chart d x) = x :=
  (core.localTriv d).toOpenPartialHomeomorph.left_inv h

private lemma samePlant (d e : Bool) (x : B) (hd : x ∈ zone d) (he : x ∈ zone e) (g : D) :
    plant d (x, g) = plant e (x, change d e x g) := by
  rw [← coordinates d e (x, g) hd he]
  exact (plant_chart e (plant d (x, g)) he).symm

private lemma plant_cont (d : Bool) : ContinuousOn (plant d) (zone d ×ˢ univ) :=
  (core.localTriv d).toOpenPartialHomeomorph.symm.continuousOn

def vertex (g : D) : Space :=
  plant false (origin, g)

def edgePoint (g : D) (k : Bool) (t : I) : Space :=
  if t = 0 then vertex g
  else if t = 1 then vertex (g * mirror k) else plant true (petal k t, g)

private lemma edge_start (g : D) (k : Bool) (t : I) (h : t.val < 1 / 2) :
    edgePoint g k t = plant false (petal k t, g) := by
  by_cases z : t = 0
  · subst t; simp [edgePoint, vertex, (petal k).source]
  have o : t ≠ 1 := fun e ↦ by subst t; norm_num at h
  rw [edgePoint, ite_eq_right z, ite_eq_right o]; have v := zone_raw_right k t z o
  have l := zone_raw_left k t (fun e ↦ h.ne (congrArg Subtype.val e))
  exact
    (samePlant true false _ v l g).trans
      (by
        simp [change,
          show twist (petal k t) = 1 from (twist_at (k, t) v).trans (ite_eq_left h)])

private lemma edge_end (g : D) (k : Bool) (t : I) (h : 1 / 2 < t.val) :
    edgePoint g k t = plant false (petal k t, g * mirror k) := by
  have z : t ≠ 0 := fun e ↦ by subst t; norm_num at h
  by_cases o : t = 1
  · subst t; simp [edgePoint, vertex, (petal k).target]
  rw [edgePoint, ite_eq_right z, ite_eq_right o]; have v := zone_raw_right k t z o
  have l := zone_raw_left k t (fun e ↦ h.ne' (congrArg Subtype.val e))
  exact
    (samePlant true false _ v l g).trans
      (by
        simp [change,
          show twist (petal k t) = mirror k from
              (twist_at (k, t) v).trans (ite_eq_right h.not_gt)])

private lemma edge_cont (g : D) (k : Bool) : Continuous (edgePoint g k) := by
  apply continuous_iff_continuousAt.mpr; intro t
  by_cases o : t = 0 ∨ t = 1
  · rcases o with rfl | rfl
    · have m : petal k 0 ∈ zone false := by rw [(petal k).source]; exact zone_zero
      have c : ContinuousAt (fun u : I ↦ plant false (petal k u, g)) 0 :=
        ((plant_cont false).continuousAt (x := (petal k 0, g))
              (prod_mem_nhds ((open_zone false).mem_nhds m) Filter.univ_mem)).comp
          (x := 0) ((petal k).continuous.prodMk continuous_const).continuousAt
      apply c.congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_subtype_val
              (continuous_const (y := (1 / 2 : ℝ)))).mem_nhds
          (show ((0 : I) : ℝ) < 1 / 2 by norm_num)] with
        u hu
      exact edge_start g k u hu
    · have m : petal k 1 ∈ zone false := by rw [(petal k).target]; exact zone_zero
      have c : ContinuousAt (fun u : I ↦ plant false (petal k u, g * mirror k)) 1 :=
        ((plant_cont false).continuousAt (x := (petal k 1, g * mirror k))
              (prod_mem_nhds ((open_zone false).mem_nhds m) Filter.univ_mem)).comp
          (x := 1) ((petal k).continuous.prodMk continuous_const).continuousAt
      apply c.congr_of_eventuallyEq
      filter_upwards [(isOpen_lt (continuous_const (y := (1 / 2 : ℝ)))
              continuous_subtype_val).mem_nhds
          (show 1 / 2 < ((1 : I) : ℝ) by norm_num)] with
        u hu
      exact edge_end g k u hu
  · have z : t ≠ 0 := fun e ↦ o (.inl e); have one : t ≠ 1 := fun e ↦ o (.inr e)
    have m := zone_raw_right k t z one
    have c : ContinuousAt (fun u : I ↦ plant true (petal k u, g)) t :=
      ((plant_cont true).continuousAt (x := (petal k t, g))
            (prod_mem_nhds ((open_zone true).mem_nhds m) Filter.univ_mem)).comp
        (x := t) ((petal k).continuous.prodMk continuous_const).continuousAt
    apply c.congr_of_eventuallyEq
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
        (show t ∈ ({0}ᶜ : Set I) from z),
      isClosed_singleton.isOpen_compl.mem_nhds (show t ∈ ({1}ᶜ : Set I) from one)] with u
      h0 h1
    simp [edgePoint, show u ≠ 0 from h0, show u ≠ 1 from h1]

def edge (g : D) (k : Bool) : Path (vertex g) (vertex (g * mirror k)) :=
  ⟨⟨edgePoint g k, edge_cont g k⟩, by simp [edgePoint], by simp [edgePoint]⟩

lemma project_edge (g : D) (k : Bool) (t : I) : project (edge g k t) = petal k t := by
  change project (edgePoint g k t) = _; unfold edgePoint; split_ifs with e h
  · subst t; exact (petal k).source.symm
  · subst t; exact (petal k).target.symm
  · rfl

/-! ## The doubled octagon -/
private lemma chart_vertex (g : D) : (chart false (vertex g)).2 = g :=
  congrArg Prod.snd (coordinates false false (origin, g) zone_zero zone_zero)

lemma vertex_injective : Injective vertex := fun g h e ↦
  (chart_vertex g).symm.trans
    ((congrArg (fun x ↦ (chart false x).2) e).trans (chart_vertex h))

lemma project_vertex (g : D) : project (vertex g) = origin := by rfl

def labels (x : B) : D ≃ project ⁻¹' {x} :=
  ((core.localTrivAt x).preimageSingletonHomeomorph
      (core.mem_localTrivAt_baseSet x)).symm.toEquiv

lemma labelled_origin (g : D) : (labels origin g).val = vertex g := by
  change plant (decide (origin ≠ origin)) (origin, g) = _
  simp [vertex]

/-- **Every point of the figure eight has eight preimages in the dihedral cover.**

Take the cover of the two oriented circles joined at their basepoint in which the two forward
steps act on the symmetries of a square by right multiplication by the reflections $s$ and
$sr$, with $r$ a quarter turn. Its fibre has exactly eight points at every base point,
including at the common vertex.

Source: The covering construction is posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.3,
Exercise 12, printed p. 80. The explicit marked description is derived here. -/
lemma sheets (x : B) : Nat.card (project ⁻¹' {x}) = 8 := by
  rw [← Nat.card_congr (labels x), Nat.card_eq_fintype_card, DihedralGroup.card]

private lemma represented (x : Space) : ∃ g k t, edgePoint g k t = x := by
  by_cases h : project x = origin
  · let g := (chart false x).2; refine ⟨g, false, 0, ?_⟩; rw [edgePoint, ite_eq_left rfl]
    change plant false (origin, g) = x; rw [← h]; exact plant_chart false x (h ▸ zone_zero)
  obtain ⟨⟨k, t⟩, eq⟩ := qraw.surjective (project x)
  have hn : petal k t ≠ origin := fun e ↦ h (eq.symm.trans e)
  have ends := mt (at_vertex k t).mpr hn
  refine ⟨(chart true x).2, k, t, ?_⟩
  rw [edgePoint, ite_eq_right (fun e ↦ ends (.inl e)), ite_eq_right (fun e ↦ ends (.inr e)),
    ← show project x = petal k t from eq.symm]
  exact plant_chart true _ h

private def endpoint (g : D) (k : Bool) (t : I) :=
  if t = 1 then g * mirror k else g

lemma edge_eq (g h : D) (k l : Bool) (t u : I) :
    edgePoint g k t = edgePoint h l u ↔
      (g = h ∧ k = l ∧ t = u) ∨
        ((t = 0 ∨ t = 1) ∧
          (u = 0 ∨ u = 1) ∧
            (if t = 1 then g * mirror k else g) = (if u = 1 then h * mirror l else h)) := by
  have atEnd (g : D) (k : Bool) (t : I) (e : t = 0 ∨ t = 1) :
    edgePoint g k t = vertex (endpoint g k t) := by
    rcases e with rfl | rfl <;> simp [endpoint, edgePoint]
  constructor
  · intro e
    have ep : petal k t = petal l u :=
      (project_edge g k t).symm.trans ((congrArg project e).trans (project_edge h l u))
    by_cases ht : petal k t = origin
    · right; have t0 := (at_vertex k t).mp ht; have u0 := (at_vertex l u).mp (ep ▸ ht)
      exact
        ⟨t0, u0, vertex_injective ((atEnd g k t t0).symm.trans (e.trans (atEnd h l u u0)))⟩
    · left; have eq := interior_inj (k, t) (l, u) ep ht
      have eq1 : k = l := congrArg Prod.fst eq; have eq2 : t = u := congrArg Prod.snd eq
      subst l; subst u; refine ⟨?_, rfl, rfl⟩
      have n := mt (at_vertex k t).mpr ht
      rw [edgePoint, ite_eq_right (fun e ↦ n (.inl e)), ite_eq_right (fun e ↦ n (.inr e)),
        edgePoint, ite_eq_right (fun e ↦ n (.inl e)),
        ite_eq_right (fun e ↦ n (.inr e))] at e
      have read (v : D) : (chart true (plant true (petal k t, v))).2 = v :=
        congrArg Prod.snd (coordinates true true (petal k t, v) ht ht)
      exact (read g).symm.trans ((congrArg (fun x ↦ (chart true x).2) e).trans (read h))
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨t0, u0, eq⟩)
    · rfl
    · exact (atEnd g k t t0).trans ((congrArg vertex eq).trans (atEnd h l u u0).symm)

theorem interval_quotient :
    IsQuotientMap (fun p : (D × Bool) × I ↦ edgePoint p.1.1 p.1.2 p.2) := by
  let _ : T2Space Space := covering.t2Space
  have c : Continuous (fun p : (D × Bool) × I ↦ edgePoint p.1.1 p.1.2 p.2) :=
    continuous_prod_of_discrete_left.mpr fun v ↦ edge_cont v.1 v.2
  apply c.isClosedMap.isQuotientMap c; intro x; obtain ⟨g, k, t, e⟩ := represented x
  exact
    ⟨((g, k), t), e⟩
      -- Even vertices are rotations, odd vertices the alternating reflections.

-- Even vertices are rotations, odd vertices the alternating reflections.
abbrev oct : Fin 8 → D :=
  ![r 0, sr 0, r 1, sr 3, r 2, sr 2, r 3, sr 1]

private lemma oct_onto : Surjective oct := by decide

lemma oct_bijective : Bijective oct :=
  ⟨by decide, oct_onto⟩

lemma clockwise (i : Fin 8) : oct i * mirror (decide (i.val % 2 = 1)) = oct (i + 1) :=
  (by decide : ∀ i : Fin 8, oct i * mirror (decide (i.val % 2 = 1)) = oct (i + 1)) i

lemma anticlockwise (i : Fin 8) : oct i * mirror (!decide (i.val % 2 = 1)) = oct (i - 1) :=
  (by decide : ∀ i : Fin 8, oct i * mirror (!decide (i.val % 2 = 1)) = oct (i - 1)) i

lemma step_twice (g : D) (k : Bool) : g * mirror k * mirror k = g := by
  rw [mul_assoc, mirror_sq, mul_one]

private lemma reach (i : Fin 8) : Joined (vertex 1) (vertex (oct i)) := by
  induction i using Fin.induction with
  | zero => exact Joined.refl _
  | succ i ih =>
    exact
      ih.trans
        ⟨(edge (oct i.castSucc) (decide (i.val % 2 = 1))).cast rfl
            (congrArg vertex
              ((congrArg oct (show i.succ = i.castSucc + 1 from Fin.ext (by simp))).trans
                (clockwise i.castSucc).symm))⟩

instance pathConnected : PathConnectedSpace Space := by
  have base (x : Space) : Joined (vertex 1) x := by
    obtain ⟨g, k, t, rfl⟩ := represented x; obtain ⟨i, rfl⟩ := oct_onto g
    let P := edge (oct i) k
    exact (reach i).trans ⟨(P.subpath 0 t).cast P.source.symm rfl⟩
  exact ⟨⟨vertex 1⟩, fun x y ↦ (base x).symm.trans (base y)⟩

abbrev generator (k : Bool) : FundamentalGroup B origin := GridComb.positive k

def word :=
  FreeGroup.lift generator

def evaluate : FreeGroup Bool →* D :=
  (reflectionEquiv 4).toMonoidHom.comp (PresentedGroup.mk (reflectionRelators 4))

lemma evaluate_of (k : Bool) : evaluate (FreeGroup.of k) = mirror k := by
  cases k
  · exact (presentations 4).2.2.1
  · exact (presentations 4).2.2.2.1

-- Fundamental-group multiplication traverses the right factor first. Inverting the
-- group element turns right multiplication into a homomorphism to permutations.
private def rightAction : D →* Equiv.Perm D where
  toFun g := Equiv.mulRight g⁻¹
  map_one' := by ext v; change v * (1 : D)⁻¹ = v; simp
  map_mul' := by
    intro g h; ext v; change v * (g * h)⁻¹ = (v * h⁻¹) * g⁻¹
    rw [mul_inv_rev, mul_assoc]

private def action :=
  (labels origin).symm.permCongrHom.toMonoidHom.comp (covering.monodromyPerm origin)

lemma transport (g : D) (k : Bool) :
    covering.monodromy (.mk (petal k)) (labels origin g) = labels origin (g * mirror k) := by
  apply Subtype.ext; rw [labelled_origin]
  exact
    (covering.monodromy_eq_apply_one (γ := petal k) (e := labels origin g) (Γ :=
          (edge g k).toContinuousMap) (funext (project_edge g k))
          ((edge g k).source.trans (labelled_origin g).symm)).trans
      (edge g k).target

private lemma action_word : action.comp word = rightAction.comp evaluate := by
  apply FreeGroup.ext_hom; intro k; apply Equiv.ext; intro g
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply,
    show word (FreeGroup.of k) = generator k from FreeGroup.lift_apply_of, evaluate_of]
  change
    (labels origin).symm (covering.monodromy (.mk (petal k)) (labels origin g)) =
      g * (mirror k)⁻¹
  rw [transport, Equiv.symm_apply_apply, mirror_inv]

/-- **The endpoint of a rose word is given by inverse dihedral evaluation.**

Label a sheet of the doubled-octagon cover by a square symmetry $g$. Let $w$ be a word in the
two positive petals and their inverses, using the convention that a product of loop classes
traverses its right factor first. If $d(w)$ substitutes the reflections $s,sr$ into that word
in group multiplication order, the lift of the loop class from $g$ ends on the sheet
$g\,d(w)^{-1}$.

Source: Derived here for the covering construction posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 12, printed p. 80. -/
lemma word_endpoint (w : FreeGroup Bool) (g : D) :
    covering.monodromy (word w).asHom (labels origin g) =
      labels origin (g * (evaluate w)⁻¹) := by
  apply (labels origin).symm.injective; rw [Equiv.symm_apply_apply]
  exact congrArg (fun h : FreeGroup Bool →* Equiv.Perm D ↦ h w g) action_word

lemma word_closed (w : FreeGroup Bool) (g : D) :
    covering.monodromy (word w).asHom (labels origin g) = labels origin g ↔
      w ∈ Subgroup.normalClosure (reflectionRelators 4) := by
  rw [word_endpoint, (labels origin).injective.eq_iff]
  have e : g * (evaluate w)⁻¹ = g ↔ evaluate w = 1 := by simp
  rw [e]; change reflectionEquiv 4 (PresentedGroup.mk _ w) = 1 ↔ _
  rw [← (reflectionEquiv 4).map_one, (reflectionEquiv 4).injective.eq_iff,
    PresentedGroup.mk_eq_one_iff]

/-! ## Generation by the two geometric petal loops -/
private def coord : Bool → C(B, T)
  | false => ⟨fun p ↦ p.val.1, continuous_fst.comp continuous_subtype_val⟩
  | true => ⟨fun p ↦ p.val.2, continuous_snd.comp continuous_subtype_val⟩

private lemma coord_origin (k : Bool) : coord k origin = 0 := by cases k <;> rfl

private lemma on_axes (k : Bool) (x : B) : coord k x = 0 ∨ coord (!k) x = 0 := by
  cases k
  · exact x.property
  · exact x.property.symm

private def pack (k : Bool) (a b : T) (h : a = 0 ∨ b = 0) : B :=
  if k then ⟨(b, a), h.symm⟩ else ⟨(a, b), h⟩

private lemma pack_coords (k : Bool) (x : B) : pack k _ _ (on_axes k x) = x := by
  cases k <;> rfl

private lemma pack_axis (k : Bool) (a : T) : pack k a 0 (Or.inr rfl) = axis k a := by
  cases k <;> rfl

private lemma cont_pack {Y : Type*} [TopologicalSpace Y] (k : Bool) {a b : Y → T}
    (ca : Continuous a) (cb : Continuous b) (h : ∀ x, a x = 0 ∨ b x = 0) :
    Continuous (fun x ↦ pack k _ _ (h x)) := by
  cases k
  · exact (ca.prodMk cb).subtype_mk _
  · exact (cb.prodMk ca).subtype_mk _

private def cut : T :=
  ((-(1 / 2) : ℝ) : T)

private def angle (x : T) : ℝ :=
  (AddCircle.equivIco 1 (-(1 / 2)) x).val

private lemma angle_coe (x : T) : (angle x : T) = x :=
  AddCircle.coe_equivIco

private lemma angle_zero : angle 0 = 0 := by
  change (AddCircle.equivIco 1 (-(1 / 2)) ((0 : ℝ) : T)).val = 0
  exact AddCircle.equivIco_coe_of_mem (by constructor <;> norm_num)

private lemma cut_ne : (0 : T) ≠ cut := by
  intro h
  have e :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 1) (a := -(1 / 2 : ℝ)) (x := 0) (y :=
          -(1 / 2)) (by constructor <;> norm_num) (by constructor <;> norm_num)).mp
      h
  norm_num at e

private def radial (x : T) (u : I) : T :=
  ((u.val * angle x : ℝ) : T)

private lemma radial_zero (t : I) : radial 0 t = 0 := by simp [radial, angle_zero]

private lemma radial_avoids (x : T) (h : x ≠ cut) (u : I) : radial x u ≠ cut := by
  have he : angle x ≠ -(1 / 2) := fun e ↦
    h ((angle_coe x).symm.trans (congrArg (fun r : ℝ ↦ (r : T)) e))
  have v : angle x ∈ Ico (-(1 / 2)) (-(1 / 2) + 1) :=
    (AddCircle.equivIco 1 (-(1 / 2)) x).property
  have lo : -(1 / 2) < angle x := lt_of_le_of_ne v.1 he.symm
  have bound : u.val * angle x ∈ Ioo (-(1 / 2)) (-(1 / 2) + 1) := by
    by_cases z : 0 ≤ angle x
    · constructor
      · linarith [mul_nonneg u.2.1 z]
      · nlinarith [mul_nonneg (sub_nonneg.mpr u.2.2) z, v.2]
    · constructor
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr u.2.2)
            (le_of_lt (lt_of_not_ge z)),
          lo]
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos u.2.1 (le_of_lt (lt_of_not_ge z))]
  exact fun e ↦
    bound.1.ne'
      ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 1) (a := -(1 / 2 : ℝ))
            ⟨bound.1.le, bound.2⟩ (by constructor <;> norm_num)).mp
        e)

private def patch (k : Bool) : TopologicalSpace.Opens B :=
  ⟨{x | coord (!k) x ≠ cut}, isClosed_singleton.isOpen_compl.preimage (coord _).continuous⟩

private lemma in_patch (k : Bool) : origin ∈ patch k := by
  change coord (!k) origin ≠ cut
  rw [coord_origin]; exact cut_ne

private lemma patches : TopologicalSpace.IsOpenCover patch := by
  apply TopologicalSpace.IsOpenCover.mk; apply top_unique; intro x _
  apply TopologicalSpace.Opens.mem_iSup.mpr
  rcases x.property with h | h
  · exact ⟨true, by change x.val.1 ≠ cut; rw [h]; exact cut_ne⟩
  · exact ⟨false, by change x.val.2 ≠ cut; rw [h]; exact cut_ne⟩

private def ray (x : B) : Path origin x := by
  let P (t : I) :=
    pack false (radial x.val.1 t) (radial x.val.2 t)
      (by
        rcases x.property with h | h
        · left; rw [h, radial_zero]
        · right; rw [h, radial_zero])
  have cr (v : T) : Continuous (radial v) :=
    (AddCircle.continuous_mk' 1).comp (continuous_subtype_val.mul continuous_const)
  exact
    ⟨⟨P, cont_pack false (cr _) (cr _) _⟩, by
      apply Subtype.ext
      apply Prod.ext <;> simp [P, pack, radial, GridComb.hub], by
      apply Subtype.ext
      apply Prod.ext <;> simp [P, pack, radial, angle_coe]⟩

private lemma patch_join (i j : Bool) : IsPathConnected ((patch i : Set B) ∩ patch j) := by
  refine ⟨origin, ⟨in_patch _, in_patch _⟩, ?_⟩; intro x h; refine ⟨ray x, ?_⟩; intro t
  have keep (k : Bool) (m : x ∈ patch k) : ray x t ∈ patch k := by
    cases k <;> exact radial_avoids _ m t
  exact ⟨keep i h.1, keep j h.2⟩

private lemma turn_generates (a : FundamentalGroup T 0) :
    ∃ n : ℤ, a = (FundamentalGroup.fromPath (.mk turn)) ^ n := by
  refine ⟨AddCircle.windingNumber a, ?_⟩
  apply (AddCircle.windingNumberIso (0 : T)).injective; rw [map_zpow]
  apply Multiplicative.toAdd.injective
  have h : AddCircle.windingNumber (FundamentalGroup.fromPath (.mk turn)) = 1 :=
    AddCircle.windingNumber_zsmulLoop 0 1
  change
    AddCircle.windingNumber a =
      (AddCircle.windingNumber a : ℤ) •
        AddCircle.windingNumber (FundamentalGroup.fromPath (.mk turn))
  rw [h]; simp

private def axisHom (k : Bool) :=
  FundamentalGroup.mapOfEq (axis k) (axis_zero k)

private lemma axis_generator (k : Bool) :
    axisHom k (FundamentalGroup.fromPath (.mk turn)) = generator k := by
  have loop : petal k =
      (turn.map (axis k).continuous).cast (axis_zero k).symm (axis_zero k).symm :=
    Path.ext (funext fun t ↦ (petal_at k t).trans (congrArg (axis k) (turn_at t).symm))
  unfold axisHom generator GridComb.positive
  rw [show GridComb.petal k = _ from loop, FundamentalGroup.mapOfEq_apply,
    Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_map]

-- Contract the cut petal using its signed real argument; the loop on the retained
-- circle is a power of its positive generator. The common vertex stays fixed.
private lemma patch_mem (k : Bool)
    (p : Path (⟨origin, in_patch k⟩ : patch k) ⟨origin, in_patch k⟩) :
    FundamentalGroup.map (ContinuousMap.subtypeVal (patch k : Set B)) ⟨origin, in_patch k⟩
        (FundamentalGroup.fromPath (.mk p)) ∈
      word.range := by
  let P : Path origin origin := p.map continuous_subtype_val
  let a : Path (0 : T) 0 :=
    (P.map (coord k).continuous).cast (coord_origin k).symm (coord_origin k).symm
  let Q : Path origin origin :=
    (a.map (axis k).continuous).cast (axis_zero k).symm (axis_zero k).symm
  have cutP (t : I) : coord (!k) (P t) ≠ cut := (p t).property
  have cv : Continuous (fun t : I ↦ angle (coord (!k) (P t))) := by
    apply continuous_iff_continuousAt.mpr; intro t
    have v :
      ContinuousAt (fun x : T ↦ (AddCircle.equivIco 1 (-(1 / 2)) x).val)
        (coord (!k) (P t)) :=
      continuous_subtype_val.continuousAt.comp
        (AddCircle.continuousAt_equivIco 1 (-(1 / 2)) (cutP t))
    exact
      ContinuousAt.comp (g := fun x : T ↦ angle x) (f := fun s : I ↦ coord (!k) (P s)) (x :=
        t) v ((coord (!k)).continuous.comp P.continuous).continuousAt
  let f (s : I × I) := coord k (P s.2)
  let b (s : I × I) : T := (((1 - s.1.val) * angle (coord (!k) (P s.2)) : ℝ) : T)
  have ok (s : I × I) : f s = 0 ∨ b s = 0 := by
    rcases on_axes k (P s.2) with h | h
    · exact .inl h
    · right; simp [b, h, angle_zero]
  let H (s : I × I) := pack k (f s) (b s) (ok s)
  have c : Continuous H :=
    cont_pack k (((coord k).continuous.comp P.continuous).comp continuous_snd)
      ((AddCircle.continuous_mk' 1).comp
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (cv.comp continuous_snd)))
      _
  have h0 (t : I) : H (0, t) = P t := by
    change pack k _ _ _ = _
    simp only [b, Set.Icc.coe_zero, sub_zero, one_mul, angle_coe]; exact pack_coords k _
  have h1 (t : I) : H (1, t) = Q t := by
    change pack k _ _ _ = _
    simp only [b, Set.Icc.coe_one, sub_self, zero_mul, AddCircle.coe_zero]
    exact pack_axis k _
  have ends (s : I) (t : I) (e : t = 0 ∨ t = 1) : H (s, t) = P t := by
    have ee : P t = origin := e.elim (fun w ↦ w ▸ P.source) (fun w ↦ w ▸ P.target)
    change pack k _ _ _ = _
    simp only [f, b, ee, coord_origin, angle_zero, mul_zero, AddCircle.coe_zero]
    exact (pack_axis k 0).trans (axis_zero k)
  have hom : P.Homotopic Q :=
    ⟨{ toFun := H, continuous_toFun := c, map_zero_left := h0, map_one_left := h1,
        prop' := fun s t h ↦ ends s t h }⟩
  obtain ⟨n, hn⟩ := turn_generates (FundamentalGroup.fromPath (.mk a))
  refine ⟨FreeGroup.of k ^ n, ?_⟩
  have Hq :
    FundamentalGroup.fromPath (.mk Q) = axisHom k (FundamentalGroup.fromPath (.mk a)) := by
    unfold Q axisHom
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.mk_cast,
      Path.Homotopic.Quotient.mk_map]
  change word (FreeGroup.of k ^ n) = FundamentalGroup.fromPath (.mk P)
  rw [map_zpow, show word (FreeGroup.of k) = generator k from FreeGroup.lift_apply_of, ←
    axis_generator, ← map_zpow, ← hn, ← Hq]
  exact congrArg FundamentalGroup.fromPath (Quotient.sound hom.symm)

theorem words_onto : Surjective word := by
  intro g; obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
  obtain ⟨w, hw⟩ :=
    FundamentalGroup.exists_prod_loops_of_openCover patch in_patch patches
      (fun i j _ ↦ patch_join i j) p
  have m :
    (w.map
          (fun l : Σ i, Path (⟨origin, in_patch i⟩ : patch i) ⟨origin, in_patch i⟩ ↦
            FundamentalGroup.map (ContinuousMap.subtypeVal (patch l.1 : Set B))
              ⟨origin, in_patch l.1⟩ (FundamentalGroup.fromPath (.mk l.2)))).prod ∈
      word.range := by
    apply Subgroup.list_prod_mem; intro a ha; obtain ⟨l, _, rfl⟩ := List.mem_map.mp ha
    exact patch_mem l.1 l.2
  rw [hw, hp] at m; exact m

/-- **The doubled octagon realizes the three-relator normal subgroup of the figure eight.**

Let $a,b$ be the positive petal loops in a figure eight. On the eight-sheeted cover whose
directed steps are right multiplication by the reflections $s$ and $sr$ of a square, the image
of the fundamental group at any marked vertex is exactly the normal closure of
$a^2,b^2,(ab)^4$ in the based fundamental group of the figure eight. Here $r$ is a quarter
turn, $s$ a reflection and $srs=r^{-1}$.

Source: The covering construction is posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.3,
Exercise 12, printed p. 80. The explicit marked description is derived here. -/
theorem marked_subgroup (g : D) :
    (FundamentalGroup.mapOfEq ⟨project, covering.continuous⟩ (project_vertex g)).range =
      Subgroup.normalClosure
        ({generator false ^ 2, generator true ^ 2, (generator false * generator true) ^ 4} :
          Set (FundamentalGroup B origin)) := by
  have setEq :
    word '' reflectionRelators 4 =
      {generator false ^ 2, generator true ^ 2, (generator false * generator true) ^ 4} :=
    by simp [reflectionRelators, word, Set.image_insert_eq]
  rw [← setEq, ← Subgroup.map_normalClosure _ word words_onto]; ext v
  constructor
  · intro hv; obtain ⟨w, rfl⟩ := words_onto v; refine ⟨w, (word_closed w g).mp ?_, rfl⟩
    apply (covering.mem_range_mapOfEq_iff_monodromy_eq (labels origin g) _).mp
    have e : (labels origin g) = (⟨vertex g, project_vertex g⟩ : project ⁻¹' {origin}) :=
      Subtype.ext (labelled_origin g)
    rw [e]; exact hv
  · rintro ⟨w, hw, rfl⟩
    have H :=
      (covering.mem_range_mapOfEq_iff_monodromy_eq (labels origin g) _).mpr
        ((word_closed w g).mpr hw)
    have e : (labels origin g) = (⟨vertex g, project_vertex g⟩ : project ⁻¹' {origin}) :=
      Subtype.ext (labelled_origin g)
    rw [e] at H; exact H

/-! ## The two arcs on each side, and the full deck action -/
private def sideLetter (i : Fin 8) :=
  decide (i.val % 2 = 1)

private lemma backwards_step (i : Fin 8) : oct (i + 1) * mirror (sideLetter i) = oct i := by
  rw [← clockwise i]; exact step_twice _ _

def side (i : Fin 8) (back : Bool) : Path (vertex (oct i)) (vertex (oct (i + 1))) :=
  if back then
    ((edge (oct (i + 1)) (sideLetter i)).symm).cast
      (congrArg vertex (backwards_step i).symm) rfl
  else (edge (oct i) (sideLetter i)).cast rfl (congrArg vertex (clockwise i).symm)

lemma side_front (i : Fin 8) (t : I) :
    side i false t = edgePoint (oct i) (decide (i.val % 2 = 1)) t := by rfl

lemma side_back (i : Fin 8) (t : I) :
    side i true t =
      edgePoint (oct (i + 1)) (decide (i.val % 2 = 1)) (unitInterval.symm t) :=
  by rfl

/-- **The two arcs of each octagon side project around one petal in opposite directions.**

Parametrize both parallel arcs on side $i$ of the doubled octagon from corner $i$ to $i+1$. If
$i$ is even their common petal is $a$; if $i$ is odd it is $b$. At time $t$ the first arc
projects to time $t$ of that positive petal loop and the second to time $1-t$ of the same
loop, for every $0\leq t\leq1$.

Source: Derived here for the covering construction posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 12, printed p. 80. -/
lemma side_projection (i : Fin 8) (back : Bool) (t : I) :
    project (side i back t) =
      petal (decide (i.val % 2 = 1)) (if back then unitInterval.symm t else t) := by
  cases back
  · exact project_edge ..
  · exact project_edge ..

/-- **Parallel arcs in the doubled octagon have disjoint interiors.**

In the eight-sheeted dihedral cover of the figure eight, number the corners cyclically from
zero to seven. On each side, every interior point on its first arc is distinct from every
point on its second arc, even though the two arcs share their endpoints and project onto the
same petal.

Source: Derived here for the covering construction posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 12, printed p. 80. -/
lemma side_interiors_disjoint (i : Fin 8) (t u : I) (ht : t ≠ 0) (ht' : t ≠ 1) :
    side i false t ≠ side i true u := by
  rw [side_front, side_back]; intro eq; rcases (edge_eq ..).mp eq with ⟨h, _, _⟩ | ⟨e, _, _⟩
  · exact (by decide : ∀ i : Fin 8, oct i ≠ oct (i + 1)) i h
  · exact e.elim ht ht'

private def intervalMap : C((D × Bool) × I, Space) :=
  ⟨fun p ↦ edgePoint p.1.1 p.1.2 p.2, interval_quotient.continuous⟩

private def shiftRaw (s : D) : C((D × Bool) × I, Space) :=
  ⟨fun p ↦ edgePoint (s * p.1.1) p.1.2 p.2,
    continuous_prod_of_discrete_left.mpr fun v ↦ edge_cont (s * v.1) v.2⟩

private lemma shift_factors (s : D) : FactorsThrough (shiftRaw s) intervalMap := by
  rintro ⟨⟨g, k⟩, t⟩ ⟨⟨h, l⟩, u⟩ e; change edgePoint g k t = edgePoint h l u at e
  change edgePoint (s * g) k t = edgePoint (s * h) l u; apply (edge_eq ..).mpr
  rcases (edge_eq ..).mp e with ⟨rfl, rfl, rfl⟩ | ⟨ht, hu, eq⟩
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · right; refine ⟨ht, hu, ?_⟩
    split_ifs at eq ⊢ <;> simpa only [mul_assoc] using congrArg (s * ·) eq

private def shiftMap (s : D) : C(Space, Space) :=
  (show IsQuotientMap intervalMap from interval_quotient).lift (shiftRaw s)
    (shift_factors s)

private lemma shift_at (s g : D) (k : Bool) (t : I) :
    shiftMap s (edgePoint g k t) = edgePoint (s * g) k t := by
  unfold shiftMap
  exact
    DFunLike.congr_fun
      ((show IsQuotientMap intervalMap from interval_quotient).lift_comp (shiftRaw s)
        (shift_factors s))
      ((g, k), t)

private lemma shift_mul (s u : D) (x : Space) :
    shiftMap s (shiftMap u x) = shiftMap (s * u) x := by
  obtain ⟨g, k, t, rfl⟩ := represented x; rw [shift_at, shift_at, shift_at, mul_assoc]

private lemma shift_one (x : Space) : shiftMap 1 x = x := by
  obtain ⟨g, k, t, rfl⟩ := represented x; rw [shift_at, one_mul]

def translate (s : D) : deck project := by
  let H : Space ≃ₜ Space :=
    { toFun := shiftMap s, invFun := shiftMap s⁻¹,
      left_inv := fun x ↦ by rw [shift_mul, inv_mul_cancel, shift_one],
      right_inv := fun x ↦ by rw [shift_mul, mul_inv_cancel, shift_one],
      continuous_toFun := (shiftMap s).continuous,
      continuous_invFun := (shiftMap s⁻¹).continuous }
  refine ⟨H, funext fun x ↦ ?_⟩; obtain ⟨g, k, t, rfl⟩ := represented x
  change project (shiftMap s (edgePoint g k t)) = _; rw [shift_at]
  exact (project_edge ..).trans (project_edge ..).symm

lemma translate_edge (s g : D) (k : Bool) (t : I) :
    translate s • edge g k t = edge (s * g) k t :=
  shift_at ..

lemma translate_vertex (s g : D) : translate s • vertex g = vertex (s * g) := by
  rw [← (edge g false).source, translate_edge, (edge _ false).source]

/-- **The full deck group of the doubled-octagon cover is the symmetry group of the square.**

For the eight-sheeted dihedral cover over the fixed figure eight, the group of all
homeomorphisms commuting with the projection is isomorphic to the order-eight group of
symmetries of a square. The deck maps multiply sheet labels on the left; the two positive
petal lifts multiply them on the right.

Source: Derived here for the covering construction posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 12, printed p. 80. -/
def deckEquiv : D ≃* deck project := by
  let f : D →* deck project :=
    { toFun := translate,
      map_one' := by apply Subtype.ext; apply Homeomorph.ext; exact shift_one,
      map_mul' := by
        intro s u; apply Subtype.ext; apply Homeomorph.ext
        exact fun x ↦ (shift_mul s u x).symm }
  apply MulEquiv.ofBijective f; constructor
  · intro s u h; have e := congrArg (fun m : deck project ↦ m • vertex 1) h
    change translate s • vertex 1 = translate u • vertex 1 at e
    rw [translate_vertex, translate_vertex, mul_one, mul_one] at e; exact vertex_injective e
  · intro H
    let y : project ⁻¹' {origin} :=
      ⟨H • vertex 1, (deck.proj_smul _ _).trans (project_vertex 1)⟩
    obtain ⟨s, eq⟩ := (labels origin).surjective y
    refine ⟨s, covering.deck_eq_of_smul_eq (e := vertex 1) ?_⟩
    change translate s • vertex 1 = y.val
    rw [translate_vertex, mul_one, ← labelled_origin]; exact congrArg Subtype.val eq

lemma deckEquiv_apply (s : D) : deckEquiv s = translate s := by rfl

lemma subgroup_index (g : D) :
    (FundamentalGroup.mapOfEq ⟨project, covering.continuous⟩
          (project_vertex g)).range.index =
      8 :=
  (covering.natCard_fiber_eq_index
        (⟨vertex g, project_vertex g⟩ : project ⁻¹' {origin})).symm.trans
    (sheets origin)

lemma regular : IsQuotientCoveringMap project (deck project) := by
  have sur : Surjective project := fun x ↦ ⟨(labels x 1).val, (labels x 1).property⟩
  apply covering.isQuotientCoveringMap_deck sur; intro x y eq
  by_cases atO : project x = origin
  · obtain ⟨g, eg⟩ := (labels origin).surjective (⟨x, atO⟩ : project ⁻¹' {origin})
    obtain ⟨h, eh⟩ :=
      (labels origin).surjective (⟨y, eq.symm.trans atO⟩ : project ⁻¹' {origin})
    have ex : vertex g = x := (labelled_origin g).symm.trans (congrArg Subtype.val eg)
    have ey : vertex h = y := (labelled_origin h).symm.trans (congrArg Subtype.val eh)
    refine ⟨translate (h * g⁻¹), ?_⟩
    rw [← ex, ← ey, translate_vertex, inv_mul_cancel_right]
  · obtain ⟨g, k, t, rfl⟩ := represented x; obtain ⟨h, l, u, rfl⟩ := represented y
    have e : raw (k, t) = raw (l, u) :=
      (project_edge g k t).symm.trans (eq.trans (project_edge h l u))
    have p := interior_inj _ _ e (fun m ↦ atO ((project_edge ..).trans m))
    have ek : k = l := congrArg Prod.fst p; have et : t = u := congrArg Prod.snd p; subst l
    subst u
    refine ⟨translate (h * g⁻¹), ?_⟩; change translate _ • edge g k t = edge h k t
    rw [translate_edge, inv_mul_cancel_right]

/-! ## Polygon realization and marked traversals -/
private def row (v : Fin 8 × Bool) : D × Bool :=
  (if v.2 then oct (v.1 + 1) else oct v.1, sideLetter v.1)

private lemma row_bij : Bijective row :=
  ⟨by decide, by decide⟩

private def moment (b : Bool) (t : I) :=
  if b then unitInterval.symm t else t

private lemma side_at_row (v : Fin 8 × Bool) (t : I) :
    side v.1 v.2 t = edgePoint (row v).1 (row v).2 (moment v.2 t) := by
  rcases v with ⟨i, b⟩; cases b <;> rfl

private lemma moment_twice (b : Bool) (t : I) : moment b (moment b t) = t := by
  cases b
  · rfl
  · exact unitInterval.symm_symm _

private lemma not_end {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) (b : Bool) :
    ¬(moment b t = 0 ∨ moment b t = 1) := by
  cases b <;> simp [moment, unitInterval.symm_eq_zero, unitInterval.symm_eq_one, h0, h1]

private def sideMap : C((Fin 8 × Bool) × I, Space) :=
  ⟨fun p ↦ side p.1.1 p.1.2 p.2,
    continuous_prod_of_discrete_left.mpr fun v ↦ (side v.1 v.2).continuous⟩

private lemma sideQ : IsQuotientMap sideMap := by
  let _ : T2Space Space := covering.t2Space
  apply sideMap.continuous.isClosedMap.isQuotientMap sideMap.continuous; intro x
  obtain ⟨g, k, t, rfl⟩ := represented x; obtain ⟨v, h⟩ := row_bij.surjective (g, k)
  refine ⟨(v, moment v.2 t), ?_⟩; change side v.1 v.2 _ = _
  rw [side_at_row v, moment_twice, h]

def cornerKey (p : (Fin 8 × Bool) × I) : Fin 8 ⊕ ((Fin 8 × Bool) × I) :=
  if p.2 = 0 then .inl p.1.1 else if p.2 = 1 then .inl (p.1.1 + 1) else .inr p

private lemma side_interior_ne {v : Fin 8 × Bool} {t : I} (a : t ≠ 0) (b : t ≠ 1) (g : D) :
    side v.1 v.2 t ≠ vertex g := by
  intro e
  have eq : petal (sideLetter v.1) (moment v.2 t) = origin :=
    (side_projection ..).symm.trans ((congrArg project e).trans (project_vertex g))
  exact not_end a b v.2 ((at_vertex ..).mp eq)

-- The interval interiors keep all three indices. At either end the only remaining
-- datum is the corner number, independently of which parallel arc was used.
private lemma corner_exact (p q : (Fin 8 × Bool) × I) :
    cornerKey p = cornerKey q ↔ sideMap p = sideMap q := by
  obtain ⟨v, t⟩ := p; obtain ⟨w, u⟩ := q
  change cornerKey (v, t) = cornerKey (w, u) ↔ side v.1 v.2 t = side w.1 w.2 u
  have verts (i j : Fin 8) : vertex (oct i) = vertex (oct j) ↔ i = j :=
    (vertex_injective.comp oct_bijective.injective).eq_iff
  by_cases t0 : t = 0
  · subst t; by_cases u0 : u = 0
    · subst u; simp [cornerKey, verts]
    by_cases u1 : u = 1
    · subst u; simp [cornerKey, verts]
    simp [cornerKey, u0, u1, Ne.symm (side_interior_ne u0 u1 _)]
  by_cases t1 : t = 1
  · subst t; by_cases u0 : u = 0
    · subst u; simp [cornerKey, verts]
    by_cases u1 : u = 1
    · subst u; simp [cornerKey, verts]
    simp [cornerKey, u0, u1, Ne.symm (side_interior_ne u0 u1 _)]
  by_cases u0 : u = 0
  · subst u; simp [cornerKey, t0, t1, side_interior_ne t0 t1]
  by_cases u1 : u = 1
  · subst u; simp [cornerKey, t0, t1, side_interior_ne t0 t1]
  simp only [cornerKey, ite_eq_right t0, ite_eq_right t1, ite_eq_right u0, ite_eq_right u1,
    Sum.inr.injEq]
  constructor
  · intro h; exact congrArg sideMap h
  · rw [side_at_row v, side_at_row w, edge_eq]; rintro (⟨hg, hk, he⟩ | ⟨endT, _, _⟩)
    · obtain rfl := row_bij.injective (Prod.ext hg hk); apply congrArg (Prod.mk v)
      exact
        (moment_twice v.2 _).symm.trans
          ((congrArg (moment v.2) he).trans (moment_twice v.2 _))
    · exact (not_end t0 t1 _ endT).elim

/-- **The total space of the dihedral rose cover is a doubled octagon.**

Number the corners cyclically modulo eight and take two closed intervals from corner $i$ to
corner $i+1$ for each $i$. Identify their endpoints precisely by corner, leaving all interiors
distinct. The resulting quotient space is homeomorphic to the total space of the figure-eight
cover with steps given by the two generating reflections of a square.

Source: The covering construction is posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.3,
Exercise 12, printed p. 80. The explicit marked description is derived here. -/
def polygonHomeomorph : Quotient (Setoid.ker cornerKey) ≃ₜ Space :=
  (Homeomorph.Quotient.congrRight (r := Setoid.ker cornerKey) (r' := Setoid.ker sideMap)
        corner_exact).trans
    sideQ.homeomorph

lemma polygon_at (i : Fin 8) (b : Bool) (t : I) :
    polygonHomeomorph (Quotient.mk _ ((i, b), t)) = side i b t := by rfl

/-- **Reversing the traversal order of the two petals reverses the quarter turn.**

In the figure-eight cover with forward steps $g\mapsto gs$ and $g\mapsto gsr$, where $s$ is a
reflection and $r$ a quarter turn of a square, going first around $a$ and then around $b$
lifts from $g$ to $gr$. Going first around $b$ and then around $a$ instead lifts from $g$ to
$gr^{-1}$.

Source: Derived here for the covering construction posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 12, printed p. 80. -/
lemma petal_pair (g : D) :
    covering.monodromy (.mk ((petal false).trans (petal true))) (labels origin g) =
        labels origin (g * r 1) ∧
      covering.monodromy (.mk ((petal true).trans (petal false))) (labels origin g) =
        labels origin (g * r (-1)) := by
  simp only [Path.Homotopic.Quotient.mk_trans, IsCoveringMap.monodromy_trans_apply,
    transport, mul_assoc, mirror]
  constructor <;> congr 1

/-- **An alternating pair of petal loops closes exactly at multiples of four.**

In the doubled-octagon covering of the figure eight, take the loop that traverses the first
positive petal and then the second. For an integer $n$, the lift of its $n$th power from any
sheet returns to its starting sheet if and only if $4$ divides $n$. The criterion includes
zero and negative powers.

Source: Derived here for the covering construction posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 12, printed p. 80. -/
lemma alternating_closed (n : ℤ) (g : D) :
    covering.monodromy ((generator true * generator false) ^ n).asHom (labels origin g) =
        labels origin g ↔
      (4 : ℤ) ∣ n := by
  let w := FreeGroup.of true * FreeGroup.of false
  have e : evaluate w = r (-1) := by
    unfold w; rw [map_mul, evaluate_of, evaluate_of]
    decide
  have p : word (w ^ n) = (generator true * generator false) ^ n := by simp [w, word]
  rw [← p, word_endpoint, (labels origin).injective.eq_iff, map_zpow, e]
  simp only [mul_eq_left, inv_eq_one]
  rw [DihedralGroup.r_zpow]; change r _ = r (0 : ZMod 4) ↔ _; rw [DihedralGroup.r.injEq]
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd n 4)

end OctagonCover
