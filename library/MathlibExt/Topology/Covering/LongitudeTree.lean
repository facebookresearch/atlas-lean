/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeBasisCayleyTree
public import MathlibExt.Topology.Covering.LongitudeCoordinates
public import MathlibExt.Topology.Covering.DeckTransformations
public import MathlibExt.Topology.Covering.UniversalCover
public import MathlibExt.Topology.Covering.IntermediateFactor
public import MathlibExt.Topology.Covering.Lemmas
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Subpath
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Tactic

/-! # The split Cayley tree over the dumbbell -/

public section

noncomputable section
open Set Function Topology
namespace MobiusTorusLongitude
local notation "letter" => (FreeGroup.of : Bool → FreeGroup Bool)
local notation "F" => FreeGroup Bool
local notation "T" => UnitAddCircle
local notation "I" => unitInterval
abbrev Dumbbell :=
  { p : T × I // p.1 = 0 ∨ p.2 = 0 ∨ p.2 = 1 }

private def tip : Bool → I
  | false => 0
  | true => 1

private lemma tip_inj : Injective tip := by
  rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;>
    first
    | rfl
    | exact (zero_ne_one (congrArg Subtype.val h)).elim
    | exact (one_ne_zero (congrArg Subtype.val h)).elim

private lemma tip_flip (b : Bool) : unitInterval.symm (tip b) = tip (!b) := by
  cases b <;> apply Subtype.ext <;> norm_num [tip, unitInterval.symm]

private def joint (b : Bool) : Dumbbell :=
  ⟨(0, tip b), .inl rfl⟩

def baseBridge (s : I) : Dumbbell :=
  ⟨(0, s), .inl rfl⟩

def baseRail (b : Bool) (z : T) : Dumbbell :=
  ⟨(z, tip b), by
    cases b
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)⟩

private lemma cBridge : Continuous baseBridge :=
  (continuous_const.prodMk continuous_id).subtype_mk _

private lemma cRail (b : Bool) : Continuous (baseRail b) :=
  (continuous_id.prodMk continuous_const).subtype_mk _

local notation "K" => Option Bool
local instance topK : TopologicalSpace K :=
  ⊥

local instance discK : DiscreteTopology K :=
  ⟨rfl⟩

local instance topF : TopologicalSpace F :=
  ⊥

local instance discF : DiscreteTopology F :=
  ⟨rfl⟩

local notation "V" => F × Bool
local notation "E" => F × K
def pos : K → I → Dumbbell
  | none, s => baseBridge s
  | some b, s => baseRail b (s.val : T)

private lemma posC (k : K) : Continuous (pos k) := by
  cases k with
  | none => exact cBridge
  | some b =>
    exact (cRail b).comp ((AddCircle.continuous_mk' 1).comp continuous_subtype_val)

private lemma represent (z : T) : ∃ t : I, (t.val : T) = z := by
  let a := AddCircle.equivIco 1 0 z
  exact ⟨⟨a.val, a.property.1, by simpa using a.property.2.le⟩, AddCircle.coe_equivIco⟩

private lemma interior_angle {t s : I} (et : t ≠ 1) (es : s ≠ 1)
    (eq : (t.val : T) = (s.val : T)) : t = s := by
  apply Subtype.ext
  apply
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 1) (a := 0) (x := t.val) (y := s.val) _
          _).mp
      eq
  · exact
      ⟨t.property.1, by
        simpa using lt_of_le_of_ne t.property.2 (fun h ↦ et (Subtype.ext h))⟩
  · exact
      ⟨s.property.1, by
        simpa using lt_of_le_of_ne s.property.2 (fun h ↦ es (Subtype.ext h))⟩

private lemma angle_ne {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) : (t.val : T) ≠ 0 := fun eq ↦
  h0
    (interior_angle h1 (by intro e; exact zero_ne_one (congrArg Subtype.val e))
      (by simpa using eq))

private lemma posQ : IsQuotientMap (Function.uncurry pos) := by
  have c : Continuous (Function.uncurry pos) := continuous_prod_of_discrete_left.mpr posC
  apply c.isClosedMap.isQuotientMap c; rintro ⟨⟨z, s⟩, h⟩; rcases h with e | e | e
  · exact ⟨(none, s), Subtype.ext (Prod.ext e.symm rfl)⟩
  · obtain ⟨t, ht⟩ := represent z
    exact ⟨(some false, t), Subtype.ext (Prod.ext ht e.symm)⟩
  · obtain ⟨t, ht⟩ := represent z
    exact ⟨(some true, t), Subtype.ext (Prod.ext ht e.symm)⟩

private instance intervalLPC : LocallyPathConnectedSpace I :=
  (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).locallyPathConnectedSpace ℝ

instance dumbbellLPC : LocallyPathConnectedSpace Dumbbell :=
  posQ.locallyPathConnectedSpace

private def start (e : E) : V :=
  (e.1, e.2.getD false)

private def finish : E → V
  | (g, none) => (g, true)
  | (g, some b) => (g * letter b, b)

def key (p : E × I) : V ⊕ (E × I) :=
  if p.2 = 0 then .inl (start p.1) else if p.2 = 1 then .inl (finish p.1) else .inr p

def Tree :=
  Quotient (Setoid.ker key)

instance treeTop : TopologicalSpace Tree :=
  inferInstanceAs (TopologicalSpace (Quotient (Setoid.ker key)))

private def raw (p : E × I) : Tree :=
  Quotient.mk _ p

private lemma rawQ : IsQuotientMap raw :=
  isQuotientMap_quotient_mk'

def segment (e : E) (t : I) : Tree :=
  raw (e, t)

def node (v : V) : Tree :=
  segment (v.1, none) (tip v.2)

private lemma key_tip (v : V) : key ((v.1, none), tip v.2) = Sum.inl v := by
  rcases v with ⟨g, b⟩; cases b <;> simp [key, tip, start, finish]

lemma node_inj : Injective node := fun i j eq ↦
  Sum.inl.inj
    ((key_tip i).symm.trans
      ((show key ((i.1, none), tip i.2) = key ((j.1, none), tip j.2) from
            Quotient.exact eq).trans
        (key_tip j)))

private lemma start_at (e : E) : segment e 0 = node (start e) :=
  Quotient.sound (by change key (e, 0) = _; rw [key_tip]; simp [key])

private lemma finish_at (e : E) : segment e 1 = node (finish e) :=
  Quotient.sound (by change key (e, 1) = _; rw [key_tip]; simp [key])

def railEdge (g : F) (b : Bool) :=
  segment (g, some b)

def bridge (g : F) :=
  segment (g, none)

lemma rail_ends (g : F) (b : Bool) :
    railEdge g b 0 = node (g, b) ∧ railEdge g b 1 = node (g * letter b, b) :=
  ⟨start_at _, finish_at _⟩

lemma bridge_ends (g : F) : bridge g 0 = node (g, false) ∧ bridge g 1 = node (g, true) :=
  ⟨start_at _, finish_at _⟩

lemma segment_cont (e : E) : Continuous (segment e) :=
  rawQ.continuous.comp (continuous_const.prodMk continuous_id)

lemma continuous_bridge (g : F) : Continuous (bridge g) :=
  segment_cont _

lemma continuous_rail (g : F) (b : Bool) : Continuous (railEdge g b) :=
  segment_cont _

lemma on_segment (x : Tree) : ∃ e t, segment e t = x := by
  rcases x with ⟨⟨e, t⟩⟩
  exact ⟨e, t, rfl⟩

private lemma endpoints {Y : Type*} (f : E → I → Y) (v : V → Y)
    (h0 : ∀ e, f e 0 = v (start e)) (h1 : ∀ e, f e 1 = v (finish e)) :
    FactorsThrough (Function.uncurry f) key := by
  let ev : V ⊕ (E × I) → Y := Sum.elim v (Function.uncurry f)
  have e (x : E × I) : ev (key x) = f x.1 x.2 := by
    rcases x with ⟨i, t⟩; unfold key
    split_ifs with a b
    · exact (h0 i).symm.trans (congrArg (f i) a.symm)
    · exact (h1 i).symm.trans (congrArg (f i) b.symm)
    · rfl
  exact fun x y h ↦ (e x).symm.trans ((congrArg ev h).trans (e y))

private def paste {Y : Type*} (f : E → I → Y) (v : V → Y) (s : ∀ e, f e 0 = v (start e))
    (t : ∀ e, f e 1 = v (finish e)) : Tree → Y :=
  Quotient.lift (Function.uncurry f) (fun _ _ h ↦ endpoints f v s t h)

private lemma paste_cont {Y : Type*} [TopologicalSpace Y] (f : E → I → Y) (v : V → Y)
    (s t) (c : ∀ e, Continuous (f e)) : Continuous (paste f v s t) :=
  rawQ.continuous_iff.mpr (continuous_prod_of_discrete_left.mpr c)

private lemma pos0 (e : E) : pos e.2 0 = joint (start e).2 := by
  rcases e with ⟨g, _ | b⟩ <;> rfl

private lemma pos1 (e : E) : pos e.2 1 = joint (finish e).2 := by
  rcases e with ⟨g, _ | b⟩
  · rfl
  · exact Subtype.ext (Prod.ext (AddCircle.coe_period (1 : ℝ)) rfl)

def forget :=
  paste (fun e ↦ pos e.2) (fun v ↦ joint v.2) pos0 pos1

private lemma forgetC : Continuous forget :=
  paste_cont _ _ pos0 pos1 (fun e ↦ posC e.2)

lemma forget_segment (e : E) (t : I) : forget (segment e t) = pos e.2 t := by rfl

private lemma forgetQ : IsQuotientMap forget := by
  let f (p : K × I) := segment (1, p.1) p.2
  have c : Continuous f :=
    continuous_prod_of_discrete_left.mpr fun k ↦ segment_cont (1, k)
  exact IsQuotientMap.of_comp c forgetC (show IsQuotientMap (forget ∘ f) from posQ)

instance treeLPC : LocallyPathConnectedSpace Tree :=
  rawQ.locallyPathConnectedSpace

private def move (g : F) (v : V) : V :=
  (g * v.1, v.2)

private def leftEdge (g : F) (e : E) : E :=
  (g * e.1, e.2)

private lemma start_left (g : F) (e : E) : start (leftEdge g e) = move g (start e) := rfl

private lemma finish_left (g : F) (e : E) : finish (leftEdge g e) = move g (finish e) := by
    rcases e with ⟨s, _ | b⟩
    · rfl
    · exact Prod.ext (mul_assoc ..) rfl

def left (g : F) : Tree → Tree :=
  paste (fun e ↦ segment (leftEdge g e)) (node ∘ move g) (fun _ ↦ start_at _)
    (fun e ↦ (finish_at _).trans (congrArg node (finish_left g e)))

instance treeLeft : MulAction F Tree where
  smul := left
  one_smul
    x := by
    obtain ⟨⟨g, k⟩, t, rfl⟩ := on_segment x
    exact congrArg (fun w ↦ segment (w, k) t) (one_mul _)
  mul_smul u v
    x := by
    obtain ⟨⟨g, k⟩, t, rfl⟩ := on_segment x
    exact congrArg (fun w ↦ segment (w, k) t) (mul_assoc ..)

instance treeLeftC : ContinuousConstSMul F Tree :=
  ⟨fun g ↦
    paste_cont (fun e ↦ segment (leftEdge g e)) (node ∘ move g) (fun _ ↦ start_at _)
      (fun e ↦ (finish_at _).trans (congrArg node (finish_left g e)))
      (fun e ↦ segment_cont (leftEdge g e))⟩

lemma left_at (g : F) (e : E) (t : I) : g • segment e t = segment (g * e.1, e.2) t := by
  rfl

lemma left_node (g : F) (v : V) : g • node v = node (g * v.1, v.2) := by rfl

lemma interiors (e f : E) (s t : I) (s0 : s ≠ 0) (s1 : s ≠ 1) (t0 : t ≠ 0) (t1 : t ≠ 1) :
    segment e s = segment f t ↔ e = f ∧ s = t := by
  change Quotient.mk (Setoid.ker key) (e, s) = Quotient.mk _ (f, t) ↔ _
  rw [Quotient.eq]; change key (e, s) = key (f, t) ↔ _
  simp [key, s0, s1, t0, t1, Prod.mk.injEq]

private lemma pos_inj {k l : K} {s t : I} (s0 : s ≠ 0) (s1 : s ≠ 1) (t0 : t ≠ 0)
    (t1 : t ≠ 1) (h : pos k s = pos l t) : k = l ∧ s = t := by
  cases k with
  | none =>
    cases l with
    | none => exact ⟨rfl, congrArg (fun x : Dumbbell ↦ x.val.2) h⟩
    | some b =>
      exact (angle_ne t0 t1 (congrArg (fun x : Dumbbell ↦ x.val.1) h).symm).elim
  | some a =>
    cases l with
    | none => exact (angle_ne s0 s1 (congrArg (fun x : Dumbbell ↦ x.val.1) h)).elim
    | some b =>
      exact
        ⟨congrArg some (tip_inj (congrArg (fun x : Dumbbell ↦ x.val.2) h)),
          interior_angle s1 t1 (congrArg (fun x : Dumbbell ↦ x.val.1) h)⟩

private lemma pos_ne (b : Bool) {k : K} {t : I} (et : t ≠ 0) (ft : t ≠ 1) :
    pos k t ≠ joint b := by
  cases k with
  | some k => exact fun e ↦ angle_ne et ft (congrArg (fun x : Dumbbell ↦ x.val.1) e)
  | none =>
    intro e; have h := congrArg (fun x : Dumbbell ↦ x.val.2) e; cases b
    · exact et h
    · exact ft h

private lemma nodes_or_edge (x : Tree) :
    (∃ v, node v = x) ∨ ∃ e t, t ≠ 0 ∧ t ≠ 1 ∧ segment e t = x := by
  obtain ⟨e, t, rfl⟩ := on_segment x
  by_cases s : t = 0
  · subst t; exact .inl ⟨_, (start_at _).symm⟩
  by_cases u : t = 1
  · subst t; exact .inl ⟨_, (finish_at _).symm⟩
  · exact .inr ⟨_, _, s, u, rfl⟩

private lemma proj_node (v : V) : forget (node v) = joint v.2 := by rfl

private lemma same_fibre (x y : Tree) : forget x = forget y ↔ ∃ g : F, g • y = x := by
  constructor
  · intro eq
    rcases nodes_or_edge x with ⟨v, rfl⟩ | ⟨e, s, s0, s1, rfl⟩ <;>
      rcases nodes_or_edge y with ⟨w, rfl⟩ | ⟨f, t, t0, t1, rfl⟩
    · have b : v.2 = w.2 := tip_inj (congrArg (fun x : Dumbbell ↦ x.val.2) eq)
      refine ⟨v.1 * w.1⁻¹, ?_⟩; rw [left_node]
      exact congrArg node (Prod.ext (inv_mul_cancel_right ..) b.symm)
    · exact (pos_ne v.2 t0 t1 eq.symm).elim
    · exact (pos_ne w.2 s0 s1 eq).elim
    · obtain ⟨k, u⟩ := pos_inj s0 s1 t0 t1 eq; refine ⟨e.1 * f.1⁻¹, ?_⟩; rw [left_at, u]
      exact congrArg (fun v ↦ segment v t) (Prod.ext (inv_mul_cancel_right ..) k.symm)
  · rintro ⟨g, rfl⟩; obtain ⟨e, t, rfl⟩ := on_segment y; rfl

private def cornerWeight (v w : V) : ℝ :=
  if v = w then 1 else 0

private def edgeWeight (v : V) (e : E) (t : I) :=
  (1 - t.val) * cornerWeight v (start e) + t.val * cornerWeight v (finish e)

private def weight (v : V) : Tree → ℝ :=
  paste (edgeWeight v) (cornerWeight v) (fun e ↦ by simp [edgeWeight])
    (fun e ↦ by simp [edgeWeight])

private lemma weightC (v : V) : Continuous (weight v) := by
  apply rawQ.continuous_iff.mpr; apply continuous_prod_of_discrete_left.mpr; intro e
  change Continuous (edgeWeight v e); unfold edgeWeight; fun_prop

private lemma weight_node (v w : V) : weight v (node w) = cornerWeight v w := by
  rcases w with ⟨g, b⟩
  cases b <;> change edgeWeight v (g, none) _ = _ <;>
    simp [edgeWeight, tip, start, finish]

private lemma weight_sum {v w : V} (h : v ≠ w) (x : Tree) :
    weight v x + weight w x ≤ 1 := by
  obtain ⟨e, t, rfl⟩ := on_segment x
  have one (u : V) : cornerWeight v u + cornerWeight w u ≤ 1 := by
    unfold cornerWeight
    split_ifs <;>
      first
      | linarith
      | subst_vars; contradiction
  change edgeWeight v e t + edgeWeight w e t ≤ 1; unfold edgeWeight
  nlinarith [mul_le_mul_of_nonneg_left (one (start e)) (sub_nonneg.mpr t.property.2),
    mul_le_mul_of_nonneg_left (one (finish e)) t.property.1]

private lemma weight_left (g : F) (v : V) (x : Tree) :
    weight (move g v) (g • x) = weight v x := by
  have unit (u : V) : cornerWeight (move g v) (move g u) = cornerWeight v u := by
    have eq : move g v = move g u ↔ v = u := by
      constructor
      · intro h; change (g * v.1, v.2) = (g * u.1, u.2) at h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact Prod.ext (mul_left_cancel h1) h2
      · rintro rfl; rfl
    simp only [cornerWeight, eq]
  obtain ⟨e, t, rfl⟩ := on_segment x
  change edgeWeight (move g v) (leftEdge g e) t = edgeWeight v e t; unfold edgeWeight
  rw [start_left, finish_left, unit, unit]

private def readKey : Tree → V ⊕ (E × I) :=
  Quotient.lift key (fun _ _ e ↦ e)

private def openEdge (e : E) : Set Tree :=
  {x | ∃ t, readKey x = Sum.inr (e, t)}

private lemma edge_mem (e f : E) (s : I) :
    segment f s ∈ openEdge e ↔ f = e ∧ s ≠ 0 ∧ s ≠ 1 := by
  change (∃ t, key (f, s) = .inr (e, t)) ↔ _
  by_cases h : s = 0
  · subst s; simp [key]
  by_cases k : s = 1
  · subst s; simp [key]
  · simp [key, h, k]

private lemma open_edge (e : E) : IsOpen (openEdge e) := by
  apply rawQ.isOpen_preimage.mp
  have eq :
    raw ⁻¹' openEdge e = ({ e } : Set E) ×ˢ (({0} : Set I)ᶜ ∩ ({ 1 } : Set I)ᶜ) := by
    ext ⟨f, t⟩; exact edge_mem e f t
  rw [eq]
  exact
    (isOpen_discrete _).prod
      (isClosed_singleton.isOpen_compl.inter isClosed_singleton.isOpen_compl)

lemma tree_cover : IsQuotientCoveringMap forget F where
  __ := forgetQ
  continuous_const_smul := treeLeftC.continuous_const_smul
  apply_eq_iff_mem_orbit := (same_fibre ..)
  disjoint
    x := by
    rcases nodes_or_edge x with ⟨v, rfl⟩ | ⟨e, s, s0, s1, rfl⟩
    · let U : Set Tree := {y | 1 / 2 < weight v y}
      have op : IsOpen U := isOpen_lt continuous_const (weightC v)
      refine
        ⟨U,
          op.mem_nhds
            (by
              change (1 : ℝ) / 2 < weight v (node v); rw [weight_node]
              simp [cornerWeight]; norm_num),
          ?_⟩
      rintro g ⟨y, ⟨z, hz, rfl⟩, hy⟩; by_contra ne
      have dif : move g v ≠ v := fun e ↦
        ne
          (mul_right_cancel (b := v.1)
            (show g * v.1 = 1 * v.1 from (congrArg Prod.fst e).trans (one_mul _).symm))
      have bound := weight_sum dif (g • z); rw [weight_left] at bound
      change 1 / 2 < weight v z at hz; change 1 / 2 < weight v (g • z) at hy; linarith
    · refine ⟨openEdge e, (open_edge e).mem_nhds ((edge_mem ..).mpr ⟨rfl, s0, s1⟩), ?_⟩
      rintro g ⟨_, ⟨z, hz, rfl⟩, hg⟩; obtain ⟨f, t, rfl⟩ := on_segment z
      have w : f = e := ((edge_mem ..).mp hz).1; subst e
      change g • segment f t ∈ openEdge f at hg; rw [left_at] at hg
      have eq : g * f.1 = f.1 := congrArg Prod.fst ((edge_mem ..).mp hg).1
      exact mul_right_cancel (eq.trans (one_mul _).symm)

private def railPath (g : F) (b : Bool) : Path (node (g, b)) (node (g * letter b, b)) :=
  ⟨⟨_, segment_cont (g, some b)⟩, (rail_ends ..).1, (rail_ends ..).2⟩

private def bridgePath (g : F) : Path (node (g, false)) (node (g, true)) :=
  ⟨⟨_, segment_cont (g, none)⟩, (bridge_ends ..).1, (bridge_ends ..).2⟩

private lemma cross (g : F) (a b : Bool) : Joined (node (g, a)) (node (g, b)) := by
  cases a <;> cases b
  · exact Joined.refl _
  · exact ⟨bridgePath _⟩
  · exact ⟨(bridgePath _).symm⟩
  · exact Joined.refl _

private lemma accessible (g : F) : Joined (node (1, false)) (node (g, false)) := by
  let H : Subgroup F :=
    { carrier := {s : F | Joined (node (1, false)) (node (s, false))},
      one_mem' := Joined.refl _,
      mul_mem' := by
        intro s t hs ht; have p := ht.map (continuous_const_smul s)
        rw [left_node, left_node, mul_one] at p; exact hs.trans p,
      inv_mem' := by
        intro s hs; have p := hs.symm.map (continuous_const_smul s⁻¹)
        rw [left_node, left_node, inv_mul_cancel, mul_one] at p; exact p }
  have full : H = ⊤ := by
    apply top_unique; rw [← FreeGroup.closure_range_of Bool]
    apply (Subgroup.closure_le H).mpr; rintro _ ⟨b, rfl⟩
    exact
      (cross 1 false b).trans
        (Joined.trans ⟨railPath 1 b⟩ ((cross _ b false).trans (by rw [one_mul])))
  change g ∈ H; rw [full]; exact Subgroup.mem_top g

instance treePC : PathConnectedSpace Tree := by
  have go (x : Tree) : Joined (node (1, false)) x := by
    obtain ⟨e, t, rfl⟩ := on_segment x
    let p : Path (segment e 0) (segment e 1) := ⟨⟨_, segment_cont e⟩, rfl, rfl⟩
    exact
      ((accessible (start e).1).trans (cross _ false (start e).2)).trans
        ⟨(p.subpath 0 t).cast (start_at _).symm rfl⟩
  exact ⟨⟨node (1, false)⟩, fun x y ↦ (go x).symm.trans (go y)⟩

private def cut (a : ℝ) :=
  {p : Dumbbell | p.val.1 ≠ (a : T)}

private lemma cutOpen (a : ℝ) : IsOpen (cut a) :=
  isOpen_ne_fun (continuous_fst.comp continuous_subtype_val) continuous_const

private def angle (a : ℝ) (x : T) : ℝ :=
  (AddCircle.equivIco 1 a x).val

private lemma angle_coe (a : ℝ) (x : T) : (angle a x : T) = x :=
  AddCircle.coe_equivIco

private lemma good_cut (x : T) : ∃ a : ℝ, a < 0 ∧ 0 < a + 1 ∧ x ≠ (a : T) := by
  let a : ℝ := -(1 / 2); let b : ℝ := -(1 / 3)
  by_cases h : x = (a : T)
  · refine ⟨b, by norm_num [b], by norm_num [b], ?_⟩; rw [h]; intro e
    have bad : a = b :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 1) (a := -1) (by norm_num [a])
            (by norm_num [b])).mp
        e
    norm_num [a, b] at bad
  · exact ⟨a, by norm_num [a], by norm_num [a], h⟩

private lemma cut_contract (a : ℝ) (ha : a < 0) (hb : 0 < a + 1) :
    ContractibleSpace (cut a) := by
  have az : angle a 0 = 0 :=
    AddCircle.equivIco_coe_of_mem (show (0 : ℝ) ∈ Ico a (a + 1) from ⟨ha.le, hb⟩)
  have ne0 : (0 : T) ≠ (a : T) := fun e ↦
    ha.ne
      ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 1) (a := a) (x := a) (y := 0)
            ⟨le_rfl, by linarith⟩ ⟨ha.le, hb⟩).mp
        e.symm)
  let A (z : cut a) := angle a z.val.val.1
  have cbase : Continuous (fun z : cut a ↦ z.val.val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  have cA : Continuous A :=
    continuous_iff_continuousAt.mpr fun z ↦
      continuousAt_subtype_val.comp
        ((AddCircle.continuousAt_equivIco 1 a z.property).comp (f := fun z : cut a ↦
          z.val.val.1) cbase.continuousAt)
  have hA (z : cut a) : A z ∈ Ioo a (a + 1) := by
    have H := (AddCircle.equivIco 1 a z.val.val.1).property
    refine ⟨lt_of_le_of_ne H.1 ?_, H.2⟩; intro e; apply z.property
    exact (angle_coe a _).symm.trans (congrArg (fun v : ℝ ↦ (v : T)) e.symm)
  let q (p : I × (cut a)) := p.1.val * A p.2
  have mem (p : I × (cut a)) : q p ∈ Ioo a (a + 1) := by
    have H :=
      (convex_Ioo (𝕜 := ℝ) a (a + 1)) (show (0 : ℝ) ∈ Ioo a (a + 1) from ⟨ha, hb⟩)
        (hA p.2) (sub_nonneg.mpr p.1.property.2) p.1.property.1
        (sub_add_cancel 1 p.1.val)
    simpa [q, smul_eq_mul] using H
  let H (p : I × (cut a)) : cut a :=
    ⟨⟨((q p : T), p.2.val.val.2), by
        rcases p.2.val.property with e | e
        · left; change ((p.1.val * angle a p.2.val.val.1 : ℝ) : T) = 0
          rw [e, az, mul_zero]; rfl
        · exact Or.inr e⟩,
      by
      change (q p : T) ≠ (a : T); intro e
      exact
        (mem p).1.ne'
          ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 1) (a := a)
                ⟨(mem p).1.le, (mem p).2⟩ ⟨le_rfl, by linarith⟩).mp
            e)⟩
  let f : C(cut a, I) :=
    ⟨fun z ↦ z.val.val.2,
      continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)⟩
  let j : C(I, cut a) := ⟨fun u ↦ ⟨baseBridge u, ne0⟩, cBridge.subtype_mk _⟩
  let e : ContinuousMap.HomotopyEquiv (cut a) I :=
    ⟨f, j,
      ⟨{ toFun := H,
          continuous_toFun := by
            apply Continuous.subtype_mk
            apply Continuous.subtype_mk; apply Continuous.prodMk
            · exact (AddCircle.continuous_mk' 1).comp
                ((continuous_subtype_val.comp continuous_fst).mul (cA.comp continuous_snd))
            · exact f.continuous.comp continuous_snd,
          map_zero_left := by
            intro z; apply Subtype.ext; apply Subtype.ext
            refine Prod.ext ?_ (by rfl); change (((0 : ℝ) * A z : ℝ) : T) = 0
            rw [zero_mul]; rfl,
          map_one_left := by
            intro z; apply Subtype.ext; apply Subtype.ext
            refine Prod.ext ?_ (by rfl); change (((1 : ℝ) * A z : ℝ) : T) = _
            rw [one_mul]; exact angle_coe .. }⟩,
      ContinuousMap.Homotopic.refl _⟩
  let _ : ContractibleSpace I :=
    (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  exact e.contractibleSpace

instance dumbbellSemilocal : SemilocallySimplyConnectedSpace Dumbbell where
  exists_mem_nhds
    x := by
    obtain ⟨a, ha, hb, e⟩ := good_cut x.val.1; let _ := cut_contract a ha hb
    refine ⟨cut a, (cutOpen _).mem_nhds e, ?_⟩; intro p hp
    let q : Path (⟨x, e⟩ : cut a) ⟨x, e⟩ :=
      ⟨⟨fun t ↦ ⟨p t, hp t⟩, p.continuous.subtype_mk _⟩, Subtype.ext p.source,
        Subtype.ext p.target⟩
    exact
      (SimplyConnectedSpace.paths_homotopic q (Path.refl _)).map
        (ContinuousMap.subtypeVal _)

-- Lift the bridge and both rails to the based path universal cover. The free word labels
-- extend these lifts over every edge, compatibly at both vertices. The resulting map from
-- the actual glued tree to the path universal cover is itself a covering.
instance treeSC : SimplyConnectedSpace Tree := by
  let U := UniversalCover (joint false); let p : U → Dumbbell := UniversalCover.proj
  let hp : IsCoveringMap p := UniversalCover.isCoveringMap_proj
  let o : U := UniversalCover.basepoint _
  have po : p o = joint false := UniversalCover.proj_basepoint _
  let c : C(I, U) := hp.liftPath ⟨baseBridge, cBridge⟩ o po.symm
  have pc (t : I) : p (c t) = baseBridge t := congrFun (hp.liftPath_lifts ..) t
  let v (b : Bool) := c (tip b); have pv (b : Bool) : p (v b) = joint b := pc _
  let r (b : Bool) : C(I, U) := hp.liftPath ⟨pos (some b), posC _⟩ (v b) (pv b).symm
  have pr (b : Bool) (t : I) : p (r b t) = pos (some b) t :=
    congrFun (hp.liftPath_lifts ..) t
  have r0 (b : Bool) : r b 0 = v b := hp.liftPath_zero ..
  have ends (b : Bool) : p (v b) = p (r b 1) :=
    (pv b).trans ((pos1 (1, some b)).symm.trans (pr b 1).symm)
  choose d hd using fun b ↦ hp.exists_deck_smul_eq (ends b)
  let ρ : F →* deck p := FreeGroup.lift d
  let atV (u : V) := ρ u.1 • v u.2
  let liftE (e : E) : C(I, U) :=
    match e.2 with
    | none => ⟨fun t ↦ ρ e.1 • c t, (continuous_const_smul _).comp c.continuous⟩
    | some b => ⟨fun t ↦ ρ e.1 • r b t, (continuous_const_smul _).comp (r b).continuous⟩
  have s (e : E) : liftE e 0 = atV (start e) := by
    rcases e with ⟨w, _ | b⟩
    · rfl
    · exact congrArg (fun x : U ↦ ρ w • x) (r0 b)
  have f (e : E) : liftE e 1 = atV (finish e) := by
    rcases e with ⟨w, _ | b⟩
    · rfl
    · change ρ w • r b 1 = ρ (w * letter b) • v b
      rw [map_mul, mul_smul, show ρ (letter b) = d b by simp [ρ], hd]
  let L := paste (fun e ↦ (liftE e : I → U)) atV s f
  have cL : Continuous L := paste_cont _ _ s f (fun e ↦ (liftE e).continuous)
  have eL : p ∘ L = forget := by
    funext x; obtain ⟨⟨w, _ | b⟩, t, rfl⟩ := on_segment x
    · exact (deck.proj_smul _ _).trans (pc _)
    · exact (deck.proj_smul _ _).trans (pr _ _)
  have Q : IsCoveringMap L :=
    hp.of_comp_of_locallyConnectedSpace (eL ▸ tree_cover.isCoveringMap) cL
  exact
    Q.isHomeomorph_of_pathConnectedSpace.homeomorph.toHomotopyEquiv.simplyConnectedSpace

/-! ## Reflection across the bridge and the split incidence graph -/
private def mirrorNode (v : V) :=
  (swap v.1, !v.2)

private def mirrorEdge : E → I → Tree
  | (g, none), t => bridge (swap g) (unitInterval.symm t)
  | (g, some b), t => railEdge (swap g) (!b) t

private lemma ms (e : E) : mirrorEdge e 0 = node (mirrorNode (start e)) := by
  rcases e with ⟨g, _ | b⟩
  · change bridge (swap g) (unitInterval.symm 0) = node (swap g, true)
    rw [unitInterval.symm_zero]; exact (bridge_ends _).2
  · exact (rail_ends ..).1

private lemma mf (e : E) : mirrorEdge e 1 = node (mirrorNode (finish e)) := by
  rcases e with ⟨g, _ | b⟩
  · change bridge (swap g) (unitInterval.symm 1) = node (swap g, false)
    rw [unitInterval.symm_one]; exact (bridge_ends _).1
  · apply ((rail_ends ..).2).trans; apply congrArg node
    change (_, _) = (swap (g * letter b), !b); rw [map_mul, swap_letter]

def mirror :=
  paste mirrorEdge (node ∘ mirrorNode) ms mf

lemma mirror_rail (g : F) (b : Bool) (t : I) :
    mirror (railEdge g b t) = railEdge (swap g) (!b) t := by rfl

lemma mirror_bridge (g : F) (t : I) :
    mirror (bridge g t) = bridge (swap g) (unitInterval.symm t) := by rfl

lemma mirror_cont : Continuous mirror :=
  paste_cont _ _ ms mf
    (by
      rintro ⟨g, _ | b⟩
      · exact (segment_cont _).comp unitInterval.continuous_symm
      · exact segment_cont _)

private lemma swap2 (g : F) : swap (swap g) = g := by
  have e := perm_add 1 1 g
  rw [perm_even (by decide : (1 + 1 : ℤ) % 2 = 0),
    perm_odd (by decide : (1 : ℤ) % 2 ≠ 0), perm_odd (by decide : (1 : ℤ) % 2 ≠ 0)] at e
  exact e.symm

lemma mirror_twice (x : Tree) : mirror (mirror x) = x := by
  obtain ⟨⟨g, _ | b⟩, t, rfl⟩ := on_segment x
  · change mirror (mirror (bridge g t)) = _
    rw [mirror_bridge, mirror_bridge, swap2, unitInterval.symm_symm]; rfl
  · change mirror (mirror (railEdge g b t)) = _
    rw [mirror_rail, mirror_rail, swap2, Bool.not_not]; rfl

private lemma mirror_left (g : F) (x : Tree) : mirror (g • x) = swap g • mirror x := by
  obtain ⟨⟨w, _ | b⟩, t, rfl⟩ := on_segment x
  · change
      bridge (swap (g * w)) (unitInterval.symm t) =
        bridge (swap g * swap w) (unitInterval.symm t)
    rw [map_mul]
  · change railEdge (swap (g * w)) (!b) t = railEdge (swap g * swap w) (!b) t
    rw [map_mul]

def treeTurn (n : ℤ) (x : Tree) :=
  if n % 2 = 0 then x else mirror x

lemma treeTurn_add (n k : ℤ) (x : Tree) :
    treeTurn (n + k) x = treeTurn n (treeTurn k x) := by
  unfold treeTurn
  split_ifs <;>
    first
    | rfl
    | exact (mirror_twice _).symm
    | omega

lemma treeTurn_left (n : ℤ) (g : F) (x : Tree) :
    treeTurn n (g • x) = permute n g • treeTurn n x := by
  unfold treeTurn
  split_ifs with h
  · rw [perm_even h]
  · rw [perm_odd h]; exact mirror_left ..

lemma treeTurn_cont (n : ℤ) : Continuous (treeTurn n) := by
  unfold treeTurn; split_ifs
  · exact continuous_id
  · exact mirror_cont

lemma treeTurn_even {n : ℤ} (h : n % 2 = 0) (x : Tree) : treeTurn n x = x := by
  simp [treeTurn, h]

lemma treeTurn_odd {n : ℤ} (h : n % 2 ≠ 0) (x : Tree) : treeTurn n x = mirror x := by
  simp [treeTurn, h]

def reflectD (p : Dumbbell) : Dumbbell :=
  ⟨(p.val.1, unitInterval.symm p.val.2), by
    rcases p.property with h | h | h
    · exact .inl h
    · exact .inr (.inr ((congrArg unitInterval.symm h).trans unitInterval.symm_zero))
    · exact .inr (.inl ((congrArg unitInterval.symm h).trans unitInterval.symm_one))⟩

lemma mirror_over (x : Tree) : forget (mirror x) = reflectD (forget x) := by
  obtain ⟨⟨w, _ | b⟩, t, rfl⟩ := on_segment x
  · rfl
  · exact Subtype.ext (Prod.ext rfl (tip_flip b).symm)

lemma reflect_bridge (t : I) :
    reflectD (baseBridge t) = baseBridge (unitInterval.symm t) := by rfl

lemma reflect_rail (b : Bool) (z : T) : reflectD (baseRail b z) = baseRail (!b) z :=
  Subtype.ext (Prod.ext rfl (tip_flip b))

lemma reflect_twice (x : Dumbbell) : reflectD (reflectD x) = x :=
  Subtype.ext (Prod.ext rfl (unitInterval.symm_symm _))

lemma reflect_cont : Continuous reflectD :=
  (continuous_fst.comp continuous_subtype_val |>.prodMk
        (unitInterval.continuous_symm.comp
          (continuous_snd.comp continuous_subtype_val))).subtype_mk
    _

lemma bridge_under (g : F) (t : I) : forget (bridge g t) = baseBridge t := by rfl

lemma rail_under (g : F) (b : Bool) (t : I) :
    forget (railEdge g b t) = baseRail b (t.val : T) := by rfl

lemma base_repr (x : Dumbbell) : (∃ t, baseBridge t = x) ∨ ∃ b z, baseRail b z = x := by
  obtain ⟨⟨_ | b, t⟩, rfl⟩ := posQ.surjective x
  · exact .inl ⟨t, rfl⟩
  · exact .inr ⟨b, _, rfl⟩

lemma base_bridge_cont : Continuous baseBridge :=
  cBridge

lemma base_rail_cont (b : Bool) : Continuous (baseRail b) :=
  cRail b

lemma base_bridge_inj : Injective baseBridge := fun _ _ e ↦
  congrArg (fun x : Dumbbell ↦ x.val.2) e

lemma base_rail_inj {a b : Bool} {z w : T} (h : baseRail a z = baseRail b w) :
    a = b ∧ z = w :=
  ⟨tip_inj (congrArg (fun x : Dumbbell ↦ x.val.2) h),
    congrArg (fun x : Dumbbell ↦ x.val.1) h⟩

lemma base_corner (b : Bool) (t : I) (z : T) :
    baseBridge t = baseRail b z ↔ t = (if b then 1 else 0) ∧ z = 0 := by
  have e : tip b = (if b then 1 else 0) := by cases b <;> rfl
  rw [← e]
  exact
    ⟨fun h ↦
      ⟨congrArg (fun x : Dumbbell ↦ x.val.2) h,
        (congrArg (fun x : Dumbbell ↦ x.val.1) h).symm⟩,
      by rintro ⟨rfl, rfl⟩; rfl⟩

lemma collapsed_cayley_tree : (SimpleGraph.mulCayley (range letter)).IsTree :=
  (FreeGroupBasis.ofFreeGroup Bool).isTree_mulCayley

-- Count actual edge copies, not just the different sheets over a marked point.
private def incident (v : V) :=
  {e : E | start e = v ∨ finish e = v}

private def spokes (g : F) (b : Bool) : Fin 3 → E :=
  ![(g, none), (g, some b), (g * (letter b)⁻¹, some b)]

private lemma incoming_ne (g : F) (b : Bool) : g * (letter b)⁻¹ ≠ g := by
  intro e
  have hinv : (letter b)⁻¹ = 1 := mul_left_cancel (e.trans (mul_one _).symm)
  exact letters_ne_one b (inv_eq_one.mp hinv)

private def spokeEquiv (g : F) (b : Bool) : Fin 3 ≃ incident (g, b) := by
  have hm (i : Fin 3) : spokes g b i ∈ incident (g, b) := by
    fin_cases i
    · cases b
      · exact .inl rfl
      · exact .inr rfl
    · exact .inl rfl
    · exact .inr (Prod.ext (inv_mul_cancel_right ..) rfl)
  let f (i : Fin 3) : incident (g, b) := ⟨spokes g b i, hm i⟩
  apply Equiv.ofBijective f; constructor
  · intro u v e; have h := congrArg Subtype.val e
    change spokes g b u = spokes g b v at h
    fin_cases u <;> fin_cases v <;>
      first
      | rfl
      | exact (incoming_ne g b (congrArg Prod.fst h)).elim
      | exact (incoming_ne g b (congrArg Prod.fst h).symm).elim
      | cases congrArg Prod.snd h
  · rintro ⟨⟨w, _ | c⟩, v⟩
    · have eq : w = g :=
        v.elim (fun e ↦ congrArg Prod.fst e) (fun e ↦ congrArg Prod.fst e)
      subst w; exact ⟨0, rfl⟩
    · rcases v with v | v
      · change (w, c) = (g, b) at v; obtain ⟨rfl, rfl⟩ := Prod.mk.inj v; exact ⟨1, rfl⟩
      · change (w * letter c, c) = (g, b) at v; obtain ⟨rfl, rfl⟩ := Prod.mk.inj v
        exact ⟨2, Subtype.ext (Prod.ext (mul_inv_cancel_right ..) rfl)⟩

/-- **Every vertex of the split Cayley tree meets exactly three edges.**

Label the endpoints of each bridge by a word $g$ in the free group on two letters and a
colour. From $(g,i)$ a rail of colour $i$ runs to $(g x_i,i)$. Exactly three edge copies have
the given vertex as an endpoint: its bridge, the outgoing rail and the incoming rail.

Source: Derived here for the computation for the space $X$ posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 21, printed p. 81. -/
lemma trivalent (g : F) (b : Bool) :
    Nat.card {e : E // segment e 0 = node (g, b) ∨ segment e 1 = node (g, b)} = 3 := by
  have eq :
    {e : E | segment e 0 = node (g, b) ∨ segment e 1 = node (g, b)} = incident (g, b) := by
    ext e
    change
      (segment e 0 = node (g, b) ∨ segment e 1 = node (g, b)) ↔
        start e = (g, b) ∨ finish e = (g, b)
    rw [start_at, finish_at, node_inj.eq_iff, node_inj.eq_iff]
  change
    Nat.card (Set.Elem {e : E | segment e 0 = node (g, b) ∨ segment e 1 = node (g, b)}) =
      3
  rw [eq, Nat.card_congr (spokeEquiv g b).symm]; simp

lemma contracted_edges (g k : F) :
    (SimpleGraph.mulCayley (range letter)).Adj g k ↔
      ∃ b, k = g * letter b ∨ g = k * letter b := by
  rw [SimpleGraph.mulCayley_adj']; constructor
  · rintro ⟨_, _, ⟨b, rfl⟩, e⟩; exact ⟨b, e.imp Eq.symm id⟩
  · rintro ⟨b, e⟩; refine ⟨?_, letter b, ⟨b, rfl⟩, e.imp Eq.symm id⟩; rintro rfl
    rcases e with e | e <;>
      exact letters_ne_one b (mul_left_cancel (e.symm.trans (mul_one _).symm))


-- Splitting vertices does not create cycles. Insert one extra free letter for each bridge;
-- erasing it recovers the old word, and the remaining endpoint colour is still distinguishable.
def incidence : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e : E,
    (start e = u ∧ finish e = v) ∨ (start e = v ∧ finish e = u)
  symm := ⟨fun _ _ ⟨ne, e, he⟩ ↦ ⟨ne.symm, e, he.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma goBridge (g : F) : incidence.Reachable (g, false) (g, true) :=
  SimpleGraph.Adj.reachable (G := incidence) ⟨by simp, (g, none), .inl ⟨rfl, rfl⟩⟩

private lemma goRail (g : F) (b : Bool) : incidence.Reachable (g, b) (g * letter b, b) := by
  apply SimpleGraph.Adj.reachable
  refine ⟨?_, (g, some b), .inl ⟨rfl, rfl⟩⟩
  intro e
  exact letters_ne_one b (mul_left_cancel ((congrArg Prod.fst e).symm.trans (mul_one _).symm))

private lemma goCross (g : F) (a b : Bool) : incidence.Reachable (g, a) (g, b) := by
  cases a <;> cases b
  · exact .refl _
  · exact goBridge _
  · exact (goBridge _).symm
  · exact .refl _

private lemma goAdj {g k : F} (e : (SimpleGraph.mulCayley (range letter)).Adj g k)
    (a b : Bool) : incidence.Reachable (g, a) (k, b) := by
  obtain ⟨j, h | h⟩ := (contracted_edges ..).mp e
  · subst k; exact (goCross g a j).trans ((goRail g j).trans (goCross _ j b))
  · subst g; exact (goCross _ a j).trans ((goRail k j).symm.trans (goCross _ j b))

private lemma incidenceConnected : incidence.Connected := by
  constructor
  rintro ⟨g,a⟩ ⟨k,b⟩
  obtain ⟨p⟩ := collapsed_cayley_tree.connected g k
  induction p with
  | nil => exact goCross _ _ _
  | cons e p ih => exact (goAdj e a a).trans ih

private abbrev Wide := FreeGroup (Option Bool)
private def expand : F →* Wide := FreeGroup.lift fun b ↦
  if b then FreeGroup.of none * FreeGroup.of (some true) * (FreeGroup.of none)⁻¹
  else FreeGroup.of (some false)
private def erase : Wide →* F := FreeGroup.lift (Option.elim' 1 letter)
private lemma erase_expand (g : F) : erase (expand g) = g := by
  have eq : erase.comp expand = MonoidHom.id F := by
    apply FreeGroup.ext_hom; intro b; cases b <;> simp [erase, expand]
  exact DFunLike.congr_fun eq g
private def vertexWord (v : V) : Wide := expand v.1 * (if v.2 then FreeGroup.of none else 1)
private lemma erase_word (v : V) : erase (vertexWord v) = v.1 := by
  rcases v with ⟨g, b⟩
  have forget_t : erase (FreeGroup.of none) = 1 := by simp [erase]
  cases b <;> simp [vertexWord, erase_expand, forget_t]
private lemma vertexWord_inj : Injective vertexWord := by
  rintro ⟨g,b⟩ ⟨k,d⟩ e
  obtain rfl : g = k := (erase_word _).symm.trans ((congrArg erase e).trans (erase_word _))
  change expand g * _ = expand g * _ at e
  have he := mul_left_cancel e
  cases b <;> cases d <;> first
    | rfl
    | exact (FreeGroup.of_ne_one none he).elim
    | exact (FreeGroup.of_ne_one none he.symm).elim

private lemma edgeWord (e : E) :
    vertexWord (finish e) = vertexWord (start e) * FreeGroup.of e.2 := by
  rcases e with ⟨g, _ | b⟩
  · simp [vertexWord, start, finish]
  · cases b <;> simp [vertexWord, start, finish, expand, mul_assoc]

/-- **Splitting the free Cayley vertices along the two rail colours gives a tree.**

Replace each vertex of the rank-two free Cayley graph by two vertices joined by a bridge.
Attach the two ends of each rail to the new vertices of its own colour. The resulting
undirected incidence graph is connected and acyclic.

Source: Derived here for the computation for the space $X$ posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 21, printed p. 81. -/
theorem incidence_tree : incidence.IsTree := by
  let H := SimpleGraph.mulCayley (range (FreeGroup.of : Option Bool → Wide))
  let f : incidence →g H := {
    toFun := vertexWord
    map_rel' := by
      rintro u v ⟨ne, e, he⟩
      apply (SimpleGraph.mulCayley_adj' ..).mpr
      refine ⟨fun h ↦ ne (vertexWord_inj h), FreeGroup.of e.2, mem_range_self _, ?_⟩
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .inl (edgeWord e).symm
      · exact .inr (edgeWord e) }
  have ht : H.IsTree := (FreeGroupBasis.ofFreeGroup (Option Bool)).isTree_mulCayley
  exact ⟨incidenceConnected, ht.isAcyclic.comap f vertexWord_inj⟩

end MobiusTorusLongitude
