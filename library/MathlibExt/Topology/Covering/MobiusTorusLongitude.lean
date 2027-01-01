/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.LongitudeTree
public import MathlibExt.Topology.Convenient.QuotientProduct
public import Mathlib.Tactic

/-!
# A Möbius band attached along a torus longitude

The base is the actual quotient of the disjoint union by the attaching homeomorphism. The
universal cover is a real line times the graph obtained by splitting each free Cayley vertex
into the two ends of a bridge. Free-word and integer-height coordinates describe the full deck
action and the lifts of the geometric generators. This is the space $X$ in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §1.3, Exercise 21,
printed p. 81, not the separate attachment to the projective plane.
-/

public section

noncomputable section
open Function Set Topology Multiplicative MobiusTorusLongitude
namespace MobiusTorusLongitude
local notation "letter" => (FreeGroup.of : Bool → FreeGroup Bool)
local notation "T" => UnitAddCircle
local notation "I" => unitInterval
local notation "F" => FreeGroup Bool
local notation "C₂" => Multiplicative (ZMod 2)
local notation "BS" => MetaMathlibExt.BaumslagSolitar 2 2

def half : T :=
  ((1 / 2 : ℝ) : T)

private lemma double_half : half + half = 0 := by
  rw [half, ← AddCircle.coe_add, show (1 : ℝ) / 2 + 1 / 2 = 1 by ring]
  exact AddCircle.coe_period _

private def switchD (p : T × Dumbbell) :=
  (p.1 + half, reflectD p.2)

private def switchI (p : T × I) :=
  (p.1 + half, unitInterval.symm p.2)

@[instance_reducible]
private def twoAction {A : Type*} (s : A → A) (hs : Involutive s) : MulAction C₂ A where
  smul g x := if g.toAdd = 0 then x else s x
  one_smul x := by change (if (0 : ZMod 2) = 0 then _ else _) = _; simp
  mul_smul g h x := by
    change
      (if g.toAdd + h.toAdd = 0 then x else s x) =
        (if g.toAdd = 0 then (if h.toAdd = 0 then x else s x)
        else s (if h.toAdd = 0 then x else s x))
    generalize g.toAdd = u; generalize h.toAdd = v
    fin_cases u <;> fin_cases v <;>
      first
      | rfl
      | exact (hs x).symm

@[instance_reducible]
def dAct :=
  twoAction switchD
    (fun p ↦
      Prod.ext (by change p.1 + half + half = p.1; rw [add_assoc, double_half, add_zero])
        (reflect_twice _))

@[instance_reducible]
def iAct :=
  twoAction switchI
    (fun p ↦
      Prod.ext (by change p.1 + half + half = p.1; rw [add_assoc, double_half, add_zero])
        (unitInterval.symm_symm _))

local instance actD : MulAction C₂ (T × Dumbbell) := by exact dAct

local instance actI : MulAction C₂ (T × I) := by exact iAct

private lemma doubled {A : Type*} (s : A → A) (hs : Involutive s) (x y : A) :
    @Quotient.mk _ (@MulAction.orbitRel C₂ A _ (twoAction s hs)) x = Quotient.mk _ y ↔
      x = y ∨ x = s y := by
  rw [Quotient.eq]; change (∃ g : C₂, (if g.toAdd = 0 then y else s y) = x) ↔ _
  constructor
  · rintro ⟨g, h⟩; split_ifs at h
    · exact .inl h.symm
    · exact .inr h.symm
  · rintro (rfl | rfl)
    · exact ⟨1, ite_eq_left rfl⟩
    · exact ⟨ofAdd 1, ite_eq_right (by decide)⟩

local instance contD : ContinuousConstSMul C₂ (T × Dumbbell) :=
  ⟨fun g ↦ by
    change Continuous (fun x : T × Dumbbell ↦ if g.toAdd = 0 then x else switchD x)
    split_ifs
    · exact continuous_id
    · exact (continuous_fst.add continuous_const).prodMk (reflect_cont.comp continuous_snd)⟩

local instance contI : ContinuousConstSMul C₂ (T × I) :=
  ⟨fun g ↦ by
    change Continuous (fun x : T × I ↦ if g.toAdd = 0 then x else switchI x)
    split_ifs
    · exact continuous_id
    · exact (continuous_fst.add continuous_const).prodMk
        (unitInterval.continuous_symm.comp continuous_snd)⟩

instance dumbbellCompact : CompactSpace Dumbbell :=
  isCompact_iff_compactSpace.mp
    ((isClosed_eq continuous_fst continuous_const).union
        ((isClosed_eq continuous_snd continuous_const).union
          (isClosed_eq continuous_snd continuous_const))).isCompact

abbrev Fold :=
  MulAction.orbitRel.Quotient C₂ (T × Dumbbell)

abbrev Band :=
  MulAction.orbitRel.Quotient C₂ (T × I)

def folded (v : T) (x : Dumbbell) : Fold :=
  Quotient.mk _ (v, x)

def strip (v : T) (t : I) : Band :=
  Quotient.mk _ (v, t)

def rim (v : T) :=
  strip v 0

lemma fold_eq (u v : T) (x y : Dumbbell) :
    folded u x = folded v y ↔ (u = v ∧ x = y) ∨ (u = v + half ∧ x = reflectD y) := by
  have inv : Involutive switchD := fun p ↦
    Prod.ext (by change p.1 + half + half = p.1; rw [add_assoc, double_half, add_zero])
      (reflect_twice _)
  exact (doubled switchD inv (u, x) (v, y)).trans (by simp [switchD, Prod.mk.injEq])

lemma strip_eq (u v : T) (t s : I) :
    strip u t = strip v s ↔ (u = v ∧ t = s) ∨ (u = v + half ∧ t = unitInterval.symm s) := by
  have inv : Involutive switchI := fun p ↦
    Prod.ext (by change p.1 + half + half = p.1; rw [add_assoc, double_half, add_zero])
      (unitInterval.symm_symm _)
  exact (doubled switchI inv (u, t) (v, s)).trans (by simp [switchI, Prod.mk.injEq])

private lemma rim_inj : Injective rim := by
  intro u v e
  rcases (strip_eq ..).mp e with ⟨e, _⟩ | ⟨_, e⟩
  · exact e
  · exact (zero_ne_one (congrArg Subtype.val (e.trans unitInterval.symm_zero))).elim

variable (h : T ≃ₜ T)

def attachRel (x y : (T × T) ⊕ Band) : Prop :=
  ∃ c : T, x = .inr (rim c) ∧ y = .inl (h c, 0)

abbrev Space :=
  Quot (attachRel h)

def torusIn (p : T × T) : Space h :=
  Quot.mk _ (.inl p)

def bandIn (v : Band) : Space h :=
  Quot.mk _ (.inr v)

lemma seam (c : T) : bandIn h (rim c) = torusIn h (h c, 0) :=
  Quot.sound ⟨c, rfl, rfl⟩

private def torusFold (p : T × T) : Fold :=
  folded (h.symm p.1) (baseRail false p.2)

private def bandFold : Band → Fold :=
  Quotient.lift (fun p : T × I ↦ folded p.1 (baseBridge p.2))
    (by
      rintro ⟨u, t⟩ ⟨v, s⟩ e
      rcases (strip_eq ..).mp (Quotient.sound e) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (fold_eq ..).mpr (.inr ⟨rfl, (reflect_bridge _).symm⟩))

private lemma bandFold_at (u : T) (t : I) :
    bandFold (strip u t) = folded u (baseBridge t) := by rfl

private lemma glue_fold (c : T) : bandFold (rim c) = torusFold h (h c, 0) := by
  unfold torusFold; rw [Homeomorph.symm_apply_apply]
  exact congrArg (folded c) ((base_corner false 0 0).mpr ⟨rfl, rfl⟩)

private def toFold : Space h → Fold :=
  Quot.lift (Sum.elim (torusFold h) bandFold)
    (by rintro x y ⟨c, rfl, rfl⟩; exact glue_fold ..)

private lemma cont_toFold : Continuous (toFold h) := by
  apply continuous_quot_lift; apply continuous_sum_dom.mpr; constructor
  · exact
      continuous_quotient_mk'.comp
        ((h.symm.continuous.comp continuous_fst).prodMk
          ((base_rail_cont _).comp continuous_snd))
  · apply
      (show IsQuotientMap (fun p : T × I ↦ strip p.1 p.2) from
          isQuotientMap_quotient_mk').continuous_iff.mpr
    exact
      (continuous_quotient_mk'.comp
        (continuous_fst.prodMk (base_bridge_cont.comp continuous_snd)))

private lemma same_torus (p q : T × T) (e : torusFold h p = torusFold h q) : p = q := by
  rcases (fold_eq ..).mp e with ⟨a, b⟩ | ⟨_, b⟩
  · exact Prod.ext (h.symm.injective a) (base_rail_inj b).2
  · rw [reflect_rail] at b; cases (base_rail_inj b).1

private lemma same_band (x y : Band) (e : bandFold x = bandFold y) : x = y := by
  obtain ⟨⟨u, t⟩⟩ := x; obtain ⟨⟨v, s⟩⟩ := y; apply (strip_eq ..).mpr
  rcases (fold_eq ..).mp e with ⟨a, b⟩ | ⟨a, b⟩
  · exact .inl ⟨a, base_bridge_inj b⟩
  · rw [reflect_bridge] at b; exact .inr ⟨a, base_bridge_inj b⟩

private lemma torus_band (p : T × T) (x : Band) (e : torusFold h p = bandFold x) :
    ∃ c, x = rim c ∧ p = (h c, 0) := by
  obtain ⟨⟨v, t⟩⟩ := x; rcases (fold_eq ..).mp e with ⟨a, b⟩ | ⟨a, b⟩
  · obtain ⟨ht, hz⟩ := (base_corner false t p.2).mp b.symm
    exact ⟨v, congrArg (strip v) ht, Prod.ext (h.symm_apply_eq.mp a) hz⟩
  · rw [reflect_bridge] at b; obtain ⟨ht, hz⟩ := (base_corner false _ p.2).mp b.symm
    refine
      ⟨v + half, (strip_eq ..).mpr (.inr ⟨?_, ?_⟩), Prod.ext (h.symm_apply_eq.mp a) hz⟩
    · rw [add_assoc, double_half, add_zero]
    · exact (unitInterval.symm_symm _).symm.trans (congrArg unitInterval.symm ht)

private lemma inj_toFold : Injective (toFold h) := by
  rintro ⟨p | x⟩ ⟨q | y⟩ e
  · exact congrArg (torusIn h) (same_torus h p q e)
  · obtain ⟨c, rfl, rfl⟩ := torus_band h p y e; exact (seam h c).symm
  · obtain ⟨c, rfl, rfl⟩ := torus_band h q x e.symm; exact seam h c
  · exact congrArg (bandIn h) (same_band x y e)

private lemma onto_toFold : Surjective (toFold h) := by
  rintro ⟨⟨v, d⟩⟩; rcases base_repr d with ⟨t, rfl⟩ | ⟨b, z, rfl⟩
  · exact ⟨bandIn h (strip v t), rfl⟩
  · cases b
    · refine ⟨torusIn h (h v, z), ?_⟩; change folded (h.symm (h v)) _ = _
      rw [Homeomorph.symm_apply_apply]; rfl
    · refine ⟨torusIn h (h (v + half), z), ?_⟩
      change folded (h.symm (h (v + half))) _ = _; rw [Homeomorph.symm_apply_apply]
      apply (fold_eq ..).mpr; exact .inr ⟨rfl, (reflect_rail true z).symm⟩

instance spaceCompact : CompactSpace (Space h) :=
  inferInstanceAs (CompactSpace (Quot (attachRel h)))

/-- **The torus–Möbius attachment is a quotient of a circle times the dumbbell.**

For any attaching homeomorphism, the torus and Möbius band glued along the specified longitude
are homeomorphic to the quotient of a circle times the dumbbell graph by a half turn on the
circle, together with exchange of the two loops and reversal of the joining interval.

Source: Derived here for the computation for the space $X$ posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 21, printed p. 81. -/
def foldHomeomorph : Space h ≃ₜ Fold :=
  (Equiv.ofBijective (toFold h)
        ⟨inj_toFold h, onto_toFold h⟩).toHomeomorphOfContinuousClosed
    (cont_toFold h) (cont_toFold h).isClosedMap

lemma fold_torus (p : T × T) :
    foldHomeomorph h (torusIn h p) = folded (h.symm p.1) (baseRail false p.2) := by rfl

lemma fold_band (u : T) (t : I) :
    foldHomeomorph h (bandIn h (strip u t)) = folded u (baseBridge t) := by rfl

lemma attaching_iff (p : T × T) (x : Band) :
    torusIn h p = bandIn h x ↔ ∃ c, x = rim c ∧ p = (h c, 0) :=
  ⟨fun e ↦ torus_band h p x (congrArg (toFold h) e), by
    rintro ⟨c, rfl, rfl⟩
    exact (seam h c).symm⟩

/-! ## The covering projection and its translations -/
def phase (s : ℝ) : T :=
  ((s / 2 : ℝ) : T)

private lemma phaseQ : IsOpenQuotientMap phase := by
  let H : ℝ ≃ₜ ℝ := Homeomorph.mulRight₀ ((2 : ℝ)⁻¹) (by norm_num)
  have eq : phase = (fun x : ℝ ↦ (x : T)) ∘ H :=
    funext fun x ↦ congrArg (fun a : ℝ ↦ (a : T)) (div_eq_mul_inv x 2)
  rw [eq]; exact QuotientAddGroup.isOpenQuotientMap_mk.comp H.isOpenQuotientMap

private lemma phase_add (a b : ℝ) : phase (a + b) = phase a + phase b := by
  unfold phase
  rw [add_div, AddCircle.coe_add]

private lemma phase_one : phase 1 = half := rfl

private lemma phase_eq (a b : ℝ) : phase a = phase b ↔ ∃ k : ℤ, a = 2 * (k : ℝ) + b := by
  rw [← sub_eq_zero]; change (↑(a / 2 : ℝ) : T) - (↑(b / 2 : ℝ) : T) = 0 ↔ _
  rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]; constructor
  · rintro ⟨k, e⟩; simp only [zsmul_eq_mul, mul_one] at e; exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, by simp only [zsmul_eq_mul, mul_one]; ring⟩

private lemma phase_shift (n : ℤ) (b : ℝ) :
    phase ((n : ℝ) + b) = if n % 2 = 0 then phase b else phase b + half := by
  by_cases even : n % 2 = 0
  · rw [ite_eq_left even, phase_eq]; refine ⟨n / 2, ?_⟩
    have E : n = 2 * (n / 2) := by omega
    have E' : (n : ℝ) = 2 * ((n / 2 : ℤ) : ℝ) := by exact_mod_cast E
    linarith
  · rw [ite_eq_right even, ← phase_one, ← phase_add, phase_eq]; refine ⟨n / 2, ?_⟩
    have E : n = 2 * (n / 2) + 1 := by omega
    have E' : (n : ℝ) = 2 * ((n / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast E
    linarith

local notation "Up" => ℝ × Tree
def height (d : GroupCoord) : ℤ :=
  d.right.toAdd

lemma height_mul (d e : GroupCoord) : height (d * e) = height d + height e := by rfl

scoped instance coordAction : MulAction GroupCoord Up where
  smul d p := ((height d : ℝ) + p.1, d.left • treeTurn (height d) p.2)
  one_smul p := by
    apply Prod.ext
    · change ((0 : ℤ) : ℝ) + p.1 = _; simp
    · change (1 : F) • treeTurn 0 p.2 = _; rw [treeTurn_even (by decide), one_smul]
  mul_smul d e p := by
    apply Prod.ext
    · change (↑(height (d * e)) : ℝ) + p.1 = (height d : ℝ) + ((height e : ℝ) + p.1)
      rw [height_mul, Int.cast_add, add_assoc]
    · change
        (d * e).left • treeTurn (height (d * e)) p.2 =
          d.left • treeTurn (height d) (e.left • treeTurn (height e) p.2)
      rw [height_mul, treeTurn_add, treeTurn_left, ← mul_smul,
        SemidirectProduct.mul_left, twist_eval]
      rfl

lemma smul_pair (d : GroupCoord) (s : ℝ) (x : Tree) :
    d • (s, x) = ((height d : ℝ) + s, d.left • treeTurn (height d) x) := by rfl

instance coordContinuous : ContinuousConstSMul GroupCoord Up :=
  ⟨fun d ↦
    (continuous_const.add continuous_fst).prodMk
      ((continuous_const_smul d.left).comp ((treeTurn_cont _).comp continuous_snd))⟩

-- Quotient first by free sheet translations and height two, then by the half turn.
private def stage (p : Up) :=
  folded (phase p.1) (forget p.2)

private lemma stageQ : IsQuotientMap stage := by
  let q : T × Dumbbell → Fold := Quotient.mk _
  have H : IsQuotientMap q := isQuotientMap_quotient_mk'
  exact
    H.comp
      ((phaseQ.prodMap
          (IsQuotientCoveringMap.isOpenQuotientMap forget F tree_cover)).isQuotientMap)

private lemma stage_smul (d : GroupCoord) (x : Up) : stage (d • x) = stage x := by
  change
    folded (phase ((height d : ℝ) + x.1)) (forget (d.left • treeTurn (height d) x.2)) =
      _
  rw [tree_cover.map_smul, phase_shift]; by_cases e : height d % 2 = 0
  · rw [ite_eq_left e, treeTurn_even e]; rfl
  · rw [ite_eq_right e, treeTurn_odd e, mirror_over]
    exact (fold_eq ..).mpr (.inr ⟨rfl, rfl⟩)

private lemma stage_same (x y : Up) : stage x = stage y ↔ ∃ d : GroupCoord, d • y = x := by
  constructor
  · intro e; rcases (fold_eq ..).mp e with ⟨es, et⟩ | ⟨es, et⟩
    · obtain ⟨k, hk⟩ := (phase_eq ..).mp es
      obtain ⟨g, hg⟩ := tree_cover.apply_eq_iff_mem_orbit.mp et
      refine ⟨⟨g, ofAdd (2 * k)⟩, Prod.ext ?_ ?_⟩
      · change ((2 * k : ℤ) : ℝ) + y.1 = x.1; push_cast; exact hk.symm
      · change g • treeTurn (2 * k) y.2 = x.2; rw [treeTurn_even (by omega)]; exact hg
    · have ep : phase x.1 = phase (y.1 + 1) := es.trans (phase_add y.1 1).symm
      obtain ⟨k, hk⟩ := (phase_eq ..).mp ep
      obtain ⟨g, hg⟩ :=
        tree_cover.apply_eq_iff_mem_orbit.mp (et.trans (mirror_over y.2).symm)
      refine ⟨⟨g, ofAdd (2 * k + 1)⟩, Prod.ext ?_ ?_⟩
      · change ((2 * k + 1 : ℤ) : ℝ) + y.1 = x.1; push_cast; linarith
      · change g • treeTurn (2 * k + 1) y.2 = x.2; rw [treeTurn_odd (by omega)]; exact hg
  · rintro ⟨g, rfl⟩; exact stage_smul ..

private lemma stageCover : IsQuotientCoveringMap stage GroupCoord where
  __ := stageQ
  continuous_const_smul := coordContinuous.continuous_const_smul
  apply_eq_iff_mem_orbit := stage_same ..
  disjoint
    x := by
    obtain ⟨U, hU, dis⟩ := tree_cover.disjoint x.2
    let V := Ioo (x.1 - 1 / 3) (x.1 + 1 / 3)
    have hv : V ∈ 𝓝 x.1 := Ioo_mem_nhds (by linarith) (by linarith)
    refine ⟨V ×ˢ U, ?_, ?_⟩
    · change V ×ˢ U ∈ 𝓝 (x.1, x.2); rw [nhds_prod_eq]; exact Filter.prod_mem_prod hv hU
    · rintro d ⟨_, ⟨z, hz, rfl⟩, hd⟩
      have hs : z.1 ∈ V := hz.1; have ht : (height d : ℝ) + z.1 ∈ V := hd.1
      have a : (-1 : ℤ) < height d := by
        exact_mod_cast
          (show (-1 : ℝ) < (height d : ℝ) by linarith [hs.1, hs.2, ht.1, ht.2])
      have b : height d < (1 : ℤ) := by
        exact_mod_cast (show (height d : ℝ) < 1 by linarith [hs.1, hs.2, ht.1, ht.2])
      have k : height d = 0 := by omega
      have m : d.left • treeTurn (height d) z.2 ∈ U := hd.2
      rw [k, treeTurn_even (by decide)] at m
      exact
        SemidirectProduct.ext (dis d.left ⟨_, ⟨z.2, hz.2, rfl⟩, m⟩) (congrArg ofAdd k)

instance productSC : SimplyConnectedSpace Up := by
  let f : C(Up, Tree) := ⟨Prod.snd, continuous_snd⟩
  let j : C(Tree, Up) := ⟨fun x ↦ (0, x), continuous_const.prodMk continuous_id⟩
  let e : ContinuousMap.HomotopyEquiv Up Tree :=
    ⟨f, j,
      ⟨{ toFun := fun p ↦ (p.1.val * p.2.1, p.2.2), continuous_toFun := by fun_prop,
          map_zero_left := by intro x; exact Prod.ext (zero_mul _) rfl,
          map_one_left := by intro x; exact Prod.ext (one_mul _) rfl }⟩,
      ContinuousMap.Homotopic.refl _⟩
  exact e.simplyConnectedSpace

def projection (p : Up) : Space h :=
  (foldHomeomorph h).symm (stage p)

theorem universal_cover : IsQuotientCoveringMap (projection h) GroupCoord :=
  stageCover.homeomorph_comp (foldHomeomorph h).symm

/-- **The universal cover of a torus with a Möbius band attached is a line times a tree.**

Attach a Möbius band by any boundary parametrization to a longitude of a torus. The projection
from the product of the real line and the split Cayley tree is a quotient covering for the
free-word and integer-height action. This product is simply connected.

Source: The computation for the space $X$ is posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.3,
Exercise 21, printed p. 81. -/
theorem universal :
    IsQuotientCoveringMap (projection h) GroupCoord ∧ SimplyConnectedSpace Up :=
  ⟨universal_cover h, productSC⟩

lemma project_bridge (s : ℝ) (g : F) (t : I) :
    projection h (s, bridge g t) = bandIn h (strip (phase s) t) :=
  (foldHomeomorph h).symm_apply_eq.mpr
    ((congrArg (folded (phase s)) (bridge_under g t)).trans (fold_band h ..).symm)

lemma project_first (s : ℝ) (g : F) (t : I) :
    projection h (s, railEdge g false t) = torusIn h (h (phase s), (t.val : T)) := by
  apply (foldHomeomorph h).symm_apply_eq.mpr
  rw [fold_torus, Homeomorph.symm_apply_apply]; exact congrArg (folded _) (rail_under ..)

lemma project_second (s : ℝ) (g : F) (t : I) :
    projection h (s, railEdge g true t) = torusIn h (h (phase s + half), (t.val : T)) := by
  apply (foldHomeomorph h).symm_apply_eq.mpr
  rw [fold_torus, Homeomorph.symm_apply_apply]; apply (fold_eq ..).mpr; right
  refine ⟨?_, ?_⟩
  · rw [add_assoc, double_half, add_zero]
  · rw [rail_under, reflect_rail]; rfl

/-! ## The group and the marked generators -/
private instance cancelUp : IsCancelSMul GroupCoord Up :=
  stageCover.isCancelSMul

private def deckMap : GroupCoord →* deck (projection h) where
  toFun g := ⟨Homeomorph.smul g, funext fun x ↦ (universal_cover h).map_smul g⟩
  map_one' := by apply Subtype.ext; apply Homeomorph.ext; exact one_smul GroupCoord
  map_mul' a b := by apply Subtype.ext; apply Homeomorph.ext; exact mul_smul a b

def baseLift : Up :=
  (0, node (1, false))

private def allDeck : GroupCoord ≃* deck (projection h) := by
  apply MulEquiv.ofBijective (deckMap h); constructor
  · intro g k eq; apply IsCancelSMul.right_cancel _ _ baseLift
    exact congrArg (fun d : deck (projection h) ↦ d • baseLift) eq
  · intro d
    obtain ⟨g, hg⟩ :=
      (universal_cover h).apply_eq_iff_mem_orbit.mp (deck.proj_smul d baseLift)
    exact ⟨g, (universal_cover h).isCoveringMap.deck_eq_of_smul_eq (e := baseLift) hg⟩

def deckEquiv : BS ≃* deck (projection h) :=
  coordinates.trans (allDeck h)

/-- **Deck transformations act by height translation and a parity-dependent tree symmetry.**

In free-word and integer-height coordinates $(w,n)$, the deck transformation sends $(s,x)$ to
$(s+n,w\cdot\sigma^n(x))$, where $\sigma$ exchanges the two kinds of rail and reverses each
bridge with the corresponding exchange of free letters. This formula holds for every real
height and every point of the tree, including edge interiors.

Source: Derived here for the computation for the space $X$ posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 21, printed p. 81. -/
lemma deck_action (g : BS) (r : ℝ) (x : Tree) :
    deckEquiv h g • (r, x) =
      ((height (coordinates g) : ℝ) + r,
        (coordinates g).left • treeTurn (height (coordinates g)) x) :=
  smul_pair ..

local notation "a₀" => MetaMathlibExt.BaumslagSolitar.of 2 2 0
local notation "b₀" => MetaMathlibExt.BaumslagSolitar.of 2 2 1
private lemma height_rise : height rise = 1 :=
  congrArg toAdd rise_height

private lemma height_rail (b : Bool) : height (rail b) = 0 :=
  congrArg toAdd (rail_height b)

lemma core_action (r : ℝ) (x : Tree) : deckEquiv h a₀ • (r, x) = (1 + r, mirror x) := by
  rw [deck_action, coordinates_core, height_rise, rise_word, one_smul,
    treeTurn_odd (by decide), Int.cast_one]

lemma transverse_action (r : ℝ) (x : Tree) :
    deckEquiv h b₀ • (r, x) = (r, letter false • x) := by
  rw [deck_action, coordinates_transverse, height_rail, rail_word, Int.cast_zero,
    zero_add, treeTurn_even (by decide)]

lemma longitude_action (r : ℝ) (x : Tree) : deckEquiv h (a₀ ^ 2) • (r, x) = (2 + r, x) := by
  rw [map_pow, pow_two, mul_smul, core_action, core_action, mirror_twice]
  exact Prod.ext (by ring) rfl

-- Inversion alone would send a generator to its inverse. Reverse words instead, to send
-- both positive geometric generators to their positive names in the ordinary presentation.
private lemma invRel : b₀⁻¹ * (a₀⁻¹) ^ 2 * (b₀⁻¹)⁻¹ = (a₀⁻¹) ^ 2 := by
  have rel : b₀ * a₀ ^ 2 * b₀⁻¹ = a₀ ^ 2 := MetaMathlibExt.BaumslagSolitar.conj_pow 2 2
  have c : Commute b₀ (a₀ ^ 2) := by
    change b₀ * a₀ ^ 2 = a₀ ^ 2 * b₀
    have t := congrArg (· * b₀) rel
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using t
  rw [inv_pow, (c.inv_left.inv_right).eq]; group

private def invHom : BS →* BS :=
  (MetaMathlibExt.BaumslagSolitar.existsUnique_hom (m := 2) (n := 2)
      invRel).exists.choose

private lemma invHom_marks : invHom a₀ = a₀⁻¹ ∧ invHom b₀ = b₀⁻¹ :=
  (MetaMathlibExt.BaumslagSolitar.existsUnique_hom (m := 2) (n := 2)
      invRel).exists.choose_spec

private def invertLetters : BS ≃* BS := by
  have ff : invHom.comp invHom = MonoidHom.id BS :=
    (MetaMathlibExt.BaumslagSolitar.existsUnique_hom (m := 2) (n := 2)
          (MetaMathlibExt.BaumslagSolitar.conj_pow 2 2)).unique
      ⟨by simp [invHom_marks.1], by simp [invHom_marks.2]⟩ ⟨rfl, rfl⟩
  exact
    { invHom with
      invFun := invHom
      left_inv := DFunLike.congr_fun ff
      right_inv := DFunLike.congr_fun ff }

private lemma inv_marks : invertLetters a₀ = a₀⁻¹ ∧ invertLetters b₀ = b₀⁻¹ :=
  invHom_marks

def reversed : BS ≃* GroupCoordᵐᵒᵖ :=
  (invertLetters.trans coordinates).trans (MulEquiv.inv' _)

private lemma rev_marks :
    reversed a₀ = MulOpposite.op rise ∧ reversed b₀ = MulOpposite.op (rail false) := by
  constructor
  · change MulOpposite.op (coordinates (invertLetters a₀))⁻¹ = _
    rw [inv_marks.1, map_inv, inv_inv, coordinates_core]
  · change MulOpposite.op (coordinates (invertLetters b₀))⁻¹ = _
    rw [inv_marks.2, map_inv, inv_inv, coordinates_transverse]

def groupAt (v : Up) : FundamentalGroup (Space h) (projection h v) ≃* BS :=
  ((universal_cover h).fundamentalGroupEquiv
        (⟨v, rfl⟩ : projection h ⁻¹' {projection h v})).trans
    reversed.symm

/-- **The fundamental group of a torus with a Möbius band on a longitude is BS(2,2).**

For every homeomorphism used to attach the boundary circle of the band to a torus longitude,
the fundamental group of the resulting space at any point is isomorphic to the
Baumslag–Solitar group with presentation $\langle a,b\mid ba^2b^{-1}=a^2\rangle$.

Source: The computation for the space $X$ is posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.3,
Exercise 21, printed p. 81. -/
def fundamental (x : Space h) : FundamentalGroup (Space h) x ≃* BS :=
  ((universal_cover h).fundamentalGroupEquiv
        (⟨((universal_cover h).surjective x).choose,
            ((universal_cover h).surjective x).choose_spec⟩ :
          projection h ⁻¹' {x})).trans
    reversed.symm

private def coreLift : C(I, Up) :=
  ⟨fun t ↦ (t.val, bridge 1 t), continuous_subtype_val.prodMk (continuous_bridge 1)⟩

private def transverseLift : C(I, Up) :=
  ⟨fun t ↦ (0, railEdge 1 false t), continuous_const.prodMk (continuous_rail 1 false)⟩

private def longLift : C(I, Up) :=
  ⟨fun t ↦ (2 * t.val, node (1, false)),
    (continuous_const.mul continuous_subtype_val).prodMk continuous_const⟩

private lemma core0 : coreLift 0 = baseLift :=
  Prod.ext rfl (bridge_ends 1).1

private lemma core1 : coreLift 1 = rise • baseLift := by
  change ((1 : ℝ), bridge 1 1) = rise • (0, node (1, false))
  rw [smul_pair, height_rise, rise_word, Int.cast_one, add_zero, one_smul,
    treeTurn_odd (by decide), ← (bridge_ends 1).1, mirror_bridge, unitInterval.symm_zero,
    map_one]

private lemma trans0 : transverseLift 0 = baseLift :=
  Prod.ext rfl (rail_ends 1 false).1

private lemma trans1 : transverseLift 1 = rail false • baseLift := by
  change ((0 : ℝ), railEdge 1 false 1) = rail false • (0, node (1, false))
  rw [smul_pair, height_rail, rail_word, Int.cast_zero, zero_add,
    treeTurn_even (by decide), left_node, (rail_ends ..).2, one_mul, mul_one]

private lemma long0 : longLift 0 = baseLift :=
  Prod.ext (mul_zero _) rfl

private lemma long1 : longLift 1 = rise ^ 2 • baseLift := by
  have H := longitude_action (Homeomorph.refl T) 0 (node (1, false))
  change (coordinates (a₀ ^ 2)) • baseLift = (2 + 0, node (1, false)) at H
  rw [map_pow, coordinates_core, add_zero] at H
  change (2 * (1 : ℝ), node (1, false)) = _; rw [mul_one, H]

private def projectedLoop {g : GroupCoord} (q : C(I, Up)) (hq : q 0 = baseLift)
    (he : q 1 = g • baseLift) : Path (projection h baseLift) (projection h baseLift) :=
  ⟨⟨_, (universal_cover h).continuous.comp q.continuous⟩, congrArg (projection h) hq,
    (congrArg (projection h) he).trans ((universal_cover h).map_smul _)⟩

def coreLoop :=
  projectedLoop h coreLift core0 core1

def transverseLoop :=
  projectedLoop h transverseLift trans0 trans1

def longitudeLoop :=
  projectedLoop h longLift long0 long1

private lemma endpoint_class {g : GroupCoord} (q : C(I, Up)) (hq : q 0 = baseLift)
    (he : q 1 = g • baseLift) :
    reversed
        (groupAt h baseLift
          (FundamentalGroup.fromPath (.mk (projectedLoop h q hq he)))) =
      MulOpposite.op g := by
  change reversed (reversed.symm _) = _; rw [reversed.apply_symm_apply]
  exact
    (universal_cover h).fundamentalGroupToMulOpposite_apply_mk_eq (e := ⟨baseLift, rfl⟩)
      (γ := projectedLoop h q hq he) (Γ := q) rfl hq he

/-- **The band loop and transverse torus loop give the marked Baumslag–Solitar generators.**

At the common longitude, the band loop runs once through its longitudinal core coordinate
while crossing the band from one representative of the rim to the other. Its class is the
generator $a$. The positive transverse circle in the torus gives the generator $b$.

Source: Derived here for the computation for the space $X$ posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 21, printed p. 81. -/
lemma marked_generators :
    groupAt h baseLift (FundamentalGroup.fromPath (.mk (coreLoop h))) = a₀ ∧
      groupAt h baseLift (FundamentalGroup.fromPath (.mk (transverseLoop h))) = b₀ :=
  ⟨reversed.injective ((endpoint_class h coreLift core0 core1).trans rev_marks.1.symm),
    reversed.injective
      ((endpoint_class h transverseLift trans0 trans1).trans rev_marks.2.symm)⟩

/-- **The attaching longitude represents the square of the Möbius core generator.**

For a torus with a Möbius band attached along its boundary, traverse the common longitude once
in the direction of the boundary parametrization. At the common marked point its class in
$\mathrm{BS}(2,2)$ is $a^2$, where $a$ is the marked band generator.

Source: Derived here for the computation for the space $X$ posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 21, printed p. 81. -/
lemma marked_longitude :
    groupAt h baseLift (FundamentalGroup.fromPath (.mk (longitudeLoop h))) = a₀ ^ 2 := by
  apply reversed.injective; rw [map_pow, rev_marks.1]
  exact endpoint_class h longLift long0 long1

lemma core_read (t : I) : coreLoop h t = bandIn h (strip (phase t.val) t) :=
  project_bridge ..

lemma transverse_read (t : I) : transverseLoop h t = torusIn h (h 0, (t.val : T)) := by
  change projection h (0, railEdge 1 false t) = _; rw [project_first]
  apply congrArg (torusIn h); refine Prod.ext ?_ (by rfl)
  exact congrArg h (by simp [phase])

lemma longitude_read (t : I) : longitudeLoop h t = torusIn h (h (t.val : T), 0) := by
  change projection h (2 * t.val, node (1, false)) = _
  rw [← (rail_ends 1 false).1, project_first]; apply congrArg (torusIn h)
  refine Prod.ext ?_ rfl; apply congrArg h
  exact congrArg (fun s : ℝ ↦ (s : T)) (show 2 * t.val / 2 = t.val by ring)

/-! ## The index-two product and a translated longitude -/
private def parity : GroupCoord →* C₂ :=
  ((Int.castAddHom (ZMod 2)).toMultiplicative).comp SemidirectProduct.rightHom

def evenPart : Subgroup GroupCoord :=
  parity.ker

lemma even_iff (u : GroupCoord) : u ∈ evenPart ↔ (2 : ℤ) ∣ height u := by
  change (↑(height u) : ZMod 2) = 0 ↔ _; exact ZMod.intCast_zmod_eq_zero_iff_dvd _ 2

lemma even_index : evenPart.index = 2 := by
  have onto : Surjective parity := by
    intro g
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective g.toAdd
    exact ⟨⟨1, ofAdd k⟩, congrArg ofAdd hk⟩
  rw [evenPart, Subgroup.index_ker, MonoidHom.range_eq_top.mpr onto,
    Nat.card_congr (Subgroup.topEquiv (G := C₂)).toEquiv]
  exact Nat.card_zmod 2

private def twiceHeight (x : F × Multiplicative ℤ) : GroupCoord :=
  ⟨x.1, ofAdd (2 * x.2.toAdd)⟩

/-- **The even-height deck transformations form a direct product of a free group and ℤ.**

For the torus with a Möbius band attached along a longitude, the deck transformations of even
height form a group isomorphic to the direct product of the free group on two generators and
the integers.

Source: Derived here for the computation for the space $X$ posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 21, printed p. 81. -/
def evenCoordinates : (F × Multiplicative ℤ) ≃* evenPart := by
  let f : (F × Multiplicative ℤ) →* evenPart :=
    { toFun := fun x ↦ ⟨twiceHeight x, (even_iff _).mpr ⟨_, rfl⟩⟩,
      map_one' := by
        apply Subtype.ext; apply SemidirectProduct.ext
        · rfl
        · exact congrArg ofAdd (mul_zero _),
      map_mul' := by
        rintro ⟨w, n⟩ ⟨v, k⟩; apply Subtype.ext
        apply SemidirectProduct.ext
        · change w * v = (twiceHeight (w, n) * twiceHeight (v, k)).left
          rw [SemidirectProduct.mul_left, twist_eval]
          change w * v = w * permute (2 * n.toAdd) v; rw [perm_even (by omega)]
        · exact congrArg ofAdd (mul_add ..) }
  apply MulEquiv.ofBijective f; constructor
  · intro x y e; apply Prod.ext
    · exact congrArg (fun z : evenPart ↦ z.val.left) e
    · apply toAdd.injective; have eq := congrArg (fun z : evenPart ↦ height z.val) e
      change 2 * x.2.toAdd = 2 * y.2.toAdd at eq; omega
  · rintro ⟨x, hx⟩; obtain ⟨k, hk⟩ := (even_iff _).mp hx
    exact
      ⟨(x.left, ofAdd k),
        Subtype.ext (SemidirectProduct.ext rfl (congrArg ofAdd hk.symm))⟩

lemma even_action (d : evenPart) (r : ℝ) (x : Tree) :
    d.val • (r, x) = ((height d.val : ℝ) + r, d.val.left • x) := by
  rw [smul_pair, treeTurn_even (Int.emod_eq_zero_of_dvd ((even_iff _).mp d.property))]

instance spaceT2 : T2Space (Space h) :=
  (foldHomeomorph h).symm.t2Space

lemma torus_embedding : IsClosedEmbedding (torusIn h) := by
  have c : Continuous (torusIn h) := continuous_quot_mk.comp continuous_inl
  exact c.isClosedEmbedding fun x y eq ↦ same_torus h x y (congrArg (toFold h) eq)

lemma band_embedding : IsClosedEmbedding (bandIn h) := by
  have c : Continuous (bandIn h) := continuous_quot_mk.comp continuous_inr
  exact c.isClosedEmbedding fun x y eq ↦ same_band x y (congrArg (toFold h) eq)

lemma rim_coordinates (u : T) (t : I) : strip u t ∈ range rim ↔ t = 0 ∨ t = 1 := by
  constructor
  · rintro ⟨c, e⟩; rcases (strip_eq ..).mp e.symm with ⟨_, ht⟩ | ⟨_, ht⟩
    · exact .inl ht
    · exact .inr (ht.trans unitInterval.symm_zero)
  · rintro (rfl | rfl)
    · exact ⟨u, rfl⟩
    · exact ⟨u + half, (strip_eq ..).mpr (.inr ⟨rfl, unitInterval.symm_one.symm⟩)⟩

def latitudeRel (z : T) (x y : (T × T) ⊕ Band) : Prop :=
  ∃ c : T, x = .inr (rim c) ∧ y = .inl (h c, z)

abbrev SpaceAt (z : T) :=
  Quot (latitudeRel h z)

private def shiftRaw (z : T) : (T × T) ⊕ Band → (T × T) ⊕ Band :=
  Sum.map (fun p ↦ (p.1, p.2 + z)) id

private lemma shiftC (z : T) : Continuous (shiftRaw z) :=
  (continuous_fst.prodMk (continuous_snd.add continuous_const)).sumMap continuous_id

def changeLatitude (z : T) : Space h ≃ₜ SpaceAt h z := by
  let f : Space h → SpaceAt h z :=
    Quot.map (shiftRaw z)
      (by
        rintro x y ⟨c, rfl, rfl⟩
        exact ⟨c, rfl, congrArg (fun t : T ↦ Sum.inl (β := Band) (h c, t)) (zero_add z)⟩)
  let k : SpaceAt h z → Space h :=
    Quot.map (shiftRaw (-z))
      (by
        rintro x y ⟨c, rfl, rfl⟩
        exact
          ⟨c, rfl,
            congrArg (fun t : T ↦ Sum.inl (β := Band) (h c, t)) (add_neg_cancel z)⟩)
  refine
    ⟨⟨f, k, ?_, ?_⟩, continuous_quot_lift _ (continuous_quot_mk.comp (shiftC z)),
      continuous_quot_lift _ (continuous_quot_mk.comp (shiftC (-z)))⟩
  · rintro ⟨⟨u, t⟩ | v⟩
    · exact congrArg (fun a : T ↦ torusIn h (u, a)) (add_neg_cancel_right t z)
    · rfl
  · rintro ⟨⟨u, t⟩ | v⟩
    · exact congrArg (fun a : T ↦ Quot.mk (latitudeRel h z) (.inl (u, a)))
        (neg_add_cancel_right t z)
    · rfl

lemma arbitrary_longitude (z : T) :
    IsQuotientCoveringMap (changeLatitude h z ∘ projection h) GroupCoord :=
  (universal_cover h).homeomorph_comp _

-- The lifted path along the actual band core starts over the midpoint of the bridge.
local notation "middle" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

private lemma middle_fixed : unitInterval.symm middle = middle :=
  Subtype.ext (by norm_num [unitInterval.symm])

def coreMark : Up :=
  (0, bridge 1 middle)

private def midLift : C(I, Up) :=
  ⟨fun t ↦ (t.val, bridge 1 middle), continuous_subtype_val.prodMk continuous_const⟩

private lemma mid_one : midLift 1 = rise • coreMark := by
  change ((1 : ℝ), bridge 1 middle) = rise • (0, bridge 1 middle)
  rw [smul_pair, height_rise, rise_word, Int.cast_one, add_zero, one_smul,
    treeTurn_odd (by decide), mirror_bridge, map_one, middle_fixed]

def midCore : Path (projection h coreMark) (projection h coreMark) :=
  ⟨⟨_, (universal_cover h).continuous.comp midLift.continuous⟩, rfl,
    (congrArg (projection h) mid_one).trans ((universal_cover h).map_smul rise)⟩

lemma midCore_read (t : I) : midCore h t = bandIn h (strip (phase t.val) middle) :=
  project_bridge ..

lemma midCore_class :
    groupAt h coreMark (FundamentalGroup.fromPath (.mk (midCore h))) = a₀ := by
  apply reversed.injective; rw [rev_marks.1]; change reversed (reversed.symm _) = _
  rw [reversed.apply_symm_apply]
  exact
    (universal_cover h).fundamentalGroupToMulOpposite_apply_mk_eq (e := ⟨coreMark, rfl⟩)
      (γ := midCore h) (Γ := midLift) rfl rfl mid_one

lemma transport_endpoint (x : Up) (g : FundamentalGroup (Space h) (projection h x)) :
    (reversed (groupAt h x g)).unop • x =
      ((universal_cover h).isCoveringMap.monodromy g.asHom ⟨x, rfl⟩).val := by
  change (reversed (reversed.symm _)).unop • x = _; rw [reversed.apply_symm_apply]
  exact (universal_cover h).unop_fundamentalGroupToMulOpposite_smul

end MobiusTorusLongitude
