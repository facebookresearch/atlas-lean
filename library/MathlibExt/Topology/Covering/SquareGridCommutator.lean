/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.GridCombWords
public import MathlibExt.Topology.Covering.Lemmas
public import MathlibExt.Topology.Covering.CyclicWedge
public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.VanKampenSurjectivity
public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.VanKampenKernel
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Tactic

/-! # The marked square-grid cover of the coordinate rose -/
public noncomputable section
open Function Set Topology
namespace GridComb
local notation "Word" => FreeGroup Bool
local notation "Vertex" => (ℤ × ℤ)
local notation "I" => unitInterval
local notation "T" => UnitAddCircle
/-- The union of the two coordinate circles through $(0,0)$ in $(\mathbb R/\mathbb Z)^2$, given by
main's `CyclicWedgeCover.base`. -/
abbrev Rose :=
  (CyclicWedgeCover.base (0 : T) : Set (T × T))

/-- The point $(0,0)$ of `Rose`. -/
def hub : Rose :=
  ⟨(0, 0), .inl rfl⟩

/-- The inclusions of the two coordinate circles into `Rose`: $x\mapsto(x,0)$ for `false` and
$x\mapsto(0,x)$ for `true`. -/
def axis : Bool → C(T, Rose)
  | false =>
    ⟨CyclicWedgeCover.baseCircle 0, (continuous_id.prodMk continuous_const).subtype_mk _⟩
  | true =>
    ⟨CyclicWedgeCover.baseAttachment 0,
      (continuous_const.prodMk continuous_id).subtype_mk _⟩

private lemma axis0 (i : Bool) : axis i 0 = hub := by cases i <;> rfl

private def turn : Path (0 : T) 0 :=
  (AddCircle.zsmulLoop 1 0 1).cast (by simp) (by simp)

private lemma turn_at (t : I) : turn t = (t.val : T) := by
  change (((1 : ℤ) • (t.val * 1 : ℝ) + 0 : ℝ) : T) = _; simp

/-- The loop at `hub` once around the circle `axis i` in the positive direction (`petal_at`). -/
def petal (i : Bool) : Path hub hub :=
  (turn.map (axis i).continuous).cast (axis0 i).symm (axis0 i).symm

lemma petal_at (i : Bool) (t : I) : petal i t = axis i (t.val : T) :=
  congrArg (axis i) (turn_at t)

/-- The class of `petal i` in the fundamental group of `Rose` at `hub`. -/
def positive (i : Bool) : FundamentalGroup Rose hub :=
  FundamentalGroup.fromPath (.mk (petal i))

/-- The homomorphism from the free group on $a,b$ to the fundamental group of `Rose` at `hub` that
sends $a$ to the inverse of `positive false` and $b$ to the inverse of `positive true`. -/
def marking : Word →* FundamentalGroup Rose hub :=
  FreeGroup.lift fun i : Bool ↦ (positive i)⁻¹

private lemma mark_of (i : Bool) : marking (FreeGroup.of i) = (positive i)⁻¹ :=
  FreeGroup.lift_apply_of

private lemma pos_mem (i : Bool) : positive i ∈ marking.range :=
  ⟨(FreeGroup.of i)⁻¹, by rw [map_inv, mark_of, inv_inv]⟩

private def coordinate : Bool → C(Rose, T)
  | false => ⟨fun z ↦ z.val.1, continuous_fst.comp continuous_subtype_val⟩
  | true => ⟨fun z ↦ z.val.2, continuous_snd.comp continuous_subtype_val⟩

private def curve (i : Bool) (z w : T) (h : z = 0 ∨ w = 0) : Rose :=
  if i then ⟨(w, z), h.symm⟩ else ⟨(z, w), h⟩

private lemma zcoord (i : Bool) : coordinate i hub = 0 := by cases i <;> rfl

private lemma either_axis (i : Bool) (v : Rose) :
    coordinate i v = 0 ∨ coordinate (!i) v = 0 := by
  cases i
  · exact v.property
  · exact v.property.symm

private lemma restore (i : Bool) (v : Rose) : curve i _ _ (either_axis i v) = v := by
  cases i <;> rfl

private lemma line (i : Bool) (z : T) : curve i z 0 (.inr rfl) = axis i z := by
  cases i <;> rfl

private lemma curveC {X : Type*} [TopologicalSpace X] (i : Bool) {z w : X → T}
    (hz : Continuous z) (hw : Continuous w) (h : ∀ v, z v = 0 ∨ w v = 0) :
    Continuous (fun v ↦ curve i (z v) (w v) (h v)) := by
  cases i
  · exact (hz.prodMk hw).subtype_mk _
  · exact (hw.prodMk hz).subtype_mk _

private def cut : T :=
  ((-1 / 2 : ℝ) : T)

private def arg (z : T) :=
  (AddCircle.equivIco 1 (-1 / 2) z).val

private lemma arg0 : arg 0 = 0 :=
  AddCircle.equivIco_coe_of_mem (by constructor <;> norm_num)

private lemma arg_coe (z : T) : (arg z : T) = z :=
  AddCircle.coe_equivIco

private lemma cut_ne : (0 : T) ≠ cut := by
  intro h; have e := congrArg arg h
  rw [arg0,
    show arg cut = (-1 / 2 : ℝ) from
      AddCircle.equivIco_coe_of_mem (by constructor <;> norm_num)] at e
  norm_num at e

private lemma argC {z : T} (hz : z ≠ cut) : ContinuousAt arg z :=
  continuous_subtype_val.continuousAt.comp
    (AddCircle.continuousAt_equivIco 1 (-1 / 2) hz)

private def scale (r : ℝ) (z : T) : T :=
  ((r * arg z : ℝ) : T)

private lemma scale0 (r : ℝ) : scale r 0 = 0 := by simp [scale, arg0]

private lemma scale1 (z : T) : scale 1 z = z := by simp [scale, arg_coe]

private lemma scale_cut (r : I) {z : T} (h : z ≠ cut) : scale r.val z ≠ cut := by
  have h0 : (-1 / 2 : ℝ) < arg z :=
    lt_of_le_of_ne (by simpa [arg] using (AddCircle.equivIco 1 (-1 / 2) z).property.1)
      (fun eq ↦ h ((arg_coe z).symm.trans (congrArg (fun w : ℝ ↦ (w : T)) eq.symm)))
  have h1 : arg z < 1 / 2 := by
    have e := (AddCircle.equivIco 1 (-1 / 2) z).property.2
    change arg z < -1 / 2 + 1 at e; linarith
  by_cases ht : r.val = 0
  · simp [scale, ht, cut_ne]
  have pos : 0 < r.val := lt_of_le_of_ne r.property.1 (Ne.symm ht)
  have l : -(1 / 2 : ℝ) < r.val * arg z := by
    nlinarith [mul_pos pos (sub_pos.mpr h0), r.property.2]
  have u : r.val * arg z < 1 / 2 := by
    nlinarith [mul_pos pos (sub_pos.mpr h1), r.property.2]
  intro e
  have q : r.val * arg z = -1 / 2 :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 1) (a := -1 / 2)
          ⟨by linarith, by linarith⟩ (by constructor <;> norm_num)).mp
      e
  linarith

private def patch (i : Bool) : TopologicalSpace.Opens Rose :=
  ⟨{v | coordinate (!i) v ≠ cut},
    isClosed_singleton.isOpen_compl.preimage (coordinate _).continuous⟩

private lemma hub_in (i : Bool) : hub ∈ patch i := by
  change coordinate (!i) hub ≠ cut
  rw [zcoord]; exact cut_ne

private lemma cover : TopologicalSpace.IsOpenCover patch := by
  apply TopologicalSpace.IsOpenCover.mk; apply top_unique; intro z _
  apply TopologicalSpace.Opens.mem_iSup.mpr; rcases z.property with h | h
  · exact ⟨true, by change z.val.1 ≠ cut; rw [h]; exact cut_ne⟩
  · exact ⟨false, by change z.val.2 ≠ cut; rw [h]; exact cut_ne⟩

private def fromHub (z : Rose) : Path hub z := by
  let U (r : I) :=
    curve false (scale r.val z.val.1) (scale r.val z.val.2)
      (by
        rcases z.property with h | h
        · left; rw [h, scale0]
        · right; rw [h, scale0])
  have c (w : T) : Continuous (fun r : I ↦ scale r.val w) :=
    (AddCircle.continuous_mk' 1).comp (continuous_subtype_val.mul continuous_const)
  exact
    ⟨⟨U, curveC _ (c _) (c _) _⟩,
      Subtype.ext
        (Prod.ext (by simp [U, curve, scale, hub]) (by simp [U, curve, scale, hub])),
      Subtype.ext (Prod.ext (scale1 _) (scale1 _))⟩

private lemma intersect (i j : Bool) :
    IsPathConnected ((patch i : Set Rose) ∩ patch j) := by
  refine ⟨hub, ⟨hub_in _, hub_in _⟩, ?_⟩; intro z h; refine ⟨fromHub z, ?_⟩; intro t
  have keep (k : Bool) (m : z ∈ patch k) : fromHub z t ∈ patch k := by
    cases k <;> exact scale_cut t m
  exact ⟨keep i h.1, keep j h.2⟩

private lemma patch_words (i : Bool)
    (p : Path (⟨hub, hub_in i⟩ : patch i) ⟨hub, hub_in i⟩) :
    FundamentalGroup.map (ContinuousMap.subtypeVal (patch i : Set Rose)) ⟨hub, hub_in i⟩
        (FundamentalGroup.fromPath (.mk p)) ∈
      marking.range := by
  let P : Path hub hub := p.map continuous_subtype_val
  let loop : Path (0 : T) 0 :=
    (P.map (coordinate i).continuous).cast (zcoord i).symm (zcoord i).symm
  let along := (loop.map (axis i).continuous).cast (axis0 i).symm (axis0 i).symm
  let keep (z : I × I) := coordinate i (P z.2)
  let off (z : I × I) := scale (1 - z.1.val) (coordinate (!i) (P z.2))
  have ok (z : I × I) : keep z = 0 ∨ off z = 0 := by
    rcases either_axis i (P z.2) with h | h
    · exact .inl h
    · right; change scale _ _ = _; rw [h, scale0]
  have cc : Continuous (fun t : I ↦ arg (coordinate (!i) (P t))) :=
    continuous_iff_continuousAt.mpr fun t ↦
      ContinuousAt.comp (g := arg) (f := fun t : I ↦ coordinate (!i) (P t)) (x := t)
        (argC (p t).property)
        (((coordinate (!i)).continuous.comp P.continuous).continuousAt)
  let H (z : I × I) := curve i _ _ (ok z)
  have hh : Continuous H :=
    curveC i (((coordinate i).continuous.comp P.continuous).comp continuous_snd)
      ((AddCircle.continuous_mk' 1).comp
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (cc.comp continuous_snd)))
      _
  have z0 (t : I) : H (0, t) = P t := by
    change curve i _ _ _ = _
    simp only [off, keep, Set.Icc.coe_zero, sub_zero, scale1]; exact restore ..
  have z1 (t : I) : H (1, t) = along t := by
    change curve i _ _ _ = _
    simp only [off, keep, Set.Icc.coe_one, sub_self, scale, zero_mul, AddCircle.coe_zero]
    exact line ..
  have ze (s : I) (t : I) (e : t = 0 ∨ t = 1) : H (s, t) = P t := by
    have pt : P t = hub := e.elim (fun h ↦ h ▸ P.source) (fun h ↦ h ▸ P.target)
    change curve i _ _ _ = _; simp only [keep, off, pt, zcoord, scale0]
    exact (line i 0).trans (axis0 i)
  have hom : P.Homotopic along :=
    ⟨{ toFun := H, continuous_toFun := hh, map_zero_left := z0, map_one_left := z1,
        prop' := fun s t e ↦ ze s t e }⟩
  let α := FundamentalGroup.fromPath (.mk loop)
  let β := FundamentalGroup.fromPath (.mk turn)
  have pow : α = β ^ AddCircle.windingNumber α := by
    apply (AddCircle.windingNumberIso (0 : T)).injective; rw [map_zpow]
    apply Multiplicative.toAdd.injective
    change
      AddCircle.windingNumber α = AddCircle.windingNumber α • AddCircle.windingNumber β
    rw [show AddCircle.windingNumber β = 1 from AddCircle.windingNumber_zsmulLoop 0 1]
    simp
  let f := FundamentalGroup.mapOfEq (axis i) (axis0 i)
  have eq : f β = positive i := by
    unfold f β positive petal
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.mk_cast,
      Path.Homotopic.Quotient.mk_map]
  have actual : FundamentalGroup.fromPath (.mk along) = f α := by
    unfold along f α
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.mk_cast,
      Path.Homotopic.Quotient.mk_map]
  change FundamentalGroup.fromPath (.mk P) ∈ _
  rw [show FundamentalGroup.fromPath (.mk P) = FundamentalGroup.fromPath (.mk along) from
      congrArg FundamentalGroup.fromPath (Quotient.sound hom),
    actual, pow, map_zpow, eq]
  exact marking.range.zpow_mem (pos_mem i) _

-- The two patches generate by van Kampen; each retained circle contributes its petal.
private lemma marking_surj : Surjective marking := by
  intro g; obtain ⟨p, h⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
  obtain ⟨pieces, eq⟩ :=
    FundamentalGroup.exists_prod_loops_of_openCover patch hub_in cover intersect p
  have good (l : Σ i, Path (⟨hub, hub_in i⟩ : patch i) ⟨hub, hub_in i⟩) :=
    patch_words l.1 l.2
  have m :=
    marking.range.list_prod_mem (l := pieces.map _)
      (fun x hx ↦ by obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx; exact good l)
  rw [eq, h] at m; exact m

local notation "U" => (patch false : Set Rose)
local notation "V" => (patch true : Set Rose)
private abbrev leftMark : U :=
  ⟨hub, hub_in false⟩

private abbrev rightMark : V :=
  ⟨hub, hub_in true⟩

private abbrev center : (U ∩ V : Set Rose) :=
  ⟨hub, hub_in false, hub_in true⟩

private def arm {i : Bool} : C(T, patch i) :=
  ⟨fun z ↦ ⟨axis i z, by cases i <;> exact cut_ne⟩, (axis i).continuous.subtype_mk _⟩

private def localPetal (i : Bool) : Path (⟨hub, hub_in i⟩ : patch i) ⟨hub, hub_in i⟩ where
  toFun t := ⟨petal i t, by rw [petal_at]; exact (arm (i := i) (t.val : T)).property⟩
  continuous_toFun := (petal i).continuous.subtype_mk _
  source' := Subtype.ext (petal i).source
  target' := Subtype.ext (petal i).target

private def armLoop (i : Bool) :=
  FundamentalGroup.fromPath (.mk (localPetal i))

private def inclusion (i : Bool) :=
  FundamentalGroup.map (ContinuousMap.subtypeVal (patch i : Set Rose))
    (⟨hub, hub_in i⟩ : patch i)

private lemma arm_pos (i : Bool) : inclusion i (armLoop i) = positive i := by
  apply CategoryTheory.End.ext
  change (Path.Homotopic.Quotient.mk _).map _ = Path.Homotopic.Quotient.mk _
  rw [← Path.Homotopic.Quotient.mk_map]; rfl

private def readArm (i : Bool) :
    FundamentalGroup (patch i) (⟨hub, hub_in i⟩ : patch i) →* Multiplicative ℤ :=
  (AddCircle.windingNumberIso (0 : T)).toMonoidHom.comp
    (FundamentalGroup.mapOfEq ((coordinate i).comp (ContinuousMap.subtypeVal _))
      (zcoord i))

private lemma readArm_pos (i : Bool) : readArm i (armLoop i) = Multiplicative.ofAdd 1 := by
  let f := (coordinate i).comp (ContinuousMap.subtypeVal (patch i : Set Rose))
  have eq :
    FundamentalGroup.mapOfEq f (zcoord i) (armLoop i) =
      FundamentalGroup.fromPath (.mk turn) := by
    erw [FundamentalGroup.mapOfEq_apply]; apply CategoryTheory.End.ext
    change
      ((Path.Homotopic.Quotient.mk (localPetal i)).map f).cast _ _ =
        Path.Homotopic.Quotient.mk turn
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    apply congrArg Path.Homotopic.Quotient.mk; apply Path.ext; funext t; cases i <;> rfl
  change (AddCircle.windingNumberIso (0 : T)) (FundamentalGroup.mapOfEq f _ _) = _
  rw [eq]; apply Multiplicative.toAdd.injective
  exact AddCircle.windingNumber_zsmulLoop 0 1

private def wedgeLift :=
  Monoid.Coprod.lift (inclusion false) (inclusion true)

private def intoWedge :
    Word →* Monoid.Coprod (FundamentalGroup U leftMark) (FundamentalGroup V rightMark) :=
  FreeGroup.lift
    (fun i : Bool ↦
      if i then Monoid.Coprod.inr (armLoop true)⁻¹
      else Monoid.Coprod.inl (armLoop false)⁻¹)

private lemma ontoMark : wedgeLift.comp intoWedge = marking := by
  apply FreeGroup.ext_hom; intro i; cases i
  · change inclusion false (armLoop false)⁻¹ = marking (FreeGroup.of false)
    rw [map_inv, arm_pos, mark_of]; rfl
  · change inclusion true (armLoop true)⁻¹ = marking (FreeGroup.of true)
    rw [map_inv, arm_pos, mark_of]; rfl

private lemma into_inj : Injective intoWedge := by
  let f :
    Monoid.Coprod (FundamentalGroup U leftMark) (FundamentalGroup V rightMark) →* Word :=
    Monoid.Coprod.lift (((zpowersHom _ A⁻¹)).comp (readArm false))
      (((zpowersHom _ B⁻¹)).comp (readArm true))
  have eq : f.comp intoWedge = MonoidHom.id _ := by
    apply FreeGroup.ext_hom; intro i
    cases i <;> simp [f, intoWedge, readArm_pos, zpowersHom_apply, MonoidHom.comp_apply]
  exact LeftInverse.injective (g := f) (DFunLike.congr_fun eq)

private lemma intersection_contract : ContractibleSpace (U ∩ V : Set Rose) := by
  let d (u : (U ∩ V : Set Rose)) (r : I) :=
    curve false (scale r.val u.val.val.1) (scale r.val u.val.val.2)
      (by
        rcases u.val.property with h | h
        · left; rw [h, scale0]
        · right; rw [h, scale0])
  have keep (u : (U ∩ V : Set Rose)) (r : I) : d u r ∈ U ∩ V :=
    ⟨scale_cut r u.property.1, scale_cut r u.property.2⟩
  let H (p : I × (U ∩ V : Set Rose)) : (U ∩ V : Set Rose) :=
    ⟨d p.2 (unitInterval.symm p.1), keep ..⟩
  have lineC (i : Bool) :
    Continuous (fun u : (U ∩ V : Set Rose) ↦ arg (coordinate i u.val)) := by
    apply continuous_iff_continuousAt.mpr; intro u
    apply
      (argC (z := coordinate i u.val)
            (by
              cases i
              · exact u.property.2
              · exact u.property.1)).comp
        (f := fun v : (U ∩ V : Set Rose) ↦ coordinate i v.val)
    exact ((coordinate i).continuous.comp continuous_subtype_val).continuousAt
  have scal (i : Bool) :
    Continuous
      (fun p : I × (U ∩ V : Set Rose) ↦
        scale (unitInterval.symm p.1).val (coordinate i p.2.val)) :=
    (AddCircle.continuous_mk' 1).comp
      (((continuous_subtype_val.comp unitInterval.continuous_symm).comp
            continuous_fst).mul
        ((lineC i).comp continuous_snd))
  have c : Continuous H := (curveC false (scal false) (scal true) _).subtype_mk _
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine
    ⟨center,
      ⟨{ toFun := H, continuous_toFun := c, map_zero_left := ?_, map_one_left := ?_ }⟩⟩
  · intro u; apply Subtype.ext; apply Subtype.ext
    change
      (scale (unitInterval.symm 0).val u.val.val.1,
          scale (unitInterval.symm 0).val u.val.val.2) =
        u.val.val
    rw [unitInterval.symm_zero]; exact Prod.ext (scale1 _) (scale1 _)
  · intro u; apply Subtype.ext; apply Subtype.ext
    change
      (scale (unitInterval.symm 1).val u.val.val.1,
          scale (unitInterval.symm 1).val u.val.val.2) =
        (0, 0)
    rw [unitInterval.symm_one]; simp [scale]

-- The cut petals overlap in a contractible cross. Thus the two-set kernel theorem
-- imposes no relations on the free product of the patch groups.
private lemma wedge_inj : Injective wedgeLift := by
  let _ := intersection_contract; rw [← MonoidHom.ker_eq_bot_iff]
  have eq :=
    FundamentalGroup.ker_vanKampen_two U V (patch false).isOpen (patch true).isOpen
      (by
        apply eq_univ_of_forall; intro x; rcases x.property with h | h
        · exact .inr (by change x.val.1 ≠ cut; rw [h]; exact cut_ne)
        · exact .inl (by change x.val.2 ≠ cut; rw [h]; exact cut_ne))
      (by simpa only [inter_self] using intersect false false)
      (by simpa only [inter_self] using intersect true true) (intersect false true)
      center
  change wedgeLift.ker = _ at eq; rw [eq]; apply Subgroup.normalClosure_eq_bot_iff.mpr
  rintro _ ⟨w, rfl⟩; rw [show w = 1 from Subsingleton.elim ..]; simp

/-- The isomorphism given by `marking` from the free group on $a,b$ onto the fundamental group of
`Rose` at `hub`. -/
def roseWords : Word ≃* FundamentalGroup Rose hub :=
  MulEquiv.ofBijective marking
    ⟨by rw [← ontoMark]; exact wedge_inj.comp into_inj, marking_surj⟩

lemma roseWords_of (i : Bool) : roseWords (FreeGroup.of i) =
    (FundamentalGroup.fromPath (.mk (petal i)))⁻¹ := mark_of i

/-- The class of the real number $x$ in $\mathbb R/\mathbb Z$. -/
def phase (x : ℝ) : T :=
  (x : T)

/-- Coordinatewise reduction modulo one, from $\mathbb R^2$ to $(\mathbb R/\mathbb Z)^2$. -/
@[expose]
def wrap :=
  Prod.map phase phase

/-- The inverse image of `Rose` under `wrap`; `in_grid` identifies it with the points of the plane
having an integer coordinate. -/
abbrev Grid :=
  (wrap ⁻¹' CyclicWedgeCover.base (0 : T) : Set (ℝ × ℝ))

/-- The restriction of `wrap` from `Grid` to `Rose`. -/
def projection : Grid → Rose :=
  (CyclicWedgeCover.base (0 : T)).restrictPreimage wrap

lemma in_grid (x y : ℝ) :
    (x, y) ∈ (Grid : Set (ℝ × ℝ)) ↔ (∃ m : ℤ, x = m) ∨ ∃ n : ℤ, y = n := by
  change ((x : T) = 0 ∨ (y : T) = 0) ↔ _
  simp only [AddCircle.coe_eq_zero_iff, zsmul_eq_mul, mul_one]
  exact or_congr (exists_congr (fun _ ↦ eq_comm)) (exists_congr (fun _ ↦ eq_comm))

lemma covering : IsCoveringMap projection :=
  ((AddCircle.isCoveringMap_coe (1 : ℝ)).prodMap
        (AddCircle.isCoveringMap_coe (1 : ℝ))).restrictPreimage
    _

private lemma int0 (n : ℤ) : ((n : ℝ) : T) = 0 :=
  (AddCircle.coe_eq_zero_iff ..).mpr ⟨n, by simp [zsmul_eq_mul]⟩

/-- The lattice point $v$, as a point of `Grid`. -/
def node (v : Vertex) : Grid :=
  ⟨((v.1 : ℝ), (v.2 : ℝ)), (in_grid ..).mpr (.inl ⟨v.1, rfl⟩)⟩

lemma over_node (v : Vertex) : projection (node v) = hub :=
  Subtype.ext (Prod.ext (int0 _) (int0 _))

private def gridPoint (i : Bool) (v : Vertex) (r : ℝ) : Grid :=
  if i then ⟨((v.1 : ℝ), (v.2 : ℝ) + r), (in_grid ..).mpr (.inl ⟨_, rfl⟩)⟩
  else ⟨((v.1 : ℝ) + r, (v.2 : ℝ)), (in_grid ..).mpr (.inr ⟨_, rfl⟩)⟩

/-- The lattice point $n$ steps from $v$: $(v_1+n,v_2)$ for `false` and $(v_1,v_2+n)$ for `true`. -/
def advance (i : Bool) (v : Vertex) (n : ℤ) : Vertex :=
  if i then (v.1, v.2 + n) else (v.1 + n, v.2)

private lemma gridC (i : Bool) (v : Vertex) : Continuous (gridPoint i v) := by
  cases i
  · exact (continuous_const.add continuous_id |>.prodMk continuous_const).subtype_mk _
  · exact (continuous_const.prodMk (continuous_const.add continuous_id)).subtype_mk _

private lemma grid0 (i : Bool) (v : Vertex) : gridPoint i v 0 = node v := by
  apply Subtype.ext; cases i <;> simp [gridPoint, node]

private lemma gridInt (i : Bool) (v : Vertex) (n : ℤ) :
    gridPoint i v n = node (advance i v n) := by
  apply Subtype.ext
  cases i <;> simp [gridPoint, node, advance]

/-- The straight path in `Grid` from `node v` to `node (advance i v n)`, horizontal for `false` and
vertical for `true`. -/
def leg (i : Bool) (v : Vertex) (n : ℤ) : Path (node v) (node (advance i v n)) where
  toFun t := gridPoint i v (n * t.val)
  continuous_toFun := (gridC i v).comp (continuous_const.mul continuous_subtype_val)
  source' := by rw [Set.Icc.coe_zero, mul_zero, grid0]
  target' := by rw [Set.Icc.coe_one, mul_one, gridInt]

lemma leg_above (i : Bool) (v : Vertex) (n : ℤ) (t : I) :
    projection (leg i v n t) = axis i (((n : ℝ) * t.val : ℝ) : T) := by
  cases i <;> apply Subtype.ext
  · change ((((v.1 : ℝ) + n * t.val : ℝ) : T), ((v.2 : ℝ) : T)) = (_, 0)
    rw [AddCircle.coe_add, int0, int0, zero_add]
  · change (((v.1 : ℝ) : T), (((v.2 : ℝ) + n * t.val : ℝ) : T)) = (0, _)
    rw [AddCircle.coe_add, int0, int0, zero_add]

private def trunk (v : Vertex) : Path (node (0, 0)) (node v) :=
  ((leg true (0, 0) v.2).trans
        ((leg false (0, v.2) v.1).cast
          (by apply congrArg node; change (_, (0 : ℤ) + _) = _; rw [zero_add]) rfl)).cast
    rfl
    (by
      apply congrArg node; rcases v with ⟨i, j⟩; change (i, j) = (0 + i, j)
      rw [zero_add])

instance gridConnected : PathConnectedSpace Grid := by
  have go (z : Grid) : Joined (node (0, 0)) z := by
    obtain ⟨⟨x, y⟩, h⟩ := z; rcases (in_grid x y).mp h with ⟨m, rfl⟩ | ⟨n, rfl⟩
    · let p : Path (node (m, 0)) (⟨(m, y), h⟩ : Grid) :=
        ⟨⟨fun t ↦ gridPoint true (m, 0) (t.val * y),
            (gridC ..).comp (continuous_subtype_val.mul continuous_const)⟩,
          by simp [gridPoint, node], by simp [gridPoint]⟩
      exact (Joined.trans ⟨trunk (m, 0)⟩ ⟨p⟩)
    · let p : Path (node (0, n)) (⟨(x, n), h⟩ : Grid) :=
        ⟨⟨fun t ↦ gridPoint false (0, n) (t.val * x),
            (gridC ..).comp (continuous_subtype_val.mul continuous_const)⟩,
          by simp [gridPoint, node], by simp [gridPoint]⟩
      exact (Joined.trans ⟨trunk (0, n)⟩ ⟨p⟩)
  exact ⟨⟨node (0, 0)⟩, fun u v ↦ (go u).symm.trans (go v)⟩

private lemma labels_onto : ∀ x : projection ⁻¹' { hub }, ∃ v : Vertex, x.val = node v := by
  rintro ⟨⟨⟨x, y⟩, h⟩, e⟩; change projection _ = hub at e
  have a : (x : T) = 0 := congrArg (fun z : Rose ↦ z.val.1) e
  have b : (y : T) = 0 := congrArg (fun z : Rose ↦ z.val.2) e
  obtain ⟨i, hi⟩ := (AddCircle.coe_eq_zero_iff ..).mp a
  obtain ⟨j, hj⟩ := (AddCircle.coe_eq_zero_iff ..).mp b
  simp only [zsmul_eq_mul, mul_one] at hi hj
  exact ⟨(i, j), Subtype.ext (Prod.ext hi.symm hj.symm)⟩

/-- The bijection from $\mathbb Z^2$ onto the fibre of `projection` over `hub` sending $v$ to
`node v`. -/
def labels : Vertex ≃ projection ⁻¹' { hub } := by
  apply
    Equiv.ofBijective
      (fun v : Vertex ↦ (⟨node v, over_node v⟩ : projection ⁻¹' { hub }))
  constructor
  · intro u v h; have e := congrArg (fun x : projection ⁻¹' { hub } ↦ x.val.val) h
    refine Prod.ext ?_ ?_
    · exact_mod_cast (show (u.1 : ℝ) = v.1 from congrArg Prod.fst e)
    · exact_mod_cast (show (u.2 : ℝ) = v.2 from congrArg Prod.snd e)
  · intro z; obtain ⟨v, h⟩ := labels_onto z; exact ⟨v, Subtype.ext h.symm⟩

/-- The monodromy action of the fundamental group of `Rose` at `hub` on the fibre over `hub`,
transported to $\mathbb Z^2$ through `labels`. -/
def mon :=
  labels.symm.permCongrHom.toMonoidHom.comp (covering.monodromyPerm hub)

private lemma actual_step (i : Bool) (p : Vertex) : mon (positive i) p = advance i p 1 := by
  apply labels.injective; change labels (labels.symm _) = labels _
  rw [labels.apply_symm_apply]; apply Subtype.ext
  exact
    (covering.monodromy_eq_apply_one (γ := petal i) (e := labels p) (Γ :=
          (leg i p 1).toContinuousMap)
          (funext
            (fun t ↦ (leg_above ..).trans (by rw [Int.cast_one, one_mul, petal_at])))
          (leg i p 1).source).trans
      (leg i p 1).target

private lemma shift_gen (i : Bool) :
    shift (FreeGroup.of i) = if i then (0, 1) else (1, 0) := by
  cases i
  · exact shift_a
  · exact shift_b

private lemma step_eq (i : Bool) (p : Vertex) :
    advance i p 1 = p + shift (FreeGroup.of i) := by
  rw [shift_gen]
  cases i <;> ext <;> simp [advance]

lemma transport (w : Word) (p : Vertex) : mon (roseWords w) p = p - shift w := by
  induction w using FreeGroup.induction_on generalizing p with
  | one =>
    rw [map_one, map_one, Equiv.Perm.one_apply, shift_one]
    exact (sub_zero _).symm
  | of i =>
    change mon (marking (FreeGroup.of i)) _ = _; rw [mark_of, map_inv]
    apply (mon (positive i)).symm_apply_eq.mpr; rw [actual_step, step_eq, sub_add_cancel]
  | inv_of i ih =>
    rw [map_inv, map_inv,
      show shift (FreeGroup.of i)⁻¹ = -shift (FreeGroup.of i) from by
        rw [← zpow_neg_one, shift_zpow, neg_one_zsmul]]
    apply (mon (roseWords (FreeGroup.of i))).symm_apply_eq.mpr; rw [ih]; abel
  | mul u v hu hv => rw [map_mul, map_mul, Equiv.Perm.mul_apply, hv, hu, shift_mul]; abel

/-- The homomorphism induced by `projection` from the fundamental group of `Grid` at `node p` to the
fundamental group of `Rose` at `hub`. -/
def projected (p : Vertex) :=
  FundamentalGroup.mapOfEq (x := node p) (y := hub)
    (⟨projection, covering.continuous⟩ : C(Grid, Rose)) (over_node p)

lemma image_commutator (p : Vertex) :
    (projected p).range = commutator (FundamentalGroup Rose hub) := by
  ext g
  obtain ⟨w, rfl⟩ := roseWords.surjective g
  rw [← map_commutator_of_surjective (f := roseWords.toMonoidHom) roseWords.surjective,
    Subgroup.mem_map_equiv, roseWords.symm_apply_apply, ← shift_zero]
  have e := covering.mem_range_mapOfEq_iff_monodromy_eq (labels p) (roseWords w)
  change _ ∈ (projected p).range ↔ _ at e; rw [e]
  rw [← labels.symm.injective.eq_iff, labels.symm_apply_apply]
  change mon (roseWords w) p = p ↔ _; rw [transport]; exact sub_eq_self

/-- The comb in `Grid`: its points on the vertical axis $x=0$ or on a horizontal line $y=n$ with
$n\in\mathbb Z$. -/
abbrev Comb :=
  { v : Grid // v.val.1 = 0 ∨ ∃ n : ℤ, v.val.2 = n }

private def squeeze (t : I) (v : Comb) : Comb := by
  let x := (1 - t.val) * v.val.val.1
  have mem : x = 0 ∨ ∃ n : ℤ, v.val.val.2 = n :=
    v.property.imp (fun h ↦ by simp [x, h]) id
  exact
    ⟨⟨(x, v.val.val.2), (in_grid ..).mpr (mem.imp (fun h ↦ ⟨0, by simpa using h⟩) id)⟩,
      mem⟩

private def foot (y : ℝ) : Comb :=
  ⟨⟨(0, y), (in_grid ..).mpr (.inl ⟨0, by simp⟩)⟩, .inl rfl⟩

private lemma footC : Continuous foot :=
  (continuous_const.prodMk continuous_id).subtype_mk _ |>.subtype_mk _

instance comb_contractible : ContractibleSpace Comb := by
  let Y (v : Comb) := v.val.val.2
  have yc : Continuous Y :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  let pos (v : Comb) := v.val.val.1
  have xc : Continuous pos :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  let f : C(Comb, Comb) := ⟨fun v ↦ foot (Y v), footC.comp yc⟩
  have cc : Continuous (Function.uncurry squeeze) := by
    apply Continuous.subtype_mk; apply Continuous.subtype_mk
    exact
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (xc.comp continuous_snd)).prodMk
        (yc.comp continuous_snd)
  let F : (ContinuousMap.id Comb).Homotopy f :=
    { toFun := Function.uncurry squeeze, continuous_toFun := cc,
      map_zero_left := by
        intro v; apply Subtype.ext; apply Subtype.ext
        refine Prod.ext ?_ (by rfl); change (1 - (0 : ℝ)) * v.val.val.1 = v.val.val.1
        ring,
      map_one_left := by
        intro v; apply Subtype.ext; apply Subtype.ext
        refine Prod.ext ?_ (by rfl); change (1 - (1 : ℝ)) * _ = 0; ring }
  let K : f.Homotopy (.const Comb (foot 0)) :=
    { toFun := fun p ↦ foot ((1 - p.1.val) * Y p.2),
      continuous_toFun :=
        footC.comp
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (yc.comp continuous_snd)),
      map_zero_left := by
        intro v; change foot ((1 - (0 : ℝ)) * _) = foot _
        rw [sub_zero, one_mul],
      map_one_left := by
        intro v; change foot ((1 - (1 : ℝ)) * _) = foot 0
        rw [sub_self, zero_mul] }
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨_, ⟨F.trans K⟩⟩

/-- The path in `Grid` from `node 0` to `node p` that runs along the vertical axis to $(0,p_2)$ and
then horizontally to $p$. -/
def combPath (p : Vertex) : Path (node 0) (node p) :=
  trunk p

lemma comb_path_in (p : Vertex) (t : I) :
    (combPath p t).val.1 = 0 ∨ ∃ n : ℤ, (combPath p t).val.2 = n := by
  unfold combPath trunk; simp only [Path.cast_coe, Path.trans_apply]; split_ifs
  · left; change ((0 : ℤ) : ℝ) = 0; norm_num
  · right; exact ⟨p.2, rfl⟩

/-- The loop at `node 0` that follows `combPath p`, crosses the vertical edge from $p$ to
$p+(0,1)$, and returns along `combPath` of $p+(0,1)$ reversed. -/
def chordLoop (p : Letters) : Path (node 0) (node 0) :=
  ((combPath p.val).trans (leg true p.val 1)).trans
    (combPath (advance true p.val 1)).symm

lemma chordLoop_eq (p : Letters) : chordLoop p =
    ((combPath p.val).trans (leg true p.val 1)).trans
      (combPath (advance true p.val 1)).symm := by unfold chordLoop; rfl

private def baseMap : C(Grid, Rose) :=
  ⟨projection, covering.continuous⟩

private def loopBelow {p q : Vertex} (P : Path (node p) (node q)) : Path hub hub :=
  (P.map baseMap.continuous).cast (over_node _).symm (over_node _).symm

private def readBelow {p q : Vertex} (P : Path (node p) (node q)) :=
  FundamentalGroup.fromPath (.mk (loopBelow P))

private lemma read_trans {p q r : Vertex} (P : Path (node p) (node q))
    (Q : Path (node q) (node r)) : readBelow (P.trans Q) = readBelow Q * readBelow P := by
  rw [FundamentalGroup.mul_def]; apply CategoryTheory.End.ext
  change
    Path.Homotopic.Quotient.mk (loopBelow (P.trans Q)) =
      (Path.Homotopic.Quotient.mk (loopBelow P)).trans
        (Path.Homotopic.Quotient.mk (loopBelow Q))
  rw [← Path.Homotopic.Quotient.mk_trans]; apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext; funext t
  change projection ((P.trans Q) t) = ((loopBelow P).trans (loopBelow Q)) t
  rw [Path.trans_apply, Path.trans_apply]; split_ifs <;> rfl

private lemma read_symm {p q : Vertex} (P : Path (node p) (node q)) :
    readBelow P.symm = (readBelow P)⁻¹ := by
  rw [FundamentalGroup.inv_def]
  apply CategoryTheory.End.ext
  change Path.Homotopic.Quotient.mk _ = (Path.Homotopic.Quotient.mk _).symm
  rw [← Path.Homotopic.Quotient.mk_symm]; rfl

private lemma read_eq_cast {p q r s : Vertex} (P : Path (node p) (node q))
    (a : node r = node p) (b : node s = node q) : readBelow (P.cast a b) = readBelow P :=
  by apply congrArg (fun l : Path hub hub ↦ FundamentalGroup.fromPath (.mk l)); rfl

private lemma read_leg (i : Bool) (p : Vertex) (n : ℤ) :
    readBelow (leg i p n) = (positive i) ^ n := by
  let circleLoop : Path (0 : T) 0 := (AddCircle.zsmulLoop 1 0 n).cast (by simp) (by simp)
  let β := FundamentalGroup.fromPath (.mk turn)
  let γ := FundamentalGroup.fromPath (.mk circleLoop)
  have hz : γ = β ^ n := by
    apply (AddCircle.windingNumberIso (0 : T)).injective
    rw [map_zpow]; apply Multiplicative.toAdd.injective
    change AddCircle.windingNumber γ = n • AddCircle.windingNumber β
    rw [show AddCircle.windingNumber γ = n from AddCircle.windingNumber_zsmulLoop 0 n,
      show AddCircle.windingNumber β = 1 from AddCircle.windingNumber_zsmulLoop 0 1]
    simp
  let f := FundamentalGroup.mapOfEq (axis i) (axis0 i)
  have e : f β = positive i := by
    unfold f β positive petal
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.mk_cast,
      Path.Homotopic.Quotient.mk_map]
  rw [← e, ← map_zpow, ← hz]; apply CategoryTheory.End.ext; unfold f
  rw [FundamentalGroup.mapOfEq_apply]
  change
    Path.Homotopic.Quotient.mk (loopBelow (leg i p n)) =
      ((Path.Homotopic.Quotient.mk circleLoop).map (axis i)).cast _ _
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  apply congrArg Path.Homotopic.Quotient.mk; apply Path.ext; funext t
  refine (leg_above i p n t).trans (congrArg (axis i) ?_)
  change (((n : ℝ) * t.val : ℝ) : T) = ((n • (t.val * 1 : ℝ) + 0 : ℝ) : T)
  simp [zsmul_eq_mul]

private lemma path_word (v : Vertex) :
    readBelow (combPath v) = (roseWords (spine v))⁻¹ := by
  unfold combPath trunk
  rw [read_eq_cast, read_trans, read_eq_cast, read_leg, read_leg]
  change _ = (marking (B ^ v.2 * A ^ v.1))⁻¹
  rw [map_mul, map_zpow, map_zpow, mark_of, mark_of, mul_inv_rev]
  simp only [inv_zpow, inv_inv]

/-- **Projection of a marked grid chord loop reads the corresponding commutator word.**

Identify the free group with the based rose fundamental group by sending its letters to the
reverse horizontal and vertical petals, respectively. The projection of the forward vertical
chord loop indexed by $(p,q)$, $p\ne0$, is the inverse of the image of $b^q a^p b a^{-p}
b^{-q-1}$ under that identification.

Source: Derived here for the free basis posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition
(PDF dated 26 October 2022), §1.A, Exercise 6, printed p. 86. -/
lemma read_loop (p : Letters) :
    projected 0 (FundamentalGroup.fromPath (.mk (chordLoop p))) =
      (roseWords (chord p))⁻¹ := by
  have eq :
    projected 0 (FundamentalGroup.fromPath (.mk (chordLoop p))) =
      readBelow (chordLoop p) := by
    unfold projected readBelow loopBelow
    erw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.mk_cast,
      Path.Homotopic.Quotient.mk_map]
    rfl
  rw [eq, chordLoop, read_trans, read_symm, read_trans, path_word, path_word, read_leg,
    zpow_one]
  change _ = (roseWords (spine p.val * B * (spine (advance true p.val 1))⁻¹))⁻¹
  rw [map_mul, map_mul, map_inv, show roseWords B = (positive true)⁻¹ from mark_of _,
    mul_inv_rev, mul_inv_rev]
  simp only [inv_inv]

private lemma proj_inj (p : Vertex) : Injective (projected p) := by
  let f : C(Grid, Rose) := ⟨projection, covering.continuous⟩
  have go {z : Rose} (e : f (node p) = z) : Injective (FundamentalGroup.mapOfEq f e) := by
    subst z; intro u v eq
    rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply] at eq
    apply CategoryTheory.End.ext
    apply covering.injective_path_homotopic_map (node p) (node p)
    simpa only [Path.Homotopic.Quotient.cast_rfl_rfl] using
      congrArg CategoryTheory.End.asHom eq
  exact go _

private def flip : FreeGroup Letters ≃* FreeGroup Letters := by
  let f := FreeGroup.lift (fun i : Letters ↦ (FreeGroup.of i)⁻¹)
  have eq : f.comp f = MonoidHom.id _ := by
    apply FreeGroup.ext_hom; intro i
    change f (f (FreeGroup.of i)) = _; simp [f]
  exact
    { f with
      invFun := f
      left_inv := DFunLike.congr_fun eq
      right_inv := DFunLike.congr_fun eq }

/-- An isomorphism from the free group on `Letters` onto the fundamental group of `Grid` at
`node 0`, built from `basis` after inverting each letter, `roseWords` and `projected 0`.
`grid_letter` shows that it sends each letter $p$ to the class of `chordLoop p`. -/
def gridBasis : FreeGroup Letters ≃* FundamentalGroup Grid (node 0) :=
  flip.trans
    (basis.trans
      ((roseWords.subgroupMap (commutator Word)).trans
        ((MulEquiv.subgroupCongr
              ((map_commutator_of_surjective (f := roseWords.toMonoidHom)
                    roseWords.surjective).trans
                (image_commutator 0).symm)).trans
          (MonoidHom.ofInjective (proj_inj 0)).symm)))

lemma grid_letter (p : Letters) :
    gridBasis (FreeGroup.of p) = FundamentalGroup.fromPath (.mk (chordLoop p)) := by
  apply proj_inj 0; rw [read_loop]; let f := MonoidHom.ofInjective (proj_inj 0)
  change (f (f.symm _)).val = _; rw [f.apply_symm_apply]
  change roseWords (basis (flip (FreeGroup.of p))).val = _
  rw [show flip (FreeGroup.of p) = (FreeGroup.of p)⁻¹ from FreeGroup.lift_apply_of,
    map_inv, Subgroup.coe_inv, map_inv, include_letter]

lemma positive_leg (p : Vertex) (n : ℤ) (t : I) :
    (leg false p n t).val = ((p.1 : ℝ) + n * t.val, (p.2 : ℝ)) ∧
      (leg true p n t).val = ((p.1 : ℝ), (p.2 : ℝ) + n * t.val) :=
  ⟨rfl, rfl⟩

private lemma covers_grid (z : Grid) :
    ∃ i : Bool, ∃ p : Vertex, ∃ t : I, z = leg i p 1 t := by
  obtain ⟨⟨x, y⟩, h⟩ := z
  have part (r : ℝ) : ∃ n : ℤ, ∃ t : I, r = (n : ℝ) + t.val :=
    ⟨⌊r⌋, ⟨r - ⌊r⌋, by linarith [Int.floor_le r], by linarith [Int.lt_floor_add_one r]⟩,
      by change r = ↑⌊r⌋ + (r - ⌊r⌋); ring⟩
  rcases (in_grid x y).mp h with ⟨m, rfl⟩ | ⟨n, rfl⟩
  · obtain ⟨n, t, eq⟩ := part y; refine ⟨true, (m, n), t, Subtype.ext ?_⟩
    change ((m : ℝ), y) = ((m : ℝ), n + ((1 : ℤ) : ℝ) * t.val)
    rw [Int.cast_one, one_mul, eq]
  · obtain ⟨m, t, eq⟩ := part x; refine ⟨false, (m, n), t, Subtype.ext ?_⟩
    change (x, (n : ℝ)) = (m + ((1 : ℤ) : ℝ) * t.val, (n : ℝ))
    rw [Int.cast_one, one_mul, eq]

lemma omitted (p : Vertex) (t : I) (h0 : 0 < t) (h1 : t < 1) :
    ((leg true p 1 t).val.1 = 0 ∨ ∃ k : ℤ, (leg true p 1 t).val.2 = k) ↔ p.1 = 0 := by
  rw [(positive_leg p 1 t).2, Int.cast_one]
  change ((p.1 : ℝ) = 0 ∨ ∃ k : ℤ, (p.2 : ℝ) + (1 : ℝ) * t.val = k) ↔ _
  rw [one_mul, Int.cast_eq_zero]; constructor
  · rintro (h | ⟨k, e⟩)
    · exact h
    · have l : (p.2 : ℝ) < k := by linarith [show (0 : ℝ) < t.val from h0]
      have u : (k : ℝ) < p.2 + 1 := by linarith [show t.val < 1 from h1]
      have a : p.2 < k := by exact_mod_cast l
      have b : k < p.2 + 1 := by exact_mod_cast u
      omega
  · exact Or.inl

private def move (d : Vertex) (z : Grid) : Grid :=
  ⟨((d.1 : ℝ) + z.val.1, (d.2 : ℝ) + z.val.2), by
    apply (in_grid ..).mpr
    rcases (in_grid ..).mp z.property with ⟨x, h⟩ | ⟨y, h⟩
    · left; exact ⟨d.1 + x, by rw [h, Int.cast_add]⟩
    · right; exact ⟨d.2 + y, by rw [h, Int.cast_add]⟩⟩

private lemma moveC (d : Vertex) : Continuous (move d) :=
  ((continuous_const.add (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_const.add (continuous_snd.comp continuous_subtype_val))).subtype_mk
    _

private lemma move_add (a b : Vertex) (x : Grid) : move (a + b) x = move a (move b x) :=
  by apply Subtype.ext; apply Prod.ext <;> simp [move, add_assoc]

private lemma move0 (x : Grid) : move 0 x = x := by
  apply Subtype.ext
  apply Prod.ext <;> simp [move]

private lemma move_node (d p : Vertex) : move d (node p) = node (d + p) := by
  apply Subtype.ext; apply Prod.ext <;> simp [move, node]

private lemma move_over (d : Vertex) (x : Grid) : projection (move d x) = projection x := by
  apply Subtype.ext
  change (((d.1 + x.val.1 : ℝ) : T), ((d.2 + x.val.2 : ℝ) : T)) = _
  rw [AddCircle.coe_add, AddCircle.coe_add, int0, int0, zero_add, zero_add]; rfl

private def leftD (g : Multiplicative Vertex) : deck projection :=
  ⟨{ toFun := move g.toAdd, invFun := move (-g.toAdd),
      left_inv := fun x ↦ by rw [← move_add, neg_add_cancel, move0],
      right_inv := fun x ↦ by rw [← move_add, add_neg_cancel, move0],
      continuous_toFun := moveC _, continuous_invFun := moveC _ },
    funext (move_over _)⟩

/-- The isomorphism from $\mathbb Z^2$, written multiplicatively, onto the deck group of
`projection` that sends $d$ to translation by $d$. -/
def deckGroup : Multiplicative Vertex ≃* deck projection := by
  let f : Multiplicative Vertex →* deck projection :=
    { toFun := leftD,
      map_one' := by apply Subtype.ext; apply Homeomorph.ext; exact move0,
      map_mul' := by
        intro a b; apply Subtype.ext; apply Homeomorph.ext
        exact move_add a.toAdd b.toAdd }
  apply MulEquiv.ofBijective f; constructor
  · intro a b eq; have h := congrArg (fun g : deck projection ↦ g • node 0) eq
    change move a.toAdd (node 0) = move b.toAdd (node 0) at h
    rw [move_node, move_node, add_zero, add_zero] at h
    apply Multiplicative.toAdd.injective; apply labels.injective; exact Subtype.ext h
  · intro d
    let z : projection ⁻¹' { hub } :=
      ⟨d • node 0, (deck.proj_smul d _).trans (over_node _)⟩
    obtain ⟨v, h⟩ := labels.surjective z
    refine ⟨Multiplicative.ofAdd v, covering.deck_eq_of_smul_eq (e := node 0) ?_⟩
    change move v (node 0) = z.val; rw [move_node, add_zero]
    exact congrArg Subtype.val h

/-- **The full deck group of the square-grid rose cover acts by integer translations.**

Under the identification of the full deck group with $\mathbb Z^2$, the transformation indexed
by $(p,q)$ sends every grid point $(x,y)$ to $(x+p,y+q)$.

Source: The grid and its translation action follow A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition
(PDF dated 26 October 2022), §1.3, Example 1.46, printed p. 77, restricted to the one-skeleton. The
full deck-group identification is derived here for the basis posed as an exercise in §1.A,
Exercise 6, printed p. 86. -/
lemma translate (v : Vertex) (x : Grid) :
    (deckGroup (Multiplicative.ofAdd v) • x).val =
      ((v.1 : ℝ) + x.val.1, (v.2 : ℝ) + x.val.2) := by rfl

lemma regular : IsQuotientCoveringMap projection (deck projection) := by
  let _ : PathConnectedSpace Rose :=
    ⟨⟨hub⟩, fun u v ↦ ⟨(fromHub u).symm.trans (fromHub v)⟩⟩
  apply covering.isQuotientCoveringMap_deck covering.surjective; intro x y e
  have sh {r s : ℝ} (eq : (r : T) = (s : T)) : ∃ n : ℤ, s = n + r := by
    have h : (↑(s - r) : T) = 0 := by rw [AddCircle.coe_sub, eq, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff ..).mp h; refine ⟨n, ?_⟩
    rw [zsmul_eq_mul, mul_one] at hn; linarith
  obtain ⟨a, ha⟩ := sh (congrArg (fun z : Rose ↦ z.val.1) e)
  obtain ⟨b, hb⟩ := sh (congrArg (fun z : Rose ↦ z.val.2) e)
  refine ⟨deckGroup (Multiplicative.ofAdd (a, b)), Subtype.ext ?_⟩; rw [translate]
  exact Prod.ext ha.symm hb.symm

/-- **The omitted vertical edges give a geometric free basis of the square grid.**

At the origin of the square grid the fundamental group is free on the integer pairs $(p,q)$
with $p\ne0$. Its generator for $(p,q)$ is the class of the loop that follows the comb to
$(p,q)$, traverses one positive vertical edge, and returns on the reversed comb path from
$(p,q+1)$.

Source: The oriented tree-path, edge and return-path basis follows A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition
(PDF dated 26 October 2022), Proposition 1A.2 and its preceding paragraph, printed pp. 84–85. The
choice of comb and signed indexing are derived here for the basis posed as an exercise in §1.A,
Exercise 6, printed p. 86. -/
lemma grid_basis_at :
    ∃ e : FreeGroup Letters ≃* FundamentalGroup Grid (node 0),
      ∀ d : Letters,
        e (FreeGroup.of d) = FundamentalGroup.fromPath (.mk (chordLoop d)) :=
  ⟨gridBasis, grid_letter⟩

/-- **The square grid covers the figure eight with the commutator subgroup at each vertex.**

The subspace of the plane where at least one coordinate is integral projects coordinatewise
modulo one to the union of the two circle axes. It is a path-connected quotient covering for
its deck group. Its based fundamental-group image at every lattice vertex is the commutator
subgroup downstairs. Each point of the grid lies on a positive horizontal or vertical unit
segment.

Source: The plane grid follows the one-skeleton in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition
(PDF dated 26 October 2022), §1.3, Example 1.46, printed p. 77. The marked covering calculation is
derived here for the basis posed as an exercise in §1.A, Exercise 6, printed p. 86. -/
theorem grid_cover :
    IsQuotientCoveringMap projection (deck projection) ∧
      PathConnectedSpace Grid ∧
        (∀ p : Vertex, (projected p).range = commutator (FundamentalGroup Rose hub)) ∧
          (∀ z : Grid, ∃ i : Bool, ∃ p : Vertex, ∃ t : I, z = leg i p 1 t) :=
  ⟨regular, gridConnected, image_commutator, covers_grid⟩

/-- **The omitted open edges of the grid comb are the vertical edges off the zero column.**

Keep every horizontal row of the square grid and the vertical axis in column zero. Every
interior point of a horizontal unit edge belongs to this comb. An interior point of the
positive vertical edge out of $(p,q)$ lies outside it if and only if $p\ne0$.

Source: Derived here for the free basis posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition
(PDF dated 26 October 2022), §1.A, Exercise 6, printed p. 86. -/
lemma branch_complement (p : Vertex) (t : I) (lo : 0 < t) (hi : t < 1) :
    ((leg false p 1 t).val.1 = 0 ∨ ∃ k : ℤ, (leg false p 1 t).val.2 = k) ∧
      (¬((leg true p 1 t).val.1 = 0 ∨ ∃ k : ℤ, (leg true p 1 t).val.2 = k) ↔ p.1 ≠ 0) :=
  ⟨.inr ⟨p.2, rfl⟩, not_congr (omitted p t lo hi)⟩

end GridComb
