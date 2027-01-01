/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.SphereSimplyConnected
public import MathlibExt.Topology.Sphere.StandardCover
public import MathlibExt.Topology.Algebra.Projectivization
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import MathlibExt.Topology.Covering.DeckTransformations
public import MathlibExt.Topology.Covering.BasedIsomorphism
public import MathlibExt.Topology.Covering.NumberOfSheets
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.VanKampenSurjectivity
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Tactic

/-!
# A Möbius band attached to the projective plane

The band is attached along its boundary to the usual one-skeleton of the real projective plane.
The total space consists of two unit spheres with an annulus joining their equators. The covering
projection, the action of its full deck group and the classes of the core and seam loops are
specified for every attaching homeomorphism. This is the space $Y$ in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §1.3, Exercise 21, printed p. 81.
-/

public section

noncomputable section
open Set Function Topology Metric
namespace MobiusProjectivePlane
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Set.Elem (sphere (0:V) 1)
local notation "P" => Projectivization ℝ V
local notation "J" => Set.Icc (-1:ℝ) 1
local notation "I" => unitInterval

abbrev Globe :=
  { z : ℂ × ℝ // Complex.normSq z.1 + z.2 ^ 2 = 1 }

private def pack (z : ℂ × ℝ) : V :=
  WithLp.toLp 2 ![z.1.re, z.1.im, z.2]

private def unpack (v : V) : ℂ × ℝ :=
  (⟨v 0, v 1⟩, v 2)

private lemma pack_mem (z : ℂ × ℝ) :
    pack z ∈ sphere (0 : V) 1 ↔ Complex.normSq z.1 + z.2 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm]
  have n : ‖pack z‖ ^ 2 = Complex.normSq z.1 + z.2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_succ, pack, Complex.normSq_apply]; ring
  constructor <;> intro h <;> nlinarith [norm_nonneg (pack z)]

private lemma pu (v : V) : pack (unpack v) = v := by ext i; fin_cases i <;> rfl

private lemma cp : Continuous pack := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi; intro i
  fin_cases i <;>
    first
    | exact Complex.continuous_re.comp continuous_fst
    | exact Complex.continuous_im.comp continuous_fst
    | exact continuous_snd

private lemma cu : Continuous unpack :=
  (Complex.equivRealProdCLM.symm.continuous.comp
        ((EuclideanSpace.proj 0).continuous.prodMk
          (EuclideanSpace.proj 1).continuous)).prodMk
    (EuclideanSpace.proj 2).continuous

def globeHomeomorph : Globe ≃ₜ S where
  toFun z := ⟨pack z.val, (pack_mem _).mpr z.property⟩
  invFun v := ⟨unpack v.val, (pack_mem _).mp ((pu v.val).symm ▸ v.property)⟩
  left_inv z := by rcases z with ⟨⟨⟨a, b⟩, h⟩, eq⟩; rfl
  right_inv v := Subtype.ext (pu v.val)
  continuous_toFun := (cp.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (cu.comp continuous_subtype_val).subtype_mk _

private instance sphereSC : SimplyConnectedSpace S :=
  simplyConnectedSpace_sphere_of_three_le_finrank (by simp)

private instance spherePC : LocallyPathConnectedSpace S :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _

instance globeSC : SimplyConnectedSpace Globe :=
  globeHomeomorph.toHomotopyEquiv.simplyConnectedSpace

instance globeLPC : LocallyPathConnectedSpace Globe :=
  globeHomeomorph.symm.locallyPathConnectedSpace

instance globeCompact : CompactSpace Globe :=
  globeHomeomorph.symm.compactSpace

def sphereLine (z : Globe) : P :=
  Projectivization.mk ℝ (pack z.val) (ne_zero_of_mem_unit_sphere (globeHomeomorph z))

lemma sphereLine_cont : Continuous sphereLine :=
  Projectivization.continuous_mk (cp.comp continuous_subtype_val) _

lemma sphereLine_surj : Surjective sphereLine := by
  intro p
  obtain ⟨v, h⟩ := Projectivization.exists_mk_sphere_eq p
  refine ⟨globeHomeomorph.symm v, ?_⟩
  exact
    (congrArg (fun v : S ↦ Projectivization.mk ℝ v.val (ne_zero_of_mem_unit_sphere v))
          (globeHomeomorph.apply_symm_apply v)).trans
      h

def anti (z : Globe) : Globe :=
  ⟨(-z.val.1, -z.val.2), by simpa using z.property⟩

lemma anti_anti (z : Globe) : anti (anti z) = z :=
  Subtype.ext (Prod.ext (neg_neg _) (neg_neg _))

private lemma apack (z : Globe) : pack (anti z).val = -pack z.val := by
  ext i
  fin_cases i <;> rfl

lemma sphereLine_eq (v w : Globe) : sphereLine v = sphereLine w ↔ v = w ∨ v = anti w := by
  constructor
  · intro h; obtain ⟨c, e⟩ := (Projectivization.mk_eq_mk_iff' ..).mp h
    have nu (u : Globe) : ‖pack u.val‖ = 1 :=
      mem_sphere_zero_iff_norm.mp ((pack_mem _).mpr u.property)
    have n : |c| = 1 := by simpa [norm_smul, Real.norm_eq_abs, nu] using congrArg norm e
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp n with rfl | rfl
    · left; apply globeHomeomorph.injective; apply Subtype.ext
      change pack v.val = pack w.val; simpa using e.symm
    · right; apply globeHomeomorph.injective; apply Subtype.ext
      change pack v.val = pack (anti w).val; rw [apack]; simpa using e.symm
  · rintro (rfl | rfl)
    · rfl
    · apply (Projectivization.mk_eq_mk_iff' ..).mpr
      exact ⟨-1, (neg_one_smul ..).trans (apack _).symm⟩

private lemma unit_sq (z : Circle) : Complex.normSq z.val = 1 := by
  rw [Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num

def equator (z : Circle) : Globe :=
  ⟨(z.val, 0), by simp⟩

lemma equator_height (u : Circle) : (equator u).val.2 = 0 := by rfl

lemma equator_inj : Injective equator := fun _ _ e ↦
  Subtype.ext (congrArg (fun z : Globe ↦ z.val.1) e)

private lemma eq_cont : Continuous equator :=
  (continuous_subtype_val.prodMk continuous_const).subtype_mk _

private lemma eq_flip (z : Circle) : anti (equator z) = equator (-z) := by
  apply Subtype.ext; exact Prod.ext rfl neg_zero

abbrev Total :=
  { x : Globe × J // x.1.val.2 = 0 ∨ x.2.val = 1 ∨ x.2.val = -1 }

def endAt : Bool → J
  | false => ⟨1, by constructor <;> norm_num⟩
  | true => ⟨-1, by constructor <;> norm_num⟩

def sphereAt (b : Bool) (v : Globe) : Total :=
  ⟨(v, endAt b), by
    cases b
    · exact Or.inr (.inl rfl)
    · exact Or.inr (.inr rfl)⟩

def bandAt (u : Circle) (t : J) : Total :=
  ⟨(equator u, t), .inl rfl⟩

lemma junction (b : Bool) (u : Circle) : sphereAt b (equator u) = bandAt u (endAt b) :=
  by rfl

lemma sphere_cont (b : Bool) : Continuous (sphereAt b) :=
  (continuous_id.prodMk continuous_const).subtype_mk _

lemma band_cont : Continuous (fun p : Circle × J ↦ bandAt p.1 p.2) :=
  ((eq_cont.comp continuous_fst).prodMk continuous_snd).subtype_mk _

private lemma eq_of_zero {v : Globe} (h : v.val.2 = 0) : ∃ u : Circle, equator u = v := by
  have n : ‖v.val.1‖ = 1 := by
    have e := v.property
    rw [h, Complex.normSq_eq_norm_sq] at e; nlinarith [norm_nonneg v.val.1]
  exact ⟨⟨v.val.1, mem_sphere_zero_iff_norm.mpr n⟩, Subtype.ext (Prod.ext rfl h.symm)⟩

lemma pieces (x : Total) : (∃ u t, bandAt u t = x) ∨ ∃ b v, sphereAt b v = x := by
  obtain ⟨⟨v, t⟩, h⟩ := x; rcases h with h | h | h
  · obtain ⟨u, rfl⟩ := eq_of_zero h; exact .inl ⟨u, t, rfl⟩
  · exact .inr ⟨false, v, Subtype.ext (Prod.ext rfl (Subtype.ext h.symm))⟩
  · exact .inr ⟨true, v, Subtype.ext (Prod.ext rfl (Subtype.ext h.symm))⟩

private def assemble : (Bool × Globe) ⊕ (Circle × J) → Total :=
  Sum.elim (fun p ↦ sphereAt p.1 p.2) (fun p ↦ bandAt p.1 p.2)

private lemma assembleQ : IsQuotientMap assemble := by
  have c : Continuous assemble :=
    continuous_sum_dom.mpr ⟨continuous_prod_of_discrete_left.mpr sphere_cont, band_cont⟩
  apply c.isClosedMap.isQuotientMap c; intro x
  rcases pieces x with ⟨u, t, h⟩ | ⟨b, v, h⟩
  · exact ⟨.inr (u, t), h⟩
  · exact ⟨.inl (b, v), h⟩

private instance angleLPC : LocallyPathConnectedSpace UnitAddCircle :=
  (QuotientAddGroup.isQuotientMap_mk
      (AddSubgroup.zmultiples (1 : ℝ))).locallyPathConnectedSpace

private instance circleLPC : LocallyPathConnectedSpace Circle :=
  (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).locallyPathConnectedSpace

private instance intervalLPC : LocallyPathConnectedSpace J :=
  (convex_Icc (𝕜 := ℝ) (-1 : ℝ) 1).locallyPathConnectedSpace ℝ

instance totalLPC : LocallyPathConnectedSpace Total :=
  assembleQ.locallyPathConnectedSpace

instance totalCompact : CompactSpace Total :=
  ⟨assembleQ.surjective.range_eq ▸ isCompact_range assembleQ.continuous⟩

-- Each open side contains one entire sphere and the annulus without its other endpoint.
-- Slide the height to the retained end; the overlap is a circle times an open interval.
private def patch (b : Bool) : TopologicalSpace.Opens Total :=
  ⟨{x | x.val.2 ≠ endAt (!b)},
    isOpen_ne_fun (continuous_snd.comp continuous_subtype_val) continuous_const⟩

private lemma apart (b : Bool) : endAt b ≠ endAt (!b) := by
  cases b <;> intro h <;> have e := congrArg Subtype.val h <;> norm_num [endAt] at e

private def inside (b : Bool) (v : Globe) : patch b :=
  ⟨sphereAt b v, apart b⟩

private def blend (t : I) (s u : J) : J :=
  ⟨(1 - t.val) * s.val + t.val * u.val, by
    constructor <;>
      nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr s.property.1),
        mul_nonneg t.property.1 (sub_nonneg.mpr u.property.1),
        mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr s.property.2),
        mul_nonneg t.property.1 (sub_nonneg.mpr u.property.2)]⟩

private lemma slide_end (b : Bool) (s : J) (h : s ≠ endAt (!b)) (t : I) :
    blend t s (endAt b) ≠ endAt (!b) := by
  have ne : s.val ≠ (endAt (!b)).val := fun e ↦ h (Subtype.ext e)
  intro eq; have E := congrArg Subtype.val eq; cases b
  · change (1 - t.val) * s.val + t.val * 1 = -1 at E; change s.val ≠ -1 at ne
    have hs : -1 < s.val := lt_of_le_of_ne s.property.1 ne.symm
    nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr s.property.2)]
  · change (1 - t.val) * s.val + t.val * (-1) = 1 at E; change s.val ≠ 1 at ne
    have hs : s.val < 1 := lt_of_le_of_ne s.property.2 ne
    nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr s.property.1)]

private lemma in_side {b : Bool} (x : patch b) :
    x.val.val.1.val.2 = 0 ∨ x.val.val.2 = endAt b := by
  rcases x.val.property with h | h | h
  · exact .inl h
  all_goals
    cases b <;>
      first
      | exact .inr (Subtype.ext h)
      | exact (x.property (Subtype.ext h)).elim

private def sweep (b : Bool) (p : I × (patch b)) : patch b :=
  ⟨⟨(p.2.val.val.1, blend p.1 (endAt b) p.2.val.val.2), by
      rcases in_side p.2 with h | h
      · exact .inl h
      · rw [h]
        have eq : blend p.1 (endAt b) (endAt b) = endAt b :=
          Subtype.ext (by dsimp [blend]; ring)
        rw [eq]; cases b
        · exact Or.inr (.inl rfl)
        · exact Or.inr (.inr rfl)⟩, by
    have e :
      blend p.1 (endAt b) p.2.val.val.2 =
        blend (unitInterval.symm p.1) p.2.val.val.2 (endAt b) :=
      Subtype.ext (by dsimp [blend, unitInterval.symm]; ring)
    exact fun h ↦ slide_end b _ p.2.property _ (e.symm.trans h)⟩

private def patchEquiv (b : Bool) : ContinuousMap.HomotopyEquiv (patch b) Globe := by
  let f : C(patch b, Globe) :=
    ⟨fun x ↦ x.val.val.1,
      continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)⟩
  let g : C(Globe, patch b) := ⟨inside b, (sphere_cont b).subtype_mk _⟩
  refine
    ⟨f, g,
      ⟨{ toFun := sweep b, continuous_toFun := ?_, map_zero_left := ?_,
          map_one_left := ?_ }⟩,
      ?_⟩
  · apply Continuous.subtype_mk; apply Continuous.subtype_mk; apply Continuous.prodMk
    · exact f.continuous.comp continuous_snd
    · apply Continuous.subtype_mk
      fun_prop
  · intro x; apply Subtype.ext; apply Subtype.ext; refine Prod.ext (by rfl) ?_
    apply Subtype.ext
    change
      (1 - ((0 : I) : ℝ)) * (endAt b).val + ((0 : I) : ℝ) * x.val.val.2.val =
        (endAt b).val
    simp
  · intro x; apply Subtype.ext; apply Subtype.ext; refine Prod.ext (by rfl) ?_
    apply Subtype.ext
    change
      (1 - ((1 : I) : ℝ)) * (endAt b).val + ((1 : I) : ℝ) * x.val.val.2.val =
        x.val.val.2.val
    simp
  · exact ContinuousMap.Homotopic.refl _

private instance patchSC (b : Bool) : SimplyConnectedSpace (patch b) :=
  (patchEquiv b).simplyConnectedSpace

def center : J :=
  ⟨0, by constructor <;> norm_num⟩

def baseLift : Total :=
  bandAt 1 center

private lemma middle (b : Bool) : baseLift ∈ patch b := by
  cases b <;> intro eq <;> have h := congrArg Subtype.val eq <;>
    norm_num [baseLift, bandAt, center, endAt] at h

private lemma cover (x : Total) : ∃ b, x ∈ patch b := by
  by_cases h : x.val.2 = endAt false
  · exact ⟨false, fun e ↦ apart false (h.symm.trans e)⟩
  · exact ⟨true, h⟩

instance totalPC : PathConnectedSpace Total := by
  have reach (x : Total) : Joined baseLift x := by
    obtain ⟨b, h⟩ := cover x
    exact
      ⟨(PathConnectedSpace.somePath (X := patch b) ⟨baseLift, middle b⟩ ⟨x, h⟩).map
          continuous_subtype_val⟩
  exact ⟨⟨baseLift⟩, fun x y ↦ (reach x).symm.trans (reach y)⟩

private lemma overlap : IsPathConnected ((patch false : Set Total) ∩ patch true) := by
  let K := Ioo (-1 : ℝ) 1; let a : K := ⟨0, by constructor <;> norm_num⟩
  let : PathConnectedSpace K :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Ioo (𝕜 := ℝ) (-1 : ℝ) 1).isPathConnected ⟨a, a.property⟩)
  let f (p : Circle × K) := bandAt p.1 ⟨p.2.val, p.2.property.1.le, p.2.property.2.le⟩
  have cf : Continuous f :=
    band_cont.comp
      (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
  have img : range f = ((patch false : Set Total) ∩ patch true) :=
    by
    ext x; constructor
    · rintro ⟨⟨u, t⟩, rfl⟩
      exact
        ⟨fun h ↦ t.property.1.ne (congrArg Subtype.val h).symm, fun h ↦
          t.property.2.ne (congrArg Subtype.val h)⟩
    · rintro ⟨h0, h1⟩; have ne0 : x.val.2.val ≠ -1 := fun e ↦ h0 (Subtype.ext e)
      have ne1 : x.val.2.val ≠ 1 := fun e ↦ h1 (Subtype.ext e)
      have eq := x.property.resolve_right (not_or.mpr ⟨ne1, ne0⟩)
      obtain ⟨u, eu⟩ := eq_of_zero eq
      exact
        ⟨(u,
            ⟨x.val.2.val, lt_of_le_of_ne x.val.2.property.1 ne0.symm,
              lt_of_le_of_ne x.val.2.property.2 ne1⟩),
          Subtype.ext (Prod.ext eu rfl)⟩
  exact img ▸ isPathConnected_range cf

instance totalSC : SimplyConnectedSpace Total := by
  have hc : TopologicalSpace.IsOpenCover patch := by
    apply TopologicalSpace.IsOpenCover.mk; apply top_unique; intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr (cover x)
  have inter (i j : Bool) : IsPathConnected ((patch i : Set Total) ∩ patch j) :=
    by
    cases i <;> cases j
    · rw [inter_self]
      exact
        isPathConnected_iff_pathConnectedSpace.mpr
          (inferInstanceAs (PathConnectedSpace (patch _)))
    · exact overlap
    · rw [inter_comm]; exact overlap
    · rw [inter_self]
      exact
        isPathConnected_iff_pathConnectedSpace.mpr
          (inferInstanceAs (PathConnectedSpace (patch _)))
  have null (g : FundamentalGroup Total baseLift) : g = 1 :=
    by
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
    obtain ⟨w, eq⟩ :=
      FundamentalGroup.exists_prod_loops_of_openCover patch middle hc
        (fun i j _ ↦ inter i j) p
    have a (l : Σ b, Path (⟨baseLift, middle b⟩ : patch b) ⟨baseLift, middle b⟩) :
      FundamentalGroup.map (ContinuousMap.subtypeVal (patch l.1 : Set Total)) _
          (FundamentalGroup.fromPath (.mk l.2)) =
        1 :=
      by
      let : SimplyConnectedSpace (patch l.1 : Set Total) := patchSC l.1
      rw [Subsingleton.elim (FundamentalGroup.fromPath _) 1, map_one]
    have h : g = FundamentalGroup.fromPath (.mk p) := by rw [hp]
    rw [h, ← eq]; clear eq
    induction w with
    | nil => rfl
    | cons l w ih =>
      exact
        (congrArg₂ (fun x y : FundamentalGroup Total baseLift ↦ x * y) (a l) ih).trans
          (one_mul _)
  rw [simply_connected_iff_loops_nullhomotopic]; refine ⟨inferInstance, ?_⟩; intro x p
  apply Path.Homotopic.Quotient.exact
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x baseLift
  have h : FundamentalGroup.fromPath (.mk p) = 1 :=
    e.injective ((null _).trans e.map_one.symm)
  exact congrArg (fun g : FundamentalGroup Total x ↦ g.asHom) h

/-! ## The cyclic action on the annulus and the two spheres -/
local notation "Cyclic" => Multiplicative (ZMod 4)

@[expose]
def generator : Cyclic :=
  Multiplicative.ofAdd 1

def flip (t : J) : J :=
  ⟨-t.val, by constructor <;> linarith [t.property.1, t.property.2]⟩

private lemma height (x : Total) : x.val.2.val ^ 2 * x.val.1.val.2 = x.val.1.val.2 := by
  rcases x.property with h | h | h <;> rw [h] <;> ring

def quarter (x : Total) : Total := by
  let a := x.val.1.val.1; let z := x.val.1.val.2; let t := x.val.2.val
  have h : Complex.normSq (Complex.I * a) + (t * z) ^ 2 = 1 := by
    rw [map_mul, Complex.normSq_I, one_mul]; have e := height x
    change t ^ 2 * z = z at e; have n := x.val.1.property
    change Complex.normSq a + z ^ 2 = 1 at n; linear_combination n + z * e
  refine ⟨(⟨(Complex.I * a, t * z), h⟩, flip x.val.2), ?_⟩
  rcases x.property with e | e | e
  · exact .inl (by change t * z = 0; rw [show z = 0 from e, mul_zero])
  · exact .inr (.inr (by change -x.val.2.val = -1; rw [e]))
  · exact .inr (.inl (by change -x.val.2.val = 1; rw [e]; norm_num))

private lemma cq : Continuous quarter := by
  apply Continuous.subtype_mk; apply Continuous.prodMk
  · apply Continuous.subtype_mk
    fun_prop
  · apply Continuous.subtype_mk
    fun_prop

lemma twice (x : Total) : (quarter (quarter x)).val = (anti x.val.1, x.val.2) := by
  apply Prod.ext
  · apply Subtype.ext; apply Prod.ext
    · change Complex.I * (Complex.I * x.val.1.val.1) = -x.val.1.val.1
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
    · change (-x.val.2.val) * (x.val.2.val * x.val.1.val.2) = -x.val.1.val.2
      linear_combination -(height x)
  · apply Subtype.ext; exact neg_neg _

private lemma fourth (x : Total) : quarter (quarter (quarter (quarter x))) = x := by
  apply Subtype.ext; rw [twice, twice]; exact Prod.ext (anti_anti _) rfl

private lemma half_free (x : Total) : quarter (quarter x) ≠ x := by
  intro e
  have v : anti x.val.1 = x.val.1 :=
    (congrArg Prod.fst (twice x)).symm.trans (congrArg (fun z : Total ↦ z.val.1) e)
  have n := congrArg (fun v : Globe ↦ pack v.val) v; rw [apack] at n
  exact ne_neg_of_mem_unit_sphere ℝ (globeHomeomorph x.val.1) (Subtype.ext n.symm)

@[expose]
def iter (g : ZMod 4) :=
  quarter^[g.val]

instance cyclicAction : MulAction Cyclic Total where
  smul g x := iter g.toAdd x
  one_smul _ := by rfl
  mul_smul g h
    x := by
    change iter (g.toAdd + h.toAdd) x = iter g.toAdd (iter h.toAdd x)
    generalize g.toAdd = u; generalize h.toAdd = v
    fin_cases u <;> fin_cases v <;>
      first
      | rfl
      | exact (fourth _).symm

instance contAction : ContinuousConstSMul Cyclic Total :=
  ⟨fun g ↦ cq.iterate g.toAdd.val⟩

lemma generator_at (x : Total) : generator • x = quarter x := by rfl

private lemma free (g : Cyclic) (x : Total) (h : g • x = x) : g = 1 := by
  change iter g.toAdd x = x at h; change g.toAdd = 0; generalize g.toAdd = u at *
  fin_cases u
  · rfl
  · change quarter x = x at h; exact (half_free x ((congrArg quarter h).trans h)).elim
  · exact (half_free x h).elim
  · change quarter (quarter (quarter x)) = x at h
    have e : quarter x = x := (congrArg quarter h).symm.trans (fourth x)
    exact (half_free x ((congrArg quarter e).trans e)).elim

instance cancelAction : IsCancelSMul Cyclic Total where
  left_cancel' g x y h := by simpa using congrArg (g⁻¹ • ·) h
  right_cancel' g h x
    e := by
    apply inv_mul_eq_one.mp; apply free (g⁻¹ * h) x
    rw [mul_smul, ← e, inv_smul_smul]

abbrev Orbit :=
  MulAction.orbitRel.Quotient Cyclic Total

def orbitMap (x : Total) : Orbit :=
  Quotient.mk _ x

lemma orbitCover : IsQuotientCoveringMap orbitMap Cyclic :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul ..

lemma orbit_equal (x y : Total) : orbitMap x = orbitMap y ↔ ∃ g : Cyclic, g • x = y := by
  rw [eq_comm]; exact orbitCover.apply_eq_iff_mem_orbit

lemma orbit_four (y : Orbit) : Nat.card (orbitMap ⁻¹' { y }) = 4 := by
  obtain ⟨x, rfl⟩ := orbitCover.surjective y
  exact
    (Nat.card_congr (orbitCover.fiberEquivGroup ⟨x, rfl⟩)).trans
      (show Nat.card (ZMod 4) = 4 from Nat.card_zmod _)

/-! ## The boundary circle and its reparametrizations -/
abbrev square (u : Circle) :=
  u ^ 2

private lemma squareQ : IsCoveringMap square :=
  (Circle.isQuotientCoveringMap_npow 2).isCoveringMap

private lemma squareOnto : Surjective square :=
  (Circle.isQuotientCoveringMap_npow 2).surjective

private lemma eq_square {u v : Circle} : square u = square v ↔ u = v ∨ u = -v := by
  constructor
  · intro e; have h : (u : ℂ) ^ 2 = (v : ℂ) ^ 2 := congrArg Subtype.val e
    exact
      (sq_eq_sq_iff_eq_or_eq_neg.mp h).imp (fun e ↦ Subtype.ext e)
        (fun e ↦ Subtype.ext e)
  · rintro (rfl | rfl)
    · rfl
    · apply Subtype.ext; change (-(v : ℂ)) ^ 2 = (v : ℂ) ^ 2; ring

private lemma antipodal_ne (u : Circle) : -u ≠ u := fun e ↦
  ne_neg_of_mem_unit_sphere ℂ u e.symm

private def twoPoints {A : Type*} {f : Circle → A} (x : Circle)
    (hf : ∀ z, f z = f x ↔ z = x ∨ z = -x) : Bool ≃ f ⁻¹' {f x} := by
  let v : Bool → f ⁻¹' {f x} := fun k ↦
    if k then ⟨-x, (hf _).mpr (.inr rfl)⟩ else ⟨x, rfl⟩
  refine Equiv.ofBijective v ⟨?_, ?_⟩
  · rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) eq <;>
      first
      | rfl
      | exact (antipodal_ne x (congrArg Subtype.val eq)).elim
      | exact (antipodal_ne x (congrArg Subtype.val eq).symm).elim
  · intro j; rcases (hf j.val).mp j.property with h | h
    · exact ⟨false, Subtype.ext h.symm⟩
    · exact ⟨true, Subtype.ext h.symm⟩

-- The fundamental group of the circle has a unique subgroup of each possible index.
-- Thus changing boundary coordinates preserves the subgroup of the squaring cover,
-- even when the change reverses orientation.
private lemma index_determines (x : UnitAddCircle)
    (H K : Subgroup (FundamentalGroup UnitAddCircle x)) (h : H.index = K.index) :
    H = K := by
  let e := AddCircle.windingNumberIso x
  let subs (A : Subgroup (FundamentalGroup UnitAddCircle x)) : AddSubgroup ℤ :=
    (A.map e.toMonoidHom).toAddSubgroup
  have index (A : Subgroup (FundamentalGroup UnitAddCircle x)) :
    (subs A).index = A.index := Subgroup.index_toAddSubgroup.trans (A.index_map_equiv e)
  have form (A : Subgroup (FundamentalGroup UnitAddCircle x)) :
    subs A = AddSubgroup.zmultiples (A.index : ℤ) := by
    obtain ⟨v, hv⟩ := (subs A).isAddCyclic_iff_exists_zmultiples_eq.mp inferInstance
    rw [← index A, ← hv, Int.index_zmultiples, Int.zmultiples_natAbs]
  have eq : subs H = subs K :=
    (form H).trans
      ((congrArg (fun m : ℕ ↦ AddSubgroup.zmultiples (m : ℤ)) h).trans (form K).symm)
  ext g; have iff := SetLike.ext_iff.mp eq (e g).toAdd
  change e g ∈ H.map e.toMonoidHom ↔ e g ∈ K.map e.toMonoidHom at iff; simpa using iff

private lemma lift_boundary (h : Circle ≃ₜ Circle) :
    ∃ u : Circle ≃ₜ Circle, (∀ c, square (u c) = h (square c)) ∧ ∀ c, u (-c) = -u c := by
  let A : Circle ≃ₜ UnitAddCircle :=
    (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm
  let p (c : Circle) := A (h (square c)); let q (c : Circle) := A (square c)
  obtain ⟨v, hv⟩ := squareOnto (h (square 1)); let x := p 1
  let ec : p ⁻¹' { x } := ⟨1, rfl⟩; let fc : q ⁻¹' { x } := ⟨v, congrArg A hv⟩
  have hp : IsCoveringMap p := (squareQ.homeomorph_comp h).homeomorph_comp A
  have hq : IsCoveringMap q := squareQ.homeomorph_comp A
  have a (c : Circle) : p c = p 1 ↔ c = 1 ∨ c = -1 := by
    unfold p
    rw [A.injective.eq_iff, h.injective.eq_iff, eq_square]
  have b (c : Circle) : q c = q v ↔ c = v ∨ c = -v := by
    unfold q
    rw [A.injective.eq_iff, eq_square]
  have cp : Nat.card (p ⁻¹' { x }) = 2 :=
    (Nat.card_congr (twoPoints 1 a).symm).trans (by simp)
  have cq : Nat.card (q ⁻¹' { x }) = 2 := by
    rw [← show q v = x from fc.property]
    exact (Nat.card_congr (twoPoints v b).symm).trans (by simp)
  obtain ⟨u, _, hu⟩ :=
    (IsCoveringMap.exists_based_homeomorph_iff_range_eq hp hq ec fc).mpr
      (index_determines _ _ _
        ((hp.natCard_fiber_eq_index ec).symm.trans
          (cp.trans (cq.symm.trans (hq.natCard_fiber_eq_index fc)))))
  have overEq (c : Circle) : square (u c) = h (square c) := A.injective (congrFun hu c)
  refine ⟨u, overEq, fun c ↦ ?_⟩
  rcases
    eq_square.mp
      ((overEq (-c)).trans
        ((congrArg h (eq_square.mpr (.inr rfl))).trans (overEq c).symm)) with
    no | yes
  · exact (antipodal_ne c (u.injective no)).elim
  · exact yes

-- Longitude can be reparametrized at every height. At either pole its entire circle collapses.
private def lon (p : Circle × J) : Globe :=
  ⟨((Real.sqrt (1 - p.2.val ^ 2) : ℂ) * p.1.val, p.2.val),
    by
    have h := p.2.property
    have pos : 0 ≤ 1 - p.2.val ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h.1)]
    rw [map_mul, unit_sq, Complex.normSq_ofReal, Real.mul_self_sqrt pos, mul_one]; ring⟩

private lemma lonC : Continuous lon := by
  apply Continuous.subtype_mk
  change
    Continuous
      (fun p : Circle × J ↦ ((Real.sqrt (1 - p.2.val ^ 2) : ℂ) * p.1.val, p.2.val))
  fun_prop

private lemma lonQ : IsQuotientMap lon := by
  apply lonC.isClosedMap.isQuotientMap lonC; rintro ⟨⟨z, h⟩, e⟩
  change Complex.normSq z + h ^ 2 = 1 at e
  have ez := Complex.normSq_nonneg z; let b : J := ⟨h, by constructor <;> nlinarith⟩
  have root : Real.sqrt (1 - h ^ 2) = ‖z‖ := by
    rw [show 1 - h ^ 2 = Complex.normSq z by linarith, Complex.normSq_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  by_cases hx : z = 0
  · refine ⟨(1, b), Subtype.ext (Prod.ext ?_ rfl)⟩
    change (Real.sqrt (1 - h ^ 2) : ℂ) * 1 = z; rw [root, hx, norm_zero]; norm_num
  · let c : Circle :=
      ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by simp [hx])⟩
    refine ⟨(c, b), Subtype.ext (Prod.ext ?_ rfl)⟩
    change (Real.sqrt (1 - h ^ 2) : ℂ) * (z / (‖z‖ : ℂ)) = z; rw [root]
    field_simp [norm_ne_zero_iff.mpr hx]

private lemma lon_ext (p q : Circle × J) :
    lon p = lon q ↔ p.2 = q.2 ∧ (p.1 = q.1 ∨ Real.sqrt (1 - p.2.val ^ 2) = 0) := by
  rcases p with ⟨u, t⟩; rcases q with ⟨v, s⟩; constructor
  · intro e; obtain rfl : t = s := Subtype.ext (congrArg (fun z : Globe ↦ z.val.2) e)
    refine ⟨rfl, ?_⟩; have h := congrArg (fun z : Globe ↦ z.val.1) e
    by_cases h0 : Real.sqrt (1 - t.val ^ 2) = 0
    · exact .inr h0
    · exact
        .inl
          (Subtype.ext
            (mul_left_cancel₀ (by exact_mod_cast h0 : (Real.sqrt (1 - t.val ^ 2) : ℂ) ≠ 0)
              h))
  · change t = s ∧ (u = v ∨ Real.sqrt (1 - t.val ^ 2) = 0) → _; rintro ⟨rfl, e | e⟩
    · rw [e]
    · apply Subtype.ext; refine Prod.ext ?_ (by rfl)
      change
        (Real.sqrt (1 - t.val ^ 2) : ℂ) * u.val = (Real.sqrt (1 - t.val ^ 2) : ℂ) * v.val
      rw [e]; simp

private def lp : C(Circle × J, Globe) :=
  ⟨lon, lonC⟩

private def lonNew (u : Circle ≃ₜ Circle) : C(Circle × J, Globe) :=
  ⟨fun p ↦ lon (u p.1, p.2),
    lonC.comp ((u.continuous.comp continuous_fst).prodMk continuous_snd)⟩

private lemma lonFactors (u : Circle ≃ₜ Circle) : FactorsThrough (lonNew u) lp :=
  fun p q e ↦
  (lon_ext _ _).mpr ⟨((lon_ext p q).mp e).1, ((lon_ext p q).mp e).2.imp (congrArg u) id⟩

private def turnLongitude (u : Circle ≃ₜ Circle) : C(Globe, Globe) :=
  (show IsQuotientMap lp from lonQ).lift (lonNew u) (lonFactors u)

private lemma lon_at (u : Circle ≃ₜ Circle) (p : Circle × J) :
    turnLongitude u (lon p) = lon (u p.1, p.2) :=
  DFunLike.congr_fun ((show IsQuotientMap lp from lonQ).lift_comp _ (lonFactors u)) p

private lemma lonFlip (p : Circle × J) : lon (-p.1, flip p.2) = anti (lon p) := by
  apply Subtype.ext; refine Prod.ext ?_ (by rfl)
  change
    (Real.sqrt (1 - (-p.2.val) ^ 2) : ℂ) * (-(p.1 : ℂ)) =
      -((Real.sqrt (1 - p.2.val ^ 2) : ℂ) * p.1.val)
  rw [neg_sq, mul_neg]

private lemma lon_eq (u : Circle) : lon (u, center) = equator u := by
  apply Subtype.ext
  refine Prod.ext ?_ (by rfl); change (Real.sqrt (1 - (0 : ℝ) ^ 2) : ℂ) * u.val = u.val
  norm_num

private lemma turn_anti (u : Circle ≃ₜ Circle) (h : ∀ z, u (-z) = -u z) (v : Globe) :
    turnLongitude u (anti v) = anti (turnLongitude u v) := by
  obtain ⟨p, rfl⟩ := lonQ.surjective v; rw [← lonFlip, lon_at, lon_at, ← lonFlip]
  exact congrArg (fun w ↦ lon (w, flip p.2)) (h p.1)

private lemma turn_eq (u : Circle ≃ₜ Circle) (v : Circle) :
    turnLongitude u (equator v) = equator (u v) := by rw [← lon_eq, lon_at, ← lon_eq]

private lemma turn_inv (u : Circle ≃ₜ Circle) (x : Globe) :
    turnLongitude u.symm (turnLongitude u x) = x := by
  obtain ⟨⟨v, t⟩, rfl⟩ := lonQ.surjective x; rw [lon_at, lon_at]
  exact congrArg (fun c ↦ lon (c, t)) (u.symm_apply_apply v)

abbrev Axis :=
  { p : P // ∃ z : Circle, sphereLine (equator z) = p }

def axisPoint (u : Circle) : Axis :=
  ⟨sphereLine (equator u), ⟨u, rfl⟩⟩

private lemma axisC : Continuous axisPoint :=
  (sphereLine_cont.comp eq_cont).subtype_mk _

private lemma axisQ : IsQuotientMap axisPoint :=
  axisC.isClosedMap.isQuotientMap axisC
    (fun p ↦ by obtain ⟨u, hu⟩ := p.property; exact ⟨u, Subtype.ext hu⟩)

private lemma axis_pair (u v : Circle) :
    axisPoint u = axisPoint v ↔ square u = square v := by
  rw [Subtype.ext_iff, eq_square]; change sphereLine _ = sphereLine _ ↔ _
  rw [sphereLine_eq, eq_flip, equator_inj.eq_iff, equator_inj.eq_iff]

private def squareCM : C(Circle, Circle) :=
  ⟨square, squareQ.continuous⟩

private def axisCM : C(Circle, Axis) :=
  ⟨axisPoint, axisC⟩

private lemma sqQ : IsQuotientMap squareCM :=
  squareQ.isQuotientMap squareOnto

private lemma axQ : IsQuotientMap axisCM :=
  axisQ

def axisParam : Circle ≃ₜ Axis :=
  (sqQ.homeomorph.symm.trans
        (Homeomorph.Quotient.congrRight (r := Setoid.ker squareCM) (r' :=
          Setoid.ker axisCM) (fun x y ↦ (axis_pair x y).symm))).trans
    axQ.homeomorph

lemma axis_at (u : Circle) : axisParam (square u) = axisPoint u := by
  change
    axQ.homeomorph
        ((Homeomorph.Quotient.congrRight (r := Setoid.ker squareCM) (r' :=
            Setoid.ker axisCM) (fun x y ↦ (axis_pair x y).symm))
          (sqQ.homeomorph.symm (squareCM u))) =
      _
  rw [show sqQ.homeomorph.symm (squareCM u) = Quotient.mk _ u from
      sqQ.homeomorph.symm_apply_eq.mpr rfl]
  rfl

variable (h : Circle ≃ₜ Axis)

private def ang : Circle ≃ₜ Circle := by
  classical
    exact
    if h = axisParam then Homeomorph.refl _
    else (lift_boundary (h.trans axisParam.symm)).choose

private lemma ang_flip (z : Circle) : ang h (-z) = -ang h z := by
  unfold ang; split_ifs
  · rfl
  · exact (lift_boundary (h.trans axisParam.symm)).choose_spec.2 z

private lemma ang_over (z : Circle) : axisPoint (ang h z) = h (square z) := by
  unfold ang; split_ifs with e
  · subst h; exact (axis_at z).symm
  · rw [← axis_at]
    exact
      (congrArg axisParam
            ((lift_boundary (h.trans axisParam.symm)).choose_spec.1 z)).trans
        (axisParam.apply_symm_apply _)

private lemma inv_flip (z : Circle) : (ang h).symm (-z) = -(ang h).symm z :=
  (ang h).injective
    (by rw [Homeomorph.apply_symm_apply, ang_flip, Homeomorph.apply_symm_apply])

def spin : Circle :=
  ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

private lemma spin_sq : spin ^ 2 = -1 :=
  Subtype.ext (by change Complex.I ^ 2 = -1; exact Complex.I_sq)

private lemma spin_square (z : Circle) : square (spin * z) = -square z := by
  apply Subtype.ext; change (Complex.I * (z : ℂ)) ^ 2 = -((z : ℂ) ^ 2)
  rw [mul_pow, Complex.I_sq, neg_one_mul]

def rotate (c : Circle) (v : Globe) : Globe :=
  ⟨(c.val * v.val.1, v.val.2), by rw [map_mul, unit_sq, one_mul]; exact v.property⟩

private lemma rotC (c : Circle) : Continuous (rotate c) :=
  ((continuous_const.mul (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk
    _

private lemma rot_rot (c d : Circle) (v : Globe) :
    rotate c (rotate d v) = rotate (c * d) v :=
  Subtype.ext (Prod.ext (mul_assoc ..).symm rfl)

private lemma rot_one (v : Globe) : rotate 1 v = v :=
  Subtype.ext (Prod.ext (one_mul _) rfl)

private lemma rot_eq (c z : Circle) : rotate c (equator z) = equator (c * z) := by rfl

private def revLat (v : Globe) : Globe :=
  ⟨(v.val.1, -v.val.2), by simpa only [neg_sq] using v.property⟩

private lemma top_step (v : Globe) :
    quarter (sphereAt false v) = sphereAt true (rotate spin v) := by
  apply Subtype.ext
  refine Prod.ext (Subtype.ext (Prod.ext rfl (one_mul _))) (Subtype.ext rfl)

private lemma bot_step (v : Globe) :
    quarter (sphereAt true v) = sphereAt false (anti (rotate spin⁻¹ v)) := by
  apply Subtype.ext
  refine Prod.ext (Subtype.ext (Prod.ext ?_ (neg_one_mul _))) (Subtype.ext (neg_neg _))
  change Complex.I * v.val.1 = -((Complex.I)⁻¹ * v.val.1)
  rw [Complex.inv_I, neg_mul, neg_neg]

private lemma band_step (z : Circle) (t : J) :
    quarter (bandAt z t) = bandAt (spin * z) (flip t) := by
  apply Subtype.ext
  refine Prod.ext (Subtype.ext (Prod.ext rfl (mul_zero _))) rfl

private lemma oq : IsQuotientMap orbitMap :=
  orbitCover.toIsQuotientMap

private lemma orbit_step (x : Total) : orbitMap (quarter x) = orbitMap x :=
  ((orbit_equal ..).mpr ⟨generator, rfl⟩).symm

private lemma orbit_anti (v : Globe) :
    orbitMap (sphereAt false (anti v)) = orbitMap (sphereAt false v) := by
  have e : quarter (quarter (sphereAt false v)) = sphereAt false (anti v) :=
    Subtype.ext (twice _)
  rw [← e, orbit_step, orbit_step]

private lemma orbit_boundary (z : Circle) (t : J) :
    orbitMap (bandAt (-z) t) = orbitMap (bandAt z t) := by
  have e : quarter (quarter (bandAt z t)) = bandAt (-z) t :=
    Subtype.ext ((twice _).trans (Prod.ext (eq_flip z) rfl))
  rw [← e, orbit_step, orbit_step]

abbrev Band :=
  Quot (fun (x y : Circle × J) ↦ y = (-x.1, flip x.2))

def bandPoint (z : Circle) (t : J) : Band :=
  Quot.mk _ (z, t)

lemma band_flip (z : Circle) (t : J) : bandPoint z t = bandPoint (-z) (flip t) :=
  Quot.sound rfl

def rim (z : Circle) : Band :=
  bandPoint z (endAt false)

def boundaryRel (v w : P ⊕ Band) : Prop :=
  ∃ c : Circle, v = Sum.inr (rim c) ∧ w = Sum.inl (h c).val

abbrev Space :=
  Quot (boundaryRel h)

def planeIn (p : P) : Space h :=
  Quot.mk _ (Sum.inl p)

def bandIn (b : Band) : Space h :=
  Quot.mk _ (Sum.inr b)

lemma attach (c : Circle) : bandIn h (rim c) = planeIn h (h c).val :=
  Quot.sound ⟨c, rfl, rfl⟩

private lemma cplane : Continuous (planeIn h) :=
  continuous_quot_mk.comp continuous_inl

private lemma cband : Continuous (bandIn h) :=
  continuous_quot_mk.comp continuous_inr

private lemma cmark : Continuous (fun z : Circle × J ↦ bandPoint z.1 z.2) :=
  continuous_quot_mk

private def southAdjust (b : Bool) : C(Globe, Globe) :=
  if b then ⟨rotate spin⁻¹, rotC _⟩ else ContinuousMap.id _

private def fromSphere (b : Bool) : C(Globe, Space h) :=
  (⟨planeIn h, cplane h⟩ : C(P, Space h)).comp
    ((⟨sphereLine, sphereLine_cont⟩ : C(Globe, P)).comp
      ((turnLongitude (ang h)).comp (southAdjust b)))

private def fromAnn : C(Circle × J, Space h) :=
  ⟨fun p ↦ bandIn h (bandPoint (square p.1) p.2),
    (cband h).comp
      (cmark.comp ((squareQ.continuous.comp continuous_fst).prodMk continuous_snd))⟩

private lemma seam (b : Bool) (z : Circle) :
    fromSphere h b (equator z) = fromAnn h (z, endAt b) := by
  cases b
  · change
      planeIn h (sphereLine (turnLongitude (ang h) (equator z))) =
        bandIn h (rim (square z))
    rw [turn_eq, attach]
    exact congrArg (planeIn h) (congrArg Subtype.val (ang_over h z))
  · change
      planeIn h (sphereLine (turnLongitude (ang h) (rotate spin⁻¹ (equator z)))) =
        bandIn h (bandPoint (square z) (endAt true))
    rw [rot_eq, turn_eq]; have eq := ang_over h (spin⁻¹ * z)
    have neg : square (spin⁻¹ * z) = -square z := by
      have d := spin_square (spin⁻¹ * z)
      rw [mul_inv_cancel_left] at d; exact (congrArg Neg.neg d).trans (neg_neg _) |>.symm
    rw [show sphereLine (equator (ang h (spin⁻¹ * z))) = (h (square (spin⁻¹ * z))).val from
        congrArg Subtype.val eq,
      neg, ← attach]
    apply congrArg (bandIn h)
    exact
      (band_flip _ _).trans
        (by rw [neg_neg]; rfl)

-- Descend in both directions: first from the pieces upstairs to the attaching quotient,
-- then from the pieces downstairs to the orbit quotient. Check both maps on representatives.
private def piecesCM : C((Bool × Globe) ⊕ (Circle × J), Total) :=
  ⟨assemble, assembleQ.continuous⟩

private def projectedPieces : C((Bool × Globe) ⊕ (Circle × J), Space h) :=
  ⟨Sum.elim (fun p ↦ fromSphere h p.1 p.2) (fromAnn h),
    continuous_sum_dom.mpr
      ⟨continuous_prod_of_discrete_left.mpr (fun b ↦ (fromSphere h b).continuous),
        (fromAnn h).continuous⟩⟩

private lemma same_sphere {b c : Bool} {z w : Globe} (e : sphereAt b z = sphereAt c w) :
    b = c ∧ z = w := by
  have t := congrArg (fun x : Total ↦ x.val.2) e
  refine ⟨?_, congrArg (fun x : Total ↦ x.val.1) e⟩
  cases b <;> cases c <;>
    first
    | rfl
    | exact (apart false t).elim
    | exact (apart true t).elim

private lemma seam_eq {b : Bool} {v : Globe} {z : Circle} {t : J}
    (e : sphereAt b v = bandAt z t) : fromSphere h b v = fromAnn h (z, t) := by
  have a : v = equator z := congrArg (fun x : Total ↦ x.val.1) e
  have b' : endAt b = t := congrArg (fun x : Total ↦ x.val.2) e; rw [a, ← b']
  exact seam ..

private lemma pieces_factors : FactorsThrough (projectedPieces h) piecesCM := by
  rintro (⟨b, z⟩ | ⟨z, t⟩) (⟨c, w⟩ | ⟨w, u⟩) e
  · obtain ⟨rfl, rfl⟩ := same_sphere e; rfl
  · exact seam_eq h e
  · exact (seam_eq h e.symm).symm
  · have eq : z = w := equator_inj (congrArg (fun x : Total ↦ x.val.1) e)
    have et : t = u := congrArg (fun x : Total ↦ x.val.2) e; rw [eq, et]

def projection : C(Total, Space h) :=
  (show IsQuotientMap piecesCM from assembleQ).lift (projectedPieces h)
    (pieces_factors h)

private lemma proj_raw (p : (Bool × Globe) ⊕ (Circle × J)) :
    projection h (piecesCM p) = projectedPieces h p :=
  DFunLike.congr_fun
    ((show IsQuotientMap piecesCM from assembleQ).lift_comp _ (pieces_factors h)) p

private lemma sphere_projection (b : Bool) (v : Globe) :
    projection h (sphereAt b v) =
      planeIn h (sphereLine (turnLongitude (ang h) (southAdjust b v))) :=
  proj_raw h (.inl (b, v))

lemma annulus_projection (z : Circle) (t : J) :
    projection h (bandAt z t) = bandIn h (bandPoint (z ^ 2) t) :=
  proj_raw h (.inr (z, t))

private lemma proj_step (x : Total) : projection h (quarter x) = projection h x := by
  rcases pieces x with ⟨z, t, rfl⟩ | ⟨b, v, rfl⟩
  · rw [band_step, annulus_projection, annulus_projection, ←
      show square (spin * z) = (spin * z) ^ 2 from rfl, spin_square]
    exact congrArg (bandIn h) (band_flip _ _).symm
  · cases b
    · rw [top_step, sphere_projection, sphere_projection]
      change
        planeIn h (sphereLine (turnLongitude (ang h) (rotate spin⁻¹ (rotate spin v)))) = _
      rw [rot_rot, inv_mul_cancel, rot_one]; rfl
    · rw [bot_step, sphere_projection, sphere_projection]
      change planeIn h (sphereLine (turnLongitude (ang h) (anti (rotate spin⁻¹ v)))) = _
      rw [turn_anti _ (ang_flip h)]
      exact congrArg (planeIn h) ((sphereLine_eq ..).mpr (Or.inr rfl))

private lemma proj_action (g : Cyclic) (x : Total) :
    projection h (g • x) = projection h x := by
  change projection h (quarter^[g.toAdd.val] x) = _; generalize g.toAdd.val = n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', proj_step, ih]

private lemma proj_orbit : FactorsThrough (projection h) orbitMap := by
  intro x y e
  obtain ⟨g, rfl⟩ := (orbit_equal ..).mp e; exact (proj_action h g x).symm

private def orbitCM : C(Total, Orbit) :=
  ⟨orbitMap, oq.continuous⟩

private def forward : C(Orbit, Space h) :=
  (show IsQuotientMap orbitCM from oq).lift (projection h) (proj_orbit h)

private lemma forward_at (x : Total) : forward h (orbitMap x) = projection h x :=
  DFunLike.congr_fun ((show IsQuotientMap orbitCM from oq).lift_comp _ (proj_orbit h)) x

private def merCM : C(Globe, P) :=
  ⟨sphereLine, sphereLine_cont⟩

private lemma merQ : IsQuotientMap merCM :=
  sphereLine_cont.isClosedMap.isQuotientMap sphereLine_cont sphereLine_surj

private def onGlobe : C(Globe, Orbit) :=
  orbitCM.comp
    ((⟨sphereAt false, sphere_cont false⟩ : C(Globe, Total)).comp
      (turnLongitude (ang h).symm))

private lemma onGlobe_factors : FactorsThrough (onGlobe h) merCM := by
  intro x y e
  rcases (sphereLine_eq ..).mp e with rfl | rfl
  · rfl
  · change orbitMap (sphereAt false (turnLongitude (ang h).symm (anti y))) = _
    rw [turn_anti _ (inv_flip h), orbit_anti]; rfl

private def embedPlane : C(P, Orbit) :=
  merQ.lift (onGlobe h) (onGlobe_factors h)

private lemma plane_at (v : Globe) :
    embedPlane h (sphereLine v) =
      orbitMap (sphereAt false (turnLongitude (ang h).symm v)) :=
  DFunLike.congr_fun (merQ.lift_comp _ (onGlobe_factors h)) v

private def sqProd : C(Circle × J, Circle × J) :=
  ⟨Prod.map square id, squareQ.continuous.prodMap continuous_id⟩

private lemma sqprodQ : IsQuotientMap sqProd :=
  sqProd.continuous.isClosedMap.isQuotientMap sqProd.continuous
    (by rintro ⟨z, t⟩; obtain ⟨v, rfl⟩ := squareOnto z; exact ⟨(v, t), rfl⟩)

private def onAnn : C(Circle × J, Orbit) :=
  orbitCM.comp ⟨fun p ↦ bandAt p.1 p.2, band_cont⟩

private lemma ann_factors : FactorsThrough onAnn sqProd := by
  rintro ⟨x, t⟩ ⟨y, s⟩ e
  obtain rfl : t = s := congrArg Prod.snd e
  rcases eq_square.mp (congrArg Prod.fst e) with rfl | rfl
  · rfl
  · exact orbit_boundary ..

private def onStrip :=
  sqprodQ.lift onAnn ann_factors

private lemma strip_at (z : Circle) (t : J) :
    onStrip (square z, t) = orbitMap (bandAt z t) :=
  DFunLike.congr_fun (sqprodQ.lift_comp _ ann_factors) (z, t)

private lemma stripFlip (x : Circle × J) : onStrip (-x.1, flip x.2) = onStrip x := by
  rcases x with ⟨c, t⟩; obtain ⟨z, rfl⟩ := squareOnto c
  rw [← spin_square, strip_at, strip_at, ← band_step, orbit_step]

private def embedBand : C(Band, Orbit) :=
  ⟨Quot.lift onStrip (by rintro x _ rfl; exact (stripFlip _).symm),
    continuous_quot_lift _ onStrip.continuous⟩

private lemma on_rim (c : Circle) : embedBand (rim c) = embedPlane h (h c).val := by
  obtain ⟨z, rfl⟩ := squareOnto c; change onStrip (square z, endAt false) = _
  rw [strip_at, ← ang_over,
    show (axisPoint ((ang h) z)).val = sphereLine (equator (ang h z)) from rfl, plane_at,
    turn_eq, Homeomorph.symm_apply_apply]
  rfl

private def backward : C(Space h, Orbit) := by
  let f : C(P ⊕ Band, Orbit) :=
    ⟨Sum.elim (embedPlane h) embedBand,
      continuous_sum_dom.mpr ⟨(embedPlane h).continuous, embedBand.continuous⟩⟩
  exact
    ⟨Quot.lift f (by rintro x y ⟨c, rfl, rfl⟩; exact on_rim h c),
      continuous_quot_lift _ f.continuous⟩

private lemma plane_back (p : P) : backward h (planeIn h p) = embedPlane h p := by rfl

private lemma band_back (z : Circle) (t : J) :
    backward h (bandIn h (bandPoint (square z) t)) = orbitMap (bandAt z t) :=
  strip_at z t

private lemma back_proj (x : Total) : backward h (projection h x) = orbitMap x := by
  rcases pieces x with ⟨z, t, rfl⟩ | ⟨b, v, rfl⟩
  · rw [annulus_projection]; exact band_back ..
  · rw [sphere_projection, plane_back, plane_at, turn_inv]; cases b
    · rfl
    · change orbitMap (sphereAt false (rotate spin⁻¹ v)) = orbitMap (sphereAt true v)
      rw [← orbit_step (sphereAt false _), top_step, rot_rot, mul_inv_cancel, rot_one]

private lemma onto_proj : Surjective (projection h) := by
  rintro ⟨p | b⟩
  · obtain ⟨v, rfl⟩ := sphereLine_surj p
    refine ⟨sphereAt false (turnLongitude (ang h).symm v), ?_⟩; rw [sphere_projection]
    change
      planeIn h (sphereLine (turnLongitude (ang h) (turnLongitude (ang h).symm v))) = _
    exact congrArg (planeIn h ∘ sphereLine) (turn_inv (ang h).symm v)
  · obtain ⟨⟨c, t⟩⟩ := b; obtain ⟨z, rfl⟩ := squareOnto c
    exact ⟨bandAt z t, annulus_projection ..⟩

def orbitHomeomorph : Orbit ≃ₜ Space h :=
  ⟨⟨forward h, backward h, fun y ↦ by
      obtain ⟨x, rfl⟩ := oq.surjective y
      rw [forward_at, back_proj], fun y ↦ by
      obtain ⟨x, rfl⟩ := onto_proj h y
      rw [back_proj, forward_at]⟩,
    (forward h).continuous, (backward h).continuous⟩

lemma orbit_at (x : Total) : orbitHomeomorph h (orbitMap x) = projection h x :=
  forward_at ..

-- The projection of the two spheres and annulus is a quotient covering for the cyclic action.
theorem universal_cover : IsQuotientCoveringMap (projection h) Cyclic := by
  rw [← show orbitHomeomorph h ∘ orbitMap = projection h from funext (orbit_at h)]
  exact orbitCover.homeomorph_comp _

/-- **The projective plane with a Möbius band attached has a four-sheeted universal cover.**

Attach the boundary of a Möbius band by any homeomorphism to the projective line in the real
projective plane. The two spheres joined along their equators by an annulus form a simply
connected covering of this adjunction space. Its projection is a quotient covering for the
cyclic action of order four.

Source: The covering computation for the space $Y$ is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 21, printed p. 81. -/
theorem universal : IsQuotientCoveringMap (projection h) Cyclic ∧ SimplyConnectedSpace Total :=
  ⟨universal_cover h, inferInstance⟩

lemma four_sheets (x : Space h) : Nat.card (projection h ⁻¹' { x }) = 4 := by
  obtain ⟨v, rfl⟩ := onto_proj h x
  exact
    (Nat.card_congr ((universal_cover h).fiberEquivGroup ⟨v, rfl⟩)).trans
      (show Nat.card (ZMod 4) = 4 from Nat.card_zmod _)

/-- **The Möbius attachment to the projective plane has fundamental group cyclic of order four.**

For every homeomorphism attaching the boundary circle of a Möbius band to the projective line
in the real projective plane, the fundamental group of the resulting space at any point is
isomorphic to the cyclic group of order four.

Source: The covering computation for the space $Y$ is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 21, printed p. 81. -/
def fundamental (x : Space h) : FundamentalGroup (Space h) x ≃* Cyclic :=
  ((universal_cover h).fundamentalGroupEquiv
        (⟨(onto_proj h x).choose, (onto_proj h x).choose_spec⟩ :
          projection h ⁻¹' { x })).trans
    MulOpposite.opMulEquiv.symm

/-! ## The distinguished loops and the deck group -/
private def deckHom : Cyclic →* deck (projection h) where
  toFun g := ⟨Homeomorph.smul g, funext (proj_action h g)⟩
  map_one' := by apply Subtype.ext; apply Homeomorph.ext; exact one_smul Cyclic
  map_mul' g
    k := by apply Subtype.ext; apply Homeomorph.ext; exact fun x ↦ mul_smul g k x

def deckEquiv : Cyclic ≃* deck (projection h) := by
  apply MulEquiv.ofBijective (deckHom h); constructor
  · intro g k eq; apply IsCancelSMul.right_cancel _ _ baseLift
    exact congrArg (fun d : deck (projection h) ↦ d • baseLift) eq
  · intro d
    obtain ⟨g, hg⟩ :=
      ((universal_cover h).apply_eq_iff_mem_orbit).mp (deck.proj_smul d baseLift)
    exact ⟨g, (universal_cover h).isCoveringMap.deck_eq_of_smul_eq (e := baseLift) hg⟩

lemma deck_at (g : Cyclic) (x : Total) : deckEquiv h g • x = g • x := by rfl

/-- **The deck generator rotates the joining annulus by a quarter turn and reverses its height.**

In the universal cover of the projective plane with a Möbius band attached along its boundary,
write $(u,t)$ for a point of the joining annulus, with $|u|=1$ and $-1\le t\le 1$. The
generator of the full deck group sends $(u,t)$ to $(iu,-t)$.

Source: Derived here for the covering computation for the space $Y$ posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the
author’s online edition, §1.3, Exercise 21, printed p. 81. -/
lemma deck_annulus (u : Circle) (t : J) :
    deckEquiv h generator • bandAt u t = bandAt (spin * u) (flip t) :=
  band_step ..

lemma deck_top (v : Globe) :
    deckEquiv h generator • sphereAt false v = sphereAt true (rotate spin v) :=
  top_step v

lemma deck_bottom (v : Globe) :
    deckEquiv h generator • sphereAt true v = sphereAt false (anti (rotate spin⁻¹ v)) :=
  bot_step v

/-- **The square of the deck generator is antipodal on each covering sphere.**

On the two spheres of the universal cover of the projective plane with a Möbius band attached
along its boundary, the deck generator exchanges the spheres. Its square preserves each sphere
and sends every point on it to its antipode.

Source: Derived here for the covering computation for the space $Y$ posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the
author’s online edition, §1.3, Exercise 21, printed p. 81. -/
lemma deck_square (b : Bool) (v : Globe) :
    deckEquiv h (generator ^ 2) • sphereAt b v = sphereAt b (anti v) := by
  rw [deck_at, pow_two, mul_smul, generator_at, generator_at]
  exact Subtype.ext (twice _)

def groupAt (v : Total) : FundamentalGroup (Space h) (projection h v) ≃* Cyclic :=
  ((universal_cover h).fundamentalGroupEquiv
        (⟨v, rfl⟩ : projection h ⁻¹' {projection h v})).trans
    MulOpposite.opMulEquiv.symm

lemma loop_action (v : Total) (g : FundamentalGroup (Space h) (projection h v)) :
    deckEquiv h (groupAt h v g) • v =
      ((universal_cover h).isCoveringMap.monodromy g.asHom ⟨v, rfl⟩).val :=
  (universal_cover h).unop_fundamentalGroupToMulOpposite_smul

private def arc (a : ℝ) : C(I, Circle) :=
  ⟨fun t ↦ Circle.exp (t.val * a),
    Circle.exp.continuous.comp (continuous_subtype_val.mul continuous_const)⟩

private lemma arc_zero (a : ℝ) : arc a 0 = 1 := by
  change Circle.exp ((0 : ℝ) * a) = 1
  rw [zero_mul, Circle.exp_zero]

private lemma arc_top (a : ℝ) : arc a 1 = Circle.exp a := by
  change Circle.exp ((1 : ℝ) * a) = _; rw [one_mul]

private lemma spin_angle : Circle.exp (Real.pi / 2) = spin :=
  Subtype.ext
    (by
      rw [Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat,
        Complex.exp_pi_div_two_mul_I]
      rfl)

private lemma neg_angle : Circle.exp Real.pi = -1 :=
  Subtype.ext (by rw [Circle.coe_exp, Complex.exp_pi_mul_I]; rfl)

private def coreLift : C(I, Total) :=
  ⟨fun t ↦ bandAt (arc (Real.pi / 2) t) center,
    band_cont.comp ((arc _).continuous.prodMk continuous_const)⟩

private lemma core_zero : coreLift 0 = baseLift :=
  congrArg (fun z ↦ bandAt z center) (arc_zero _)

private lemma core_one : coreLift 1 = generator • baseLift := by
  rw [generator_at, show baseLift = bandAt 1 center from rfl, band_step, mul_one]
  change bandAt (arc _ 1) center = _; rw [arc_top, spin_angle]
  apply congrArg (bandAt spin); exact Subtype.ext (neg_zero.symm)

def coreLoop : Path (projection h baseLift) (projection h baseLift) :=
  ⟨(projection h).comp coreLift, congrArg (projection h) core_zero,
    (congrArg (projection h) core_one).trans (proj_action ..)⟩

/-- **The positive Möbius core loop generates the cyclic group of order four.**

Attach the rim of a Möbius band to the projective line in the real projective plane. At the
marked lift over its core, the loop making one positive turn around the band core represents
the generator of the cyclic group of order four.

Source: Derived here for the covering computation for the space $Y$ posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the
author’s online edition, §1.3, Exercise 21, printed p. 81. -/
lemma core_class :
    groupAt h baseLift (FundamentalGroup.fromPath (.mk (coreLoop h))) = generator :=
  congrArg MulOpposite.unop
    ((universal_cover h).fundamentalGroupToMulOpposite_apply_mk_eq (e := ⟨baseLift, rfl⟩)
      (γ := coreLoop h) (Γ := coreLift) rfl core_zero core_one)

def rimLift :=
  bandAt 1 (endAt false)

private def rimArc : C(I, Total) :=
  ⟨fun t ↦ bandAt (arc Real.pi t) (endAt false),
    band_cont.comp ((arc _).continuous.prodMk continuous_const)⟩

private lemma rim_zero : rimArc 0 = rimLift :=
  congrArg (fun u ↦ bandAt u (endAt false)) (arc_zero _)

private lemma rim_one : rimArc 1 = (generator ^ 2) • rimLift := by
  rw [pow_two, mul_smul, generator_at, generator_at]; apply Subtype.ext; rw [twice]
  change (equator (arc Real.pi 1), endAt false) = (anti (equator 1), endAt false)
  rw [arc_top, neg_angle, eq_flip]

def boundaryLoop : Path (projection h rimLift) (projection h rimLift) :=
  ⟨(projection h).comp rimArc, congrArg (projection h) rim_zero,
    (congrArg (projection h) rim_one).trans (proj_action ..)⟩

/-- **A turn along the attaching circle represents twice the Möbius core generator.**

In the projective plane with a Möbius band attached along its rim, a positive turn in the rim
parametrization lifts between antipodes on an equator. At the associated marked lift its class
in the cyclic group of order four is the square of the generator, hence has order two.

Source: Derived here for the covering computation for the space $Y$ posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the
author’s online edition, §1.3, Exercise 21, printed p. 81. -/
lemma boundary_class :
    groupAt h rimLift (FundamentalGroup.fromPath (.mk (boundaryLoop h))) =
      generator ^ 2 :=
  congrArg MulOpposite.unop
    ((universal_cover h).fundamentalGroupToMulOpposite_apply_mk_eq (e := ⟨rimLift, rfl⟩)
      (γ := boundaryLoop h) (Γ := rimArc) rfl rim_zero rim_one)

lemma boundary_at (t : I) :
    boundaryLoop h t = planeIn h (h ((Circle.exp (t.val * Real.pi)) ^ 2)).val :=
  (annulus_projection h _ _).trans (attach h _)

lemma core_at (t : I) :
    coreLoop h t =
      bandIn h (bandPoint ((Circle.exp (t.val * (Real.pi / 2))) ^ 2) center) :=
  annulus_projection ..

/-! ## Identifications along the equators and the attaching circle -/
lemma axis_iff (v : Globe) :
    (∃ z : Circle, sphereLine (equator z) = sphereLine v) ↔ v.val.2 = 0 := by
  constructor
  · rintro ⟨z, h⟩; rcases (sphereLine_eq ..).mp h with e | e
    · exact (congrArg (fun v : Globe ↦ v.val.2) e).symm
    · have a := congrArg (fun v : Globe ↦ v.val.2) e; change 0 = -v.val.2 at a; linarith
  · intro e; obtain ⟨z, h⟩ := eq_of_zero e; exact ⟨z, congrArg sphereLine h⟩

lemma sphere_embedding (b : Bool) : IsClosedEmbedding (sphereAt b) :=
  (sphere_cont b).isClosedEmbedding (fun _ _ h ↦ (same_sphere h).2)

lemma annulus_embedding : IsClosedEmbedding (fun p : Circle × J ↦ bandAt p.1 p.2) :=
  band_cont.isClosedEmbedding
    (fun _ _ e ↦
      Prod.ext (equator_inj (congrArg (fun z : Total ↦ z.val.1) e))
        (congrArg (fun z : Total ↦ z.val.2) e))

/-- **The joining annulus meets each covering sphere exactly in its equator.**

In the universal cover of the projective plane with a Möbius band attached, the two spheres
and the annulus are closed embedded pieces. A point of a given sphere equals the annulus point
$(u,t)$ precisely when it is the equatorial vector $u$ and $t$ is the endpoint corresponding
to that sphere.

Source: Derived here for the covering computation for the space $Y$ posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the
author’s online edition, §1.3, Exercise 21, printed p. 81. -/
lemma seam_only (b : Bool) (v : Globe) (c : Circle) (t : J) :
    sphereAt b v = bandAt c t ↔ v = equator c ∧ t = endAt b :=
  ⟨fun e ↦
    ⟨congrArg (fun x : Total ↦ x.val.1) e, (congrArg (fun x : Total ↦ x.val.2) e).symm⟩,
    by rintro ⟨rfl, rfl⟩; rfl⟩

lemma spheres_disjoint (v w : Globe) : sphereAt false v ≠ sphereAt true w := fun e ↦
  Bool.noConfusion (same_sphere e).1

private lemma planeFactors (u : Circle ≃ₜ Circle) (odd : ∀ c, u (-c) = -u c) :
    FactorsThrough (merCM.comp (turnLongitude u)) merCM := by
  intro x y e
  rcases (sphereLine_eq ..).mp e with rfl | rfl
  · rfl
  · change sphereLine (turnLongitude u (anti y)) = sphereLine (turnLongitude u y)
    rw [turn_anti u odd]; exact (sphereLine_eq ..).mpr (.inr rfl)

private def planeReparam (u : Circle ≃ₜ Circle) (odd : ∀ c, u (-c) = -u c) : C(P, P) :=
  merQ.lift (merCM.comp (turnLongitude u)) (planeFactors u odd)

private lemma reparam_at (u : Circle ≃ₜ Circle) (odd : ∀ c, u (-c) = -u c) (v : Globe) :
    planeReparam u odd (sphereLine v) = sphereLine (turnLongitude u v) :=
  DFunLike.congr_fun (merQ.lift_comp _ (planeFactors u odd)) v

def planeChart : P ≃ₜ P := by
  let u := ang h; let f := planeReparam u (ang_flip h)
  let g := planeReparam u.symm (inv_flip h)
  refine ⟨⟨f, g, ?_, ?_⟩, f.continuous, g.continuous⟩
  · intro p; obtain ⟨v, rfl⟩ := sphereLine_surj p
    exact
      (congrArg g (reparam_at ..)).trans
        ((reparam_at ..).trans (congrArg sphereLine (turn_inv u v)))
  · intro p; obtain ⟨v, rfl⟩ := sphereLine_surj p
    exact
      (congrArg f (reparam_at ..)).trans
        ((reparam_at ..).trans (congrArg sphereLine (turn_inv u.symm v)))

/-- **Reparametrizations of the equatorial projective line extend over the projective plane.**

Identify the real projective line with the circle by mapping the square of a unit complex
number to the real line through its equatorial vector. Any other homeomorphism from the circle
to that line differs from this parametrization by the restriction of a self-homeomorphism of
the whole real projective plane.

Source: Derived here for the covering computation for the space $Y$ posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the
author’s online edition, §1.3, Exercise 21, printed p. 81. -/
lemma extends_boundary (c : Circle) : planeChart h (axisParam c).val = (h c).val := by
  obtain ⟨z, rfl⟩ := squareOnto c; rw [axis_at]
  change planeReparam (ang h) (ang_flip h) (sphereLine (equator z)) = _
  rw [reparam_at, turn_eq]; exact congrArg Subtype.val (ang_over h z)

lemma upper_projection (v : Globe) :
    projection h (sphereAt false v) = planeIn h (planeChart h (sphereLine v)) :=
  (sphere_projection h false v).trans
    (congrArg (planeIn h) (reparam_at (ang h) (ang_flip h) v).symm)

lemma lower_projection (v : Globe) :
    projection h (sphereAt true v) =
      planeIn h (planeChart h (sphereLine (rotate spin⁻¹ v))) :=
  (sphere_projection h true v).trans
    (congrArg (planeIn h) (reparam_at (ang h) (ang_flip h) _).symm)

private def traceBand : Band → ℂ :=
  Quot.lift (fun p : Circle × J ↦ (p.2.val : ℂ) * p.1.val)
    (by
      rintro ⟨z, t⟩ _ rfl; change (t.val : ℂ) * z.val = ((-t.val : ℝ) : ℂ) * (-z.val)
      push_cast; ring)

lemma rim_inj : Injective rim := by
  intro c d h; apply Subtype.ext
  have eq := congrArg traceBand h
  change ((1 : ℝ) : ℂ) * c.val = ((1 : ℝ) : ℂ) * d.val at eq; simpa using eq

private def normal (p : P ⊕ Band) : P ⊕ Band := by
  classical
    exact
    p.elim Sum.inl
      (fun v ↦ if hv : ∃ c : Circle, rim c = v then .inl (h hv.choose).val else .inr v)

private lemma normal_rim (c : Circle) : normal h (.inr (rim c)) = .inl (h c).val := by
  classical unfold normal; dsimp only [Sum.elim_inr]
  rw [dite_eq_left (show ∃ d, rim d = rim c from ⟨c, rfl⟩)]
  exact
    congrArg (fun c : Circle ↦ (Sum.inl (β := Band) (h c).val))
      (rim_inj ((show ∃ d, rim d = rim c from ⟨c, rfl⟩).choose_spec))

private def decode : Space h → P ⊕ Band :=
  Quot.lift (normal h) (by rintro x y ⟨c, rfl, rfl⟩; exact normal_rim h c)

private lemma planeI : Injective (planeIn h) := fun _ _ e ↦
  Sum.inl.inj (congrArg (decode h) e)

private lemma bandI : Injective (bandIn h) := by
  intro a b e; have k := congrArg (decode h) e
  change normal h (.inr a) = normal h (.inr b) at k
  classical
  by_cases ha : ∃ c, rim c = a
  · obtain ⟨c, rfl⟩ := ha; rw [normal_rim] at k; by_cases hb : ∃ c, rim c = b
    · obtain ⟨d, rfl⟩ := hb; rw [normal_rim] at k
      exact congrArg rim (h.injective (Subtype.ext (Sum.inl.inj k)))
    · simp [normal, hb] at k
  · by_cases hb : ∃ c, rim c = b
    · obtain ⟨c, rfl⟩ := hb; rw [normal_rim] at k; simp [normal, ha] at k
    · simpa [normal, ha, hb] using k

instance spaceT2 : T2Space (Space h) :=
  (orbitHomeomorph h).t2Space

lemma plane_embedding : IsClosedEmbedding (planeIn h) :=
  (cplane h).isClosedEmbedding (planeI h)

lemma band_embedding : IsClosedEmbedding (bandIn h) :=
  (cband h).isClosedEmbedding (bandI h)

lemma attaching_iff (b : Band) (p : P) :
    bandIn h b = planeIn h p ↔ ∃ c : Circle, b = rim c ∧ (h c).val = p := by
  constructor
  · intro e; by_cases hb : ∃ c, rim c = b
    · obtain ⟨c, rfl⟩ := hb; rw [attach] at e; exact ⟨c, rfl, planeI h e⟩
    · have eq := congrArg (decode h) e; change normal h (.inr b) = Sum.inl p at eq
      simp [normal, hb] at eq
  · rintro ⟨c, rfl, rfl⟩; exact attach ..

lemma canonical_upper (v : Globe) :
    projection axisParam (sphereAt false v) = planeIn axisParam (sphereLine v) := by
  rw [sphere_projection]
  change planeIn _ (sphereLine (turnLongitude (ang axisParam) v)) = _
  rw [show ang axisParam = Homeomorph.refl _ by simp [ang]]
  obtain ⟨⟨c, t⟩, rfl⟩ := lonQ.surjective v; rw [lon_at]; rfl

lemma canonical_lower (v : Globe) :
    projection axisParam (sphereAt true v) =
      planeIn axisParam (sphereLine (rotate spin⁻¹ v)) :=
  by
  have e := proj_step axisParam (sphereAt false (rotate spin⁻¹ v))
  rw [top_step, rot_rot, mul_inv_cancel, rot_one, canonical_upper] at e; exact e

/-- **The projective plane lifts to two spheres in the Möbius attachment cover.**

Under the universal covering of the real projective plane with a Möbius band attached along
its rim, the full inverse image of the projective plane is the union of the two disjoint
spheres, including their equators.

Source: Derived here for the covering computation for the space $Y$ posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the
author’s online edition, §1.3, Exercise 21, printed p. 81. -/
lemma above_plane (x : Total) :
    projection h x ∈ range (planeIn h) ↔ ∃ b v, sphereAt b v = x := by
  constructor
  · rintro ⟨p, e⟩; obtain ⟨v, hv⟩ := sphereLine_surj ((planeChart h).symm p)
    have overEq : projection h (sphereAt false v) = projection h x := by
      rw [upper_projection, hv, Homeomorph.apply_symm_apply, e]
    obtain ⟨g, rfl⟩ := (universal_cover h).apply_eq_iff_mem_orbit.mp overEq.symm
    change ∃ b w, sphereAt b w = iter g.toAdd (sphereAt false v); generalize g.toAdd = u
    fin_cases u
    · exact ⟨false, v, rfl⟩
    · exact ⟨true, _, (top_step v).symm⟩
    · exact ⟨false, anti v, Subtype.ext (twice (sphereAt false v)).symm⟩
    · exact
        ⟨true, rotate spin (anti v),
          (top_step _).symm.trans
            (congrArg quarter (Subtype.ext (twice (sphereAt false v)).symm))⟩
  · rintro ⟨b, v, rfl⟩; exact ⟨_, (sphere_projection h b v).symm⟩

lemma above_band (x : Total) :
    projection h x ∈ range (bandIn h) ↔ ∃ z t, bandAt z t = x := by
  constructor
  · rintro ⟨⟨⟨c, t⟩⟩, e⟩; obtain ⟨z, rfl⟩ := squareOnto c
    have eq : projection h (bandAt z t) = projection h x :=
      (annulus_projection ..).trans e
    obtain ⟨g, rfl⟩ := (universal_cover h).apply_eq_iff_mem_orbit.mp eq.symm
    change ∃ c t', bandAt c t' = quarter^[g.toAdd.val] (bandAt z t)
    generalize g.toAdd.val = n
    induction n with
    | zero => exact ⟨z, t, rfl⟩
    | succ n ih =>
      obtain ⟨c, s, hs⟩ := ih
      rw [Function.iterate_succ_apply', ← hs, band_step]; exact ⟨_, _, rfl⟩
  · rintro ⟨z, t, rfl⟩; exact ⟨_, (annulus_projection ..).symm⟩

lemma deck_order : orderOf (deckEquiv h generator) = 4 := by
  apply
    Eq.trans
      (orderOf_injective (deckEquiv h).toMonoidHom (deckEquiv h).injective generator)
  change addOrderOf (1 : ZMod 4) = 4; exact ZMod.addOrderOf_one 4


private def rimHeight : Band → ℝ :=
  Quot.lift (fun p : Circle × J ↦ |p.2.val|) (by
    rintro ⟨z, t⟩ _ rfl
    exact (abs_neg _).symm)

lemma on_boundary (c : Circle) (t : J) : bandPoint c t ∈ range rim ↔ |t.val| = 1 := by
  constructor
  · rintro ⟨u, e⟩
    exact (congrArg rimHeight e).symm.trans (by change |(1 : ℝ)| = 1; norm_num)
  · intro ht
    rcases (abs_eq (show (0 : ℝ) ≤ 1 by norm_num)).mp ht with hp | hn
    · exact ⟨c, congrArg (bandPoint c) (Subtype.ext hp.symm)⟩
    · refine ⟨-c, ?_⟩
      exact ((band_flip c t).trans (congrArg (bandPoint (-c))
        (Subtype.ext (by change -t.val = 1; rw [hn]; norm_num)))).symm

lemma rim_embedding : IsClosedEmbedding rim := by
  let : T2Space Band := (band_embedding axisParam).isEmbedding.t2Space
  have cr : Continuous rim := cmark.comp (continuous_id.prodMk continuous_const)
  exact cr.isClosedEmbedding rim_inj

end MobiusProjectivePlane
