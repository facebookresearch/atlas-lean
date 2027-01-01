/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Category.TopCat.Suspension.Sphere
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Tactic

/-! # Topological joins of spheres

Use the unreduced cylinder quotient, with the first factor retained at time zero.
In the orthogonal sphere model the time is exactly the squared norm in the second summand.
-/

public noncomputable section

open Metric Set Function
namespace TopologicalJoin

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def joinSetoid (X Y : Type*) : Setoid (unitInterval × X × Y) where
  r a b := a.1 = b.1 ∧ (a.1 = 1 ∨ a.2.1 = b.2.1) ∧ (a.1 = 0 ∨ a.2.2 = b.2.2)
  iseqv := ⟨fun _ ↦ ⟨rfl, Or.inr rfl, Or.inr rfl⟩, fun _ ↦ by aesop, fun _ _ ↦ by aesop⟩

@[expose] def Space (X Y : Type*) := Quotient (joinSetoid X Y)

instance : TopologicalSpace (Space X Y) :=
  inferInstanceAs (TopologicalSpace (Quotient (joinSetoid X Y)))
instance [CompactSpace X] [CompactSpace Y] : CompactSpace (Space X Y) :=
  inferInstanceAs (CompactSpace (Quotient (joinSetoid X Y)))

def segment (t : unitInterval) (x : X) (y : Y) : Space X Y := Quotient.mk _ (t, x, y)

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- **Exactly the two ends of the join forget a coordinate.**
Two representatives of the unreduced join give the same point if and only if their
times agree, their first coordinates agree unless the time is one, and their second
coordinates agree unless the time is zero. In particular every interior representative
is unique.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, p. 9 (join and its identifications). -/
theorem segment_eq_iff {s t : unitInterval} {x x' : X} {y y' : Y} :
    segment s x y = segment t x' y' ↔ s = t ∧ (s = 1 ∨ x = x') ∧ (s = 0 ∨ y = y') :=
  Quotient.eq

theorem continuous_segment : Continuous (fun p : unitInterval × X × Y ↦ segment p.1 p.2.1 p.2.2) :=
  continuous_quotient_mk'

def height : C(Space X Y, unitInterval) where
  toFun := Quotient.lift Prod.fst (fun _ _ h ↦ h.1)
  continuous_toFun := continuous_quot_lift _ continuous_fst

@[simp] theorem height_segment (t : unitInterval) (x : X) (y : Y) :
    height (segment t x y) = t := by rfl

private def descend (f : C(unitInterval × X × Y, Z))
    (h₀ : ∀ x y y', f (0, x, y) = f (0, x, y'))
    (h₁ : ∀ x x' y, f (1, x, y) = f (1, x', y)) : C(Space X Y, Z) where
  toFun := Quotient.lift f (by
    rintro ⟨t, x, y⟩ ⟨s, x', y'⟩ ⟨rfl, h, h'⟩
    obtain (rfl | rfl) := h <;> obtain (h' | rfl) := h'
    · exact (one_ne_zero h').elim
    · exact h₁ _ _ _
    · change t = 0 at h'; subst t; exact h₀ _ _ _
    · rfl)
  continuous_toFun := continuous_quot_lift _ f.continuous

/-- **Continuous maps out of a join are exactly compatible cylinder maps.**
A continuous map on the cylinder descends uniquely to the join precisely when
at zero it does not depend on the second factor and at one it does not depend on
the first. Neither compactness nor separation of the factors is needed.

Source: Derived here from the join quotient in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Chapter 0, p. 9. -/
theorem desc_iff (f : C(unitInterval × X × Y, Z)) :
    (∃! g : C(Space X Y, Z), ∀ t x y, g (segment t x y) = f (t, x, y)) ↔
      (∀ x y y', f (0, x, y) = f (0, x, y')) ∧ (∀ x x' y, f (1, x, y) = f (1, x', y)) := by
  constructor
  · rintro ⟨g, hg, _⟩; constructor
    · intro x y y'; rw [← hg, ← hg]
      exact congrArg g (segment_eq_iff.mpr ⟨rfl, Or.inr rfl, Or.inl rfl⟩)
    · intro x x' y; rw [← hg, ← hg]
      exact congrArg g (segment_eq_iff.mpr ⟨rfl, Or.inl rfl, Or.inr rfl⟩)
  · rintro ⟨h₀, h₁⟩; refine ⟨descend f h₀ h₁, fun _ _ _ ↦ rfl, ?_⟩
    intro g hg; ext q; induction q using Quotient.ind with | _ p => exact hg p.1 p.2.1 p.2.2

section Orthogonal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private abbrev U (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1
private abbrev P (E F : Type*) := WithLp 2 (E × F)
private abbrev leftScale (t : unitInterval) := Real.sqrt (1 - t.val)
private abbrev rightScale (t : unitInterval) := Real.sqrt t.val
omit [NormedSpace ℝ E] in
private lemma norm_one (x : U E) : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property

private def point (t : unitInterval) (x : U E) (y : U F) : U (P E F) :=
  ⟨WithLp.toLp 2 (leftScale t • x.val, rightScale t • y.val), by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      WithLp.prod_norm_sq_eq_of_L2]
    change ‖leftScale t • x.val‖ ^ 2 + ‖rightScale t • y.val‖ ^ 2 = 1 ^ 2
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_one, norm_one,
      mul_one, mul_one, sq_abs, sq_abs, Real.sq_sqrt (sub_nonneg.mpr t.2.2), Real.sq_sqrt t.2.1]
    ring⟩

private def cylinder : C(unitInterval × U E × U F, U (P E F)) :=
  ⟨fun p ↦ point p.1 p.2.1 p.2.2, by
    apply Continuous.subtype_mk; apply (WithLp.prod_continuous_toLp ..).comp
    exact ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_subtype_val.comp
      continuous_fst))).smul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).prodMk
      ((Real.continuous_sqrt.comp (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))⟩

private def realize : C(Space (U E) (U F), U (P E F)) := descend cylinder
  (by intro x y y'; apply Subtype.ext; apply WithLp.ofLp_injective 2; change (_, _) = (_, _)
      simp [rightScale])
  (by intro x x' y; apply Subtype.ext; apply WithLp.ofLp_injective 2; change (_, _) = (_, _)
      simp [leftScale])

private lemma right_sq (t : unitInterval) (x : U E) (y : U F) :
    ‖(point t x y).val.snd‖ ^ 2 = t.val := by
  change ‖rightScale t • y.val‖ ^ 2 = _
  rw [norm_smul, Real.norm_eq_abs, norm_one, mul_one, sq_abs, Real.sq_sqrt t.2.1]

private lemma injective_realize : Injective (realize (E := E) (F := F)) := by
  intro a b; induction a using Quotient.ind with | _ a => _
  induction b using Quotient.ind with | _ b => _
  obtain ⟨t, x, y⟩ := a; obtain ⟨s, u, v⟩ := b
  change point t x y = point s u v → segment t x y = segment s u v
  intro h
  have ht : t = s := Subtype.ext <| (right_sq t x y).symm.trans <|
    (congrArg (fun z : U (P E F) ↦ ‖z.val.snd‖ ^ 2) h).trans (right_sq s u v)
  subst s; apply segment_eq_iff.mpr
  refine ⟨rfl, or_iff_not_imp_left.mpr ?_, or_iff_not_imp_left.mpr ?_⟩
  · intro ht; apply Subtype.ext
    have e := congrArg (fun z : U (P E F) ↦ z.val.fst) h
    have hn : leftScale t ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr (lt_of_le_of_ne t.2.2
      (fun e ↦ ht (Subtype.ext e))))).ne'
    exact (smul_right_injective _ hn) e
  · intro ht; apply Subtype.ext
    have e := congrArg (fun z : U (P E F) ↦ z.val.snd) h
    have hn : rightScale t ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne t.2.1
      (fun e ↦ ht (Subtype.ext e.symm)))).ne'
    exact (smul_right_injective _ hn) e

private lemma polar (u : E) [Nonempty (U E)] : ∃ x : U E, ‖u‖ • x.val = u := by
  by_cases hu : u = 0
  · subst u; exact ⟨Classical.choice inferInstance, by simp⟩
  · let v : ({0}ᶜ : Set E) := ⟨u, hu⟩
    let e := homeomorphUnitSphereProd (E := E)
    exact ⟨(e v).1, by
      simp only [e, homeomorphUnitSphereProd_apply_fst_coe, v, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul]⟩

private lemma surjective_realize [Nonempty (U E)] [Nonempty (U F)] :
    Surjective (realize (E := E) (F := F)) := by
  intro z
  let a := z.val.fst; let b := z.val.snd
  have eq : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by rw [← WithLp.prod_norm_sq_eq_of_L2, norm_one]; norm_num
  let t : unitInterval := ⟨‖b‖ ^ 2, sq_nonneg _, by nlinarith [sq_nonneg ‖a‖]⟩
  obtain ⟨x, hx⟩ := polar a; obtain ⟨y, hy⟩ := polar b
  refine ⟨segment t x y, Subtype.ext (WithLp.ofLp_injective 2 ?_)⟩
  apply Prod.ext
  · change Real.sqrt (1 - ‖b‖ ^ 2) • x.val = a
    rw [show 1 - ‖b‖ ^ 2 = ‖a‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg a), hx]
  · change Real.sqrt (‖b‖ ^ 2) • y.val = b
    rw [Real.sqrt_sq (norm_nonneg b), hy]

local notation "S(" E ")" => sphere (0 : E) 1
local notation "L₂(" E "," F ")" => WithLp 2 (E × F)

variable (E F) [Nontrivial E] [Nontrivial F] [ProperSpace E] [ProperSpace F]

/-- **The join of two unit spheres is the unit sphere of their square-sum.**
For two nonzero proper real normed spaces, send the join segment at time
$t$ from $x$ to $y$ to $(\sqrt{1-t}\,x,\sqrt t\,y)$. This is a homeomorphism
onto the sphere for the square-sum norm; neither norm need come from an inner product.
At time zero only $x$ remains, and at
one only $y$ remains. The target sphere is not taken in the product maximum norm.

Source: The standard sphere case is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Chapter 0, Exercise 18, p. 19; the join quotient is on p. 9. The normed
space version and square-root coordinates are derived here. -/
def orthogonal : Space S(E) S(F) ≃ₜ S(L₂(E, F)) := by
  letI : Nonempty (U E) := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  letI : Nonempty (U F) := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective realize
    ⟨injective_realize, surjective_realize⟩) realize.continuous

variable {E F}

theorem orthogonal_segment (t : unitInterval) (x : S(E)) (y : S(F)) :
    (orthogonal E F (segment t x y)).val =
      WithLp.toLp 2 (Real.sqrt (1 - t.val) • x.val, Real.sqrt t.val • y.val) := by rfl

/-- **Squared radius recovers the join parameter.** For two nonzero proper real
normed spaces, on the unit sphere of their square-sum the squared norm of the
second component is exactly the time
in the join. This holds at both collapsed ends as well as in the interior.

Source: Derived here for the sphere join posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Chapter 0, Exercise 18, p. 19, using the join coordinate on p. 9. -/
theorem time_eq (q : Space S(E) S(F)) :
    (height q).val = ‖(orthogonal E F q).val.snd‖ ^ 2 := by
  induction q using Quotient.ind with | _ a => exact (right_sq a.1 a.2.1 a.2.2).symm

private def sliceMap (t : unitInterval) : C(U E × U F,
    {z : U (P E F) // ‖z.val.snd‖ ^ 2 = t.val}) :=
  ⟨fun p ↦ ⟨point t p.1 p.2, right_sq ..⟩,
    (cylinder.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

/-- **Every interior latitude of a sphere join is a product of the two spheres.**
For two nonzero proper real normed spaces, fix a time $0<t<1$. In their square-sum
sphere, the locus where the squared norm of the second component is $t$ is homeomorphic
to the product of the two unit spheres. For two Euclidean planes at $t=1/2$, this
is the round Clifford torus in the
three-sphere, with both coordinate radii $1/\sqrt2$.

Source: Derived here from the sphere-join problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Chapter 0, Exercise 18, p. 19, and the interior segments on p. 9. -/
def latitude (t : unitInterval) (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
    (S(E) × S(F)) ≃ₜ {z : S(L₂(E, F)) // ‖z.val.snd‖ ^ 2 = t.val} := by
  refine Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (sliceMap t) ⟨?_, ?_⟩)
    (sliceMap t).continuous
  · intro a b h
    have e : segment t a.1 a.2 = segment t b.1 b.2 :=
      (orthogonal E F).injective (congrArg Subtype.val h)
    exact Prod.ext ((segment_eq_iff.mp e).2.1.resolve_left h₁)
      ((segment_eq_iff.mp e).2.2.resolve_left h₀)
  · rintro ⟨z, hz⟩; obtain ⟨q, rfl⟩ := (orthogonal E F).surjective z
    induction q using Quotient.ind with
    | _ a =>
      obtain ⟨s, x, y⟩ := a
      change ‖(point s x y).val.snd‖ ^ 2 = t.val at hz; rw [right_sq] at hz
      have e : s = t := Subtype.ext hz; subst t; exact ⟨(x, y), rfl⟩

theorem latitude_apply (t : unitInterval) (h₀ : t ≠ 0) (h₁ : t ≠ 1) (x : S(E)) (y : S(F)) :
    ((latitude t h₀ h₁ (x, y)).val : S(L₂(E, F))) = orthogonal E F (segment t x y) := by rfl

end Orthogonal

section Caps

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]

local notation "S(" E ")" => sphere (0 : E) 1
local notation "L₂(" E "," F ")" => WithLp 2 (E × F)

private abbrev Band (E F : Type*) [NormedAddCommGroup E] [NormedAddCommGroup F] (r : ℝ) :=
  {z : U (P E F) // ‖z.val.snd‖ ≤ r}

private def capPoint (r : ℝ) (hr : r < 1) (x : U E) (b : closedBall (0 : F) r) : Band E F r := by
  have hb : ‖b.val‖ ≤ r := mem_closedBall_zero_iff.mp b.property
  have h : 0 ≤ 1 - ‖b.val‖ ^ 2 := by
    nlinarith [mul_self_le_mul_self (norm_nonneg b.val) (hb.trans hr.le)]
  refine ⟨⟨WithLp.toLp 2 (Real.sqrt (1 - ‖b.val‖ ^ 2) • x.val, b.val), ?_⟩, hb⟩
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    WithLp.prod_norm_sq_eq_of_L2]
  change ‖Real.sqrt (1 - ‖b.val‖ ^ 2) • x.val‖ ^ 2 + ‖b.val‖ ^ 2 = 1 ^ 2
  rw [norm_smul, Real.norm_eq_abs, norm_one, mul_one, sq_abs, Real.sq_sqrt h]; ring

private def capMap (r : ℝ) (hr : r < 1) : C(U E × closedBall (0 : F) r, Band E F r) :=
  ⟨fun p ↦ capPoint r hr p.1 p.2, by
    apply Continuous.subtype_mk; apply Continuous.subtype_mk
    apply (WithLp.prod_continuous_toLp ..).comp; apply Continuous.prodMk
    · change Continuous (fun p : U E × closedBall (0 : F) r ↦
        Real.sqrt (1 - ‖p.2.val‖ ^ 2) • p.1.val); fun_prop
    · exact continuous_subtype_val.comp continuous_snd⟩

omit [NormedSpace ℝ E] in
private lemma first_ne {r : ℝ} (hr : r < 1) (z : Band E F r) : z.val.val.fst ≠ 0 := by
  intro h
  have eq := WithLp.prod_norm_sq_eq_of_L2 z.val.val
  rw [norm_one, h, norm_zero] at eq
  have le := z.property.trans_lt hr
  nlinarith [mul_self_lt_mul_self (norm_nonneg z.val.val.snd) le]

private def capInv (r : ℝ) (hr : r < 1) : C(Band E F r, U E × closedBall (0 : F) r) := by
  let l : C(Band E F r, ({0}ᶜ : Set E)) :=
    ⟨fun z ↦ ⟨z.val.val.fst, first_ne hr z⟩, ((WithLp.continuous_fst 2 E F).comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
  let b : C(Band E F r, closedBall (0 : F) r) :=
    ⟨fun z ↦ ⟨z.val.val.snd, mem_closedBall_zero_iff.mpr z.property⟩,
      ((WithLp.continuous_snd 2 E F).comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
  exact ⟨fun z ↦ ((homeomorphUnitSphereProd (E := E) (l z)).1, b z),
    (continuous_fst.comp ((homeomorphUnitSphereProd E).continuous.comp l.continuous)).prodMk
      b.continuous⟩

private lemma cap_right (r : ℝ) (hr : r < 1) (z : Band E F r) :
    capMap r hr (capInv r hr z) = z := by
  apply Subtype.ext; apply Subtype.ext; apply WithLp.ofLp_injective 2; refine Prod.ext ?_ rfl
  have eq := WithLp.prod_norm_sq_eq_of_L2 z.val.val; rw [norm_one] at eq
  let a : ({0}ᶜ : Set E) := ⟨z.val.val.fst, first_ne hr z⟩
  change Real.sqrt (1 - ‖z.val.val.snd‖ ^ 2) • ((homeomorphUnitSphereProd E a).1.val) = _
  rw [show 1 - ‖z.val.val.snd‖ ^ 2 = ‖z.val.val.fst‖ ^ 2 by linarith,
    Real.sqrt_sq (norm_nonneg _), homeomorphUnitSphereProd_apply_fst_coe, smul_smul]
  change (‖z.val.val.fst‖ * ‖z.val.val.fst‖⁻¹) • _ = _
  rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr (first_ne hr z)), one_smul]; rfl

/-- **A cap in a square-sum sphere is a sphere times a closed ball.**
For $r<1$, the region where the second vector has norm at most $r$ is homeomorphic
to the first unit sphere times the closed radius-$r$ ball in the second space; the
chart retains the actual second vector. Both sides are empty for $r<0$. This describes
a region of the join when the sphere-join identification applies. In contrast, if the
second space is zero and the first has a unit vector, the literal join is empty while
the radius-zero cap is nonempty.

Source: Derived here from the sphere join posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Chapter 0, Exercise 18, p. 19 (join coordinates on p. 9). -/
def cap (r : ℝ) (hr : r < 1) : (S(E) × closedBall (0 : F) r) ≃ₜ
    {z : S(L₂(E, F)) // ‖z.val.snd‖ ≤ r} where
  toFun := capMap r hr
  invFun := capInv r hr
  right_inv := cap_right r hr
  left_inv p := by
    have inj : Injective (capMap (E := E) (F := F) r hr) := by
      rintro ⟨x, b⟩ ⟨y, c⟩ h
      have eq : b = c := Subtype.ext (congrArg (fun z : Band E F r ↦ z.val.val.snd) h)
      subst c; refine Prod.ext ?_ rfl; apply Subtype.ext
      have hb := (mem_closedBall_zero_iff.mp b.property).trans_lt hr
      have hlt := mul_self_lt_mul_self (norm_nonneg b.val) hb
      have hn : Real.sqrt (1 - ‖b.val‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
      exact smul_right_injective _ hn (congrArg (fun z : Band E F r ↦ z.val.val.fst) h)
    exact inj (cap_right r hr _)
  continuous_toFun := (capMap r hr).continuous
  continuous_invFun := (capInv r hr).continuous

theorem cap_apply (r : ℝ) (hr : r < 1) (x : S(E)) (b : closedBall (0 : F) r) :
    ((cap r hr (x, b)).val).val = WithLp.toLp 2 (Real.sqrt (1 - ‖b.val‖ ^ 2) • x.val, b.val) := by
  rfl

end Caps

private abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

private def flatten (m n : ℕ) : WithLp 2 (Vec m × Vec n) ≃ₗᵢ[ℝ] Vec (m + n + 1) :=
  (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : Fin (m + 1) ⊕ Fin (n + 1) ↦ ℝ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSumFinEquiv.trans (finCongr (by omega))))

private def onSphere {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) :
    sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1 :=
  e.toHomeomorph.subtype fun x ↦ by simp

/-- **Joining standard spheres adds their dimensions and one.**
The join of the unit $m$-sphere and the unit $n$-sphere is homeomorphic to the
unit $(m+n+1)$-sphere. In particular, the join of two circles is a three-sphere;
the two original circles remain as separate coordinate circles at the ends.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Chapter 0, Exercise 18, p. 19 (join defined on p. 9). The identification of the
end circles with the two coordinate circles is derived here. -/
def spheres (m n : ℕ) :
    Space (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (m + n + 1 + 1))) 1 :=
  (orthogonal (Vec m) (Vec n)).trans (onSphere (flatten m n))

/- For a zero-dimensional right sphere use main's categorical suspension comparison.
This is a change of models, not a second proof of the suspension-sphere theorem. -/
def joinZeroToSuspension (m : ℕ) :
    Space (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) ≃ₜ
      ↑((TopCat.suspensionFunctor.obj (TopCat.sphere.{0} m)).right) :=
  (spheres m 0).trans (Homeomorph.ulift.symm.trans (TopCat.suspensionSphereHomeomorph.{0} m).symm)

end TopologicalJoin
