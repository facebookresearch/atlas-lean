/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Algebra.Projectivization
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Topology.Homotopy.Basic
import Mathlib.Tactic

/-! # Homotopies through reflections of a real unit sphere

The parameter of a hyperplane reflection is an unoriented normal line. Its recovery
uses one evaluation that the reflection moves, not compactness of the sphere.
-/

public section
open Set Function Topology Metric ContinuousMap Projectivization
open scoped RealInnerProductSpace LinearAlgebra.Projectivization unitInterval
noncomputable section
namespace SphereReflection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
abbrev Sphere (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1

/-- **Reflection of a unit sphere with a prescribed normal line.** For a line $L$ in a
real inner product space, restrict orthogonal reflection in $L^\perp$ to the unit sphere.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Exercise 5, p. 155, uses these maps on round spheres. -/
def reflect (L : ℙ ℝ E) : C(Sphere E, Sphere E) where
  toFun x := ⟨L.submoduleᗮ.reflection x.val, mem_sphere_zero_iff_norm.mpr
    ((L.submoduleᗮ.reflection.norm_map _).trans (norm_eq_of_mem_sphere x))⟩
  continuous_toFun := (L.submoduleᗮ.reflection.continuous.comp continuous_subtype_val).subtype_mk _

theorem reflect_mk {v : E} (hv : v ≠ 0) (x : Sphere E) :
    (reflect (mk ℝ v hv) x).val = (ℝ ∙ v)ᗮ.reflection x.val := by rfl

private lemma formula {v : E} (hv : v ≠ 0) (x : Sphere E) :
    (reflect (mk ℝ v hv) x).val = x.val - (2 * (inner ℝ v x.val / ‖v‖ ^ 2)) • v := by
  rw [reflect_mk, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  rw [neg_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num

/-- **Joint continuity of reflection in the normal line and the sphere point.** For a real
inner product space the value $R_L(x)$ is jointly continuous on the product of projective
space and the unit sphere, including when that sphere is not locally compact.

Source: Derived here for the reflection family posed in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 5, p. 155. -/
theorem joint : Continuous (fun u : ℙ ℝ E × Sphere E ↦ reflect u.1 u.2) := by
  let q := (Projectivization.isOpenQuotientMap_mk' (K := ℝ) (V := E)).prodMap
    (IsOpenQuotientMap.id : IsOpenQuotientMap (id : Sphere E → Sphere E))
  apply q.isQuotientMap.continuous_iff.mpr
  apply Continuous.subtype_mk
  change Continuous fun u : {v : E // v ≠ 0} × Sphere E ↦
    (reflect (mk ℝ u.1.val u.1.property) u.2).val
  simp_rw [formula]
  have c₁ : Continuous fun u : {v : E // v ≠ 0} × Sphere E ↦ u.1.val :=
    continuous_subtype_val.comp continuous_fst
  have c₂ : Continuous fun u : {v : E // v ≠ 0} × Sphere E ↦ u.2.val :=
    continuous_subtype_val.comp continuous_snd
  exact c₂.sub ((continuous_const.mul ((c₁.inner c₂).div (c₁.norm.pow 2)
    fun u ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr u.1.property))).smul c₁)

private lemma cont : Continuous (reflect (E := E)) :=
  ContinuousMap.continuous_of_continuous_uncurry _ joint

theorem involutive (L : ℙ ℝ E) : Involutive (reflect L) :=
  fun x ↦ Subtype.ext (Submodule.reflection_reflection _ x.val)

/-- **Recovering a reflection normal from one moved point.** If a hyperplane reflection
sends a unit vector $x$ to $y\ne x$, its normal line is the line spanned by $x-y$.

Source: Derived here for the family posed in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 5, p. 155. -/
theorem normal_of_moved (L : ℙ ℝ E) (x : Sphere E) (hx : reflect L x ≠ x) :
    mk ℝ (x.val - (reflect L x).val) (sub_ne_zero.mpr (fun e ↦ hx (Subtype.ext e.symm))) = L := by
  induction L using Projectivization.ind with | h v hv =>
  rw [mk_eq_mk_iff']; refine ⟨2 * (inner ℝ v x.val / ‖v‖ ^ 2), ?_⟩
  rw [formula]; abel

private lemma moved (L : ℙ ℝ E) : ∃ x : Sphere E, reflect L x ≠ x := by
  obtain ⟨x, hx⟩ := Projectivization.exists_mk_sphere_eq L
  refine ⟨x, fun he ↦ ?_⟩; rw [← hx] at he
  have eq := congrArg Subtype.val he
  rw [reflect_mk, Submodule.reflection_orthogonalComplement_singleton_eq_neg] at eq
  have h : (-1 : ℝ) • x.val = (1 : ℝ) • x.val := by simpa using eq
  have e : (-1 : ℝ) = 1 := smul_left_injective ℝ (ne_zero_of_mem_unit_sphere x) h
  norm_num at e

private lemma inj : Injective (reflect (E := E)) := by
  intro L K eq; obtain ⟨x, hx⟩ := moved L
  obtain hk : reflect K x ≠ x := eq ▸ hx
  exact (normal_of_moved L x hx).symm.trans (by simpa only [eq] using normal_of_moved K x hk)

-- All hyperplane reflections, with the subspace topology in the compact-open map space.
abbrev Family (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  ↥(range (reflect (E := E)))

private def lineEquiv : ℙ ℝ E ≃ Family E := Equiv.ofInjective _ inj

private lemma normal_cont : Continuous (lineEquiv (E := E)).symm := by
  rw [continuous_iff_continuousAt]; intro R
  let e := lineEquiv (E := E)
  have read (T : Family E) : reflect (e.symm T) = T.val :=
    congrArg Subtype.val (e.apply_symm_apply T)
  obtain ⟨x, hm⟩ := moved (e.symm R)
  have hx : R.val x ≠ x := read R ▸ hm
  let U : Set (Family E) := {T | T.val x ≠ x}
  have ce : Continuous fun T : Family E ↦ T.val x :=
    (continuous_eval_const x).comp continuous_subtype_val
  have ho : IsOpen U := isOpen_ne_fun ce continuous_const
  have onU : Continuous fun T : U ↦ e.symm T.val := by
    let d (T : U) := x.val - (T.val.val x).val
    have nz (T : U) : d T ≠ 0 := sub_ne_zero.mpr fun h ↦ T.property (Subtype.ext h.symm)
    have cd : Continuous d :=
      continuous_const.sub (continuous_subtype_val.comp (ce.comp continuous_subtype_val))
    apply (Projectivization.continuous_mk cd nz).congr; intro T
    have hh : reflect (e.symm T.val) x ≠ x := (read T.val).symm ▸ T.property
    simpa only [read] using normal_of_moved (e.symm T.val) x hh
  exact (continuousOn_iff_continuous_domRestrict.mpr onU).continuousAt (ho.mem_nhds hx)

/-- **The space of hyperplane reflections is real projective space.** Send a normal line
in a real inner product space to reflection of its unit sphere across the perpendicular
hyperplane. This gives a homeomorphism onto the subspace of such self-maps with the
compact-open topology. No finite dimension or completeness is assumed.

Source: Derived here from the family of reflections in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 5, p. 155, which poses a homotopy through reflections. -/
def parametrization : ℙ ℝ E ≃ₜ Family E where
  toEquiv := lineEquiv
  continuous_toFun := cont.subtype_mk _
  continuous_invFun := normal_cont

@[simp] theorem parametrization_val (L : ℙ ℝ E) : (parametrization L).val = reflect L := by rfl

/-- **Sphere reflections are homotopic through reflections.** Given two hyperplanes
specified by their normal lines, their sphere reflections are joined by a jointly
continuous homotopy. At each time the sphere map is itself reflection across a
hyperplane, not just an arbitrary orthogonal transformation.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Exercise 5, p. 155, poses this for finite-dimensional
round spheres. The real inner product space formulation is derived here. -/
theorem through_reflections (L K : ℙ ℝ E) : ∃ H : (reflect L).Homotopy (reflect K),
    ∀ t : I, ∃ P : ℙ ℝ E, ∀ x, H (t, x) = reflect P x := by
  have : Nontrivial E := nontrivial_of_ne L.rep 0 L.rep_ne_zero
  let p := PathConnectedSpace.somePath L K
  let G : C(I × Sphere E, ℙ ℝ E × Sphere E) := p.toContinuousMap.prodMap (.id _)
  let F : C(I × Sphere E, Sphere E) :=
    (⟨_, joint (E := E)⟩ : C(ℙ ℝ E × Sphere E, Sphere E)).comp G
  let H : (reflect L).Homotopy (reflect K) := {
    toContinuousMap := F
    map_zero_left := fun x ↦ congrArg (fun l ↦ reflect l x) p.source
    map_one_left := fun x ↦ congrArg (fun l ↦ reflect l x) p.target }
  exact ⟨H, fun t ↦ ⟨p t, fun _ ↦ rfl⟩⟩

/-- **Continuous families of sphere reflections have unique continuous normal lines.**
Suppose a jointly continuous family of sphere maps is a hyperplane reflection at every
parameter. There is a unique continuous map of the parameter space to real projective
space giving those reflections. Conversely, every continuous family of normal lines
gives a jointly continuous family of sphere maps. No choice of a signed unit normal
is part of the conclusion.

Source: Derived here from A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 5, p. 155, which poses the existence of a path of reflections. -/
theorem family_iff {B : Type*} [TopologicalSpace B] (F : B → Sphere E → Sphere E) :
    (Continuous (Function.uncurry F) ∧ ∀ b, ∃ L : ℙ ℝ E, F b = reflect L) ↔
      ∃! l : C(B, ℙ ℝ E), ∀ b x, F b x = reflect (l b) x := by
  constructor
  · rintro ⟨hc, all⟩
    let m (b : B) : C(Sphere E, Sphere E) := ⟨F b, hc.comp (continuous_const.prodMk continuous_id)⟩
    have cm : Continuous m := ContinuousMap.continuous_of_continuous_uncurry m hc
    have h (b : B) : m b ∈ range reflect := by
      obtain ⟨L, eq⟩ := all b; exact ⟨L, ContinuousMap.ext fun x ↦ (congrFun eq x).symm⟩
    let g : C(B, Family E) := ⟨fun b ↦ ⟨m b, h b⟩, cm.subtype_mk h⟩
    let l : C(B, ℙ ℝ E) := ⟨fun b ↦ parametrization.symm (g b),
      (parametrization (E := E)).symm.continuous.comp g.continuous⟩
    have key (b : B) : reflect (l b) = m b :=
      congrArg Subtype.val (parametrization.apply_symm_apply (g b))
    refine ⟨l, fun b x ↦ (DFunLike.congr_fun (key b) x).symm, ?_⟩
    intro q hq; apply ContinuousMap.ext; intro b; apply inj
    rw [key]; exact ContinuousMap.ext fun x ↦ (hq b x).symm
  · rintro ⟨l, h, _⟩
    refine ⟨?_, fun b ↦ ⟨l b, funext (h b)⟩⟩
    exact (joint.comp (l.continuous.prodMap continuous_id)).congr (fun u ↦ (h u.1 u.2).symm)

-- Evaluation at one point loses no information unless the point stays fixed.
def evaluation (x : Sphere E) : C(ℙ ℝ E, Sphere E) :=
  ⟨fun L ↦ reflect L x, (continuous_eval_const x).comp cont⟩

@[simp] theorem evaluation_apply (x : Sphere E) (L : ℙ ℝ E) : evaluation x L = reflect L x := by rfl

theorem fixed_iff (L : ℙ ℝ E) (x : Sphere E) : reflect L x = x ↔ x.val ∈ L.submoduleᗮ := by
  rw [Subtype.ext_iff]; exact Submodule.reflection_eq_self_iff _

private def chord (x y : Sphere E) (h : y ≠ x) : ℙ ℝ E :=
  mk ℝ (x.val - y.val) (sub_ne_zero.mpr fun he ↦ h (Subtype.ext he.symm))
private lemma reflects_chord (x y : Sphere E) (h : y ≠ x) : reflect (chord x y h) x = y := by
  apply Subtype.ext; rw [chord, reflect_mk]
  exact Submodule.reflection_sub ((norm_eq_of_mem_sphere x).trans (norm_eq_of_mem_sphere y).symm)

/-- **Evaluating a reflection away from its fixed point gives a punctured-sphere chart.**
Fix a unit vector $x$. Among reflections that move $x$, evaluation at $x$ is a
homeomorphism onto the sphere minus $x$. The reflection sending $x$ to $y\ne x$ has
normal line spanned by $x-y$. At $y=x$ this prescription does not specify a line.

Source: This moving-point parametrization is derived here for the family of A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 5, p. 155. -/
def puncturedChart (x : Sphere E) : {L : ℙ ℝ E // reflect L x ≠ x} ≃ₜ {y : Sphere E // y ≠ x} where
  toFun L := ⟨reflect L.val x, L.property⟩
  invFun y := ⟨chord x y.val y.property, (reflects_chord x y.val y.property).symm ▸ y.property⟩
  left_inv L := Subtype.ext (normal_of_moved L.val x L.property)
  right_inv y := Subtype.ext (reflects_chord x y.val y.property)
  continuous_toFun := ((evaluation x).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (Projectivization.continuous_mk (continuous_const.sub
    (continuous_subtype_val.comp continuous_subtype_val)) _).subtype_mk _

@[simp] theorem puncturedChart_apply (x : Sphere E) (L) :
    (puncturedChart x L).val = reflect L.val x := by rfl
@[simp] theorem puncturedChart_symm (x : Sphere E) (y : {y : Sphere E // y ≠ x}) :
    ((puncturedChart x).symm y).val = mk ℝ (x.val - y.val.val)
      (sub_ne_zero.mpr (fun h ↦ y.property (Subtype.ext h.symm))) := by rfl

/-- **The fibers of reflection evaluation at a marked point.** Two normal lines send a
unit vector $x$ to the same point exactly when they coincide or both are perpendicular
to $x$. This holds in arbitrary real inner product spaces.

Source: Derived here for the family posed in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 5, p. 155. -/
theorem evaluation_eq_iff (x : Sphere E) (L K : ℙ ℝ E) : evaluation x L = evaluation x K ↔
    L = K ∨ (x.val ∈ L.submoduleᗮ ∧ x.val ∈ K.submoduleᗮ) := by
  constructor
  · intro eq
    change reflect L x = reflect K x at eq
    by_cases h : reflect K x = x
    · exact Or.inr ⟨(fixed_iff ..).mp (eq.trans h), (fixed_iff ..).mp h⟩
    · left
      exact (normal_of_moved L x (fun he ↦ h (eq.symm.trans he))).symm.trans
        (by simpa only [eq] using normal_of_moved K x h)
  · rintro (rfl | ⟨a, b⟩)
    · rfl
    · exact ((fixed_iff ..).mpr a).trans ((fixed_iff ..).mpr b).symm

/-- **Reflection evaluation realizes the projective hyperplane quotient.** In finite real
dimension at least two, evaluating sphere reflections at a fixed unit vector $x$ is
a quotient map onto the sphere. It identifies the normal lines perpendicular to $x$
with the point $x$ and makes no further identifications.

Source: Derived here from the reflection family posed in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 5, p. 155. Example 0.4, p. 6, describes the usual cell attachment
for real projective space, not this evaluation map. -/
theorem quotient_evaluation (hd : 2 ≤ Module.finrank ℝ E) (x : Sphere E) :
    IsQuotientMap (evaluation x) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have has : ∃ L : ℙ ℝ E, reflect L x = x := by
    let S := ℝ ∙ x.val
    have eq := S.finrank_add_finrank_orthogonal
    have hs : Module.finrank ℝ S = 1 := finrank_span_singleton (ne_zero_of_mem_unit_sphere x)
    have dim : 0 < Module.finrank ℝ Sᗮ := by omega
    have := Module.nontrivial_of_finrank_pos dim
    obtain ⟨v, hv⟩ := exists_ne (0 : Sᗮ)
    have hn : v.val ≠ 0 := fun e ↦ hv (Subtype.ext e)
    refine ⟨mk ℝ v.val hn, (fixed_iff ..).mpr ?_⟩
    rw [submodule_mk, Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.property
  apply IsQuotientMap.of_surjective_continuous _ (evaluation x).continuous
  intro y
  by_cases h : y = x
  · subst y
    exact has
  · exact ⟨chord x y h, reflects_chord x y h⟩

end SphereReflection
