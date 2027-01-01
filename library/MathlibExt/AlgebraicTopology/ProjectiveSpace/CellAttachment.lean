/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.Topology.Category.TopCat.Sphere
public import MathlibExt.Topology.Algebra.Projectivization
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Attaching the top cell of a complex projective space

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Example 0.6,
  pp. 6–7, and §3.2, proof of Theorem 3.19, pp. 220–221. Page numbers here are those of that
  edition.
-/

@[expose] public noncomputable section

open Set Metric Function CategoryTheory Limits Topology
open scoped LinearAlgebra.Projectivization

namespace Projectivization.CellAttachment

variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]

local notation "D" => closedBall (0 : V) 1
local notation "S" => sphere (0 : V) 1

/-- **Attaching map of the complex projective cell.** For a complex normed space $V$, the
attaching map sends a unit vector $w$ to its line $[w]$ in $\mathbb P(V)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Example 0.6, pp. 6–7, for the finite-dimensional Euclidean model. -/
def attaching : C(S, ℙ ℂ V) :=
  ⟨fun w => mk ℂ w.val (ne_zero_of_mem_unit_sphere w), continuous_mk continuous_subtype_val _⟩

/-- **Projective hyperplane inclusion.** For a complex normed space $V$, the inclusion of
the first summand induces the map $[v]\mapsto[v:0]$ from $\mathbb P(V)$ into
$\mathbb P(V\oplus\mathbb C)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Example 0.6, pp. 6–7, for the finite-dimensional projective skeleton. -/
def hyperplane : C(ℙ ℂ V, ℙ ℂ (V × ℂ)) :=
  ⟨map (LinearMap.inl ℂ V ℂ) LinearMap.inl_injective,
    continuous_map _ (continuous_id.prodMk continuous_const)⟩

variable {V}

private def height (w : D) : ℝ := Real.sqrt (1 - ‖w.val‖ ^ 2)

omit [NormedSpace ℂ V] in
private lemma unit_sum (w : D) : ‖w.val‖ ^ 2 + height w ^ 2 = 1 := by
  have h := mem_closedBall_zero_iff.mp w.property
  rw [height, Real.sq_sqrt (by nlinarith [norm_nonneg w.val] : 0 ≤ 1 - ‖w.val‖ ^ 2)]
  ring

private abbrev liftVector (w : D) : V × ℂ := (w.val, (height w : ℂ))

omit [NormedSpace ℂ V] in
private lemma lift_ne (w : D) : liftVector w ≠ 0 := by
  intro h
  have hv : w.val = 0 := congrArg Prod.fst h
  have hh : height w = 0 := Complex.ofReal_injective (congrArg Prod.snd h)
  have e := unit_sum w
  simp [hv, hh] at e

variable (V) in
/-- **Characteristic map of the top projective cell.** For a complex normed space $V$, the
closed unit disk maps continuously to $\mathbb P(V\oplus\mathbb C)$ by
$w\mapsto[w:\sqrt{1-\lVert w\rVert^2}]$, with the last coordinate real and nonnegative.
For $V=\mathbb C^n$ with the Euclidean norm this is the characteristic map on $D^{2n}$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Example 0.6, p. 7, for $V=\mathbb C^n$; the same formula on a normed space
is derived here. -/
@[no_expose] def characteristic : C(D, ℙ ℂ (V × ℂ)) :=
  ⟨fun w => mk ℂ (liftVector w) (lift_ne w),
    continuous_mk (by unfold liftVector height; fun_prop) _⟩

lemma characteristic_apply (w : D) :
    characteristic V w = mk ℂ (w.val, (Real.sqrt (1 - ‖w.val‖ ^ 2) : ℂ)) (by
      intro e
      have h1 : w.val = 0 := congrArg Prod.fst e
      have h2 := congrArg Prod.snd e
      simp [h1] at h2) := by rfl

local notation "incS" => ContinuousMap.inclusion (Metric.sphere_subset_closedBall
  (x := (0 : V)) (ε := 1))

lemma characteristic_boundary (w : S) :
    characteristic V (incS w) = hyperplane V (attaching V w) := by
  have h : height (incS w) = 0 := by simp [height, ContinuousMap.inclusion, norm_eq_of_mem_sphere w]
  change mk ℂ (w.val, (height (incS w) : ℂ)) _ = mk ℂ (w.val, 0) _
  congr 1
  simp [h]

private lemma affine_in_range (v : V) :
    mk ℂ (v, 1) (fun e => one_ne_zero (congrArg Prod.snd e)) ∈ range (characteristic V) := by
  let := NormedSpace.restrictScalars ℝ ℂ V
  let u := Homeomorph.unitBall v
  let w : D := ⟨u.val, ball_subset_closedBall u.property⟩
  have hu : (height w)⁻¹ • w.val = v := Homeomorph.unitBall.symm_apply_apply v
  have hpos : 0 < height w := by
    apply Real.sqrt_pos.mpr
    have := mem_ball_zero_iff.mp u.property
    change 0 < 1 - ‖u.val‖ ^ 2
    nlinarith [norm_nonneg u.val]
  refine ⟨w, (mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨(height w : ℂ), Prod.ext ?_ (mul_one _)⟩⟩
  change height w • v = w.val
  rw [← hu, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

variable (V) in
lemma surjective_characteristic : Surjective (characteristic V) := by
  intro p
  induction p using Projectivization.ind with
  | h v hv =>
    by_cases h : v.2 = 0
    · have hv₁ : v.1 ≠ 0 := fun h₁ => hv (Prod.ext h₁ h)
      obtain ⟨w, hw⟩ := exists_mk_sphere_eq (mk ℂ v.1 hv₁)
      exact ⟨incS w, (characteristic_boundary w).trans <|
        (congrArg (hyperplane V) hw).trans (by
          change mk ℂ (v.1, 0) _ = mk ℂ v hv
          obtain ⟨v₁, v₂⟩ := v
          change v₂ = 0 at h
          subst v₂; rfl)⟩
    · obtain ⟨w, hw⟩ := affine_in_range (v.2⁻¹ • v.1)
      refine ⟨w, hw.trans ((mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨v.2⁻¹, ?_⟩)⟩
      exact Prod.ext rfl (inv_mul_cancel₀ h)

omit [NormedSpace ℂ V] in
private lemma height_boundary {w : D} (h : height w = 0) : w.val ∈ S := by
  have hw := unit_sum w
  rw [h] at hw
  exact mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg w.val])

/-- **Fibres of the projective characteristic map.** Two points in the closed unit disk of
a complex normed space have the same image if and only if they coincide or they both lie in
the boundary sphere and determine the same point of $\mathbb P(V)$ under the attaching map.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Example 0.6, p. 7, for the finite-dimensional Euclidean disk; the normed
space formulation is derived here. -/
theorem characteristic_eq_iff (a b : D) : characteristic V a = characteristic V b ↔
    a = b ∨ ∃ (u v : S), incS u = a ∧ incS v = b ∧ attaching V u = attaching V v := by
  constructor
  · intro he
    obtain ⟨z, hz⟩ := (mk_eq_mk_iff' ℂ _ _ _ _).mp he
    have h₁ : z • b.val = a.val := congrArg Prod.fst hz
    have h₂ : z * (height b : ℂ) = (height a : ℂ) := congrArg Prod.snd hz
    have ha : 0 ≤ height a := Real.sqrt_nonneg _
    have hb : 0 ≤ height b := Real.sqrt_nonneg _
    have hx := congrArg norm h₁
    rw [norm_smul] at hx
    have hy := congrArg norm h₂
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb, Complex.norm_real,
      Real.norm_of_nonneg ha] at hy
    have hz₁ : ‖z‖ = 1 := by
      have e : ‖z‖ ^ 2 = 1 := calc
        _ = ‖z‖ ^ 2 * (‖b.val‖ ^ 2 + height b ^ 2) := by rw [unit_sum, mul_one]
        _ = (‖z‖ * ‖b.val‖) ^ 2 + (‖z‖ * height b) ^ 2 := by ring
        _ = 1 := by rw [hx, hy, unit_sum]
      nlinarith [norm_nonneg z]
    have hh : height b = height a := by simpa only [hz₁, one_mul] using hy
    by_cases h₀ : height b = 0
    · exact Or.inr ⟨⟨a, height_boundary (hh ▸ h₀)⟩, ⟨b, height_boundary h₀⟩, rfl, rfl,
        (mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨z, h₁⟩⟩
    · have hzn : z = 1 := by
        rw [← hh] at h₂
        exact (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr h₀)) (h₂.trans (one_mul _).symm)
      exact Or.inl (Subtype.ext (by simpa [hzn] using h₁.symm))
  · rintro (rfl | ⟨u, v, rfl, rfl, h⟩)
    · rfl
    · rw [characteristic_boundary, characteristic_boundary, h]

variable (V)

open Filter in
/-- **The complex projective characteristic map is a quotient map.** For every complex normed
space $V$, the map from the closed unit disk given by $w\mapsto[w:\sqrt{1-\lVert w\rVert^2}]$
equips $\mathbb P(V\oplus\mathbb C)$ with its quotient topology. No finite-dimensionality
hypothesis is assumed. The Euclidean disk of the cited source is the special case $V=\mathbb C^n$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Example 0.6, p. 7, for the Euclidean disk ($V=\mathbb C^n$); the normed space
formulation is derived here. -/
theorem isQuotientMap_characteristic : IsQuotientMap (characteristic V) := by
  have hnorm (w : D) : ‖(w.val, (Real.sqrt (1 - ‖w.val‖ ^ 2) : ℂ))‖ ≤ 1 := by
    have hw : ‖w.val‖ ≤ 1 := mem_closedBall_zero_iff.mp w.property
    refine norm_prod_le_iff.mpr ⟨hw, ?_⟩
    change ‖((Real.sqrt (1 - ‖w.val‖ ^ 2) : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg w.val] : 1 - ‖w.val‖ ^ 2 ≤ 1)).trans_eq
      Real.sqrt_one
  -- The characteristic map is closed: argue with sequences of representatives.
  have hclosed : IsClosedMap (characteristic V) := by
    intro F hF
    rw [← (isQuotientMap_mk' (K := ℂ) (V := V × ℂ)).isClosed_preimage]
    apply IsSeqClosed.isClosed
    intro x p hx hp
    simp only [mem_preimage, mem_image] at hx
    choose w hwF hw using hx
    have hc : ∀ n, ∃ c : ℂ,
        c • (x n).1 = ((w n).val, (Real.sqrt (1 - ‖(w n).val‖ ^ 2) : ℂ)) := by
      intro n
      have := hw n
      rw [characteristic_apply, mk'_eq_mk] at this
      exact (mk_eq_mk_iff' ℂ _ _ _ _).mp this
    choose c hc using hc
    have hv : Tendsto (fun n => (x n).1) atTop (𝓝 p.1) :=
      (continuous_subtype_val.tendsto p).comp hp
    have hpos : 0 < ‖p.1‖ := norm_pos_iff.mpr p.2
    have hev : ∀ᶠ n in atTop, ‖p.1‖ / 2 < ‖(x n).1‖ :=
      hv.norm.eventually (lt_mem_nhds (half_lt_self hpos))
    have hbd : ∃ᶠ n in atTop, c n ∈ closedBall (0 : ℂ) (2 / ‖p.1‖) := by
      refine (hev.mono fun n hn => ?_).frequently
      rw [mem_closedBall_zero_iff, le_div_iff₀ hpos]
      have h1 : ‖c n‖ * ‖(x n).1‖ ≤ 1 := by
        rw [← norm_smul, hc n]; exact hnorm (w n)
      nlinarith [norm_nonneg (c n)]
    obtain ⟨c₀, -, φ, hφ, hcφ⟩ := tendsto_subseq_of_frequently_bounded isBounded_closedBall hbd
    have hlift : Tendsto (fun n => ((w (φ n)).val, (Real.sqrt (1 - ‖(w (φ n)).val‖ ^ 2) : ℂ)))
        atTop (𝓝 (c₀ • p.1)) :=
      (hcφ.smul (hv.comp hφ.tendsto_atTop)).congr fun n => hc (φ n)
    have hfst : Tendsto (fun n => (w (φ n)).val) atTop (𝓝 (c₀ • p.1).1) :=
      (continuous_fst.tendsto _).comp hlift
    have hsnd : Tendsto (fun n => (Real.sqrt (1 - ‖(w (φ n)).val‖ ^ 2) : ℂ)) atTop
        (𝓝 (c₀ • p.1).2) := (continuous_snd.tendsto _).comp hlift
    set y := (c₀ • p.1).1 with hy_def
    have hy : y ∈ D := isClosed_closedBall.mem_of_tendsto hfst
      (Eventually.of_forall fun n => (w (φ n)).2)
    have hwlim : Tendsto (w ∘ φ) atTop (𝓝 (⟨y, hy⟩ : D)) := tendsto_subtype_rng.mpr hfst
    have hyF : (⟨y, hy⟩ : D) ∈ F := hF.mem_of_tendsto hwlim
      (Eventually.of_forall fun n => hwF (φ n))
    have hg : Continuous fun v : V => (Real.sqrt (1 - ‖v‖ ^ 2) : ℂ) := by fun_prop
    have hsnd' : Tendsto (fun n => (Real.sqrt (1 - ‖(w (φ n)).val‖ ^ 2) : ℂ)) atTop
        (𝓝 (Real.sqrt (1 - ‖y‖ ^ 2) : ℂ)) := (hg.tendsto y).comp hfst
    have he : c₀ • p.1 = (y, (Real.sqrt (1 - ‖y‖ ^ 2) : ℂ)) :=
      Prod.ext rfl (tendsto_nhds_unique hsnd hsnd')
    refine ⟨⟨y, hy⟩, hyF, ?_⟩
    rw [characteristic_apply, mk'_eq_mk]
    exact (mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c₀, he⟩
  exact hclosed.isQuotientMap (characteristic V).continuous (surjective_characteristic V)

/-- **Cell attachment for complex projective space.** For every complex normed space $V$, the
square with sphere-to-disk inclusion on one side, $w\mapsto[w]$ on the
boundary, and $[v]\mapsto[v:0]$ on the previous projective space is a topological pushout.
Its vertex is $\mathbb P(V\oplus\mathbb C)$ and the disk maps by its characteristic map.
No finite dimension is needed. The cited finite case is the Euclidean model
$V=\mathbb C^n$, where this attaches a single real $2n$-cell.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Example 0.6, pp. 6–7, for the Euclidean model $V=\mathbb C^n$ (the normed
space formulation is derived here); §3.2, proof of Theorem 3.19, pp. 220–221, for the
use of the cellular filtration. -/
theorem isPushout : IsPushout (TopCat.ofHom (attaching V)) (TopCat.ofHom incS)
    (TopCat.ofHom (hyperplane V)) (TopCat.ofHom (characteristic V)) := by
  let t : PushoutCocone (TopCat.ofHom (attaching V)) (TopCat.ofHom incS) :=
    PushoutCocone.mk (TopCat.ofHom (hyperplane V)) (TopCat.ofHom (characteristic V)) (by
      ext w; exact (characteristic_boundary w).symm)
  apply IsPushout.of_isColimit (c := t)
  apply PushoutCocone.isColimitAux'
  intro s
  have hfac : FactorsThrough s.inr.hom (characteristic V) := by
    intro a b h
    obtain rfl | ⟨u, v, rfl, rfl, huv⟩ := (characteristic_eq_iff a b).mp h
    · rfl
    · change ((TopCat.ofHom incS ≫ s.inr) u) = ((TopCat.ofHom incS ≫ s.inr) v)
      rw [← s.condition]
      exact congrArg s.inl huv
  let hq := isQuotientMap_characteristic V
  let f : t.pt ⟶ s.pt := TopCat.ofHom (hq.lift s.inr.hom hfac)
  have hright : t.inr ≫ f = s.inr := TopCat.hom_ext (hq.lift_comp _ _)
  refine ⟨f, ?_, hright, ?_⟩
  · ext y
    obtain ⟨w, hw⟩ := exists_mk_sphere_eq y
    change attaching V w = y at hw
    rw [← hw]
    exact (ConcreteCategory.congr_hom (show (TopCat.ofHom (attaching V) ≫ t.inl) ≫ f =
      TopCat.ofHom (attaching V) ≫ s.inl by
        rw [t.condition, Category.assoc, hright, s.condition]) w)
  · intro g _ hg
    ext y
    obtain ⟨w, rfl⟩ := (surjective_characteristic V) y
    exact ConcreteCategory.congr_hom (hg.trans hright.symm) w

section Standard

private abbrev CV (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev RV (n : ℕ) := EuclideanSpace ℝ (Fin (2 * n))

private def realCoordinates (n : ℕ) : RV n ≃ₗᵢ[ℝ] CV n := by
  letI := InnerProductSpace.rclikeToReal ℂ (CV n)
  have h : Module.finrank ℝ (CV n) = 2 * n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (CV n), Complex.finrank_real_complex,
      finrank_euclideanSpace_fin]
  exact ((stdOrthonormalBasis ℝ (CV n)).reindex (finCongr h)).repr.symm

private def diskCoordinates (n : ℕ) : TopCat.disk.{0} (2 * n) ≃ₜ closedBall (0 : CV n) 1 :=
  Homeomorph.ulift.trans ((realCoordinates n).toHomeomorph.subtype (fun x => by
    change x ∈ closedBall 0 1 ↔ realCoordinates n x ∈ closedBall 0 1
    simp))

private def sphereCoordinates (n : ℕ) : TopCat.diskBoundary.{0} (2 * n) ≃ₜ sphere (0 : CV n) 1 :=
  Homeomorph.ulift.trans ((realCoordinates n).toHomeomorph.subtype (fun x => by
    change x ∈ sphere 0 1 ↔ realCoordinates n x ∈ sphere 0 1
    simp))

-- Append the scalar coordinate, so the inclusion really adjoins a zero in the last slot.
private def snocLinear (n : ℕ) : ((Fin n → ℂ) × ℂ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ) where
  __ := (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => ℂ))
  map_add' a b := by ext i; cases i using Fin.lastCases <;> simp [Fin.snocEquiv_apply]
  map_smul' c a := by ext i; cases i using Fin.lastCases <;> simp [Fin.snocEquiv_apply]

private def appendCoordinates (n : ℕ) : (CV n × ℂ) ≃L[ℂ] (Fin (n + 1) → ℂ) :=
  (((WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).prodCongr (LinearEquiv.refl ℂ ℂ)).trans
    (snocLinear n)).toContinuousLinearEquiv

private def projectiveCongr {A B : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] (e : A ≃L[ℂ] B) : (ℙ ℂ A) ≃ₜ (ℙ ℂ B) where
  toFun := map e.toLinearEquiv.toLinearMap e.injective
  invFun := map e.symm.toLinearEquiv.toLinearMap e.symm.injective
  left_inv := by
    intro p; induction p using Projectivization.ind with | h v hv => simp [map_mk]
  right_inv := by
    intro p; induction p using Projectivization.ind with | h v hv => simp [map_mk]
  continuous_toFun := continuous_map e.injective e.continuous
  continuous_invFun := continuous_map e.symm.injective e.symm.continuous

/-- **The standard inclusion in the complex projective filtration.** On lines in $\mathbb C^n$,
append a final zero coordinate to give a line in $\mathbb C^{n + 1}$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Example 0.6, pp. 6–7. -/
@[no_expose] def skeletonInclusion (n : ℕ) : C(ℙ ℂ (Fin n → ℂ), ℙ ℂ (Fin (n + 1) → ℂ)) :=
  let i := (snocLinear n).toLinearMap.comp (LinearMap.inl ℂ _ _)
  let hi := (snocLinear n).injective.comp LinearMap.inl_injective
  ⟨map i hi, continuous_map hi i.continuous_of_finiteDimensional⟩

lemma skeletonInclusion_mk (n : ℕ) (v : Fin n → ℂ) (hv : v ≠ 0) :
    skeletonInclusion n (mk ℂ v hv) = mk ℂ (Fin.snoc v 0) (by
      intro h; apply hv; ext i; simpa using congrFun h i.castSucc) := by rfl

/-- **One even-dimensional cell between consecutive complex projective spaces.** For every
$n\ge 0$, the standard inclusion from the lines of $\mathbb C^n$ to those of $\mathbb C^{n + 1}$
is obtained by attaching one standard real $2n$-disk along its boundary: there are attaching
and characteristic maps making the square with the standard boundary inclusion a pushout
of topological spaces. At $n=0$ the lower projective space and the disk boundary are empty.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Example 0.6, pp. 6–7; §3.2, proof of Theorem 3.19, pp. 220–221. -/
theorem exists_isPushout_diskBoundaryInclusion (n : ℕ) :
    ∃ (a : TopCat.diskBoundary.{0} (2 * n) ⟶ TopCat.of (ℙ ℂ (Fin n → ℂ)))
      (c : TopCat.disk.{0} (2 * n) ⟶ TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ))),
      IsPushout a (TopCat.diskBoundaryInclusion (2 * n))
        (TopCat.ofHom (skeletonInclusion n)) c := by
  let es : TopCat.diskBoundary (2 * n) ≅ TopCat.of (sphere (0 : CV n) 1) :=
    TopCat.isoOfHomeo (sphereCoordinates n)
  let ed : TopCat.disk (2 * n) ≅ TopCat.of (closedBall (0 : CV n) 1) :=
    TopCat.isoOfHomeo (diskCoordinates n)
  let L : TopCat.of (ℙ ℂ (CV n)) ≅ TopCat.of (ℙ ℂ (Fin n → ℂ)) :=
    TopCat.isoOfHomeo (projectiveCongr (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)))
  let P : TopCat.of (ℙ ℂ (CV n × ℂ)) ≅ TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ)) :=
    TopCat.isoOfHomeo (projectiveCongr (appendCoordinates n))
  let a := es.hom ≫ TopCat.ofHom (attaching (CV n)) ≫ L.hom
  let c := ed.hom ≫ TopCat.ofHom (characteristic (CV n)) ≫ P.hom
  refine ⟨a, c, (isPushout (CV n)).of_iso es.symm L ed.symm P ?_ ?_ ?_ ?_⟩
  · simp [a]
  · ext x; rfl
  · ext p
    induction p using Projectivization.ind with | h v hv => rfl
  · simp [c]

end Standard

end Projectivization.CellAttachment
