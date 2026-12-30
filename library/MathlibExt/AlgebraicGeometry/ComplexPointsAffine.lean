/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import MathlibExt.AlgebraicGeometry.ComplexAnalytification
public import MathlibExt.AlgebraicGeometry.ComplexAnalytificationProper

/-!
# Complex points of affine open subschemes

Let `Y` be a scheme over `ℂ` and `V` an affine open subscheme.

## Main results

* `ComplexPoints.exists_eval_eq`: every ring homomorphism `Γ(Y, V) → ℂ` which is the identity on
  constants is the evaluation of regular functions at a complex point of `V`. By
  `ComplexPoints.eq_of_forall_eval_eq` this point is unique.
* `ComplexPoints.exists_eval_eq_div`: near a complex point of `V`, every regular function is a
  quotient of regular functions on `V`.
* `ComplexPoints.continuousAt_of_affine`: a criterion for the continuity at a point of a map with
  values in the complex points of `V`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace
open _root_.AlgebraicGeometry
open scoped Topology

namespace MathlibExt.AlgebraicGeometry.ComplexAnalytification.ComplexPoints

variable {Y : Scheme.{0}} {y : Y ⟶ Spec (.of ℂ)}

/-- Let `p₀` be a complex point of an affine open subscheme `V` and `g` a regular function on an
open subscheme `U` which contains `p₀`. There are regular functions `r` and `a` on `V` and a natural
number `k` such that `r(p₀) ≠ 0` and every complex point `p` of `V` with `r(p) ≠ 0` lies in `U` and
satisfies `g(p) = a(p) / r(p)^k`. -/
theorem exists_eval_eq_div {V U : Y.Opens} (hV : IsAffineOpen V) (g : Γ(Y, U))
    (p₀ : ComplexPoints y) (hp₀ : p₀.Mem V) (hp₀U : p₀.Mem U) :
    ∃ (r a : Γ(Y, V)) (k : ℕ), eval r p₀ hp₀ ≠ 0 ∧ ∀ (p : ComplexPoints y) (hp : p.Mem V),
      eval r p hp ≠ 0 → ∃ h : p.Mem U, eval g p h = eval a p hp / eval r p hp ^ k := by
  obtain ⟨r, hrU, hr⟩ := hV.exists_basicOpen_le
    ⟨p₀.schemePoint, (p₀.schemePoint_mem_iff U).2 hp₀U⟩ ((p₀.schemePoint_mem_iff V).2 hp₀)
  have := hV.isLocalization_basicOpen r
  obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj r (Y.presheaf.map (homOfLE hrU).op g)
  refine ⟨r, a, k, (mem_basicOpen_iff r hp₀).1 ((p₀.schemePoint_mem_iff _).1 hr),
    fun p hp hpr => ?_⟩
  have hm := (mem_basicOpen_iff r hp).2 hpr
  refine ⟨hm.mono hrU, (eq_div_iff (pow_ne_zero k hpr)).2 ?_⟩
  have h₁ := congrArg (evalHom p hm) ha
  rw [map_mul, map_pow] at h₁
  have h₂ : evalHom p hm (algebraMap Γ(Y, V) Γ(Y, Y.basicOpen r) r) = eval r p hp :=
    eval_map (Y.basicOpen_le r) r p hm
  have h₃ : evalHom p hm (algebraMap Γ(Y, V) Γ(Y, Y.basicOpen r) a) = eval a p hp :=
    eval_map (Y.basicOpen_le r) a p hm
  have h₄ : evalHom p hm (Y.presheaf.map (homOfLE hrU).op g) = eval g p (hm.mono hrU) :=
    eval_map hrU g p hm
  rw [h₂, h₃, h₄] at h₁
  exact h₁

/-- A map to the complex points of a scheme over `ℂ` is continuous at `b` if on a neighbourhood of
`b` it takes values in an affine open subscheme `V` and its composition with every regular function
on `V` is there equal to a function which is continuous at `b`. -/
theorem continuousAt_of_affine {V : Y.Opens} (hV : IsAffineOpen V) {B : Type*}
    [TopologicalSpace B] {f : B → ComplexPoints y} {b : B} (ev : Γ(Y, V) → B → ℂ)
    (hf : ∀ᶠ x in 𝓝 b, ∃ h : (f x).Mem V, ∀ r, eval r (f x) h = ev r x)
    (hc : ∀ r, ContinuousAt (ev r) b) : ContinuousAt f b := by
  refine tendsto_nhds_generateFrom_iff.2 ?_
  rintro _ ⟨U, g, W, hW, rfl⟩ ⟨hb, hbW⟩
  obtain ⟨hbV, hbe⟩ := hf.self_of_nhds
  obtain ⟨r, a, k, hr, h⟩ := exists_eval_eq_div hV g (f b) hbV hb
  rw [hbe] at hr
  have h₁ : ContinuousAt (fun x => ev a x / ev r x ^ k) b :=
    (hc a).div ((hc r).pow k) (pow_ne_zero k hr)
  have h₂ : ev a b / ev r b ^ k ∈ W := by
    obtain ⟨_, h₃⟩ := h (f b) hbV (by rw [hbe]; exact hr)
    rw [← hbe a, ← hbe r, ← h₃]
    exact hbW
  filter_upwards [hf, h₁ (hW.mem_nhds h₂), (hc r).eventually_ne hr] with x ⟨hxV, hxe⟩ hxW hxr
  obtain ⟨hxU, h₃⟩ := h (f x) hxV (by rw [hxe]; exact hxr)
  refine ⟨hxU, ?_⟩
  rw [h₃, hxe, hxe]
  exact hxW

private theorem appLE_comp_fromSpec {V : Y.Opens} (hV : IsAffineOpen V)
    (u : Spec (.of ℂ) ⟶ Spec Γ(Y, V)) (h : ⊤ ≤ (u ≫ hV.fromSpec) ⁻¹ᵁ V) :
    (u ≫ hV.fromSpec).appLE V ⊤ h = (Scheme.ΓSpecIso Γ(Y, V)).inv ≫ u.appTop := by
  rw [Scheme.Hom.comp_appLE, hV.fromSpec_app_self, Category.assoc]
  refine congrArg ((Scheme.ΓSpecIso Γ(Y, V)).inv ≫ ·) ?_
  exact (Scheme.Hom.map_appLE u _ _).trans (Scheme.Hom.appLE_eq_app u)

/-- A ring homomorphism from the regular functions on an affine open subscheme `V` to `ℂ` which is
the identity on constants is evaluation at a complex point of `V`. -/
theorem exists_eval_eq {V : Y.Opens} (hV : IsAffineOpen V) (l : Γ(Y, V) →+* ℂ)
    (hl : ∀ c, l (constHom (y := y) V c) = c) :
    ∃ (p : ComplexPoints y) (hp : p.Mem V), ∀ r, eval r p hp = l r := by
  let u : Spec (.of ℂ) ⟶ Spec Γ(Y, V) := Spec.map (CommRingCat.ofHom l)
  have hV' : ⊤ ≤ (u ≫ hV.fromSpec) ⁻¹ᵁ V := by
    rw [Scheme.Hom.comp_preimage, hV.fromSpec_preimage_self]
    exact le_rfl
  have happ : ∀ r, (u ≫ hV.fromSpec).appLE V ⊤ hV' r = (Scheme.ΓSpecIso (.of ℂ)).inv (l r) := by
    intro r
    rw [appLE_comp_fromSpec, ← Scheme.ΓSpecIso_inv_naturality]
    rfl
  have hy : (u ≫ hV.fromSpec) ≫ y = 𝟙 _ := by
    apply ext_of_isAffine
    ext s
    have hs : (Scheme.ΓSpecIso (.of ℂ)).inv ((Scheme.ΓSpecIso (.of ℂ)).hom s) = s :=
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of ℂ)).hom_inv_id s
    have h₁ : ((u ≫ hV.fromSpec) ≫ y).appTop =
        y.appLE ⊤ V (by simp) ≫ (u ≫ hV.fromSpec).appLE V ⊤ hV' :=
      ((Scheme.Hom.appLE_comp_appLE (u ≫ hV.fromSpec) y ⊤ V ⊤ _ _).trans
        (Scheme.Hom.appLE_eq_app _)).symm
    have h₂ : ((u ≫ hV.fromSpec) ≫ y).appTop s =
        (u ≫ hV.fromSpec).appLE V ⊤ hV'
          (constHom (y := y) V ((Scheme.ΓSpecIso (.of ℂ)).hom s)) := by
      rw [h₁]
      change _ = (u ≫ hV.fromSpec).appLE V ⊤ hV' (y.appLE ⊤ V _
        ((Scheme.ΓSpecIso (.of ℂ)).inv ((Scheme.ΓSpecIso (.of ℂ)).hom s)))
      rw [hs]
      rfl
    refine h₂.trans ?_
    rw [happ, hl, hs]
    rfl
  refine ⟨⟨u ≫ hV.fromSpec, hy⟩, eq_top_iff.2 hV', fun r => ?_⟩
  change (Scheme.ΓSpecIso (.of ℂ)).hom ((u ≫ hV.fromSpec).appLE V ⊤ _ r) = l r
  rw [happ]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of ℂ)).inv_hom_id (l r)

end MathlibExt.AlgebraicGeometry.ComplexAnalytification.ComplexPoints
