/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ComplexAnalytification
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Order.Filter.FilterProduct

/-!
# Evaluating complex points in an ultrapower

A family of complex points eventually in an affine open defines a point over the
ultrapower of `ℂ`. If this point belongs to another affine chart, a principal
open in the intersection lets us compute the very same point there.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Filter

namespace MathlibExt.AlgebraicGeometry.ComplexAnalytification.ComplexPoints

variable {X Y : Scheme.{0}} {y : X ⟶ Spec (.of ℂ)} {y' : Y ⟶ Spec (.of ℂ)}
  {U V : X.Opens} {ι : Type} {u : Ultrafilter ι}

/-- Recover a morphism from a spectrum by its values on an affine chart.
This is `AlgebraicGeometry.IsAffineOpen.SpecMap_appLE_fromSpec` specialized to the top
chart of `Spec R`. -/
theorem specMap_evaluation (hU : IsAffineOpen U) {R : CommRingCat.{0}}
    (g : Spec R ⟶ X) (hg : ⊤ ≤ g ⁻¹ᵁ U) :
    Spec.map (g.appLE U ⊤ hg ≫ (Scheme.ΓSpecIso R).hom) ≫ hU.fromSpec = g := by
  rw [Spec.map_comp, Category.assoc, hU.SpecMap_appLE_fromSpec g (isAffineOpen_top _),
    IsAffineOpen.fromSpec_top, ← Scheme.isoSpec_Spec_hom, Iso.hom_inv_id_assoc]

private theorem mem_basicOpen_iff (hU : IsAffineOpen U) {F : Type} [Field F]
    (e : Γ(X, U) ⟶ CommRingCat.of F) (r : Γ(X, U)) (z : Spec (.of F)) :
    (Spec.map e ≫ hU.fromSpec) z ∈ X.basicOpen r ↔ e r ≠ 0 := by
  change z ∈ Spec.map e ⁻¹ᵁ hU.fromSpec ⁻¹ᵁ X.basicOpen r ↔ _
  rw [hU.fromSpec_preimage_basicOpen, SpecMap_preimage_basicOpen]
  change e r ∉ (z : PrimeSpectrum F).asIdeal ↔ _
  have h (P : PrimeSpectrum F) (a : F) : a ∈ P.asIdeal ↔ a = 0 := by
    rw [P.asIdeal.eq_bot_of_prime, Ideal.mem_bot]
  exact not_congr (h z (e r))

private theorem mem_basicOpen_eval (hU : IsAffineOpen U) (p : ComplexPoints y)
    (hp : p.Mem U) (r : Γ(X, U)) : p.Mem (X.basicOpen r) ↔ eval r p hp ≠ 0 := by
  rw [mem_iff (IsLocalRing.closedPoint ℂ)]
  have h := mem_basicOpen_iff hU (p.hom.appLE U ⊤ hp.ge ≫ (Scheme.ΓSpecIso (.of ℂ)).hom)
    r (IsLocalRing.closedPoint ℂ)
  rw [specMap_evaluation] at h
  exact h

open Classical in
/-- Evaluation extended by zero away from the domain of the section. -/
def evalOrZero (r : Γ(X, U)) (x : ComplexPoints y) : ℂ :=
  if h : x.Mem U then eval r x h else 0

lemma evalOrZero_of_mem (r : Γ(X, U)) (x : ComplexPoints y) (hx : x.Mem U) :
    evalOrZero r x = eval r x hx := by simp [evalOrZero, hx]

variable (p : ι → ComplexPoints y)

/-- Evaluate in the ultrapower on an open that contains almost all the points. -/
def germEval (hp : ∀ᶠ i in (u : Filter ι), (p i).Mem U) :
    Γ(X, U) ⟶ CommRingCat.of (Germ (u : Filter ι) ℂ) :=
  CommRingCat.ofHom {
    toFun := fun r ↦ ↑(fun i ↦ evalOrZero r (p i))
    map_zero' := Germ.coe_eq.mpr (hp.mono fun i hi ↦ by
      simp only [evalOrZero_of_mem _ _ hi, eval_zero])
    map_one' := Germ.coe_eq.mpr (hp.mono fun i hi ↦ by
      simp only [evalOrZero_of_mem _ _ hi, eval_one])
    map_add' := fun r s ↦ Germ.coe_eq.mpr (hp.mono fun i hi ↦ by
      simp only [evalOrZero_of_mem _ _ hi, eval_add])
    map_mul' := fun r s ↦ Germ.coe_eq.mpr (hp.mono fun i hi ↦ by
      simp only [evalOrZero_of_mem _ _ hi, eval_mul]) }

/-- The point over the ultrapower computed on an eventual affine chart. -/
def germPoint (hU : IsAffineOpen U) (hp : ∀ᶠ i in (u : Filter ι), (p i).Mem U) :
    Spec (.of (Germ (u : Filter ι) ℂ)) ⟶ X :=
  Spec.map (germEval p hp) ≫ hU.fromSpec

private theorem germPoint_restrict (hU : IsAffineOpen U) (hV : IsAffineOpen V) (i : V ≤ U)
    (hp : ∀ᶠ j in (u : Filter ι), (p j).Mem U) (hq : ∀ᶠ j in (u : Filter ι), (p j).Mem V) :
    germPoint p hU hp = germPoint p hV hq := by
  have e : germEval p hp = X.presheaf.map (homOfLE i).op ≫ germEval p hq := by
    ext r
    refine Germ.coe_eq.mpr (hq.mono fun j hj ↦ ?_)
    exact (evalOrZero_of_mem r _ (hj.mono i)).trans
      ((eval_map i r _ hj).symm.trans (evalOrZero_of_mem _ _ hj).symm)
  unfold germPoint
  rw [e, Spec.map_comp, Category.assoc, hU.map_fromSpec hV]

/-- Every affine chart containing the ultrapower point eventually contains the
family and computes the same point. -/
theorem germPoint_change_chart (hU : IsAffineOpen U) (hp : ∀ᶠ i in (u : Filter ι), (p i).Mem U)
    (hV : IsAffineOpen V) (z : Spec (.of (Germ (u : Filter ι) ℂ)))
    (hz : germPoint p hU hp z ∈ V) :
    ∃ hq : ∀ᶠ i in (u : Filter ι), (p i).Mem V, germPoint p hU hp = germPoint p hV hq := by
  have hu : germPoint p hU hp z ∈ U := by
    change germPoint p hU hp z ∈ (U : Set X)
    rw [← hU.range_fromSpec]
    exact ⟨Spec.map (germEval p hp) z, rfl⟩
  obtain ⟨r, hr, hzr⟩ := hU.exists_basicOpen_le (V := V) ⟨_, hz⟩ hu
  have hn := (mem_basicOpen_iff hU (germEval p hp) r z).mp hzr
  have he : ∀ᶠ i in (u : Filter ι), evalOrZero r (p i) ≠ 0 :=
    Ultrafilter.eventually_not.mpr fun h ↦ hn (Germ.coe_eq.mpr h)
  have hd : ∀ᶠ i in (u : Filter ι), (p i).Mem (X.basicOpen r) := by
    filter_upwards [hp, he] with i hi hi'
    rw [mem_basicOpen_eval hU _ hi, ← evalOrZero_of_mem]
    exact hi'
  have hq := hd.mono fun _ hi ↦ hi.mono hr
  exact ⟨hq, (germPoint_restrict p hU (hU.basicOpen r) (X.basicOpen_le r) hp hd).trans
    (germPoint_restrict p hV (hU.basicOpen r) hr hq hd).symm⟩

/-- Evaluating after a morphism agrees with mapping the ultrapower point. -/
theorem germPoint_map (f : X ⟶ Y) (hf : f ≫ y' = y) {W : Y.Opens}
    (hU : IsAffineOpen U) (hW : IsAffineOpen W) (i : U ≤ f ⁻¹ᵁ W)
    (hp : ∀ᶠ j in (u : Filter ι), (p j).Mem U)
    (hq : ∀ᶠ j in (u : Filter ι), (map f hf (p j)).Mem W) :
    germPoint p hU hp ≫ f = germPoint (fun j ↦ map f hf (p j)) hW hq := by
  have e : germEval (fun j ↦ map f hf (p j)) hq = f.appLE W U i ≫ germEval p hp := by
    ext r
    refine Germ.coe_eq.mpr (hp.mono fun j hj ↦ ?_)
    have h := (map_mem_iff f hf (p j) W).mpr (hj.mono i)
    exact (evalOrZero_of_mem r _ h).trans ((eval_map_point f hf r _ h).trans
      ((eval_map i (f.app W r) _ hj).symm.trans (evalOrZero_of_mem _ _ hj).symm))
  unfold germPoint
  rw [e, Spec.map_comp, Category.assoc, Category.assoc, hW.SpecMap_appLE_fromSpec f hU i]

end MathlibExt.AlgebraicGeometry.ComplexAnalytification.ComplexPoints
