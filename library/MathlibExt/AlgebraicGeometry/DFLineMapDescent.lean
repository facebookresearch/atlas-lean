/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFLineTests

/-!
# Descent of maps specified on local frames

An equation on a test specifies the value of a proposed map on one section. Require
a covering supply of equations on frames and compatibility with changes of coordinates.
A local frame then determines the image of any section by scalar multiplication.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
@[expose] public noncomputable section

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X Y Z : Scheme.{u}} {L M : X.Modules} {U V : X.Opens}

/-- An isomorphism preserves frames, on every open of the scheme. -/
lemma isFrameOn_iso_app (φ : L ⟶ M) [IsIso φ] {s : Γ(L, U)}
    (hs : IsFrameOn s U) : IsFrameOn (φ.app U s) U := by
  intro V hv _
  have he (r : Γ(X, V)) :
      r • M.presheaf.map (homOfLE hv).op (φ.app U s) =
        φ.app V (r • L.presheaf.map (homOfLE hv).op s) := by
    rw [Hom.app_smul, app_res]
  exact (funext he).symm ▸
    (ConcreteCategory.bijective_of_isIso (φ.app V)).comp (hs.bijective hv hv)

namespace TestSection

private theorem eval_add (p : Y ⟶ X) (h : ⊤ ≤ p ⁻¹ᵁ U) (s t : Γ(L, U)) :
    eval p h (s + t) = eval p h s + eval p h t := by
  unfold eval localPullbackOn localPullback
  rw [map_add, map_add]

/-- The map on test sections respects scalars by `Hom.app_smul`. -/
theorem map_smul (p : Y ⟶ X) (φ : L ⟶ M) (a : Γ(Y, ⊤)) (s : TestSection L p) :
    map p φ (a • s) = a • map p φ s := Hom.app_smul _ a s

/-- Restriction along a map of tests over `X` takes a global frame on the first test to a global
frame on the refining test. -/
theorem res_frame {p : Y ⟶ X} {q : Z ⟶ X} (a : Z ⟶ Y) (e : a ≫ p = q)
    {s : TestSection L p} (h : IsFrameOn s ⊤) :
    IsFrameOn (res a e s) ⊤ :=
  isFrameOn_iso_app (compare L a e).hom (frame_eval a le_rfl h)

end TestSection

open TestSection

/-- A relation prescribing images of test sections, stable under restriction to further tests.
Étale locally through every point of each test, a source frame has a prescribed image. For two
related pairs on the same test, equality of scalar multiples of the source sections implies
equality of the corresponding multiples of the images. -/
structure FrameEquations (L M : X.Modules) where
  holds : ∀ {Y : Scheme.{u}} (p : Y ⟶ X), TestSection L p → TestSection M p → Prop
  cover : ∀ {Y : Scheme.{u}} (p : Y ⟶ X) (y : Y),
    ∃ (Z : Scheme.{u}) (a : Z ⟶ Y), Etale a ∧ y ∈ Set.range a ∧
      ∃ s t, IsFrameOn s ⊤ ∧ holds (a ≫ p) s t
  stable : ∀ {Y Z : Scheme.{u}} {p : Y ⟶ X} {s t}, holds p s t → ∀ a : Z ⟶ Y,
    holds (a ≫ p) (res a rfl s) (res a rfl t)
  agree : ∀ {Y : Scheme.{u}} {p : Y ⟶ X} {s t s' t'}, holds p s t → holds p s' t' →
    ∀ r r' : Γ(Y, ⊤), r • s = r' • s' → r • t = r' • t'

namespace FrameEquations

variable (E : FrameEquations L M) (hM : IsLineBundle M)
  {p : Y ⟶ X} {s : TestSection L p} {t : TestSection M p}

include hM in
private theorem solution (U : X.Opens) (x : Γ(L, U)) :
    ∃ z : Γ(M, U), ∀ {Y : Scheme.{u}} (p : Y ⟶ X) (hp : ⊤ ≤ p ⁻¹ᵁ U)
      {s t}, E.holds p s t → ∀ r : Γ(Y, ⊤), r • s = eval p hp x → eval p hp z = r • t := by
  let P {Y : Scheme.{u}} (p : Y ⟶ X) (z : TestSection M p) :=
    ∃ (hp : ⊤ ≤ p ⁻¹ᵁ U) (s : TestSection L p) (t : TestSection M p) (r : Γ(Y, ⊤)),
      E.holds p s t ∧ r • s = eval p hp x ∧ z = r • t
  suffices ∃ z : Γ(M, U), ∀ {Y : Scheme.{u}} (p : Y ⟶ X) (hp : ⊤ ≤ p ⁻¹ᵁ U)
      (u : TestSection M p), P p u → eval p hp z = u by
    obtain ⟨z, hz⟩ := this
    exact ⟨z, fun {Y} p hp {s t} he r hr => hz p hp _ ⟨hp, _, _, r, he, hr, rfl⟩⟩
  refine TestSection.glue P ?_ ?_ ?_ hM
  · intro Y p hp y
    obtain ⟨Z, a, ha, hy, s, t, hs, he⟩ := E.cover p y
    have h : ⊤ ≤ (a ≫ p) ⁻¹ᵁ U := fun _ _ => hp trivial
    obtain ⟨r, hr⟩ := hs.bijective_self.2 (eval (a ≫ p) h x)
    exact ⟨Z, a, ha, hy, _, h, s, t, r, he, hr, rfl⟩
  · rintro Y Z p _ ⟨hp, s, t, r, he, hr, rfl⟩ a
    refine ⟨fun _ _ => hp trivial, _, _, a.appTop r, E.stable he a, ?_, res_smul a rfl r t⟩
    rw [← res_smul, hr, res_eval]
  · rintro Y p _ _ ⟨hp, s, t, r, he, hr, rfl⟩ ⟨_, s', t', r', he', hr', rfl⟩
    exact E.agree he he' r r' (hr.trans hr'.symm)

private def image (E : FrameEquations L M) (hM : IsLineBundle M) (x : Γ(L, U)) : Γ(M, U) :=
  (E.solution hM U x).choose

include hM in
private lemma test (h : E.holds p s t) (hp : ⊤ ≤ p ⁻¹ᵁ U)
    (x : Γ(L, U)) (r : Γ(Y, ⊤)) (hr : r • s = eval p hp x) :
    eval p hp (E.image hM x) = r • t := (E.solution hM U x).choose_spec p hp h r hr

include E hM in
private lemma check {x y : Γ(M, U)}
    (he : ∀ {Y : Scheme.{u}} (p : Y ⟶ X) (hp : ⊤ ≤ p ⁻¹ᵁ U)
      {s t}, IsFrameOn s ⊤ → E.holds p s t → eval p hp x = eval p hp y) : x = y := by
  apply TestSection.ext hM
  intro Y p hp y
  obtain ⟨Z, a, ha, hy, s, t, hs, h⟩ := E.cover p y
  exact ⟨Z, a, ha, hy, he _ _ hs h⟩

private def imageLinear (E : FrameEquations L M) (hM : IsLineBundle M) (U : X.Opens) :
    Γ(L, U) →ₗ[Γ(X, U)] Γ(M, U) where
  toFun := E.image hM
  map_add' x y := by
    apply E.check hM
    intro Y p hp s t hs h
    obtain ⟨r, hr⟩ := hs.bijective_self.2 (eval p hp x)
    obtain ⟨u, hu⟩ := hs.bijective_self.2 (eval p hp y)
    rw [eval_add, E.test hM h hp x r hr, E.test hM h hp y u hu, ← add_smul]
    apply E.test hM h
    exact (add_smul _ _ _).trans ((congrArg₂ (· + ·) hr hu).trans (eval_add _ _ _ _).symm)
  map_smul' r x := by
    rw [RingHom.id_apply]
    apply E.check hM
    intro Y p hp s t hs h
    obtain ⟨u, hu⟩ := hs.bijective_self.2 (eval p hp x)
    rw [eval_smul, E.test hM h hp x u hu, ← mul_smul]
    apply E.test hM h
    rw [mul_smul, eval_smul]
    exact congrArg (p.evalOn U hp r • ·) hu

include hM in
private lemma image_res (k : V ≤ U) (x : Γ(L, U)) :
    E.image hM (L.presheaf.map (homOfLE k).op x) =
      M.presheaf.map (homOfLE k).op (E.image hM x) := by
  apply E.check hM
  intro Y p hp s t hs h
  have hU : ⊤ ≤ p ⁻¹ᵁ U := fun _ hy => k (hp hy)
  obtain ⟨r, hr⟩ := hs.bijective_self.2 (eval p hU x)
  rw [eval_restrict, E.test hM h hU x r hr]
  apply E.test hM h
  rw [eval_restrict]
  exact hr

private def hom (E : FrameEquations L M) (hM : IsLineBundle M) : L ⟶ M :=
  ⟨{ app := fun U => ModuleCat.ofHom (E.imageLinear hM U.unop)
     naturality := by
       intro U V i
       apply ModuleCat.hom_ext
       ext x
       exact E.image_res hM i.unop.le x }⟩

include hM in
private lemma solve_local (h : E.holds p s t) (hs : IsFrameOn s ⊤)
    (hp : ⊤ ≤ p ⁻¹ᵁ U) {x : Γ(L, U)} (hx : IsFrameOn x U) :
    TestSection.map p (E.hom hM) s = t := by
  obtain ⟨r, hr⟩ := hs.bijective_self.2 (eval p hp x)
  obtain ⟨a, ha⟩ := (frame_eval p hp hx).bijective_self.2 s
  dsimp only at hr ha
  have h1 : a * r = 1 := hs.bijective_self.1 (by
    change (a * r) • s = (1 : Γ(Y, ⊤)) • s
    rw [mul_smul, hr, ha, one_smul])
  have he : TestSection.map p (E.hom hM) (eval p hp x) = r • t :=
    (map_eval p (E.hom hM) hp x).trans (E.test hM h hp x r hr)
  calc
    _ = TestSection.map p (E.hom hM) (a • eval p hp x) := congrArg _ ha.symm
    _ = _ := by rw [TestSection.map_smul, he, ← mul_smul, h1, one_smul]

include hM in
private theorem solve (hL : IsLineBundle L) (h : E.holds p s t) (hs : IsFrameOn s ⊤) :
    TestSection.map p (E.hom hM) s = t := by
  choose U hx b hb using TestSection.exists_frame hL
  apply eq_of_res (fun x => p ⁻¹ᵁ U x) (fun y => ⟨p y, hx _⟩)
  intro x
  rw [← map_res]
  exact E.solve_local hM (E.stable h _) (res_frame _ rfl hs) (fun y _ => y.2) (hb x)

/-- Two maps to a line are equal if they agree on a frame étale locally on each test. -/
theorem hom_ext (hM : IsLineBundle M) {φ ψ : L ⟶ M}
    (h : ∀ {Y : Scheme.{u}} (p : Y ⟶ X) (y : Y),
      ∃ (Z : Scheme.{u}) (a : Z ⟶ Y), Etale a ∧ y ∈ Set.range a ∧
        ∃ s : TestSection L (a ≫ p), IsFrameOn s ⊤ ∧
          TestSection.map (a ≫ p) φ s = TestSection.map (a ≫ p) ψ s) : φ = ψ := by
  apply Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro x
  apply TestSection.ext hM
  intro Y p hp y
  obtain ⟨Z, a, ha, hy, s, hs, e⟩ := h p y
  refine ⟨Z, a, ha, hy, ?_⟩
  have hU : ⊤ ≤ (a ≫ p) ⁻¹ᵁ U := fun _ _ => hp trivial
  obtain ⟨r, hr⟩ := hs.bijective_self.2 (eval _ hU x)
  dsimp only at hr
  rw [← map_eval, ← map_eval, ← hr, TestSection.map_smul, TestSection.map_smul, e]

/-- A compatible system of frame equations between lines determines a unique native
module map with the prescribed values on all test frames. -/
theorem existsUnique_map (E : FrameEquations L M) (hL : IsLineBundle L) (hM : IsLineBundle M) :
    ∃! φ : L ⟶ M, ∀ {Y : Scheme.{u}} (p : Y ⟶ X) {s t}, E.holds p s t → IsFrameOn s ⊤ →
      TestSection.map p φ s = t := by
  refine ⟨E.hom hM, fun {Y} _ {s t} e h => E.solve hM hL e h, ?_⟩
  intro ψ hψ
  apply hom_ext hM
  intro Y p y
  obtain ⟨Z, a, ha, hy, s, t, hs, he⟩ := E.cover p y
  exact ⟨Z, a, ha, hy, s, hs, (hψ _ he hs).trans (E.solve hM hL he hs).symm⟩

end FrameEquations
end AlgebraicGeometry.Scheme.Modules
