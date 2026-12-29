/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFChartSections

/-!
# Changes of frame on a common source neighborhood

Compare two frames by taking a ratio on a chart where their labels agree. Cofilteredness
makes the value on the test scheme independent of the chart and of both comparison maps.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections

namespace MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure

open EtaleMonoidInverseImage

universe u

namespace Framed

variable {X Y Z : Scheme.{u}} {A : MonoidSheaf X} {D : Structure A}
  {p : Y ⟶ X} {q : Z ⟶ X} {P Q : Neighborhood p} {s t u : D.Framed p}
  {r r' : Γ(Y, ⊤)}

/-- Along the given arrows from a common neighborhood, the two source labels restrict to one
label and a function on its chart scales the first moved frame to the second and pulls back to
`r` along the test lift. -/
def RatioAt (s t : D.Framed p) (i : P ⟶ s.chart) (j : P ⟶ t.chart) (r : Γ(Y, ⊤)) : Prop :=
  ∃ (b : Label A P.1) (h : A.obj.map i.1.op s.label = b) (k : A.obj.map j.1.op t.label = b)
    (x : Γ(P.1.left, ⊤)), D.move j.1 k t.vec = x • D.move i.1 h s.vec ∧ P.base.appTop x = r

namespace RatioAt

variable {i : P ⟶ s.chart} {j : P ⟶ t.chart} {l : P ⟶ u.chart}

private theorem refine (e : RatioAt s t i j r) (a : Q ⟶ P) :
    RatioAt s t (a ≫ i) (a ≫ j) r := by
  obtain ⟨b, h, k, x, he, hx⟩ := e
  have hv := congrArg (D.move a.1 (a := b) rfl) he
  rw [move_move, move_smul, move_move] at hv
  refine ⟨A.obj.map a.1.op b, ?_, ?_, a.1.left.appTop x, hv, ?_⟩
  · exact (mapComposition A i.1 a.1 _).trans (congrArg (A.obj.map a.1.op) h)
  · exact (mapComposition A j.1 a.1 _).trans (congrArg (A.obj.map a.1.op) k)
  · rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, Neighborhood.fac, hx]

private theorem unique (e : RatioAt s t i j r) (e' : RatioAt s t i j r') : r = r' := by
  obtain ⟨b, h, k, x, he, rfl⟩ := e
  obtain ⟨c, h', k', y, he', rfl⟩ := e'
  subst b c
  exact congrArg P.base.appTop ((D.move_frame i.1 rfl s.frame).bijective_self.1
    (he.symm.trans he'))

private theorem trans (e : RatioAt s t i j r) (e' : RatioAt t u j l r') :
    RatioAt s u i l (r * r') := by
  obtain ⟨b, h, k, x, he, rfl⟩ := e
  obtain ⟨c, h', k', y, he', rfl⟩ := e'
  subst c
  refine ⟨b, h, k'.trans k, x * y, ?_, map_mul _ _ _⟩
  cases k
  rw [he', he, ← mul_smul, mul_comm]

end RatioAt

/-- There is a common neighborhood with arrows to both charts on which the restricted labels
agree and a function scaling the first moved frame to the second pulls back to `r` on the test. -/
def Ratio (s t : D.Framed p) (r : Γ(Y, ⊤)) : Prop :=
  ∃ (P : Neighborhood p) (i : P ⟶ s.chart) (j : P ⟶ t.chart), RatioAt s t i j r

private theorem exists_ratio (e : s.toRepresentative.Related t.toRepresentative) :
    ∃ r, Ratio s t r := by
  obtain ⟨P, i, j, h⟩ := e
  obtain ⟨x, hx⟩ := (D.move_frame i.1 h s.frame).bijective_self.2 (D.move j.1 rfl t.vec)
  exact ⟨_, P, i, j, _, h, rfl, x, hx.symm, rfl⟩

namespace Ratio

/-- Every framed representative has ratio one to itself. -/
theorem refl (s : D.Framed p) : Ratio s s 1 :=
  ⟨s.chart, 𝟙 _, 𝟙 _, _, rfl, rfl, 1, (one_smul _ _).symm, map_one _⟩

private theorem unique (e : Ratio s t r) (e' : Ratio s t r') : r = r' := by
  obtain ⟨P, i, j, h⟩ := e
  obtain ⟨Q, k, l, h'⟩ := e'
  obtain ⟨R, a, b, ha, hb⟩ := Neighborhood.common_pair i j k l
  have he := h.refine a
  rw [ha, hb] at he
  exact he.unique (h'.refine b)

private theorem trans (e : Ratio s t r) (e' : Ratio t u r') : Ratio s u (r * r') := by
  obtain ⟨P, i, j, h⟩ := e
  obtain ⟨Q, k, l, h'⟩ := e'
  obtain ⟨R, a, b, ha, _⟩ := Neighborhood.common_pair j j k k
  have he := h.refine a
  rw [ha] at he
  exact ⟨R, _, _, he.trans (h'.refine b)⟩

private theorem pull (e : Ratio s t r) (a : Z ⟶ Y) (h : a ≫ p = q) :
    Ratio (s.pull a h) (t.pull a h) (a.appTop r) := by
  obtain ⟨P, i, j, b, hi, hj, x, hx, rfl⟩ := e
  let F := Neighborhood.pull a h
  refine ⟨F.obj P, F.map i, F.map j, b, hi, hj, x, hx, ?_⟩
  exact ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop a P.base) x

end Ratio

/-- Every point of the test has an étale neighborhood on which the two pulled-back framed
representatives admit a ratio. -/
def Comparable (s t : D.Framed p) : Prop :=
  ∀ y : Y, ∃ (Z : Scheme.{u}) (a : Z ⟶ Y), Etale a ∧ y ∈ Set.range a ∧
    ∃ r, Ratio (s.pull a rfl) (t.pull a rfl) r

/-- For two framed representatives comparable étale locally, there is a global function whose
pullback along any test map equals every ratio witnessed there for the pulled representatives. -/
theorem exists_scalar (h : Comparable s t) :
    ∃ r : Γ(Y, ⊤), ∀ {Z : Scheme.{u}} (a : Z ⟶ Y) x,
      Ratio (s.pull a rfl) (t.pull a rfl) x → a.appTop r = x := by
  refine Scheme.exists_etale_function (fun {Z} a => Ratio (s.pull a rfl) (t.pull a rfl))
    h ?_ (fun e e' => e.unique e')
  intro Z W a x e b
  have k := e.pull b (Category.assoc b a p).symm
  rwa [pull_pull, pull_pull] at k

/-- For framed representatives that admit ratios étale locally at every point of a test, the
global function on that test obtained by descending the ratios. -/
def scalar (s t : D.Framed p) (h : Comparable s t) : Γ(Y, ⊤) := (exists_scalar h).choose

/-- For comparable framed representatives, pulling back their descended scalar along `a` gives
any ratio witnessed for the two representatives pulled back along `a`. -/
theorem scalar_spec (h : Comparable s t) (a : Z ⟶ Y) (e : a ≫ p = q) {x : Γ(Z, ⊤)}
    (hx : Ratio (s.pull a e) (t.pull a e) x) : a.appTop (scalar s t h) = x := by
  subst q
  exact (exists_scalar h).choose_spec a x hx

/-- If a ratio of two comparable framed representatives is witnessed on the test itself, it
equals their descended scalar. -/
theorem scalar_eq (h : Comparable s t) (e : Ratio s t r) : scalar s t h = r := by
  have he := scalar_spec h (𝟙 Y) (Category.id_comp p) (x := r) (by rwa [pull_id, pull_id])
  simpa using he

/-- For comparable framed representatives whose pullbacks along `a` are comparable, the pullback
of their scalar is the scalar of their pullbacks. -/
theorem scalar_pull (h : Comparable s t) (a : Z ⟶ Y) (e : a ≫ p = q)
    (k : Comparable (s.pull a e) (t.pull a e)) :
    a.appTop (scalar s t h) = scalar (s.pull a e) (t.pull a e) k := by
  subst q
  apply Scheme.eq_of_etale_local
  intro z
  obtain ⟨W, b, hb, hz, x, hx⟩ := k z
  refine ⟨W, b, hb, hz, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop]
  refine Eq.trans ?_ ((exists_scalar k).choose_spec b x hx).symm
  rw [pull_pull, pull_pull] at hx
  exact scalar_spec h _ (Category.assoc b a p) hx

/-- Pulling a framed representative back along equal maps with the same composite test gives
equal representatives. -/
theorem pull_congr (s : D.Framed p) {a b : Z ⟶ Y} (h : a = b) (e : a ≫ p = q)
    (k : b ≫ p = q) : s.pull a e = s.pull b k := by subst b; rfl

/-- For three pairwise comparable framed representatives on one test, the scalar from the first
to the second times that from the second to the third equals the scalar from the first to the
third. -/
theorem scalar_trans (h : Comparable s t) (k : Comparable t u) (l : Comparable s u) :
    scalar s t h * scalar t u k = scalar s u l := by
  apply Scheme.eq_of_etale_local
  intro y
  obtain ⟨W, a, ha, ⟨w, hw⟩, x, hx⟩ := h y
  obtain ⟨V, b, hb, hy, z, hz⟩ := k y
  obtain ⟨R, i, hi, ⟨v, hv⟩, j, he⟩ := b.etale_lift a w (hw.symm ▸ hy)
  refine ⟨R, i ≫ a, inferInstance, ⟨v, by rw [Scheme.Hom.comp_apply, hv, hw]⟩, ?_⟩
  have hx' := hx.pull i (Category.assoc i a p).symm
  have hz' := hz.pull j ((Category.assoc j b p).symm.trans (congrArg (· ≫ p) he.symm))
  rw [pull_pull, pull_pull] at hx' hz'
  have ht (t : D.Framed p) : t.pull (j ≫ b) (congrArg (· ≫ p) he.symm) =
      t.pull (i ≫ a) rfl := by
    exact pull_congr t he.symm _ _
  rw [ht, ht] at hz'
  rw [map_mul, scalar_spec h _ rfl hx', scalar_spec k _ rfl hz',
    scalar_spec l _ rfl (hx'.trans hz')]

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. For two framed representatives over `a ≫ f`,
if their images over `a` agree after common refinement, they admit a ratio étale locally at
every point of the test. -/
theorem comparable_of_image {T : Scheme.{u}} (f : T ⟶ X) [HasInverseImage f] (a : Y ⟶ T)
    {s t : D.Framed (a ≫ f)}
    (e : (s.toRepresentative.image f a).Related (t.toRepresentative.image f a)) :
    Comparable s t := by
  intro y
  obtain ⟨Z, b, hb, hy, h⟩ := Representative.local_related f a e y
  exact ⟨Z, b, hb, hy, exists_ratio h⟩

end Framed
end MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure
