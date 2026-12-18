/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Coefficient transformations on triangles and their connecting readers

Let $C,D$ have integer shifts and let $F,G:C\to D$ commute with those shifts.
A compatible coefficient transformation $\tau:F\to G$ gives a morphism between
the actual triangles obtained by applying the native triangle functors.
Its three components are the original coefficient components. Its last square
uses the specified shift compatibility, so the original connecting arrow is retained.

For a reader $P:D\to A$ with a native integer shift sequence, this gives the
connecting-map square in every pair of consecutive degrees. Changing the final
reader by $b:H\to K$, with $H,K:A\to B$, respects that square. No homological
exactness, distinguished-triangle condition or exactness of a reader is required
for these naturality equations. All category universes are independent.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uC vC uD vD uE vE uS uA vA uB vB

namespace CategoryTheory.NatTrans

/-- **Horizontal coefficient composition has its earned shift compatibility.**
Let $S$ be an additive monoid of shifts and let the four functors in
$\alpha:F\to F'$ and $\beta:G\to G'$ commute with those shifts.
If $\alpha,\beta$ are compatible with the shifts, so is their horizontal composite
$\alpha*\beta:G F\to G'F'$. The native whiskering and composition instances
give this compatibility through the actual horizontal-composition equation.

Source: derived here. -/
theorem CommShift.hcomp {C : Type uC} [Category.{vC} C]
    {D : Type uD} [Category.{vD} D] {E : Type uE} [Category.{vE} E]
    {S : Type uS} [AddMonoid S] [HasShift C S] [HasShift D S] [HasShift E S]
    {F F' : C ⥤ D} {G G' : D ⥤ E}
    [F.CommShift S] [F'.CommShift S] [G.CommShift S] [G'.CommShift S]
    (α : F ⟶ F') (β : G ⟶ G') [α.CommShift S] [β.CommShift S] :
    (α ◫ β).CommShift S := by
  rw [Functor.NatTrans.hcomp_eq_whiskerLeft_comp_whiskerRight]
  infer_instance

variable {C : Type uC} [Category.{vC} C] [HasShift C ℤ]
  {D : Type uD} [Category.{vD} D] [HasShift D ℤ]
  {F G J : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ] [J.CommShift ℤ]

/-- **The original coefficient transformation induces triangle morphisms.**
For $\tau:F\to G$ compatible with integer shifts, the natural transformation
$\tau_\triangle:F_\triangle\to G_\triangle$ has components
$(\tau_{T_1},\tau_{T_2},\tau_{T_3})$ on each triangle $T$.
The third square uses $\tau_{T_1[1]}$ and the native shift charts, preserving
the actual connecting morphism rather than supplying a desired triangle comparison.

Source: derived here. -/
@[simps]
def mapTriangle (τ : F ⟶ G) [τ.CommShift ℤ] : F.mapTriangle ⟶ G.mapTriangle where
  app T :=
    { hom₁ := τ.app T.obj₁
      hom₂ := τ.app T.obj₂
      hom₃ := τ.app T.obj₃
      comm₁ := τ.naturality T.mor₁
      comm₂ := τ.naturality T.mor₂
      comm₃ := by
        change (F.map T.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫
            (τ.app T.obj₁)⟦(1 : ℤ)⟧' =
          τ.app T.obj₃ ≫ (G.map T.mor₃ ≫ (G.commShiftIso (1 : ℤ)).hom.app T.obj₁)
        calc
          _ = F.map T.mor₃ ≫
              (τ.app (T.obj₁⟦(1 : ℤ)⟧) ≫ (G.commShiftIso (1 : ℤ)).hom.app T.obj₁) := by
            rw [Category.assoc, NatTrans.shift_app_comm τ (1 : ℤ) T.obj₁]
          _ = (F.map T.mor₃ ≫ τ.app (T.obj₁⟦(1 : ℤ)⟧)) ≫
              (G.commShiftIso (1 : ℤ)).hom.app T.obj₁ :=
            (Category.assoc _ _ _).symm
          _ = (τ.app T.obj₃ ≫ G.map T.mor₃) ≫
              (G.commShiftIso (1 : ℤ)).hom.app T.obj₁ :=
            congrArg (fun f => f ≫ (G.commShiftIso (1 : ℤ)).hom.app T.obj₁)
              (τ.naturality T.mor₃)
          _ = _ := Category.assoc _ _ _ }
  naturality {T T'} φ := by
    ext
    · exact τ.naturality φ.hom₁
    · exact τ.naturality φ.hom₂
    · exact τ.naturality φ.hom₃

/-- **Identity coefficients give the identity triangle transformation.**
The equation is $(1_F)_\triangle=1_{F_\triangle}$, with the original shift charts fixed.

Source: derived here. -/
@[simp] theorem mapTriangle_id : mapTriangle (𝟙 F) = 𝟙 F.mapTriangle := by
  ext T <;> rfl

/-- **Ordered coefficient composition is preserved on triangles.**
For shift-compatible $\tau:F\to G$ and $\upsilon:G\to J$,
$(\upsilon\circ\tau)_\triangle=\upsilon_\triangle\circ\tau_\triangle$.
Both sides retain the original coefficient maps and native shifted endpoints.

Source: derived here. -/
theorem mapTriangle_comp (τ : F ⟶ G) (υ : G ⟶ J)
    [τ.CommShift ℤ] [υ.CommShift ℤ] :
    mapTriangle (τ ≫ υ) = mapTriangle τ ≫ mapTriangle υ := by
  ext T <;> rfl

/-- **A coefficient isomorphism has the native triangle-isomorphism reader.**
For a shift-compatible isomorphism $e:F\cong G$, the coefficient transformation
$(e_{\rm hom})_\triangle$ is exactly the hom of the native triangle isomorphism.
This identifies the earned triangle arrow with its existing native isomorphism.

Source: derived here. -/
theorem mapTriangle_iso_hom [Preadditive C] [Preadditive D]
    (e : F ≅ G) [e.hom.CommShift ℤ] :
    mapTriangle e.hom = (Functor.mapTriangleIso e).hom := by
  ext T <;> rfl

variable {A : Type uA} [Category.{vA} A]
  {B : Type uB} [Category.{vB} B]

/-- **The actual connecting readers respect coefficient changes in every degree.**
Let $P:D\to A$ have a native integer shift sequence. For $T\in\operatorname{Triangle}(C)$
and $n_0+1=n_1$, write $\delta_F$ and $\delta_G$ for the native connecting readers
of $F_\triangle(T)$ and $G_\triangle(T)$. Then
$$
\delta_G\circ P[n_0](\tau_{T_3})
 =P[n_1](\tau_{T_1})\circ\delta_F.
$$
The original triangle morphism and native shift sequence determine every endpoint.
No exactness or invertibility of $\tau$ is an input.

Source: derived here. -/
theorem mapTriangle_connecting (τ : F ⟶ G) [τ.CommShift ℤ]
    (P : D ⥤ A) [P.ShiftSequence ℤ] (T : Triangle C)
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    (P.shift n₀).map (τ.app T.obj₃) ≫
        P.homologySequenceδ (G.mapTriangle.obj T) n₀ n₁ h =
      P.homologySequenceδ (F.mapTriangle.obj T) n₀ n₁ h ≫
        (P.shift n₁).map (τ.app T.obj₁) := by
  exact P.homologySequenceδ_naturality ((mapTriangle τ).app T) n₀ n₁ h

/-- **Connecting coefficients and final-reader changes interchange.**
Retain $P,T,n_0,n_1,\tau$ above and let $b:H\to K$ for arbitrary readers $H,K:A\to B$.
Writing $s=P[n_0](\tau_{T_3})$ and $t=P[n_1](\tau_{T_1})$, the equation is
$$
b_{P[n_1]G(T_1)}\circ H(\delta_G)\circ H(s)
 =K(t)\circ b_{P[n_1]F(T_1)}\circ H(\delta_F).
$$
This is the original connecting square and the actual naturality square for $b$.
Neither reader is required to be exact or faithful.

Source: derived here. -/
theorem mapTriangle_connecting_reader_interchange (τ : F ⟶ G) [τ.CommShift ℤ]
    (P : D ⥤ A) [P.ShiftSequence ℤ] (T : Triangle C)
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) (H K : A ⥤ B) (b : H ⟶ K) :
    H.map ((P.shift n₀).map (τ.app T.obj₃)) ≫
        H.map (P.homologySequenceδ (G.mapTriangle.obj T) n₀ n₁ h) ≫
          b.app ((P.shift n₁).obj (G.obj T.obj₁)) =
      H.map (P.homologySequenceδ (F.mapTriangle.obj T) n₀ n₁ h) ≫
        b.app ((P.shift n₁).obj (F.obj T.obj₁)) ≫
          K.map ((P.shift n₁).map (τ.app T.obj₁)) := by
  have hs := mapTriangle_connecting τ P T n₀ n₁ h
  calc
    _ = H.map ((P.shift n₀).map (τ.app T.obj₃) ≫
        P.homologySequenceδ (G.mapTriangle.obj T) n₀ n₁ h) ≫ b.app _ :=
      (H.map_comp_assoc _ _ _).symm
    _ = H.map (P.homologySequenceδ (F.mapTriangle.obj T) n₀ n₁ h ≫
        (P.shift n₁).map (τ.app T.obj₁)) ≫ b.app _ :=
      congrArg (fun f => H.map f ≫ b.app _) hs
    _ = H.map (P.homologySequenceδ (F.mapTriangle.obj T) n₀ n₁ h) ≫
        H.map ((P.shift n₁).map (τ.app T.obj₁)) ≫ b.app _ :=
      H.map_comp_assoc _ _ _
    _ = _ := congrArg
      (fun f => H.map (P.homologySequenceδ (F.mapTriangle.obj T) n₀ n₁ h) ≫ f)
      (b.naturality ((P.shift n₁).map (τ.app T.obj₁)))

end CategoryTheory.NatTrans
