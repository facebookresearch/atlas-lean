/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.LeadingImageFiltrationGrade

/-!
# Naturality of the actual leading-image filtration comparison

An actual morphism of exact short complexes and a compatible map of their
full objects give commutative squares on all three image maps. The native
cokernel functor then maps the associated image-filtration grades.

The leading-image comparison commutes with this grade map. Its proof
uses the original image projections, which are epic, and the given
short-complex/full-object squares. The transformation need not be
invertible or monic, and no strictness of the image filtration is assumed.
Identity and composition retain those same actual maps.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]
  {S T : ShortComplex C} (φ : S ⟶ T)
  {H H' : C} (j : S.X₂ ⟶ H) (j' : T.X₂ ⟶ H')
  (w : H ⟶ H') (hj : φ.τ₂ ≫ j' = j ≫ w)

/-- **An actual short-complex morphism maps the leading images.**
For abelian \(C\) and \(\phi:S\to T\), the square on the outgoing arrows
defines \(\operatorname{im}(S.g)\to\operatorname{im}(T.g)\).
Its sides are the actual middle and final components of \(\phi\).

Source: derived here. -/
def leadingImageTransport : image S.g ⟶ image T.g :=
  image.map (Arrow.homMk φ.τ₂ φ.τ₃ φ.comm₂₃)

/-- **The leading-image map retains the original middle component.**
For the same \(C,S,T,\phi\), the image projections satisfy
\(e_{T.g}\phi_2=\operatorname{im}(\phi)e_{S.g}\).

Source: derived here. -/
@[reassoc]
theorem leadingImageTransport_factor :
    factorThruImage S.g ≫ leadingImageTransport φ = φ.τ₂ ≫ factorThruImage T.g := by
  dsimp only [leadingImageTransport]
  exact image.factor_map _

/-- **A compatible full-object square maps actual filtration steps.**
For the same \(C,S,T,\phi\), maps \(j:S.X_2\to H\), \(j':T.X_2\to H'\),
and \(w:H\to H'\) with \(j'\phi_2=wj\), the native image map gives
\(\operatorname{im}(j)\to\operatorname{im}(j')\).

Source: derived here. -/
def imageFiltrationTransport : image j ⟶ image j' :=
  image.map (Arrow.homMk φ.τ₂ w hj)

/-- **Filtration-step transport retains the full-object square.**
For the same actual \(C,S,T,\phi,j,j',w,h_j\),
the image inclusions satisfy
\(\iota_{j'}\operatorname{im}(\phi_2,w)=w\iota_j\).

Source: derived here. -/
@[reassoc]
theorem imageFiltrationTransport_ι :
    imageFiltrationTransport φ j j' w hj ≫ image.ι j' = image.ι j ≫ w := by
  dsimp only [imageFiltrationTransport]
  exact image.map_ι _

/-- **Filtration-step transport retains the original image projections.**
For the same actual data, the projections satisfy
\(\operatorname{im}(\phi_2,w)e_j=e_{j'}\phi_2\).

Source: derived here. -/
@[reassoc]
theorem imageFiltrationTransport_factor :
    factorThruImage j ≫ imageFiltrationTransport φ j j' w hj =
      φ.τ₂ ≫ factorThruImage j' := by
  dsimp only [imageFiltrationTransport]
  exact image.factor_map _

include hj in
private lemma imageFiltrationEarlierSquare :
    φ.τ₁ ≫ (T.f ≫ j') = (S.f ≫ j) ≫ w := by
  calc
    φ.τ₁ ≫ (T.f ≫ j') = (φ.τ₁ ≫ T.f) ≫ j' := (Category.assoc _ _ _).symm
    _ = (S.f ≫ φ.τ₂) ≫ j' := by rw [φ.comm₁₂]
    _ = S.f ≫ (j ≫ w) := by rw [Category.assoc, hj]
    _ = (S.f ≫ j) ≫ w := (Category.assoc _ _ _).symm

/-- **The same morphism transports the earlier actual image step.**
For the same \(C,S,T,\phi,j,j',w,h_j\), the incoming square of \(\phi\)
and the full-object square give
\(\operatorname{im}(j\circ S.f)\to\operatorname{im}(j'\circ T.f)\).

Source: derived here. -/
def imageFiltrationEarlierTransport : image (S.f ≫ j) ⟶ image (T.f ≫ j') :=
  image.map (Arrow.homMk φ.τ₁ w (imageFiltrationEarlierSquare φ j j' w hj))

/-- **Earlier-step transport retains its original full-object inclusion.**
For the same actual data, its composite with the target image inclusion
equals the original source inclusion followed by \(w\).

Source: derived here. -/
@[reassoc]
theorem imageFiltrationEarlierTransport_ι :
    imageFiltrationEarlierTransport φ j j' w hj ≫ image.ι (T.f ≫ j') =
      image.ι (S.f ≫ j) ≫ w := by
  dsimp only [imageFiltrationEarlierTransport]
  exact image.map_ι _

/-- **The two native image-step maps form an actual commutative square.**
For the same \(C,S,T,\phi,j,j',w,h_j\), image precomposition commutes
with the actual earlier/current image transports. This supplies the
input square to the native cokernel map.

Source: derived here. -/
theorem imageFiltrationTransport_step :
    image.preComp S.f j ≫ imageFiltrationTransport φ j j' w hj =
      imageFiltrationEarlierTransport φ j j' w hj ≫ image.preComp T.f j' := by
  apply (cancel_mono (image.ι j')).1
  simp only [Category.assoc, imageFiltrationTransport_ι, image.preComp_ι_assoc,
    image.preComp_ι, imageFiltrationEarlierTransport_ι]

/-- **The actual image square induces a map on associated grades.**
For abelian \(C\) and the same actual short-complex/full-object squares,
the native cokernel map defines \(G(S.f,j)\to G(T.f,j')\).
No comparison map or quotient isomorphism is an input.

Source: derived here. -/
def imageFiltrationGradeTransport :
    imageFiltrationGrade S.f j ⟶ imageFiltrationGrade T.f j' :=
  cokernel.map (image.preComp S.f j) (image.preComp T.f j')
    (imageFiltrationEarlierTransport φ j j' w hj)
    (imageFiltrationTransport φ j j' w hj)
    (imageFiltrationTransport_step φ j j' w hj)

/-- **Grade transport retains the actual current-step quotient projection.**
For the same data, the grade map commutes with the native cokernel
projections of the two image-filtration steps.

Source: derived here. -/
@[reassoc]
theorem imageFiltrationGradeTransport_π :
    cokernel.π (image.preComp S.f j) ≫ imageFiltrationGradeTransport φ j j' w hj =
      imageFiltrationTransport φ j j' w hj ≫ cokernel.π (image.preComp T.f j') := by
  dsimp only [imageFiltrationGradeTransport]
  exact cokernel.π_map _ _ _ _ _

/-- **Grade transport retains the original full-object projection.**
For the same actual \(C,S,T,\phi,j,j',w,h_j\), its composite with
\(S.X_2\to G(S.f,j)\) is \(\phi_2\) followed by the target grade projection.

Source: derived here. -/
@[reassoc]
theorem imageFiltrationGradeProjection_transport :
    imageFiltrationGradeProjection S.f j ≫ imageFiltrationGradeTransport φ j j' w hj =
      φ.τ₂ ≫ imageFiltrationGradeProjection T.f j' := by
  dsimp only [imageFiltrationGradeProjection]
  rw [Category.assoc, imageFiltrationGradeTransport_π, ← Category.assoc,
    imageFiltrationTransport_factor, Category.assoc]

/-- **The leading-image comparison is natural in actual exact-sequence squares.**
Let \(C\) be abelian, \(S,T\) exact, \(\phi:S\to T\), and
\(j'\phi_2=wj\) the actual full-object square. Writing \(\lambda_S,\lambda_T\)
for the constructed leading-image maps, the two routes satisfy
\[
G(\phi,w)\circ\lambda_S=\lambda_T\circ\operatorname{im}(\phi).
\]
The proof uses the epic original image projection and the original
commutative squares, without monicity, invertibility, or strictness of \(\phi\).

Source: derived here. -/
theorem leadingImageToFiltrationGrade_naturality (hS : S.Exact) (hT : T.Exact) :
    leadingImageToFiltrationGrade S hS j ≫ imageFiltrationGradeTransport φ j j' w hj =
      leadingImageTransport φ ≫ leadingImageToFiltrationGrade T hT j' := by
  apply (cancel_epi (factorThruImage S.g)).1
  calc
    factorThruImage S.g ≫
        (leadingImageToFiltrationGrade S hS j ≫
          imageFiltrationGradeTransport φ j j' w hj) =
        imageFiltrationGradeProjection S.f j ≫
          imageFiltrationGradeTransport φ j j' w hj := by
      rw [← Category.assoc, leadingImageToFiltrationGrade_projection]
    _ = φ.τ₂ ≫ imageFiltrationGradeProjection T.f j' :=
      imageFiltrationGradeProjection_transport φ j j' w hj
    _ = factorThruImage S.g ≫
        (leadingImageTransport φ ≫ leadingImageToFiltrationGrade T hT j') := by
      rw [← Category.assoc, leadingImageTransport_factor, Category.assoc,
        leadingImageToFiltrationGrade_projection]

/-- **Identity exact-sequence/full-object transport gives the identity grade map.**
For abelian \(C\), an actual short complex \(S\), and \(j:S.X_2\to H\),
transport along \(1_S,1_H\) is \(1_{G(S.f,j)}\).

Source: derived here. -/
theorem imageFiltrationGradeTransport_id (S : ShortComplex C) {H : C} (j : S.X₂ ⟶ H) :
    imageFiltrationGradeTransport (𝟙 S) j j (𝟙 H) (by simp) =
      𝟙 (imageFiltrationGrade S.f j) := by
  apply (cancel_epi (imageFiltrationGradeProjection S.f j)).1
  rw [imageFiltrationGradeProjection_transport, Category.comp_id]
  change (𝟙 S.X₂) ≫ imageFiltrationGradeProjection S.f j =
    imageFiltrationGradeProjection S.f j
  exact Category.id_comp _

include hj in
/-- **Compatible full-object squares compose using their actual middle maps.**
For abelian \(C\), \(\phi:S\to T\), \(\psi:T\to U\), and
\(j'\phi_2=wj\), \(j''\psi_2=w'j'\), the composite square is
\(j''(\psi\phi)_2=(w'w)j\).

Source: derived here. -/
theorem imageFiltrationTransport_comp_square
    {U : ShortComplex C} (ψ : T ⟶ U) {H'' : C} (j'' : U.X₂ ⟶ H'')
    (w' : H' ⟶ H'') (hj' : ψ.τ₂ ≫ j'' = j' ≫ w') :
    (φ ≫ ψ).τ₂ ≫ j'' = j ≫ (w ≫ w') := by
  change (φ.τ₂ ≫ ψ.τ₂) ≫ j'' = j ≫ (w ≫ w')
  calc
    (φ.τ₂ ≫ ψ.τ₂) ≫ j'' = φ.τ₂ ≫ (ψ.τ₂ ≫ j'') := Category.assoc _ _ _
    _ = φ.τ₂ ≫ (j' ≫ w') := by rw [hj']
    _ = (φ.τ₂ ≫ j') ≫ w' := (Category.assoc _ _ _).symm
    _ = (j ≫ w) ≫ w' := by rw [hj]
    _ = j ≫ (w ≫ w') := Category.assoc _ _ _

/-- **Associated-grade transport preserves actual composition.**
For the same abelian \(C\) and two compatible exact-sequence/full-object
squares, the map of the composite equals the composite of the two grade maps.
Both sides are characterized by their original epic grade projections.

Source: derived here. -/
theorem imageFiltrationGradeTransport_comp
    {U : ShortComplex C} (ψ : T ⟶ U) {H'' : C} (j'' : U.X₂ ⟶ H'')
    (w' : H' ⟶ H'') (hj' : ψ.τ₂ ≫ j'' = j' ≫ w') :
    imageFiltrationGradeTransport (φ ≫ ψ) j j'' (w ≫ w')
        (imageFiltrationTransport_comp_square φ j j' w hj ψ j'' w' hj') =
      imageFiltrationGradeTransport φ j j' w hj ≫
        imageFiltrationGradeTransport ψ j' j'' w' hj' := by
  apply (cancel_epi (imageFiltrationGradeProjection S.f j)).1
  calc
    imageFiltrationGradeProjection S.f j ≫
        imageFiltrationGradeTransport (φ ≫ ψ) j j'' (w ≫ w')
          (imageFiltrationTransport_comp_square φ j j' w hj ψ j'' w' hj') =
        (φ ≫ ψ).τ₂ ≫ imageFiltrationGradeProjection U.f j'' :=
      imageFiltrationGradeProjection_transport _ _ _ _ _
    _ = φ.τ₂ ≫ (ψ.τ₂ ≫ imageFiltrationGradeProjection U.f j'') :=
      Category.assoc _ _ _
    _ = φ.τ₂ ≫ (imageFiltrationGradeProjection T.f j' ≫
        imageFiltrationGradeTransport ψ j' j'' w' hj') := by
      rw [imageFiltrationGradeProjection_transport]
    _ = (φ.τ₂ ≫ imageFiltrationGradeProjection T.f j') ≫
        imageFiltrationGradeTransport ψ j' j'' w' hj' := (Category.assoc _ _ _).symm
    _ = (imageFiltrationGradeProjection S.f j ≫
        imageFiltrationGradeTransport φ j j' w hj) ≫
        imageFiltrationGradeTransport ψ j' j'' w' hj' := by
      rw [imageFiltrationGradeProjection_transport]
    _ = imageFiltrationGradeProjection S.f j ≫
        (imageFiltrationGradeTransport φ j j' w hj ≫
          imageFiltrationGradeTransport ψ j' j'' w' hj') := Category.assoc _ _ _

end CategoryTheory
