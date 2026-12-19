/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.OriginalHigherCupCoefficientRoutes

/-!
# Original group restriction retains actual higher cup coefficient kernels

Use the existing native restriction tensor isomorphism and published cup
naturality under an original group map. The coefficient tensor map is the
actual inverse restriction chart followed by the two original coefficient maps.
Its higher cohomology map kills original cup classes killed on either input side.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace MathlibExt.OriginalHigherCupCoefficients

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

variable {k G H : Type u} [CommRing k] [Group G] [Group H]

/-- **Original group pullback and coefficient transport retain the actual higher cup.**
Fix original groups \(G,H\), a group map \(s:G\to H\), representations
\(A,B\) of \(H\), representations \(A',B'\) of \(G\), and actual coefficient
maps \(f:\operatorname{Res}_sA\to A'\), \(g:\operatorname{Res}_sB\to B'\).
For original \(x\in H^p(H,A)\), \(y\in H^q(H,B)\), the actual output map is
\[H^{p+q}(s,r^{-1}(f\otimes g))(x\smile y)
  =H^p(s,f)(x)\smile H^q(s,g)(y),\]
where \(r\) is the existing native restriction tensor isomorphism.

Source: derived here.
-/
theorem originalHigherCup_group_coefficient_transport
    {A B : Rep k H} {A' B' : Rep k G} (s : G →* H)
    (f : Rep.res s A ⟶ A') (g : Rep.res s B ⟶ B') (p q : ℕ)
    (x : groupCohomology A p) (y : groupCohomology B q) :
    groupCohomology.map s ((Rep.resTensorIso s A B).inv ≫ (f ⊗ₘ g)) (p + q)
        (groupCohomology.cup H k A B p q (x ⊗ₜ[k] y)) =
      groupCohomology.cup G k A' B' p q
        (groupCohomology.map s f p x ⊗ₜ[k] groupCohomology.map s g q y) := by
  have h := congrArg (fun a => a (x ⊗ₜ[k] y))
    (groupCohomology.cup_naturality_of_hom s f g p q)
  simpa only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] using h

/-- **An original left group-coefficient kernel kills the actual transported cup.**
With the same original \(G,H,k,s,A,B,A',B',f,g,p,q,x,y\), suppose
\(H^p(s,f)(x)=0\). Then
\[H^{p+q}(s,r^{-1}(f\otimes g))(x\smile y)=0.\]
The original group map and ordered coefficient tensor are retained; no
restriction faithfulness, tensor exactness or desired cup result is assumed.

Source: derived here.
-/
theorem originalHigherCup_group_zero_of_left_kernel
    {A B : Rep k H} {A' B' : Rep k G} (s : G →* H)
    (f : Rep.res s A ⟶ A') (g : Rep.res s B ⟶ B') (p q : ℕ)
    (x : groupCohomology A p) (y : groupCohomology B q)
    (hx : groupCohomology.map s f p x = 0) :
    groupCohomology.map s ((Rep.resTensorIso s A B).inv ≫ (f ⊗ₘ g)) (p + q)
      (groupCohomology.cup H k A B p q (x ⊗ₜ[k] y)) = 0 := by
  rw [originalHigherCup_group_coefficient_transport s f g p q x y, hx,
    TensorProduct.zero_tmul]
  exact map_zero _

/-- **An original right group-coefficient kernel kills the actual transported cup.**
For the same original data, if \(H^q(s,g)(y)=0\), then
\[H^{p+q}(s,r^{-1}(f\otimes g))(x\smile y)=0.\]
This is the actual right coefficient kernel under the original group pullback.

Source: derived here.
-/
theorem originalHigherCup_group_zero_of_right_kernel
    {A B : Rep k H} {A' B' : Rep k G} (s : G →* H)
    (f : Rep.res s A ⟶ A') (g : Rep.res s B ⟶ B') (p q : ℕ)
    (x : groupCohomology A p) (y : groupCohomology B q)
    (hy : groupCohomology.map s g q y = 0) :
    groupCohomology.map s ((Rep.resTensorIso s A B).inv ≫ (f ⊗ₘ g)) (p + q)
      (groupCohomology.cup H k A B p q (x ⊗ₜ[k] y)) = 0 := by
  rw [originalHigherCup_group_coefficient_transport s f g p q x y, hy,
    TensorProduct.tmul_zero]
  exact map_zero _

end MathlibExt.OriginalHigherCupCoefficients
