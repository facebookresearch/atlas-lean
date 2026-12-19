/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CupProductNaturality

/-!
# Actual higher cup coefficients retain zero and kernel transport

Reuse the existing group-cohomology cup product and its actual coefficient
naturality. If an original coefficient class is killed by its native map, the
original cup class is killed by the tensor coefficient map in the sum degree.
An injective output map can then detect a zero original cup. No cup factory or
flatness/exactness conclusion is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace MathlibExt.OriginalHigherCupCoefficients

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

variable {k G : Type u} [CommRing k] [Group G]

/-- **Actual higher cup transport retains the original two coefficient classes.**
Fix \(k,G\), representations \(A,B,A',B'\), actual coefficient maps
\(f:A\to A'\), \(g:B\to B'\), degrees \(p,q\), and original classes
\(x\in H^p(G,A)\), \(y\in H^q(G,B)\). The existing native coefficient map satisfies
\[H^{p+q}(f\otimes g)(x\smile y)=H^p(f)(x)\smile H^q(g)(y).\]
Both cups are the original published cup product and every map is the actual
native group-cohomology coefficient map.

Source: derived here.
-/
theorem originalHigherCup_coefficient_transport
    {A B A' B' : Rep k G} (f : A ⟶ A') (g : B ⟶ B') (p q : ℕ)
    (x : groupCohomology A p) (y : groupCohomology B q) :
    groupCohomology.map (MonoidHom.id G) (f ⊗ₘ g) (p + q)
        (groupCohomology.cup G k A B p q (x ⊗ₜ[k] y)) =
      groupCohomology.cup G k A' B' p q
        (groupCohomology.map (MonoidHom.id G) f p x ⊗ₜ[k]
          groupCohomology.map (MonoidHom.id G) g q y) := by
  have h := congrArg (fun a => a (x ⊗ₜ[k] y))
    (groupCohomology.cup_naturality f g p q)
  simpa only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] using h

/-- **An original left coefficient kernel kills the actual transported higher cup.**
With \(k,G,A,B,A',B',f,g,p,q,x,y\) above, suppose the actual original class
satisfies \(H^p(f)(x)=0\). Then
\[H^{p+q}(f\otimes g)(x\smile y)=0.\]
The conclusion is earned from the original coefficient kernel and cup naturality;
no tensor exactness or desired cup vanishing is assumed.

Source: derived here.
-/
theorem originalHigherCup_zero_of_left_coefficient_kernel
    {A B A' B' : Rep k G} (f : A ⟶ A') (g : B ⟶ B') (p q : ℕ)
    (x : groupCohomology A p) (y : groupCohomology B q)
    (hx : groupCohomology.map (MonoidHom.id G) f p x = 0) :
    groupCohomology.map (MonoidHom.id G) (f ⊗ₘ g) (p + q)
      (groupCohomology.cup G k A B p q (x ⊗ₜ[k] y)) = 0 := by
  rw [originalHigherCup_coefficient_transport f g p q x y, hx, TensorProduct.zero_tmul]
  exact map_zero _

/-- **An original right coefficient kernel kills the actual transported higher cup.**
For the same original data, if \(H^q(g)(y)=0\), then
\[H^{p+q}(f\otimes g)(x\smile y)=0.\]
This is the actual right coefficient kernel condition, with the original ordered
tensor factors retained.

Source: derived here.
-/
theorem originalHigherCup_zero_of_right_coefficient_kernel
    {A B A' B' : Rep k G} (f : A ⟶ A') (g : B ⟶ B') (p q : ℕ)
    (x : groupCohomology A p) (y : groupCohomology B q)
    (hy : groupCohomology.map (MonoidHom.id G) g q y = 0) :
    groupCohomology.map (MonoidHom.id G) (f ⊗ₘ g) (p + q)
      (groupCohomology.cup G k A B p q (x ⊗ₜ[k] y)) = 0 := by
  rw [originalHigherCup_coefficient_transport f g p q x y, hy, TensorProduct.tmul_zero]
  exact map_zero _

/-- **An actual injective output coefficient detects a zero original higher cup.**
Fix the same original classes and maps, with the actual output coefficient map
\(H^{p+q}(f\otimes g)\) injective. If either original coefficient class is killed,
then the original cup itself is zero:
\[H^p(f)(x)=0\ \lor\ H^q(g)(y)=0\quad\Longrightarrow\quad x\smile y=0.\]
Injectivity is required only of the actual output map; it is not inferred from
flatness or original coefficient monicity.

Source: derived here.
-/
theorem originalHigherCup_zero_detected_by_injective_output
    {A B A' B' : Rep k G} (f : A ⟶ A') (g : B ⟶ B') (p q : ℕ)
    (x : groupCohomology A p) (y : groupCohomology B q)
    (hinj : Function.Injective
      (groupCohomology.map (MonoidHom.id G) (f ⊗ₘ g) (p + q)))
    (hxy : groupCohomology.map (MonoidHom.id G) f p x = 0 ∨
      groupCohomology.map (MonoidHom.id G) g q y = 0) :
    groupCohomology.cup G k A B p q (x ⊗ₜ[k] y) = 0 := by
  apply hinj
  rcases hxy with hx | hy
  · simpa only [map_zero] using
      originalHigherCup_zero_of_left_coefficient_kernel f g p q x y hx
  · simpa only [map_zero] using
      originalHigherCup_zero_of_right_coefficient_kernel f g p q x y hy

end MathlibExt.OriginalHigherCupCoefficients
