/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMappedDifferenceCokernelComparison

/-!
# Actual mapped-difference cokernel invariance under original product homotopy

An original product homotopy changes a coefficient pair by
$R=P(f)+D_AH$, $Q=P(f)+HD_B$. The square is earned from the
original difference naturality, and its mapped native cokernel map agrees
with the unperturbed map. Additive coefficient functors therefore retain
the actual quotient map even when the displayed product components vary.
No infinite-support or exact-product assumption is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasCountableProducts D]
  (F : C ⥤ D) [F.Additive]

/-- **The original perturbed product pair earns its difference square.**
Fix preadditive $C,D$ with countable products and independent universes, additive $F:C\to D$,
and the named inverse sequences $A,B$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and
$AF=F\circ A$.
Write $\pi_f$ for the native cokernel projection, $\Phi_{F,A}:F(P_A)\to P_{AF}$ and
$\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$.
Only the stated individual or pointwise cokernel existence assumptions are used.
Here $f:A\to B$ is an actual coefficient and $H:P_A\to P_B$ is a product homotopy;
$R=P(f)+D_AH$ and $Q=P(f)+HD_B$ give the actual perturbed square.

Fix inverse sequences $A,B:\mathbb N^{op}\to C$ in a preadditive category with
countable products, an actual $f:A\to B$ and $H:P_A\to P_B$.
Put $R=P(f)+D_AH$ and $Q=P(f)+HD_B$, where $D=1-\mathrm{shift}$.
Then $D_AQ=RD_B$ by the actual coefficient equation and bilinearity.

Source: derived here.
-/
theorem originalProductPerturbation_difference {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    sequentialDifference A ≫
        (sequentialProductMap f + H ≫ sequentialDifference B) =
      (sequentialProductMap f + sequentialDifference A ≫ H) ≫ sequentialDifference B := by
  rw [Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
    (sequentialDifference_naturality f).symm]

/-- **Actual mapped cokernel map of an original product-homotopy perturbation.**
Fix preadditive $C,D$ with countable products and independent universes, additive $F:C\to D$,
and the named inverse sequences $A,B$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and
$AF=F\circ A$.
Write $\pi_f$ for the native cokernel projection, $\Phi_{F,A}:F(P_A)\to P_{AF}$ and
$\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$.
Only the stated individual or pointwise cokernel existence assumptions are used.
Here $f:A\to B$ is an actual coefficient and $H:P_A\to P_B$ is a product homotopy;
$R=P(f)+D_AH$ and $Q=P(f)+HD_B$ give the actual perturbed square.

Fix preadditive $C,D$ with countable products and additive $F:C\to D$.
For $f:A\to B$ and $H:P_A\to P_B$, use the actual pair
$R=P(f)+D_AH$, $Q=P(f)+HD_B$. Assume only the two mapped difference cokernels exist.
The earned square defines the native map
$\lambda_{F,f,H}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(F(D_B))$.

Source: derived here.
-/
def mappedDifferencePerturbedCokernelMap {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    (H : sequentialProduct A ⟶ sequentialProduct B)
    [HasCokernel (F.map (sequentialDifference A))]
    [HasCokernel (F.map (sequentialDifference B))] :
    cokernel (F.map (sequentialDifference A)) ⟶ cokernel (F.map (sequentialDifference B)) :=
  cokernel.map (F.map (sequentialDifference A)) (F.map (sequentialDifference B))
    (F.map (sequentialProductMap f + sequentialDifference A ≫ H))
    (F.map (sequentialProductMap f + H ≫ sequentialDifference B))
    (by simpa only [← F.map_comp] using F.congr_map (originalProductPerturbation_difference f H))

/-- **The actual mapped difference-cokernel map is unchanged by the original finite homotopy.**
Fix preadditive $C,D$ with countable products and independent universes, additive $F:C\to D$,
and the named inverse sequences $A,B$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and
$AF=F\circ A$.
Write $\pi_f$ for the native cokernel projection, $\Phi_{F,A}:F(P_A)\to P_{AF}$ and
$\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$.
Only the stated individual or pointwise cokernel existence assumptions are used.
Here $f:A\to B$ is an actual coefficient and $H:P_A\to P_B$ is a product homotopy;
$R=P(f)+D_AH$ and $Q=P(f)+HD_B$ give the actual perturbed square.

Fix $C,D,F,A,B,f,H,R,Q$ and the two mapped cokernels as above.
The actual native map $\lambda_{F,f,H}$ equals the map with both product components
$F(P(f))$. The additional $F(H)F(D_B)$ term is killed by the actual target quotient,
not by an assumed exactness or preservation property of $F$.

Source: derived here.
-/
theorem mappedDifferencePerturbedCokernelMap_eq {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    (H : sequentialProduct A ⟶ sequentialProduct B)
    [HasCokernel (F.map (sequentialDifference A))]
    [HasCokernel (F.map (sequentialDifference B))] :
    mappedDifferencePerturbedCokernelMap F f H =
      cokernel.map (F.map (sequentialDifference A)) (F.map (sequentialDifference B))
        (F.map (sequentialProductMap f)) (F.map (sequentialProductMap f))
        (by simpa only [← F.map_comp] using
          F.congr_map (sequentialDifference_naturality f).symm) := by
  apply (cancel_epi (cokernel.π (F.map (sequentialDifference A)))).1
  simp only [mappedDifferencePerturbedCokernelMap, cokernel.map, cokernel.π_desc,
    F.map_add, F.map_comp, Preadditive.add_comp, Category.assoc,
    cokernel.condition, comp_zero, add_zero]

/-- **Every original finite product homotopy retains the actual mapped comparison square.**
Fix preadditive $C,D$ with countable products and independent universes, additive $F:C\to D$,
and the named inverse sequences $A,B$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and
$AF=F\circ A$.
Write $\pi_f$ for the native cokernel projection, $\Phi_{F,A}:F(P_A)\to P_{AF}$ and
$\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$.
Only the stated individual or pointwise cokernel existence assumptions are used.
Here $f:A\to B$ is an actual coefficient and $H:P_A\to P_B$ is a product homotopy;
$R=P(f)+D_AH$ and $Q=P(f)+HD_B$ give the actual perturbed square.

Fix $C,D,F,A,B,f,H$ as above and assume also the mapped-tower differences have cokernels.
For $\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$
the actual comparison, $\lambda_{F,f,H};\chi_{F,B}$ equals $\chi_{F,A}$ followed by
the original raw cokernel map of $Ff$. Neither product component of the perturbation
is assumed injective or surjective.

Source: derived here.
-/
theorem mappedDifferencePerturbedCokernel_exchange {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    (H : sequentialProduct A ⟶ sequentialProduct B)
    [HasCokernel (F.map (sequentialDifference A))]
    [HasCokernel (F.map (sequentialDifference B))]
    [HasCokernel (sequentialDifference (A ⋙ F))]
    [HasCokernel (sequentialDifference (B ⋙ F))] :
    mappedDifferencePerturbedCokernelMap F f H ≫ mappedDifferenceCokernelComparison F B =
      mappedDifferenceCokernelComparison F A ≫
        cokernel.map (sequentialDifference (A ⋙ F)) (sequentialDifference (B ⋙ F))
          (sequentialProductMap (Functor.whiskerRight f F))
          (sequentialProductMap (Functor.whiskerRight f F))
          (sequentialDifference_naturality (Functor.whiskerRight f F)).symm := by
  rw [mappedDifferencePerturbedCokernelMap_eq]
  exact mappedDifferenceCokernelComparison_naturality F f

end CategoryTheory.Limits
