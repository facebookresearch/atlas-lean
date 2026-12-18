/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeRoosCofinalProductReturns

/-!
# Actual finite native cochain homotopy equivalence for an original cofinal subsequence

Both actual product return maps equal the native identity perturbations
with their signed finite interval homotopies. Native cochain extensionality
and homotopy constructors give an actual homotopy equivalence, then a
quasi-isomorphism on native homology. No product-exactness premise is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite
open CategoryTheory.Limits.SequentialSubsequence

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasCountableProducts C]

/-- **An actual native original product perturbation has its degree-zero readout.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C$ has the preceding structure, $f:A\to B$ is an actual inverse-sequence map
and $H:P(A)\to P(B)$. Then $R_{\mathcal R(f,H)}=P(f)+D_A;H$.

Source: derived here.
-/
theorem originalRoosReadZero_perturbed {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    originalRoosReadZero (originalRoosPerturbedMap f H) =
      sequentialProductMap f + sequentialDifference A ≫ H := by
  simp only [originalRoosReadZero, originalRoosPerturbedMap_zero, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id]

/-- **An actual native original product perturbation has its degree-one readout.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,f,H$ have the preceding data. Then $Q_{\mathcal R(f,H)}=P(f)+H;D_B$.

Source: derived here.
-/
theorem originalRoosReadOne_perturbed {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    originalRoosReadOne (originalRoosPerturbedMap f H) =
      sequentialProductMap f + H ≫ sequentialDifference B := by
  simp only [originalRoosReadOne, originalRoosPerturbedMap_one, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id]

/-- **The actual original source cofinal return is the native positive identity perturbation.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C$ has the preceding structure, $A$ is an inverse sequence, $s$ is monotone
and cofinal, $t$ is its least-above schedule and $H_A$ the actual finite source homotopy.
Then $\rho_s;\beta_{s,t}=\mathcal R(1_A,H_A)$ as actual native cochain maps.

Source: derived here.
-/
theorem nativeCofinalSourceReturn_eq_perturbed (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    nativeRoosRestriction s hs A ≫
        nativeRoosBack s (leastCofinalIndex s hc) hs (leastCofinalIndex_monotone s hc)
          (leastCofinalIndex_spec s hc) A =
      originalRoosPerturbedMap (𝟙 A) (nativeCofinalSourceReturnHomotopy s hs hc A) := by
  apply originalRoosRead_faithful
  · simp only [originalRoosReadZero_comp, nativeRoosRestriction_read_zero,
      nativeRoosBack_read_zero, originalRoosReadZero_perturbed, sequentialProductMap_id]
    have h := nativeCofinalSourceReturn_left s hs hc A
    rw [h]
    abel
  · simp only [originalRoosReadOne_comp, nativeRoosRestriction_read_one,
      nativeRoosBack_read_one, originalRoosReadOne_perturbed, sequentialProductMap_id]
    have h := nativeCofinalSourceReturn_right s hs hc A
    rw [h]
    abel

/-- **The actual original selected return is the native negative identity perturbation.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,s,t$ have the preceding data, $B=s^*A$ and $H_B$ is the actual finite selected
homotopy. Then $\beta_{s,t};\rho_s=\mathcal R(1_B,H_B)$ as actual native cochain maps.

Source: derived here.
-/
theorem nativeCofinalSelectedReturn_eq_perturbed (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    nativeRoosBack s (leastCofinalIndex s hc) hs (leastCofinalIndex_monotone s hc)
        (leastCofinalIndex_spec s hc) A ≫ nativeRoosRestriction s hs A =
      originalRoosPerturbedMap (𝟙 (hs.functor.op ⋙ A))
        (nativeCofinalSelectedReturnHomotopy s hs hc A) := by
  apply originalRoosRead_faithful
  · simp only [originalRoosReadZero_comp, nativeRoosBack_read_zero,
      nativeRoosRestriction_read_zero, originalRoosReadZero_perturbed, sequentialProductMap_id]
    have h := nativeCofinalSelectedReturn_left s hs hc A
    rw [h]
    abel
  · simp only [originalRoosReadOne_comp, nativeRoosBack_read_one,
      nativeRoosRestriction_read_one, originalRoosReadOne_perturbed, sequentialProductMap_id]
    have h := nativeCofinalSelectedReturn_right s hs hc A
    rw [h]
    abel

/-- **Actual positive finite native cochain homotopy for the original source return.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,s,t,H_A$ have the preceding data. The original return map
$\rho_s;\beta_{s,t}$ is homotopic to $1_{\mathcal R(A)}$ by the actual finite product datum.

Source: derived here.
-/
def nativeCofinalSourceReturnHomotopyData (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    Homotopy (nativeRoosRestriction s hs A ≫
      nativeRoosBack s (leastCofinalIndex s hc) hs (leastCofinalIndex_monotone s hc)
        (leastCofinalIndex_spec s hc) A) (𝟙 (originalRoosComplex A)) :=
  (Homotopy.ofEq (nativeCofinalSourceReturn_eq_perturbed s hs hc A)).trans
    (originalRoosIdentityHomotopy (nativeCofinalSourceReturnHomotopy s hs hc A))

/-- **Actual negative finite native cochain homotopy for the original selected return.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,s,t,B,H_B$ have the preceding data. The original return map
$\beta_{s,t};\rho_s$ is homotopic to $1_{\mathcal R(B)}$ by the actual finite selected datum.

Source: derived here.
-/
def nativeCofinalSelectedReturnHomotopyData (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    Homotopy (nativeRoosBack s (leastCofinalIndex s hc) hs (leastCofinalIndex_monotone s hc)
        (leastCofinalIndex_spec s hc) A ≫ nativeRoosRestriction s hs A)
      (𝟙 (originalRoosComplex (hs.functor.op ⋙ A))) :=
  (Homotopy.ofEq (nativeCofinalSelectedReturn_eq_perturbed s hs hc A)).trans
    (originalRoosIdentityHomotopy (nativeCofinalSelectedReturnHomotopy s hs hc A))

/-- **Actual native homotopy equivalence for the original cofinal Roos comparison.**
Here $C$ is preadditive with a zero object and countable products, $s$ is monotone
and cofinal and $A$ is an inverse sequence. The actual equivalence
$\mathcal R(A)\simeq\mathcal R(s^*A)$ has forward map $\rho_s$ and least-above back-map
$\beta_{s,t}$, with both finite native return homotopies constructed above.

Source: derived here.
-/
def nativeRoosCofinalHomotopyEquiv (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    HomotopyEquiv (originalRoosComplex A) (originalRoosComplex (hs.functor.op ⋙ A)) where
  hom := nativeRoosRestriction s hs A
  inv := nativeRoosBack s (leastCofinalIndex s hc) hs (leastCofinalIndex_monotone s hc)
    (leastCofinalIndex_spec s hc) A
  homotopyHomInvId := nativeCofinalSourceReturnHomotopyData s hs hc A
  homotopyInvHomId := nativeCofinalSelectedReturnHomotopyData s hs hc A

/-- **The actual original cofinal native cochain comparison is a quasi-isomorphism.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C$ has the preceding structure and native homology, $s$ is monotone and cofinal,
and $A$ is an inverse sequence. The actual map $\rho_s$ is a native quasi-isomorphism
because its explicit finite cochain homotopy equivalence was constructed, without exact products.

Source: derived here.
-/
theorem nativeRoosCofinal_quasiIso [CategoryWithHomology C]
    (s : ℕ → ℕ) (hs : Monotone s) (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    HomologicalComplex.QuasiIso (nativeRoosRestriction s hs A) := by
  let e := nativeRoosCofinalHomotopyEquiv s hs hc A
  change HomologicalComplex.QuasiIso e.hom
  infer_instance

/-- **The actual least-above native cochain back-map is a quasi-isomorphism.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,s,t$ have the preceding data and $C$ has native homology. The actual
back-map $\beta_{s,t}$ is the inverse field of the constructed native homotopy equivalence.

Source: derived here.
-/
theorem nativeRoosLeastBack_quasiIso [CategoryWithHomology C]
    (s : ℕ → ℕ) (hs : Monotone s) (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    HomologicalComplex.QuasiIso
      (nativeRoosBack s (leastCofinalIndex s hc) hs (leastCofinalIndex_monotone s hc)
        (leastCofinalIndex_spec s hc) A) := by
  let e := nativeRoosCofinalHomotopyEquiv s hs hc A
  change HomologicalComplex.QuasiIso e.inv
  infer_instance

/-- **The actual cofinal equivalence is preserved by every additive functor on complexes.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,s,t$ have the preceding data, $D$ is preadditive and $F:C\to D$ is additive.
The native mapped homotopy equivalence retains the actual mapped forward and back maps.
No preservation of products or homology is assumed of $F$.

Source: derived here.
-/
def nativeRoosCofinalMappedHomotopyEquiv {D : Type*} [Category* D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    HomotopyEquiv ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (originalRoosComplex A))
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (originalRoosComplex (hs.functor.op ⋙ A))) :=
  F.mapHomotopyEquiv (nativeRoosCofinalHomotopyEquiv s hs hc A)

end CategoryTheory.Limits
