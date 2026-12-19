/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.NormFactorizationSnakeInput

/-!
# The signed actual cokernel chart of a composition block

The cokernel of \(B_{f,g}(x,y)=(-fx+y,gy)\) is the cokernel of \(f;g\).
The native forward map sends \((y,z)\) to \(gy-z\), and the inverse sends
\(z\) to the class of \((0,-z)\). This sign keeps the left cokernel map
equal to the original factor \(g\) in the composition six-term sequence.
Both inverse identities follow from actual block relations.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y Z : C}

private theorem blockCokernel_first (f : X ⟶ Y) (g : Y ⟶ Z) :
    biprod.inl ≫ cokernel.π (normFactorizationBlock f g) =
      -(g ≫ biprod.inr ≫ cokernel.π (normFactorizationBlock f g)) := by
  have h := congrArg (fun a => biprod.inr ≫ a)
    (cokernel.condition (normFactorizationBlock f g))
  have hn : biprod.inl ≫ cokernel.π (normFactorizationBlock f g) +
      (g ≫ biprod.inr ≫ cokernel.π (normFactorizationBlock f g)) = 0 := by
    simpa only [normFactorizationBlock, Category.assoc, biprod.inr_desc_assoc,
      biprod.lift_eq, Preadditive.add_comp, Category.id_comp, comp_zero] using h
  have hs := congrArg
    (fun a => a - (g ≫ biprod.inr ≫ cokernel.π (normFactorizationBlock f g))) hn
  simpa only [add_sub_cancel_right, zero_sub] using hs

/-- **The actual signed block-cokernel descent.**
Let \(C\) be abelian, \(f:X\to Y\), \(g:Y\to Z\), and
\(B_{f,g}=\begin{pmatrix}-f&1_Y\\0&g\end{pmatrix}\).
The native descent \(q_{f,g}:\operatorname{coker}B_{f,g}\to
\operatorname{coker}(f;g)\) has representative formula
\([y,z]\mapsto[g y-z]\). The original block relations prove its existence.

Source: derived here.
-/
def normFactorizationCokernelDesc (f : X ⟶ Y) (g : Y ⟶ Z) :
    cokernel (normFactorizationBlock f g) ⟶ cokernel (f ≫ g) :=
  cokernel.desc (normFactorizationBlock f g)
    (biprod.desc (g ≫ cokernel.π (f ≫ g)) (-cokernel.π (f ≫ g))) (by
      apply biprod.hom_ext'
      · simpa only [normFactorizationBlock, Category.assoc, biprod.inl_desc_assoc,
          biprod.lift_desc, Preadditive.neg_comp, zero_comp, add_zero,
          comp_zero, neg_zero] using congrArg Neg.neg (cokernel.condition (f ≫ g))
      · simp only [normFactorizationBlock, Category.assoc, biprod.inr_desc_assoc,
          biprod.lift_desc, Category.id_comp, Preadditive.comp_neg, add_neg_cancel,
          comp_zero])

/-- **The signed descent retains the original quotient representative.**
For abelian \(C\), arbitrary \(f:X\to Y\), \(g:Y\to Z\), and
\(q_{f,g}:\operatorname{coker}B_{f,g}\to\operatorname{coker}(f;g)\),
\(\pi_B;q_{f,g}=[g;\pi_{f;g},-\pi_{f;g}]\).

Source: derived here.
-/
@[reassoc]
theorem normFactorizationCokernelDesc_projection (f : X ⟶ Y) (g : Y ⟶ Z) :
    cokernel.π (normFactorizationBlock f g) ≫ normFactorizationCokernelDesc f g =
      biprod.desc (g ≫ cokernel.π (f ≫ g)) (-cokernel.π (f ≫ g)) := by
  simp only [normFactorizationCokernelDesc, cokernel.π_desc]

/-- **The actual backward composite-cokernel coordinate.**
Let \(C\) be abelian and \(f:X\to Y\), \(g:Y\to Z\) arbitrary.
The native descent \(j_{f,g}:\operatorname{coker}(f;g)\to
\operatorname{coker}B_{f,g}\) sends \([z]\) to \([0,-z]\).
The explicit block preimage of \(f;g;\iota_Z\) proves that this map
annihilates the actual composite, without assuming either factor epic.

Source: derived here.
-/
def normFactorizationCokernelLift (f : X ⟶ Y) (g : Y ⟶ Z) :
    cokernel (f ≫ g) ⟶ cokernel (normFactorizationBlock f g) :=
  cokernel.desc (f ≫ g) (-(biprod.inr ≫ cokernel.π (normFactorizationBlock f g))) (by
    have h : (f ≫ g) ≫ biprod.inr ≫ cokernel.π (normFactorizationBlock f g) = 0 := by
      calc
        (f ≫ g) ≫ biprod.inr ≫ cokernel.π (normFactorizationBlock f g) =
            ((f ≫ g) ≫ biprod.inr) ≫ cokernel.π (normFactorizationBlock f g) := by
              simp only [Category.assoc]
        _ = ((biprod.inl + f ≫ biprod.inr) ≫ normFactorizationBlock f g) ≫
            cokernel.π (normFactorizationBlock f g) := by
              rw [normFactorizationBlock_factor]
        _ = 0 := by rw [Category.assoc, cokernel.condition, comp_zero]
    simpa only [Preadditive.comp_neg, Category.assoc, neg_zero] using congrArg Neg.neg h)

/-- **The backward signed coordinate retains the original target injection.**
For abelian \(C\), arbitrary \(f:X\to Y\), \(g:Y\to Z\), and
\(j_{f,g}:\operatorname{coker}(f;g)\to\operatorname{coker}B_{f,g}\),
\(\pi_{f;g};j_{f,g}=-\iota_Z;\pi_B\).

Source: derived here.
-/
@[reassoc]
theorem normFactorizationCokernelLift_projection (f : X ⟶ Y) (g : Y ⟶ Z) :
    cokernel.π (f ≫ g) ≫ normFactorizationCokernelLift f g =
      -(biprod.inr ≫ cokernel.π (normFactorizationBlock f g)) := by
  simp only [normFactorizationCokernelLift, cokernel.π_desc]

/-- **The signed block cokernel is the actual cokernel of the composite.**
Let \(C\) be abelian and \(f:X\to Y\), \(g:Y\to Z\) arbitrary.
The constructed native isomorphism
\(Q_{f,g}:\operatorname{coker}B_{f,g}\cong\operatorname{coker}(f;g)\)
has forward representative \([y,z]\mapsto[gy-z]\) and inverse
\([z]\mapsto[0,-z]\). Actual block relations prove both inverse identities.

Source: derived here.
-/
def normFactorizationBlockCokernelIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    cokernel (normFactorizationBlock f g) ≅ cokernel (f ≫ g) where
  hom := normFactorizationCokernelDesc f g
  inv := normFactorizationCokernelLift f g
  hom_inv_id := by
    apply (cancel_epi (cokernel.π (normFactorizationBlock f g))).1
    apply biprod.hom_ext'
    · simpa only [Category.assoc, normFactorizationCokernelDesc_projection_assoc,
        biprod.inl_desc_assoc, normFactorizationCokernelLift_projection,
        Preadditive.comp_neg, Category.comp_id] using (blockCokernel_first f g).symm
    · simp only [Category.assoc, normFactorizationCokernelDesc_projection_assoc,
        biprod.inr_desc_assoc, normFactorizationCokernelLift_projection,
        Preadditive.neg_comp, neg_neg, Category.comp_id]
  inv_hom_id := by
    apply (cancel_epi (cokernel.π (f ≫ g))).1
    simp only [Category.assoc, normFactorizationCokernelLift_projection_assoc,
      Preadditive.neg_comp, normFactorizationCokernelDesc_projection,
      biprod.inr_desc, neg_neg, Category.comp_id]

/-- **The actual signed chart retains the original quotient representative.**
For abelian \(C\), arbitrary \(f:X\to Y\), \(g:Y\to Z\), and
\(Q_{f,g}:\operatorname{coker}B_{f,g}\cong\operatorname{coker}(f;g)\),
\(\pi_B;Q_{f,g}.\mathrm{hom}=[g;\pi_{f;g},-\pi_{f;g}]\).

Source: derived here.
-/
@[reassoc]
theorem normFactorizationBlockCokernelIso_hom_projection (f : X ⟶ Y) (g : Y ⟶ Z) :
    cokernel.π (normFactorizationBlock f g) ≫ (normFactorizationBlockCokernelIso f g).hom =
      biprod.desc (g ≫ cokernel.π (f ≫ g)) (-cokernel.π (f ≫ g)) :=
  normFactorizationCokernelDesc_projection f g

/-- **The actual signed chart inverse retains its negative target injection.**
For abelian \(C\), arbitrary \(f:X\to Y\), \(g:Y\to Z\), and
\(Q_{f,g}:\operatorname{coker}B_{f,g}\cong\operatorname{coker}(f;g)\),
\(\pi_{f;g};Q_{f,g}^{-1}=-\iota_Z;\pi_B\).

Source: derived here.
-/
@[reassoc]
theorem normFactorizationBlockCokernelIso_inv_projection (f : X ⟶ Y) (g : Y ⟶ Z) :
    cokernel.π (f ≫ g) ≫ (normFactorizationBlockCokernelIso f g).inv =
      -(biprod.inr ≫ cokernel.π (normFactorizationBlock f g)) :=
  normFactorizationCokernelLift_projection f g

end CategoryTheory.Abelian
