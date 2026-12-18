/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.CofinalIntegerProductTailCoefficientRectangles

/-!
# Actual cofinal cutoff limit comparisons

The existing cofinal finite Roos inverse gives zero kernels and hence zero
actual cutoff limits. It therefore proves that the native limit restriction
and refinement maps are isomorphisms. The comparisons use those original
maps and chosen limit objects, with their original projection characteristics.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits.SequentialSubsequence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
    [HasKernels C]

/-- **Zero actual chosen limit of a cofinal cutoff tower.**
For $A:\mathbb Z\to C$, monotone cofinal $c$ and the existing
$\operatorname{HasLimit}(T_c)$ instance, the actual object $\lim T_c$ is zero.
This is the previously constructed finite inverse, transported to the same chosen limit.

Source: derived here.
-/
theorem cutoffLimit_isZero (A : ℤ → C) (c : ℕ → ℤ) (hc : Monotone c)
    (hcofinal : ∀ s : ℤ, ∃ n : ℕ, s < c n)
    [HasLimit (cofinalIntegerProductTailTower A c hc)] :
    IsZero (limit (cofinalIntegerProductTailTower A c hc)) := by
  letI : IsIso (sequentialDifference (cofinalIntegerProductTailTower A c hc)) :=
    (cofinalIntegerProductTailDifferenceIso A c hc hcofinal).isIso_hom
  exact (isZero_kernel_of_mono
    (sequentialDifference (cofinalIntegerProductTailTower A c hc))).of_iso
      (sequentialLimitKernelIso (cofinalIntegerProductTailTower A c hc))

/-- **Native actual-limit restriction is an isomorphism for cofinal cutoffs.**
For monotone cofinal $c,r$, with the actual limits of $T_c,T_{cr}$,
$\operatorname{limit.pre}(T_c,r^{\mathrm{op}})$ is an isomorphism.
The source and target zero-object facts are earned by the existing finite Roos inverses.

Source: derived here.
-/
theorem cutoffLimitRestriction_isIso (A : ℤ → C) (c : ℕ → ℤ) (hc : Monotone c)
    (hcofinal : ∀ s : ℤ, ∃ n : ℕ, s < c n)
    (r : ℕ → ℕ) (hr : Monotone r)
    (hrcofinal : ∀ n : ℕ, ∃ m : ℕ, n ≤ r m)
    [HasLimit (cofinalIntegerProductTailTower A c hc)]
    [HasLimit (cofinalIntegerProductTailTower A (c ∘ r) (hc.comp hr))] :
    IsIso (limit.pre (cofinalIntegerProductTailTower A c hc) hr.functor.op) := by
  exact (cutoffLimit_isZero A c hc hcofinal).isIso
    (cutoffLimit_isZero A (c ∘ r) (hc.comp hr)
      (cutoff_comp_cofinal c hc hcofinal r hrcofinal)) _

/-- **Original cofinal cutoff limit isomorphism.**
For monotone cofinal $c,r$, this is
$\lim T_c\cong\lim T_{cr}$ whose forward map is the native
$\operatorname{limit.pre}(T_c,r^{\mathrm{op}})$.
Kernels and countable products are sufficient; no exact-products premise is present.

Source: derived here.
-/
def cutoffLimitIso (A : ℤ → C) (c : ℕ → ℤ) (hc : Monotone c)
    (hcofinal : ∀ s : ℤ, ∃ n : ℕ, s < c n)
    (r : ℕ → ℕ) (hr : Monotone r)
    (hrcofinal : ∀ n : ℕ, ∃ m : ℕ, n ≤ r m)
    [HasLimit (cofinalIntegerProductTailTower A c hc)]
    [HasLimit (cofinalIntegerProductTailTower A (c ∘ r) (hc.comp hr))] :
    limit (cofinalIntegerProductTailTower A c hc) ≅
      limit (cofinalIntegerProductTailTower A (c ∘ r) (hc.comp hr)) := by
  letI := cutoffLimitRestriction_isIso A c hc hcofinal r hr hrcofinal
  exact asIso (limit.pre (cofinalIntegerProductTailTower A c hc) hr.functor.op)

/-- **Original cofinal limit comparison retains each selected leg.**
For $A,c,r$ as above and $n\in\mathbb N$,
$\operatorname{cutoffLimitIso}.\mathrm{hom};\pi_n=\pi_{r(n)}$.
The equality is on the actual original limit cone legs.

Source: derived here.
-/
@[reassoc]
theorem cutoffLimitIso_hom_π (A : ℤ → C) (c : ℕ → ℤ) (hc : Monotone c)
    (hcofinal : ∀ s : ℤ, ∃ n : ℕ, s < c n)
    (r : ℕ → ℕ) (hr : Monotone r)
    (hrcofinal : ∀ n : ℕ, ∃ m : ℕ, n ≤ r m)
    [HasLimit (cofinalIntegerProductTailTower A c hc)]
    [HasLimit (cofinalIntegerProductTailTower A (c ∘ r) (hc.comp hr))] (n : ℕ) :
    (cutoffLimitIso A c hc hcofinal r hr hrcofinal).hom ≫
        limit.π (cofinalIntegerProductTailTower A (c ∘ r) (hc.comp hr)) (op n) =
      limit.π (cofinalIntegerProductTailTower A c hc) (op (r n)) := by
  exact limit.pre_π (cofinalIntegerProductTailTower A c hc) hr.functor.op (op n)

/-- **Inverse cofinal limit comparison retains each selected leg.**
For $A,c,r$ as above and $n\in\mathbb N$,
$\operatorname{cutoffLimitIso}.\mathrm{inv};\pi_{r(n)}=\pi_n$.
This equation uses the actual inverse of the native restriction map.

Source: derived here.
-/
@[reassoc]
theorem cutoffLimitIso_inv_π (A : ℤ → C) (c : ℕ → ℤ) (hc : Monotone c)
    (hcofinal : ∀ s : ℤ, ∃ n : ℕ, s < c n)
    (r : ℕ → ℕ) (hr : Monotone r)
    (hrcofinal : ∀ n : ℕ, ∃ m : ℕ, n ≤ r m)
    [HasLimit (cofinalIntegerProductTailTower A c hc)]
    [HasLimit (cofinalIntegerProductTailTower A (c ∘ r) (hc.comp hr))] (n : ℕ) :
    (cutoffLimitIso A c hc hcofinal r hr hrcofinal).inv ≫
        limit.π (cofinalIntegerProductTailTower A c hc) (op (r n)) =
      limit.π (cofinalIntegerProductTailTower A (c ∘ r) (hc.comp hr)) (op n) := by
  apply (cancel_epi (cutoffLimitIso A c hc hcofinal r hr hrcofinal).hom).1
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, cutoffLimitIso_hom_π]

/-- **Actual pointwise refinement limit map is an isomorphism.**
For monotone cofinal $c,d$ with $c(n)\le d(n)$, the original
$\lim(T_d\to T_c)$ is an isomorphism. Both actual limit objects are
zero by their independently constructed finite Roos inverse.

Source: derived here.
-/
theorem cutoffRefinement_limit_isIso (A : ℤ → C) (c d : ℕ → ℤ)
    (hc : Monotone c) (hd : Monotone d)
    (hcc : ∀ s : ℤ, ∃ n : ℕ, s < c n) (hdc : ∀ s : ℤ, ∃ n : ℕ, s < d n)
    (hcd : ∀ n, c n ≤ d n)
    [HasLimit (cofinalIntegerProductTailTower A c hc)]
    [HasLimit (cofinalIntegerProductTailTower A d hd)] :
    IsIso (limMap (cofinalIntegerProductTailRefinementMap (A := A) c hc d hd hcd)) :=
  (cutoffLimit_isZero A d hd hdc).isIso (cutoffLimit_isZero A c hc hcc) _

/-- **Cofinal limit comparison is natural in family coefficients.**
For families $A,B$, arbitrary $\alpha_s:A_s\to B_s$ and monotone cofinal
$c,r$, $\lim(T_c\alpha);\operatorname{cutoffLimitIso}_B.\mathrm{hom}
=\operatorname{cutoffLimitIso}_A.\mathrm{hom};\lim(T_{cr}\alpha)$.
All four objects are the actual chosen cutoff limits.

Source: derived here.
-/
@[reassoc]
theorem cutoffLimitIso_hom_coefficient {A B : ℤ → C}
    (c : ℕ → ℤ) (hc : Monotone c) (hcc : ∀ s : ℤ, ∃ n : ℕ, s < c n)
    (r : ℕ → ℕ) (hr : Monotone r) (hrc : ∀ n : ℕ, ∃ m : ℕ, n ≤ r m)
    (α : ∀ s, A s ⟶ B s)
    [HasLimit (cofinalIntegerProductTailTower A c hc)]
    [HasLimit (cofinalIntegerProductTailTower B c hc)]
    [HasLimit (cofinalIntegerProductTailTower A (c ∘ r) (hc.comp hr))]
    [HasLimit (cofinalIntegerProductTailTower B (c ∘ r) (hc.comp hr))] :
    limMap (cofinalIntegerProductTailCoefficientMap c hc α) ≫
        (cutoffLimitIso B c hc hcc r hr hrc).hom =
      (cutoffLimitIso A c hc hcc r hr hrc).hom ≫
        limMap (cofinalIntegerProductTailCoefficientMap (c ∘ r) (hc.comp hr) α) := by
  exact limitRestriction_naturality hr.functor.op
    (cofinalIntegerProductTailCoefficientMap c hc α)

end CategoryTheory.Limits.SequentialSubsequence
