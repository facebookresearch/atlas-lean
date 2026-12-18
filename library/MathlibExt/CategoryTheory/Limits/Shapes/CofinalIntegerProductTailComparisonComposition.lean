/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.CofinalIntegerProductTailActualLimits

/-!
# Composition of actual cofinal sparse comparison maps

The original cofinal difference is an isomorphism. Its cancellation proves
composition of the finite transported-defect level from the exact product
restriction law. This avoids changing the finite-sum formula or adding any
surjectivity assumption to a coefficient morphism or a bonding map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits.SequentialSubsequence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]

/-- **Composition of actual cutoff product restrictions.**
For family $A$, monotone cutoffs $c$ and monotone natural index maps $r,s$,
$R_r^{T_c};R_s^{T_{cr}}=R_{rs}^{T_c}$ on the original product objects.
No cofinality is needed for this degree-zero identity.

Source: derived here.
-/
@[reassoc]
theorem cutoffProductRestriction_comp (A : ℤ → C) (c : ℕ → ℤ) (hc : Monotone c)
    (r s : ℕ → ℕ) (hr : Monotone r) (hs : Monotone s) :
    cutoffProductRestriction A c hc r hr ≫
        cutoffProductRestriction A (c ∘ r) (hc.comp hr) s hs =
      cutoffProductRestriction A c hc (r ∘ s) (hr.comp hs) :=
  productRestriction_comp hr.functor.op hs.functor.op (cofinalIntegerProductTailTower A c hc)

/-- **Identity cutoff product restriction.**
For family $A$ and monotone cutoff $c$, restriction along
$r(n)=n$ is the identity on the original product $P_{T_c}$.

Source: derived here.
-/
@[simp]
theorem cutoffProductRestriction_id (A : ℤ → C) (c : ℕ → ℤ) (hc : Monotone c) :
    cutoffProductRestriction A c hc id monotone_id =
      𝟙 (sequentialProduct (cofinalIntegerProductTailTower A c hc)) :=
  productRestriction_id (cofinalIntegerProductTailTower A c hc)

/-- **Composition of the actual finite-defect maps.**
Assume $c$ is monotone and cofinal. For arbitrary monotone $r,s$,
$Q_r^{T_c};Q_s^{T_{cr}}=Q_{rs}^{T_c}$. The proof cancels the original
cofinal difference and uses the genuine finite telescoping squares.
Neither $r$ nor $s$ is required to be cofinal for this map identity.

Source: derived here.
-/
@[reassoc]
theorem cutoffDefectRestriction_comp (A : ℤ → C) (c : ℕ → ℤ) (hc : Monotone c)
    (hcc : ∀ z : ℤ, ∃ n : ℕ, z < c n)
    (r s : ℕ → ℕ) (hr : Monotone r) (hs : Monotone s) :
    cutoffDefectRestriction A c hc r hr ≫
        cutoffDefectRestriction A (c ∘ r) (hc.comp hr) s hs =
      cutoffDefectRestriction A c hc (r ∘ s) (hr.comp hs) := by
  let Tc := cofinalIntegerProductTailTower A c hc
  let Tr := cofinalIntegerProductTailTower A (c ∘ r) (hc.comp hr)
  let Trs := cofinalIntegerProductTailTower A (c ∘ r ∘ s) ((hc.comp hr).comp hs)
  letI : IsIso (sequentialDifference Tc) :=
    (cofinalIntegerProductTailDifferenceIso A c hc hcc).isIso_hom
  apply (cancel_epi (sequentialDifference Tc)).1
  calc
    sequentialDifference Tc ≫ (cutoffDefectRestriction A c hc r hr ≫
        cutoffDefectRestriction A (c ∘ r) (hc.comp hr) s hs) =
      cutoffProductRestriction A c hc r hr ≫
        (cutoffProductRestriction A (c ∘ r) (hc.comp hr) s hs ≫ sequentialDifference Trs) := by
      rw [← Category.assoc, cutoffDifference_square, Category.assoc,
        cutoffDifference_square]
    _ = sequentialDifference Tc ≫
        cutoffDefectRestriction A c hc (r ∘ s) (hr.comp hs) := by
      rw [← Category.assoc, cutoffProductRestriction_comp, ← cutoffDifference_square]

/-- **Identity finite-defect map of a cofinal cutoff tower.**
For monotone cofinal $c$, the finite-defect comparison along $r(n)=n$
is the identity on $P_{T_c}$. Its finite interval has exactly one term.

Source: derived here.
-/
@[simp]
theorem cutoffDefectRestriction_id (A : ℤ → C) (c : ℕ → ℤ) (hc : Monotone c)
    (hcc : ∀ z : ℤ, ∃ n : ℕ, z < c n) :
    cutoffDefectRestriction A c hc id monotone_id =
      𝟙 (sequentialProduct (cofinalIntegerProductTailTower A c hc)) := by
  letI : IsIso (sequentialDifference (cofinalIntegerProductTailTower A c hc)) :=
    (cofinalIntegerProductTailDifferenceIso A c hc hcc).isIso_hom
  apply (cancel_epi (sequentialDifference (cofinalIntegerProductTailTower A c hc))).1
  rw [cutoffDifference_square, cutoffProductRestriction_id,
    Category.id_comp, Category.comp_id]

/-- **Composition of original actual-limit restrictions.**
For monotone $c,r,s$, assume the actual limits of $T_c,T_{cr},T_{crs}$ exist.
Then the original native restriction maps satisfy
$\operatorname{pre}_r;\operatorname{pre}_s=\operatorname{pre}_{rs}$.
No replacement of the chosen limits is made.

Source: derived here.
-/
@[reassoc]
theorem cutoffLimitRestriction_comp (A : ℤ → C) (c : ℕ → ℤ) (hc : Monotone c)
    (r s : ℕ → ℕ) (hr : Monotone r) (hs : Monotone s)
    [HasLimit (cofinalIntegerProductTailTower A c hc)]
    [HasLimit (cofinalIntegerProductTailTower A (c ∘ r) (hc.comp hr))]
    [HasLimit (cofinalIntegerProductTailTower A (c ∘ r ∘ s) ((hc.comp hr).comp hs))] :
    limit.pre (cofinalIntegerProductTailTower A c hc) hr.functor.op ≫
        limit.pre (cofinalIntegerProductTailTower A (c ∘ r) (hc.comp hr)) hs.functor.op =
      limit.pre (cofinalIntegerProductTailTower A c hc) (hr.comp hs).functor.op := by
  exact limit.pre_pre (cofinalIntegerProductTailTower A c hc) hr.functor.op hs.functor.op

end CategoryTheory.Limits.SequentialSubsequence
