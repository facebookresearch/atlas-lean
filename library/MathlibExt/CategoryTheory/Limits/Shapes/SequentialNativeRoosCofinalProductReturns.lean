/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeRoosCofinalMaps
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeRoosSelectedCoefficients
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialOriginalRoosDoubleHomotopy
public meta import Mathlib.Tactic.Abel

/-!
# Actual signed finite product homotopies for both original cofinal returns

The actual original forward and back product components factor through
the two composite schedules. The source return uses the positive finite
refinement homotopy. The selected return uses the negative finite
refinement homotopy followed by the earned inverse coefficient.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite
open CategoryTheory.Limits.SequentialSubsequence

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasCountableProducts C]

/-- **Actual degree-zero factorization of the source cofinal return.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C$ has the preceding structure, $A$ is an inverse sequence, $s$ is monotone
and cofinal, $t$ is its least-above schedule and $u=s\circ t$. Then
$R_s;R_{\mathrm{back}}=R_u;P(\beta)$ on the actual original source products.

Source: derived here.
-/
theorem nativeCofinalSourceProduct_factor (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    productRestriction hs.functor.op A ≫
        cofinalProductBack s (leastCofinalIndex s hc) hs (leastCofinalIndex_monotone s hc)
          (leastCofinalIndex_spec s hc) A =
      productRestriction (hs.comp (leastCofinalIndex_monotone s hc)).functor.op A ≫
        sequentialProductMap (nativeCofinalUpperCoefficient s hs hc A) := by
  simp only [cofinalProductBack, nativeCofinalUpperCoefficient, ← Category.assoc,
    productRestriction_comp]

/-- **Actual degree-one factorization of the source cofinal return.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,s,t,u,\beta$ have the preceding data. Then
$Q_s;Q_{\mathrm{back}}=Q_u;P(\beta)$, with the actual original finite-defect components.

Source: derived here.
-/
theorem nativeCofinalSourceDefect_factor (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    defectRestriction s hs A ≫
        cofinalDefectBack s (leastCofinalIndex s hc) hs (leastCofinalIndex_monotone s hc)
          (leastCofinalIndex_spec s hc) A =
      defectRestriction (s ∘ leastCofinalIndex s hc)
        (hs.comp (leastCofinalIndex_monotone s hc)) A ≫
        sequentialProductMap (nativeCofinalUpperCoefficient s hs hc A) := by
  simp only [cofinalDefectBack, nativeCofinalUpperCoefficient, ← Category.assoc,
    defectRestriction_comp]

/-- **Actual degree-zero factorization of the selected cofinal return.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,s,t$ have the preceding data, $B=s^*A$, $v=t\circ s$ and
$\gamma:v^*B\to B$ is the actual selected inverse coefficient. Then
$R_{\mathrm{back}};R_s=R_v^B;P(\gamma)$.

Source: derived here.
-/
theorem nativeCofinalSelectedProduct_factor (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    cofinalProductBack s (leastCofinalIndex s hc) hs (leastCofinalIndex_monotone s hc)
        (leastCofinalIndex_spec s hc) A ≫ productRestriction hs.functor.op A =
      productRestriction ((leastCofinalIndex_monotone s hc).comp hs).functor.op
          (hs.functor.op ⋙ A) ≫
        sequentialProductMap (nativeCofinalImageBackCoefficient s hs hc A) := by
  calc
    _ = productRestriction (leastCofinalIndex_monotone s hc).functor.op (hs.functor.op ⋙ A) ≫
        (sequentialProductMap (nativeCofinalUpperCoefficient s hs hc A) ≫
          productRestriction hs.functor.op A) := by
      simp only [cofinalProductBack, nativeCofinalUpperCoefficient, Category.assoc]
    _ = productRestriction (leastCofinalIndex_monotone s hc).functor.op (hs.functor.op ⋙ A) ≫
        (productRestriction hs.functor.op
            ((hs.comp (leastCofinalIndex_monotone s hc)).functor.op ⋙ A) ≫
          sequentialProductMap (nativeCofinalImageBackCoefficient s hs hc A)) := by
      simpa only [nativeCofinalImageBackCoefficient] using
        congrArg (fun q => productRestriction
          (leastCofinalIndex_monotone s hc).functor.op (hs.functor.op ⋙ A) ≫ q)
          (productRestriction_naturality hs.functor.op (nativeCofinalUpperCoefficient s hs hc A))
    _ = _ := by
      simp only [← Category.assoc, productRestriction_comp]

/-- **Actual degree-one factorization of the selected cofinal return.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,s,t,B,v,\gamma$ have the preceding data. Then
$Q_{\mathrm{back}};Q_s=Q_v^B;P(\gamma)$ on the actual original selected products.

Source: derived here.
-/
theorem nativeCofinalSelectedDefect_factor (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    cofinalDefectBack s (leastCofinalIndex s hc) hs (leastCofinalIndex_monotone s hc)
        (leastCofinalIndex_spec s hc) A ≫ defectRestriction s hs A =
      defectRestriction (leastCofinalIndex s hc ∘ s) ((leastCofinalIndex_monotone s hc).comp hs)
          (hs.functor.op ⋙ A) ≫
        sequentialProductMap (nativeCofinalImageBackCoefficient s hs hc A) := by
  calc
    _ = defectRestriction (leastCofinalIndex s hc) (leastCofinalIndex_monotone s hc)
        (hs.functor.op ⋙ A) ≫
        (sequentialProductMap (nativeCofinalUpperCoefficient s hs hc A) ≫
          defectRestriction s hs A) := by
      simp only [cofinalDefectBack, nativeCofinalUpperCoefficient, Category.assoc]
    _ = defectRestriction (leastCofinalIndex s hc) (leastCofinalIndex_monotone s hc)
        (hs.functor.op ⋙ A) ≫
        (defectRestriction s hs ((hs.comp (leastCofinalIndex_monotone s hc)).functor.op ⋙ A) ≫
          sequentialProductMap (nativeCofinalImageBackCoefficient s hs hc A)) := by
      simpa only [nativeCofinalImageBackCoefficient] using
        congrArg (fun q => defectRestriction (leastCofinalIndex s hc)
          (leastCofinalIndex_monotone s hc) (hs.functor.op ⋙ A) ≫ q)
          (defectRestriction_naturality s hs (nativeCofinalUpperCoefficient s hs hc A))
    _ = _ := by
      simp only [← Category.assoc, defectRestriction_comp]

/-- **Actual positive finite homotopy for the original source return.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,s,t$ have the preceding data and $u=s\circ t\ge\mathrm{id}$.
Put $H_A=H_{\mathrm{id},u}^A:P(A)\to P(A)$, the already public positive
finite transported refinement interval map.

Source: derived here.
-/
def nativeCofinalSourceReturnHomotopy (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) : sequentialProduct A ⟶ sequentialProduct A :=
  refinementHomotopy A id (s ∘ leastCofinalIndex s hc) monotone_id
    (hs.comp (leastCofinalIndex_monotone s hc)) (leastCofinalIndex_spec s hc)

/-- **Actual negative finite homotopy for the original selected return.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,s,t,B,v,\gamma$ have the preceding data and $v\le\mathrm{id}$.
Put $H_B=-H_{v,\mathrm{id}}^B;P(\gamma):P(B)\to P(B)$, retaining the actual
finite intervals and the earned selected inverse coefficient.

Source: derived here.
-/
def nativeCofinalSelectedReturnHomotopy (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    sequentialProduct (hs.functor.op ⋙ A) ⟶ sequentialProduct (hs.functor.op ⋙ A) :=
  -(refinementHomotopy (hs.functor.op ⋙ A) (leastCofinalIndex s hc ∘ s) id
    ((leastCofinalIndex_monotone s hc).comp hs) monotone_id
    (leastCofinalIndex_selected_le s hc) ≫
      sequentialProductMap (nativeCofinalImageBackCoefficient s hs hc A))

/-- **The positive finite source homotopy has its actual degree-zero return equation.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,s,t,H_A$ have the preceding data. Then
$D_A;H_A=R_s;R_{\mathrm{back}}-1_{P(A)}$.

Source: derived here.
-/
theorem nativeCofinalSourceReturn_left (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    sequentialDifference A ≫ nativeCofinalSourceReturnHomotopy s hs hc A =
      productRestriction hs.functor.op A ≫
        cofinalProductBack s (leastCofinalIndex s hc) hs (leastCofinalIndex_monotone s hc)
          (leastCofinalIndex_spec s hc) A - 𝟙 (sequentialProduct A) := by
  rw [nativeCofinalSourceProduct_factor]
  simpa only [nativeCofinalSourceReturnHomotopy, nativeCofinalUpperCoefficient,
    productRestriction_id] using refinementHomotopy_left A id (s ∘ leastCofinalIndex s hc)
      monotone_id (hs.comp (leastCofinalIndex_monotone s hc)) (leastCofinalIndex_spec s hc)

/-- **The positive finite source homotopy has its actual degree-one return equation.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,s,t,H_A$ have the preceding data. Then
$H_A;D_A=Q_s;Q_{\mathrm{back}}-1_{P(A)}$.

Source: derived here.
-/
theorem nativeCofinalSourceReturn_right (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    nativeCofinalSourceReturnHomotopy s hs hc A ≫ sequentialDifference A =
      defectRestriction s hs A ≫
        cofinalDefectBack s (leastCofinalIndex s hc) hs (leastCofinalIndex_monotone s hc)
          (leastCofinalIndex_spec s hc) A - 𝟙 (sequentialProduct A) := by
  rw [nativeCofinalSourceDefect_factor]
  simpa only [nativeCofinalSourceReturnHomotopy, nativeCofinalUpperCoefficient,
    defectRestriction_id] using refinementHomotopy_right A id (s ∘ leastCofinalIndex s hc)
      monotone_id (hs.comp (leastCofinalIndex_monotone s hc)) (leastCofinalIndex_spec s hc)

/-- **The negative selected homotopy has its actual degree-zero return equation.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,s,t,B,v,H_B$ have the preceding data. Then
$D_B;H_B=R_{\mathrm{back}};R_s-1_{P(B)}$.

Source: derived here.
-/
theorem nativeCofinalSelectedReturn_left (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    sequentialDifference (hs.functor.op ⋙ A) ≫ nativeCofinalSelectedReturnHomotopy s hs hc A =
      cofinalProductBack s (leastCofinalIndex s hc) hs (leastCofinalIndex_monotone s hc)
          (leastCofinalIndex_spec s hc) A ≫ productRestriction hs.functor.op A -
        𝟙 (sequentialProduct (hs.functor.op ⋙ A)) := by
  rw [nativeCofinalSelectedProduct_factor]
  have hP := nativeCofinalImageProduct_forward_back s hs hc A
  dsimp only [nativeCofinalImageForwardCoefficient] at hP
  simp only [nativeCofinalSelectedReturnHomotopy, Preadditive.comp_neg, ← Category.assoc,
    refinementHomotopy_left, productRestriction_id, Category.id_comp,
    Preadditive.sub_comp, hP]
  abel

/-- **The negative selected homotopy has its actual degree-one return equation.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,s,t,B,v,H_B$ have the preceding data. Then
$H_B;D_B=Q_{\mathrm{back}};Q_s-1_{P(B)}$.

Source: derived here.
-/
theorem nativeCofinalSelectedReturn_right (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    nativeCofinalSelectedReturnHomotopy s hs hc A ≫ sequentialDifference (hs.functor.op ⋙ A) =
      cofinalDefectBack s (leastCofinalIndex s hc) hs (leastCofinalIndex_monotone s hc)
          (leastCofinalIndex_spec s hc) A ≫ defectRestriction s hs A -
        𝟙 (sequentialProduct (hs.functor.op ⋙ A)) := by
  rw [nativeCofinalSelectedDefect_factor]
  have hP := nativeCofinalImageProduct_forward_back s hs hc A
  dsimp only [nativeCofinalImageForwardCoefficient] at hP
  simp only [nativeCofinalSelectedReturnHomotopy, Preadditive.neg_comp, Category.assoc]
  rw [sequentialDifference_naturality]
  simp only [← Category.assoc, refinementHomotopy_right, defectRestriction_id,
    Category.id_comp, Preadditive.sub_comp, hP]
  abel

end CategoryTheory.Limits
