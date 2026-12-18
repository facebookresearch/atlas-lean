/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialCofinalInverseSchedule
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSubsequenceFiniteComposition
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSubsequenceRefinementHomotopy

/-!
# Actual inverse coefficients on the image of a cofinal least-above schedule

For a monotone cofinal schedule, the least-above schedule gives an actual
upper bonding coefficient. On the selected tower, its restricted coefficient
is inverse to the original lower refinement coefficient. Both inverse laws
follow from actual opposite natural-number arrows, not an assumed Iso.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite
open CategoryTheory.Limits.SequentialSubsequence

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C]

/-- **Actual upper original coefficient of a least-above cofinal schedule.**
Here $C$ is a category, $A:\mathbb N^{\mathrm{op}}\to C$, $s$ is monotone and cofinal,
and $t(n)$ is the published least index with $n\le s(t(n))$.
Put $\beta:t^*s^*A\to A$ for the actual original upper bonding coefficient.

Source: derived here.
-/
def nativeCofinalUpperCoefficient (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    (hs.comp (leastCofinalIndex_monotone s hc)).functor.op ⋙ A ⟶ A :=
  towerRefinement A id (s ∘ leastCofinalIndex s hc) monotone_id
    (hs.comp (leastCofinalIndex_monotone s hc)) (leastCofinalIndex_spec s hc)

/-- **The actual upper coefficient restricted to the original selected tower.**
$C$ is a category, $A:\mathbb N^{\mathrm{op}}\to C$,
$s$ is monotone and cofinal, $t$ is least-above, $B=s^*A$ and $v=t\circ s$.
Here $C,A,s,t$ have the preceding data, $B=s^*A$ and $v=t\circ s\le\mathrm{id}$.
Put $\gamma:s^*\beta:v^*B\to B$ for native left whiskering of the actual upper coefficient.

Source: derived here.
-/
def nativeCofinalImageBackCoefficient (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    ((leastCofinalIndex_monotone s hc).comp hs).functor.op ⋙ (hs.functor.op ⋙ A) ⟶
      hs.functor.op ⋙ A :=
  Functor.whiskerLeft hs.functor.op (nativeCofinalUpperCoefficient s hs hc A)

/-- **The actual lower refinement coefficient on the original selected tower.**
$C$ is a category, $A:\mathbb N^{\mathrm{op}}\to C$,
$s$ is monotone and cofinal, $t$ is least-above, $B=s^*A$ and $v=t\circ s$.
Here $C,A,s,t,B,v$ have the preceding data. Since $t(s(n))\le n$, the original
refinement gives $\delta:B\to v^*B$ using its actual bonding maps.

Source: derived here.
-/
def nativeCofinalImageForwardCoefficient (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    hs.functor.op ⋙ A ⟶
      ((leastCofinalIndex_monotone s hc).comp hs).functor.op ⋙ (hs.functor.op ⋙ A) :=
  towerRefinement (hs.functor.op ⋙ A) (leastCofinalIndex s hc ∘ s) id
    ((leastCofinalIndex_monotone s hc).comp hs) monotone_id
    (leastCofinalIndex_selected_le s hc)

private theorem actualOppositeBonding_return (A : ℕᵒᵖ ⥤ C) (i j : ℕ)
    (hij : i ≤ j) (hji : j ≤ i) :
    A.map (homOfLE hij).op ≫ A.map (homOfLE hji).op = 𝟙 (A.obj (op j)) := by
  rw [← A.map_comp]
  have h : (homOfLE hij).op ≫ (homOfLE hji).op = 𝟙 (op j) := Subsingleton.elim _ _
  rw [h, A.map_id]

/-- **The actual restricted upper coefficient followed by lower refinement is identity.**
$C$ is a category, $A:\mathbb N^{\mathrm{op}}\to C$,
$s$ is monotone and cofinal, $t$ is least-above, $B=s^*A$ and $v=t\circ s$.
Here $C,A,s,t,B,v,\gamma,\delta$ have the preceding data.
Then $\gamma;\delta=1_{v^*B}$, by composition of actual original bonding arrows.

Source: derived here.
-/
theorem nativeCofinalImage_back_forward (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    nativeCofinalImageBackCoefficient s hs hc A ≫
        nativeCofinalImageForwardCoefficient s hs hc A =
      𝟙 (((leastCofinalIndex_monotone s hc).comp hs).functor.op ⋙ (hs.functor.op ⋙ A)) := by
  apply NatTrans.ext
  intro n
  change A.map (homOfLE (leastCofinalIndex_spec s hc (s n.unop))).op ≫
      A.map (homOfLE (hs (leastCofinalIndex_selected_le s hc n.unop))).op =
    𝟙 (A.obj (op (s (leastCofinalIndex s hc (s n.unop)))))
  exact actualOppositeBonding_return A (s n.unop)
    (s (leastCofinalIndex s hc (s n.unop)))
    (leastCofinalIndex_spec s hc (s n.unop)) (hs (leastCofinalIndex_selected_le s hc n.unop))

/-- **The actual lower refinement followed by restricted upper coefficient is identity.**
$C$ is a category, $A:\mathbb N^{\mathrm{op}}\to C$,
$s$ is monotone and cofinal, $t$ is least-above, $B=s^*A$ and $v=t\circ s$.
Here $C,A,s,t,B,v,\gamma,\delta$ have the preceding data.
Then $\delta;\gamma=1_B$, by composition of the actual opposite original bonding arrows.

Source: derived here.
-/
theorem nativeCofinalImage_forward_back (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    nativeCofinalImageForwardCoefficient s hs hc A ≫
        nativeCofinalImageBackCoefficient s hs hc A = 𝟙 (hs.functor.op ⋙ A) := by
  apply NatTrans.ext
  intro n
  change A.map (homOfLE (hs (leastCofinalIndex_selected_le s hc n.unop))).op ≫
      A.map (homOfLE (leastCofinalIndex_spec s hc (s n.unop))).op =
    𝟙 (A.obj (op (s n.unop)))
  exact actualOppositeBonding_return A (s (leastCofinalIndex s hc (s n.unop)))
    (s n.unop) (hs (leastCofinalIndex_selected_le s hc n.unop))
    (leastCofinalIndex_spec s hc (s n.unop))

/-- **The selected original coefficient is an earned actual natural Iso.**
$C$ is a category, $A:\mathbb N^{\mathrm{op}}\to C$,
$s$ is monotone and cofinal, $t$ is least-above, $B=s^*A$ and $v=t\circ s$.
Here $C,A,s,t,B,v,\gamma,\delta$ have the preceding data. The actual Iso
$v^*B\cong B$ has forward map $\gamma$ and inverse map $\delta$, with both original return laws.

Source: derived here.
-/
def nativeCofinalImageCoefficientIso (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    ((leastCofinalIndex_monotone s hc).comp hs).functor.op ⋙ (hs.functor.op ⋙ A) ≅
      hs.functor.op ⋙ A where
  hom := nativeCofinalImageBackCoefficient s hs hc A
  inv := nativeCofinalImageForwardCoefficient s hs hc A
  hom_inv_id := nativeCofinalImage_back_forward s hs hc A
  inv_hom_id := nativeCofinalImage_forward_back s hs hc A

section Products

variable [HasCountableProducts C]

/-- **The actual selected product coefficients have their first original return law.**
$C$ is a category with countable products, $A:\mathbb N^{\mathrm{op}}\to C$,
$s$ is monotone and cofinal, $t$ is least-above, $B=s^*A$ and $v=t\circ s$.
Here $C$ has countable products and $A,s,t,B,v,\gamma,\delta$ have the preceding data.
Then $P(\gamma);P(\delta)=1_{P(v^*B)}$ on the actual original products.

Source: derived here.
-/
theorem nativeCofinalImageProduct_back_forward (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    sequentialProductMap (nativeCofinalImageBackCoefficient s hs hc A) ≫
        sequentialProductMap (nativeCofinalImageForwardCoefficient s hs hc A) =
      𝟙 (sequentialProduct
        (((leastCofinalIndex_monotone s hc).comp hs).functor.op ⋙ (hs.functor.op ⋙ A))) := by
  rw [sequentialProductMap_comp, nativeCofinalImage_back_forward, sequentialProductMap_id]

/-- **The actual selected product coefficients have their second original return law.**
$C$ is a category with countable products, $A:\mathbb N^{\mathrm{op}}\to C$,
$s$ is monotone and cofinal, $t$ is least-above, $B=s^*A$ and $v=t\circ s$.
Here $C$ has countable products and $A,s,t,B,v,\gamma,\delta$ have the preceding data.
Then $P(\delta);P(\gamma)=1_{P(B)}$ on the actual original selected product.

Source: derived here.
-/
theorem nativeCofinalImageProduct_forward_back (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    sequentialProductMap (nativeCofinalImageForwardCoefficient s hs hc A) ≫
        sequentialProductMap (nativeCofinalImageBackCoefficient s hs hc A) =
      𝟙 (sequentialProduct (hs.functor.op ⋙ A)) := by
  rw [sequentialProductMap_comp, nativeCofinalImage_forward_back, sequentialProductMap_id]

end Products

end CategoryTheory.Limits
