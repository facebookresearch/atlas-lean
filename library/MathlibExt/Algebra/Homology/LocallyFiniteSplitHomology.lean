/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.Algebra.Homology.CyclicComplexHomology
public import MathlibExt.CategoryTheory.Preadditive.LocallyFiniteSplitCoproduct
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# Finite splitting formulas for coproducts of homology objects

Let C be an abelian category, K and F_j complexes of arbitrary common
shape, and i_j : F_j → K, p_j : K → F_j chain maps with
p_j i_j = id_(F_j) and p_k i_j = 0 for j ≠ k.
Fix a degree n and N ∈ ℕ with ∑_(j=0)^N (i_j)_n(p_j)_n = id_(K_n).
Cross vanishing and this completeness equation force $H_n(p_j)=0$ for $j>N$.

If the coproduct of the selected objects H_n(F_j) exists, write
κ_j : H_n(F_j) → ∐_ℓ H_n(F_ℓ) for its coproduct inclusions.
The homology maps give ∐_j H_n(F_j) ≅ H_n(K). The inverse is the finite sum
∑_(j=0)^N κ_j ∘ H_n(p_j), and the forward map has components H_n(i_j).
The finite completeness equation is imposed only in the selected degree n;
cross vanishing derives support there. Homology need not preserve coproducts,
and all category and index universes remain independent.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators

universe u v w

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}
  (K : HomologicalComplex C c) (F : ℕ → HomologicalComplex C c)
  (i : ∀ j : ℕ, F j ⟶ K) (p : ∀ j : ℕ, K ⟶ F j)
  (hsplit : ∀ j : ℕ, i j ≫ p j = 𝟙 (F j))
  (hcross : ∀ j k : ℕ, j ≠ k → i j ≫ p k = 0)
  (n : ι) (N : ℕ)
  (hsum : (∑ j : Fin (N + 1), (p j).f n ≫ (i j).f n) = 𝟙 (K.X n))
  [HasCoproduct (fun j : ℕ => (F j).homology n)]

omit [HasCoproduct (fun j : ℕ => (F j).homology n)] in
include hsum in
/-- Let $C$ be an abelian category, $\iota$ an index type, $c$ a complex shape on $\iota$, and $K,F_j$
complexes of shape $c$ with chain maps $i_j:F_j\to K$ and $p_j:K\to F_j$ for $j\in\mathbb N$. Fix
$n\in\iota$ and $N\in\mathbb N$. Assume
$\sum_{j=0}^{N}(i_j)_n\circ(p_j)_n=\operatorname{id}_{K_n}$. The induced homology endomorphisms
satisfy $\sum_{j=0}^{N}H_n(i_j)\circ H_n(p_j)=\operatorname{id}_{H_n(K)}$. Only completeness in the
selected degree is assumed. -/
theorem finiteSplitHomology_projector_sum :
    (∑ j : Fin (N + 1), homologyMap (p j.val) n ≫ homologyMap (i j.val) n) = 𝟙 (K.homology n) := by
  classical
  let s : K ⟶ K := ∑ j : Fin (N + 1), p j.val ≫ i j.val
  have hs : s.f n = 𝟙 (K.X n) :=
    ((HomologicalComplex.eval C c n).map_sum
      (fun j : Fin (N + 1) => p j.val ≫ i j.val) Finset.univ).trans
        ((Finset.sum_congr rfl (fun j _ => by
          exact HomologicalComplex.comp_f (p j.val) (i j.val) n)).trans hsum)
  have hhom : homologyMap s n = 𝟙 (K.homology n) := by
    calc
      _ = homologyMap (𝟙 K) n :=
        homologyMap_eq_of_iCycles_comp (by rw [hs, HomologicalComplex.id_f])
      _ = _ := HomologicalComplex.homologyMap_id (K := K) (i := n)
  simp_rw [← homologyMap_comp]
  change (∑ j : Fin (N + 1), (homologyFunctor C c n).map (p j.val ≫ i j.val)) = _
  rw [← Functor.map_sum]
  exact hhom

omit [HasCoproduct (fun j : ℕ => (F j).homology n)] in
include hcross hsum in
/-- Let $C$ be an abelian category, $K$ and $F_j$ complexes of a common shape on an index type
$\iota$, and $i_j:F_j\to K$, $p_j:K\to F_j$ chain maps. Fix $n\in\iota$ and $N\in\mathbb N$.
If $p_k\circ i_j=0$ for $j\ne k$ and
$\sum_{j=0}^{N}(i_j)_n\circ(p_j)_n=\operatorname{id}_{K_n}$, then
$H_n(p_j)=0$ for every $j>N$. -/
theorem finiteSplitHomology_support_of_sum (j : ℕ) (hj : N < j) :
    homologyMap (p j) n = 0 :=
  finiteSplitCoproduct_support_of_sum (fun k : ℕ => (F k).homology n)
    (fun k => homologyMap (i k) n) (fun k => homologyMap (p k) n) N
    (by
      intro k l hkl
      rw [← homologyMap_comp, hcross k l hkl, homologyMap_zero])
    (finiteSplitHomology_projector_sum K F i p n N hsum) j hj

include hsplit hcross hsum in
/-- Let $C$ be an abelian category, $\iota$ an index type, $c$ a complex shape on $\iota$, and $K,F_j$
complexes of shape $c$ with chain maps $i_j:F_j\to K$ and $p_j:K\to F_j$ for $j\in\mathbb N$. Fix
$n\in\iota$ and $N\in\mathbb N$. Assume $p_j\circ i_j=\operatorname{id}_{F_j}$ and $p_k\circ i_j=0$
for $j\ne k$. Assume $\sum_{j=0}^{N}(i_j)_n\circ(p_j)_n=\operatorname{id}_{K_n}$. Suppose
$P=\coprod_{j\in\mathbb N}H_n(F_j)$ exists, with inclusions $\kappa_j:H_n(F_j)\to P$. The homology
inclusions give $P\cong H_n(K)$ with forward components $H_n(i_j)$ and inverse
$\sum_{j=0}^{N}\kappa_j\circ H_n(p_j)$. -/
def finiteSplitHomologyCoproductIso : (∐ (fun j : ℕ => (F j).homology n)) ≅ K.homology n :=
  finiteSplitCoproductIso (fun j : ℕ => (F j).homology n)
    (fun j => homologyMap (i j) n) (fun j => homologyMap (p j) n) N
    (by
      intro j
      rw [← homologyMap_comp, hsplit, homologyMap_id])
    (by
      intro j k hjk
      rw [← homologyMap_comp, hcross j k hjk, homologyMap_zero])
    (finiteSplitHomology_projector_sum K F i p n N hsum)

include hsplit hcross hsum in
/-- Let $C$ be an abelian category, $\iota$ an index type, $c$ a complex shape on $\iota$, and $K,F_j$
complexes of shape $c$ with chain maps $i_j:F_j\to K$ and $p_j:K\to F_j$ for $j\in\mathbb N$. Fix
$n\in\iota$ and $N\in\mathbb N$. Assume $p_j\circ i_j=\operatorname{id}_{F_j}$ and $p_k\circ i_j=0$
for $j\ne k$. Assume $\sum_{j=0}^{N}(i_j)_n\circ(p_j)_n=\operatorname{id}_{K_n}$. Suppose
$P=\coprod_{j\in\mathbb N}H_n(F_j)$ exists, with inclusions $\kappa_j:H_n(F_j)\to P$. The forward
map $P\to H_n(K)$ of the finite-splitting isomorphism is exactly the coproduct descent of the maps
$H_n(i_j)$. -/
theorem finiteSplitHomologyCoproductIso_hom :
    (finiteSplitHomologyCoproductIso K F i p hsplit hcross n N hsum).hom =
      Sigma.desc (fun j => homologyMap (i j) n) := rfl

end HomologicalComplex
