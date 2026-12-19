/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Degreewise finite splittings of complex coproducts

Let $C$ be a preadditive category with coproducts indexed by $\mathbb N$, let
$\iota$ be an index type, and let $K,F_j$ be complexes of a common shape on
$\iota$, indexed by $j\in\mathbb N$. Suppose chain maps $i_j:F_j\to K$ and
$p_j:K\to F_j$ satisfy $p_j\circ i_j=\operatorname{id}_{F_j}$ and
$p_k\circ i_j=0$ for $j\ne k$. Let $N:\iota\to\mathbb N$ satisfy
$\sum_{j=0}^{N(n)}(i_j)_n\circ(p_j)_n=\operatorname{id}_{K_n}$ in every degree.
The cross and completeness equations imply $(p_j)_n=0$ for $j>N(n)$.

Let $D:\coprod_jF_j\to K$ be the coproduct descent of the $i_j$. Write
$\kappa_j:F_j\to\coprod_\ell F_\ell$ for the coproduct inclusions, with
degree components $\kappa_{j,n}:(F_j)_n\to(\coprod_\ell F_\ell)_n$ given by
`(Sigma.ι F j).f n`. The finite projection sum is
$V_n=\sum_{j=0}^{N(n)}\kappa_{j,n}\circ(p_j)_n$.
The identities $D_n\circ V_n=\operatorname{id}_{K_n}$ and
$V_n\circ D_n=\operatorname{id}_{(\coprod_jF_j)_n}$ follow from
`splitComplexCoproductInverseAt_map` and `splitComplexCoproductMap_inverseAt`.
Thus $D$ is an isomorphism of complexes. The support bound may vary with $n$,
and the category-object, category-morphism and complex-index universes are independent.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators

universe u v w

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasColimitsOfShape (Discrete ℕ) C]
  {ι : Type w} {c : ComplexShape ι}
  (K : HomologicalComplex C c) (F : ℕ → HomologicalComplex C c)
  (i : ∀ j : ℕ, F j ⟶ K) (p : ∀ j : ℕ, K ⟶ F j)
  (hsplit : ∀ j : ℕ, i j ≫ p j = 𝟙 (F j))
  (hcross : ∀ j k : ℕ, j ≠ k → i j ≫ p k = 0)
  (N : ι → ℕ)
  (hsupport : ∀ n : ι, ∀ j : ℕ, N n < j → (p j).f n = 0)
  (hsum : ∀ n : ι, (∑ j : Fin (N n + 1), (p j).f n ≫ (i j).f n) = 𝟙 (K.X n))

include hcross hsum in
omit [HasColimitsOfShape (Discrete ℕ) C] in
/-- Let $C$ be a preadditive category, $\iota$ an index type, $c$ a complex shape on $\iota$,
and $K,F_j$ complexes of shape $c$ with chain maps $i_j:F_j\to K$, $p_j:K\to F_j$ for
$j\in\mathbb N$. Let $N:\iota\to\mathbb N$ satisfy
$\sum_{j=0}^{N(n)}(i_j)_n\circ(p_j)_n=\operatorname{id}_{K_n}$ in every degree.
If $p_k\circ i_j=0$ for $j\ne k$, then $(p_j)_n=0$ whenever $n\in\iota$ and $j>N(n)$. -/
theorem splitComplex_support_of_sum (n : ι) (j : ℕ) (hj : N n < j) :
    (p j).f n = 0 := by
  rw [← Category.id_comp ((p j).f n), ← hsum n, Preadditive.sum_comp]
  apply Finset.sum_eq_zero
  intro k hk
  have hkj : k.val ≠ j := by
    have hkN := k.isLt
    omega
  rw [Category.assoc, ← HomologicalComplex.comp_f, hcross k.val j hkj,
    HomologicalComplex.zero_f, comp_zero]

/-- Let $C$ be a preadditive category with coproducts indexed by $\mathbb N$, $\iota$ an index
type, $c$ a complex shape on $\iota$, and $K,F_j$ complexes of shape $c$ for
$j\in\mathbb N$. For chain maps $p_j:K\to F_j$ and a cutoff $N:\iota\to\mathbb N$,
write $\kappa_j:F_j\to\coprod_\ell F_\ell$ for the coproduct inclusions, with degree
components $\kappa_{j,n}:(F_j)_n\to(\coprod_\ell F_\ell)_n$ for $n\in\iota$.
The finite-sum map $V_n:K_n\to(\coprod_\ell F_\ell)_n$ is
$V_n=\sum_{j=0}^{N(n)}\kappa_{j,n}\circ(p_j)_n$. -/
def splitComplexCoproductInverseAt (n : ι) : K.X n ⟶ (∐ F).X n :=
  ∑ j : Fin (N n + 1), (p j.val).f n ≫ (Sigma.ι F j.val).f n

/-- For chain maps i_j : F_j → K between complexes of a common shape on an index type ι
in a preadditive category with coproducts indexed by $\mathbb N$, let D : ∐_j F_j → K be their
descent.
For j ∈ ℕ and n ∈ ι, let κ_(j,n) : (F_j)_n → (∐_ℓ F_ℓ)_n denote
`(Sigma.ι F j).f n`, the degree-n component of the jth coproduct inclusion.
Then D_n ∘ κ_(j,n) = (i_j)_n. -/
@[reassoc]
theorem splitComplexCoproduct_leg (j : ℕ) (n : ι) :
    (Sigma.ι F j).f n ≫ (Sigma.desc i).f n = (i j).f n := by
  exact congrArg (fun f => f.f n) (Sigma.ι_comp_desc i j)

include hsum in
/-- Let $C$ be a preadditive category with coproducts indexed by $\mathbb N$, $\iota$ an index
type, $c$ a complex shape on $\iota$, and $K,F_j$ complexes of shape $c$, indexed by
$j\in\mathbb N$. Let $i_j:F_j\to K$ and $p_j:K\to F_j$ be chain maps and
$N:\iota\to\mathbb N$ a cutoff. Let $D:\coprod_jF_j\to K$ be the descent of the $i_j$,
and write $\kappa_j:F_j\to\coprod_\ell F_\ell$ for the inclusions, with degree components
$\kappa_{j,n}:(F_j)_n\to(\coprod_\ell F_\ell)_n$. Set
$V_n=\sum_{j=0}^{N(n)}\kappa_{j,n}\circ(p_j)_n$. If
$\sum_{j=0}^{N(n)}(i_j)_n\circ(p_j)_n=\operatorname{id}_{K_n}$ in every degree,
then $D_n\circ V_n=\operatorname{id}_{K_n}$ for each $n\in\iota$. -/
@[reassoc]
theorem splitComplexCoproductInverseAt_map (n : ι) :
    splitComplexCoproductInverseAt K F p N n ≫
      (Sigma.desc i).f n = 𝟙 (K.X n) := by
  rw [splitComplexCoproductInverseAt, Preadditive.sum_comp]
  simp only [Category.assoc, splitComplexCoproduct_leg]
  exact hsum n

include hsplit hcross hsupport in
/-- Let $C$ be a preadditive category with coproducts indexed by $\mathbb N$, $\iota$ an index
type, $c$ a complex shape on $\iota$, and $K,F_j$ complexes of shape $c$, indexed by
$j\in\mathbb N$. Let $i_j:F_j\to K$ and $p_j:K\to F_j$ be chain maps and
$N:\iota\to\mathbb N$ a cutoff. Let $D:\coprod_jF_j\to K$ be the descent of the $i_j$,
and write $\kappa_j:F_j\to\coprod_\ell F_\ell$ for the inclusions, with degree components
$\kappa_{j,n}:(F_j)_n\to(\coprod_\ell F_\ell)_n$. Set
$V_n=\sum_{j=0}^{N(n)}\kappa_{j,n}\circ(p_j)_n$. Assume
$p_j\circ i_j=\operatorname{id}_{F_j}$, $p_k\circ i_j=0$ for $j\ne k$, and
$(p_j)_n=0$ for $j>N(n)$. Then $V_n\circ D_n=\operatorname{id}_{(\coprod_jF_j)_n}$
for each $n\in\iota$. -/
@[reassoc]
theorem splitComplexCoproductMap_inverseAt (n : ι) :
    (Sigma.desc i).f n ≫ splitComplexCoproductInverseAt K F p N n =
      𝟙 ((∐ F).X n) := by
  let E := HomologicalComplex.eval C c n
  have hc : IsColimit (E.mapCocone (colimit.cocone (Discrete.functor F))) :=
    isColimitOfPreserves E (colimit.isColimit (Discrete.functor F))
  apply hc.hom_ext
  rintro ⟨j⟩
  change (Sigma.ι F j).f n ≫ ((Sigma.desc i).f n ≫
      splitComplexCoproductInverseAt K F p N n) = (Sigma.ι F j).f n ≫ 𝟙 _
  rw [← Category.assoc, splitComplexCoproduct_leg, splitComplexCoproductInverseAt,
    Preadditive.comp_sum, Category.comp_id]
  by_cases hj : j ≤ N n
  · let j₀ : Fin (N n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    rw [Finset.sum_eq_single j₀]
    · have h := congrArg (fun f => f.f n) (hsplit j)
      simpa only [j₀, Category.assoc, HomologicalComplex.comp_f,
        HomologicalComplex.id_f, Category.id_comp] using
        congrArg (fun f => f ≫ (Sigma.ι F j).f n) h
    · intro k hk hne
      have hjk : j ≠ k.val := fun h => hne (Fin.ext h.symm)
      have h := congrArg (fun f => f.f n) (hcross j k.val hjk)
      rw [← Category.assoc, ← HomologicalComplex.comp_f, h, HomologicalComplex.zero_f, zero_comp]
    · simp
  · have hj' : N n < j := Nat.lt_of_not_ge hj
    have hid : 𝟙 ((F j).X n) = 0 := by
      have h := congrArg (fun f => f.f n) (hsplit j)
      rw [HomologicalComplex.comp_f, hsupport n j hj', comp_zero, HomologicalComplex.id_f] at h
      exact h.symm
    have hleg : (Sigma.ι F j).f n = 0 := by
      rw [← Category.id_comp ((Sigma.ι F j).f n), hid, zero_comp]
    rw [hleg]
    apply Finset.sum_eq_zero
    intro k hk
    have hjk : j ≠ k.val := by have hkn := k.isLt; omega
    have h := congrArg (fun f => f.f n) (hcross j k.val hjk)
    rw [← Category.assoc, ← HomologicalComplex.comp_f, h, HomologicalComplex.zero_f, zero_comp]

include hsplit hcross hsum in
/-- Let $C$ be a preadditive category with coproducts indexed by $\mathbb N$, $\iota$ an index
type, $c$ a complex
shape on $\iota$, and $K,F_j$ complexes of shape $c$, indexed by $j\in\mathbb N$. Let $i_j:F_j\to
K$ and $p_j:K\to F_j$ be chain maps and $N:\iota\to\mathbb N$ a cutoff function. Write
$D:\coprod_jF_j\to K$ for the descent of the $i_j$. Assume $p_j\circ i_j=\operatorname{id}_{F_j}$
and $p_k\circ i_j=0$ for $j\ne k$. Assume
$\sum_{j=0}^{N(n)}(i_j)_n\circ(p_j)_n=\operatorname{id}_{K_n}$ in every degree $n\in\iota$. For
every $n\in\iota$, the descent component $D_n:(\coprod_jF_j)_n\to K_n$ is an isomorphism. -/
theorem isIso_splitComplexCoproductMap_f (n : ι) :
    IsIso ((Sigma.desc i).f n) := by
  let e : (∐ F).X n ≅ K.X n :=
    { hom := (Sigma.desc i).f n
      inv := splitComplexCoproductInverseAt K F p N n
      hom_inv_id := splitComplexCoproductMap_inverseAt K F i p hsplit hcross N
        (splitComplex_support_of_sum K F i p hcross N hsum) n
      inv_hom_id := splitComplexCoproductInverseAt_map K F i p N hsum n }
  exact e.isIso_hom

include hsplit hcross hsum in
/-- Let $C$ be a preadditive category with coproducts indexed by $\mathbb N$, $\iota$ an index
type, $c$ a complex
shape on $\iota$, and $K,F_j$ complexes of shape $c$, indexed by $j\in\mathbb N$. Let $i_j:F_j\to
K$ and $p_j:K\to F_j$ be chain maps and $N:\iota\to\mathbb N$ a cutoff function. Write
$D:\coprod_jF_j\to K$ for the descent of the $i_j$. Assume $p_j\circ i_j=\operatorname{id}_{F_j}$
and $p_k\circ i_j=0$ for $j\ne k$. Assume
$\sum_{j=0}^{N(n)}(i_j)_n\circ(p_j)_n=\operatorname{id}_{K_n}$ in every degree $n\in\iota$. The
coproduct descent gives an isomorphism of complexes $\coprod_jF_j\cong K$. -/
def locallyFiniteSplitComplexCoproductIso : (∐ F) ≅ K := by
  letI : ∀ n : ι, IsIso ((Sigma.desc i).f n) :=
    fun n => isIso_splitComplexCoproductMap_f K F i p hsplit hcross N hsum n
  letI := HomologicalComplex.Hom.isIso_of_components (Sigma.desc i)
  exact asIso (Sigma.desc i)

end HomologicalComplex
