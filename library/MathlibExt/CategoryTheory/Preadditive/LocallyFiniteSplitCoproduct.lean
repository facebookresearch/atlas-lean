/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# A finite-sum inverse for a countable split coproduct

Let `C` be preadditive and suppose a family `F : ℕ → C` has a coproduct. Given maps `i_j : F_j
→ X` and `p_j : X → F_j`, assume `i_j ≫ p_j = id`, distinct cross terms `i_j ≫ p_k` vanish,
and a finite projector sum equal to the identity at a fixed cutoff `N`.

Write `ι_j : F_j → ∐_ℓ F_ℓ` for the coproduct inclusions.
If `∑_(j=0)^N p_j ≫ i_j = id_X`, the coproduct descent of the `i_j` is an isomorphism. Its
inverse is the finite sum `∑_(j=0)^N p_j ≫ ι_j`. The cross and completeness equations force
`p_j = 0` for `j>N`, so no separate support hypothesis is required for the isomorphism.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Let $C$ be a preadditive category, $F_j\in C$ a family indexed by $j\in\mathbb N$, $X\in C$,
$i_j:F_j\to X$ and $p_j:X\to F_j$ morphisms, and $N\in\mathbb N$. If $p_k\circ i_j=0$ for
$j\ne k$ and $\sum_{j=0}^{N}i_j\circ p_j=\operatorname{id}_X$, then $p_j=0$ for every $j>N$. -/
theorem finiteSplitCoproduct_support_of_sum (F : ℕ → C) {X : C}
    (i : ∀ j : ℕ, F j ⟶ X) (p : ∀ j : ℕ, X ⟶ F j) (N : ℕ)
    (hcross : ∀ j k : ℕ, j ≠ k → i j ≫ p k = 0)
    (hsum : (∑ j : Fin (N + 1), p j.val ≫ i j.val) = 𝟙 X)
    (j : ℕ) (hj : N < j) : p j = 0 := by
  rw [← Category.id_comp (p j), ← hsum, Preadditive.sum_comp]
  apply Finset.sum_eq_zero
  intro k hk
  have hkj : k.val ≠ j := by
    have hkN := k.isLt
    omega
  rw [Category.assoc, hcross k.val j hkj, comp_zero]

/-- Let $C$ be a preadditive category, $F_j\in C$ a family indexed by $j\in\mathbb N$, and $X\in C$.
Suppose $P=\coprod_jF_j$ exists with inclusions $\kappa_j:F_j\to P$. For morphisms $p_j:X\to F_j$
and a cutoff $N\in\mathbb N$, the finite-sum map $X\to P$ is $\sum_{j=0}^{N}\kappa_j\circ p_j$. -/
def finiteSplitCoproductInverse (F : ℕ → C) [HasCoproduct F] {X : C}
    (p : ∀ i : ℕ, X ⟶ F i) (N : ℕ) : X ⟶ ∐ F :=
  ∑ j : Fin (N + 1), p j.val ≫ Sigma.ι F j.val

/-- Let $C$ be a preadditive category, $F_j\in C$ a family indexed by $j\in\mathbb N$, and $X\in C$.
Suppose $P=\coprod_jF_j$ exists with inclusions $\kappa_j:F_j\to P$. Let $i_j:F_j\to X$, $p_j:X\to
F_j$ be morphisms and $N\in\mathbb N$. Write $D:P\to X$ for the descent of the $i_j$ and
$V=\sum_{j=0}^{N}\kappa_j\circ p_j$. Assume $\sum_{j=0}^{N}i_j\circ p_j=\operatorname{id}_X$. The
finite-sum map is a right inverse of the coproduct descent: $D\circ V=\operatorname{id}_X$. -/
@[reassoc]
theorem finiteSplitCoproductInverse_desc (F : ℕ → C) [HasCoproduct F] {X : C}
    (i : ∀ j : ℕ, F j ⟶ X) (p : ∀ j : ℕ, X ⟶ F j) (N : ℕ)
    (hsum : (∑ j : Fin (N + 1), p j.val ≫ i j.val) = 𝟙 X) :
    finiteSplitCoproductInverse F p N ≫ Sigma.desc i = 𝟙 X := by
  rw [finiteSplitCoproductInverse, Preadditive.sum_comp]
  simp only [Category.assoc, Sigma.ι_comp_desc]
  exact hsum

/-- Let $C$ be a preadditive category, $F_j\in C$ a family indexed by $j\in\mathbb N$, and $X\in C$.
Suppose $P=\coprod_jF_j$ exists with inclusions $\kappa_j:F_j\to P$. Let $i_j:F_j\to X$, $p_j:X\to
F_j$ be morphisms and $N\in\mathbb N$. Write $D:P\to X$ for the descent of the $i_j$ and
$V=\sum_{j=0}^{N}\kappa_j\circ p_j$. Assume $p_j\circ i_j=\operatorname{id}_{F_j}$ and $p_k\circ
i_j=0$ for $j\ne k$. Assume also $p_j=0$ for $j>N$. The finite-sum map is a left inverse of
descent: $V\circ D=\operatorname{id}_P$. -/
@[reassoc]
theorem desc_finiteSplitCoproductInverse (F : ℕ → C) [HasCoproduct F] {X : C}
    (i : ∀ j : ℕ, F j ⟶ X) (p : ∀ j : ℕ, X ⟶ F j) (N : ℕ)
    (hsplit : ∀ j : ℕ, i j ≫ p j = 𝟙 (F j))
    (hcross : ∀ j k : ℕ, j ≠ k → i j ≫ p k = 0)
    (hsupport : ∀ j : ℕ, N < j → p j = 0) :
    Sigma.desc i ≫ finiteSplitCoproductInverse F p N = 𝟙 (∐ F) := by
  apply Sigma.hom_ext
  intro j
  rw [Sigma.ι_comp_desc_assoc, finiteSplitCoproductInverse, Preadditive.comp_sum]
  by_cases hj : j ≤ N
  · let j₀ : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    rw [Finset.sum_eq_single j₀]
    · simp only [j₀, ← Category.assoc, hsplit, Category.id_comp, Category.comp_id]
    · intro k hk hne
      have hjk : j ≠ k.val := fun h => hne (Fin.ext h.symm)
      rw [← Category.assoc, hcross j k.val hjk, zero_comp]
    · simp
  · have hj' : N < j := by omega
    have hid : 𝟙 (F j) = 0 := by rw [← hsplit j, hsupport j hj', comp_zero]
    have hi : Sigma.ι F j = 0 := by
      rw [← Category.id_comp (Sigma.ι F j), hid, zero_comp]
    rw [Category.comp_id, hi]
    apply Finset.sum_eq_zero
    intro k hk
    have hjk : j ≠ k.val := by have hkn := k.isLt; omega
    rw [← Category.assoc, hcross j k.val hjk, zero_comp]

/-- Let $C$ be a preadditive category, $F_j\in C$ a family indexed by $j\in\mathbb N$, and $X\in C$.
Suppose $P=\coprod_jF_j$ exists with inclusions $\kappa_j:F_j\to P$. Let $i_j:F_j\to X$, $p_j:X\to
F_j$ be morphisms and $N\in\mathbb N$. Write $D:P\to X$ for the descent of the $i_j$ and
$V=\sum_{j=0}^{N}\kappa_j\circ p_j$. Assume $p_j\circ i_j=\operatorname{id}_{F_j}$ and $p_k\circ
i_j=0$ for $j\ne k$. Assume $\sum_{j=0}^{N}i_j\circ p_j=\operatorname{id}_X$. These maps give an
isomorphism $P\cong X$ with forward map $D$ and inverse $V$. -/
def finiteSplitCoproductIso (F : ℕ → C) [HasCoproduct F] {X : C}
    (i : ∀ j : ℕ, F j ⟶ X) (p : ∀ j : ℕ, X ⟶ F j) (N : ℕ)
    (hsplit : ∀ j : ℕ, i j ≫ p j = 𝟙 (F j))
    (hcross : ∀ j k : ℕ, j ≠ k → i j ≫ p k = 0)
    (hsum : (∑ j : Fin (N + 1), p j.val ≫ i j.val) = 𝟙 X) : (∐ F) ≅ X where
  hom := Sigma.desc i
  inv := finiteSplitCoproductInverse F p N
  hom_inv_id := desc_finiteSplitCoproductInverse F i p N hsplit hcross
    (finiteSplitCoproduct_support_of_sum F i p N hcross hsum)
  inv_hom_id := finiteSplitCoproductInverse_desc F i p N hsum

end CategoryTheory.Limits
