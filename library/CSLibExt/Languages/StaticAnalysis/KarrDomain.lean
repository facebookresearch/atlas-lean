/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Matrix.Echelon.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Karr's affine-equality abstract domain

Karr's domain $\mathrm{Aff}(\mathbb K^n)$ abstracts sets of vectors of $\mathbb K^n$ by the
solution sets of systems of linear equations $Ax = b$, together with the empty set. Over a field
these are exactly the affine subspaces of $\mathbb K^n$, Mathlib's `AffineSubspace`, whose least
element is the empty subspace. The affine span and the inclusion form Mathlib's Galois insertion
`AffineSubspace.gi`; meet is intersection, computed by stacking the two systems, and join is the
affine span of the union.

## Main definitions

* `Cslib.StaticAnalysis.karrDomain`: the domain $\mathrm{Aff}(\mathbb K^n)$ as a set of subsets
  of $\mathbb K^n$.

## Main results

* `karrDomain_eq_range_coe`: over a field, the elements of the domain are exactly the affine
  subspaces of $\mathbb K^n$.
* `empty_mem_karrDomain_and_univ_mem`: the empty set and $\mathbb K^n$ belong to the domain.
* `galoisInsertion_affineSpan`: the Galois insertion, the bottom element, meet and join.
* `setOf_mulVec_eq_inter_setOf_mulVec`: the intersection of two solution sets is the solution
  set of the stacked system.
* `setOf_mulVec_eq_empty_iff_isLeadingEntry_last`: a system whose augmented matrix is in reduced
  row echelon form has no solution exactly when some row is $[0 \cdots 0 \mid 1]$.

## References

* [M. Karr, *Affine relationships among variables of a program* (Acta Informatica 6(2), 1976,
  Sections 2–3) (not read; unverified)][karr1976affine]
* [M. Müller-Olm and H. Seidl, *A note on Karr's algorithm* (ICALP 2004, LNCS 3142, Section 2)
  (not read; unverified)][mullerolm2004karr]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.StaticAnalysis

open Matrix

/-- **Karr affine-equality abstract domain.** Let $\mathbb K$ be a field (primarily
$\mathbb K = \mathbb Q$) and $n \in \mathbb N$. The Karr affine-equality domain
$\mathrm{Aff}(\mathbb K^n)$ is the set of subsets of $\mathbb K^n$ consisting of the empty set
together with the solution sets $\{x \in \mathbb K^n \mid Ax = b\}$ of the systems of linear
equations with $m \in \mathbb N$, $A \in \mathbb K^{m \times n}$ and $b \in \mathbb K^m$ that have
a solution:

$$\mathrm{Aff}(\mathbb K^n) = \{\emptyset\} \cup \bigl\{\{x \mid Ax = b\} \bigm| m \in \mathbb N,\
A \in \mathbb K^{m \times n},\ b \in \mathbb K^m,\ \exists x,\ Ax = b\bigr\}.$$

It is ordered by inclusion. The definition does not require $\mathbb K$ to be a field: it makes
sense over any semiring.

Source: over a field, this is the domain of [M. Karr, *Affine relationships among variables of a
program* (Acta Informatica 6(2), 1976, Sections 2–3) (not read; unverified)][karr1976affine]
and [M. Müller-Olm and H. Seidl, *A note on Karr's algorithm* (ICALP 2004, LNCS 3142,
Section 2) (not read; unverified)][mullerolm2004karr], as the page attributes; the generalization
to semirings is derived here. -/
def karrDomain (𝕂 : Type*) [NonUnitalNonAssocSemiring 𝕂] (n : ℕ) : Set (Set (Fin n → 𝕂)) :=
  {∅} ∪ {S | ∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) 𝕂) (b : Fin m → 𝕂),
    S = {x | A *ᵥ x = b} ∧ S.Nonempty}

variable {𝕂 : Type*} {n : ℕ}

/-- **The bottom and top of Karr's domain.** Let $\mathbb K$ be a semiring and $n \in \mathbb N$.
The empty set and the whole space $\mathbb K^n$ belong to the Karr affine-equality domain
$\mathrm{Aff}(\mathbb K^n)$.

Source: derived here. -/
theorem empty_mem_karrDomain_and_univ_mem [NonUnitalNonAssocSemiring 𝕂] :
    ∅ ∈ karrDomain 𝕂 n ∧ Set.univ ∈ karrDomain 𝕂 n := by
  refine ⟨Or.inl rfl, Or.inr ⟨0, 0, 0, ?_, Set.univ_nonempty⟩⟩
  ext x
  simp

/-- **Karr's domain consists of the affine subspaces.** Let $\mathbb K$ be a field and
$n \in \mathbb N$. A subset of $\mathbb K^n$ belongs to the Karr affine-equality domain
$\mathrm{Aff}(\mathbb K^n)$, that is, it is empty or the nonempty solution set of a system of
linear equations $Ax = b$, if and only if it is an affine subspace of $\mathbb K^n$, the empty
affine subspace included.

Source: derived here. -/
theorem karrDomain_eq_range_coe [Field 𝕂] :
    karrDomain 𝕂 n = Set.range ((↑) : AffineSubspace 𝕂 (Fin n → 𝕂) → Set (Fin n → 𝕂)) := by
  ext S
  constructor
  · rintro (hS | ⟨m, A, b, rfl, x₀, hx₀⟩)
    · exact ⟨⊥, by rw [AffineSubspace.bot_coe, hS]⟩
    · -- A nonempty solution set is `x₀ + ker A`.
      refine ⟨AffineSubspace.mk' x₀ (LinearMap.ker (Matrix.mulVecLin A)), ?_⟩
      ext x
      simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker,
        Matrix.mulVecLin_apply, Matrix.mulVec_sub, Set.mem_ofPred_eq]
      rw [Set.mem_ofPred_eq] at hx₀
      rw [hx₀, sub_eq_zero]
  · rintro ⟨s, rfl⟩
    rcases (s : Set (Fin n → 𝕂)).eq_empty_or_nonempty with hs | ⟨p, hp⟩
    · exact Or.inl hs
    -- The direction is the kernel of the quotient map, written in coordinates.
    refine Or.inr ⟨Module.finrank 𝕂 ((Fin n → 𝕂) ⧸ s.direction),
      LinearMap.toMatrix' ((Module.finBasis 𝕂 ((Fin n → 𝕂) ⧸ s.direction)).equivFun.toLinearMap ∘ₗ
        s.direction.mkQ),
      (Module.finBasis 𝕂 ((Fin n → 𝕂) ⧸ s.direction)).equivFun (s.direction.mkQ p), ?_, p, hp⟩
    ext x
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq, LinearMap.toMatrix'_mulVec,
      LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, EmbeddingLike.apply_eq_iff_eq,
      Submodule.mkQ_apply, Submodule.Quotient.eq]
    rw [← vsub_eq_sub, AffineSubspace.vsub_right_mem_direction_iff_mem hp]

/-- **Galois insertion, meet and join of Karr's domain.** Let $\mathbb K$ be a field and
$n \in \mathbb N$, and view the elements of the Karr affine-equality domain as the affine subspaces
of $\mathbb K^n$, the empty one included, ordered by inclusion. The abstraction
$\alpha(S) = \operatorname{aff}(S)$, the affine span of a subset $S \subseteq \mathbb K^n$, and the
concretization $\gamma(V) = V$ form a Galois insertion: $\operatorname{aff}(S) \subseteq V$ if and
only if $S \subseteq V$, and $\operatorname{aff}(V) = V$ for every affine subspace $V$. Moreover
$\operatorname{aff}(\emptyset) = \emptyset$, the meet of two affine subspaces is their
intersection $V_1 \cap V_2$, and their join is $\operatorname{aff}(V_1 \cup V_2)$.

This is Mathlib's `AffineSubspace.gi`, `AffineSubspace.span_empty` and `AffineSubspace.coe_inf`,
with `AffineSubspace.span_union` and `AffineSubspace.affineSpan_coe` for the join, specialized to
$\mathbb K^n$.

Source: derived here. -/
theorem galoisInsertion_affineSpan [Field 𝕂] :
    (GaloisConnection (affineSpan 𝕂)
        ((↑) : AffineSubspace 𝕂 (Fin n → 𝕂) → Set (Fin n → 𝕂)) ∧
      ∀ V : AffineSubspace 𝕂 (Fin n → 𝕂), affineSpan 𝕂 (V : Set (Fin n → 𝕂)) = V) ∧
      affineSpan 𝕂 (∅ : Set (Fin n → 𝕂)) = ⊥ ∧
      (∀ V₁ V₂ : AffineSubspace 𝕂 (Fin n → 𝕂),
        ((V₁ ⊓ V₂ : AffineSubspace 𝕂 (Fin n → 𝕂)) : Set (Fin n → 𝕂)) = (V₁ : Set _) ∩ V₂) ∧
      ∀ V₁ V₂ : AffineSubspace 𝕂 (Fin n → 𝕂), V₁ ⊔ V₂ = affineSpan 𝕂 ((V₁ : Set _) ∪ V₂) := by
  refine ⟨⟨(AffineSubspace.gi 𝕂 (Fin n → 𝕂) (Fin n → 𝕂)).gc, AffineSubspace.affineSpan_coe⟩,
    AffineSubspace.span_empty 𝕂 _ _, fun V₁ V₂ => AffineSubspace.coe_inf V₁ V₂, fun V₁ V₂ => ?_⟩
  rw [AffineSubspace.span_union, AffineSubspace.affineSpan_coe, AffineSubspace.affineSpan_coe]

/-- **Meet by stacking equations.** Let $\mathbb K$ be a semiring, let $A$ be an
$m_1 \times n$ and $C$ an $m_2 \times n$ matrix over $\mathbb K$, and let $b \in \mathbb K^{m_1}$
and $d \in \mathbb K^{m_2}$. The intersection of the solution sets of $Ax = b$ and $Cx = d$ is the
solution set of the stacked system
$\begin{bmatrix} A \\ C \end{bmatrix} x = \begin{bmatrix} b \\ d \end{bmatrix}$.

Source: derived here. -/
theorem setOf_mulVec_eq_inter_setOf_mulVec [NonUnitalNonAssocSemiring 𝕂] {m₁ m₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n) 𝕂) (C : Matrix (Fin m₂) (Fin n) 𝕂) (b : Fin m₁ → 𝕂)
    (d : Fin m₂ → 𝕂) :
    {x | fromRows A C *ᵥ x = Sum.elim b d} = {x | A *ᵥ x = b} ∩ {x | C *ᵥ x = d} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩
  · rintro ⟨h₁, h₂⟩
    funext i
    rcases i with i | i
    · exact congrFun h₁ i
    · exact congrFun h₂ i

/-- **Inconsistent rows.** Let $\mathbb K$ be a field and let $M = [A \mid b]$ be an
$m \times (n + 1)$ augmented matrix over $\mathbb K$ in reduced row echelon form, with
$A \in \mathbb K^{m \times n}$ its first $n$ columns and $b \in \mathbb K^m$ its last column. Then
the system $Ax = b$ has no solution if and only if some row of $M$ has its leading entry in the
last column, that is, some row of $M$ is $[0 \cdots 0 \mid 1]$.

Source: derived here. -/
theorem setOf_mulVec_eq_empty_iff_isLeadingEntry_last [Field 𝕂] {m : ℕ}
    (M : Matrix (Fin m) (Fin (n + 1)) 𝕂) (hM : M.IsReducedRowEchelon) :
    {x | M.submatrix id Fin.castSucc *ᵥ x = M.col (Fin.last n)} = ∅ ↔
      ∃ i, M.IsLeadingEntry i (Fin.last n) := by
  classical
  constructor
  · -- Without a pivot in the last column, the pivot variables solve the system.
    intro h
    by_contra hno
    push Not at hno
    let x : Fin n → 𝕂 := fun j =>
      if hj : ∃ k, M.IsLeadingEntry k (Fin.castSucc j) then M hj.choose (Fin.last n) else 0
    refine (Set.eq_empty_iff_forall_notMem.1 h) x ?_
    funext i
    simp only [mulVec, dotProduct, submatrix_apply, id_eq, col_apply]
    by_cases hrow : M i = 0
    · simp [hrow]
    obtain ⟨c, hc⟩ := (row_ne_zero_iff_exists_isLeadingEntry (A := M)).1 hrow
    have hclast : c ≠ Fin.last n := fun hcl => hno i (hcl ▸ hc)
    obtain ⟨j₀, rfl⟩ := Fin.eq_castSucc_of_ne_last hclast
    rw [Finset.sum_eq_single j₀]
    · have hex : ∃ k, M.IsLeadingEntry k (Fin.castSucc j₀) := ⟨i, hc⟩
      have hk : hex.choose = i := by
        by_contra hne
        have h0 := hM.eq_zero_of_ne_of_isLeadingEntry (Ne.symm hne) hex.choose_spec
        exact hc.2 h0
      simp [x, hex, hk, hM.eq_one hc]
    · intro j _ hj
      by_cases hex : ∃ k, M.IsLeadingEntry k (Fin.castSucc j)
      · have hki : hex.choose ≠ i := by
          intro hki
          rw [← hki] at hc
          exact hj (Fin.castSucc_injective _ (hex.choose_spec.unique hc))
        rw [hM.eq_zero_of_ne_of_isLeadingEntry (Ne.symm hki) hex.choose_spec, zero_mul]
      · simp [x, hex]
    · simp
  · -- A row `[0 ⋯ 0 | 1]` reads `0 = 1`.
    rintro ⟨i, hi⟩
    refine Set.eq_empty_iff_forall_notMem.2 fun x hx => hi.2 ?_
    have hxi := congrFun hx i
    simp only [mulVec, dotProduct, submatrix_apply, id_eq, col_apply] at hxi
    rw [← hxi]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hi.1 _ (Fin.castSucc_lt_last j), zero_mul]

end Cslib.StaticAnalysis
