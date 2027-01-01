/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.GroupTheory.Complement
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic

/-!
# A finite-index step for p-adic matrix fields of definition

## References

* Keith Conrad, *Compact subgroups of GLₙ over the algebraic closure of ℚₚ*, p. 1.
-/

namespace Matrix.GeneralLinearGroup
open IntermediateField

/-- **A finite left transversal gives a common field of definition for matrix entries.**
Fix an algebraic closure $\overline{\mathbb Q}_p$ of $\mathbb Q_p$ and a field $F$ between them
that is finite over $\mathbb Q_p$. Let $K$ be a subgroup of $GL_n(\overline{\mathbb Q}_p)$, let
$H\le K$ be a subgroup all of whose matrix entries lie in $F$, and let $S$ be a finite left
transversal of $H$ in $K$ (each element of $K$ is uniquely $sh$ with $s\in S$, $h\in H$). Let $L$
be the field generated over $F$ by the entries of the elements of $S$. Then $L$ is finite over
$\mathbb Q_p$, and for every field $E$ between $\mathbb Q_p$ and $\overline{\mathbb Q}_p$, $L\le E$
if and only if $F\le E$ and $E$ contains every matrix entry of every element of $K$.

Source: Keith Conrad, [*Compact subgroups of the general linear group over the algebraic closure of the p-adics*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/GLnQpbar.pdf), proof of Theorem 1, p. 1, uses this finite-index enlargement with a congruence subgroup of a compact group. The minimality assertion is derived here directly from the definition of adjoining entries. -/
public theorem padic_matrix_finite_index_field_of_definition (p : ℕ) [Fact p.Prime] (n : ℕ) :
    let k := ℚ_[p]; let A := AlgebraicClosure k; let G := GL (Fin n) A
    ∀ (F : IntermediateField k A) [FiniteDimensional k F]
      (K : Subgroup G) (H : Subgroup K) (S : Finset K),
      Subgroup.IsComplement (S : Set K) (H : Set K) →
      (∀ h : H, ∀ i j, (h.val.val : Matrix (Fin n) (Fin n) A) i j ∈ F) →
      let B := Set.range (fun t : ↥S × Fin n × Fin n =>
        (t.1.val.val : Matrix (Fin n) (Fin n) A) t.2.1 t.2.2)
      let L := (adjoin F B).restrictScalars k
      FiniteDimensional k L ∧ ∀ E : IntermediateField k A,
        L ≤ E ↔ F ≤ E ∧ ∀ g : K, ∀ i j, (g.val : Matrix (Fin n) (Fin n) A) i j ∈ E := by
  classical
  intro k A G F _ K H S hS hH B L
  have finB : B.Finite := Set.finite_range _
  let : Finite B := finB.fintype.finite
  let : FiniteDimensional F (adjoin F B) := finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  change FiniteDimensional k (adjoin F B) ∧ _
  refine ⟨Module.Finite.trans F _,fun E => ?_⟩
  change (adjoin F B).restrictScalars k ≤ E ↔ _
  rw [restrictScalars_adjoin_eq_sup,sup_le_iff,adjoin_le_iff]
  constructor
  · rintro ⟨fe,bm⟩; refine ⟨fe,fun g i j => ?_⟩
    obtain ⟨⟨s,h⟩,eqn,_⟩ := hS.existsUnique g
    rw [←eqn]; change (∑ l, (s.val.val : Matrix (Fin n) (Fin n) A) i l *
      (h.val.val : Matrix (Fin n) (Fin n) A) l j) ∈ E
    exact E.sum_mem fun l _ => E.mul_mem (bm ⟨(s,i,l),rfl⟩) (fe (hH h l j))
  · rintro ⟨fe,all⟩; exact ⟨fe,by rintro _ ⟨⟨s,i,j⟩,rfl⟩; exact all s.val i j⟩

end Matrix.GeneralLinearGroup
