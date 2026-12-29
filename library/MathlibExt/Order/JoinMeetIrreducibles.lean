/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Birkhoff

/-!
# Join- and meet-irreducibles of a finite distributive lattice

For a nonempty finite distributive lattice, Birkhoff's representation identifies each element
with the lower set of join-irreducibles below it. Taking complements gives upper sets ordered
by reverse inclusion. Their meet-irreducibles are precisely the principal upper sets.
We handle the empty lattice separately.
-/

namespace OrderIso

-- Restrict an order isomorphism to the meet-irreducibles on each side.
private def infIrredCongr {A B : Type*} [SemilatticeInf A] [SemilatticeInf B] (e : A ≃o B) :
    {a : A // InfIrred a} ≃o {b : B // InfIrred b} where
  toEquiv := e.toEquiv.subtypeEquiv fun a ↦ by
    change InfIrred a ↔ InfIrred (e a)
    simp only [InfIrred, e.isMax_apply, e.surjective.forall, ← e.map_inf, e.injective.eq_iff]
  map_rel_iff' := e.le_iff_le

/-- Let $L$ be a finite distributive lattice. A join-irreducible element is not minimal and
can equal a binary join only if it equals one of the two terms. Dually, a meet-irreducible
element is not maximal and can equal a binary meet only if it equals one of the two terms.

With the orders inherited from $L$, there is an order isomorphism $e$ from the join-irreducibles
to the meet-irreducibles such that for every join-irreducible $j$ and every $x \in L$,
$x \le e(j)$ if and only if $j \nleq x$. Thus $e(j)$ is the greatest element of $L$ not above
$j$. If $L$ is empty or has just one element, both subposets are empty.

Source: B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed.,
Cambridge University Press, 2002 (Chapter 5). -/
public theorem exists_supIrred_infIrred (L : Type*) [DistribLattice L] [Finite L] :
    ∃ e : {j : L // SupIrred j} ≃o {m : L // InfIrred m},
      ∀ (j : {j : L // SupIrred j}) (x : L), x ≤ (e j).val ↔ ¬ j.val ≤ x := by
  classical
  rcases isEmpty_or_nonempty L with h | h
  · exact ⟨OrderIso.ofIsEmpty _ _, fun j ↦ isEmptyElim j⟩
  let := Fintype.ofFinite L
  let := Fintype.toOrderBot L
  -- Under this representation, membership of j in f x means that j is not below x.
  let f : L ≃o UpperSet {j : L // SupIrred j} :=
    OrderIso.lowerSetSupIrred.trans upperSetIsoLowerSet.symm
  refine ⟨OrderIso.infIrredUpperSet.trans (infIrredCongr f.symm), fun j x ↦ ?_⟩
  change x ≤ f.symm (UpperSet.Ici j) ↔ _
  rw [f.le_symm_apply, UpperSet.le_Ici]
  rfl

end OrderIso
