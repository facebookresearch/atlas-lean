/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.PrimeSeparator
import Mathlib.Util.Superscript

@[expose] public section

universe u

namespace MathlibExt.Order.BooleanAlgebra.StoneRepresentation

/-!
# Stone's representation theorem for Boolean algebras

Records the algebraic form: every Boolean algebra embeds as a bounded lattice
hom into a powerset. Complement preservation is automatic for such homs.
-/

/--
**Stone representation theorem.** Every Boolean algebra $B$ embeds in a power set algebra: there
are a set $X$ and an injective map $f$ from $B$ to the power set of $X$ such that
$f(a \sqcup b) = f(a) \cup f(b)$ and $f(a \sqcap b) = f(a) \cap f(b)$ for all $a, b \in B$,
$f(\top) = X$ and $f(\bot) = \emptyset$.

Such a map automatically preserves complements: $f(a^c) = X \setminus f(a)$ for all $a \in B$.

Source: M. H. Stone, The Theory of Representation for Boolean Algebras, Trans. Amer. Math. Soc. 40
(1936), 37–111, DOI 10.2307/1989664.
Proves `Wanted` entry `stone_representation_theorem`.
-/
theorem stone_representation_theorem
    {B : Type u} [BooleanAlgebra B] :
    ∃ (X : Type u) (f : BoundedLatticeHom B (Set X)), Function.Injective f := by
  refine ⟨{ I : Order.Ideal B // I.IsPrime },
    ⟨⟨⟨fun b => { J : { I : Order.Ideal B // I.IsPrime } | b ∉ J.1 }, ?_⟩, ?_⟩,
      ?_, ?_⟩, ?_⟩
  · intro a b
    show ({ J : { I : Order.Ideal B // I.IsPrime } | a ⊔ b ∉ J.1 } : Set _) = _ ⊔ _
    ext J
    simp only [Set.mem_ofPred_eq]
    change (a ⊔ b ∉ J.1) ↔ (a ∉ J.1 ∨ b ∉ J.1)
    rw [Order.Ideal.sup_mem_iff]
    by_cases ha : a ∈ J.1 <;> simp [ha]
  · intro a b
    change ({ J : { I : Order.Ideal B // I.IsPrime } | a ⊓ b ∉ J.1 } : Set _) = _ ⊓ _
    ext J
    simp only [Set.mem_ofPred_eq]
    change (a ⊓ b ∉ J.1) ↔ (a ∉ J.1 ∧ b ∉ J.1)
    constructor
    · intro h
      refine ⟨?_, ?_⟩ <;> intro hm <;> apply h
      · exact J.1.lower inf_le_left hm
      · exact J.1.lower inf_le_right hm
    · intro h hm
      rcases Order.Ideal.IsPrime.mem_or_mem J.2 hm with h1 | h1
      · exact h.1 h1
      · exact h.2 h1
  · change ({ J : { I : Order.Ideal B // I.IsPrime } | (⊤ : B) ∉ J.1 } : Set _) = ⊤
    ext J
    simp only [Set.mem_ofPred_eq]
    change (⊤ : B) ∉ J.1 ↔ True
    exact iff_true_intro (Order.Ideal.isProper_iff_top_notMem.mp J.2.toIsProper)
  · change ({ J : { I : Order.Ideal B // I.IsPrime } | (⊥ : B) ∉ J.1 } : Set _) = ⊥
    ext J
    simp only [Set.mem_ofPred_eq, Set.bot_eq_empty, Set.notMem_empty]
    exact ⟨fun h => h (Order.Ideal.bot_mem _), fun h => h.elim⟩
  · intro a b hab
    have le_of_subset (x y : B)
        (hxy : { J : { I : Order.Ideal B // I.IsPrime } | x ∉ J.1 } ⊆ { J | y ∉ J.1 }) :
        x ≤ y := by
      by_contra h
      obtain ⟨M, hM, hy, hd⟩ :=
        DistribLattice.prime_ideal_of_disjoint_filter_ideal
          (F := Order.PFilter.principal x) (I := Order.Ideal.principal y)
          (Set.disjoint_left.mpr fun _ hx hy => h (le_trans hx hy))
      have hx : x ∉ M := hd.notMem_of_mem_left (Order.PFilter.mem_principal.mpr le_rfl)
      exact @hxy ⟨M, hM⟩ hx (Order.Ideal.principal_le_iff.mp hy)
    exact le_antisymm (le_of_subset a b hab.le) (le_of_subset b a hab.ge)

end MathlibExt.Order.BooleanAlgebra.StoneRepresentation
