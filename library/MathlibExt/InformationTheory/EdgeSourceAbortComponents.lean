/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Exact bit extraction with abstention on edge sources

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9, k-sources, p. 173; deterministic extraction, p. 175. Vadhan considers
deterministic extraction from finite weak sources. The maximal accepting support and component
classification for a family of two-point sources are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.EdgeSourceAbortComponents

/-- **Fairness with abstention on every two-endpoint source.** On each edge sample
one endpoint with equal chances. The counts for the two possible emitted bits must be
equal; an edge on which neither endpoint emits a bit is admitted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9, k-sources, p. 173; deterministic extraction, p. 175. Vadhan studies weak
sources and deterministic extraction. Edge-source fairness with abstention is defined here. -/
def fair {I : Type*} (edge : I → I → Prop) (f : I → Option Bool) := ∀ i j,edge i j →
  (if f i=some true then 1 else 0)+(if f j=some true then 1 else 0)=
    (if f i=some false then 1 else 0)+(if f j=some false then 1 else 0 : ℕ)

/-- **There is one fair decoder accepting every vertex on which any fair decoder can emit.**
Label the connected components of the edge relation by any map whose equal-label pairs
are exactly its equivalence closure. An edge-fair decoder which emits at a vertex has to
emit throughout that component and color its edges oppositely. Conversely every component
with such a coloring can be accepted simultaneously, with all remaining components silent.
Thus the maximal acceptance set is pointwise optimal for any nonnegative vertex weights.
Loops, if present, force their whole component to abstain.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9, k-sources, p. 173; deterministic extraction, p. 175. Vadhan considers
deterministic extraction from weak sources. The classification of accept-or-abort behavior on
edge sources is proved here. -/
theorem maximal {I K : Type*} (edge : I → I → Prop) (tag : I → K)
    (comp : ∀ i j, tag i = tag j ↔ Relation.EqvGen edge i j) :
    let color := fun k c ↦ ∀ i j,tag i=k → edge i j → (c i : Bool)≠c j
    (∀ f : I → Option Bool,fair edge f → ∀ i,f i≠none →
      (∀ j,tag j=tag i → f j≠none) ∧ ∃ c : I → Bool,color (tag i) c) ∧
      ∃ F : I → Option Bool,fair edge F ∧ (∀ i,F i≠none ↔ ∃ c : I → Bool,color (tag i) c) ∧
        ∀ f : I → Option Bool,fair edge f → ∀ i,f i≠none → F i≠none := by
  classical
  intro color
  have localFit {x y : Option Bool} :
      ((if x=some true then 1 else 0)+(if y=some true then 1 else 0)=
        (if x=some false then 1 else 0)+(if y=some false then 1 else 0 : ℕ)) ↔
      (x=none ∧ y=none) ∨ ∃ b : Bool,x=some b ∧ y=some (!b) := by
    cases x with
    | none => cases y with | none => decide | some b => cases b <;> decide
    | some a => cases y with | none => cases a <;> decide | some b => cases a <;> cases b <;> decide
  have force f (fit : fair edge f) i (live : f i≠none) :
      (∀ j,tag j=tag i → f j≠none) ∧ ∃ c : I → Bool,color (tag i) c := by
    have same a b (rel : Relation.EqvGen edge a b) : f a=none ↔ f b=none := by
      induction rel with
      | rel a b h => rcases localFit.mp (fit a b h) with h|⟨s,u,v⟩ <;> simp_all
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h k => exact h.trans k
    have l j (h : tag j=tag i) := mt (same j i ((comp j i).mp h)).mp live
    refine ⟨l,fun j ↦ (f j).getD false,?_⟩; intro a b h e
    rcases localFit.mp (fit a b e) with z|⟨s,u,v⟩
    · exact (l a h z.1).elim
    · change (f a).getD false ≠ (f b).getD false
      rw [u,v]; cases s <;> decide
  let F := fun i ↦ if p : ∃ c : I → Bool,color (tag i) c then some (p.choose i) else none
  have emits i : F i≠none ↔ ∃ c : I → Bool,color (tag i) c := by dsimp [F]; split <;> simp_all
  refine ⟨force,F,?_,emits,fun f h i l ↦ (emits i).mpr (force f h i l).2⟩
  intro i j e; apply localFit.mpr; have t := (comp i j).mpr (Relation.EqvGen.rel _ _ e)
  dsimp only [F]; rw [t]; split
  · rename_i p; right; refine ⟨p.choose i,rfl,?_⟩; have ne := p.choose_spec i j t e
    cases a : p.choose i <;> cases b : p.choose j <;> simp_all
  · exact Or.inl ⟨rfl,rfl⟩

end MathlibExt.InformationTheory.EdgeSourceAbortComponents
