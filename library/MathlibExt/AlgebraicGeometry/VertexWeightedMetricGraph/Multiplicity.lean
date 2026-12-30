/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Counting representatives in finitely many charts

Cardinal-valued fiber counts avoid a finiteness hypothesis before it has been proved.
A coordinate map is bijective precisely when each count equals one. Counts add under
disjoint sums of coordinate types and do not change under reparametrization.
-/

@[expose] public noncomputable section
namespace WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph

/-- **Fiber multiplicity.** The multiplicity of a point is the cardinality of its preimage. -/
def multiplicity {A X : Type} (f : A → X) (x : X) : Cardinal := Cardinal.mk {a // f a = x}

namespace multiplicity
variable {A B X : Type}

/-- **Bijectivity criterion.** A map is bijective exactly when all of its fiber counts equal one. -/
theorem one_iff {f : A → X} : (∀ x, multiplicity f x = 1) ↔ Function.Bijective f := by
  rw [Function.bijective_iff_existsUnique]
  simp only [multiplicity, Cardinal.eq_one_iff_unique, ← unique_iff_subsingleton_and_nonempty,
    unique_subtype_iff_existsUnique]

/-- **Coordinate equivalence.** Equivalent coordinate spaces with compatible evaluation
maps yield the same fiber counts. -/
theorem congr (f : A → X) (g : B → X) (e : A ≃ B) (h : ∀ a, f a = g (e a)) (x : X) :
    multiplicity f x = multiplicity g x := Cardinal.mk_congr (e.subtypeEquiv fun a => by rw [h a])

/-- **Binary sum of charts.** Evaluating a disjoint sum of domains adds their multiplicities. -/
theorem sumElim (f : A → X) (g : B → X) (x : X) :
    multiplicity (Sum.elim f g) x = multiplicity f x + multiplicity g x := by
  unfold multiplicity
  rw [Cardinal.mk_congr Equiv.subtypeSum, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  rfl

private def splitIndex {n : ℕ} (D : Fin (n + 1) → Type) :
    (D 0 ⊕ (Σ i : Fin n, D i.succ)) ≃ (Σ i, D i) where
  toFun := Sum.elim (Sigma.mk 0) fun ⟨i,t⟩ => ⟨i.succ,t⟩
  invFun := fun ⟨i,t⟩ => Fin.cases (motive := fun k => D k → _) Sum.inl
    (fun j s => .inr ⟨j,s⟩) i t
  left_inv := by rintro (s | ⟨i,s⟩) <;> rfl
  right_inv := by rintro ⟨i,s⟩; induction i using Fin.cases <;> rfl

private theorem card_sigma {n : ℕ} (D : Fin n → Type) :
    Cardinal.mk (Σ i, D i) = ∑ i, Cardinal.mk (D i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Cardinal.mk_congr (splitIndex D), Cardinal.mk_sum, Fin.sum_univ_succ, ← ih]
    simp

/-- **Indexed sum of charts.** The fiber count for a finite family of parametrizations
is the sum of the individual counts. -/
theorem sigma {n : ℕ} {D : Fin n → Type} (f : (i : Fin n) → D i → X) (x : X) :
    multiplicity (fun p : Sigma D => f p.1 p.2) x = ∑ i, multiplicity (f i) x := by
  let e : {p : Sigma D // f p.1 p.2 = x} ≃ (Σ i, {t : D i // f i t = x}) := {
    toFun := fun ⟨⟨i,t⟩,h⟩ => ⟨i,⟨t,h⟩⟩
    invFun := fun ⟨i,t,h⟩ => ⟨⟨i,t⟩,h⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact (Cardinal.mk_congr e).trans (card_sigma _)

/-- **Multiplicity of a single mark.** A constant map from a one-point domain contributes
one representative at its value and none elsewhere. -/
theorem unit_const [DecidableEq X] (v x : X) :
    multiplicity (fun _ : Unit => v) x = if v = x then 1 else 0 := by
  by_cases h : v = x
  · rw [ite_eq_left h]
    let ne : Nonempty {u : Unit // v = x} := ⟨⟨(), h⟩⟩
    exact Cardinal.mk_eq_one _
  · rw [ite_eq_right h]
    exact Cardinal.mk_eq_zero_iff.mpr ⟨fun u => h u.property⟩

/-- **Counting a finite list of marks.** The fiber count of an indexed vertex list is the
sum of its indicators of equality with the target point. -/
theorem marks {n : ℕ} (f : Fin n → X) (x : X) [DecidableEq X] :
    multiplicity f x = ∑ i, if f i = x then 1 else 0 := by
  calc
    multiplicity f x = multiplicity (fun p : (Σ _ : Fin n, Unit) => f p.1) x :=
      congr f (fun p : (Σ _ : Fin n, Unit) => f p.1) (Equiv.sigmaUnique _ _).symm (fun _ => rfl) x
    _ = _ := by simpa only [unit_const] using sigma (fun i (_ : Unit) => f i) x

end multiplicity
end WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph
