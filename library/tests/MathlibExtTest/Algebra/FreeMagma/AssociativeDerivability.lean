/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.FreeMagma.AssociativeDerivability
import Mathlib.GroupTheory.Congruence.Defs

namespace AssociativeDerivabilityTest

open MathlibExt.Algebra.AssociativeDerivability

variable {k m : ℕ}

/-- Every hypothesis is derivable (A0). -/
example (hyp : Fin (m + 1) → Equation k) (i : Fin (m + 1)) : DerivableUsingAssoc hyp (hyp i) :=
  fun _ _ h0 _ _ => h0 i

/-- Every instance of the associative law is derivable (A1). -/
example (hyp : Fin (m + 1) → Equation k) (u v w : Term k) :
    DerivableUsingAssoc hyp (u * v * w, u * (v * w)) :=
  fun _ _ _ h1 _ => h1 u v w

/-- The hypotheses together with the pairs of the associative law. -/
def gen (hyp : Fin (m + 1) → Equation k) (u v : Term k) : Prop :=
  (∃ i, hyp i = (u, v)) ∨ ∃ a b c : Term k, u = a * b * c ∧ v = a * (b * c)

/-- Derivability using the associative law is membership in Mathlib's `conGen` of the hypotheses
and the pairs of the associative law: an equivalence relation compatible with the operation on
each side is a congruence. -/
theorem derivableUsingAssoc_iff_conGen (hyp : Fin (m + 1) → Equation k) (e : Equation k) :
    DerivableUsingAssoc hyp e ↔ conGen (gen hyp) e.1 e.2 := by
  constructor
  · intro h
    refine h (conGen (gen hyp))
      { refl := (conGen (gen hyp)).refl, trans := fun _ _ _ => (conGen (gen hyp)).trans,
        symm := fun _ _ => (conGen (gen hyp)).symm }
      (fun i => ?_) (fun u v w => ?_) (fun u v w huv => ?_)
    · exact (Con.conGen_le.mp le_rfl) _ _ (Or.inl ⟨i, rfl⟩)
    · exact (Con.conGen_le.mp le_rfl) _ _ (Or.inr ⟨u, v, w, rfl, rfl⟩)
    · exact ⟨(conGen (gen hyp)).mul huv ((conGen (gen hyp)).refl w),
        (conGen (gen hyp)).mul ((conGen (gen hyp)).refl w) huv⟩
  · intro h E hE h0 h1 h2
    let c : Con (Term k) :=
      { r := E
        iseqv := ⟨fun a => hE.refl a, fun hab => hE.symm _ _ hab,
          fun hab hbc => hE.trans _ _ _ hab hbc⟩
        mul' := fun {a b x y} hab hxy => hE.trans _ _ _ (h2 a b x hab).1 (h2 x y b hxy).2 }
    have hle : conGen (gen hyp) ≤ c := by
      refine Con.conGen_le.mpr ?_
      rintro u v (⟨i, hi⟩ | ⟨a, b, x, rfl, rfl⟩)
      · have := h0 i
        rw [hi] at this
        exact this
      · exact h1 a b x
    exact hle h

/-- The equation `v₀ ≈ v₁` is not derivable from `v₀ ≈ v₀`: identifying terms with the same
image in the free semigroup gives an equivalence relation with (A0)–(A2) that separates
`v₀` and `v₁`. -/
example : ¬ DerivableUsingAssoc (k := 1) (m := 0) (fun _ => (FreeMagma.of 0, FreeMagma.of 0))
    (FreeMagma.of 0, FreeMagma.of 1) := by
  intro h
  have := h (fun u v => FreeMagma.toFreeSemigroup u = FreeMagma.toFreeSemigroup v)
    { refl := fun _ => rfl, trans := fun _ _ _ => Eq.trans, symm := fun _ _ => Eq.symm }
    (fun _ => rfl) (fun u v w => by simp [mul_assoc])
    (fun u v w huv => ⟨by simp [huv], by simp [huv]⟩)
  simp only [FreeMagma.toFreeSemigroup_of] at this
  exact absurd (congrArg FreeSemigroup.head this) (by decide)

end AssociativeDerivabilityTest
