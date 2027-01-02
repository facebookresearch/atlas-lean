/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.ZassenhausConjecture.ElementaryPath
public import MathlibExt.GroupTheory.ZassenhausConjecture.EndpointExpansion
public import MathlibExt.GroupTheory.ZassenhausConjecture.ClassSums

/-!
# Passage from a certified interchange to an integral counterexample

All input to this reduction is the interchange of the two specified rational endpoints by a unit
reachable on a polynomial path. Denominators, the torsion period, and the obstructing class sum
are consequences of the concrete tables, not additional premises.
-/

namespace MathlibExt.GroupTheory.ZassenhausConjecture

open MonoidAlgebra Polynomial

/-- **An endpoint interchange suffices.** Suppose a rational group-ring unit reached by a
polynomial path from $1$ conjugates the specified seven-plane element to the nineteen-plane
element. Then $\mathbb Z[G]$ has a torsion unit not rationally conjugate to any signed basis
vector.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§7, Theorem A; polynomial-path reduction proved here)][eisele-margolis2018zassenhaus]. -/
public theorem integral_witness_of_interchange (w : (MonoidAlgebra ℚ ExampleGroup)ˣ)
    (hw : w ∈ polynomialEndpoints ExampleGroup)
    (hc : (w : MonoidAlgebra ℚ ExampleGroup) * blockTranslation firstOffset *
      (↑w⁻¹ : MonoidAlgebra ℚ ExampleGroup) = blockTranslation secondOffset) :
    ∃ x : (MonoidAlgebra ℤ ExampleGroup)ˣ, IsOfFinOrder x ∧
      ∀ (v : (MonoidAlgebra ℚ ExampleGroup)ˣ) (g : ExampleGroup) (ε : ℚ), ε = 1 ∨ ε = -1 →
        (v : MonoidAlgebra ℚ ExampleGroup) * mapRingHom ExampleGroup (Int.castRingHom ℚ)
          (x : MonoidAlgebra ℤ ExampleGroup) * (↑v⁻¹ : MonoidAlgebra ℚ ExampleGroup) ≠
            single g ε := by
  classical
  obtain ⟨W, hW₀, hW₁⟩ := hw
  have hf := isOfFinOrder_iff_pow_eq_one.mpr ⟨133, by decide, blockTranslation_pow firstOffset⟩
  have hs := isOfFinOrder_iff_pow_eq_one.mpr ⟨133, by decide, blockTranslation_pow secondOffset⟩
  obtain ⟨x, u, hx, hu⟩ := exists_integral_conjugate_of_path (by decide : Nat.Prime 7)
    (by decide : Nat.Coprime 7 19) hf.unit hs.unit (Units.isOfFinOrder_val.mp hf) W hW₀
    (by
      change ((Units.map (mapRingHom ExampleGroup (evalRingHom 1)).toMonoidHom W) * hf.unit *
        (Units.map (mapRingHom ExampleGroup (evalRingHom 1)).toMonoidHom W)⁻¹) = hs.unit
      rw [show Units.map (mapRingHom ExampleGroup (evalRingHom 1)).toMonoidHom W = w from hW₁]
      exact Units.ext hc)
    (fun g ↦ ⟨2, endpoint_denominators.1 g⟩) (fun g ↦ ⟨2, endpoint_denominators.2 g⟩)
  refine ⟨x, hx, fun v g ε hε he ↦ ?_⟩
  have he' := congrArg (fun a : MonoidAlgebra ℚ ExampleGroup ↦
    (mapDomain ConjClasses.mk a).coeff (ConjClasses.mk diagonal)) he
  rw [classSums_unitsConj, hu, Units.val_mul, Units.val_mul, classSums_unitsConj,
    show (hf.unit : MonoidAlgebra ℚ ExampleGroup) = blockTranslation firstOffset from rfl,
    first_endpoint_classSum, mapDomain_single, coeff_single, Finsupp.single_apply] at he'
  rcases hε with rfl | rfl <;> split at he' <;> contradiction

end MathlibExt.GroupTheory.ZassenhausConjecture
