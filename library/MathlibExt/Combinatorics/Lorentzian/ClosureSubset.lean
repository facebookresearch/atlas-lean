/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Lorentzian.StrictHodgeRiemann
public import MathlibExt.Combinatorics.Lorentzian.RayleighSupport

/-!
# Limits of strictly Lorentzian polynomials are Lorentzian

One inclusion of Brändén and Huh, *Lorentzian polynomials*, Ann. of Math. 192 (2020),
Theorem 2.25: `closure (Ŀ n d) ⊆ L n d`. A limit of strictly Lorentzian polynomials is
`2 (1 - 1 / d)`-Rayleigh (Proposition 2.19; for `d = 0`, Lean's `1 / 0 = 0` makes the constant
`2`), so its coefficients are nonnegative and its support is M-convex (Theorem 2.23, for the
directional form `IsRayleigh` of the `c`-Rayleigh property); its partial derivatives are again
limits of strictly Lorentzian polynomials, and in degree at most two it is stable.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Lorentzian

set_option autoImplicit false

open MvPolynomial Matrix
open MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials

variable {n : ℕ}

/-- The partial derivative `∂ᵢ : H n (d + 1) → H n d` as a linear map. -/
private noncomputable def pderivH (i : Fin n) (d : ℕ) : H n (d + 1) →ₗ[ℝ] H n d where
  toFun f := ⟨pderiv i f.1, f.isHomogeneous.pderiv⟩
  map_add' f g := Subtype.ext <| by
    change pderiv i (f.1 + g.1) = pderiv i f.1 + pderiv i g.1
    exact map_add _ _ _
  map_smul' c f := Subtype.ext <| by
    change pderiv i (c • f.1) = c • pderiv i f.1
    exact (pderiv i).map_smul c f.1

@[simp]
private theorem pderivH_apply_val (i : Fin n) (d : ℕ) (f : H n (d + 1)) :
    (pderivH i d f).1 = pderiv i f.1 :=
  rfl

private theorem continuous_pderivH (i : Fin n) (d : ℕ) : Continuous (pderivH i d) :=
  IsModuleTopology.continuous_of_linearMap (pderivH i d)

/-- Partial derivatives of limits of strictly Lorentzian polynomials of degree at least three are
limits of strictly Lorentzian polynomials. -/
private theorem pderivH_mem_closure_strict {d : ℕ} {f : H n (d + 3)}
    (hf : f ∈ closure (Ŀ n (d + 3)))
    (i : Fin n) : pderivH i (d + 2) f ∈ closure (Ŀ n (d + 2)) :=
  map_mem_closure (continuous_pderivH i _) hf fun _ hg => pderiv_mem_strict hg i

theorem continuous_hessian : Continuous fun f : H n 2 => f.hessian := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  by_cases hij : i = j
  · simp only [H.hessian, hij, ite_true]
    exact continuous_const.mul (continuous_linearMap_val (lcoeff ℝ (Finsupp.single j 2)))
  · simp only [H.hessian, hij, ite_false]
    exact continuous_linearMap_val (lcoeff ℝ (Finsupp.single i 1 + Finsupp.single j 1))

/-- **Limits of strictly Lorentzian polynomials are Lorentzian** (Brändén and Huh, *Lorentzian
polynomials*, Ann. of Math. 192 (2020), Theorem 2.25, the inclusion of the closure of
`Ŀ n d` in `L n d`, which holds for every `n` and `d`). -/
theorem closure_strict_subset_L : ∀ d : ℕ, closure (Ŀ n d) ⊆ L n d
  | 0 => fun f hf =>
    ⟨isStable_of_isHomogeneous_zero f.isHomogeneous, (isRayleigh_of_mem_closure_strict hf).1⟩
  | 1 => fun f hf =>
    ⟨isStable_of_isHomogeneous_one f.isHomogeneous (isRayleigh_of_mem_closure_strict hf).1,
      (isRayleigh_of_mem_closure_strict hf).1⟩
  | 2 => fun f hf => by
    refine (mem_L_two_iff f).2 ⟨(isRayleigh_of_mem_closure_strict hf).1, ?_⟩
    have hsub : Ŀ n 2 ⊆ {g : H n 2 | AtMostOnePos g.hessian} := fun g hg => by
      obtain ⟨-, u, hu⟩ := (mem_strict_two_iff g).1 hg
      exact hu.atMostOnePos (hessian_isSymm g)
    exact closure_minimal hsub (isClosed_atMostOnePos.preimage continuous_hessian) hf
  | d + 3 => fun f hf =>
    ⟨⟨isMConvex_support_of_isRayleigh f.isHomogeneous (isRayleigh_of_mem_closure_strict hf),
        (isRayleigh_of_mem_closure_strict hf).1⟩,
      fun i => closure_strict_subset_L (d + 2) (pderivH_mem_closure_strict hf i)⟩

end MathlibExt.Combinatorics.Lorentzian
