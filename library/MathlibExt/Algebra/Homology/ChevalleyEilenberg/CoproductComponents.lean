/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.Exterior
public import MathlibExt.LinearAlgebra.ExteriorPower.Projection
public import MathlibExt.LinearAlgebra.ExteriorAlgebra.CoalgebraGrading

/-!
# Homogeneous components of the exterior coproduct

For a Lie algebra over a commutative ring, project the exterior primitive coproduct to two
specified degrees. The components vanish unless the degrees sum to the source degree. Their
finite sum reconstructs the coproduct, and each component is natural in the Lie algebra.
The homogeneous projection also intertwines the Chevalley–Eilenberg boundary with the
differential on adjacent exterior degrees.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

universe u v w

namespace ChevalleyEilenberg

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]

local notation "E" => ExteriorAlgebra R L
local notation "Δ" => ExteriorAlgebra.coproduct R L
local notation "π" => exteriorPower.projection R L

/-- Let R be a commutative ring and L an R-Lie algebra.
Put E=ExteriorAlgebra_R(L), let ∂ be its Chevalley–Eilenberg
boundary, Δ its primitive coproduct and γ its grade involution.
Write π_p:E→Λ_R^pL for the homogeneous projection and
d_p:Λ_R^{p+1}L→Λ_R^pL for the restricted boundary.
Homogeneous projection intertwines the boundary:
π_p(∂a)=d_p(π_{p+1}a) for every a∈E. -/
theorem projection_boundary (p : ℕ) (a : E) :
    π p (boundary R L a) = differential R L p (π (p + 1) a) := by
  have h : (π p).comp (boundary R L) = (differential R L p).comp (π (p + 1)) := by
    apply ExteriorAlgebra.lhom_ext
    intro k
    apply AlternatingMap.ext
    intro v
    cases k with
    | zero =>
        have hzero : (0 : ℕ) ≠ p + 1 := fun hzero => Nat.succ_ne_zero p hzero.symm
        change π p (boundary R L (ExteriorAlgebra.ιMulti R 0 v)) =
          differential R L p (π (p + 1) (ExteriorAlgebra.ιMulti R 0 v))
        rw [exteriorPower.projection_ιMulti_ne R L (p + 1) 0 hzero,
          map_zero, ExteriorAlgebra.ιMulti_zero_apply, boundary_one, map_zero]
    | succ k =>
        change π p (boundary R L (ExteriorAlgebra.ιMulti R (k + 1) v)) =
          differential R L p (π (p + 1) (ExteriorAlgebra.ιMulti R (k + 1) v))
        by_cases hk : k = p
        · subst k
          rw [exteriorPower.projection_ιMulti_self]
          change π p (differential R L p (exteriorPower.ιMulti R (p + 1) v) : E) =
            differential R L p (exteriorPower.ιMulti R (p + 1) v)
          exact exteriorPower.projection_subtype_apply R L p _
        · have hsucc : k + 1 ≠ p + 1 := fun hsucc => hk (Nat.succ.inj hsucc)
          rw [exteriorPower.projection_ιMulti_ne R L (p + 1) (k + 1) hsucc, map_zero]
          have ha : boundary R L (ExteriorAlgebra.ιMulti R (k + 1) v) ∈ ⋀[R]^k L := by
            simpa only [Nat.add_sub_cancel] using boundary_mem_exteriorPower R L (k + 1)
              (ExteriorAlgebra.ιMulti R (k + 1) v)
              (ExteriorAlgebra.ιMulti_range R (k + 1) ⟨v, rfl⟩)
          exact LinearMap.congr_fun (exteriorPower.projection_comp_subtype_ne R L p k hk)
            ⟨_, ha⟩
  exact LinearMap.congr_fun h a

/-- Let R be a commutative ring and L an R-Lie algebra.
Put E=ExteriorAlgebra_R(L), let ∂ be its Chevalley–Eilenberg
boundary, Δ its primitive coproduct and γ its grade involution.
Write π_p:E→Λ_R^pL for the homogeneous projection and
d_p:Λ_R^{p+1}L→Λ_R^pL for the restricted boundary.
Applying (π_p⊗π_q)Δ to the n-fold exterior word gives
an alternating R-multilinear map L^n→Λ_R^pL⊗Λ_R^qL. -/
def coproductComponentAlternating (n p q : ℕ) :
    L [⋀^Fin n]→ₗ[R] ((⋀[R]^p L) ⊗[R] (⋀[R]^q L)) :=
  ((TensorProduct.map (π p) (π q)).comp Δ).compAlternatingMap
    (ExteriorAlgebra.ιMulti R n)

/-- Let R be a commutative ring and L an R-Lie algebra.
Put E=ExteriorAlgebra_R(L), let ∂ be its Chevalley–Eilenberg
boundary, Δ its primitive coproduct and γ its grade involution.
Write π_p:E→Λ_R^pL for the homogeneous projection and
d_p:Λ_R^{p+1}L→Λ_R^pL for the restricted boundary.
The R-linear coproduct component c_{n;p,q}:Λ_R^nL→
Λ_R^pL⊗Λ_R^qL is the descent of that alternating word map. -/
def coproductComponent (n p q : ℕ) :
    (⋀[R]^n L) →ₗ[R] ((⋀[R]^p L) ⊗[R] (⋀[R]^q L)) :=
  exteriorPower.alternatingMapLinearEquiv (R := R) (n := n) (M := L)
    (N := ((⋀[R]^p L) ⊗[R] (⋀[R]^q L))) (coproductComponentAlternating R L n p q)

/-- Let R be a commutative ring and L an R-Lie algebra.
Put E=ExteriorAlgebra_R(L), let ∂ be its Chevalley–Eilenberg
boundary, Δ its primitive coproduct and γ its grade involution.
Write π_p:E→Λ_R^pL for the homogeneous projection and
d_p:Λ_R^{p+1}L→Λ_R^pL for the restricted boundary.
For a∈Λ_R^nL, the component has value
c_{n;p,q}(a)=(π_p⊗π_q)Δ(a), after including a into E. -/
theorem coproductComponent_apply (n p q : ℕ) (a : ⋀[R]^n L) :
    coproductComponent R L n p q a = TensorProduct.map (π p) (π q) (Δ (a : E)) := by
  have h : coproductComponent R L n p q =
      (TensorProduct.map (π p) (π q)).comp ((ExteriorAlgebra.coproduct R L).comp (⋀[R]^n
        L).subtype) := by
    apply exteriorPower.linearMap_ext (R := R) (n := n) (M := L)
      (N := ((⋀[R]^p L) ⊗[R] (⋀[R]^q L)))
    apply AlternatingMap.ext
    intro v
    simp only [coproductComponent, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      coproductComponentAlternating, LinearMap.compAlternatingMap_apply,
      LinearMap.comp_apply, Submodule.subtype_apply, exteriorPower.ιMulti_apply_coe]
  exact LinearMap.congr_fun h a

/-- Let R be a commutative ring and L an R-Lie algebra.
Put E=ExteriorAlgebra_R(L), let ∂ be its Chevalley–Eilenberg
boundary, Δ its primitive coproduct and γ its grade involution.
Write π_p:E→Λ_R^pL for the homogeneous projection and
d_p:Λ_R^{p+1}L→Λ_R^pL for the restricted boundary.
If p+q≠n, the component c_{n;p,q}:Λ_R^nL→Λ_R^pL⊗Λ_R^qL
is zero. -/
theorem coproductComponent_eq_zero_of_ne (n p q : ℕ) (hpq : p + q ≠ n) :
    coproductComponent R L n p q = 0 := by
  apply LinearMap.ext
  intro a
  rw [coproductComponent_apply]
  exact ExteriorAlgebra.projection_tensor_eq_zero_of_mem_degree R L n p q hpq _
    (ExteriorAlgebra.coproduct_mem_degree R L n a a.property)

/-- Let R be a commutative ring and L an R-Lie algebra.
Put E=ExteriorAlgebra_R(L), let ∂ be its Chevalley–Eilenberg
boundary, Δ its primitive coproduct and γ its grade involution.
Write π_p:E→Λ_R^pL for the homogeneous projection and
d_p:Λ_R^{p+1}L→Λ_R^pL for the restricted boundary.
For a∈Λ_R^nL, the full coproduct is
Δa=∑_{p=0}^{n}(inclusion_p⊗inclusion_{n−p})c_{n;p,n−p}(a). -/
theorem coproduct_eq_sum_components (n : ℕ) (a : ⋀[R]^n L) :
    Δ (a : E) = ∑ p : Fin (n + 1),
      TensorProduct.map (⋀[R]^p.val L).subtype (⋀[R]^(n - p.val) L).subtype
        (coproductComponent R L n p.val (n - p.val) a) := by
  symm
  simpa only [ExteriorAlgebra.degreeTensorReconstruction, LinearMap.sum_apply,
    LinearMap.comp_apply, coproductComponent_apply] using
    ExteriorAlgebra.coproduct_degreeTensorReconstruction R L n a

section Naturality

variable {L' : Type w} [LieRing L'] [LieAlgebra R L']

/-- Let R be a commutative ring and L an R-Lie algebra.
Put E=ExteriorAlgebra_R(L), let ∂ be its Chevalley–Eilenberg
boundary, Δ its primitive coproduct and γ its grade involution.
Write π_p:E→Λ_R^pL for the homogeneous projection and
d_p:Λ_R^{p+1}L→Λ_R^pL for the restricted boundary.
For a Lie homomorphism f:L→L′ in an independent carrier universe,
c^{L′}_{n;p,q} Λ^n f=(Λ^p f⊗Λ^q f)c^L_{n;p,q}. -/
theorem coproductComponent_naturality (n p q : ℕ) (f : L →ₗ⁅R⁆ L') :
    (coproductComponent R L' n p q).comp (exteriorPower.map n f.toLinearMap) =
      (TensorProduct.map (exteriorPower.map p f.toLinearMap)
        (exteriorPower.map q f.toLinearMap)).comp (coproductComponent R L n p q) := by
  have hproj (k : ℕ) (a : E) :
      exteriorPower.projection R L' k (ExteriorAlgebra.map f.toLinearMap a) =
        exteriorPower.map k f.toLinearMap (π k a) :=
    LinearMap.congr_fun (exteriorPower.projection_naturality R L k f.toLinearMap) a
  have htensor (t : E ⊗[R] E) :
      TensorProduct.map (exteriorPower.projection R L' p) (exteriorPower.projection R L' q)
          (TensorProduct.map (ExteriorAlgebra.map f.toLinearMap).toLinearMap
            (ExteriorAlgebra.map f.toLinearMap).toLinearMap t) =
        TensorProduct.map (exteriorPower.map p f.toLinearMap) (exteriorPower.map q f.toLinearMap)
          (TensorProduct.map (π p) (π q) t) := by
    induction t using TensorProduct.inductionOn with
    | tmul a b => simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, hproj]
    | add t s ht hs => simp only [map_add, ht, hs]
  apply LinearMap.ext
  intro a
  simp only [LinearMap.comp_apply, coproductComponent_apply, exteriorPower.coe_map]
  rw [← ExteriorAlgebra.coproduct_naturality R L f.toLinearMap]
  exact htensor (Δ (a : E))

end Naturality

end ChevalleyEilenberg
