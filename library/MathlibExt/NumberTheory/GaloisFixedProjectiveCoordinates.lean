/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic

/-!
# Galois descent for homogeneous coordinates

## References

* J. S. Milne, *Elliptic Curves*, second edition, IV Corollary 1.4.
-/

namespace Projectivization

/-- **Galois-fixed projective points have homogeneous coordinates in the base field.**
For a finite Galois extension $L/K$, a point of $\mathbb P^n(L)$ is fixed by every Galois
automorphism acting on homogeneous coordinates if and only if it has a nonzero homogeneous
representative with all coordinates in $K$. The assertion concerns the projective class,
not invariance of the particular vector chosen to represent it.

Source: J. S. Milne, [*Elliptic Curves*, second edition](https://www.jmilne.org/math/Books/EC2.pdf), 2021, Chapter IV, Corollary 1.4, p. 107. -/
public theorem galois_fixed_projective_coordinates_descend {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {n : ℕ}
    (v : Fin (n + 1) → L) (hv : v ≠ 0) :
    (∀ σ : L ≃ₐ[K] L, ∃ h : σ ∘ v ≠ 0, mk L (σ ∘ v) h = mk L v hv) ↔
      ∃ (u : Fin (n + 1) → K) (h : algebraMap K L ∘ u ≠ 0),
        mk L (algebraMap K L ∘ u) h = mk L v hv := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by contrapose! hv; funext i; exact hv i
  constructor
  · intro fixed
    have ratio (j) : v j / v i ∈ Set.range (algebraMap K L) := by
      apply (IsGalois.mem_range_algebraMap_iff_fixed ..).mpr; intro σ
      obtain ⟨h,eqn⟩ := fixed σ
      obtain ⟨a,ha⟩ := (mk_eq_mk_iff L _ _ _ _).mp eqn
      have H (k) : (a:L)*v k=σ (v k) := congrFun ha k
      rw [map_div₀,←H,←H,mul_div_mul_left _ _ a.ne_zero]
    choose u hu using ratio
    have hmap : (algebraMap K L ∘ u) i = 1 := (hu i).trans (div_self hi)
    have h : algebraMap K L ∘ u ≠ 0 := fun e => one_ne_zero (hmap.symm.trans (congrFun e i))
    refine ⟨u,h,(mk_eq_mk_iff L _ _ _ _).mpr ⟨(Units.mk0 _ hi)⁻¹,?_⟩⟩
    funext j; change (v i)⁻¹*v j=algebraMap K L (u j); rw [hu,div_eq_inv_mul]
  · rintro ⟨u,h,e⟩ σ
    obtain ⟨a,ha⟩ := (mk_eq_mk_iff L _ _ _ _).mp e
    have H (j) : (a:L)*v j=algebraMap K L (u j) := congrFun ha j
    let b := Units.mk0 (σ (a:L)) ((map_ne_zero _).mpr a.ne_zero)
    have coord (j) := congrArg σ (H j)
    have C (j) : σ (a:L)*σ (v j)=algebraMap K L (u j) := by
      simpa only [map_mul,AlgEquiv.commutes] using coord j
    have hh : σ ∘ v ≠ 0 := fun e => (map_ne_zero σ).mpr hi (congrFun e i)
    refine ⟨hh,(mk_eq_mk_iff L _ _ _ _).mpr ⟨a/b,?_⟩⟩
    funext j; change ((a/b : Lˣ):L)*v j=σ (v j); rw [Units.val_div_eq_div_val]
    change ((a:L)/σ (a:L))*v j=σ (v j)
    rw [div_mul_eq_mul_div,(div_eq_iff ((map_ne_zero σ).mpr a.ne_zero))]
    exact (H j).trans ((C j).symm.trans (mul_comm ..))

end Projectivization
