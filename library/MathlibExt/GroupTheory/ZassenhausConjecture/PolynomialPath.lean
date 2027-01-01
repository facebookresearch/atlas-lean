/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.ZassenhausConjecture.IntegralSpecialization
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Polynomial paths in group rings

One integer argument specializes all coefficients simultaneously. If the element along the path
is conjugate to a fixed rational torsion element, this produces an integral unit of the same
order, not just a specialization of the underlying additive lattice.
-/

namespace MathlibExt.GroupTheory.ZassenhausConjecture

open MonoidAlgebra Polynomial

/-- **Integral specialization in a group ring.** Let $G$ be finite, $p$ prime and $p\nmid q$.
For $F\in\mathbb Q[X][G]$, suppose all coefficients of $F(0)$ lie in $\mathbb Z[1/p]$ and
all coefficients of $F(1)$ lie in $\mathbb Z[1/q]$. There is an integer $t$ for which
$F(t)\in\mathbb Z[G]$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§6, local-to-global problem; polynomial criterion proved here)][eisele-margolis2018zassenhaus]. -/
public theorem exists_integral_groupRing_eval {G : Type*} [Group G] [Finite G] {p q : ℕ}
    (hp : p.Prime) (hpq : p.Coprime q) (F : MonoidAlgebra ℚ[X] G)
    (h₀ : ∀ g, ∃ (k : ℕ) (z : ℤ), (p : ℚ) ^ k * (F.coeff g).eval 0 = z)
    (h₁ : ∀ g, ∃ (k : ℕ) (z : ℤ), (q : ℚ) ^ k * (F.coeff g).eval 1 = z) :
    ∃ (t : ℤ) (x : MonoidAlgebra ℤ G), mapRingHom G (Int.castRingHom ℚ) x =
      mapRingHom G (evalRingHom (t : ℚ)) F := by
  obtain ⟨t, ht⟩ := exists_simultaneous_int_eval hp hpq (fun g ↦ F.coeff g) h₀ h₁
  refine ⟨t, ?_⟩
  change mapRingHom G (evalRingHom (t : ℚ)) F ∈ Set.range (map (Int.castRingHom ℚ).toAddMonoidHom)
  rw [range_map]
  intro g
  obtain ⟨z, hz⟩ := ht g
  exact ⟨z, by simpa using hz.symm⟩

private theorem eval_constant {G : Type*} [Group G] (t : ℚ) (x : MonoidAlgebra ℚ G) :
    mapRingHom G (evalRingHom t) (mapRingHom G (C : ℚ →+* ℚ[X]) x) = x := by
  ext g
  simp

/-- **Integral torsion unit from a polynomial conjugator.** Let $u,v$ be rational group-ring
units, with $u$ torsion, over a finite group $G$. Suppose a unit over $\mathbb Q[X][G]$ is the
identity at $0$ and conjugates $u$ to $v$ at $1$. If the coefficients of $u$ are in
$\mathbb Z[1/p]$ and those of $v$ are in $\mathbb Z[1/q]$, where $p$ is prime and $p\nmid q$,
then some integral torsion unit is rationally conjugate to $u$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§6, local-to-global problem; polynomial criterion proved here)][eisele-margolis2018zassenhaus]. -/
public theorem exists_integral_conjugate_of_path {G : Type*} [Group G] [Finite G] {p q : ℕ}
    (hp : p.Prime) (hpq : p.Coprime q) (u v : (MonoidAlgebra ℚ G)ˣ) (hu : IsOfFinOrder u)
    (W : (MonoidAlgebra ℚ[X] G)ˣ)
    (hW₀ : Units.map (mapRingHom G (evalRingHom 0)).toMonoidHom W = 1)
    (hW₁ : let w := Units.map (mapRingHom G (evalRingHom 1)).toMonoidHom W; w * u * w⁻¹ = v)
    (h₀ : ∀ g, ∃ (k : ℕ) (z : ℤ), (p : ℚ) ^ k * (u : MonoidAlgebra ℚ G).coeff g = z)
    (h₁ : ∀ g, ∃ (k : ℕ) (z : ℤ), (q : ℚ) ^ k * (v : MonoidAlgebra ℚ G).coeff g = z) :
    ∃ (x : (MonoidAlgebra ℤ G)ˣ) (w : (MonoidAlgebra ℚ G)ˣ), IsOfFinOrder x ∧
      mapRingHom G (Int.castRingHom ℚ) (x : MonoidAlgebra ℤ G) = ↑(w * u * w⁻¹) := by
  let F : MonoidAlgebra ℚ[X] G := (W : MonoidAlgebra ℚ[X] G) *
    mapRingHom G (C : ℚ →+* ℚ[X]) (u : MonoidAlgebra ℚ G) * (↑W⁻¹ : MonoidAlgebra ℚ[X] G)
  let w (t : ℚ) := Units.map (mapRingHom G (evalRingHom t)).toMonoidHom W
  have he (t : ℚ) : mapRingHom G (evalRingHom t) F = ↑(w t * u * (w t)⁻¹) := by
    simp only [F, map_mul, eval_constant, Units.val_mul, w, ← map_inv, Units.coe_map]
    rfl
  have hend₀ : mapRingHom G (evalRingHom 0) F = (u : MonoidAlgebra ℚ G) := by
    rw [he, show w 0 = 1 from hW₀, one_mul, inv_one, mul_one]
  have hend₁ : mapRingHom G (evalRingHom 1) F = (v : MonoidAlgebra ℚ G) := by rw [he, hW₁]
  obtain ⟨t, a, ha⟩ := exists_integral_groupRing_eval hp hpq F
    (fun g ↦ by simpa only [← hend₀, coeff_mapRingHom, coe_evalRingHom] using h₀ g)
    (fun g ↦ by simpa only [← hend₁, coeff_mapRingHom, coe_evalRingHom] using h₁ g)
  rw [he] at ha
  have hi : Function.Injective (mapRingHom G (Int.castRingHom ℚ)) :=
    map_injective _ Int.cast_injective
  have hconj : IsConj u (w t * u * (w t)⁻¹) := isConj_iff.mpr ⟨w t, rfl⟩
  have hf : IsOfFinOrder a := hi.isOfFinOrder_iff.mp (ha ▸
    Units.isOfFinOrder_val.mpr (hconj.isOfFinOrder hu))
  exact ⟨hf.unit, w t, Units.isOfFinOrder_val.mp hf, ha⟩

end MathlibExt.GroupTheory.ZassenhausConjecture
