/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Left coset representatives in the affine subgroup of plane automorphisms

Let $K$ be a field and $K[x,y]$ the polynomial ring in two variables over $K$, with $x$ and $y$
the variables `X 0` and `X 1` of `MvPolynomial (Fin 2) K`. The $K$-algebra automorphisms of
$K[x,y]$ form a group under composition, $(\varphi\circ\psi)(w)=\varphi(\psi(w))$, and an
automorphism $\varphi$ is written as the pair $(\varphi(x),\varphi(y))$ of the images of $x$ and
$y$. The affine automorphisms form a subgroup $A$: both images are affine linear and their linear
parts form an invertible matrix. Its subgroup $C$ consists of the affine automorphisms whose
second image lies in $K[y]$. Every left coset of $C$ in $A$ contains exactly one automorphism
whose pair is $(x,y)$ or $(y,x+ay)$ for some $a\in K$.

## Main definitions

* `MathlibExt.Algebra.Polynomial.PlaneAutomorphism.PlaneAut`: the automorphism group of $K[x,y]$.
* `MathlibExt.Algebra.Polynomial.PlaneAutomorphism.imagePair`: the pair of images of $x$ and $y$.
* `MathlibExt.Algebra.Polynomial.PlaneAutomorphism.affineSubgroup`: the affine subgroup $A$.
* `MathlibExt.Algebra.Polynomial.PlaneAutomorphism.affineSecondInY`: its subgroup $C$.
* `MathlibExt.Algebra.Polynomial.PlaneAutomorphism.affineCosetReps`: the pairs $(x,y)$ and
  $(y,x+ay)$.

## Main statement

* `MathlibExt.Algebra.Polynomial.PlaneAutomorphism.existsUnique_affineCosetRep`: every left
  coset of $C$ in $A$ contains exactly one automorphism whose pair is in `affineCosetReps`.

## References

* [V. Drensky and J.-T. Yu, *Automorphisms of polynomial algebras and Dirichlet series* (§1,
  Proposition 1.2 and its proof, pp. 4–5)][drenskyYu2008automorphismsv2], arXiv version 2; the
  published version, [Journal of Algebra 321 (2009), 292–302][drenskyYu2009automorphisms]
  (not read; unverified).
-/

public section

namespace MathlibExt.Algebra.Polynomial.PlaneAutomorphism

open MvPolynomial

variable (K : Type*) [Field K]

/-- **Plane automorphisms.** Let $K$ be a field and $K[x,y]$ the polynomial ring in two variables
over $K$, with $x$ and $y$ the variables `X 0` and `X 1` of `MvPolynomial (Fin 2) K`. The
$K$-algebra automorphisms of $K[x,y]$ form a group under composition,
$(\varphi\circ\psi)(w)=\varphi(\psi(w))$ for $w\in K[x,y]$; the product `φ * ψ` is this
composition.

Source: [V. Drensky and J.-T. Yu, *Automorphisms of polynomial algebras and Dirichlet series*
(§1, p. 4)][drenskyYu2008automorphismsv2]. -/
abbrev PlaneAut : Type _ :=
  MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K

variable {K}

/-- **The pair of images.** Let $K$ be a field and $K[x,y]$ the polynomial ring in two variables
$x$ and $y$ over $K$. Each $K$-algebra automorphism $\varphi$ of the ring $K[x,y]$ is written as
the pair $(\varphi(x),\varphi(y))$ of the images of $x$ and $y$.

Source: [V. Drensky and J.-T. Yu, *Automorphisms of polynomial algebras and Dirichlet series*
(p. 1; §1, p. 4)][drenskyYu2008automorphismsv2]. -/
noncomputable def imagePair (φ : PlaneAut K) : MvPolynomial (Fin 2) K × MvPolynomial (Fin 2) K :=
  (φ (X 0), φ (X 1))

/-- **Unfolding the pair of images.** Let $K$ be a field. For a $K$-algebra automorphism
$\varphi$ of the polynomial ring $K[x,y]$, the pair of images of $\varphi$ is
$(\varphi(x),\varphi(y))$.

Source: derived here. -/
theorem imagePair_apply (φ : PlaneAut K) : imagePair φ = (φ (X 0), φ (X 1)) := by
  simp only [imagePair]

/-- **An automorphism is determined by its pair of images.** Let $K$ be a field. Two $K$-algebra
automorphisms $\varphi$ and $\psi$ of the polynomial ring $K[x,y]$ with $\varphi(x)=\psi(x)$ and
$\varphi(y)=\psi(y)$ are equal.

Source: derived here. -/
theorem imagePair_injective : Function.Injective (imagePair (K := K)) := by
  intro φ ψ h
  rw [imagePair_apply, imagePair_apply, Prod.mk.injEq] at h
  refine AlgEquiv.coe_toAlgHom_injective (MvPolynomial.algHom_ext fun i => ?_)
  fin_cases i
  · exact h.1
  · exact h.2

/-- A `K`-algebra map sends an affine form to the affine form with substituted images. -/
private theorem apply_affine (φ : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K)
    {a b c d e f : K} (h0 : φ (X 0) = C a * X 0 + C b * X 1 + C e)
    (h1 : φ (X 1) = C c * X 0 + C d * X 1 + C f) (α β ε : K) :
    φ (C α * X 0 + C β * X 1 + C ε) =
      C (α * a + β * c) * X 0 + C (α * b + β * d) * X 1 + C (α * e + β * f + ε) := by
  simp only [map_add, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, h0, h1]
  ring

/-- The automorphism form of `apply_affine`. -/
private theorem aut_apply_affine (φ : PlaneAut K) {a b c d e f : K}
    (h0 : φ (X 0) = C a * X 0 + C b * X 1 + C e)
    (h1 : φ (X 1) = C c * X 0 + C d * X 1 + C f) (α β ε : K) :
    φ (C α * X 0 + C β * X 1 + C ε) =
      C (α * a + β * c) * X 0 + C (α * b + β * d) * X 1 + C (α * e + β * f + ε) :=
  apply_affine (φ : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K) h0 h1 α β ε

/-- The coefficient of `x` in an affine form. -/
private theorem coeff_affine_x (a b e : K) :
    (C a * X 0 + C b * X 1 + C e : MvPolynomial (Fin 2) K).coeff (Finsupp.single 0 1) = a := by
  classical
  have h : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  simp [coeff_X, coeff_C, Finsupp.single_eq_single_iff, h]

/-- The coefficient of `y` in an affine form. -/
private theorem coeff_affine_y (a b e : K) :
    (C a * X 0 + C b * X 1 + C e : MvPolynomial (Fin 2) K).coeff (Finsupp.single 1 1) = b := by
  classical
  have h : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  simp [coeff_X, coeff_C, Finsupp.single_eq_single_iff, h]

/-- The constant coefficient of an affine form. -/
private theorem coeff_affine_one (a b e : K) :
    (C a * X 0 + C b * X 1 + C e : MvPolynomial (Fin 2) K).coeff 0 = e := by
  classical
  simp [coeff_X, coeff_C]

/-- Two affine forms are equal exactly when their coefficients are. -/
private theorem affine_eq_iff {a b e a' b' e' : K} :
    (C a * X 0 + C b * X 1 + C e : MvPolynomial (Fin 2) K) = C a' * X 0 + C b' * X 1 + C e' ↔
      a = a' ∧ b = b' ∧ e = e' := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa only [coeff_affine_x] using
        congrArg (fun p : MvPolynomial (Fin 2) K => p.coeff (Finsupp.single 0 1)) h
    · simpa only [coeff_affine_y] using
        congrArg (fun p : MvPolynomial (Fin 2) K => p.coeff (Finsupp.single 1 1)) h
    · simpa only [coeff_affine_one] using congrArg (fun p : MvPolynomial (Fin 2) K => p.coeff 0) h
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- `x` as an affine form. -/
private theorem X0_eq_affine : (X 0 : MvPolynomial (Fin 2) K) = C 1 * X 0 + C 0 * X 1 + C 0 := by
  simp

/-- `y` as an affine form. -/
private theorem X1_eq_affine : (X 1 : MvPolynomial (Fin 2) K) = C 0 * X 0 + C 1 * X 1 + C 0 := by
  simp

/-- A polynomial in `y` alone has no `x` term. -/
private theorem coeff_x_eq_zero_of_mem {p : MvPolynomial (Fin 2) K}
    (hp : p ∈ supported K ({1} : Set (Fin 2))) : p.coeff (Finsupp.single 0 1) = 0 := by
  by_contra h
  have hm : Finsupp.single (0 : Fin 2) 1 ∈ p.support := MvPolynomial.mem_support_iff.mpr h
  have hv : (0 : Fin 2) ∈ p.vars := (MvPolynomial.mem_vars_iff_mem_support 0).mpr ⟨_, hm, by simp⟩
  have := (MvPolynomial.mem_supported.mp hp) hv
  simp at this

/-- Constants are polynomials in `y` alone. -/
private theorem C_mem_supported (k : K) :
    (C k : MvPolynomial (Fin 2) K) ∈ supported K ({1} : Set (Fin 2)) := by
  simpa [MvPolynomial.algebraMap_eq] using (supported K ({1} : Set (Fin 2))).algebraMap_mem k

/-- An affine form lies in `K[y]` exactly when its `x` coefficient vanishes. -/
private theorem affine_mem_supported_iff (a b e : K) :
    (C a * X 0 + C b * X 1 + C e : MvPolynomial (Fin 2) K) ∈ supported K ({1} : Set (Fin 2)) ↔
      a = 0 := by
  constructor
  · intro h
    simpa only [coeff_affine_x] using coeff_x_eq_zero_of_mem h
  · rintro rfl
    refine Subalgebra.add_mem _ (Subalgebra.add_mem _ ?_ ?_) (C_mem_supported e)
    · simp
    · exact Subalgebra.mul_mem _ (C_mem_supported b) (X_mem_supported.mpr rfl)

variable (K) in
/-- **The affine subgroup $A$.** Let $K$ be a field and $K[x,y]$ the polynomial ring in two
variables over $K$. The subgroup $A$ of the $K$-algebra automorphisms of $K[x,y]$ consists of the
$\varphi$ with $\varphi(x)=ax+by+e$ and $\varphi(y)=cx+dy+f$ for some $a,b,c,d,e,f\in K$ with
$ad-bc\neq0$: both images are affine linear and their linear parts form an invertible matrix.

Source: [V. Drensky and J.-T. Yu, *Automorphisms of polynomial algebras and Dirichlet series*
(introduction, pp. 1–2; §1, p. 5)][drenskyYu2008automorphismsv2]. -/
def affineSubgroup : Subgroup (PlaneAut K) where
  carrier := {φ | ∃ a b c d e f : K, a * d - b * c ≠ 0 ∧
    φ (X 0) = C a * X 0 + C b * X 1 + C e ∧ φ (X 1) = C c * X 0 + C d * X 1 + C f}
  one_mem' := ⟨1, 0, 0, 1, 0, 0, by norm_num, by simp, by simp⟩
  mul_mem' := by
    rintro φ ψ ⟨a, b, c, d, e, f, hD, h0, h1⟩ ⟨a', b', c', d', e', f', hD', h0', h1'⟩
    refine ⟨a' * a + b' * c, a' * b + b' * d, c' * a + d' * c, c' * b + d' * d,
      a' * e + b' * f + e', c' * e + d' * f + f', ?_, ?_, ?_⟩
    · have : (a' * a + b' * c) * (c' * b + d' * d) - (a' * b + b' * d) * (c' * a + d' * c) =
          (a' * d' - b' * c') * (a * d - b * c) := by ring
      rw [this]
      exact mul_ne_zero hD' hD
    · rw [AlgEquiv.mul_apply, h0', aut_apply_affine φ h0 h1]
    · rw [AlgEquiv.mul_apply, h1', aut_apply_affine φ h0 h1]
  inv_mem' := by
    rintro φ ⟨a, b, c, d, e, f, hD, h0, h1⟩
    refine ⟨d / (a * d - b * c), -b / (a * d - b * c), -c / (a * d - b * c),
      a / (a * d - b * c), -(d * e - b * f) / (a * d - b * c), (c * e - a * f) / (a * d - b * c),
      ?_, ?_, ?_⟩
    · have : d / (a * d - b * c) * (a / (a * d - b * c)) -
          -b / (a * d - b * c) * (-c / (a * d - b * c)) =
            (a * d - b * c) / (a * d - b * c) * (1 / (a * d - b * c)) := by
        ring
      rw [this, div_self hD, one_mul]
      exact one_div_ne_zero hD
    · have key : (a * d - b * c) / (a * d - b * c) = 1 := div_self hD
      rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, aut_apply_affine φ h0 h1]
      refine X0_eq_affine.trans (affine_eq_iff.2 ⟨?_, ?_, ?_⟩)
      · linear_combination -1 * key
      · ring
      · ring
    · have key : (a * d - b * c) / (a * d - b * c) = 1 := div_self hD
      rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, aut_apply_affine φ h0 h1]
      refine X1_eq_affine.trans (affine_eq_iff.2 ⟨?_, ?_, ?_⟩)
      · ring
      · linear_combination -1 * key
      · ring

/-- **Membership in the affine subgroup.** Let $K$ be a field. A $K$-algebra automorphism
$\varphi$ of the polynomial ring $K[x,y]$ lies in the affine subgroup $A$ exactly when
$\varphi(x)=ax+by+e$ and $\varphi(y)=cx+dy+f$ for some $a,b,c,d,e,f\in K$ with $ad-bc\neq0$.

Source: derived here. -/
theorem mem_affineSubgroup_iff {φ : PlaneAut K} :
    φ ∈ affineSubgroup K ↔ ∃ a b c d e f : K, a * d - b * c ≠ 0 ∧
      φ (X 0) = C a * X 0 + C b * X 1 + C e ∧ φ (X 1) = C c * X 0 + C d * X 1 + C f :=
  Iff.rfl

variable (K) in
/-- **The subgroup $C$.** Let $K$ be a field and $K[x,y]$ the polynomial ring in two variables
over $K$. Let $A$ be the affine subgroup of the $K$-algebra automorphisms of $K[x,y]$: the
$\varphi$ with $\varphi(x)=ax+by+e$ and $\varphi(y)=cx+dy+f$ for some $a,b,c,d,e,f\in K$ with
$ad-bc\neq0$. The subgroup $C$ consists of the $\varphi\in A$ whose second image $\varphi(y)$
lies in $K[y]$, the polynomials in $y$ alone.

Source: [V. Drensky and J.-T. Yu, *Automorphisms of polynomial algebras and Dirichlet series*
(§1, p. 5)][drenskyYu2008automorphismsv2], where $C$ is the intersection of $A$ with the group
of triangular automorphisms. The description by the second image is as on the ATLAS roadmap page
*Left coset representatives in the affine subgroup of plane automorphisms*. -/
def affineSecondInY : Subgroup (PlaneAut K) where
  carrier := {φ | φ ∈ affineSubgroup K ∧ φ (X 1) ∈ supported K ({1} : Set (Fin 2))}
  one_mem' := ⟨(affineSubgroup K).one_mem, X_mem_supported.mpr rfl⟩
  mul_mem' := by
    rintro φ ψ ⟨hφ, hφy⟩ ⟨hψ, hψy⟩
    refine ⟨(affineSubgroup K).mul_mem hφ hψ, ?_⟩
    obtain ⟨a', b', c', d', e', f', -, -, h1'⟩ := hψ
    obtain ⟨a, b, c, d, e, f, -, h0, h1⟩ := hφ
    have hc' : c' = 0 := (affine_mem_supported_iff c' d' f').1 (by rwa [h1'] at hψy)
    have hc : c = 0 := (affine_mem_supported_iff c d f).1 (by rwa [h1] at hφy)
    rw [AlgEquiv.mul_apply, h1', aut_apply_affine φ h0 h1, affine_mem_supported_iff, hc, hc']
    ring
  inv_mem' := by
    rintro φ ⟨hφ, hφy⟩
    refine ⟨(affineSubgroup K).inv_mem hφ, ?_⟩
    obtain ⟨a, b, c, d, e, f, hD, h0, h1⟩ := hφ
    have hc : c = 0 := (affine_mem_supported_iff c d f).1 (by rwa [h1] at hφy)
    have hd : d ≠ 0 := by
      rintro rfl
      apply hD
      rw [hc]
      ring
    have hinv : φ⁻¹ (X 1) = C 0 * X 0 + C (1 / d) * X 1 + C (-f / d) := by
      rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, aut_apply_affine φ h0 h1]
      refine X1_eq_affine.trans (affine_eq_iff.2 ⟨?_, ?_, ?_⟩)
      · rw [hc]
        ring
      · rw [one_div, inv_mul_cancel₀ hd]
        ring
      · ring
    rw [hinv, affine_mem_supported_iff]

/-- **Membership in the subgroup $C$.** Let $K$ be a field. A $K$-algebra automorphism $\varphi$
of the polynomial ring $K[x,y]$ lies in the subgroup $C$ exactly when it lies in the affine
subgroup $A$ (both images affine linear, with linear parts forming an invertible matrix) and
$\varphi(y)\in K[y]$.

Source: derived here. -/
theorem mem_affineSecondInY_iff {φ : PlaneAut K} :
    φ ∈ affineSecondInY K ↔
      φ ∈ affineSubgroup K ∧ φ (X 1) ∈ supported K ({1} : Set (Fin 2)) :=
  Iff.rfl

/-- **$C$ lies in $A$.** Let $K$ be a field, $A$ the affine subgroup of the $K$-algebra
automorphisms of the polynomial ring $K[x,y]$ (both images affine linear, with linear parts
forming an invertible matrix), and $C$ the subgroup of the $\varphi\in A$ with
$\varphi(y)\in K[y]$. Then $C\le A$.

Source: derived here. -/
theorem affineSecondInY_le : affineSecondInY K ≤ affineSubgroup K :=
  fun _ h => h.1

variable (K) in
/-- **The representative pairs.** Let $K$ be a field and $K[x,y]$ the polynomial ring in two
variables over $K$. The set of pairs of polynomials in $K[x,y]$ made of the pair $(x,y)$ and of
the pairs $(y,x+ay)$ for $a\in K$.

Source: [V. Drensky and J.-T. Yu, *Automorphisms of polynomial algebras and Dirichlet series*
(§1, the set $A_0$ of Proposition 1.2, p. 4)][drenskyYu2008automorphismsv2]. -/
noncomputable def affineCosetReps : Set (MvPolynomial (Fin 2) K × MvPolynomial (Fin 2) K) :=
  insert (X 0, X 1) (Set.range fun a : K => (X 1, X 0 + C a * X 1))

/-- **Membership in the representative pairs.** Let $K$ be a field. A pair $p$ of polynomials in
the polynomial ring $K[x,y]$ is a representative pair exactly when $p=(x,y)$ or $p=(y,x+ay)$ for
some $a\in K$.

Source: derived here. -/
theorem mem_affineCosetReps_iff {p : MvPolynomial (Fin 2) K × MvPolynomial (Fin 2) K} :
    p ∈ affineCosetReps K ↔ p = (X 0, X 1) ∨ ∃ a : K, p = (X 1, X 0 + C a * X 1) := by
  simp only [affineCosetReps, Set.mem_insert_iff, Set.mem_range]
  exact or_congr Iff.rfl ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩

/-- The affine endomorphism `x ↦ a x + b y + e`, `y ↦ c x + d y + f`. -/
private noncomputable def affineHom (a b c d e f : K) :
    MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval ![C a * X 0 + C b * X 1 + C e, C c * X 0 + C d * X 1 + C f]

private theorem affineHom_X0 (a b c d e f : K) :
    affineHom a b c d e f (X 0) = C a * X 0 + C b * X 1 + C e := by
  simp [affineHom]

private theorem affineHom_X1 (a b c d e f : K) :
    affineHom a b c d e f (X 1) = C c * X 0 + C d * X 1 + C f := by
  simp [affineHom]

/-- The affine endomorphism with the inverse data. -/
private noncomputable def affineHomInv (a b c d e f : K) :
    MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  affineHom (d / (a * d - b * c)) (-b / (a * d - b * c)) (-c / (a * d - b * c))
    (a / (a * d - b * c)) (-(d * e - b * f) / (a * d - b * c)) ((c * e - a * f) / (a * d - b * c))

private theorem affineHom_comp_inv {a b c d e f : K} (hD : a * d - b * c ≠ 0) :
    (affineHom a b c d e f).comp (affineHomInv a b c d e f) = AlgHom.id K _ := by
  have key : (a * d - b * c) / (a * d - b * c) = 1 := div_self hD
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change affineHom a b c d e f (affineHomInv a b c d e f (X 0)) = X 0
    rw [affineHomInv, affineHom_X0,
      apply_affine _ (affineHom_X0 a b c d e f) (affineHom_X1 a b c d e f)]
    refine (affine_eq_iff.2 ⟨?_, ?_, ?_⟩).trans X0_eq_affine.symm
    · linear_combination key
    · ring
    · ring
  · change affineHom a b c d e f (affineHomInv a b c d e f (X 1)) = X 1
    rw [affineHomInv, affineHom_X1,
      apply_affine _ (affineHom_X0 a b c d e f) (affineHom_X1 a b c d e f)]
    refine (affine_eq_iff.2 ⟨?_, ?_, ?_⟩).trans X1_eq_affine.symm
    · ring
    · linear_combination key
    · ring

private theorem affineHom_inv_comp {a b c d e f : K} (hD : a * d - b * c ≠ 0) :
    (affineHomInv a b c d e f).comp (affineHom a b c d e f) = AlgHom.id K _ := by
  have key : (a * d - b * c) / (a * d - b * c) = 1 := div_self hD
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change affineHomInv a b c d e f (affineHom a b c d e f (X 0)) = X 0
    rw [affineHom_X0, affineHomInv,
      apply_affine _ (affineHom_X0 _ _ _ _ _ _) (affineHom_X1 _ _ _ _ _ _)]
    refine (affine_eq_iff.2 ⟨?_, ?_, ?_⟩).trans X0_eq_affine.symm
    · linear_combination key
    · ring
    · linear_combination -e * key
  · change affineHomInv a b c d e f (affineHom a b c d e f (X 1)) = X 1
    rw [affineHom_X1, affineHomInv,
      apply_affine _ (affineHom_X0 _ _ _ _ _ _) (affineHom_X1 _ _ _ _ _ _)]
    refine (affine_eq_iff.2 ⟨?_, ?_, ?_⟩).trans X1_eq_affine.symm
    · ring
    · linear_combination key
    · linear_combination -f * key

/-- The affine automorphism with invertible data. -/
private noncomputable def affineEquiv (a b c d e f : K) (hD : a * d - b * c ≠ 0) : PlaneAut K :=
  AlgEquiv.ofAlgHom (affineHom a b c d e f) (affineHomInv a b c d e f) (affineHom_comp_inv hD)
    (affineHom_inv_comp hD)

private theorem affineEquiv_X0 {a b c d e f : K} (hD : a * d - b * c ≠ 0) :
    affineEquiv a b c d e f hD (X 0) = C a * X 0 + C b * X 1 + C e :=
  affineHom_X0 a b c d e f

private theorem affineEquiv_X1 {a b c d e f : K} (hD : a * d - b * c ≠ 0) :
    affineEquiv a b c d e f hD (X 1) = C c * X 0 + C d * X 1 + C f :=
  affineHom_X1 a b c d e f

private theorem affineEquiv_mem {a b c d e f : K} (hD : a * d - b * c ≠ 0) :
    affineEquiv a b c d e f hD ∈ affineSubgroup K :=
  ⟨a, b, c, d, e, f, hD, affineEquiv_X0 hD, affineEquiv_X1 hD⟩

/-- Every left coset of `C` in `A` meets the representatives. -/
private theorem exists_affineCosetRep {l : PlaneAut K} (hl : l ∈ affineSubgroup K) :
    ∃ ρ : PlaneAut K, (∃ γ ∈ affineSecondInY K, ρ = l * γ) ∧
      imagePair ρ ∈ affineCosetReps K := by
  obtain ⟨a, b, c, d, e, f, hD, h0, h1⟩ := id hl
  by_cases hc : c = 0
  · have hlC : l ∈ affineSecondInY K :=
      ⟨hl, by rw [h1, affine_mem_supported_iff]; exact hc⟩
    refine ⟨1, ⟨l⁻¹, (affineSecondInY K).inv_mem hlC, (mul_inv_cancel l).symm⟩, ?_⟩
    rw [mem_affineCosetReps_iff, imagePair_apply]
    left
    rfl
  · have hσ : (0 : K) * (d / c) - 1 * 1 ≠ 0 := by norm_num
    have hγ : (b - a * (d / c)) * c - a * 0 ≠ 0 := by
      have : (b - a * (d / c)) * c - a * 0 = -(a * d - b * c) := by
        field_simp
        ring
      rw [this]
      exact neg_ne_zero.mpr hD
    have hγC : affineEquiv (b - a * (d / c)) a 0 c e f hγ ∈ affineSecondInY K :=
      ⟨affineEquiv_mem hγ, by rw [affineEquiv_X1, affine_mem_supported_iff]⟩
    have hl' :
        l = affineEquiv 0 1 1 (d / c) 0 0 hσ * affineEquiv (b - a * (d / c)) a 0 c e f hγ := by
      apply imagePair_injective
      rw [imagePair_apply, imagePair_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
        affineEquiv_X0, affineEquiv_X1,
        aut_apply_affine _ (affineEquiv_X0 hσ) (affineEquiv_X1 hσ),
        aut_apply_affine _ (affineEquiv_X0 hσ) (affineEquiv_X1 hσ), h0, h1, Prod.mk.injEq,
        affine_eq_iff, affine_eq_iff]
      have hcd : c * (d / c) = d := by
        field_simp
      refine ⟨⟨by ring, by ring, by ring⟩, ⟨by ring, ?_, by ring⟩⟩
      rw [hcd]
      ring
    refine ⟨affineEquiv 0 1 1 (d / c) 0 0 hσ,
      ⟨(affineEquiv (b - a * (d / c)) a 0 c e f hγ)⁻¹, (affineSecondInY K).inv_mem hγC, ?_⟩, ?_⟩
    · rw [hl', mul_inv_cancel_right]
    · rw [mem_affineCosetReps_iff, imagePair_apply, affineEquiv_X0, affineEquiv_X1]
      right
      exact ⟨d / c, by simp⟩

/-- The extraction of the two cases of a representative pair. -/
private theorem rep_cases {ρ : PlaneAut K} (r : imagePair ρ ∈ affineCosetReps K) :
    (ρ (X 0) = C 1 * X 0 + C 0 * X 1 + C 0 ∧ ρ (X 1) = C 0 * X 0 + C 1 * X 1 + C 0) ∨
      ∃ k : K, ρ (X 0) = C 0 * X 0 + C 1 * X 1 + C 0 ∧
        ρ (X 1) = C 1 * X 0 + C k * X 1 + C 0 := by
  rw [mem_affineCosetReps_iff, imagePair_apply] at r
  rcases r with h | ⟨k, h⟩
  · rw [Prod.mk.injEq] at h
    left
    rw [h.1, h.2]
    exact ⟨X0_eq_affine, X1_eq_affine⟩
  · rw [Prod.mk.injEq] at h
    right
    refine ⟨k, ?_, ?_⟩
    · rw [h.1]
      exact X1_eq_affine
    · rw [h.2]
      simp

/-- Two representatives in one left coset of `C` are equal. -/
private theorem affineCosetRep_unique {ρ₁ ρ₂ δ : PlaneAut K} (hρ : ρ₂ = ρ₁ * δ)
    (hδ : δ ∈ affineSecondInY K) (r₁ : imagePair ρ₁ ∈ affineCosetReps K)
    (r₂ : imagePair ρ₂ ∈ affineCosetReps K) : ρ₁ = ρ₂ := by
  obtain ⟨⟨a', b', c', d', e', f', -, -, hδ1⟩, hδY⟩ := hδ
  have hc' : c' = 0 := (affine_mem_supported_iff c' d' f').1 (by rwa [hδ1] at hδY)
  have hX1 : ρ₂ (X 1) = ρ₁ (C c' * X 0 + C d' * X 1 + C f') := by
    rw [hρ, AlgEquiv.mul_apply, hδ1]
  rcases rep_cases r₁ with ⟨h₁0, h₁1⟩ | ⟨k₁, h₁0, h₁1⟩ <;>
    rcases rep_cases r₂ with ⟨h₂0, h₂1⟩ | ⟨k₂, h₂0, h₂1⟩
  · exact imagePair_injective (by rw [imagePair_apply, imagePair_apply, h₁0, h₁1, h₂0, h₂1])
  · rw [aut_apply_affine ρ₁ h₁0 h₁1, h₂1, affine_eq_iff, hc'] at hX1
    norm_num at hX1
  · rw [aut_apply_affine ρ₁ h₁0 h₁1, h₂1, affine_eq_iff, hc'] at hX1
    obtain ⟨hx, hy, -⟩ := hX1
    have : d' = 0 := by linear_combination -hx
    rw [this] at hy
    norm_num at hy
  · rw [aut_apply_affine ρ₁ h₁0 h₁1, h₂1, affine_eq_iff, hc'] at hX1
    obtain ⟨hx, hy, -⟩ := hX1
    have hd' : d' = 1 := by linear_combination -hx
    have hk : k₂ = k₁ := by rw [hy, hd']; ring
    exact imagePair_injective (by rw [imagePair_apply, imagePair_apply, h₁0, h₁1, h₂0, h₂1, hk])

/-- **Left coset representatives in the affine subgroup.** Let $K$ be a field, and write a
$K$-algebra automorphism $\varphi$ of the polynomial ring $K[x,y]$ as the pair
$(\varphi(x),\varphi(y))$. Automorphisms compose as maps on polynomials,
$(\lambda\circ\gamma)(w)=\lambda(\gamma(w))$; the product `l * γ` is this composition. Let $A$
be the subgroup of affine automorphisms, whose two images are affine linear with linear parts
forming an invertible matrix, and $C$ its subgroup of those whose second image lies in $K[y]$.
Then for every $\lambda\in A$, the left coset $\lambda C=\{\lambda\circ\gamma:\gamma\in C\}$
contains exactly one automorphism whose pair is $(x,y)$ or $(y,x+ay)$ for some $a\in K$.

Source: [V. Drensky and J.-T. Yu, *Automorphisms of polynomial algebras and Dirichlet series*
(§1, proof of Proposition 1.2, p. 5)][drenskyYu2008automorphismsv2]. -/
theorem existsUnique_affineCosetRep {l : PlaneAut K} (hl : l ∈ affineSubgroup K) :
    ∃! ρ : PlaneAut K, (∃ γ ∈ affineSecondInY K, ρ = l * γ) ∧
      imagePair ρ ∈ affineCosetReps K := by
  refine existsUnique_of_exists_of_unique (exists_affineCosetRep hl) ?_
  rintro ρ₁ ρ₂ ⟨⟨γ₁, hγ₁, rfl⟩, r₁⟩ ⟨⟨γ₂, hγ₂, rfl⟩, r₂⟩
  refine affineCosetRep_unique (δ := γ₁⁻¹ * γ₂) (by group)
    ((affineSecondInY K).mul_mem ((affineSecondInY K).inv_mem hγ₁) hγ₂) r₁ r₂

end MathlibExt.Algebra.Polynomial.PlaneAutomorphism
