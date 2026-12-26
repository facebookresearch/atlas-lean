/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Jacobson.Ring

@[expose] public section

/-!
# Weak Nullstellensatz: maximal ideals as evaluation kernels, and in quotients

Hilbert's weak Nullstellensatz, from AlgebraNotes (Lecture 11, Review:
Hilbert's Nullstellensatz):

* The maximal ideals in `ℂ[x₁, …, xₙ]` are exactly the kernels of
  evaluation homomorphisms, hence in bijection with `ℂⁿ`.
* The maximal ideals in `ℂ[x₁, …, xₙ] / (P₁, …, Pₘ)` are in bijection
  with the common zeroes of `P₁, …, Pₘ`.

Source: `v1/Atlas/AlgebraNotes/code/CommutativeAlgebra.lean` (theorems
`CommutativeAlgebra.hilbert_nullstellensatz_weak_ker` and
`CommutativeAlgebra.hilbert_nullstellensatz_weak`). Mathlib has the base
case — maximal ideals are vanishing ideals of singletons
(`MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton`) — but no
statement of either the kernel form or the quotient form.
-/

namespace HilbertNullstellensatz

open MvPolynomial Ideal

/-- **Generalized Hilbert Nullstellensatz for Jacobson rings.** All rings are commutative with $1$.
A ring $R$ is a Jacobson ring (`IsJacobsonRing R`) if, for every ideal $\mathfrak a$ of $R$, the
radical $\sqrt{\mathfrak a}$ equals the intersection of all maximal ideals of $R$ containing
$\mathfrak a$ (for $\mathfrak a = R$ this intersection is empty and is read as $R$); Mathlib states
this as: every radical ideal equals its Jacobson radical, the intersection of the maximal ideals
containing it.

Let $R$ be a Jacobson ring and let $R'$ be a finitely generated $R$-algebra with structure map
$\varphi \colon R \to R'$. Let $\mathfrak m'$ be a maximal ideal of $R'$ and let
$\mathfrak m = \varphi^{-1}(\mathfrak m')$ be its contraction to $R$. Then:

1. $\mathfrak m$ is a maximal ideal of $R$, and the field $R'/\mathfrak m'$ is algebraic over its
   subfield $R/\mathfrak m$, embedded through the map induced by $\varphi$;
2. $R'$ is a Jacobson ring.

Source: Altman and Kleiman, *A Term of Commutative Algebra*, version of September 1, 2013,
Theorem (15.26) (Generalized Hilbert Nullstellensatz), p. 94, which proves exactly these two
statements for a finitely generated algebra over a Jacobson ring. -/
theorem generalized_nullstellensatz_of_isJacobsonRing {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [IsJacobsonRing R] [Algebra.FiniteType R S] (m' : Ideal S) [m'.IsMaximal] :
    (m'.comap (algebraMap R S)).IsMaximal ∧
      Algebra.IsAlgebraic (R ⧸ m'.comap (algebraMap R S)) (S ⧸ m') ∧
      IsJacobsonRing S := by
  let _ : Field (S ⧸ m') := Ideal.Quotient.field m'
  have hft : Algebra.FiniteType R (S ⧸ m') := Algebra.FiniteType.trans (S := S) inferInstance
    inferInstance
  have hfin : Module.Finite R (S ⧸ m') := finite_of_finite_type_of_isJacobsonRing R (S ⧸ m')
  have hint : (algebraMap R (S ⧸ m')).IsIntegral :=
    (Algebra.IsIntegral.of_finite R (S ⧸ m')).isIntegral
  have hmax : ((⊥ : Ideal (S ⧸ m')).comap (algebraMap R (S ⧸ m'))).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ hint ⊥
  have hcomap : (⊥ : Ideal (S ⧸ m')).comap (algebraMap R (S ⧸ m')) =
      m'.comap (algebraMap R S) := by
    ext r
    rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_bot,
      IsScalarTower.algebraMap_apply R S (S ⧸ m'), Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem]
  have hmax' : (m'.comap (algebraMap R S)).IsMaximal := hcomap ▸ hmax
  refine ⟨hmax', ?_, isJacobsonRing_of_finiteType (A := R)⟩
  have : Module.Finite (R ⧸ m'.comap (algebraMap R S)) (S ⧸ m') :=
    Module.Finite.of_restrictScalars_finite R _ _
  exact Algebra.IsAlgebraic.of_finite _ _

/-- **Vanishing ideal of a point.** For a point $a \in \mathbb{C}^n$, the ideal of polynomials in
$\mathbb{C}[x_1, \ldots, x_n]$ that vanish on $\{a\}$ equals the kernel of the evaluation
homomorphism $\mathbb{C}[x_1, \ldots, x_n] \to \mathbb{C}$, $f \mapsto f(a)$. -/
theorem vanishingIdeal_singleton_eq_ker_aeval (n : ℕ) (a : Fin n → ℂ) :
    (vanishingIdeal ℂ {a} : Ideal (MvPolynomial (Fin n) ℂ)) =
      RingHom.ker (aeval a : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ).toRingHom := by
  ext p
  simp [RingHom.mem_ker]

/-- **Weak Nullstellensatz, kernel form.** Let $n$ be a natural number. An ideal $I$ of the
polynomial ring $\mathbb{C}[x_1, \ldots, x_n]$ is maximal if and only if there is a point
$a \in \mathbb{C}^n$ such that $I$ is the kernel of the evaluation homomorphism
$\mathbb{C}[x_1, \ldots, x_n] \to \mathbb{C}$, $f \mapsto f(a)$. -/
theorem isMaximal_iff_eq_ker_aeval (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ)) :
    I.IsMaximal ↔
      ∃ a : Fin n → ℂ, I = RingHom.ker (aeval a : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ).toRingHom := by
  rw [MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, ha.trans (vanishingIdeal_singleton_eq_ker_aeval n a)⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, ha.trans (vanishingIdeal_singleton_eq_ker_aeval n a).symm⟩

set_option linter.style.haveILetI false in
/-- **Weak Nullstellensatz, quotient form.** Let $P_1, \ldots, P_m$ be polynomials in
$\mathbb{C}[x_1, \ldots, x_n]$ and let $A = \mathbb{C}[x_1, \ldots, x_n]/(P_1, \ldots, P_m)$.
An ideal $J$ of $A$ is maximal if and only if there is a common zero $a \in \mathbb{C}^n$ of
$P_1, \ldots, P_m$ such that $J$ is the image in $A$ of the ideal of polynomials vanishing at
$a$. -/
theorem isMaximal_quotient_iff_exists_common_zero (n m : ℕ)
    (P : Fin m → MvPolynomial (Fin n) ℂ)
    (J : Ideal (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range P))) :
    J.IsMaximal ↔
      ∃ a : Fin n → ℂ, (∀ i, MvPolynomial.aeval a (P i) = 0) ∧
        J = Ideal.map (Ideal.Quotient.mk (Ideal.span (Set.range P))) (vanishingIdeal ℂ {a}) := by
  constructor
  · intro hJ
    haveI : J.IsMaximal := hJ
    have hcomap : (Ideal.comap (Ideal.Quotient.mk (Ideal.span (Set.range P))) J).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    obtain ⟨a, ha⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mp hcomap
    refine ⟨a, ?_, ?_⟩
    · intro i
      have hPi : P i ∈ Ideal.span (Set.range P) := Ideal.subset_span ⟨i, rfl⟩
      have hle : Ideal.span (Set.range P) ≤
          Ideal.comap (Ideal.Quotient.mk (Ideal.span (Set.range P))) J := by
        intro x hx
        rw [Ideal.mem_comap]
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact J.zero_mem
      have hPiV : P i ∈ vanishingIdeal ℂ ({a} : Set (Fin n → ℂ)) := ha ▸ hle hPi
      simp [vanishingIdeal] at hPiV
      exact hPiV
    · have h := (Ideal.map_comap_of_surjective (Ideal.Quotient.mk (Ideal.span (Set.range P)))
        Ideal.Quotient.mk_surjective J).symm
      rw [ha] at h
      exact h
  · rintro ⟨a, ha, rfl⟩
    have hmax : (vanishingIdeal ℂ ({a} : Set (Fin n → ℂ))).IsMaximal :=
      MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mpr ⟨a, rfl⟩
    have hle : Ideal.span (Set.range P) ≤ vanishingIdeal ℂ ({a} : Set (Fin n → ℂ)) := by
      rw [Ideal.span_le]
      intro p ⟨i, hi⟩
      simp [vanishingIdeal]
      rw [← hi]
      exact ha i
    haveI := hmax
    have hker : RingHom.ker (Ideal.Quotient.mk (Ideal.span (Set.range P))) ≤
        vanishingIdeal ℂ ({a} : Set (Fin n → ℂ)) := by
      rw [Ideal.mk_ker]
      exact hle
    exact Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective hker

/-- **A polynomial minus its value at a point lies in the ideal of the point.** Let $k$ be a
commutative ring, $\sigma$ a type of variables and $a \in k^\sigma$. For every polynomial
$p \in k[X_i : i \in \sigma]$, the difference $p - p(a)$ lies in the ideal generated by the
polynomials $X_i - a_i$. -/
private theorem sub_C_eval_mem_span_X_sub_C {k σ : Type*} [CommRing k] (a : σ → k)
    (p : MvPolynomial σ k) :
    p - C (eval a p) ∈ Ideal.span (Set.range fun i => X i - C (a i)) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    have h := Ideal.add_mem _ hp hq
    convert h using 1
    simp only [map_add]
    ring
  | mul_X p i hp =>
    have hi : X i - C (a i) ∈ Ideal.span (Set.range fun i => X i - C (a i)) :=
      Ideal.subset_span ⟨i, rfl⟩
    have h := Ideal.add_mem _ (Ideal.mul_mem_right (X i) _ hp)
      (Ideal.mul_mem_left _ (C (eval a p)) hi)
    convert h using 1
    simp only [map_mul, eval_X]
    ring

/-- **Maximal ideals of a finitely generated algebra over an algebraically closed field.** Let $k$
be an algebraically closed field and let $R = k[x_1, \ldots, x_n]$ be a commutative $k$-algebra
generated as a $k$-algebra by elements $x_1, \ldots, x_n \in R$ (the subalgebra they generate is
all of $R$). For every maximal ideal $\mathfrak m$ of $R$ there are scalars
$a_1, \ldots, a_n \in k$ such that $\mathfrak m$ is the ideal
$\langle x_1 - a_1, \ldots, x_n - a_n \rangle$ generated by the elements $x_i - a_i$, where $a_i$
stands for its image in $R$ under the structure map.

Source: Altman and Kleiman, *A Term of Commutative Algebra*, version of September 1, 2013,
Corollary (15.5), p. 90, which proves exactly this for an algebra-finite extension
$k[x_1, \ldots, x_n]$ of an algebraically closed field. -/
theorem exists_eq_span_sub_algebraMap_of_isMaximal {k R : Type*} [Field k] [IsAlgClosed k]
    [CommRing R] [Algebra k R] {n : ℕ} (x : Fin n → R)
    (hx : Algebra.adjoin k (Set.range x) = ⊤) (m : Ideal R) [m.IsMaximal] :
    ∃ a : Fin n → k, m = Ideal.span (Set.range fun i => x i - algebraMap k R (a i)) := by
  have hsurj : Function.Surjective (aeval (R := k) x) := by
    intro r
    have hr : r ∈ (aeval (R := k) x).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval, hx]
      trivial
    exact hr
  have hmax : (Ideal.comap (aeval (R := k) x).toRingHom m).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ hsurj
  obtain ⟨a, ha⟩ := eq_vanishingIdeal_singleton_of_isMaximal k hmax
  have himg : (aeval (R := k) x).toRingHom '' (Set.range fun i => X i - C (a i)) =
      Set.range fun i => x i - algebraMap k R (a i) := by
    rw [← Set.range_comp]
    congr 1
    funext i
    simp [Function.comp]
  refine ⟨a, le_antisymm ?_ ?_⟩
  · intro r hr
    obtain ⟨p, rfl⟩ := hsurj r
    have h1 := Ideal.mem_map_of_mem (aeval (R := k) x).toRingHom
      (sub_C_eval_mem_span_X_sub_C a p)
    rw [Ideal.map_span, himg] at h1
    have hp : p ∈ vanishingIdeal k {a} := by
      rw [← ha]
      exact hr
    rw [mem_vanishingIdeal_singleton_iff] at hp
    have hev : eval a p = 0 := by
      simpa [aeval_eq_eval] using hp
    simpa [hev] using h1
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hmem : X i - C (a i) ∈ Ideal.comap (aeval (R := k) x).toRingHom m := by
      rw [ha, mem_vanishingIdeal_singleton_iff]
      simp
    simpa using hmem

end HilbertNullstellensatz
