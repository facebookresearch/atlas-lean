/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.GroupTheory.PGroup
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.NoncommRing

/-!
# Jordan decompositions in integral group rings of `2`-groups (Kourovka Notebook Problem 16.104)

For a group `G`, the subring `ℤ[G]` of `ℚ[G]` consists of the elements with integer coefficients.
This file defines two properties of `ℤ[G]`. `HasAJD` says that the semisimple and nilpotent parts of
every element of `ℤ[G]` lie in `ℤ[G]`, and `HasMJD` says that the semisimple and unipotent parts of
every unit of `ℤ[G]` lie in `ℤ[G]`. For finite `2`-groups, `HasAJD` can fail while `HasMJD` holds
only up to a bounded order (`finitelyManyTwoGroupsMJDNotAJD_holds`).

Semisimple over `ℚ` means that the minimal polynomial over `ℚ` is squarefree, which for the perfect
field `ℚ` is the same as separable, and unipotent means that `u - 1` is nilpotent. For finite `G`
both decompositions exist and are unique, so the two properties quantify over every decomposition. A
unit of `ℤ[G]` has its inverse in `ℤ[G]`. A bound on the order of the groups expresses that they
form finitely many isomorphism classes.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 16.104 (A. W. Hales, I. B. S.
Passi) (not read; unverified). UnsolvedMath record UM-00701295 (`KOU-16.104`), dataset
ulamai/UnsolvedMath
v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.IntegralGroupRingJordanDecompositionKourovka16Problem104Wanted

/-- **Elements with integer coefficients.** An element $x$ of the monoid algebra $\mathbb{Q}[G]$
lies in $\mathbb{Z}[G]$ when all its coefficients are integers: for every $g \in G$, the
coefficient of $x$ at $g$ is an integer. -/
def HasIntegralCoeffs {G : Type*} (x : MonoidAlgebra ℚ G) : Prop :=
  ∀ g : G, ∃ z : ℤ, x.coeff g = z

/-- **Additive Jordan decomposition property.** For a group $G$, let $\mathbb{Z}[G]$ be the set
of elements of the rational group algebra $\mathbb{Q}[G]$ all of whose coefficients are integers.
Then $\mathbb{Z}[G]$ has the additive Jordan decomposition property (AJD) when, for all
$a, s, n \in \mathbb{Q}[G]$ such that $a \in \mathbb{Z}[G]$, $a = s + n$, $sn = ns$, $n$ is
nilpotent and the minimal polynomial of $s$ over $\mathbb{Q}$ is squarefree, both $s$ and $n$ lie
in $\mathbb{Z}[G]$.

For finite $G$ every $a \in \mathbb{Q}[G]$ has exactly one such decomposition $a = s + n$, its
Jordan decomposition, so AJD says that the semisimple and nilpotent parts of every
$a \in \mathbb{Z}[G]$ lie in $\mathbb{Z}[G]$. -/
def HasAJD (G : Type*) [Group G] : Prop :=
  ∀ a s n : MonoidAlgebra ℚ G, HasIntegralCoeffs a → a = s + n → Commute s n → IsNilpotent n →
    Squarefree (minpoly ℚ s) → HasIntegralCoeffs s ∧ HasIntegralCoeffs n

/-- **Multiplicative Jordan decomposition property.** For a group $G$, let $\mathbb{Z}[G]$ be
the set of elements of the rational group algebra $\mathbb{Q}[G]$ all of whose coefficients are
integers. Then $\mathbb{Z}[G]$ has the multiplicative Jordan decomposition property (MJD) when,
for all $a, b, s, u \in \mathbb{Q}[G]$ such that $a, b \in \mathbb{Z}[G]$, $ab = ba = 1$,
$a = su$, $su = us$, $u - 1$ is nilpotent and the minimal polynomial of $s$ over $\mathbb{Q}$ is
squarefree, both $s$ and $u$ lie in $\mathbb{Z}[G]$.

Equivalently, for every unit $a$ of $\mathbb{Z}[G]$ and every factorization $a = su$ in
$\mathbb{Q}[G]$ into commuting factors with $s$ semisimple over $\mathbb{Q}$ and $u$ unipotent,
both factors lie in $\mathbb{Z}[G]$; for finite $G$ such a factorization exists and is unique. -/
def HasMJD (G : Type*) [Group G] : Prop :=
  ∀ a b s u : MonoidAlgebra ℚ G, HasIntegralCoeffs a → HasIntegralCoeffs b → a * b = 1 →
    b * a = 1 → a = s * u → Commute s u → IsNilpotent (u - 1) → Squarefree (minpoly ℚ s) →
      HasIntegralCoeffs s ∧ HasIntegralCoeffs u

/-- **Kourovka Problem 16.104.** The proposition that there is a natural number $B$ such that
every finite $2$-group $G$ whose integral group ring $\mathbb{Z}[G]$ has the multiplicative Jordan
decomposition property (MJD) but not the additive Jordan decomposition property (AJD) has order
at most $B$.

In other words, MJD implies AJD for all finite $2$-groups of large enough order. A. W. Hales and
I. B. S. Passi posed the problem of whether this is so. -/
def finitelyManyTwoGroupsMJDNotAJD : Prop :=
  ∃ B : ℕ, ∀ (G : Type) [Group G] [Finite G], IsPGroup 2 G → HasMJD G → ¬ HasAJD G →
    Nat.card G ≤ B

/-! ### The involution of `ℚ[G]` and positivity -/

section GroupRing

open Polynomial

variable {G : Type*} [Group G]

/-- The involution of `ℚ[G]` that inverts the elements of `G`. -/
private noncomputable local instance groupStarRing : StarRing (MonoidAlgebra ℚ G) where
  star x := .ofCoeff (x.coeff.equivMapDomain (Equiv.inv G))
  star_involutive x := by ext g; simp
  star_add x y := by ext g; simp
  star_mul x y := by
    ext g
    change (x * y).coeff g⁻¹ = _
    rw [MonoidAlgebra.coeff_mul_apply_left, MonoidAlgebra.coeff_mul_apply_right,
      Finsupp.sum_equivMapDomain]
    refine Finsupp.sum_congr fun h _ => ?_
    simp [mul_comm]

private lemma coeff_star (x : MonoidAlgebra ℚ G) (g : G) : (star x).coeff g = x.coeff g⁻¹ := rfl

private lemma star_single (g : G) (r : ℚ) :
    star (MonoidAlgebra.single g r) = MonoidAlgebra.single g⁻¹ r := by
  classical
  ext h
  rw [coeff_star, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finsupp.single_apply]
  congr 1
  rw [eq_iff_iff, eq_comm, inv_eq_iff_eq_inv, eq_comm]

private lemma star_qsmul (c : ℚ) (x : MonoidAlgebra ℚ G) : star (c • x) = c • star x := by
  ext g; simp [coeff_star]

private lemma coeff_mul_star_one (x : MonoidAlgebra ℚ G) :
    (x * star x).coeff 1 = ∑ g ∈ x.coeff.support, x.coeff g * x.coeff g := by
  rw [MonoidAlgebra.coeff_mul_apply_left]
  simp [coeff_star, Finsupp.sum]

/-- A positive combination of `x x*` and `y y*` vanishes only for `x = y = 0`. -/
private lemma eq_zero_of_add_mul_star {x y : MonoidAlgebra ℚ G} {c : ℚ} (hc : 0 < c)
    (h : x * star x + c • (y * star y) = 0) : x = 0 ∧ y = 0 := by
  have h1 : (x * star x + c • (y * star y)).coeff 1 = 0 := by rw [h]; rfl
  rw [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul, Finsupp.add_apply, Finsupp.smul_apply,
    coeff_mul_star_one, coeff_mul_star_one, smul_eq_mul] at h1
  have hpos (w : MonoidAlgebra ℚ G) : 0 ≤ ∑ g ∈ w.coeff.support, w.coeff g * w.coeff g :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hzero (w : MonoidAlgebra ℚ G)
      (hw : ∑ g ∈ w.coeff.support, w.coeff g * w.coeff g = 0) : w = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg _)] at hw
    ext g
    by_cases hg : g ∈ w.coeff.support
    · simpa using hw g hg
    · simpa using hg
  have hx := hpos x
  have hy := mul_nonneg hc.le (hpos y)
  exact ⟨hzero x (by linarith), hzero y ((mul_eq_zero.1 (by linarith)).resolve_left hc.ne')⟩

private lemma eq_zero_of_mul_star {x : MonoidAlgebra ℚ G} (h : x * star x = 0) : x = 0 :=
  (eq_zero_of_add_mul_star (y := 0) one_pos (by simp [h])).1

/-- The subring of the elements with integer coefficients. -/
private def intSubring (G : Type*) [Group G] : Subring (MonoidAlgebra ℚ G) where
  carrier := {x | HasIntegralCoeffs x}
  zero_mem' g := ⟨0, by simp⟩
  one_mem' g := by
    classical
    rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  add_mem' {x y} hx hy g := by
    obtain ⟨a, ha⟩ := hx g
    obtain ⟨b, hb⟩ := hy g
    exact ⟨a + b, by simp [ha, hb]⟩
  neg_mem' {x} hx g := by
    obtain ⟨a, ha⟩ := hx g
    exact ⟨-a, by simp [ha]⟩
  mul_mem' {x y} hx hy g := by
    rw [MonoidAlgebra.coeff_mul_apply_left]
    have hsum (s : Finset G) : ∃ z : ℤ, ∑ h ∈ s, x.coeff h * y.coeff (h⁻¹ * g) = z := by
      classical
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert a s ha ih =>
        obtain ⟨z, hz⟩ := ih
        obtain ⟨p, hp⟩ := hx a
        obtain ⟨q, hq⟩ := hy (a⁻¹ * g)
        exact ⟨p * q + z, by rw [Finset.sum_insert ha, hz, hp, hq]; push_cast; ring⟩
    exact hsum _

/-! ### Semisimple elements -/

private lemma squarefree_minpoly {A : Type*} [Ring A] [Algebra ℚ A] {x : A} (hx : IsIntegral ℚ x)
    (h : ∀ p : ℚ[X], aeval x p * aeval x p = 0 → aeval x p = 0) :
    Squarefree (minpoly ℚ x) := by
  refine IsRadical.squarefree (minpoly.ne_zero hx) ?_
  rw [isRadical_iff_pow_one_lt 2 one_lt_two]
  intro p hp
  rw [minpoly.dvd_iff, sq, map_mul] at hp
  exact minpoly.dvd ℚ x (h p hp)

private lemma isIntegral_of_finite [Finite G] (x : MonoidAlgebra ℚ G) : IsIntegral ℚ x := by
  have : Module.Finite ℚ (MonoidAlgebra ℚ G) := inferInstance
  exact Algebra.IsIntegral.isIntegral x

private lemma aeval_mul_intertwine {A : Type*} [Ring A] [Algebra ℚ A] {b b' h : A}
    (key : b * h = h * b') (p : ℚ[X]) : aeval b p * h = h * aeval b' p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
  | monomial k a =>
    have hk (k : ℕ) : b ^ k * h = h * b' ^ k := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, mul_assoc, key, ← mul_assoc, ih, mul_assoc, ← pow_succ]
    rw [aeval_monomial, aeval_monomial, mul_assoc, hk, ← mul_assoc, ← mul_assoc,
      Algebra.commutes]

private lemma star_aeval (b : MonoidAlgebra ℚ G) (p : ℚ[X]) :
    star (aeval b p) = aeval (star b) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, star_add, hp, hq]
  | monomial k a =>
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, star_qsmul,
      star_pow]

/-- An element that commutes with its image under the involution and has square zero is zero. -/
private lemma eq_zero_of_normal {x : MonoidAlgebra ℚ G} (h : Commute x (star x))
    (hx : x * x = 0) : x = 0 := by
  apply eq_zero_of_mul_star
  apply eq_zero_of_mul_star
  rw [star_mul, star_star, h.symm.mul_mul_mul_comm, hx, zero_mul]

/-- An element that commutes with its image under the involution is semisimple. -/
private lemma squarefree_minpoly_of_normal [Finite G] {x : MonoidAlgebra ℚ G}
    (h : Commute x (star x)) : Squarefree (minpoly ℚ x) := by
  refine squarefree_minpoly (isIntegral_of_finite x) fun p => eq_zero_of_normal ?_
  have h1 : Commute (aeval x p) (star x) := aeval_mul_intertwine h.eq p
  rw [star_aeval]
  exact (aeval_mul_intertwine h1.symm.eq p).symm

/-- If `n² = 0` and `c > 0`, then `(1 + n) (1 + c n*)` is semisimple, where `n*` is the image of `n`
under the involution. -/
private lemma squarefree_minpoly_transvection [Finite G] {n : MonoidAlgebra ℚ G} (hn : n * n = 0)
    {c : ℚ} (hc : 0 < c) : Squarefree (minpoly ℚ ((1 + n) * (1 + c • star n))) := by
  obtain ⟨m, hm⟩ : ∃ m, m = star n := ⟨_, rfl⟩
  have hm2 : m * m = 0 := by rw [hm, ← star_mul, hn, star_zero]
  have hsm : star m = n := by rw [hm, star_star]
  rw [← hm]
  obtain ⟨b, hb⟩ : ∃ b, b = (1 + n) * (1 + c • m) := ⟨_, rfl⟩
  have hsb : star b = (1 + c • n) * (1 + m) := by
    rw [hb, star_mul, star_add, star_add, star_one, star_qsmul, hsm, ← hm]
  obtain ⟨h, hh⟩ : ∃ h, h = n * m + c • (m * n) := ⟨_, rfl⟩
  have key : b * h = h * star b := by
    have e1 : n * (n * m) = 0 := by rw [← mul_assoc, hn, zero_mul]
    have e2 : m * (m * n) = 0 := by rw [← mul_assoc, hm2, zero_mul]
    rw [hsb, hb, hh]
    simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc,
      hn, hm2, e1, e2, mul_zero, smul_zero, add_zero, zero_add, smul_add]
    abel
  rw [← hb]
  refine squarefree_minpoly (isIntegral_of_finite b) fun p hp => ?_
  obtain ⟨x, hx⟩ : ∃ x, x = aeval b p := ⟨_, rfl⟩
  rw [← hx] at hp ⊢
  have hxh : x * h = h * star x := by
    rw [hx, star_aeval]
    exact aeval_mul_intertwine key p
  have h1 : (x * n) * star (x * n) + c • ((x * m) * star (x * m)) = 0 := by
    have h0 : x * h * star x = 0 := by
      rw [hxh, mul_assoc, ← star_mul, hp, star_zero, mul_zero]
    rw [star_mul, star_mul, hsm, ← hm, ← h0, hh]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  obtain ⟨hxn, hxm⟩ := eq_zero_of_add_mul_star hc h1
  have hb1 : x * (b - 1) = 0 := by
    have : b - 1 = n + c • m + c • (n * m) := by
      rw [hb]; simp only [mul_add, add_mul, one_mul, mul_one, mul_smul_comm, smul_add]; abel
    rw [this, mul_add, mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc, hxn, hxm]
    simp
  have hb2 : x * star (b - 1) = 0 := by
    have : star (b - 1) = c • n + m + c • (n * m) := by
      rw [star_sub, star_one, hsb]
      simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc]; abel
    rw [this, mul_add, mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc, hxn, hxm]
    simp
  obtain ⟨q, hq⟩ : (X - C 1) ∣ p - C (p.eval 1) := by
    rw [Polynomial.dvd_iff_isRoot]; simp
  have hxq : x = algebraMap ℚ _ (p.eval 1) + (b - 1) * aeval b q := by
    have := congrArg (aeval b) hq
    rw [map_sub, map_mul, map_sub, aeval_X, aeval_C, aeval_C, map_one, ← hx] at this
    rw [← this]; abel
  by_cases h2 : p.eval 1 = 0
  · apply eq_zero_of_mul_star
    have hc1 : aeval b q * (b - 1) = (b - 1) * aeval b q :=
      aeval_mul_intertwine (by rw [sub_mul, mul_sub, one_mul, mul_one]) q
    have h3 : x = aeval b q * (b - 1) := by rw [hc1, hxq, h2, map_zero, zero_add]
    calc x * star x = x * star (aeval b q * (b - 1)) := by rw [← h3]
      _ = x * star (b - 1) * star (aeval b q) := by rw [star_mul, mul_assoc]
      _ = 0 := by rw [hb2, zero_mul]
  · have h3 : x * x = p.eval 1 • x := by
      calc x * x = x * (algebraMap ℚ _ (p.eval 1) + (b - 1) * aeval b q) := by rw [← hxq]
        _ = p.eval 1 • x := by
          rw [mul_add, ← mul_assoc, hb1, zero_mul, add_zero, ← Algebra.commutes,
            ← Algebra.smul_def]
    rw [hp] at h3
    exact (smul_eq_zero.1 h3.symm).resolve_left h2

/-! ### Square-zero elements and idempotents -/

private lemma one_add_mul_one_sub {A : Type*} [Ring A] {x : A} (h : x * x = 0) :
    (1 + x) * (1 - x) = 1 := by
  have : (1 + x) * (1 - x) = 1 - x * x := by noncomm_ring
  rw [this, h, sub_zero]

private lemma one_sub_mul_one_add {A : Type*} [Ring A] {x : A} (h : x * x = 0) :
    (1 - x) * (1 + x) = 1 := by
  have : (1 - x) * (1 + x) = 1 - x * x := by noncomm_ring
  rw [this, h, sub_zero]

/-- If `ℤ[G]` has MJD, then a square-zero element of `ℤ[G]` stays in `ℤ[G]` after multiplication by
an idempotent that commutes with it, is fixed by the involution and has a positive multiple in
`ℤ[G]`. -/
private theorem HasMJD.integral_mul [Finite G] (hG : HasMJD G) {n E : MonoidAlgebra ℚ G}
    (hn : n ∈ intSubring G) (hn2 : n * n = 0) (hE : E * E = E) (hEs : star E = E)
    (hc : E * n = n * E) {M : ℕ} (hM : 0 < M) (hME : (M : ℚ) • E ∈ intSubring G) :
    n * E ∈ intSubring G := by
  obtain ⟨n', hn'⟩ : ∃ n', n' = n * (1 - E) := ⟨_, rfl⟩
  have hE1 : E * (1 - E) = 0 := by rw [mul_sub, mul_one, hE, sub_self]
  have hE1' : (1 - E) * E = 0 := by rw [sub_mul, one_mul, hE, sub_self]
  have hc1 : (1 - E) * n = n * (1 - E) := by rw [sub_mul, mul_sub, hc, one_mul, mul_one]
  have hcs : star n * E = E * star n := by
    have := congrArg star hc
    rwa [star_mul, star_mul, hEs] at this
  have hcs1 : star n * (1 - E) = (1 - E) * star n := by
    rw [sub_mul, mul_sub, hcs, one_mul, mul_one]
  have hn'2 : n' * n' = 0 := by
    rw [hn', mul_assoc, ← mul_assoc (1 - E), hc1, mul_assoc, ← mul_assoc n, hn2, zero_mul]
  have hsn' : star n' = (1 - E) * star n := by rw [hn', star_mul, star_sub, star_one, hEs]
  obtain ⟨m, hm⟩ : ∃ m, m = (M : ℚ) • star n' := ⟨_, rfl⟩
  have hm2 : m * m = 0 := by
    rw [hm, smul_mul_assoc, mul_smul_comm, ← star_mul, hn'2, star_zero, smul_zero, smul_zero]
  have hmi : m ∈ intSubring G := by
    have : m = star n * ((M : ℕ) • (1 : MonoidAlgebra ℚ G) - (M : ℚ) • E) := by
      rw [hm, hsn', ← hcs1, mul_sub, mul_sub, smul_sub, mul_smul_comm, mul_smul_comm,
        Nat.cast_smul_eq_nsmul ℚ M (star n * 1)]
    rw [this]
    exact mul_mem (fun g => hn g⁻¹) (sub_mem (nsmul_mem (one_mem _) _) hME)
  have hEm : E * m = 0 := by
    rw [hm, hsn', mul_smul_comm, ← mul_assoc, hE1, zero_mul, smul_zero]
  have hmE : m * E = 0 := by
    rw [hm, hsn', smul_mul_assoc, mul_assoc, hcs, ← mul_assoc, hE1', zero_mul, smul_zero]
  have hEn' : E * n' = 0 := by rw [hn', ← mul_assoc, hc, mul_assoc, hE1, mul_zero]
  have hn'E : n' * E = 0 := by rw [hn', mul_assoc, hE1', mul_zero]
  have hprod {x : MonoidAlgebra ℚ G} (h1 : E * x = 0) (h2 : x * E = 0) :
      (1 + n * E) * (1 + x) = (1 + x) * (1 + n * E) := by
    have e1 : n * E * x = 0 := by rw [mul_assoc, h1, mul_zero]
    have e2 : x * (n * E) = 0 := by rw [← hc, ← mul_assoc, h2, zero_mul]
    simp only [mul_add, add_mul, mul_one, one_mul, e1, e2]
    abel
  have h1 : 1 + n = (1 + n') * (1 + n * E) := by
    have h2 : n' * (n * E) = 0 := by rw [← hc, ← mul_assoc, hn'E, zero_mul]
    have h3 : n' = n - n * E := by rw [hn', mul_sub, mul_one]
    simp only [mul_add, add_mul, mul_one, one_mul, h2]
    rw [h3]; abel
  have h4 := hG ((1 + n) * (1 + m)) ((1 - m) * (1 - n)) ((1 + n') * (1 + m)) (1 + n * E)
    (mul_mem (add_mem (one_mem _) hn) (add_mem (one_mem _) hmi))
    (mul_mem (sub_mem (one_mem _) hmi) (sub_mem (one_mem _) hn))
    (by rw [mul_assoc, ← mul_assoc (1 + m), one_add_mul_one_sub hm2, one_mul,
          one_add_mul_one_sub hn2])
    (by rw [mul_assoc, ← mul_assoc (1 - n), one_sub_mul_one_add hn2, one_mul,
          one_sub_mul_one_add hm2])
    (by rw [h1, mul_assoc, hprod hEm hmE, ← mul_assoc])
    (by rw [commute_iff_eq, mul_assoc, ← hprod hEm hmE, ← mul_assoc, ← hprod hEn' hn'E,
          mul_assoc])
    ⟨2, by rw [add_sub_cancel_left, sq, mul_assoc, ← mul_assoc E, hc, mul_assoc, ← mul_assoc n,
          hn2, zero_mul]⟩
    (by rw [hm]; exact squarefree_minpoly_transvection hn'2 (by exact_mod_cast hM))
  have h5 : (1 + n * E) - 1 ∈ intSubring G := sub_mem h4.2 (one_mem _)
  rwa [add_sub_cancel_left] at h5

/-! ### Sums over subgroups -/

/-- The group element `g`, as an element of `ℚ[G]`. -/
private noncomputable abbrev el (g : G) : MonoidAlgebra ℚ G := MonoidAlgebra.single g 1

private lemma el_mem (g : G) : el g ∈ intSubring G := by
  classical
  intro h
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

private lemma coeff_el_mul (g h : G) (x : MonoidAlgebra ℚ G) :
    (el g * x).coeff h = x.coeff (g⁻¹ * h) := by
  rw [MonoidAlgebra.coeff_single_mul_apply, one_mul]

private lemma coeff_mul_el (g h : G) (x : MonoidAlgebra ℚ G) :
    (x * el g).coeff h = x.coeff (h * g⁻¹) := by
  rw [MonoidAlgebra.coeff_mul_single_apply, mul_one]

private lemma el_mul_el (g h : G) : el g * el h = el (g * h) := by
  rw [MonoidAlgebra.single_mul_single, one_mul]

private lemma el_pow (g : G) (k : ℕ) : el g ^ k = el (g ^ k) := by
  rw [el, MonoidAlgebra.single_pow, one_pow]

private lemma el_mul_self {g : G} (h : g * g = 1) : el g * el g = 1 := by
  rw [el_mul_el, h]; rfl

private lemma el_commute {g h : G} (H : Commute g h) : Commute (el g) (el h) := by
  rw [commute_iff_eq, el_mul_el, el_mul_el, H.eq]

/-- The sum of the elements of a subgroup. -/
private noncomputable def hat [Finite G] (N : Subgroup G) : MonoidAlgebra ℚ G :=
  ∑ h ∈ (Set.toFinite (N : Set G)).toFinset, el h

private lemma coeff_hat [Finite G] (N : Subgroup G) [DecidablePred (· ∈ N)] (g : G) :
    (hat N).coeff g = if g ∈ N then 1 else 0 := by
  classical
  rw [hat, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

private lemma hat_mem [Finite G] (N : Subgroup G) : hat N ∈ intSubring G :=
  sum_mem fun h _ => el_mem h

private lemma star_hat [Finite G] (N : Subgroup G) : star (hat N) = hat N := by
  classical
  ext g
  rw [coeff_star, coeff_hat, coeff_hat, inv_mem_iff]

private lemma el_mul_hat [Finite G] {N : Subgroup G} {g : G} (hg : g ∈ N) :
    el g * hat N = hat N := by
  classical
  ext h
  rw [coeff_el_mul, coeff_hat, coeff_hat, Subgroup.mul_mem_cancel_left N (inv_mem hg)]

private lemma hat_mul_el [Finite G] {N : Subgroup G} {g : G} (hg : g ∈ N) :
    hat N * el g = hat N := by
  classical
  ext h
  rw [coeff_mul_el, coeff_hat, coeff_hat, Subgroup.mul_mem_cancel_right N (inv_mem hg)]

private lemma coeff_hat_mul [Finite G] (N : Subgroup G) (x : MonoidAlgebra ℚ G) (g : G) :
    (hat N * x).coeff g = ∑ h ∈ (Set.toFinite (N : Set G)).toFinset, x.coeff (h⁻¹ * g) := by
  rw [hat, Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun h _ => coeff_el_mul h g x

private lemma hat_mul_of_fixed [Finite G] {N : Subgroup G} {x : MonoidAlgebra ℚ G}
    (h : ∀ g ∈ N, el g * x = x) : hat N * x = (Nat.card N : ℚ) • x := by
  rw [hat, Finset.sum_mul, Finset.sum_congr rfl fun g hg => h g (by simpa using hg),
    Finset.sum_const, ← Set.ncard_eq_toFinset_card (N : Set G), Nat.cast_smul_eq_nsmul]
  rfl

private lemma commute_hat [Finite G] {Y : Subgroup G} {x : MonoidAlgebra ℚ G}
    (h : ∀ k ∈ Y, Commute (el k) x) : Commute (hat Y) x :=
  Commute.sum_left _ _ _ fun k hk => h k (by simpa using hk)

private lemma commute_hat_zpowers [Finite G] {b g : G} (h : Commute b g) :
    Commute (hat (Subgroup.zpowers b)) (el g) := by
  apply commute_hat
  rintro _ ⟨k, rfl⟩
  exact el_commute (h.zpow_left k)

private lemma commute_el_hat [Finite G] {N : Subgroup G} {g : G}
    (hg : ∀ w, w ∈ N ↔ g * w * g⁻¹ ∈ N) : Commute (el g) (hat N) := by
  classical
  ext h
  rw [coeff_el_mul, coeff_mul_el, coeff_hat, coeff_hat, hg (g⁻¹ * h)]
  simp

/-- The average of the elements of a subgroup. -/
private noncomputable def idem [Finite G] (N : Subgroup G) : MonoidAlgebra ℚ G :=
  (Nat.card N : ℚ)⁻¹ • hat N

private lemma card_ne_zero [Finite G] (N : Subgroup G) : (Nat.card N : ℚ) ≠ 0 := by
  exact_mod_cast Nat.card_pos.ne'

private lemma card_smul_idem [Finite G] (N : Subgroup G) : (Nat.card N : ℚ) • idem N = hat N := by
  rw [idem, smul_smul, mul_inv_cancel₀ (card_ne_zero N), one_smul]

private lemma el_mul_idem [Finite G] {N : Subgroup G} {g : G} (hg : g ∈ N) :
    el g * idem N = idem N := by
  rw [idem, mul_smul_comm, el_mul_hat hg]

private lemma hat_mul_idem [Finite G] {M N : Subgroup G} (h : M ≤ N) :
    hat M * idem N = (Nat.card M : ℚ) • idem N :=
  hat_mul_of_fixed fun _ hg => el_mul_idem (h hg)

private lemma idem_mul_of_fixed [Finite G] {N : Subgroup G} {x : MonoidAlgebra ℚ G}
    (h : ∀ g ∈ N, el g * x = x) : idem N * x = x := by
  rw [idem, smul_mul_assoc, hat_mul_of_fixed h, smul_smul, inv_mul_cancel₀ (card_ne_zero N),
    one_smul]

private lemma idem_mul_idem [Finite G] (N : Subgroup G) : idem N * idem N = idem N :=
  idem_mul_of_fixed fun _ hg => el_mul_idem hg

private lemma commute_idem_zpowers [Finite G] {b g : G} (h : Commute b g) :
    Commute (idem (Subgroup.zpowers b)) (el g) :=
  (commute_hat_zpowers h).smul_left _

private lemma coeff_el_mul_idem [Finite G] (N : Subgroup G) [DecidablePred (· ∈ N)] (g : G) :
    (el g * idem N).coeff 1 = (Nat.card N : ℚ)⁻¹ * if g ∈ N then 1 else 0 := by
  rw [idem, mul_smul_comm, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_el_mul, mul_one,
    coeff_hat, smul_eq_mul]
  simp only [inv_mem_iff]

/-- If `ℤ[G]` has MJD, then a square-zero element of `ℤ[G]` that commutes with the average of a
subgroup stays in `ℤ[G]` after multiplication by that average. -/
private theorem HasMJD.mul_idem_mem [Finite G] (hG : HasMJD G) {n : MonoidAlgebra ℚ G}
    (hn : n ∈ intSubring G) (hn2 : n * n = 0) (N : Subgroup G) (hc : idem N * n = n * idem N) :
    n * idem N ∈ intSubring G :=
  hG.integral_mul hn hn2 (idem_mul_idem N) (by rw [idem, star_qsmul, star_hat]) hc
    (M := Nat.card N) Nat.card_pos (by rw [card_smul_idem]; exact hat_mem N)

/-- If `ℤ[G]` has MJD, and `g` and the subgroup `Y` commute with the sum of the subgroup `N`, then
`N ≤ Y`, or `g⁻¹ y g ∈ Y N` for every `y ∈ Y`. -/
private theorem HasMJD.le_or_conj_mem [Finite G] (hG : HasMJD G) (Y N : Subgroup G)
    (hY : ∀ k ∈ Y, Commute (el k) (hat N)) {g : G} (hg : Commute (el g) (hat N)) {y : G}
    (hy : y ∈ Y) : N ≤ Y ∨ ∃ a ∈ Y, ∃ b ∈ N, g⁻¹ * y * g = a * b := by
  classical
  by_contra! hcon
  obtain ⟨hNY, hconj⟩ := hcon
  obtain ⟨n, hn⟩ : ∃ n, n = (1 - el y⁻¹) * (el g * hat Y) := ⟨_, rfl⟩
  have hYy : hat Y * (1 - el y⁻¹) = 0 := by
    rw [mul_sub, mul_one, hat_mul_el (inv_mem hy), sub_self]
  have hcomm : idem N * n = n * idem N := by
    have h1 : Commute n (hat N) := by
      rw [hn]
      exact ((Commute.one_left _).sub_left (hY _ (inv_mem hy))).mul_left
        (hg.mul_left (commute_hat hY))
    rw [idem, smul_mul_assoc, mul_smul_comm, h1.eq]
  have hint : n ∈ intSubring G := by
    rw [hn]
    exact mul_mem (sub_mem (one_mem _) (el_mem _)) (mul_mem (el_mem g) (hat_mem Y))
  obtain ⟨z, hz⟩ := hG.mul_idem_mem hint
    (by rw [hn, mul_assoc, mul_assoc (el g), ← mul_assoc (hat Y), hYy]; simp) N hcomm g
  have h1 : n * idem N = (Nat.card N : ℚ)⁻¹ • ((el g * (hat Y * hat N)) -
      el y⁻¹ * (el g * (hat Y * hat N))) := by
    rw [idem, mul_smul_comm, hn, sub_mul, one_mul, sub_mul]
    simp only [mul_assoc]
  have h2 : (hat Y * hat N).coeff (g⁻¹ * y * g) = 0 := by
    rw [coeff_hat_mul]
    refine Finset.sum_eq_zero fun h hh => ?_
    rw [coeff_hat, ite_eq_right]
    intro h3
    exact hconj h (by simpa using hh) _ h3 (by simp)
  have h3 : (hat Y * hat N).coeff 1 = Nat.card (Y ⊓ N : Subgroup G) := by
    rw [coeff_hat_mul]
    simp only [mul_one, coeff_hat, inv_mem_iff]
    rw [Finset.sum_boole]
    congr 1
    rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1
    ext h
    simp
  rw [h1, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_sub, Finsupp.smul_apply,
    Finsupp.sub_apply, coeff_el_mul, coeff_el_mul, coeff_el_mul, inv_mul_cancel, inv_inv, h3,
    ← mul_assoc, h2, sub_zero, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ (card_ne_zero N)] at hz
  have h4 : (Nat.card (Y ⊓ N : Subgroup G) : ℤ) = Nat.card N * z := by exact_mod_cast hz
  have h5 : Nat.card (Y ⊓ N : Subgroup G) < Nat.card N := by
    refine lt_of_le_of_ne (Subgroup.card_le_of_le inf_le_right) fun h => hNY ?_
    exact inf_eq_right.1 (Subgroup.eq_of_le_of_card_ge (inf_le_right : Y ⊓ N ≤ N) h.ge)
  have h6 : 0 < Nat.card (Y ⊓ N : Subgroup G) := Nat.card_pos
  have h7 : 0 < z := by
    by_contra! h
    nlinarith [Nat.card_pos (α := N)]
  nlinarith [Nat.card_pos (α := N)]

/-! ### Pairs of elements with a central commutator of order two -/

private lemma comm_sq_of_twist {u v z : G} (hzz : z * z = 1) (hzu : Commute z u)
    (huv : v * u = u * v * z) : Commute (u ^ 2) v := by
  rw [commute_iff_eq, sq, ← mul_assoc, huv, mul_assoc (u * v), hzu.eq, mul_assoc u v,
    ← mul_assoc v, huv]
  simp only [mul_assoc, hzz, mul_one]

private lemma twist_symm {u v z : G} (hzz : z * z = 1) (huv : v * u = u * v * z) :
    u * v = v * u * z := by
  rw [huv, mul_assoc, hzz, mul_one]

private lemma not_commute_of_twist {u v z : G} (hz1 : z ≠ 1) (huv : v * u = u * v * z) :
    ¬ Commute v u := fun h => hz1 (by rw [h.eq] at huv; simpa using huv.symm)

private lemma eq_one_or_eq_of_mem_zpowers {w t : G} (hw : w ^ 2 = 1)
    (ht : t ∈ Subgroup.zpowers w) : t = 1 ∨ t = w := by
  obtain ⟨m, rfl⟩ := ht
  have h : w ^ (2 : ℤ) = 1 := by rw [zpow_ofNat, hw]
  rcases Int.even_or_odd' m with ⟨m, rfl | rfl⟩
  · exact Or.inl (by change w ^ (2 * m) = 1; rw [zpow_mul, h, one_zpow])
  · exact Or.inr (by
      change w ^ (2 * m + 1) = w
      rw [zpow_add, zpow_mul, h, one_zpow, one_mul, zpow_one])

private lemma not_mem_zpowers_sq (h2 : IsPGroup 2 G) {g : G} (hg : g ≠ 1) :
    g ∉ Subgroup.zpowers (g ^ 2) := by
  rintro ⟨k, hk⟩
  have h1 : g ^ (2 * k - 1) = 1 := by
    rw [zpow_sub, zpow_mul, zpow_one, zpow_ofNat]
    simpa using mul_inv_eq_one.2 hk
  have h3 := ((Int.natCast_dvd_natCast.2 (h2.dvd_orderOf hg)).trans
    (orderOf_dvd_iff_zpow_eq_one.2 h1))
  omega

/-- For an element `z` with `z² = 1` and an idempotent `Q` that commutes with it, the product `f` of
`(1 - z) / 2` and `Q` is an idempotent with `z f = -f`, and it commutes with every element of `G`
that commutes with `z` and `Q`. -/
private lemma exists_corner {z : G} (hzz : z * z = 1) {Q : MonoidAlgebra ℚ G} (hQQ : Q * Q = Q)
    (hQz : Commute Q (el z)) :
    ∃ f, (2 : ℚ) • f = (1 - el z) * Q ∧ f * f = f ∧ el z * f = -f ∧
      ∀ g, Commute z g → Commute Q (el g) → Commute f (el g) := by
  have hZZ := el_mul_self hzz
  obtain ⟨P, hP⟩ : ∃ P : MonoidAlgebra ℚ G, P = (1 / 2 : ℚ) • (1 - el z) := ⟨_, rfl⟩
  have hPP : P * P = P := by
    have h : (1 - el z) * (1 - el z) = (2 : ℚ) • (1 - el z) := by
      rw [mul_sub, sub_mul, sub_mul, hZZ, one_mul, one_mul, mul_one, two_smul]; abel
    rw [hP, smul_mul_smul_comm, h, smul_smul]
    norm_num
  have hPQ : Commute Q P := by
    rw [hP]; exact ((Commute.one_right Q).sub_right hQz).smul_right _
  refine ⟨P * Q, ?_, ?_, ?_, fun g hg hQg => ?_⟩
  · rw [hP, smul_mul_assoc, smul_smul]; norm_num
  · rw [hPQ.mul_mul_mul_comm, hPP, hQQ]
  · have : el z * P = -P := by
      rw [hP, mul_smul_comm, mul_sub, hZZ, mul_one, ← smul_neg, neg_sub]
    rw [← mul_assoc, this, neg_mul]
  · have h : Commute P (el g) := by
      rw [hP]; exact ((Commute.one_left _).sub_left (el_commute hg)).smul_left _
    exact h.mul_left hQg

private lemma corner_mul {f x y : MonoidAlgebra ℚ G} (hf : f * f = f) (hy : Commute f y) :
    x * f * (y * f) = x * y * f := by
  rw [mul_assoc, ← mul_assoc f, hy.eq, mul_assoc y, hf, mul_assoc]

/-! ### Two square-zero elements that contradict MJD -/

private lemma mul_mul_of_eq {R : Type*} [Ring R] {x y z : R} (h : x * y = z) (w : R) :
    x * (y * w) = z * w := by
  rw [← mul_assoc, h]

private lemma sq_zero_one {R : Type*} [Ring R] {f A B I : R} (fA : f * A = A) (Af : A * f = A)
    (BA : B * A = -(A * B)) (AI : A * I = I * A) (BI : B * I = I * B) (II : I * I = -f)
    (B4 : B * (B * (B * B)) = f) :
    (A * (f + I - (I + B * B) * B)) * (A * (f + I - (I + B * B) * B)) = 0 := by
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, Af, BA, AI, B4, mul_mul_of_eq fA,
    mul_mul_of_eq BA, mul_mul_of_eq AI, mul_mul_of_eq BI, mul_mul_of_eq II, mul_neg, neg_mul,
    neg_neg]
  abel

private lemma sq_zero_two {R : Type*} [Ring R] {f A B C : R} (fA : f * A = A) (fB : f * B = B)
    (BA : B * A = -(A * B)) (AC : A * C = C * A) (BC : B * C = C * B) (AA : A * A = -f)
    (C6 : C * (C * (C * (C * (C * C)))) = -(f + C * C + C * (C * (C * C)))) :
    (((f + C) * A + C + C * C + C * (C * C) + C * (C * (C * (C * C)))) * B) *
      (((f + C) * A + C + C * C + C * (C * C) + C * (C * (C * (C * C)))) * B) = 0 := by
  have C6' (y : R) : C * (C * (C * (C * (C * (C * y))))) =
      -(f * y + C * (C * y) + C * (C * (C * (C * y)))) := by
    simpa only [mul_assoc, neg_mul, add_mul] using congrArg (· * y) C6
  simp only [mul_add, add_mul, mul_assoc, fA, mul_mul_of_eq fA, mul_mul_of_eq fB,
    mul_mul_of_eq BA, mul_mul_of_eq AC, mul_mul_of_eq BC, mul_mul_of_eq AA, C6', mul_neg, neg_mul,
    neg_neg, neg_add]
  abel

private lemma no_ratio [Finite G] {M N : Subgroup G} (hMN : M ≤ N) (hne : ¬ N ≤ M) {w : ℤ}
    (h : (Nat.card M : ℚ) * (Nat.card N : ℚ)⁻¹ = w) : False := by
  rw [← div_eq_mul_inv, div_eq_iff (card_ne_zero N)] at h
  have h1 : (Nat.card M : ℤ) = w * Nat.card N := by exact_mod_cast h
  have h2 : 0 < Nat.card M := Nat.card_pos
  have h3 : Nat.card M < Nat.card N :=
    lt_of_le_of_ne (Subgroup.card_le_of_le hMN) fun h => hne
      (Subgroup.eq_of_le_of_card_ge hMN h.ge).ge
  have h4 : 0 < w := by
    by_contra! h
    nlinarith
  nlinarith

/-- MJD fails for a finite `2`-group containing elements `a`, `b` whose commutator is a central
element `z` of order two of `⟨a, b⟩`, when `b² ≠ 1`, `z ∉ ⟨b⟩` and `z` is the square of an element
that commutes with `a` and `b`. -/
private theorem HasMJD.false_of_sqrt [Finite G] (h2 : IsPGroup 2 G) (hG : HasMJD G) {a b z i : G}
    (hzz : z * z = 1) (hza : Commute z a) (hzb : Commute z b) (hba : b * a = a * b * z)
    (hia : Commute i a) (hib : Commute i b) (hii : i * i = z) (hzb' : z ∉ Subgroup.zpowers b)
    (hb2 : b ^ 2 ≠ 1) : False := by
  classical
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, N₀ = Subgroup.zpowers (b ^ 4) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = Subgroup.zpowers (b ^ 2) := ⟨_, rfl⟩
  have hNle : N₀ ≤ N := by
    rw [hN₀, hN, Subgroup.zpowers_le]
    exact ⟨2, by simp [← pow_mul]⟩
  have hNb : N ≤ Subgroup.zpowers b := by
    rw [hN, Subgroup.zpowers_le]
    exact ⟨2, by simp⟩
  have hb2a : Commute (b ^ 2) a := comm_sq_of_twist hzz hzb (twist_symm hzz hba)
  have hb4a : Commute (b ^ 4) a := by
    have := hb2a.pow_left 2
    rwa [← pow_mul] at this
  have hiz : Commute i z := by rw [← hii]; exact (Commute.refl i).mul_right (Commute.refl i)
  have hQ (g : G) (hg : Commute (b ^ 4) g) : Commute (idem N₀) (el g) := by
    rw [hN₀]; exact commute_idem_zpowers hg
  obtain ⟨f, hf, hff, hzf, hfc⟩ :=
    exists_corner hzz (idem_mul_idem N₀) (hQ z (hzb.symm.pow_left 4))
  have hfa : Commute f (el a) := hfc a hza (hQ a hb4a)
  have hfb : Commute f (el b) := hfc b hzb (hQ b ((Commute.refl b).pow_left 4))
  have hfi : Commute f (el i) := hfc i hiz.symm (hQ i (hib.symm.pow_left 4))
  have hfb4 : f * el (b ^ 4) = f := by
    have h1 : (2 : ℚ) • (f * el (b ^ 4)) = (2 : ℚ) • f := by
      rw [← smul_mul_assoc, hf, mul_assoc, (hQ _ (Commute.refl _)).eq,
        el_mul_idem (by rw [hN₀]; exact Subgroup.mem_zpowers _)]
    exact smul_right_injective _ (two_ne_zero (α := ℚ)) h1
  have key := sq_zero_one (f := f) (A := el a * f) (B := el b * f) (I := el i * f)
    (by rw [← mul_assoc, hfa.eq, mul_assoc, hff]) (by rw [mul_assoc, hff])
    (by rw [corner_mul hff hfa, corner_mul hff hfb, el_mul_el, hba, ← el_mul_el, ← el_mul_el,
          mul_assoc, hzf, mul_neg])
    (by rw [corner_mul hff hfi, corner_mul hff hfa, (el_commute hia).eq])
    (by rw [corner_mul hff hfi, corner_mul hff hfb, (el_commute hib).eq])
    (by rw [corner_mul hff hfi, el_mul_el, hii, hzf])
    (by
      have h1 : el b * (el b * (el b * el b)) = el (b ^ 4) := by
        simp only [el_mul_el, pow_succ, pow_zero, one_mul, mul_assoc]
      rw [corner_mul hff hfb, corner_mul hff (hfb.mul_right hfb),
        corner_mul hff (hfb.mul_right (hfb.mul_right hfb)), h1,
        ← (hfc _ (hzb.pow_right 4) (hQ _ (Commute.refl _))).eq, hfb4])
  obtain ⟨X, hX⟩ : ∃ X, X = 1 + el i - (el i + el b * el b) * el b := ⟨_, rfl⟩
  have hXc {y : MonoidAlgebra ℚ G} (h1 : Commute y (el i)) (h3 : Commute y (el b)) :
      Commute y X := by
    rw [hX]
    exact ((Commute.one_right y).add_right h1).sub_right
      ((h1.add_right (h3.mul_right h3)).mul_right h3)
  have hx : el a * f * (f + el i * f - (el i * f + el b * f * (el b * f)) * (el b * f)) =
      el a * X * f := by
    rw [corner_mul hff hfb, ← add_mul, corner_mul hff hfb,
      show f + el i * f - (el i + el b * el b) * el b * f = X * f by
        rw [hX, sub_mul (1 + el i), add_mul 1 (el i), one_mul], corner_mul hff (hXc hfi hfb)]
  rw [hx] at key
  -- the square-zero element of `ℤ[G]`
  have hn : (1 - el z) * (hat N₀ * (el a * X)) = (2 * Nat.card N₀ : ℚ) • (el a * X * f) := by
    rw [← card_smul_idem N₀, smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← hf, smul_mul_assoc,
      smul_smul, (hfa.mul_right (hXc hfi hfb)).eq, mul_comm (2 : ℚ)]
  have hint : (1 - el z) * (hat N₀ * (el a * X)) ∈ intSubring G := by
    rw [hX]
    exact mul_mem (sub_mem (one_mem _) (el_mem _)) (mul_mem (hat_mem _) (mul_mem (el_mem _)
      (sub_mem (add_mem (one_mem _) (el_mem _)) (mul_mem (add_mem (el_mem _)
        (mul_mem (el_mem _) (el_mem _))) (el_mem _)))))
  have hNc (g : G) (hg : Commute (b ^ 2) g) : Commute (idem N) (el g) := by
    rw [hN]; exact commute_idem_zpowers hg
  have hNa := hNc a hb2a
  have hNb' := hNc b ((Commute.refl b).pow_left 2)
  have hNX := hXc (hNc i (hib.symm.pow_left 2)) hNb'
  obtain ⟨w, hw⟩ := hG.mul_idem_mem hint
    (by rw [hn, smul_mul_smul_comm, key, smul_zero]) N
    (by
      have hN₀c : Commute (idem N) (hat N₀) := by
        rw [hN₀]
        refine (commute_hat ?_).symm
        rintro _ ⟨k, rfl⟩
        exact (hNc _ (((Commute.refl b).pow_pow 2 4).zpow_right k)).symm
      exact (((Commute.one_right _).sub_right (hNc z (hzb.symm.pow_left 2))).mul_right
        (hN₀c.mul_right (hNa.mul_right hNX))).eq) a
  have hXN : X * idem N = (1 + el i - (el i + 1) * el b) * idem N := by
    have e1 : el b * el b * el b * idem N = el b * idem N := by
      rw [mul_assoc (el b * el b), ← hNb'.eq, ← mul_assoc, el_mul_el, ← sq,
        el_mul_idem (by rw [hN]; exact Subgroup.mem_zpowers _)]
    rw [hX, add_mul (el i) (el b * el b), add_mul (el i) 1, one_mul, sub_mul, sub_mul,
      add_mul (el i * el b), add_mul (el i * el b), e1]
  have h3 : (1 - el z) * (hat N₀ * (el a * X)) * idem N = (Nat.card N₀ : ℚ) •
      (el a * ((el 1 + el i - el (i * b) - el b - el z - el (z * i) + el (z * i * b) +
        el (z * b)) * idem N)) := by
    have e1 : hat N₀ * (el a * X) * idem N = (Nat.card N₀ : ℚ) • (el a * (X * idem N)) := by
      rw [mul_assoc, mul_assoc, ← hNX.eq, ← mul_assoc (el a), ← hNa.eq, mul_assoc, ← mul_assoc,
        hat_mul_idem hNle, smul_mul_assoc]
    have e2 : (1 - el z) * el a = el a * (1 - el z) := by
      rw [sub_mul, mul_sub, one_mul, mul_one, (el_commute hza).eq]
    rw [mul_assoc, e1, mul_smul_comm, hXN, ← mul_assoc, ← mul_assoc, e2, mul_assoc, mul_assoc,
      ← mul_assoc (1 - el z)]
    congr 3
    simp only [← el_mul_el, show el (1 : G) = 1 from rfl]
    noncomm_ring
  -- its coefficient at `a` is not an integer
  have hz' : z ∉ N := fun h => hzb' (hNb h)
  have hi' : i ∉ Subgroup.zpowers b := fun h => hzb' (by rw [← hii]; exact mul_mem h h)
  have hzi : z * i ∉ Subgroup.zpowers b := fun h => hzb' (by
    have := mul_mem h h
    rwa [mul_assoc, ← mul_assoc i, hiz.eq, mul_assoc, hii, ← mul_assoc, hzz, one_mul] at this)
  have hbb := Subgroup.mem_zpowers b
  have hbN : b ∉ N := by
    rw [hN]; exact not_mem_zpowers_sq h2 (by rintro rfl; simp at hb2)
  have c1 : i ∉ N := fun h => hi' (hNb h)
  have c2 : i * b ∉ N := fun h => hi' ((Subgroup.mul_mem_cancel_right _ hbb).1 (hNb h))
  have c3 : z * i ∉ N := fun h => hzi (hNb h)
  have c4 : z * i * b ∉ N := fun h => hzi ((Subgroup.mul_mem_cancel_right _ hbb).1 (hNb h))
  have c5 : z * b ∉ N := fun h => hzb' ((Subgroup.mul_mem_cancel_right _ hbb).1 (hNb h))
  rw [h3, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_el_mul, inv_mul_cancel, smul_eq_mul]
    at hw
  simp only [add_mul, sub_mul, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub, Finsupp.add_apply,
    Finsupp.sub_apply, coeff_el_mul_idem, one_mem, c1, c2, c3, c4, c5, hz', hbN, ite_true,
    ite_false, mul_one, mul_zero, add_zero, sub_zero] at hw
  refine no_ratio hNle (fun h => ?_) hw
  have h5 : b ^ 2 ∈ N₀ := h (by rw [hN]; exact Subgroup.mem_zpowers _)
  rw [hN₀, show b ^ 4 = (b ^ 2) ^ 2 by rw [← pow_mul]] at h5
  exact not_mem_zpowers_sq h2 hb2 h5

/-- MJD fails for a finite group containing elements `a`, `b` whose commutator `z = a²` has order
two and commutes with `b`, when an element `c` of order eight with `c⁴ ≠ z` commutes with `a` and
`b`. -/
private theorem HasMJD.false_of_order_eight [Finite G] (hG : HasMJD G) {a b z c : G} (hz1 : z ≠ 1)
    (hzz : z * z = 1) (haa : a * a = z) (hzb : Commute z b) (hba : b * a = a * b * z)
    (hca : Commute c a) (hcb : Commute c b) (hc8 : c ^ 8 = 1) (hc4 : c ^ 4 ≠ 1)
    (hzc : z ≠ c ^ 4) : False := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, M = Subgroup.zpowers (c ^ 2) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = Subgroup.zpowers (c ^ 4) := ⟨_, rfl⟩
  have hza : Commute z a := by rw [← haa]; exact (Commute.refl a).mul_left (Commute.refl a)
  have hcz : Commute c z := by rw [← haa]; exact hca.mul_right hca
  have hQ (g : G) (hg : Commute c g) : Commute (1 - idem M) (el g) := by
    rw [hM]; exact (Commute.one_left _).sub_left (commute_idem_zpowers (hg.pow_left 2))
  obtain ⟨f, hf, hff, hzf, hfc⟩ := exists_corner hzz (Q := 1 - idem M)
    (by rw [mul_sub, sub_mul, sub_mul, idem_mul_idem]; simp) (hQ z hcz)
  have hfa : Commute f (el a) := hfc a hza (hQ a hca)
  have hfb : Commute f (el b) := hfc b hzb (hQ b hcb)
  have hfC : Commute f (el c) := hfc c hcz.symm (hQ c (Commute.refl c))
  obtain ⟨S, hS⟩ : ∃ S, S = 1 + el c ^ 2 + el c ^ 4 + el c ^ 6 := ⟨_, rfl⟩
  have hSf : S * f = 0 := by
    have h1 : el (c ^ 2) * S = S := by
      have h8 : el c ^ 8 = 1 := by rw [el_pow, hc8]; rfl
      rw [hS, ← el_pow]
      simp only [mul_add, mul_one, ← pow_add]
      rw [show 2 + 6 = 8 from rfl, h8]; abel
    have h3 : idem M * S = S := by
      apply idem_mul_of_fixed
      intro g hg
      rw [hM] at hg
      obtain ⟨k, rfl⟩ := mem_powers_iff_mem_zpowers.2 hg
      change el ((c ^ 2) ^ k) * S = S
      induction k with
      | zero => rw [pow_zero]; exact one_mul _
      | succ k ih => rw [pow_succ, ← el_mul_el, mul_assoc, h1, ih (pow_mem
          (Subgroup.mem_zpowers _) k)]
    have h4 : (2 : ℚ) • (f * S) = 0 := by
      rw [← smul_mul_assoc, hf, mul_assoc, sub_mul 1 (idem M), one_mul, h3, sub_self, mul_zero]
    have h5 : Commute f S := by
      rw [hS]
      exact (((Commute.one_right f).add_right (hfC.pow_right 2)).add_right
        (hfC.pow_right 4)).add_right (hfC.pow_right 6)
    rw [← h5.eq]
    exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
  have hcf₁ : el c * f * (el c * f) = el c ^ 2 * f := by rw [corner_mul hff hfC, sq]
  have hcf (k : ℕ) : el c * f * (el c ^ k * f) = el c ^ (k + 1) * f := by
    rw [corner_mul hff (hfC.pow_right k), pow_succ']
  have hfa' : f * (el a * f) = el a * f := by rw [← mul_assoc, hfa.eq, mul_assoc, hff]
  have hfb' : f * (el b * f) = el b * f := by rw [← mul_assoc, hfb.eq, mul_assoc, hff]
  have key := sq_zero_two (f := f) (A := el a * f) (B := el b * f) (C := el c * f) hfa' hfb'
    (by rw [corner_mul hff hfa, corner_mul hff hfb, el_mul_el, hba, ← el_mul_el, ← el_mul_el,
          mul_assoc, hzf, mul_neg])
    (by rw [corner_mul hff hfC, corner_mul hff hfa, (el_commute hca).eq])
    (by rw [corner_mul hff hfC, corner_mul hff hfb, (el_commute hcb).eq])
    (by rw [corner_mul hff hfa, el_mul_el, haa, hzf])
    (by
      rw [hcf₁, hcf, hcf, hcf, hcf, eq_neg_iff_add_eq_zero, ← hSf, hS]
      simp only [add_mul, one_mul]
      abel)
  obtain ⟨X, hX⟩ : ∃ X, X = (1 + el c) * el a + el c + el c ^ 2 + el c ^ 3 + el c ^ 5 := ⟨_, rfl⟩
  have hx : ((f + el c * f) * (el a * f) + el c * f + el c * f * (el c * f) +
      el c * f * (el c * f * (el c * f)) +
      el c * f * (el c * f * (el c * f * (el c * f * (el c * f))))) * (el b * f) =
      X * el b * f := by
    rw [hcf₁, hcf, hcf, hcf, show f + el c * f = (1 + el c) * f by rw [add_mul, one_mul],
      corner_mul hff hfa, ← add_mul, ← add_mul, ← add_mul, ← add_mul, corner_mul hff hfb, hX]
  rw [hx] at key
  have hXc {y : MonoidAlgebra ℚ G} (h1 : Commute y (el c)) (h3 : Commute y (el a)) :
      Commute y X := by
    rw [hX]
    exact ((((((Commute.one_right y).add_right h1).mul_right h3).add_right h1).add_right
      (h1.pow_right 2)).add_right (h1.pow_right 3)).add_right (h1.pow_right 5)
  -- the square-zero element of `ℤ[G]`
  have hn : (el c ^ 2 - 1) * ((1 - el z) * (X * el b)) =
      (2 : ℚ) • ((el c ^ 2 - 1) * (X * el b * f)) := by
    have e1 : (el c ^ 2 - 1) * (1 - idem M) = el c ^ 2 - 1 := by
      rw [mul_sub, mul_one, sub_mul, one_mul, el_pow,
        el_mul_idem (by rw [hM]; exact Subgroup.mem_zpowers _), sub_self, sub_zero]
    have e2 : Commute (1 - idem M) (1 - el z) := (Commute.one_right _).sub_right (hQ z hcz)
    rw [← ((hXc hfC hfa).mul_right hfb).eq, ← mul_smul_comm, ← smul_mul_assoc, hf, ← e2.eq,
      mul_assoc (1 - idem M), ← mul_assoc _ (1 - idem M), e1]
  have hCY : Commute (el c ^ 2 - 1) (X * el b * f) := by
    have h1 : Commute (el c) (X * el b * f) := ((hXc (Commute.refl _)
      (el_commute hca)).mul_right (el_commute hcb)).mul_right hfC.symm
    exact (h1.pow_left 2).sub_left (Commute.one_left _)
  have hint : (el c ^ 2 - 1) * ((1 - el z) * (X * el b)) ∈ intSubring G := by
    have h1 : el c ∈ intSubring G := el_mem _
    rw [hX]
    exact mul_mem (sub_mem (pow_mem h1 2) (one_mem _)) (mul_mem (sub_mem (one_mem _) (el_mem _))
      (mul_mem (add_mem (add_mem (add_mem (add_mem (mul_mem (add_mem (one_mem _) h1) (el_mem _))
        h1) (pow_mem h1 2)) (pow_mem h1 3)) (pow_mem h1 5)) (el_mem _)))
  have hNc (g : G) (hg : Commute c g) : Commute (idem N) (el g) := by
    rw [hN]; exact commute_idem_zpowers (hg.pow_left 4)
  have hNC := hNc c (Commute.refl c)
  obtain ⟨w, hw⟩ := hG.mul_idem_mem hint
    (by rw [hn, smul_mul_smul_comm, hCY.symm.mul_mul_mul_comm, key, mul_zero, smul_zero]) N
    ((((hNC.pow_right 2).sub_right (Commute.one_right _)).mul_right
      (((Commute.one_right _).sub_right (hNc z hcz)).mul_right
        ((hXc hNC (hNc a hca)).mul_right (hNc b hcb)))).eq) b
  have h3 : (el c ^ 2 - 1) * ((1 - el z) * (X * el b)) * idem N =
      ((el (c ^ 2 * a) + el (c ^ 3 * a) - el (1 * a) - el (c * a) - el (z * c ^ 2 * a)
        - el (z * c ^ 3 * a) + el (z * a) + el (z * c * a) + el (c ^ 4) + el (c ^ 7)
        - el (c ^ 1) - el (c ^ 2) - el (z * c ^ 4) - el (z * c ^ 7) + el (z * c ^ 1)
        + el (z * c ^ 2)) * idem N) * el b := by
    have hZC : el c * el z = el z * el c := (el_commute hcz).eq
    rw [mul_assoc _ (idem N) (el b), (hNc b hcb).eq, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    congr 2
    simp only [← el_mul_el, ← el_pow, hX, one_mul]
    simp only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, mul_one,
      mul_assoc, hZC, mul_mul_of_eq hZC]
    abel
  -- its coefficient at `b` is not an integer
  rw [h3, coeff_mul_el, mul_inv_cancel] at hw
  have hNsq {g : G} (hg : g ∈ N) : g ^ 2 = 1 := by
    rw [hN] at hg
    rcases eq_one_or_eq_of_mem_zpowers (by rw [← pow_mul, hc8]) hg with rfl | rfl
    · exact one_pow 2
    · rw [← pow_mul, hc8]
  have hNb {g : G} (hg : g ∈ N) : Commute g b := by
    rw [hN] at hg
    obtain ⟨k, rfl⟩ := hg
    exact (hcb.pow_left 4).zpow_left k
  have hga {g : G} (hg : Commute g b) : g * a ∉ N := fun h =>
    not_commute_of_twist hz1 hba (by
      have := hg.inv_left.mul_left (hNb h)
      rw [inv_mul_cancel_left] at this
      exact this.symm)
  have hc2 : c ^ 2 ≠ 1 := fun h => hc4 (by rw [show 4 = 2 * 2 from rfl, pow_mul, h, one_pow])
  have hc14 : c ^ 14 ≠ 1 := fun h => hc2 (by
    have : c ^ 16 = 1 := by rw [show 16 = 8 * 2 from rfl, pow_mul, hc8, one_pow]
    rwa [show 16 = 14 + 2 from rfl, pow_add, h, one_mul] at this)
  have hc4N : c ^ 4 ∈ N := by rw [hN]; exact Subgroup.mem_zpowers _
  have d1 : c ^ 1 ∉ N := fun h => hc2 (by simpa using hNsq h)
  have d2 : c ^ 2 ∉ N := fun h => hc4 (by simpa [← pow_mul] using hNsq h)
  have d7 : c ^ 7 ∉ N := fun h => hc14 (by simpa [← pow_mul] using hNsq h)
  have hzq {j : ℕ} (h : z * c ^ j ∈ N) : c ^ (j * 2) = 1 := by
    have := hNsq h
    rwa [((hcz.symm).pow_right j).mul_pow, sq z, hzz, one_mul, ← pow_mul] at this
  have e1 : z * c ^ 1 ∉ N := fun h => hc2 (by simpa using hzq h)
  have e2 : z * c ^ 2 ∉ N := fun h => hc4 (by simpa using hzq h)
  have e7 : z * c ^ 7 ∉ N := fun h => hc14 (by simpa using hzq h)
  have e4 : z * c ^ 4 ∉ N := fun h => by
    have h4 : z ∈ N := (Subgroup.mul_mem_cancel_right _ hc4N).1 h
    rw [hN] at h4
    exact (eq_one_or_eq_of_mem_zpowers (by rw [← pow_mul, hc8]) h4).elim hz1 hzc
  simp only [add_mul, sub_mul, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub, Finsupp.add_apply,
    Finsupp.sub_apply, coeff_el_mul_idem, d1, d2, d7, e1, e2, e4, e7, hc4N,
    hga (hcb.pow_left 2), hga (hcb.pow_left 3), hga (Commute.one_left b), hga hcb,
    hga (hzb.mul_left (hcb.pow_left 2)), hga (hzb.mul_left (hcb.pow_left 3)), hga hzb,
    hga (hzb.mul_left hcb), ite_true, ite_false, mul_one, mul_zero, add_zero, sub_zero,
    zero_add] at hw
  refine no_ratio (M := ⊥) (N := N) bot_le (fun h => ?_) (w := w) (by simpa using hw)
  exact hc4 (Subgroup.mem_bot.1 (h hc4N))

/-! ### The modular groups -/

private lemma unit_identity {T : Type*} [CommRing T] {J Z S V U o e k : T} (hJ : J * J = Z)
    (hZ : Z * Z = 1) (hV : (1 - S ^ 2) * V = 1 + (1 + J) * U)
    (ho : o = S * (1 + S ^ 2) * V ^ 2) (he : e = S ^ 2 * V ^ 2)
    (hk : k = (o + 2 * e) * (-(S * (1 - S) ^ 2 * V ^ 2))) :
    (1 - J) * (o + (1 + Z) * e) + (-((1 - J) * o) + (1 + Z) * (-((1 - J) * (e + 2 * k)))) +
      (1 - J) * (o + (1 + Z) * e) * ((1 + Z) * (-((1 - J) * o) + 2 * (-((1 - J) * (e + 2 * k)))))
      = 0 := by
  have h1 : (1 - J) * (1 + Z) * (1 + J) = 0 := by linear_combination (-(1 + Z)) * hJ - hZ
  have h2 : (1 - J) * (1 + Z) * ((o + 2 * e) + (-(S * (1 - S) ^ 2 * V ^ 2)) + 4 * k) = 0 := by
    rw [hk, ho, he]
    linear_combination (-4 * S ^ 2 * V ^ 2 * U * (2 + (1 + J) * U)) * h1 -
      ((1 - J) * (1 + Z) * 4 * S ^ 2 * V ^ 2 * ((1 - S ^ 2) * V + 1 + (1 + J) * U)) * hV
  linear_combination (-2 * (o + 2 * e)) * h2 -
    ((o + 2 * e) * (o + 2 * e + 4 * k) + (1 - J) ^ 2 * e * (o + 2 * e + 4 * k)) * hZ -
    ((1 + Z) * (o + 2 * e) * (o + 2 * e + 4 * k)) * hJ - (2 * (1 - J) * (1 + Z)) * hk

private lemma mod_two_identity {T : Type*} [CommRing T] {J Z S V U : T} (hJ : J * J = Z)
    (hZ : Z * Z = 1) (hV : (1 - S ^ 2) * V = 1 + (1 + J) * U) :
    ∃ c r : T, c * ((1 - J) * (1 - Z) * (S * (1 + S ^ 2) * V ^ 2)) =
      (1 - J) * (1 - Z) * S + 2 * r := by
  have h1 : (1 - J) * (1 - Z) * (1 + J) = 2 * (1 - Z) := by
    linear_combination (-(1 - Z)) * hJ + hZ
  obtain ⟨W, hW⟩ : ∃ W, W = 1 + (1 + J) * U := ⟨_, rfl⟩
  refine ⟨(1 - S ^ 2) ^ 2 * V, (1 - Z) * S * U * (3 + 3 * (1 + J) * U + (1 + J) ^ 2 * U ^ 2) +
    (1 - J) * (1 - Z) * W ^ 2 * S ^ 3 * V, ?_⟩
  have h2 : (1 - S ^ 2) ^ 2 * V * ((1 - J) * (1 - Z) * (S * (1 + S ^ 2) * V ^ 2)) =
      (1 - J) * (1 - Z) * (S * W ^ 3 + 2 * W ^ 2 * S ^ 3 * V) := by
    rw [hW, ← hV]; ring
  rw [h2, hW]
  linear_combination (S * U * (3 + 3 * (1 + J) * U + (1 + J) ^ 2 * U ^ 2)) * h1

private lemma exists_inverse {T : Type*} [CommRing T] {α β : T} (hαβ : α * β = 1) {m : ℕ}
    (hm : ¬ 3 ∣ m) : ∃ V ∈ Subring.closure {α ^ 2}, ∃ U : T,
      (1 - (α + β) ^ 2) * V = 1 + (1 + (α ^ 2) ^ m) * U := by
  obtain ⟨t, ht⟩ : ∃ t, t = α ^ 2 := ⟨_, rfl⟩
  have h1 (l : ℕ) : (1 + t + t ^ 2) * ∑ j ∈ Finset.range l, t ^ (3 * j) =
      ∑ j ∈ Finset.range (3 * l), t ^ j := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Finset.sum_range_succ, mul_add, ih, show 3 * (l + 1) = 3 * l + 1 + 1 + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  have h2 (c : ℕ) : ∃ K, ∑ j ∈ Finset.range (2 * m * c), t ^ j = (1 + t ^ m) * K := by
    induction c with
    | zero => exact ⟨0, by simp⟩
    | succ c ih =>
      obtain ⟨K, hK⟩ := ih
      refine ⟨K + t ^ (2 * m * c) * ∑ j ∈ Finset.range m, t ^ j, ?_⟩
      rw [show 2 * m * (c + 1) = 2 * m * c + (m + m) by ring, Finset.sum_range_add, hK,
        Finset.sum_range_add]
      simp only [pow_add, ← Finset.mul_sum]
      ring
  obtain ⟨c, l, hl⟩ : ∃ c l : ℕ, 3 * l = 2 * m * c + 1 := by
    have : m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases this with h | h
    · exact ⟨1, (2 * m + 1) / 3, by omega⟩
    · exact ⟨2, (4 * m + 1) / 3, by omega⟩
  obtain ⟨K, hK⟩ := h2 c
  have hmem : t ∈ Subring.closure {α ^ 2} := by rw [ht]; exact Subring.subset_closure rfl
  refine ⟨-(t * ∑ j ∈ Finset.range l, t ^ (3 * j)),
    neg_mem (mul_mem hmem (sum_mem fun j _ => pow_mem hmem _)), t * K, ?_⟩
  have h3 := h1 l
  rw [hl, Finset.sum_range_succ', pow_zero] at h3
  simp only [pow_succ _ (_ : ℕ), ← Finset.sum_mul, hK] at h3
  rw [← ht]
  generalize ∑ j ∈ Finset.range l, t ^ (3 * j) = Γ at h3 ⊢
  have h4 : (1 - (α + β) ^ 2) * -(t * Γ) = (1 + t + t ^ 0 * t * t) * Γ := by
    rw [ht]
    linear_combination (Γ * (α * β + 1 + 2 * α ^ 2)) * hαβ
  rw [h4, h3]; ring

open scoped IsMulCommutative

/-- The homomorphism from the integral group ring of the cyclic group `⟨a⟩` to `ℚ[G]`. -/
private noncomputable def cyc (a : G) :
    MonoidAlgebra ℤ (Subgroup.zpowers a) →+* MonoidAlgebra ℚ G :=
  (MonoidAlgebra.mapDomainRingHom ℚ (Subgroup.zpowers a).subtype).comp
    (MonoidAlgebra.mapRingHom _ (Int.castRingHom ℚ))

private lemma cyc_single (a : G) (g : Subgroup.zpowers a) (n : ℤ) :
    cyc a (.single g n) = (n : ℚ) • el (g : G) := by
  simp [cyc, el]

private lemma cyc_mem (a : G) (w : MonoidAlgebra ℤ (Subgroup.zpowers a)) :
    cyc a w ∈ intSubring G := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | single g n =>
    rw [cyc_single, Int.cast_smul_eq_zsmul]
    exact zsmul_mem (el_mem _) _

private lemma star_cyc (a : G) (w : MonoidAlgebra ℤ (Subgroup.zpowers a)) :
    ∃ w', star (cyc a w) = cyc a w' := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨x', hx'⟩ := hx
    obtain ⟨y', hy'⟩ := hy
    exact ⟨x' + y', by rw [map_add, star_add, hx', hy', map_add]⟩
  | single g n =>
    exact ⟨.single g⁻¹ n, by rw [cyc_single, cyc_single, star_qsmul, star_single]; rfl⟩

private lemma zpow_twist {a b z : G} (hzz : z * z = 1) (hza : Commute z a)
    (hba : b * a = a * b * z) (k : ℤ) : b * a ^ k = a ^ k * b ∨ b * a ^ k = a ^ k * b * z := by
  have h2 := comm_sq_of_twist hzz hza hba
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · left
    rw [zpow_mul, zpow_ofNat]
    exact (h2.zpow_left m).eq.symm
  · right
    have h3 := (h2.zpow_left m).eq
    rw [zpow_add, zpow_mul, zpow_one, zpow_ofNat, ← mul_assoc, ← h3, mul_assoc, hba]
    simp only [mul_assoc]

/-- Let `z² = 1` and `b a = a b z`, where `z` commutes with `a`. After multiplication by `1 + z`,
the element `b` commutes with the elements of `ℤ[⟨a⟩]`. -/
private lemma cyc_twist {a b z : G} (hzz : z * z = 1) (hza : Commute z a)
    (hba : b * a = a * b * z) (w : MonoidAlgebra ℤ (Subgroup.zpowers a)) :
    el b * cyc a w * (1 + el z) = cyc a w * el b * (1 + el z) := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, mul_add (el b), add_mul, hx, hy, add_mul _ _ (el b), add_mul]
  | single g n =>
    rw [cyc_single, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
    congr 1
    obtain ⟨g, k, rfl⟩ := g
    change el b * el (a ^ k) * _ = el (a ^ k) * el b * _
    rw [el_mul_el, el_mul_el]
    rcases zpow_twist hzz hza hba k with h | h
    · rw [h]
    · rw [h, ← el_mul_el _ z, mul_assoc, mul_add, mul_one, el_mul_self hzz, add_comm]

private lemma compress {T R : Type*} [CommRing T] [Ring R] {Ψ : T →+* R} {B : R} {Z p q : T}
    (hBB : B * B = 1) (hp : B * Ψ p = Ψ p * B * Ψ Z) (hBZ : B * Ψ Z = Ψ Z * B)
    (hq : B * Ψ q * (1 + Ψ Z) = Ψ q * B * (1 + Ψ Z)) :
    (1 - B) * Ψ (p + (1 + Z) * q) * (1 - B) = Ψ ((1 + Z) * (p + 2 * q)) * (1 - B) := by
  have hcomm (r : T) : Ψ r * Ψ Z = Ψ Z * Ψ r := by rw [← map_mul, mul_comm, map_mul]
  have h1 : B * (Ψ q + Ψ Z * Ψ q) = (Ψ q + Ψ Z * Ψ q) * B := by
    have : B * (Ψ q + Ψ Z * Ψ q) = B * Ψ q * (1 + Ψ Z) := by
      rw [← hcomm]; noncomm_ring
    rw [this, hq, mul_add, mul_one, mul_assoc, hBZ, ← mul_assoc, hcomm, add_mul]
  have h2 : B * (1 - B) = -(1 - B) := by rw [mul_sub, mul_one, hBB, neg_sub]
  have h3 : Ψ (p + (1 + Z) * q) = Ψ p + (Ψ q + Ψ Z * Ψ q) := by
    simp only [map_add, map_mul, add_mul, one_mul]
  have h4 : Ψ ((1 + Z) * (p + 2 * q)) =
      Ψ p + Ψ p * Ψ Z + ((Ψ q + Ψ Z * Ψ q) + (Ψ q + Ψ Z * Ψ q)) := by
    rw [hcomm, two_mul]
    simp only [map_add, map_mul, add_mul, one_mul, mul_add]
  have h5 : B * (Ψ Z * (1 - B)) = -(Ψ Z * (1 - B)) := by
    rw [← mul_assoc, hBZ, mul_assoc, h2, mul_neg]
  rw [h3, h4, sub_mul, one_mul, mul_add B, hp, h1, sub_mul, add_mul (Ψ p * B * Ψ Z),
    mul_assoc (Ψ p * B), mul_assoc (Ψ p), mul_assoc (Ψ q + Ψ Z * Ψ q) B, h2, h5]
  noncomm_ring

/-- MJD fails for a finite group containing an element `a` with `a⁸ ≠ 1` and an involution `b`
whose commutator is a central element `z = (a²)ᵐ (a²)ᵐ` of order two of `⟨a, b⟩`, when `3 ∤ m`. -/
private theorem HasMJD.false_of_modular [Finite G] (hG : HasMJD G) {a b z : G} {m : ℕ}
    (hm : ¬ 3 ∣ m) (hz1 : z ≠ 1) (hzz : z * z = 1) (hza : Commute z a) (hzb : Commute z b)
    (hbb : b * b = 1) (hba : b * a = a * b * z) (ham : (a ^ 2) ^ m * (a ^ 2) ^ m = z)
    (ha8 : a ^ 8 ≠ 1) : False := by
  classical
  have h2 : Commute b (a ^ 2) := (comm_sq_of_twist hzz hza hba).symm
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : Subgroup.zpowers a, (g₀ : G) = a := ⟨⟨a, Subgroup.mem_zpowers a⟩, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : MonoidAlgebra ℤ (Subgroup.zpowers a), α = .single g₀ 1 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : MonoidAlgebra ℤ (Subgroup.zpowers a), β = .single g₀⁻¹ 1 := ⟨_, rfl⟩
  have hαβ : α * β = 1 := by
    rw [hα, hβ, MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul]; rfl
  obtain ⟨V, hVm, U, hV⟩ := exists_inverse hαβ hm
  obtain ⟨J, hJ⟩ : ∃ J, J = (α ^ 2) ^ m := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, J * J = Z := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = α + β := ⟨_, rfl⟩
  rw [← hS, ← hJ] at hV
  have hΨα : cyc a α = el a := by rw [hα, cyc_single, hg₀, Int.cast_one, one_smul]
  have hΨβ : cyc a β = el a⁻¹ := by
    rw [hβ, cyc_single, InvMemClass.coe_inv, hg₀, Int.cast_one, one_smul]
  have hΨJ : cyc a J = el ((a ^ 2) ^ m) := by rw [hJ, map_pow, map_pow, hΨα, el_pow, el_pow]
  have hΨZ : cyc a Z = el z := by rw [← hZ, map_mul, hΨJ, el_mul_el, ham]
  have hZZ : Z * Z = 1 := by
    rw [← hZ, hJ, hα]
    simp only [MonoidAlgebra.single_pow, MonoidAlgebra.single_mul_single, one_pow, one_mul]
    rw [MonoidAlgebra.one_def]
    congr 1
    apply Subtype.ext
    push_cast
    rw [hg₀, ham, hzz]
  obtain ⟨B, hB⟩ : ∃ B : MonoidAlgebra ℚ G, B = el b := ⟨_, rfl⟩
  have hBB : B * B = 1 := by rw [hB, el_mul_self hbb]
  have hBZ : B * cyc a Z = cyc a Z * B := by rw [hB, hΨZ, (el_commute hzb).eq]
  have hBJ : B * cyc a J = cyc a J * B := by rw [hB, hΨJ, (el_commute (h2.pow_right m)).eq]
  have hBV : B * cyc a V = cyc a V * B := by
    have : V ∈ (Subring.centralizer {B}).comap (cyc a) := by
      refine Subring.closure_le.2 ?_ hVm
      rintro _ rfl
      rw [SetLike.mem_coe, Subring.mem_comap, Subring.mem_centralizer_iff]
      rintro _ rfl
      rw [map_pow, hΨα, el_pow, hB, (el_commute h2).eq]
    exact Subring.mem_centralizer_iff.1 this B rfl
  have hBS : B * cyc a S = cyc a S * B * cyc a Z := by
    have hba' : b * a⁻¹ = a⁻¹ * b * z := by
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, hza.eq, ← mul_assoc, mul_assoc a⁻¹, hba,
        mul_assoc a, inv_mul_cancel_left, mul_assoc, hzz, mul_one]
    rw [hS, map_add, hΨα, hΨβ, hB, hΨZ, mul_add, add_mul, add_mul]
    simp only [el_mul_el]
    rw [hba, hba']
  obtain ⟨o, ho⟩ : ∃ o, o = S * (1 + S ^ 2) * V ^ 2 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = S ^ 2 * V ^ 2 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = (o + 2 * e) * (-(S * (1 - S) ^ 2 * V ^ 2)) := ⟨_, rfl⟩
  have hid := unit_identity hZ hZZ hV ho he hk
  obtain ⟨c, r, hcr⟩ := mod_two_identity hZ hZZ hV
  rw [← ho] at hcr
  have hBo : B * cyc a ((1 - J) * o) = cyc a ((1 - J) * o) * B * cyc a Z := by
    have e1 : (1 - J) * o = S * ((1 - J) * (1 + S ^ 2) * V ^ 2) := by rw [ho]; ring
    have hS2 : B * cyc a (S ^ 2) = cyc a (S ^ 2) * B := by
      rw [map_pow, sq, ← mul_assoc, hBS, mul_assoc, ← map_mul, mul_comm Z S, map_mul, ← mul_assoc,
        mul_assoc _ B, hBS]
      simp only [mul_assoc]
      rw [← map_mul, hZZ, map_one, mul_one]
    have e2 : B * cyc a ((1 - J) * (1 + S ^ 2) * V ^ 2) =
        cyc a ((1 - J) * (1 + S ^ 2) * V ^ 2) * B := by
      have h1 : Commute B (cyc a V) := hBV
      have h3 : Commute B (cyc a (S ^ 2)) := hS2
      have h4 : Commute B (cyc a J) := hBJ
      rw [map_mul, map_mul, map_sub, map_add, map_one, map_pow _ V]
      exact ((((Commute.one_right B).sub_right h4).mul_right
        ((Commute.one_right B).add_right h3)).mul_right (h1.pow_right 2)).eq
    rw [e1, map_mul, ← mul_assoc, hBS, mul_assoc _ (cyc a Z), ← map_mul, mul_comm Z, map_mul,
      ← mul_assoc, mul_assoc _ B, e2, ← mul_assoc]
  have hBq (q) : B * cyc a q * (1 + cyc a Z) = cyc a q * B * (1 + cyc a Z) := by
    rw [hB, hΨZ]; exact cyc_twist hzz hza hba q
  obtain ⟨u, hu⟩ : ∃ u, u = (1 - J) * (o + (1 + Z) * e) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = -((1 - J) * o) + (1 + Z) * (-((1 - J) * (e + 2 * k))) := ⟨_, rfl⟩
  have hBo' : B * cyc a (-((1 - J) * o)) = cyc a (-((1 - J) * o)) * B * cyc a Z := by
    rw [map_neg, mul_neg, hBo, neg_mul, neg_mul]
  have hxy : (1 + cyc a u * (1 - B)) * (1 + cyc a v * (1 - B)) = 1 := by
    have h1 := compress hBB hBo' hBZ (hBq (-((1 - J) * (e + 2 * k))))
    rw [← hv] at h1
    have h3 : cyc a u * (1 - B) * (cyc a v * (1 - B)) =
        cyc a (u * ((1 + Z) * (-((1 - J) * o) + 2 * (-((1 - J) * (e + 2 * k)))))) * (1 - B) := by
      rw [map_mul (cyc a) u, mul_assoc, mul_assoc, ← h1, mul_assoc]
    have h4 : (1 + cyc a u * (1 - B)) * (1 + cyc a v * (1 - B)) =
        1 + cyc a (u + v + u * ((1 + Z) * (-((1 - J) * o) + 2 * (-((1 - J) * (e + 2 * k)))))) *
          (1 - B) := by
      rw [map_add, map_add, add_mul (_ + _), ← h3]
      noncomm_ring
    rw [h4, hu, hv, hid, map_zero, zero_mul, add_zero]
  have hyx : (1 + cyc a v * (1 - B)) * (1 + cyc a u * (1 - B)) = 1 := by
    have : IsArtinianRing (MonoidAlgebra ℚ G) := IsArtinianRing.of_finite ℚ _
    exact mul_eq_one_comm.1 hxy
  have hBint : B ∈ intSubring G := by rw [hB]; exact el_mem _
  have hint (w) : 1 + cyc a w * (1 - B) ∈ intSubring G :=
    add_mem (one_mem _) (mul_mem (cyc_mem a w) (sub_mem (one_mem _) hBint))
  have hZr : cyc a Z * cyc a Z = 1 := by rw [← map_mul, hZZ, map_one]
  obtain ⟨p₁, hp₁⟩ : ∃ p₁ : MonoidAlgebra ℚ G, p₁ = (1 / 2 : ℚ) • (1 + cyc a Z) := ⟨_, rfl⟩
  obtain ⟨p₂, hp₂⟩ : ∃ p₂ : MonoidAlgebra ℚ G, p₂ = (1 / 2 : ℚ) • (1 - cyc a Z) := ⟨_, rfl⟩
  have hcw (w w') : Commute (cyc a w) (cyc a w') := by
    rw [commute_iff_eq, ← map_mul, mul_comm, map_mul]
  have h1w (w) : Commute p₁ (cyc a w) := by
    rw [hp₁]; exact ((Commute.one_left _).add_left (hcw _ _)).smul_left _
  have h2w (w) : Commute p₂ (cyc a w) := by
    rw [hp₂]; exact ((Commute.one_left _).sub_left (hcw _ _)).smul_left _
  have h1B : Commute p₁ (1 - B) := by
    rw [hp₁]
    exact (Commute.one_right _).sub_right
      (((Commute.one_left _).add_left (show Commute (cyc a Z) B from hBZ.symm)).smul_left _)
  have h2B : Commute p₂ (1 - B) := by
    rw [hp₂]
    exact (Commute.one_right _).sub_right
      (((Commute.one_left _).sub_left (show Commute (cyc a Z) B from hBZ.symm)).smul_left _)
  have hZp₂ : (1 + cyc a Z) * p₂ = 0 := by
    rw [hp₂, mul_smul_comm, mul_sub, mul_one, add_mul, hZr, one_mul, add_comm 1, sub_self,
      smul_zero]
  have hp12 : p₁ * p₂ = 0 := by rw [hp₁, smul_mul_assoc, hZp₂, smul_zero]
  have hp21 : p₂ * p₁ = 0 := by
    have : Commute p₂ p₁ := by
      rw [hp₁]
      have h3 := h2w Z
      exact ((Commute.one_right _).add_right h3).smul_right _
    rw [this.eq, hp12]
  obtain ⟨d, hd⟩ : ∃ d, d = (1 - J) * (o + 2 * e) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (1 - J) * o := ⟨_, rfl⟩
  rw [← hq] at hBo
  have hc12 : cyc a d * (1 - B) * p₁ * (cyc a q * (1 - B) * p₂) = 0 := by
    rw [mul_assoc _ p₁, ← mul_assoc p₁, ((h1w q).mul_right h1B).eq, mul_assoc _ p₁, hp12, mul_zero,
      mul_zero]
  have hc21 : cyc a q * (1 - B) * p₂ * (cyc a d * (1 - B) * p₁) = 0 := by
    rw [mul_assoc _ p₂, ← mul_assoc p₂, ((h2w d).mul_right h2B).eq, mul_assoc _ p₂, hp21, mul_zero,
      mul_zero]
  have hsum : cyc a d * (1 - B) * p₁ + cyc a q * (1 - B) * p₂ = cyc a u * (1 - B) := by
    have e1 : cyc a d * (1 - B) * p₁ = (1 / 2 : ℚ) • (cyc a (d * (1 + Z)) * (1 - B)) := by
      rw [mul_assoc, ← h1B.eq, hp₁, map_mul, map_add, map_one, smul_mul_assoc, mul_smul_comm,
        mul_assoc]
    have e2 : cyc a q * (1 - B) * p₂ = (1 / 2 : ℚ) • (cyc a (q * (1 - Z)) * (1 - B)) := by
      rw [mul_assoc, ← h2B.eq, hp₂, map_mul, map_sub, map_one, smul_mul_assoc, mul_smul_comm,
        mul_assoc]
    have e3 : d * (1 + Z) + q * (1 - Z) = u + u := by rw [hd, hq, hu]; ring
    rw [e1, e2, ← smul_add, ← add_mul, ← map_add, e3, map_add, add_mul, ← two_smul ℚ, smul_smul]
    norm_num
  have hnil : cyc a q * (1 - B) * p₂ * (cyc a q * (1 - B) * p₂) = 0 := by
    have h1 := compress hBB hBo hBZ (q := 0) (by simp)
    rw [mul_zero, mul_zero, add_zero] at h1
    have h3 : cyc a q * (1 - B) * p₂ * (cyc a q * (1 - B) * p₂) =
        cyc a q * ((1 - B) * cyc a q * (1 - B)) * (p₂ * p₂) := by
      rw [mul_assoc _ p₂, ← mul_assoc p₂, ((h2w q).mul_right h2B).eq]
      simp only [mul_assoc]
    rw [h3, h1, mul_comm (1 + Z), map_mul, map_add, map_one, mul_assoc (cyc a q) (1 + cyc a Z),
      mul_assoc (cyc a q), mul_assoc (cyc a q), mul_assoc (1 + cyc a Z), ← mul_assoc (1 - B),
      ← h2B.eq, ← mul_assoc (1 + cyc a Z), ← mul_assoc (1 + cyc a Z), hZp₂]
    simp
  have hsf : Squarefree (minpoly ℚ (1 + cyc a d * (1 - B) * p₁)) := by
    apply squarefree_minpoly_of_normal
    obtain ⟨d', hd'⟩ := star_cyc a d
    have hBp (w) : (1 - B) * p₁ * cyc a w = cyc a w * ((1 - B) * p₁) := by
      have h3 : B * p₁ * cyc a w = cyc a w * (B * p₁) := by
        rw [mul_assoc, (h1w w).eq, hp₁, mul_smul_comm, mul_smul_comm, mul_smul_comm,
          mul_smul_comm, ← mul_assoc, hBq, mul_assoc]
      rw [sub_mul, one_mul, sub_mul, mul_sub, h3, (h1w w).eq]
    have e1 : star (cyc a d * (1 - B) * p₁) = cyc a d' * (1 - B) * p₁ := by
      have hz' : z⁻¹ = z := inv_eq_of_mul_eq_one_left hzz
      have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_left hbb
      have h3 : star p₁ = p₁ := by
        rw [hp₁, star_qsmul, star_add, star_one, hΨZ, star_single, hz']
      have h4 : star B = B := by rw [hB, star_single, hb']
      rw [star_mul, star_mul, h3, star_sub, star_one, h4, hd', ← mul_assoc, h1B.eq, hBp, mul_assoc]
    have e2 (w w') : cyc a w * (1 - B) * p₁ * (cyc a w' * (1 - B) * p₁) =
        cyc a (w * w') * ((1 - B) * (1 - B) * (p₁ * p₁)) := by
      rw [mul_assoc (cyc a w), mul_assoc (cyc a w), mul_assoc (cyc a w') (1 - B),
        ← mul_assoc ((1 - B) * p₁), hBp, map_mul]
      simp only [mul_assoc]
      rw [← mul_assoc p₁ (1 - B), h1B.eq, mul_assoc]
    rw [star_add, star_one, e1]
    refine (Commute.one_left _).add_left ((Commute.one_right _).add_right ?_)
    rw [commute_iff_eq, e2, e2, mul_comm d]
  have hx : 1 + cyc a u * (1 - B) =
      (1 + cyc a d * (1 - B) * p₁) * (1 + cyc a q * (1 - B) * p₂) := by
    rw [mul_add, mul_one, add_mul, one_mul, hc12, add_zero, add_assoc, hsum]
  have hcomm : Commute (1 + cyc a d * (1 - B) * p₁) (1 + cyc a q * (1 - B) * p₂) := by
    rw [commute_iff_eq, ← hx, mul_add, mul_one, add_mul, one_mul, hc21, add_zero, add_assoc,
      add_comm (cyc a q * (1 - B) * p₂), hsum]
  have hmain := (hG _ _ _ _ (hint u) (hint v) hxy hyx hx hcomm
    ⟨2, by rw [add_sub_cancel_left, sq, hnil]⟩ hsf).2
  have hn : cyc a q * (1 - B) * p₂ ∈ intSubring G := by
    have := sub_mem hmain (one_mem (intSubring G))
    rwa [add_sub_cancel_left] at this
  have hw : (1 / 2 : ℚ) • (cyc a ((1 - J) * (1 - Z) * S) * (1 - B)) ∈ intSubring G := by
    have e1 : (1 / 2 : ℚ) • (cyc a ((1 - J) * (1 - Z) * S) * (1 - B)) =
        cyc a c * (cyc a q * (1 - B) * p₂) - cyc a r * (1 - B) := by
      have e2 : cyc a q * (1 - B) * p₂ =
          (1 / 2 : ℚ) • (cyc a ((1 - J) * (1 - Z) * o) * (1 - B)) := by
        rw [mul_assoc, ← h2B.eq, hp₂, show (1 - J) * (1 - Z) * o = q * (1 - Z) by rw [hq]; ring,
          map_mul, map_sub, map_one, smul_mul_assoc, mul_smul_comm, mul_assoc]
      rw [e2, mul_smul_comm, ← mul_assoc, ← map_mul, hcr, map_add, add_mul, smul_add, two_mul,
        map_add, add_mul (cyc a r), ← two_smul ℚ, smul_smul]
      norm_num
    rw [e1]
    exact sub_mem (mul_mem (cyc_mem a c) hn) (mul_mem (cyc_mem a r) (sub_mem (one_mem _) hBint))
  obtain ⟨w, hw⟩ := hw a
  obtain ⟨i, hi⟩ : ∃ i, i = (a ^ 2) ^ m := ⟨_, rfl⟩
  rw [← hi] at ham hΨJ
  have hia : Commute i a := by
    rw [hi, ← pow_mul]; exact (Commute.refl a).pow_left _
  have hexp : cyc a ((1 - J) * (1 - Z) * S) * (1 - B) =
      el a + el a⁻¹ - el (z * a) - el (z * a⁻¹) - el (i * a) - el (i * a⁻¹) + el (i * z * a)
        + el (i * z * a⁻¹) - (el (a * b) + el (a⁻¹ * b) - el (z * a * b) - el (z * a⁻¹ * b)
        - el (i * a * b) - el (i * a⁻¹ * b) + el (i * z * a * b) + el (i * z * a⁻¹ * b)) := by
    rw [hS]
    simp only [map_mul, map_sub, map_one, map_add, hΨJ, hΨZ, hΨα, hΨβ, ← el_mul_el, hB]
    noncomm_ring
  have hzi : i * z * (i * z) = z := by
    have : Commute i z := by rw [← ham]; exact (Commute.refl i).mul_right (Commute.refl i)
    rw [mul_assoc, ← mul_assoc z, this.symm.eq, mul_assoc, hzz, mul_one, ham]
  have ha4 : a ^ 4 ≠ 1 := fun h => ha8 (by rw [show 8 = 4 * 2 from rfl, pow_mul, h, one_pow])
  have ha4z : a ^ 4 ≠ z := fun h => ha8 (by
    rw [show 8 = 4 * 2 from rfl, pow_mul, h, sq, hzz])
  have hsq (h : G) (hh : h * a⁻¹ = a) : h * h = a ^ 4 := by
    rw [mul_inv_eq_iff_eq_mul] at hh
    rw [hh]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have c1 : a⁻¹ ≠ a := fun h => ha4 (by rw [← hsq 1 (by rw [one_mul, h]), one_mul])
  have c2 : z * a ≠ a := fun h => hz1 (by simpa using h)
  have c3 : z * a⁻¹ ≠ a := fun h => ha4 (by rw [← hsq z h, hzz])
  have c4 : i * a ≠ a := fun h => hz1 (by
    have : i = 1 := by simpa using h
    rw [← ham, this, one_mul])
  have c5 : i * a⁻¹ ≠ a := fun h => ha4z (by rw [← hsq i h, ham])
  have c6 : i * z * a ≠ a := fun h => hz1 (by
    have : i * z = 1 := by simpa using h
    rw [← hzi, this, one_mul])
  have c7 : i * z * a⁻¹ ≠ a := fun h => ha4z (by rw [← hsq _ h, hzi])
  have hb0 (h : G) (hh : Commute h a) : h * b ≠ a := fun hE => not_commute_of_twist hz1 hba (by
    rw [show b = h⁻¹ * a by rw [← hE, inv_mul_cancel_left]]
    exact hh.inv_left.mul_left (Commute.refl a))
  have hai := (Commute.refl a).inv_left
  have b1 := hb0 _ (Commute.refl a)
  have b2 := hb0 _ hai
  have b3 := hb0 _ (hza.mul_left (Commute.refl a))
  have b4 := hb0 _ (hza.mul_left hai)
  have b5 := hb0 _ (hia.mul_left (Commute.refl a))
  have b6 := hb0 _ (hia.mul_left hai)
  have b7 := hb0 _ ((hia.mul_left hza).mul_left (Commute.refl a))
  have b8 := hb0 _ ((hia.mul_left hza).mul_left hai)
  rw [hexp, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hw
  simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub, Finsupp.add_apply,
    Finsupp.sub_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply, c1, c2, c3, c4, c5, c6, c7,
    b1, b2, b3, b4, b5, b6, b7, b8, ite_true, ite_false, add_zero, sub_zero, mul_one] at hw
  have h9 : (2 : ℚ) * w = 1 := by rw [← hw]; norm_num
  have h10 : (2 : ℤ) * w = 1 := by exact_mod_cast h9
  omega

/-! ### Large orders are impossible -/

private lemma pow_two_pow_ne_one {u : G} {j k : ℕ} (hk : orderOf u = 2 ^ k) (hjk : j < k) :
    u ^ 2 ^ j ≠ 1 := fun h => by
  have := orderOf_dvd_of_pow_eq_one h
  rw [hk, Nat.pow_dvd_pow_iff_le_right (by norm_num)] at this
  omega

private lemma eq_pow_of_mem_zpowers {u z : G} {k : ℕ} (hk : orderOf u = 2 ^ (k + 1))
    (hz1 : z ≠ 1) (hzz : z * z = 1) (h : z ∈ Subgroup.zpowers u) : z = u ^ 2 ^ k := by
  have hfin : IsOfFinOrder u := by rw [← orderOf_pos_iff, hk]; positivity
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, u ^ j = z := hfin.mem_powers_iff_mem_zpowers.2 h
  have h1 : 2 ^ (k + 1) ∣ j + j := by rw [← hk, orderOf_dvd_iff_pow_eq_one, pow_add, hzz]
  obtain ⟨q, rfl⟩ : 2 ^ k ∣ j := by
    rw [← two_mul, pow_succ, mul_comm] at h1
    exact Nat.dvd_of_mul_dvd_mul_left two_pos h1
  have h2 : (u ^ 2 ^ k) ^ 2 = 1 := by rw [← pow_mul, ← pow_succ, ← hk, pow_orderOf_eq_one]
  rw [pow_mul] at hz1 ⊢
  exact (eq_one_or_eq_of_mem_zpowers h2 (pow_mem (Subgroup.mem_zpowers _) q)).resolve_left hz1

private lemma mul_pow_four {v x ζ : G} (hζζ : ζ * ζ = 1) (hζv : Commute ζ v) (hζx : Commute ζ x)
    (h : x * v = v * x * ζ) : (v * x) ^ 4 = v ^ 4 * x ^ 4 := by
  have h1 : (v * x) ^ 2 = v ^ 2 * x ^ 2 * ζ := by
    rw [sq, sq, sq, mul_assoc, ← mul_assoc x, h]
    simp only [mul_assoc]
    rw [hζx.eq]
  have h2 : Commute (v ^ 2) x := comm_sq_of_twist hζζ hζv h
  rw [show 4 = 2 * 2 from rfl, pow_mul, h1, ((hζv.symm.pow_left 2).mul_left
    (hζx.symm.pow_left 2)).mul_pow, (h2.pow_right 2).mul_pow, sq ζ, hζζ, mul_one, ← pow_mul,
    ← pow_mul]

private lemma twist_mul_pow {u v z : G} (hzz : z * z = 1) (hzu : Commute z u) (hzv : Commute z v)
    (huv : v * u = u * v * z) {j n : ℕ} (hjn : 2 ∣ j ∨ 4 ∣ n) :
    (v * u ^ j) ^ n = v ^ n * u ^ (j * n) := by
  rcases hjn with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : Commute (u ^ (2 * m)) v := by
      rw [pow_mul]; exact (comm_sq_of_twist hzz hzu huv).pow_left m
    rw [h1.symm.mul_pow, ← pow_mul]
  · have h1 : (v * u ^ j) ^ 4 = v ^ 4 * (u ^ j) ^ 4 := by
      have h2 := zpow_twist hzz hzu huv j
      rw [zpow_natCast] at h2
      rcases h2 with h2 | h2
      · exact (show Commute v (u ^ j) from h2).mul_pow 4
      · exact mul_pow_four hzz hzv (hzu.pow_right j) (twist_symm hzz h2)
    have h2 : Commute (v ^ 4) ((u ^ j) ^ 4) := by
      have h3 : Commute (v ^ 2) u := comm_sq_of_twist hzz hzv (twist_symm hzz huv)
      have h4 := (h3.pow_left 2).pow_right (j * 4)
      rwa [← pow_mul, pow_mul u] at h4
    rw [pow_mul, h1, h2.mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]

private lemma twist_mul {u v z : G} (hzu : Commute z u) (huv : v * u = u * v * z) (j : ℕ) :
    v * u ^ j * u = u * (v * u ^ j) * z := by
  rw [mul_assoc, ((Commute.refl u).pow_left j).eq, ← mul_assoc, huv, mul_assoc _ z,
    (hzu.pow_right j).eq]
  simp only [mul_assoc]

/-- If the commutator of `u` and `v` has order at most two and commutes with both, then the power of
`v u ^ 2 ^ (k - l)` with exponent `2 ^ l` is `v ^ 2 ^ l u ^ 2 ^ k`, for `l ≤ k` and `2 ≤ k`. -/
private lemma twist_mul_pow_two_pow {u v z : G} (hzz : z * z = 1) (hzu : Commute z u)
    (hzv : Commute z v) (huv : v * u = u * v * z) {k l : ℕ} (hk : 2 ≤ k) (hlk : l ≤ k) :
    (v * u ^ 2 ^ (k - l)) ^ 2 ^ l = v ^ 2 ^ l * u ^ 2 ^ k := by
  have hj : 2 ∣ 2 ^ (k - l) ∨ 4 ∣ 2 ^ l := by
    rcases hlk.lt_or_eq with h | rfl
    · exact Or.inl (dvd_pow_self 2 (by omega))
    · exact Or.inr (pow_dvd_pow 2 hk)
  rw [twist_mul_pow hzz hzu hzv huv hj, ← pow_add, Nat.sub_add_cancel hlk]

/-- In a finite `2`-group for which MJD holds, let `z` be the commutator of `u` and `w`, central of
order two in `⟨u, w⟩`, with `z ∈ ⟨w⟩` and `z ∉ ⟨u⟩`. Then `u` has order at most eight. -/
private lemma false_of_mem_of_not_mem [Finite G] (hG : HasMJD G) (h2 : IsPGroup 2 G) {u w z : G}
    {k : ℕ} (hz1 : z ≠ 1) (hzz : z * z = 1) (hzu : Commute z u) (hzw : Commute z w)
    (huw : w * u = u * w * z) (hk : orderOf u = 2 ^ (k + 4)) (hu : z ∉ Subgroup.zpowers u)
    (hw : z ∈ Subgroup.zpowers w) : False := by
  obtain ⟨l, hl⟩ := IsPGroup.iff_orderOf.1 h2 w
  have huw' := twist_symm hzz huw
  have hcomm {x y : G} (h : Commute (x ^ 2) y) (i : ℕ) : Commute (x ^ 2 ^ (i + 1)) y := by
    rw [pow_succ, mul_comm, pow_mul]; exact h.pow_left _
  match l, hl with
  | 0, hl =>
    have : w = 1 := orderOf_eq_one_iff.1 (by simpa using hl)
    rw [this, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hw
    exact hz1 hw
  | 1, hl =>
    have h1 := eq_pow_of_mem_zpowers (k := 0) hl hz1 hzz hw
    rw [pow_zero, pow_one] at h1
    exact not_commute_of_twist hz1 huw (h1 ▸ hzu)
  | 2, hl =>
    have h1 := eq_pow_of_mem_zpowers (k := 1) hl hz1 hzz hw
    refine hG.false_of_order_eight (a := w) (b := u) (c := u ^ 2 ^ (k + 1)) hz1 hzz
      (by rw [h1, pow_one, sq]) hzu huw' (hcomm (comm_sq_of_twist hzz hzu huw) k)
      ((Commute.refl u).pow_left _) ?_ ?_ ?_
    · rw [← pow_mul, show 2 ^ (k + 1) * 8 = 2 ^ (k + 4) by ring, ← hk, pow_orderOf_eq_one]
    · rw [← pow_mul, show 2 ^ (k + 1) * 4 = 2 ^ (k + 3) by ring]
      exact pow_two_pow_ne_one hk (by omega)
    · rintro rfl
      exact hu (pow_mem (pow_mem (Subgroup.mem_zpowers u) _) _)
  | l + 3, hl =>
    have h1 := eq_pow_of_mem_zpowers (k := l + 2) hl hz1 hzz hw
    exact hG.false_of_sqrt h2 (a := w) (b := u) (i := w ^ 2 ^ (l + 1)) hzz hzw hzu huw'
      ((Commute.refl w).pow_left _) (hcomm (comm_sq_of_twist hzz hzw huw') l)
      (by rw [h1, ← pow_add]; congr 1; ring) hu (pow_two_pow_ne_one (j := 1) hk (by omega))

private lemma false_of_twist_aux [Finite G] (hG : HasMJD G) (h2 : IsPGroup 2 G) {u z : G} {k : ℕ}
    (hz1 : z ≠ 1) (hzz : z * z = 1) (hzu : Commute z u) (hk : orderOf u = 2 ^ (k + 4)) (l : ℕ) :
    ∀ v : G, orderOf v = 2 ^ l → l ≤ k + 4 → Commute z v → v * u = u * v * z → False := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
  intro v hl hlk hzv huv
  obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := by
    rcases l with _ | l
    · have hv1 : v = 1 := orderOf_eq_one_iff.1 (by simpa using hl)
      exact absurd (hv1 ▸ Commute.one_left u) (not_commute_of_twist hz1 huv)
    · exact ⟨l, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = u ^ 2 ^ (k + 3) := ⟨_, rfl⟩
  have hv' := twist_mul_pow_two_pow hzz hzu hzv huv (k := k + 3) (l := l) (by omega) (by omega)
  rw [← ht] at hv'
  have hzv' : Commute z (v * u ^ 2 ^ (k + 3 - l)) := hzv.mul_right (hzu.pow_right _)
  have huv' := twist_mul hzu huv (2 ^ (k + 3 - l))
  have hstep (h : (v * u ^ 2 ^ (k + 3 - l)) ^ 2 ^ l = 1) : False := by
    obtain ⟨l', hl', h3⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one h)
    exact ih l' (by omega) _ h3 (by omega) hzv' huv'
  have hcomm (i : ℕ) : Commute (u ^ 2 ^ (i + 1)) v := by
    rw [pow_succ, mul_comm, pow_mul]
    exact (comm_sq_of_twist hzz hzu huv).pow_left _
  by_cases hu : z ∈ Subgroup.zpowers u
  · have hzt : z = t := by rw [ht]; exact eq_pow_of_mem_zpowers (k := k + 3) hk hz1 hzz hu
    by_cases hv : z ∈ Subgroup.zpowers v
    · exact hstep (by rw [hv', ← eq_pow_of_mem_zpowers hl hz1 hzz hv, ← hzt, hzz])
    by_cases hvv : v ^ 2 = 1
    · refine hG.false_of_modular (a := u) (b := v) (z := z) (m := 2 ^ (k + 1)) (fun h => ?_) hz1 hzz
        hzu hzv (by rw [← sq, hvv]) huv ?_ (pow_two_pow_ne_one (j := 3) hk (by omega))
      · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).1
          (Nat.prime_three.dvd_of_dvd_pow h)
        omega
      · rw [hzt, ht, ← pow_mul, ← pow_add]; congr 1; ring
    · exact hG.false_of_sqrt h2 (a := u) (b := v) (i := u ^ 2 ^ (k + 2)) hzz hzu hzv huv
        ((Commute.refl u).pow_left _) (hcomm _) (by rw [hzt, ht, ← pow_add]; congr 1; ring) hv hvv
  · by_cases hv : z ∈ Subgroup.zpowers v
    · exact false_of_mem_of_not_mem hG h2 hz1 hzz hzu hzv huv hk hu hv
    have htt : t * t = 1 := by
      rw [ht, ← pow_add, ← two_mul, ← pow_succ', ← hk, pow_orderOf_eq_one]
    have htu : t ∈ Subgroup.zpowers u := by rw [ht]; exact pow_mem (Subgroup.mem_zpowers u) _
    have ht1 : t ≠ 1 := by rw [ht]; exact pow_two_pow_ne_one hk (by omega)
    have htz : z * t ≠ 1 := fun h => hu (by
      rw [eq_inv_of_mul_eq_one_left h]; exact inv_mem htu)
    have htv : Commute t v := by rw [ht]; exact hcomm (k + 2)
    have hzt : Commute z t := by rw [ht]; exact hzu.pow_right _
    have key : t ∈ Subgroup.zpowers v ∨ z * t ∈ Subgroup.zpowers v := by
      rcases hG.le_or_conj_mem (Subgroup.zpowers v) (Subgroup.zpowers t)
        (by rintro _ ⟨m, rfl⟩; exact (commute_hat_zpowers (htv.zpow_right m)).symm) (g := u)
        (commute_hat_zpowers (by rw [ht]; exact (Commute.refl u).pow_left _)).symm (y := v)
        (Subgroup.mem_zpowers v) with h | ⟨a, ha, b, hb, h⟩
      · exact Or.inl (h (Subgroup.mem_zpowers t))
      · have h3 : z = v⁻¹ * a * b := by
          rw [mul_assoc, ← h, mul_assoc, huv]
          simp only [mul_assoc, inv_mul_cancel_left]
        have hva := mul_mem (inv_mem (Subgroup.mem_zpowers v)) ha
        rcases eq_one_or_eq_of_mem_zpowers (by rw [sq, htt]) hb with rfl | rfl
        · rw [mul_one] at h3
          exact absurd (h3 ▸ hva) hv
        · right
          rw [h3, mul_assoc _ b, htt, mul_one]
          exact hva
    rcases key with h | h
    · exact hstep (by rw [hv', ← eq_pow_of_mem_zpowers hl ht1 htt h, htt])
    · have h3 : z * t * (z * t) = 1 := by rw [hzt.symm.mul_mul_mul_comm, hzz, htt, mul_one]
      have h4 : (v * u ^ 2 ^ (k + 3 - l)) ^ 2 ^ l = z := by
        rw [hv', ← eq_pow_of_mem_zpowers hl htz h3 h, mul_assoc, htt, mul_one]
      exact false_of_mem_of_not_mem hG h2 hz1 hzz hzu hzv' huv' hk hu
        (h4 ▸ pow_mem (Subgroup.mem_zpowers _) _)

/-- In a finite `2`-group for which MJD holds, if the commutator of `u` and `v` has order two and is
central in `⟨u, v⟩`, then `u⁸ = 1`. -/
private theorem pow_eight_eq_one_of_twist [Finite G] (hG : HasMJD G) (h2 : IsPGroup 2 G)
    {u v z : G} (hz1 : z ≠ 1) (hzz : z * z = 1) (hzu : Commute z u) (hzv : Commute z v)
    (huv : v * u = u * v * z) : u ^ 8 = 1 := by
  by_contra hu
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.1 h2 u
  obtain ⟨l, hl⟩ := IsPGroup.iff_orderOf.1 h2 v
  have hk4 : 4 ≤ k := by
    by_contra! h
    exact hu (orderOf_dvd_iff_pow_eq_one.1 (by
      rw [hk]; exact pow_dvd_pow 2 (show k ≤ 3 by omega)))
  rcases le_total l k with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk4
    exact false_of_twist_aux hG h2 hz1 hzz hzu hk l v hl h hzv huv
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (hk4.trans h)
    exact false_of_twist_aux hG h2 hz1 hzz hzv hl k u hk h hzu (twist_symm hzz huv)

/-! ### Groups in which noncommuting elements have equal squares -/

private lemma polar_normal (hD : ∀ g h : G, g * h = h * g ∨ g ^ 2 = h ^ 2)
    (x y : MonoidAlgebra ℚ G) : x * star y + y * star x = star x * y + star y * x := by
  have hadd {a b c d a' b' c' d' : MonoidAlgebra ℚ G} (h : a + b = c + d)
      (h' : a' + b' = c' + d') : a + a' + (b + b') = c + c' + (d + d') := by
    rw [add_add_add_comm, h, h', add_add_add_comm]
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simpa only [star_add, add_mul, mul_add] using hadd h₁ h₂
  | single g r =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simpa only [star_add, add_mul, mul_add] using hadd h₁ h₂
    | single h s =>
      simp only [star_single, MonoidAlgebra.single_mul_single]
      rcases hD g h with H | H
      · rw [show g * h⁻¹ = h⁻¹ * g by rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← H]; simp,
          show h * g⁻¹ = g⁻¹ * h by rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, H]; simp, mul_comm r s,
          add_comm]
      · rw [show g * h⁻¹ = g⁻¹ * h by rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← sq, H, sq]; simp,
          show h * g⁻¹ = h⁻¹ * g by rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← sq, ← H, sq]; simp,
          mul_comm r s]

/-- If any two elements of `G` commute or have equal squares, then `ℚ[G]` is reduced, so `ℤ[G]` has
AJD. -/
private lemma hasAJD_of_sq (hD : ∀ g h : G, g * h = h * g ∨ g ^ 2 = h ^ 2) : HasAJD G := by
  have hred : IsReduced (MonoidAlgebra ℚ G) := by
    rw [isReduced_iff_pow_one_lt 2 one_lt_two]
    intro x hx
    refine eq_zero_of_normal ?_ (by rw [← sq, hx])
    have := polar_normal hD x x
    rw [← two_smul ℚ, ← two_smul ℚ] at this
    exact smul_right_injective _ (two_ne_zero (α := ℚ)) this
  intro a s n ha has _ hn _
  rw [hn.eq_zero, add_zero] at has
  rw [hn.eq_zero, ← has]
  exact ⟨ha, (intSubring G).zero_mem⟩

private lemma mem_zpowers_of_twist {H : Subgroup G}
    (hP : ∀ x ∈ H, ∀ y ∈ H, y⁻¹ * x * y ∈ Subgroup.zpowers x) {x y z : G} (hx : x ∈ H) (hy : y ∈ H)
    (hzz : z * z = 1) (hxy : y * x = x * y * z) : z ∈ Subgroup.zpowers x := by
  have h1 := hP x hx y hy
  rw [mul_assoc, twist_symm hzz hxy, mul_assoc, inv_mul_cancel_left] at h1
  exact (Subgroup.mul_mem_cancel_left _ (Subgroup.mem_zpowers x)).1 h1

private lemma sq_eq_aux {H : Subgroup G}
    (hP : ∀ x ∈ H, ∀ y ∈ H, y⁻¹ * x * y ∈ Subgroup.zpowers x) {u z : G} (hu : u ∈ H)
    (hz1 : z ≠ 1) (hzz : z * z = 1) (hzu : Commute z u) {k : ℕ} (hk : orderOf u = 2 ^ (k + 3))
    (l : ℕ) : ∀ v ∈ H, orderOf v = 2 ^ l → l ≤ k + 3 → Commute z v → v * u = u * v * z → False := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
  intro v hvH hl hlk hzv huv
  obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := by
    rcases l with _ | l
    · have : v = 1 := orderOf_eq_one_iff.1 (by simpa using hl)
      exact absurd (this ▸ Commute.one_left u) (not_commute_of_twist hz1 huv)
    · exact ⟨l, rfl⟩
  have hu0 := eq_pow_of_mem_zpowers (k := k + 2) hk hz1 hzz (mem_zpowers_of_twist hP hu hvH hzz huv)
  have hv0 := eq_pow_of_mem_zpowers hl hz1 hzz
    (mem_zpowers_of_twist hP hvH hu hzz (twist_symm hzz huv))
  have hv' := twist_mul_pow_two_pow hzz hzu hzv huv (k := k + 2) (l := l) (by omega) (by omega)
  rw [← hu0, ← hv0, hzz] at hv'
  obtain ⟨l', hl', h3⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one hv')
  exact ih l' (by omega) _ (H.mul_mem hvH (H.pow_mem hu _)) h3 (by omega)
    (hzv.mul_right (hzu.pow_right _)) (twist_mul hzu huv _)

/-- If every element of a subgroup of a `2`-group normalizes every cyclic subgroup of it, then two
elements of it whose commutator is central of order two have equal squares. -/
private lemma sq_eq_of_cyclic_normal (h2 : IsPGroup 2 G) {H : Subgroup G}
    (hP : ∀ x ∈ H, ∀ y ∈ H, y⁻¹ * x * y ∈ Subgroup.zpowers x) {u v z : G} (hu : u ∈ H)
    (hv : v ∈ H) (hz1 : z ≠ 1) (hzz : z * z = 1) (hzu : Commute z u) (hzv : Commute z v)
    (huv : v * u = u * v * z) : u ^ 2 = v ^ 2 := by
  have huv' := twist_symm hzz huv
  have key {x y : G} (hx : x ∈ H) (hy : y ∈ H) (hzy : Commute z y) (hxy : y * x = x * y * z)
      (s : ℕ) (hs : orderOf x = 2 ^ s) (hs2 : s ≤ 2) : x ^ 2 = z := by
    have h1 := mem_zpowers_of_twist hP hx hy hzz hxy
    match s, hs, hs2 with
    | 0, hs, _ =>
      have : x = 1 := orderOf_eq_one_iff.1 (by simpa using hs)
      exact absurd (this ▸ Commute.one_right y) (not_commute_of_twist hz1 hxy)
    | 1, hs, _ =>
      have := eq_pow_of_mem_zpowers (k := 0) hs hz1 hzz h1
      rw [pow_zero, pow_one] at this
      exact absurd (this ▸ hzy.symm) (not_commute_of_twist hz1 hxy)
    | 2, hs, _ => exact (eq_pow_of_mem_zpowers (k := 1) hs hz1 hzz h1).symm
  obtain ⟨s, hs⟩ := IsPGroup.iff_orderOf.1 h2 u
  obtain ⟨t, ht⟩ := IsPGroup.iff_orderOf.1 h2 v
  have hst : s ≤ 2 ∧ t ≤ 2 := by
    by_contra hcon
    rcases le_total t s with h | h
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ s by omega)
      exact sq_eq_aux hP hu hz1 hzz hzu hs t v hv ht h hzv huv
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ t by omega)
      exact sq_eq_aux hP hv hz1 hzz hzv ht s u hu hs h hzu huv'
  rw [key hu hv hzv huv s hs hst.1, key hv hu hzu huv' t ht hst.2]

/-! ### Self-centralizing normal abelian subgroups -/

private lemma exists_self_centralizing [Finite G] (h2 : IsPGroup 2 G) :
    ∃ A : Subgroup G, A.Normal ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      ∀ g, (∀ a ∈ A, g * a = a * g) → g ∈ A := by
  obtain ⟨A, ⟨hn, hc⟩, hmax⟩ := (Set.toFinite {A : Subgroup G | A.Normal ∧
    ∀ a ∈ A, ∀ b ∈ A, a * b = b * a}).exists_maximal ⟨⊥, inferInstance, by simp⟩
  refine ⟨A, hn, hc, fun g hg => ?_⟩
  by_contra hgA
  have : Group.IsNilpotent (G ⧸ A) := (h2.to_quotient A).isNilpotent
  obtain ⟨C, hC⟩ : ∃ C, C = (Subgroup.centralizer (A : Set G)).map (QuotientGroup.mk' A) :=
    ⟨_, rfl⟩
  have hCn : C.Normal := by
    rw [hC]; exact Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective A)
  have hCb : C ≠ ⊥ := fun h => hgA (by
    have h1 : QuotientGroup.mk' A g ∈ C := by
      rw [hC]
      exact Subgroup.mem_map_of_mem _ (Subgroup.mem_centralizer_iff.2 fun a ha => (hg a ha).symm)
    rw [h, Subgroup.mem_bot] at h1
    exact (QuotientGroup.eq_one_iff g).1 h1)
  obtain ⟨⟨y, hyC, hyZ⟩, hy1⟩ :=
    Subgroup.ne_bot_iff_exists_ne_one.1 (Group.IsNilpotent.inf_center_ne_bot_of_normal hCb)
  rw [SetLike.mem_coe, hC] at hyC
  obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.1 hyC
  have hxA : x ∉ A := fun h => hy1 (Subtype.ext
    (hxy.symm.trans ((QuotientGroup.eq_one_iff x).2 h)))
  -- the subgroup generated by `A` and `x`
  obtain ⟨B, hB⟩ : ∃ B, B = (Subgroup.zpowers y).comap (QuotientGroup.mk' A) := ⟨_, rfl⟩
  have hBn : B.Normal := by
    have : (Subgroup.zpowers y).Normal := by
      refine ⟨fun n hn g => ?_⟩
      obtain ⟨k, rfl⟩ := hn
      have h3 := Subgroup.mem_center_iff.1 ((Subgroup.center (G ⧸ A)).zpow_mem hyZ k) g
      change g * y ^ k * g⁻¹ ∈ _
      rw [h3, mul_inv_cancel_right]
      exact zpow_mem (Subgroup.mem_zpowers _) k
    rw [hB]; exact this.comap _
  have hle : A ≤ B := fun a ha => by
    have h3 : QuotientGroup.mk' A a = 1 := (QuotientGroup.eq_one_iff a).2 ha
    rw [hB, Subgroup.mem_comap, h3]
    exact one_mem _
  have hform (g : G) (hg : g ∈ B) : ∃ k : ℤ, ∃ a ∈ A, g = x ^ k * a := by
    rw [hB] at hg
    obtain ⟨k, hk⟩ := Subgroup.mem_comap.1 hg
    refine ⟨k, (x ^ k)⁻¹ * g, ?_, by rw [mul_inv_cancel_left]⟩
    rw [← QuotientGroup.eq]
    change QuotientGroup.mk' A (x ^ k) = QuotientGroup.mk' A g
    rw [map_zpow, hxy]; exact hk
  have hxa (a : G) (ha : a ∈ A) : Commute x a := (Subgroup.mem_centralizer_iff.1 hx a ha).symm
  refine hxA (hmax ⟨hBn, fun g hg h hh => ?_⟩ hle ?_)
  · obtain ⟨k, a, ha, rfl⟩ := hform g hg
    obtain ⟨l, b, hb, rfl⟩ := hform h hh
    exact ((((Commute.refl x).zpow_zpow k l).mul_right ((hxa b hb).zpow_left k)).mul_left
      (((hxa a ha).zpow_left l).symm.mul_right (hc a ha b hb))).eq
  · rw [hB, Subgroup.mem_comap, hxy]; exact Subgroup.mem_zpowers _

private lemma card_le_of_self_centralizing [Finite G] {A : Subgroup G} (hn : A.Normal)
    (hself : ∀ g, (∀ a ∈ A, g * a = a * g) → g ∈ A) {N : ℕ} (hN : Nat.card A ≤ N) :
    Nat.card G ≤ N * N ^ N := by
  have h1 : (MulAut.conjNormal (H := A)).ker ≤ A := fun g hg => by
    apply hself
    intro a ha
    have := congrArg (fun f : MulAut A => ((f ⟨a, ha⟩ : A) : G)) (MonoidHom.mem_ker.1 hg)
    simp only [MulAut.conjNormal_apply, MulAut.one_apply] at this
    rwa [mul_inv_eq_iff_eq_mul] at this
  have h2 : Nat.card (MulAut.conjNormal (H := A)).range ≤ Nat.card A ^ Nat.card A := by
    rw [← Nat.card_fun]
    refine Nat.card_le_card_of_injective (fun f a => (f : MulAut A) a) fun f g h => ?_
    exact Subtype.ext (MulEquiv.ext fun a => congrFun h a)
  have h3 : 0 < Nat.card A := Nat.card_pos
  rw [← Subgroup.card_ker_mul_card_range (MulAut.conjNormal (H := A))]
  exact Nat.mul_le_mul ((Subgroup.card_le_of_le h1).trans hN)
    (h2.trans ((Nat.pow_le_pow_left hN _).trans (Nat.pow_le_pow_right (h3.trans_le hN) hN)))

/-! ### Involutions of a normal abelian subgroup -/

/-- The elements of order at most two of a subgroup with commuting elements. -/
private def twoTor (A : Subgroup G) (hc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) : Subgroup G where
  carrier := {a | a ∈ A ∧ a ^ 2 = 1}
  one_mem' := ⟨A.one_mem, one_pow 2⟩
  mul_mem' {a b} ha hb := ⟨A.mul_mem ha.1 hb.1, by
    rw [(show Commute a b from hc a ha.1 b hb.1).mul_pow, ha.2, hb.2, one_mul]⟩
  inv_mem' {a} ha := ⟨A.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩

variable {A : Subgroup G} {hc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a}

private lemma card_le_pow [Finite G] (hc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (n : ℕ) :
    ∀ K : Subgroup G, K ≤ A → (∀ a ∈ K, a ^ 2 ^ n = 1) →
      Nat.card K ≤ Nat.card (twoTor A hc) ^ n := by
  induction n with
  | zero =>
    intro K _ h
    have : K = ⊥ := (Subgroup.eq_bot_iff_forall K).2 fun a ha => by simpa using h a ha
    rw [this]; simp
  | succ n ih =>
    intro K hK h
    let φ : K →* G :=
      { toFun := fun a => (a : G) ^ 2
        map_one' := by simp
        map_mul' := fun a b => (show Commute (a : G) b from hc a (hK a.2) b (hK b.2)).mul_pow 2 }
    have h1 : Nat.card φ.range ≤ Nat.card (twoTor A hc) ^ n := by
      apply ih
      · rintro _ ⟨a, rfl⟩
        exact A.pow_mem (hK a.2) 2
      · rintro _ ⟨a, rfl⟩
        change ((a : G) ^ 2) ^ 2 ^ n = 1
        rw [← pow_mul, ← pow_succ']
        exact h a a.2
    have h2 : Nat.card φ.ker ≤ Nat.card (twoTor A hc) := by
      refine Nat.card_le_card_of_injective
        (fun a => (⟨((a : K) : G), hK (a : K).2, MonoidHom.mem_ker.1 a.2⟩ : twoTor A hc)) ?_
      intro a b hab
      exact Subtype.ext (Subtype.ext (congrArg (fun x : twoTor A hc => (x : G)) hab))
    rw [← Subgroup.card_ker_mul_card_range φ, pow_succ']
    exact Nat.mul_le_mul h2 h1

private lemma card_twoTor_le [Finite G] (hn : A.Normal) (x : G)
    (hx : ∀ v ∈ twoTor A hc, x ^ 2 * v = v * x ^ 2) :
    Nat.card (twoTor A hc) ≤
      Nat.card (twoTor A hc ⊓ Subgroup.centralizer {x} : Subgroup G) ^ 2 := by
  have hconj (v : G) (hv : v ∈ twoTor A hc) : x * v * x⁻¹ ∈ twoTor A hc :=
    ⟨hn.conj_mem v hv.1 x, by rw [conj_pow, hv.2]; simp⟩
  have hcomm (v : G) (hv : v ∈ twoTor A hc) (w : G) (hw : w ∈ twoTor A hc) :
      w * (x * v * x⁻¹) = x * v * x⁻¹ * w := hc _ hw.1 _ (hconj v hv).1
  let φ : twoTor A hc →* G :=
    { toFun := fun v => (v : G) * (x * v * x⁻¹)
      map_one' := by simp
      map_mul' := fun v w => by
        rw [Subgroup.coe_mul,
          show x * ((v : G) * w) * x⁻¹ = (x * v * x⁻¹) * (x * w * x⁻¹) by group, mul_assoc,
          ← mul_assoc (w : G), hcomm v v.2 w w.2]
        simp only [mul_assoc] }
  have h1 : φ.range ≤ twoTor A hc ⊓ Subgroup.centralizer {x} := by
    rintro _ ⟨v, rfl⟩
    refine ⟨(twoTor A hc).mul_mem v.2 (hconj v v.2),
      Subgroup.mem_centralizer_singleton_iff.2 ?_⟩
    change (v : G) * (x * v * x⁻¹) * x = x * (v * (x * v * x⁻¹))
    have h2 : x * (x * v * x⁻¹) * x⁻¹ = v := by
      have := hx v v.2
      rw [sq] at this
      rw [show x * (x * (v : G) * x⁻¹) * x⁻¹ = x * x * v * (x * x)⁻¹ by group, this]
      group
    rw [hcomm v v.2 v v.2]
    calc x * ↑v * x⁻¹ * ↑v * x = x * ↑v * x⁻¹ * (x * (x * v * x⁻¹) * x⁻¹) * x := by rw [h2]
      _ = x * (↑v * (x * ↑v * x⁻¹)) := by group
      _ = _ := by rw [hcomm v v.2 v v.2]
  have h2 : Nat.card φ.ker ≤ Nat.card (twoTor A hc ⊓ Subgroup.centralizer {x} : Subgroup G) := by
    refine Nat.card_le_card_of_injective
      (fun a => (⟨((a : twoTor A hc) : G), (a : twoTor A hc).2, ?_⟩ :
        (twoTor A hc ⊓ Subgroup.centralizer {x} : Subgroup G))) ?_
    · obtain ⟨⟨v, hv⟩, ha⟩ := a
      have h3 : v * (x * v * x⁻¹) = 1 := ha
      refine Subgroup.mem_centralizer_singleton_iff.2 ?_
      change v * x = x * v
      rw [mul_eq_one_iff_inv_eq, inv_eq_of_mul_eq_one_left (by rw [← sq, hv.2])] at h3
      rw [eq_comm, ← mul_inv_eq_iff_eq_mul, ← h3]
    · intro a b hab
      exact Subtype.ext (Subtype.ext (congrArg
        (fun y : (twoTor A hc ⊓ Subgroup.centralizer {x} : Subgroup G) => (y : G)) hab))
  rw [← Subgroup.card_ker_mul_card_range φ, sq]
  exact Nat.mul_le_mul h2 (Subgroup.card_le_of_le h1)

/-- If MJD holds for a finite `2`-group and some element of a subgroup `H` does not normalize some
cyclic subgroup of `H`, then a subgroup of exponent at most two that commutes with `H` has order at
most four. -/
private lemma card_central_le [Finite G] (hG : HasMJD G) (h2 : IsPGroup 2 G) {H W : Subgroup G}
    (hW2 : ∀ w ∈ W, w ^ 2 = 1) (hWc : ∀ w ∈ W, ∀ x ∈ H, Commute w x) {x y : G} (hx : x ∈ H)
    (hy : y ∈ H) (hxy : y⁻¹ * x * y ∉ Subgroup.zpowers x) : Nat.card W ≤ 4 := by
  obtain ⟨P, hP⟩ : ∃ P : Set G, P = {w | w ∈ Subgroup.zpowers x ∧ w ^ 2 = 1} := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Set G, Q = {w | w ∈ W ∧ y⁻¹ * x * y * w ∈ Subgroup.zpowers x} :=
    ⟨_, rfl⟩
  have hPc : P.ncard ≤ 2 := by
    obtain ⟨s, hs⟩ := IsPGroup.iff_orderOf.1 h2 x
    have hsub : P ⊆ {1, x ^ 2 ^ (s - 1)} := by
      rw [hP]
      rintro w ⟨hw, hw2⟩
      by_cases h1 : w = 1
      · exact Or.inl h1
      · right
        rcases s with _ | s
        · have hx1 : x = 1 := orderOf_eq_one_iff.1 (by simpa using hs)
          rw [hx1, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hw
          exact absurd hw h1
        · exact eq_pow_of_mem_zpowers hs h1 (by rw [← sq, hw2]) hw
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_insert_le _ _).trans (by simp))
  have hQc : Q.ncard ≤ 2 := by
    rcases Q.eq_empty_or_nonempty with h | ⟨w₁, hw₁⟩
    · rw [h]; simp
    · refine le_trans (Set.ncard_le_ncard_of_injOn (fun w => w₁⁻¹ * w) (fun w hw => ?_)
        (fun a _ b _ hab => mul_left_cancel hab) (Set.toFinite P)) hPc
      rw [hQ] at hw hw₁
      rw [hP]
      refine ⟨?_, hW2 _ (W.mul_mem (W.inv_mem hw₁.1) hw.1)⟩
      have := (Subgroup.zpowers x).mul_mem ((Subgroup.zpowers x).inv_mem hw₁.2) hw.2
      rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at this
  have hsub : (W : Set G) ⊆ P ∪ Q := fun w hw => by
    have hhat (g : G) (hg : g ∈ H) : Commute (el g) (hat (Subgroup.zpowers w)) :=
      (commute_hat_zpowers (hWc w hw g hg)).symm
    rcases hG.le_or_conj_mem (Subgroup.zpowers x) (Subgroup.zpowers w)
      (by rintro _ ⟨m, rfl⟩; exact hhat _ (H.zpow_mem hx m)) (hhat y hy)
      (Subgroup.mem_zpowers x) with h | ⟨a, ha, b, hb, h⟩
    · left; rw [hP]; exact ⟨h (Subgroup.mem_zpowers w), hW2 w hw⟩
    · right; rw [hQ]
      rcases eq_one_or_eq_of_mem_zpowers (hW2 w hw) hb with rfl | rfl
      · rw [mul_one] at h
        exact absurd (h ▸ ha) hxy
      · refine ⟨hw, ?_⟩
        rw [h, mul_assoc, ← sq, hW2 b hw, mul_one]
        exact ha
  calc Nat.card W = (W : Set G).ncard := rfl
    _ ≤ (P ∪ Q).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ P.ncard + Q.ncard := Set.ncard_union_le _ _
    _ ≤ 4 := by omega

/-- If MJD holds for a finite `2`-group, then an element inverted by another element has order at
most eight. -/
private lemma pow_eight_eq_one_of_inverted [Finite G] (hG : HasMJD G) (h2 : IsPGroup 2 G) {e g : G}
    (hinv : g⁻¹ * e * g = e⁻¹) : e ^ 8 = 1 := by
  by_contra hcon
  obtain ⟨s, hs⟩ := IsPGroup.iff_orderOf.1 h2 e
  have hs4 : 4 ≤ s := by
    by_contra! h
    exact hcon (orderOf_dvd_iff_pow_eq_one.1 (by
      rw [hs]; exact pow_dvd_pow 2 (show s ≤ 3 by omega)))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs4
  have hz {w : G} (hw : w ∈ Subgroup.zpowers e) : g⁻¹ * w * g = w⁻¹ := by
    obtain ⟨m, rfl⟩ := hw
    have h1 : (g⁻¹ * e * g⁻¹⁻¹) ^ m = g⁻¹ * e ^ m * g⁻¹⁻¹ := conj_zpow
    rw [inv_inv, hinv, inv_zpow] at h1
    exact h1.symm
  have hself {w : G} (hw : w ∈ Subgroup.zpowers e) (h : Commute w g) : w * w = 1 := by
    have h1 := hz hw
    rw [mul_assoc, h.eq, inv_mul_cancel_left] at h1
    nth_rewrite 1 [h1]
    exact inv_mul_cancel _
  obtain ⟨ε, hε⟩ : ∃ ε, ε = e ^ 2 ^ (k + 2) := ⟨_, rfl⟩
  have hεe : ε ∈ Subgroup.zpowers e := by rw [hε]; exact pow_mem (Subgroup.mem_zpowers e) _
  have hε2 : ε * ε ≠ 1 := by
    rw [hε, ← pow_add, ← two_mul, ← pow_succ']; exact pow_two_pow_ne_one hs (by omega)
  have hε4 : ε ^ 4 = 1 := by
    rw [hε, ← pow_mul, show 2 ^ (k + 2) * 4 = 2 ^ (k + 4) by ring, ← hs, pow_orderOf_eq_one]
  have hNe {w : G} (hw : w ∈ Subgroup.zpowers ε) : w ∈ Subgroup.zpowers e :=
    (Subgroup.zpowers_le.2 hεe) hw
  have hgN : Commute (el g) (hat (Subgroup.zpowers ε)) := by
    apply commute_el_hat
    refine fun w => ⟨fun hw => ?_, fun hw => ?_⟩
    · have h1 := hz (hNe hw)
      rw [mul_assoc, inv_mul_eq_iff_eq_mul] at h1
      have h3 : g * w * g⁻¹ = w⁻¹ := by
        calc g * w * g⁻¹ = w⁻¹ * (w * g) * w * g⁻¹ := by group
          _ = w⁻¹ := by rw [h1]; group
      rw [h3]; exact inv_mem hw
    · have h1 := hz (hNe hw)
      rw [show g⁻¹ * (g * w * g⁻¹) * g = w by group] at h1
      rw [h1]; exact inv_mem hw
  have hYN (c : G) (hc : c ∈ Subgroup.zpowers g) : Commute (el c) (hat (Subgroup.zpowers ε)) := by
    obtain ⟨m, rfl⟩ := mem_powers_iff_mem_zpowers.2 hc
    change Commute (el (g ^ m)) _
    rw [← el_pow]
    exact hgN.pow_left m
  rcases hG.le_or_conj_mem (Subgroup.zpowers g) (Subgroup.zpowers ε) hYN (g := e)
    (commute_hat_zpowers (by rw [hε]; exact (Commute.refl e).pow_left _)).symm
    (Subgroup.mem_zpowers g) with h | ⟨a, ha, b, hb, h⟩
  · obtain ⟨m, hm⟩ := h (Subgroup.mem_zpowers ε)
    exact hε2 (hself hεe (hm ▸ (Commute.refl g).zpow_left m))
  · have h1 : e⁻¹ * g * e = g * (e * e) := by
      have h3 := hz (inv_mem (Subgroup.mem_zpowers e))
      rw [inv_inv, mul_assoc, inv_mul_eq_iff_eq_mul] at h3
      rw [h3, mul_assoc]
    rw [h1] at h
    have h3 : e * e * b⁻¹ = g⁻¹ * a := by
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← h, inv_mul_cancel_left]
    have h4 : Commute (e * e * b⁻¹) g := by
      rw [h3]
      obtain ⟨m, rfl⟩ := ha
      exact (Commute.refl g).inv_left.mul_left ((Commute.refl g).zpow_left m)
    have h5 := hself (mul_mem (mul_mem (Subgroup.mem_zpowers e) (Subgroup.mem_zpowers e))
      (inv_mem (hNe hb))) h4
    have h6 : Commute e b := by
      obtain ⟨m, rfl⟩ := hNe hb
      exact (Commute.refl e).zpow_right m
    have h7 : b ^ 4 = 1 := by
      obtain ⟨m, rfl⟩ := mem_powers_iff_mem_zpowers.2 hb
      change (ε ^ m) ^ 4 = 1
      rw [← pow_mul, mul_comm, pow_mul, hε4, one_pow]
    have h8 : (e * e * b⁻¹) ^ 4 = 1 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, sq (e * e * b⁻¹), h5, one_pow]
    rw [((h6.mul_left h6).inv_right).mul_pow, inv_pow, h7, inv_one, mul_one, ← sq, ← pow_mul] at h8
    exact hcon h8

/-! ### The bound -/

/-- For a finite `2`-group with MJD, let `A` be a normal subgroup with commuting elements and let
`g² ∈ A`. If some `a ∈ A` that does not commute with `g` has `a² ≠ g²` or `(a g)² ≠ g²`, then `A`
has order at most `2 ^ 24`. -/
private lemma card_le_of_not_sq [Finite G] (hG : HasMJD G) (h2 : IsPGroup 2 G) (hn : A.Normal)
    (hc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) {g a : G} (hg2 : g ^ 2 ∈ A) (ha : a ∈ A)
    (hag : ¬ Commute a g) (hD : ¬ (a ^ 2 = g ^ 2 ∧ (a * g) ^ 2 = g ^ 2)) :
    Nat.card A ≤ 2 ^ 24 := by
  have hconj (b : G) (hb : b ∈ A) : g⁻¹ * b * g ∈ A := by simpa using hn.conj_mem b hb g⁻¹
  -- commutators with `g`
  obtain ⟨κ, hκ⟩ : ∃ κ : G → G, κ = fun b => b⁻¹ * (g⁻¹ * b * g) := ⟨_, rfl⟩
  have hκA (b : G) (hb : b ∈ A) : κ b ∈ A := by
    rw [hκ]; exact A.mul_mem (A.inv_mem hb) (hconj b hb)
  have hκinv (b : G) (hb : b ∈ A) : g⁻¹ * κ b * g = (κ b)⁻¹ := by
    have h1 := hc _ hg2 _ hb
    rw [hκ]
    have h3 : g⁻¹ * (g⁻¹ * b * g) * g = b := by
      calc g⁻¹ * (g⁻¹ * b * g) * g = (g ^ 2)⁻¹ * (b * g ^ 2) := by rw [sq]; group
        _ = b := by rw [← h1, inv_mul_cancel_left]
    calc g⁻¹ * (b⁻¹ * (g⁻¹ * b * g)) * g = (g⁻¹ * b * g)⁻¹ * (g⁻¹ * (g⁻¹ * b * g) * g) := by group
      _ = _ := by rw [h3]; group
  -- few fixed involutions
  have hW : Nat.card (twoTor A hc ⊓ Subgroup.centralizer {g} : Subgroup G) ≤ 4 := by
    by_contra hcon
    set H : Subgroup G := A ⊔ Subgroup.zpowers g with hH
    have hAH : A ≤ H := le_sup_left
    have hgH : g ∈ H := (le_sup_right : Subgroup.zpowers g ≤ H) (Subgroup.mem_zpowers g)
    have hP : ∀ x ∈ H, ∀ y ∈ H, y⁻¹ * x * y ∈ Subgroup.zpowers x := by
      intro x hx y hy
      by_contra hxy
      refine hcon (card_central_le hG h2 (fun w hw => hw.1.2) (fun w hw x hx => ?_) hx hy hxy)
      have : H ≤ Subgroup.centralizer {w} := by
        rw [hH, sup_le_iff, Subgroup.zpowers_le]
        refine ⟨fun b hb => Subgroup.mem_centralizer_singleton_iff.2 (hc b hb w hw.1.1),
          Subgroup.mem_centralizer_singleton_iff.2
            (Subgroup.mem_centralizer_singleton_iff.1 hw.2).symm⟩
      exact (Subgroup.mem_centralizer_singleton_iff.1 (this hx)).symm
    -- the commutator of `g` and `a` is central of order two
    obtain ⟨z, hz⟩ : ∃ z, z = g⁻¹ * a⁻¹ * g * a := ⟨_, rfl⟩
    have hza : z ∈ Subgroup.zpowers a := by
      have h1 := inv_mem (hP a (hAH ha) g hgH)
      rw [hz, show g⁻¹ * a⁻¹ * g = (g⁻¹ * a * g)⁻¹ by group]
      exact mul_mem h1 (Subgroup.mem_zpowers a)
    have hzg : z ∈ Subgroup.zpowers g := by
      have h1 := hP g hgH a (hAH ha)
      rw [hz, mul_assoc, mul_assoc, ← mul_assoc a⁻¹]
      exact mul_mem (inv_mem (Subgroup.mem_zpowers g)) h1
    have hzac : Commute z a := by
      obtain ⟨m, rfl⟩ := hza; exact (Commute.refl a).zpow_left m
    have hzgc : Commute z g := by
      obtain ⟨m, rfl⟩ := hzg; exact (Commute.refl g).zpow_left m
    have htw : g * a = a * g * z := by rw [hz]; group
    have hz1 : z ≠ 1 := fun h => hag (by rw [h, mul_one] at htw; exact htw.symm)
    have hzz : z * z = 1 := by
      have h1 := hκinv a ha
      have h3 : κ a = z⁻¹ := by rw [hκ, hz]; group
      rw [h3, inv_inv, mul_assoc, (hzgc.inv_left).eq, inv_mul_cancel_left] at h1
      nth_rewrite 1 [← h1]
      exact inv_mul_cancel z
    apply hD
    constructor
    · exact sq_eq_of_cyclic_normal h2 hP (hAH ha) hgH hz1 hzz hzac hzgc htw
    · refine sq_eq_of_cyclic_normal h2 hP (H.mul_mem (hAH ha) hgH) hgH hz1 hzz
        (hzac.mul_right hzgc) hzgc ?_
      rw [← mul_assoc, htw, mul_assoc (a * g), hzgc.eq]
      simp only [mul_assoc]
  have hV : Nat.card (twoTor A hc) ≤ 16 :=
    (card_twoTor_le (hc := hc) hn g fun v hv => hc _ hg2 _ hv.1).trans
      ((Nat.pow_le_pow_left hW 2).trans (by norm_num))
  -- eighth powers of elements of `A` commute with `g`
  have hκ8 (b : G) (hb : b ∈ A) : κ b ^ 8 = 1 := pow_eight_eq_one_of_inverted hG h2 (hκinv b hb)
  have hκpow (b : G) (hb : b ∈ A) (n : ℕ) : κ (b ^ n) = κ b ^ n := by
    have h1 : Commute b⁻¹ (g⁻¹ * b * g) := hc _ (A.inv_mem hb) _ (hconj b hb)
    have h3 : (g⁻¹ * b * g) ^ n = g⁻¹ * b ^ n * g := by
      have := conj_pow (i := n) (a := g⁻¹) (b := b)
      rwa [inv_inv] at this
    rw [hκ]
    change (b ^ n)⁻¹ * (g⁻¹ * b ^ n * g) = _
    rw [h1.mul_pow, h3, inv_pow]
  have hκ1 (b : G) (hb : κ b = 1) : Commute b g := by
    rw [hκ] at hb
    change b⁻¹ * (g⁻¹ * b * g) = 1 at hb
    rw [inv_mul_eq_one, mul_assoc, eq_inv_mul_iff_mul_eq] at hb
    exact hb.symm
  have hb8 (b : G) (hb : b ∈ A) : Commute (b ^ 8) g := hκ1 _ (by rw [hκpow b hb, hκ8 b hb])
  obtain ⟨a', ha', hz1, hz2⟩ : ∃ a' ∈ A, κ a' ≠ 1 ∧ κ a' ^ 2 = 1 := by
    have h1 : κ a ≠ 1 := fun h => hag (hκ1 a h)
    by_cases h3 : κ a ^ 2 = 1
    · exact ⟨a, ha, h1, h3⟩
    by_cases h4 : κ a ^ 4 = 1
    · exact ⟨a ^ 2, A.pow_mem ha 2, by rwa [hκpow a ha], by rw [hκpow a ha, ← pow_mul]; exact h4⟩
    · exact ⟨a ^ 4, A.pow_mem ha 4, by rwa [hκpow a ha],
        by rw [hκpow a ha, ← pow_mul]; exact hκ8 a ha⟩
  have hzz : κ a' * κ a' = 1 := by rw [← sq, hz2]
  have hzg : Commute (κ a') g := by
    have h1 := hκinv a' ha'
    rw [inv_eq_of_mul_eq_one_left hzz, mul_assoc, inv_mul_eq_iff_eq_mul] at h1
    exact h1
  have htw : g * a' = a' * g * κ a' := by
    have h1 : a' * g * κ a' = g * a' * (κ a' * κ a') := by
      have h3 : a' * g = g * a' * κ a' := by rw [hκ]; group
      rw [h3, mul_assoc]
    rw [h1, hzz, mul_one]
  have hF8 (f : G) (hf : f ∈ A) (hfg : Commute f g) : (a' * f) ^ 8 = 1 := by
    refine pow_eight_eq_one_of_twist hG h2 (u := a' * f) (v := g) (z := κ a') hz1 hzz
      (hc _ (hκA a' ha') _ (A.mul_mem ha' hf)) hzg ?_
    have h1 : f * κ a' = κ a' * f := hc _ hf _ (hκA a' ha')
    calc g * (a' * f) = a' * g * κ a' * f := by rw [← mul_assoc, htw]
      _ = a' * (g * f) * κ a' := by simp only [mul_assoc]; rw [h1]
      _ = a' * f * g * κ a' := by rw [← hfg.eq]; simp only [mul_assoc]
  have ha'8 : a' ^ 8 = 1 := by simpa using hF8 1 A.one_mem (Commute.one_left g)
  have hexp (b : G) (hb : b ∈ A) : b ^ 2 ^ 6 = 1 := by
    have h1 := hF8 (b ^ 8) (A.pow_mem hb 8) (hb8 b hb)
    have h3 : Commute a' (b ^ 8) := hc _ ha' _ (A.pow_mem hb 8)
    rw [h3.mul_pow, ha'8, one_mul, ← pow_mul] at h1
    exact h1
  calc Nat.card A ≤ Nat.card (twoTor A hc) ^ 6 := card_le_pow hc 6 A le_rfl hexp
    _ ≤ 16 ^ 6 := Nat.pow_le_pow_left hV 6
    _ = 2 ^ 24 := by norm_num

/-- For a finite `2`-group with MJD, let `A` be a self-centralizing normal subgroup with commuting
elements such that `a² = (a g)² = g²` whenever `g ∉ A`, `g² ∈ A` and `a ∈ A` does not commute with
`g`. If some two noncommuting elements of the group have different squares, then `A` has order at
most `2 ^ 24`. -/
private lemma card_le_of_forall_sq [Finite G] (hG : HasMJD G) (h2 : IsPGroup 2 G) (hn : A.Normal)
    (hc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (hself : ∀ g, (∀ a ∈ A, g * a = a * g) → g ∈ A)
    (hD : ∀ g, g ∉ A → g ^ 2 ∈ A → ∀ a ∈ A, ¬ Commute a g → a ^ 2 = g ^ 2 ∧ (a * g) ^ 2 = g ^ 2)
    (hnD : ∃ u v : G, ¬ Commute u v ∧ u ^ 2 ≠ v ^ 2) : Nat.card A ≤ 2 ^ 24 := by
  have hex (g : G) (hg : g ∉ A) : ∃ a ∈ A, ¬ Commute a g := by
    by_contra! h
    exact hg (hself g fun a ha => (h a ha).eq.symm)
  -- outer elements with square in `A` invert `A`
  have hsq1 (g : G) (hg : g ∉ A) (hg2 : g ^ 2 ∈ A) (a : G) (ha : a ∈ A) (hag : Commute a g) :
      a ^ 2 = 1 := by
    obtain ⟨b, hb, hbg⟩ := hex g hg
    have h1 : ¬ Commute (a * b) g := fun h => hbg (by
      have := hag.inv_left.mul_left h
      rwa [inv_mul_cancel_left] at this)
    have h3 := (hD g hg hg2 _ (A.mul_mem ha hb) h1).1
    rw [(show Commute a b from hc a ha b hb).mul_pow, (hD g hg hg2 b hb hbg).1] at h3
    simpa using h3
  have hinv (g : G) (hg : g ∉ A) (hg2 : g ^ 2 ∈ A) (a : G) (ha : a ∈ A) : g * a * g⁻¹ = a⁻¹ := by
    by_cases hag : Commute a g
    · have h1 := hsq1 g hg hg2 a ha hag
      rw [← hag.eq, mul_inv_cancel_right]
      exact (inv_eq_of_mul_eq_one_left (by rw [← sq, h1])).symm
    · have h1 := (hD g hg hg2 a ha hag).2
      rw [sq, sq, ← mul_assoc, mul_left_inj, mul_assoc] at h1
      rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
      exact h1
  obtain ⟨u, v, huv, huv2⟩ := hnD
  by_cases hall : ∀ x, x ∉ A → x ^ 2 ∈ A
  · -- then `A` has index at most two, and the hypothesis fails
    exfalso
    by_cases hu : u ∈ A
    · have hv : v ∉ A := fun hv => huv (hc u hu v hv)
      exact huv2 (hD v hv (hall v hv) u hu huv).1
    · by_cases hv : v ∈ A
      · exact huv2 (hD u hu (hall u hu) v hv fun h => huv h.symm).1.symm
      · have h1 : u * v⁻¹ ∈ A := by
          apply hself
          intro a ha
          have h3 := hinv v hv (hall v hv) a⁻¹ (A.inv_mem ha)
          have h4 := hinv u hu (hall u hu) a⁻¹ (A.inv_mem ha)
          rw [inv_inv, mul_inv_eq_iff_eq_mul] at h3 h4
          calc u * v⁻¹ * a = u * (v⁻¹ * (a * v)) * v⁻¹ := by group
            _ = u * a⁻¹ * v⁻¹ := by rw [← h3, inv_mul_cancel_left]
            _ = a * (u * v⁻¹) := by rw [h4, mul_assoc]
        have h3 : ¬ Commute (u * v⁻¹) v := fun h => huv (by
          have := h.mul_left (Commute.refl v)
          rwa [inv_mul_cancel_right] at this)
        have h4 := (hD v hv (hall v hv) _ h1 h3).2
        rw [inv_mul_cancel_right] at h4
        exact huv2 h4
  push Not at hall
  obtain ⟨x, hx, hx2⟩ := hall
  obtain ⟨y, hy, hy2, hy4⟩ : ∃ y, y ∉ A ∧ y ^ 2 ∉ A ∧ (y ^ 2) ^ 2 ∈ A := by
    classical
    have hP : ∃ n, x ^ 2 ^ n ∈ A := by
      obtain ⟨n, hn⟩ := h2 x
      exact ⟨n, by rw [hn]; exact A.one_mem⟩
    obtain ⟨j, hj⟩ : ∃ j, Nat.find hP = j + 2 := by
      have h0 : Nat.find hP ≠ 0 := fun h => hx (by simpa [h] using Nat.find_spec hP)
      have h1 : Nat.find hP ≠ 1 := fun h => hx2 (by simpa [h] using Nat.find_spec hP)
      exact ⟨Nat.find hP - 2, by omega⟩
    refine ⟨x ^ 2 ^ j, Nat.find_min hP (by omega), ?_, ?_⟩
    · rw [← pow_mul, ← pow_succ]; exact Nat.find_min hP (by omega)
    · rw [← pow_mul, ← pow_mul, show 2 ^ j * (2 * 2) = 2 ^ (j + 2) by ring, ← hj]
      exact Nat.find_spec hP
  obtain ⟨g, hg⟩ : ∃ g, g = y ^ 2 := ⟨_, rfl⟩
  rw [← hg] at hy2 hy4
  have hgi := hinv g hy2 hy4
  obtain ⟨a, ha, hag⟩ := hex g hy2
  obtain ⟨z, hz⟩ : ∃ z, z = a ^ 2 := ⟨_, rfl⟩
  have hzg2 : z = g ^ 2 := by rw [hz]; exact (hD g hy2 hy4 a ha hag).1
  have hzA : z ∈ A := by rw [hz]; exact A.pow_mem ha 2
  have hzy : Commute z y := by
    rw [hzg2, hg, ← pow_mul]; exact (Commute.refl y).pow_left _
  have hz1 : z ≠ 1 := fun h => hag (by
    have h1 : a⁻¹ = a := inv_eq_of_mul_eq_one_left (by rw [← sq, ← hz, h])
    have h3 := hgi a ha
    rw [h1, mul_inv_eq_iff_eq_mul] at h3
    exact h3.symm)
  have hzz : z * z = 1 := by
    have h1 := hgi z hzA
    have h3 : Commute z g := by rw [hzg2]; exact (Commute.refl g).pow_left 2
    rw [← h3.eq, mul_inv_cancel_right] at h1
    nth_rewrite 1 [h1]
    exact inv_mul_cancel z
  obtain ⟨ω, hω⟩ : ∃ ω, ω = a⁻¹ * (y * a * y⁻¹) := ⟨_, rfl⟩
  have hya : y * a * y⁻¹ ∈ A := hn.conj_mem a ha y
  have hωA : ω ∈ A := by rw [hω]; exact A.mul_mem (A.inv_mem ha) hya
  have hω2 : ω ^ 2 = 1 := by
    have h1 : Commute a⁻¹ (y * a * y⁻¹) := hc _ (A.inv_mem ha) _ hya
    rw [hω, h1.mul_pow, conj_pow, ← hz, ← hzy.eq, mul_inv_cancel_right, inv_pow, ← hz,
      inv_mul_cancel]
  have hωy : y * ω * y⁻¹ = ω * z := by
    have h1 : y * (y * a * y⁻¹) * y⁻¹ = a⁻¹ := by
      rw [← hgi a ha, hg, sq]; group
    have h3 : y * a * y⁻¹ = a * ω := by rw [hω, mul_inv_cancel_left]
    have h4 : y * ω * y⁻¹ = (y * a * y⁻¹)⁻¹ * (y * (y * a * y⁻¹) * y⁻¹) := by rw [hω]; group
    have h5 : Commute a⁻¹ ω⁻¹ := hc _ (A.inv_mem ha) _ (A.inv_mem hωA)
    rw [h4, h1, h3, mul_inv_rev, mul_assoc, inv_eq_of_mul_eq_one_left (by rw [← sq, hω2]),
      ← sq, inv_pow, ← hz, inv_eq_of_mul_eq_one_left hzz]
  have hωn : ¬ Commute ω y := fun h => hz1 (by
    rw [← h.eq, mul_inv_cancel_right] at hωy
    simpa using hωy.symm)
  have hW (v : G) (hv : v ∈ (twoTor A hc ⊓ Subgroup.centralizer {y} : Subgroup G)) :
      v = 1 ∨ v = z := by
    have hvy : Commute v y := Subgroup.mem_centralizer_singleton_iff.1 hv.2
    rcases hG.le_or_conj_mem (Subgroup.zpowers ω) (Subgroup.zpowers v)
      (by rintro _ ⟨m, rfl⟩
          exact (commute_hat_zpowers (hc _ hv.1.1 _ (A.zpow_mem hωA m))).symm)
      (commute_hat_zpowers hvy.inv_right).symm (Subgroup.mem_zpowers ω) with h | ⟨s, hs, t, ht, h⟩
    · rcases eq_one_or_eq_of_mem_zpowers hω2 (h (Subgroup.mem_zpowers v)) with h | h
      · exact Or.inl h
      · exact absurd (h ▸ hvy) hωn
    · rw [inv_inv, hωy] at h
      have hty : Commute t y := by
        obtain ⟨m, rfl⟩ := ht
        exact hvy.zpow_left m
      rcases eq_one_or_eq_of_mem_zpowers hω2 hs with h3 | h3
      · refine absurd ?_ hωn
        rw [h3, one_mul] at h
        rw [show ω = t * z⁻¹ by rw [← h, mul_inv_cancel_right]]
        exact hty.mul_left hzy.inv_left
      · rw [h3] at h
        have h4 := mul_left_cancel h
        rcases eq_one_or_eq_of_mem_zpowers hv.1.2 ht with h5 | h5
        · exact absurd (h4.trans h5) hz1
        · exact Or.inr (h5.symm.trans h4.symm)
  have hWc : Nat.card (twoTor A hc ⊓ Subgroup.centralizer {y} : Subgroup G) ≤ 2 := by
    have hsub : ((twoTor A hc ⊓ Subgroup.centralizer {y} : Subgroup G) : Set G) ⊆ {1, z} :=
      fun v hv => hW v hv
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_insert_le _ _).trans (by simp))
  have hV : Nat.card (twoTor A hc) ≤ 4 :=
    (card_twoTor_le (hc := hc) hn y fun v hv => by
      have h1 := hgi v hv.1
      rw [inv_eq_of_mul_eq_one_left (show v * v = 1 by rw [← sq, hv.2]), mul_inv_eq_iff_eq_mul,
        hg] at h1
      exact h1).trans ((Nat.pow_le_pow_left hWc 2).trans (by norm_num))
  have hexp (b : G) (hb : b ∈ A) : b ^ 2 ^ 2 = 1 := by
    rw [sq 2, pow_mul]
    by_cases hbg : Commute b g
    · rw [hsq1 g hy2 hy4 b hb hbg, one_pow]
    · rw [(hD g hy2 hy4 b hb hbg).1, ← hzg2, sq, hzz]
  calc Nat.card A ≤ Nat.card (twoTor A hc) ^ 2 := card_le_pow hc 2 A le_rfl hexp
    _ ≤ 4 ^ 2 := Nat.pow_le_pow_left hV 2
    _ ≤ 2 ^ 24 := by norm_num

/-- A finite `2`-group with MJD and without AJD has order at most `N * N ^ N` for each
`N ≥ 2 ^ 24`. -/
private theorem card_le_of_not_ajd [Finite G] (hG : HasMJD G) (h2 : IsPGroup 2 G) (hA : ¬ HasAJD G)
    {N : ℕ} (hN : 2 ^ 24 ≤ N) : Nat.card G ≤ N * N ^ N := by
  obtain ⟨A, hn, hc, hself⟩ := exists_self_centralizing h2
  apply card_le_of_self_centralizing hn hself
  refine le_trans ?_ hN
  have hnD : ∃ u v : G, ¬ Commute u v ∧ u ^ 2 ≠ v ^ 2 := by
    by_contra! h
    exact hA (hasAJD_of_sq fun u v => by
      by_cases huv : Commute u v
      · exact Or.inl huv
      · exact Or.inr (h u v huv))
  by_cases hD : ∀ g, g ∉ A → g ^ 2 ∈ A → ∀ a ∈ A, ¬ Commute a g →
      a ^ 2 = g ^ 2 ∧ (a * g) ^ 2 = g ^ 2
  · exact card_le_of_forall_sq hG h2 hn hc hself hD hnD
  · push Not at hD
    obtain ⟨g, -, hg2, a, ha, hag, h⟩ := hD
    exact card_le_of_not_sq hG h2 hn hc hg2 ha hag fun h' => h h'.1 h'.2

end GroupRing

/--
**Finitely many $2$-groups have MJD but not AJD.** There is a natural number $B$ such that every
finite $2$-group $G$ whose integral group ring $\mathbb{Z}[G]$ has the multiplicative Jordan
decomposition property (MJD) but not the additive Jordan decomposition property (AJD) has order
at most $B$.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 16.104 (A. W. Hales, I. B. S.
Passi) (not read; unverified); resolution, in the affirmative: A. W. Hales, I. B. S. Passi and L.
E. Wilson, The multiplicative Jordan decomposition in group rings, II, J. Algebra 316 (2007), no. 1,
109-132; corrigendum, J. Algebra 371 (2012), 665-666.
-/
theorem finitelyManyTwoGroupsMJDNotAJD_holds : finitelyManyTwoGroupsMJDNotAJD := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 ^ 24 ≤ N := ⟨_, le_rfl⟩
  exact ⟨N * N ^ N, fun G _ _ h2 hG hA => card_le_of_not_ajd hG h2 hA hN⟩

end MathlibExt.GroupTheory.IntegralGroupRingJordanDecompositionKourovka16Problem104Wanted
