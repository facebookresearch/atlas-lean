/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Möbius and divisor sums over variable powers of monic polynomials

We define the variable power and minimum exponent, and bound two sums over monic polynomials
whose variable power has bounded degree. For the unsigned sum we bound the number of monic
divisors by separating the irreducibles of small degree from those of large degree.
-/

open Polynomial UniqueFactorizationMonoid

namespace MetaMathlibExt

@[expose] public section

/-- **The minimal exponent $\kappa_{\min}$.** Let $F$ be a field and let $\kappa$ be a function
from $F[T]$ to the natural numbers. Then $\kappa_{\min}$ is the minimum of $\kappa(P)$ over all
monic irreducible polynomials $P \in F[T]$.

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Section 1, definition of
`κ_min`. -/
public noncomputable def kappaMin {F : Type*} [Field F] (κ : F[X] → ℕ) : ℕ :=
  ⨅ P : {P : F[X] // P.Monic ∧ Irreducible P}, κ P

/-- **$\kappa_{\min}$ is a lower bound for $\kappa$.** Let $F$ be a field, let $\kappa$ assign a
natural number to each polynomial in $F[T]$, and let $\kappa_{\min}$ be the minimum of $\kappa(P)$
over the monic irreducible $P \in F[T]$. Then $\kappa_{\min} \le \kappa(P)$ for every monic
irreducible $P \in F[T]$.

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Section 1, definition of
`κ_min`. -/
public theorem kappaMin_le {F : Type*} [Field F] (κ : F[X] → ℕ) {P : F[X]} (hm : P.Monic)
    (hP : Irreducible P) : kappaMin κ ≤ κ P :=
  ciInf_le (OrderBot.bddBelow _) (⟨P, hm, hP⟩ : {P : F[X] // P.Monic ∧ Irreducible P})

/-- **The $\kappa$-power of a polynomial.** Let $F$ be a field and let $\kappa$ be a function
from $F[T]$ to the natural numbers. For nonzero $f \in F[T]$ and a monic irreducible $P$, write
$\nu_P(f)$ for the multiplicity of $P$ in $f$. The $\kappa$-power of $f$ is
$f^\kappa = \prod_P P^{\nu_P(f)\, \kappa(P)}$, the product over the monic irreducible $P$ dividing
$f$; it does not depend on the leading coefficient of $f$. For $f = 0$ the product is empty and
$0^\kappa = 1$.

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Section 3, definition of
`f ^ κ`. -/
public noncomputable def kappaPow {F : Type*} [Field F] (κ : F[X] → ℕ) (f : F[X]) : F[X] :=
  open scoped Classical in
  ((normalizedFactors f).map fun P => P ^ κ P).prod

/-- **The $\kappa$-power of $1$.** Let $F$ be a field and let $\kappa$ be a function from $F[T]$
to the natural numbers. Then the $\kappa$-power of the constant polynomial $1$ is $1^\kappa = 1$.

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Section 3, definition of
`f ^ κ`. -/
public theorem kappaPow_one {F : Type*} [Field F] (κ : F[X] → ℕ) :
    kappaPow κ (1 : F[X]) = 1 := by
  classical
  simp [kappaPow]

/-- **The $\kappa$-power of a monic irreducible polynomial.** Let $F$ be a field and let $\kappa$
be a function from $F[T]$ to the natural numbers. For every monic irreducible $P \in F[T]$, the
$\kappa$-power of $P$ is $P^\kappa = P^{\kappa(P)}$.

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Section 3, definition of
`f ^ κ`. -/
public theorem kappaPow_of_irreducible {F : Type*} [Field F] (κ : F[X] → ℕ) {P : F[X]}
    (hm : P.Monic) (hP : Irreducible P) : kappaPow κ P = P ^ κ P := by
  classical
  simp [kappaPow, normalizedFactors_irreducible hP, hm.normalize_eq_self]

/-- **A monic polynomial divides its κ-power.** Over a field, if every monic
irreducible has a nonzero κ-exponent, then every monic polynomial divides its
κ-power. -/
public theorem dvd_kappaPow {F : Type*} [Field F] (κ : F[X] → ℕ)
    (hκ : ∀ p : F[X], p.Monic → Irreducible p → κ p ≠ 0) {r : F[X]} (hr : r.Monic) :
    r ∣ kappaPow κ r := by
  classical
  have h := Multiset.prod_dvd_prod_of_dvd (S := normalizedFactors r) id (fun p => p ^ κ p)
    (fun p hp => by
      obtain ⟨hirr, hm, _⟩ := (Polynomial.mem_normalizedFactors_iff hr.ne_zero).mp hp
      exact dvd_pow_self _ (hκ p hm hirr))
  simpa [kappaPow, prod_normalizedFactors_eq hr.ne_zero, hr.normalize_eq_self] using h

namespace abs_sum_moebius_kappaPow_le

variable {F : Type*} [Field F]

private theorem finite_natDegree_le [Finite F] (d : ℕ) :
    {r : F[X] | r.natDegree ≤ d}.Finite := by
  let : Finite (degreeLT F (d + 1)) :=
    Finite.of_injective _ (degreeLTEquiv F (d + 1)).injective
  refine ((degreeLT F (d + 1) : Set F[X]).toFinite).subset ?_
  intro r hr
  exact mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hr))

private theorem finite_monic_dvd [Finite F] {f : F[X]} (hf : f ≠ 0) :
    {r : F[X] | r.Monic ∧ r ∣ f}.Finite :=
  (finite_natDegree_le f.natDegree).subset fun _ hr ↦ natDegree_le_of_dvd hr.2 hf

theorem kappaPow_monic (κ : F[X] → ℕ) (r : F[X]) :
    (kappaPow κ r).Monic := by
  classical
  apply monic_multiset_prod_of_monic
  intro p hp
  obtain rfl | hr := eq_or_ne r 0
  · simp at hp
  exact ((Polynomial.mem_normalizedFactors_iff hr).mp hp).2.1.pow _

theorem kappaPow_mul (κ : F[X] → ℕ) {p r : F[X]} (hp : p ≠ 0) (hr : r ≠ 0) :
    kappaPow κ (p * r) = kappaPow κ p * kappaPow κ r := by
  classical
  simp [kappaPow, normalizedFactors_mul hp hr]

private theorem mul_natDegree_le (κ : F[X] → ℕ) (r : F[X]) :
    kappaMin κ * r.natDegree ≤ (kappaPow κ r).natDegree := by
  classical
  obtain rfl | hr := eq_or_ne r 0
  · simp
  rw [kappaPow, natDegree_multiset_prod _ ?_, Multiset.map_map,
    ← sum_natDegree_normalizedFactors r, ← Multiset.sum_map_mul_left]
  · apply Multiset.sum_map_le_sum_map
    intro p hp
    obtain ⟨hirr, hm, _⟩ := (Polynomial.mem_normalizedFactors_iff hr).mp hp
    simpa [Function.comp_def, natDegree_pow, mul_comm] using
      Nat.mul_le_mul_right p.natDegree (kappaMin_le κ hm hirr)
  · intro hz
    obtain ⟨p, hp, hp0⟩ := Multiset.mem_map.mp hz
    exact pow_ne_zero _ (ne_zero_of_mem_normalizedFactors hp) hp0

private theorem natDegree_le_div {κ : F[X] → ℕ}
    (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) {N : ℕ} {r : F[X]}
    (hr : (kappaPow κ r).natDegree ≤ N) : r.natDegree ≤ N / kappaMin κ := by
  let : Nonempty {P : F[X] // P.Monic ∧ Irreducible P} := ⟨⟨X, monic_X, irreducible_X⟩⟩
  have hk : 2 ≤ kappaMin κ := le_ciInf fun P ↦ hκ P P.2.1 P.2.2
  rw [Nat.le_div_iff_mul_le (by omega : 0 < kappaMin κ), mul_comm]
  exact (mul_natDegree_le κ r).trans hr

-- Terms divisible by p² vanish. Pair each remaining multiple of p with its quotient by p.
open Classical in
private theorem sum_moebius_cancel (s : Finset F[X]) {p : F[X]} (hp : Irreducible p)
    (hclosed : ∀ r, p * r ∈ s → r ∈ s) :
    ∑ r ∈ s, (moebius r : ℝ) =
      ∑ r ∈ s.filter (fun r ↦ ¬ p ∣ r), (if p * r ∈ s then 0 else (moebius r : ℝ)) := by
  classical
  let multiples := s.filter (p ∣ ·)
  let others := s.filter (fun r ↦ ¬ p ∣ r)
  have hfilter :
      ∑ r ∈ multiples.filter (fun r ↦ ¬ p * p ∣ r), (moebius r : ℝ) =
        ∑ r ∈ multiples, (moebius r : ℝ) := by
    apply Finset.sum_filter_of_ne
    intro r _ hμ hdiv
    exact hμ (by simp [moebius_of_not_squarefree (fun h => hp.not_isUnit (h p hdiv))])
  have hpair :
      ∑ r ∈ multiples.filter (fun r ↦ ¬ p * p ∣ r), (moebius r : ℝ) =
        ∑ r ∈ others.filter (fun r ↦ p * r ∈ s), -(moebius r : ℝ) := by
    symm
    apply Finset.sum_bij (fun r _ ↦ p * r)
    · intro r hr
      have ⟨hr', hpr⟩ := Finset.mem_filter.mp hr
      have hnd := (Finset.mem_filter.mp hr').2
      simp [multiples, hpr, hnd, mul_dvd_mul_iff_left hp.ne_zero, dvd_mul_right]
    · intro r _ t _ h
      exact mul_left_cancel₀ hp.ne_zero h
    · intro t ht
      have ⟨ht', hsquare⟩ := Finset.mem_filter.mp ht
      have ⟨hts, hpt⟩ := Finset.mem_filter.mp ht'
      obtain ⟨r, rfl⟩ := hpt
      have hnd : ¬ p ∣ r := (mul_dvd_mul_iff_left hp.ne_zero).not.mp hsquare
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hclosed r hts, hnd⟩, hts⟩,
        rfl⟩
    · intro r hr
      have hnd := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
      rw [(hp.isRelPrime_iff_not_dvd.mpr hnd).moebius_mul, hp.moebius_eq]
      simp
  rw [← Finset.sum_filter_add_sum_filter_not s (p ∣ ·) (fun r ↦ (moebius r : ℝ))]
  change (∑ r ∈ multiples, (moebius r : ℝ)) + ∑ r ∈ others, (moebius r : ℝ) = _
  rw [← hfilter, hpair, Finset.sum_neg_distrib, Finset.sum_filter]
  rw [add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by split <;> simp_all

-- The divisor sum of μ is supported at 1.
open Classical in
private theorem sum_moebius_monic_dvd [Finite F] {f : F[X]} (hf : f.Monic) :
    ∑ᶠ r ∈ {r : F[X] | r.Monic ∧ r ∣ f}, (moebius r : ℝ) = if f = 1 then 1 else 0 := by
  classical
  by_cases h : f = 1
  · subst f
    have hset : {r : F[X] | r.Monic ∧ r ∣ 1} = {1} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun hr ↦ hr.1.isUnit_iff.mp (isUnit_of_dvd_one hr.2),
        fun h ↦ h.symm ▸ ⟨monic_one, dvd_rfl⟩⟩
    simp [hset]
  · obtain ⟨p, hm, hp, hpdvd⟩ := exists_monic_irreducible_factor f (hf.isUnit_iff.not.mpr h)
    rw [ite_eq_right h, finsum_mem_eq_finite_toFinset_sum _ (finite_monic_dvd hf.ne_zero)]
    let s := (finite_monic_dvd hf.ne_zero).toFinset
    have hmem (r : F[X]) : r ∈ s ↔ r.Monic ∧ r ∣ f := Set.Finite.mem_toFinset _
    change ∑ r ∈ s, (moebius r : ℝ) = 0
    rw [sum_moebius_cancel s hp]
    · apply Finset.sum_eq_zero
      intro r hr
      have ⟨hrm, hrd⟩ := (hmem r).mp (Finset.mem_filter.mp hr).1
      have hnd := (Finset.mem_filter.mp hr).2
      have hd := (hp.isRelPrime_iff_not_dvd.mpr hnd).mul_dvd hpdvd hrd
      simp [hmem, hm.mul hrm, hd]
    · intro r hr
      have ⟨hrm, hrd⟩ := (hmem _).mp hr
      exact (hmem _).mpr ⟨hm.of_mul_monic_left hrm, (dvd_mul_left r p).trans hrd⟩

private theorem sum_moebius_monic_dvd_dvd [Finite F] {g : F[X]} (hg : g.Monic) :
    ∑ᶠ f ∈ {f : F[X] | f.Monic ∧ f ∣ g},
      ∑ᶠ r ∈ {r : F[X] | r.Monic ∧ r ∣ f}, (moebius r : ℝ) = 1 := by
  classical
  trans ∑ᶠ f ∈ {f : F[X] | f.Monic ∧ f ∣ g}, (if f = 1 then 1 else (0 : ℝ))
  · exact finsum_mem_congr rfl fun f hf ↦ sum_moebius_monic_dvd hf.1
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_monic_dvd hg.ne_zero)]
  simp [Finset.sum_ite_eq', monic_one]

-- Padding by powers of X embeds the eligible polynomials into monic polynomials of degree d.
private theorem card_le_pow [Fintype F] (d : ℕ) (s : Finset F[X])
    (hs : ∀ r ∈ s, r.Monic ∧ r.natDegree ≤ d ∧ ¬ (X : F[X]) ∣ r) :
    s.card ≤ Fintype.card F ^ d := by
  let pad (r : s) : {r : F[X] // r.Monic ∧ r.natDegree = d} :=
    ⟨(r : F[X]) * X ^ (d - (r : F[X]).natDegree), (hs r r.2).1.mul (monic_X.pow _), by
      rw [natDegree_mul_X_pow _ (hs r r.2).1.ne_zero, Nat.add_sub_of_le (hs r r.2).2.1]⟩
  have trailing (r : s) : (pad r : F[X]).natTrailingDegree = d - (r : F[X]).natDegree := by
    have hzero : (r : F[X]).natTrailingDegree = 0 :=
      natTrailingDegree_eq_zero.mpr (.inr (X_dvd_iff.not.mp (hs r r.2).2.2))
    change ((r : F[X]) * X ^ _).natTrailingDegree = _
    rw [natTrailingDegree_mul_X_pow (hs r r.2).1.ne_zero, hzero, zero_add]
  have hpad : Function.Injective pad := by
    intro r t h
    have heq := congrArg Subtype.val h
    have he := (trailing r).symm.trans ((congrArg natTrailingDegree heq).trans (trailing t))
    change (r : F[X]) * X ^ (d - (r : F[X]).natDegree) =
      (t : F[X]) * X ^ (d - (t : F[X]).natDegree) at heq
    rw [he] at heq
    exact Subtype.ext (mul_right_cancel₀ (pow_ne_zero _ X_ne_zero) heq)
  let coeffs : {r : F[X] // r.Monic ∧ r.natDegree = d} ≃ (Fin d → F) :=
    (monicEquivDegreeLT d).trans (degreeLTEquiv F d).toEquiv
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin]
    using Nat.card_le_card_of_injective _ (coeffs.injective.comp hpad)

end abs_sum_moebius_kappaPow_le

open abs_sum_moebius_kappaPow_le in
/-- **Bound on the Möbius sum over κ-th powers.** Let $F$ be a finite field with $q$ elements and
let $\kappa$ assign a natural number to each polynomial in $F[T]$, with $\kappa(P) \ge 2$ for
every monic irreducible $P$. Let $\kappa_{\min}$ be the minimum of $\kappa(P)$ over the monic
irreducible $P$, and for monic $r = \prod_P P^{\nu_P}$ write
$r^\kappa = \prod_P P^{\nu_P \kappa(P)}$. Then for every natural number $N$,
$$
\Bigl|\sum_{r} \mu(r) \sum_{f \mid r^\kappa} \sum_{\ell \mid f} \mu(\ell)\Bigr| \le
q^{N/\kappa_{\min}},
$$
where $r$ runs over the monic polynomials with $\deg r^\kappa \le N$, $f$ and $\ell$ run over monic
divisors, $\mu$ is the Möbius function, and the exponent $N/\kappa_{\min}$ is a real number.

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Lemma 8, eq. (6)
(`integers-2026-A80-lem-8`). -/
public theorem abs_sum_moebius_kappaPow_le {F : Type*} [Field F] [Fintype F]
    (κ : F[X] → ℕ) (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) {N : ℕ} :
    |∑ᶠ r ∈ {r : F[X] | r.Monic ∧ (kappaPow κ r).natDegree ≤ N},
        (moebius r : ℝ) * ∑ᶠ f ∈ {f : F[X] | f.Monic ∧ f ∣ kappaPow κ r},
          ∑ᶠ ℓ ∈ {ℓ : F[X] | ℓ.Monic ∧ ℓ ∣ f}, (moebius ℓ : ℝ)| ≤
      (Fintype.card F : ℝ) ^ ((N : ℝ) / kappaMin κ) := by
  classical
  let d := N / kappaMin κ
  let S := {r : F[X] | r.Monic ∧ (kappaPow κ r).natDegree ≤ N}
  have hdegree {r : F[X]} (hr : r ∈ S) : r.natDegree ≤ d := natDegree_le_div hκ hr.2
  have hS : S.Finite := (finite_natDegree_le d).subset fun _ hr ↦ hdegree hr
  let s := hS.toFinset
  have hmem (r : F[X]) : r ∈ s ↔ r ∈ S := Set.Finite.mem_toFinset _
  have hreduce :
      ∀ r ∈ S, (moebius r : ℝ) * (∑ᶠ f ∈ {f : F[X] | f.Monic ∧ f ∣ kappaPow κ r},
        ∑ᶠ ℓ ∈ {ℓ : F[X] | ℓ.Monic ∧ ℓ ∣ f}, (moebius ℓ : ℝ)) = (moebius r : ℝ) := by
    intro r _
    rw [sum_moebius_monic_dvd_dvd (kappaPow_monic κ r), mul_one]
  rw [finsum_mem_congr (t := S) rfl hreduce, finsum_mem_eq_finite_toFinset_sum _ hS]
  change |∑ r ∈ s, (moebius r : ℝ)| ≤ _
  have hclosed (r : F[X]) (hr : X * r ∈ s) : r ∈ s := by
    have ⟨hm, hd⟩ := (hmem _).mp hr
    have hrm := monic_X.of_mul_monic_left hm
    apply (hmem r).mpr
    refine ⟨hrm, le_trans ?_ hd⟩
    rw [kappaPow_mul κ X_ne_zero hrm.ne_zero]
    exact natDegree_le_of_dvd (dvd_mul_left _ _) ((kappaPow_monic κ X).mul
      (kappaPow_monic κ r)).ne_zero
  rw [sum_moebius_cancel s irreducible_X hclosed]
  have hcard := card_le_pow d (s.filter (fun r ↦ ¬ (X : F[X]) ∣ r)) fun r hr ↦ by
    obtain ⟨hr, hnd⟩ := Finset.mem_filter.mp hr
    exact ⟨((hmem r).mp hr).1, hdegree ((hmem r).mp hr), hnd⟩
  calc
    _ ≤ ∑ r ∈ s.filter (fun r ↦ ¬ (X : F[X]) ∣ r), (1 : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
      split
      · simp
      · by_cases h : Squarefree r
        · simp [h.moebius_eq, abs_pow]
        · simp [moebius_of_not_squarefree h]
    _ ≤ (Fintype.card F : ℝ) ^ d := by simpa using (show
      (((s.filter (fun r ↦ ¬ (X : F[X]) ∣ r)).card : ℕ) : ℝ) ≤ (Fintype.card F : ℝ) ^ d
        by exact_mod_cast hcard)
    _ ≤ (Fintype.card F : ℝ) ^ ((N : ℝ) / kappaMin κ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast
        (Fintype.one_lt_card (α := F)).le) Nat.cast_div_le

namespace sum_divisors_kappaPow_isBigO

open abs_sum_moebius_kappaPow_le

variable {F : Type*} [Field F]

-- A monic divisor is determined by the multiplicities of the primes dividing g.
open Classical in
private theorem card_monic_dvd_le_prod {g : F[X]} (hg : g ≠ 0) :
    Nat.card {f : F[X] // f.Monic ∧ f ∣ g} ≤
      ∏ p ∈ (normalizedFactors g).toFinset, ((normalizedFactors g).count p + 1) := by
  let s := normalizedFactors g
  have hsub (f : {f : F[X] // f.Monic ∧ f ∣ g}) : normalizedFactors f.val ≤ s :=
    (dvd_iff_normalizedFactors_le_normalizedFactors f.2.1.ne_zero hg).mp f.2.2
  let encode (f : {f : F[X] // f.Monic ∧ f ∣ g}) (p : s.toFinset) : Fin (s.count p.val + 1) :=
    ⟨(normalizedFactors f.val).count p.val, Nat.lt_succ_of_le
      (Multiset.count_le_of_le _ (hsub f))⟩
  have hinj : Function.Injective encode := by
    intro f f' he
    have heq : normalizedFactors f.val = normalizedFactors f'.val := by
      apply Multiset.ext.mpr
      intro p
      by_cases hp : p ∈ s
      · exact congrArg Fin.val (congrFun he ⟨p, Multiset.mem_toFinset.mpr hp⟩)
      · rw [Multiset.count_eq_zero_of_notMem (mt (Multiset.mem_of_le (hsub f)) hp),
          Multiset.count_eq_zero_of_notMem (mt (Multiset.mem_of_le (hsub f')) hp)]
    apply Subtype.ext
    simpa only [prod_normalizedFactors_eq f.2.1.ne_zero, f.2.1.normalize_eq_self,
      prod_normalizedFactors_eq f'.2.1.ne_zero, f'.2.1.normalize_eq_self] using
      congrArg Multiset.prod heq
  refine (Nat.card_le_card_of_injective encode hinj).trans_eq ?_
  rw [Nat.card_pi]
  simp only [Nat.card_fin]
  exact Finset.prod_coe_sort s.toFinset (fun p ↦ s.count p + 1)

-- For large degrees d, b^d ≥ 2 absorbs all n+1 choices. For small degrees
-- Bernoulli's inequality gives a constant independent of the multiplicity n.
private theorem multiplicity_bound {b : ℝ} (hb : 1 < b) {D : ℕ} (hD : 2 < b ^ D)
    {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (n : ℝ) + 1 ≤ (if d ≤ D then 1 + (b - 1)⁻¹ else 1) * b ^ (n * d) := by
  have hb0 := zero_lt_one.trans hb
  split
  · have h : (n : ℝ) * (b - 1) ≤ b ^ n := by
      have hpow := one_add_mul_le_pow (by linarith : -2 ≤ b - 1) n
      rw [add_sub_cancel] at hpow
      linarith
    calc
      _ ≤ b ^ n / (b - 1) + b ^ n :=
        add_le_add ((le_div_iff₀ (by linarith : 0 < b - 1)).mpr h) (one_le_pow₀ hb.le)
      _ = (1 + (b - 1)⁻¹) * b ^ n := by rw [div_eq_mul_inv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hb.le (Nat.le_mul_of_pos_right n hd)) (by positivity)
  · rename_i h
    rw [one_mul, mul_comm n, pow_mul]
    exact (show (n : ℝ) + 1 ≤ 2 ^ n by exact_mod_cast Nat.lt_two_pow_self (n := n)).trans
      (pow_le_pow_left₀ (by norm_num) (hD.le.trans (pow_le_pow_right₀ hb.le (by omega))) n)

private theorem divisor_bound (F : Type*) [Field F] [Finite F] {b : ℝ} (hb : 1 < b) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ g : F[X], g ≠ 0 →
      (Nat.card {f : F[X] // f.Monic ∧ f ∣ g} : ℝ) ≤ A * b ^ g.natDegree := by
  classical
  obtain ⟨D, hD⟩ := pow_unbounded_of_one_lt 2 hb
  let small := (finite_natDegree_le (F := F) D).toFinset
  let c := 1 + (b - 1)⁻¹
  have hc : 1 ≤ c := le_add_of_nonneg_right (inv_nonneg.mpr (sub_nonneg.mpr hb.le))
  have hb0 := zero_lt_one.trans hb
  refine ⟨c ^ small.card, (one_le_pow₀ hc).trans' zero_le_one, ?_⟩
  intro g hg
  let s := normalizedFactors g
  have hdeg : (∑ p ∈ s.toFinset, s.count p * p.natDegree) = g.natDegree := by
    simpa only [Finset.sum_multiset_map_count, smul_eq_mul, Nat.cast_id] using
      sum_natDegree_normalizedFactors g
  have hsmall : (s.toFinset.filter fun p ↦ p.natDegree ≤ D) ⊆ small := by
    intro p hp
    exact (Set.Finite.mem_toFinset _).mpr (Finset.mem_filter.mp hp).2
  calc
    _ ≤ ∏ p ∈ s.toFinset, ((s.count p : ℝ) + 1) := by
      exact_mod_cast card_monic_dvd_le_prod hg
    _ ≤ ∏ p ∈ s.toFinset, (if p.natDegree ≤ D then c else 1) *
          b ^ (s.count p * p.natDegree) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
      have hp' := (Polynomial.mem_normalizedFactors_iff hg).mp (Multiset.mem_toFinset.mp hp)
      exact multiplicity_bound hb hD hp'.1.natDegree_pos _
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg,
        ← Finset.prod_filter, Finset.prod_const]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (Finset.card_le_card hsmall))
        (by positivity)

private theorem cast_finsum_le {α : Type*} {s : Set α} (hs : s.Finite) {w : α → ℕ}
    {B : ℝ} (hw : ∀ x ∈ s, (w x : ℝ) ≤ B) :
    ((∑ᶠ x ∈ s, w x : ℕ) : ℝ) ≤ Nat.card s * B := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, Nat.cast_sum, Nat.card_eq_card_finite_toFinset hs,
    ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun x hx ↦ hw x (hs.mem_toFinset.mp hx)

-- The coefficients through degree d determine any polynomial of degree at most d.
private theorem card_le_pow_succ [Fintype F] {s : Set F[X]} {d : ℕ}
    (hs : ∀ r ∈ s, r.natDegree ≤ d) : Nat.card s ≤ Fintype.card F ^ (d + 1) := by
  let incl : s → degreeLT F (d + 1) := fun r ↦ ⟨r.val, mem_degreeLT.mpr
    (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le (hs r r.2)))⟩
  have hinj : Function.Injective incl := fun _ _ h ↦
    Subtype.ext (congrArg (fun p : degreeLT F (d + 1) ↦ p.val) h)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using
    Nat.card_le_card_of_injective _
      ((degreeLTEquiv F (d + 1)).injective.comp hinj)

end sum_divisors_kappaPow_isBigO

open Filter Asymptotics abs_sum_moebius_kappaPow_le sum_divisors_kappaPow_isBigO

/-- **Divisor-count bound over $\kappa$-th powers of monic polynomials.** Let $F$ be a finite
field with $q$ elements and let $\kappa$ assign a natural number to each polynomial in $F[T]$,
with $\kappa(P) \ge 2$ for every monic irreducible $P$. For monic $r = \prod_P P^{\nu_P}$ write
$r^\kappa = \prod_P P^{\nu_P \kappa(P)}$, and let $\kappa_{\min}$ be the minimum of $\kappa(P)$
over the monic irreducible $P$. Then for every $\varepsilon > 0$, as $N \to \infty$,

$$\sum_{r \text{ monic},\ \deg r^\kappa \le N} \ \sum_{f \mid r^\kappa} \ \sum_{\ell \mid f} 1 =
O\left(q^{(1/\kappa_{\min} + \varepsilon) N}\right),$$

where $f$ runs over the monic divisors of $r^\kappa$ and $\ell$ over the monic divisors of $f$.

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Lemma 8, eq. (7)
(`integers-2026-A80-lem-8`). -/
public theorem sum_divisors_kappaPow_isBigO {F : Type*} [Field F] [Fintype F]
    (κ : F[X] → ℕ) (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ => ((∑ᶠ r ∈ {r : F[X] | r.Monic ∧ (kappaPow κ r).natDegree ≤ N},
        ∑ᶠ f ∈ {f : F[X] | f.Monic ∧ f ∣ kappaPow κ r},
          Nat.card {ℓ : F[X] // ℓ.Monic ∧ ℓ ∣ f} : ℕ) : ℝ)) =O[atTop]
      fun N : ℕ => (Fintype.card F : ℝ) ^ ((1 / (kappaMin κ : ℝ) + ε) * N) := by
  classical
  let q : ℝ := Fintype.card F
  have hq : 1 < q := by
    dsimp [q]
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 := zero_lt_one.trans hq
  let b := q ^ (ε / 2)
  have hb : 1 < b := Real.one_lt_rpow hq (by positivity)
  have hb0 := zero_lt_one.trans hb
  obtain ⟨A, hA, hdiv⟩ := divisor_bound F hb
  refine isBigO_of_le' (c := q * A ^ 2) atTop fun N ↦ ?_
  let S := {r : F[X] | r.Monic ∧ (kappaPow κ r).natDegree ≤ N}
  have hd : ∀ r ∈ S, r.natDegree ≤ N / kappaMin κ :=
    fun _ hr ↦ natDegree_le_div hκ hr.2
  have hS : S.Finite := (finite_natDegree_le _).subset hd
  have hcard : (Nat.card S : ℝ) ≤ q ^ ((N : ℝ) / kappaMin κ) * q := by
    calc
      _ ≤ q ^ (N / kappaMin κ + 1) := by
        dsimp [q]
        exact_mod_cast card_le_pow_succ hd
      _ ≤ _ := by
        rw [pow_succ, ← Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hq.le Nat.cast_div_le) hq0.le
  have hbound (g : F[X]) (hg : g ≠ 0) (hgN : g.natDegree ≤ N) :
      (Nat.card {f : F[X] // f.Monic ∧ f ∣ g} : ℝ) ≤ A * b ^ N :=
    (hdiv g hg).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.le hgN) hA)
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg
    (Real.rpow_nonneg (show 0 ≤ (Fintype.card F : ℝ) from hq0.le) _)]
  calc
    _ ≤ (Nat.card S : ℝ) * ((A * b ^ N) * (A * b ^ N)) := by
      refine cast_finsum_le hS fun r hr ↦ ?_
      have hg := (kappaPow_monic κ r).ne_zero
      refine (cast_finsum_le (finite_monic_dvd hg) (B := A * b ^ N) fun f hf ↦
        hbound f hf.1.ne_zero ((natDegree_le_of_dvd hf.2 hg).trans hr.2)).trans ?_
      exact mul_le_mul_of_nonneg_right (hbound _ hg hr.2) (by positivity)
    _ ≤ (q ^ ((N : ℝ) / kappaMin κ) * q) * ((A * b ^ N) * (A * b ^ N)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = q * A ^ 2 * q ^ ((1 / (kappaMin κ : ℝ) + ε) * N) := by
      rw [show (1 / (kappaMin κ : ℝ) + ε) * N =
        N / (kappaMin κ : ℝ) + (ε / 2 * N + ε / 2 * N) by ring,
        Real.rpow_add hq0, Real.rpow_add hq0, Real.rpow_mul_natCast hq0.le]
      dsimp [b]
      ring

end

end MetaMathlibExt
