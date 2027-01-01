/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Reverse
public import MathlibExt.NumberTheory.FunctionField.BFreeConvolution
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import MathlibExt.NumberTheory.FunctionField.MonicCount

/-!
# Counting B-free polynomials over a finite field

This file defines the polynomial norm, divisor count, and B-free divisor sum, and proves the
asymptotic count for exponents at least two on monic irreducibles using finite inclusion-exclusion
and a summable expansion of the Euler product. The same sieve counts B-free polynomials in
short intervals by bounding the discrepancy for each monic divisor separately.
The short-interval theorem retains the symmetry and lower-width hypotheses of the statement,
but the sieve works for every width below the degree and needs no symmetry.

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Theorem 1, first formula.
-/

open Polynomial UniqueFactorizationMonoid Filter Asymptotics

namespace MetaMathlibExt

@[expose] public section

/-- **Norm of a polynomial over a finite field.** Let $F$ be a finite field with $q$ elements. The
norm of a nonzero $f \in F[T]$ is the real number $|f| = q^{\deg f}$, and $|0| = 0$.

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Section 1, definition of the
norm. -/
public noncomputable def fqNorm {F : Type*} [Field F] [Fintype F] (f : F[X]) : ℝ :=
  open scoped Classical in
  if f = 0 then 0 else (Fintype.card F : ℝ) ^ f.natDegree

/-- **The $h$-fold divisor function.** Let $F$ be a field and $h$ a natural number. For
$f \in F[T]$, $d_h(f)$ is the number of $h$-tuples $(g_1, \dots, g_h)$ of monic polynomials in
$F[T]$ with $g_1 \cdots g_h = f$.

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Section 1, definition of
`d_h`. -/
public noncomputable def monicDivisorCount {F : Type*} [Field F] (h : ℕ) (f : F[X]) : ℕ :=
  Nat.card {v : Fin h → F[X] // (∀ i, (v i).Monic) ∧ ∏ i, v i = f}


/-- **The $B_\kappa$-free divisor sum.** Let $F$ be a field, let $\kappa$ assign a natural number
to each polynomial in $F[T]$, and let $h$ and $N$ be natural numbers. Then
$\tilde D_{B_\kappa,h}(N)$ is the sum of $d_h(f)$ over the monic $B_\kappa$-free polynomials
$f \in F[T]$ of degree at most $N$, where $d_h(f)$ is the number of $h$-tuples of monic
polynomials with product $f$, and $f$ is $B_\kappa$-free when $P^{\kappa(P)}$ does not divide $f$
for any monic irreducible $P$.

The sum is meant for finite $F$; if it has infinitely many nonzero terms, its value is $0$.

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Section 1, definition of
`D̃_{B_κ,h}(N)`. -/
public noncomputable def bFreeDivisorSum {F : Type*} [Field F] (κ : F[X] → ℕ) (h N : ℕ) : ℕ :=
  ∑ᶠ f ∈ {f : F[X] | f.Monic ∧ f.natDegree ≤ N ∧ IsBFree κ f}, monicDivisorCount h f

/-- **The divisor function $d_1$ on monic polynomials.** Let $F$ be a field. For every monic
$f \in F[T]$, $d_1(f) = 1$, where $d_h(f)$ is the number of $h$-tuples of monic polynomials in
$F[T]$ whose product is $f$.

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Section 1, definition of
`d_h`. -/
public theorem monicDivisorCount_one_left {F : Type*} [Field F] {f : F[X]} (hf : f.Monic) :
    monicDivisorCount 1 f = 1 := by
  rw [monicDivisorCount, Nat.card_eq_one_iff_exists]
  refine ⟨⟨fun _ => f, fun _ => hf, by simp⟩, ?_⟩
  rintro ⟨v, hv, hprod⟩
  apply Subtype.ext
  funext i
  obtain rfl := Subsingleton.elim i 0
  simpa using hprod

/-- Over a finite field, the set of monic polynomials of degree at most `N` is finite. -/
public theorem finite_monics {F : Type*} [Field F] [Finite F] (N : ℕ) :
    {f : F[X] | f.Monic ∧ f.natDegree ≤ N}.Finite := by
  let : Finite (degreeLT F (N + 1)) :=
    Finite.of_injective _ (degreeLTEquiv F (N + 1)).injective
  refine ((degreeLT F (N + 1) : Set F[X]).toFinite).subset ?_
  intro f hf
  exact mem_degreeLT.mpr
    (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hf.2))

private theorem bFreeDivisorSum_eq_card {F : Type*} [Field F] [Finite F]
    (κ : F[X] → ℕ) (N : ℕ) :
    bFreeDivisorSum κ 1 N =
      Nat.card {f : F[X] // (f.Monic ∧ f.natDegree ≤ N) ∧ IsBFree κ f} := by
  simp only [and_assoc]
  classical
  have hS : {f : F[X] | f.Monic ∧ f.natDegree ≤ N ∧ IsBFree κ f}.Finite :=
    (finite_monics N).subset fun _ hf => ⟨hf.1, hf.2.1⟩
  rw [bFreeDivisorSum, finsum_mem_eq_finite_toFinset_sum _ hS]
  change _ = Nat.card {f : F[X] | f.Monic ∧ f.natDegree ≤ N ∧ IsBFree κ f}
  rw [Nat.card_eq_card_finite_toFinset hS]
  simpa using Finset.sum_congr rfl (fun f hf =>
    monicDivisorCount_one_left ((hS.mem_toFinset.mp hf).1))

/-- Let $F$ be a field and $\kappa : F[T] \to \mathbb{N}$. If $\kappa(P) \ge 2$ for every
monic irreducible $P$, then the minimum of $\kappa(P)$ over these $P$ is at least $2$. -/
public theorem kappaMin_ge_two {F : Type*} [Field F] (κ : F[X] → ℕ)
    (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) :
    2 ≤ kappaMin κ := by
  let : Nonempty {P : F[X] // P.Monic ∧ Irreducible P} :=
    ⟨⟨X, monic_X, irreducible_X⟩⟩
  exact le_ciInf fun P => hκ P P.property.1 P.property.2

/-- Over a finite field of size `q`, the weights `q ^ (-s * deg f)` are summable over all
monic polynomials `f` for real `s > 1`. -/
public theorem summable_monic_weight {F : Type*} [Field F] [Fintype F]
    {s : ℝ} (hs : 1 < s) :
    Summable fun f : {f : F[X] // f.Monic} =>
      (Fintype.card F : ℝ) ^ (-s * (f.val.natDegree : ℝ)) := by
  classical
  let q : ℝ := Fintype.card F
  have hq : 1 < q := by
    change 1 < (Fintype.card F : ℝ)
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  let e : {f : F[X] // f.Monic} ≃ Σ n : ℕ, {f : F[X] // f.Monic ∧ f.natDegree = n} :=
    { toFun := fun f => ⟨f.val.natDegree, f.val, f.property, rfl⟩
      invFun := fun f => ⟨f.2.val, f.2.property.1⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨n, f, hm, hd⟩
        subst n
        rfl }
  let coeffs (n : ℕ) : {f : F[X] // f.Monic ∧ f.natDegree = n} ≃ (Fin n → F) :=
    (monicEquivDegreeLT n).trans (degreeLTEquiv F n).toEquiv
  let E := e.trans (Equiv.sigmaCongrRight coeffs)
  have hgeom : Summable fun n : ℕ => (q ^ (1 - s)) ^ n :=
    summable_geometric_of_lt_one (Real.rpow_nonneg hq0.le _)
      (Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith))
  have hsum : Summable fun a : Σ n : ℕ, Fin n → F => q ^ (-s * (a.1 : ℝ)) := by
    apply (summable_sigma_of_nonneg (fun _ => Real.rpow_nonneg hq0.le _)).mpr
    refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    convert hgeom using 1
    funext n
    rw [tsum_fintype]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_add hq0, ← Real.rpow_mul_natCast hq0.le]
    congr 1
    ring
  apply (E.symm.summable_iff).mp
  convert hsum using 1
  funext a
  change q ^ (-s * ((E.symm a).val.natDegree : ℝ)) = q ^ (-s * (a.1 : ℝ))
  congr 2
  exact_mod_cast (coeffs a.1).symm a.2 |>.property.2

/-- For a monic irreducible polynomial $P$ over a field of order $q$, the weight at real
parameter $s$ is $q^{-s\kappa(P)\deg P}$. -/
public noncomputable def primeWeight {F : Type*} [Field F] [Fintype F]
    (κ : F[X] → ℕ) (s : ℝ) (P : {P : F[X] // P.Monic ∧ Irreducible P}) : ℝ :=
  (Fintype.card F : ℝ) ^ (-s * (κ P * P.val.natDegree : ℕ))

/-- Let $F$ be a finite field with $q$ elements, let $\kappa : F[T] \to \mathbb{N}$, and let
$\kappa_{\min}$ be its minimum on the monic irreducibles. For real $s > 0$ such that
$s\kappa_{\min} > 1$, the weights $q^{-s\kappa(P)\deg P}$ over all monic irreducibles $P$
are summable. -/
public theorem summable_primeWeight {F : Type*} [Field F] [Fintype F]
    (κ : F[X] → ℕ) {s : ℝ} (hs : 0 < s) (hsk : 1 < s * (kappaMin κ : ℝ)) :
    Summable (primeWeight κ s) := by
  have hq : 1 ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card (α := F)).le
  have hsum := (summable_monic_weight (F := F) hsk).comp_injective
    (i := fun P : {P : F[X] // P.Monic ∧ Irreducible P} =>
      (⟨P.val, P.property.1⟩ : {f : F[X] // f.Monic}))
    (fun _ _ h => Subtype.ext (congrArg
      (Subtype.val : {f : F[X] // f.Monic} → F[X]) h))
  apply hsum.of_nonneg_of_le (fun _ => Real.rpow_nonneg (by positivity) _)
  intro P
  apply Real.rpow_le_rpow_of_exponent_le hq
  have hk : (kappaMin κ : ℝ) ≤ κ P := by
    exact_mod_cast kappaMin_le κ P.property.1 P.property.2
  change -s * (κ P * P.val.natDegree : ℕ) ≤
    -(s * (kappaMin κ : ℝ)) * (P.val.natDegree : ℝ)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) P.val.natDegree)]

private theorem summable_subsetWeight {F : Type*} [Field F] [Fintype F]
    (κ : F[X] → ℕ) {s : ℝ} (hs : 0 < s) (hsk : 1 < s * (kappaMin κ : ℝ)) :
    Summable fun t : Finset {P : F[X] // P.Monic ∧ Irreducible P} =>
      ∏ P ∈ t, primeWeight κ s P :=
  summable_finsetProd_of_summable_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)
    (summable_primeWeight κ hs hsk)

private theorem eulerProduct_eq_tsum {F : Type*} [Field F] [Fintype F]
    (κ : F[X] → ℕ) (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) :
    ∏' P : {P : F[X] // P.Monic ∧ Irreducible P},
        (1 - 1 / fqNorm (P : F[X]) ^ κ P) =
      ∑' t : Finset {P : F[X] // P.Monic ∧ Irreducible P},
        ∏ P ∈ t, -primeWeight κ 1 P := by
  have hk : 1 < (1 : ℝ) * (kappaMin κ : ℝ) := by
    have h := kappaMin_ge_two κ hκ
    exact_mod_cast (show 1 < 1 * kappaMin κ by omega)
  have hsum := summable_primeWeight κ (s := 1) zero_lt_one hk
  have hnorm : Summable fun P => ‖-primeWeight κ 1 P‖ := by
    convert hsum using 1
    funext P
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg]
    exact Real.rpow_nonneg (by positivity) _
  have heq (P : {P : F[X] // P.Monic ∧ Irreducible P}) :
      1 - 1 / fqNorm P.val ^ κ P = 1 + -primeWeight κ 1 P := by
    have hq : 0 < (Fintype.card F : ℝ) := by positivity
    simp only [fqNorm, ite_eq_right P.property.1.ne_zero, primeWeight, neg_mul, one_mul,
      Real.rpow_neg hq.le, Real.rpow_natCast, one_div, sub_eq_add_neg]
    rw [mul_comm (κ P) P.val.natDegree, pow_mul]
  simp_rw [heq]
  exact tprod_one_add (summable_finsetProd_of_summable_norm hnorm)

private noncomputable def subsetDegree {F : Type*} [Field F] (κ : F[X] → ℕ)
    (t : Finset {P : F[X] // P.Monic ∧ Irreducible P}) : ℕ :=
  ∑ P ∈ t, κ P * P.val.natDegree

private noncomputable def subsetProduct {F : Type*} [Field F] (κ : F[X] → ℕ)
    (t : Finset {P : F[X] // P.Monic ∧ Irreducible P}) : F[X] :=
  ∏ P ∈ t, P.val ^ κ P

private theorem subsetProduct_monic {F : Type*} [Field F] (κ : F[X] → ℕ)
    (t : Finset {P : F[X] // P.Monic ∧ Irreducible P}) :
    (subsetProduct κ t).Monic :=
  monic_prod_of_monic t _ fun P _ => P.property.1.pow _

private theorem subsetProduct_degree {F : Type*} [Field F] (κ : F[X] → ℕ)
    (t : Finset {P : F[X] // P.Monic ∧ Irreducible P}) :
    (subsetProduct κ t).natDegree = subsetDegree κ t := by
  rw [subsetProduct, natDegree_prod t _ (fun P _ => pow_ne_zero _ P.property.1.ne_zero)]
  simp only [subsetDegree, natDegree_pow]

private theorem subsetWeight_eq_rpow {F : Type*} [Field F] [Fintype F]
    (κ : F[X] → ℕ) (s : ℝ) (t : Finset {P : F[X] // P.Monic ∧ Irreducible P}) :
    ∏ P ∈ t, primeWeight κ s P =
      (Fintype.card F : ℝ) ^ (-s * (subsetDegree κ t : ℝ)) := by
  simp only [primeWeight, subsetDegree, Nat.cast_sum, Finset.mul_sum]
  rw [← Real.rpow_sum_of_pos (by positivity)]

private theorem subsetProduct_dvd_iff {F : Type*} [Field F] (κ : F[X] → ℕ)
    (t : Finset {P : F[X] // P.Monic ∧ Irreducible P}) (f : F[X]) :
    subsetProduct κ t ∣ f ↔ ∀ P ∈ t, P.val ^ κ P ∣ f := by
  constructor
  · intro h P hP
    have hp : P.val ^ κ P ∣ ∏ Q ∈ t, Q.val ^ κ Q := Finset.dvd_prod_of_mem _ hP
    exact hp.trans h
  · apply Finset.prod_dvd_of_isRelPrime
    intro P _ Q _ hPQ
    apply IsRelPrime.pow
    apply P.property.2.isRelPrime_iff_not_dvd.mpr
    intro hd
    exact hPQ (Subtype.ext (eq_of_monic_of_associated P.property.1 Q.property.1
      (P.property.2.associated_of_dvd Q.property.2 hd)))

private theorem monic_multiple_count {F : Type*} [Field F] [Fintype F]
    {a : F[X]} (ha : a.Monic) (N : ℕ) :
    (Nat.card {f : F[X] // f.Monic ∧ f.natDegree ≤ N ∧ a ∣ f} : ℝ) =
      if a.natDegree ≤ N then
        ((Fintype.card F : ℝ) ^ (N - a.natDegree + 1) - 1) / (Fintype.card F - 1)
      else 0 := by
  classical
  by_cases hd : a.natDegree ≤ N
  · rw [ite_eq_left hd]
    let e : {f : F[X] // f.Monic ∧ f.natDegree ≤ N - a.natDegree} ≃
        {f : F[X] // f.Monic ∧ f.natDegree ≤ N ∧ a ∣ f} :=
      { toFun := fun f => ⟨a * f.val, ha.mul f.property.1, by
          rw [natDegree_mul ha.ne_zero f.property.1.ne_zero]
          omega, dvd_mul_right _ _⟩
        invFun := fun f => ⟨f.val /ₘ a, by
          obtain ⟨g, hg⟩ := f.property.2.2
          have hm : (f.val /ₘ a).Monic := by
            rw [hg, mul_divByMonic_cancel_left _ ha]
            exact ha.of_mul_monic_left (hg ▸ f.property.1)
          refine ⟨hm, ?_⟩
          have heq : a * (f.val /ₘ a) = f.val := by
            rw [hg, mul_divByMonic_cancel_left _ ha]
          have hdeg := natDegree_mul ha.ne_zero hm.ne_zero
          rw [heq] at hdeg
          have hbound := f.property.2.1
          omega⟩
        left_inv := fun _ => Subtype.ext (mul_divByMonic_cancel_left _ ha)
        right_inv := by
          intro f
          apply Subtype.ext
          obtain ⟨g, hg⟩ := f.property.2.2
          dsimp
          rw [hg, mul_divByMonic_cancel_left _ ha] }
    rw [← Nat.card_congr e]
    exact_mod_cast monic_count_natDegree_le (F := F) (N - a.natDegree)
  · rw [ite_eq_right hd]
    have : IsEmpty {f : F[X] // f.Monic ∧ f.natDegree ≤ N ∧ a ∣ f} :=
      ⟨fun f => hd ((natDegree_le_of_dvd f.property.2.2 f.property.1.ne_zero).trans
        f.property.2.1)⟩
    simp

private noncomputable def primesUpTo {F : Type*} [Field F] [Finite F] (N : ℕ) :
    Finset {P : F[X] // P.Monic ∧ Irreducible P} := by
  classical
  exact (finite_monics (F := F) N).toFinset.subtype (fun P => P.Monic ∧ Irreducible P)

private theorem mem_primesUpTo {F : Type*} [Field F] [Finite F] (N : ℕ)
    (P : {P : F[X] // P.Monic ∧ Irreducible P}) :
    P ∈ primesUpTo N ↔ P.val.natDegree ≤ N := by
  classical
  simp only [primesUpTo, Finset.mem_subtype, Set.Finite.mem_toFinset,
    Set.mem_ofPred_eq, P.property.1, true_and]

private theorem subset_primesUpTo_of_degree_le {F : Type*} [Field F] [Finite F]
    (κ : F[X] → ℕ) (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) (N : ℕ)
    (t : Finset {P : F[X] // P.Monic ∧ Irreducible P}) (hd : subsetDegree κ t ≤ N) :
    t ⊆ primesUpTo N := by
  intro P hP
  rw [mem_primesUpTo]
  have hmul : P.val.natDegree ≤ κ P * P.val.natDegree := by
    nlinarith [hκ P P.property.1 P.property.2]
  have hsum : κ P * P.val.natDegree ≤ subsetDegree κ t :=
    Finset.single_le_sum (f := fun Q : {P : F[X] // P.Monic ∧ Irreducible P} =>
      κ Q * Q.val.natDegree)
      (fun _ _ => Nat.zero_le _) hP
  exact (hmul.trans hsum).trans hd

private theorem bFree_iff_primesUpTo {F : Type*} [Field F] [Finite F]
    (κ : F[X] → ℕ) (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P)
    (N : ℕ) {f : F[X]} (hf : f.Monic) (hd : f.natDegree ≤ N) :
    IsBFree κ f ↔ ∀ P ∈ primesUpTo N, ¬ P.val ^ κ P ∣ f := by
  constructor
  · exact fun h P _ => h P P.property.1 P.property.2
  · intro h P hm hp hpf
    have hP : P ∈ {P : F[X] | P.Monic ∧ P.natDegree ≤ N} :=
      ⟨hm, (natDegree_le_of_dvd ((dvd_pow_self P (by
        have hk := hκ P hm hp
        omega)).trans hpf) hf.ne_zero).trans hd⟩
    exact h ⟨P, hm, hp⟩ ((mem_primesUpTo N _).mpr hP.2) hpf

private theorem bFree_card_eq_sieve {F : Type*} [Field F] [Finite F]
    (κ : F[X] → ℕ) (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) (N : ℕ)
    (U : F[X] → Prop) (hU : ∀ f, U f → f.Monic ∧ f.natDegree ≤ N) :
    (Nat.card {f : F[X] // U f ∧ IsBFree κ f} : ℝ) =
      ∑ t ∈ (primesUpTo N).powerset, (-1 : ℝ) ^ t.card *
        (Nat.card {f : F[X] // U f ∧ subsetProduct κ t ∣ f} : ℝ) := by
  classical
  let M := {f : F[X] // U f}
  have hfinite : {f | U f}.Finite := (finite_monics N).subset fun f hf => hU f hf
  let : Fintype M := hfinite.fintype
  let S (P : {P : F[X] // P.Monic ∧ Irreducible P}) : Finset M :=
    Finset.univ.filter (fun f => P.val ^ κ P ∣ f.val)
  have hleft :
      (∑ f ∈ (primesUpTo N).inf (fun P => (S P)ᶜ), (1 : ℝ)) =
        (Nat.card {f : F[X] // U f ∧ IsBFree κ f} : ℝ) := by
    let e : {f : M // f ∈ (primesUpTo N).inf (fun P => (S P)ᶜ)} ≃
        {f : F[X] // U f ∧ IsBFree κ f} :=
      { toFun := fun f => ⟨f.val.val, f.val.property,
          (bFree_iff_primesUpTo κ hκ N (hU _ f.val.property).1 (hU _ f.val.property).2).mpr (by
            simpa only [Finset.mem_inf, Finset.mem_compl, S, Finset.mem_filter,
              Finset.mem_univ, true_and] using f.property)⟩
        invFun := fun f => ⟨⟨f.val, f.property.1⟩, by
          simpa only [Finset.mem_inf, Finset.mem_compl, S, Finset.mem_filter,
            Finset.mem_univ, true_and] using
            (bFree_iff_primesUpTo κ hκ N (hU _ f.property.1).1 (hU _ f.property.1).2).mp
              f.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← Nat.card_congr e]
    congr 1
    exact ((Nat.card_eq_fintype_card).trans
      (Fintype.card_coe ((primesUpTo N).inf (fun P => (S P)ᶜ)))).symm
  have hright (t : Finset {P : F[X] // P.Monic ∧ Irreducible P}) :
      (∑ f ∈ t.inf S, (1 : ℝ)) =
        (Nat.card {f : F[X] // U f ∧ subsetProduct κ t ∣ f} : ℝ) := by
    let e : {f : M // f ∈ t.inf S} ≃
        {f : F[X] // U f ∧ subsetProduct κ t ∣ f} :=
      { toFun := fun f => ⟨f.val.val, f.val.property,
          (subsetProduct_dvd_iff κ t f.val.val).mpr (by
            simpa only [Finset.mem_inf, S, Finset.mem_filter, Finset.mem_univ,
              true_and] using f.property)⟩
        invFun := fun f => ⟨⟨f.val, f.property.1⟩, by
          simpa only [Finset.mem_inf, S, Finset.mem_filter, Finset.mem_univ,
            true_and] using (subsetProduct_dvd_iff κ t f.val).mp f.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← Nat.card_congr e]
    congr 1
    exact ((Nat.card_eq_fintype_card).trans (Fintype.card_coe (t.inf S))).symm
  rw [← hleft, Finset.inclusion_exclusion_sum_inf_compl]
  simp only [hright, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- **Error bound for a geometric sieve term.** Let $q > 1$ and $0 < s < 1$ be real numbers
and let $N,d$ be natural numbers. Set $G = (q^{N-d+1}-1)/(q-1)$ if $d \le N$ and $G = 0$
otherwise. Then

$$
\left|G - \frac{q^N}{1-1/q} q^{-d}\right| \le \frac{q}{q-1} q^{sN} q^{-sd}.
$$
-/
theorem sieveTerm_error_le {q s : ℝ} (hq : 1 < q) (hs0 : 0 < s) (hs1 : s < 1)
    (N d : ℕ) :
    |(if d ≤ N then (q ^ (N - d + 1) - 1) / (q - 1) else 0) -
        q ^ N / (1 - 1 / q) * q ^ (-(d : ℝ))| ≤
      q / (q - 1) * q ^ (s * (N : ℝ)) * q ^ (-s * (d : ℝ)) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hden : 1 - 1 / q = (q - 1) / q := by field_simp
  have hmain : q ^ N / (1 - 1 / q) * q ^ (-(d : ℝ)) =
      q / (q - 1) * q ^ ((N : ℝ) - d) := by
    rw [hden, div_div_eq_mul_div, ← Real.rpow_natCast, Real.rpow_sub hq0,
      Real.rpow_neg hq0.le]
    ring
  have hweight : q ^ (s * (N : ℝ)) * q ^ (-s * (d : ℝ)) =
      q ^ (s * ((N : ℝ) - d)) := by
    rw [← Real.rpow_add hq0]
    congr 1
    ring
  rw [hmain, mul_assoc, hweight]
  by_cases hd : d ≤ N
  · rw [ite_eq_left hd]
    have hpow : q ^ (N - d + 1) = q * q ^ ((N : ℝ) - d) := by
      rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one, Nat.cast_sub hd,
        Real.rpow_add hq0, Real.rpow_one]
      ring
    rw [hpow]
    have hcancel : (q * q ^ ((N : ℝ) - d) - 1) / (q - 1) -
        q / (q - 1) * q ^ ((N : ℝ) - d) = -(1 / (q - 1)) := by ring
    rw [hcancel, abs_neg, abs_of_pos (one_div_pos.mpr hq1)]
    have hge : 1 ≤ q ^ (s * ((N : ℝ) - d)) := by
      apply Real.one_le_rpow hq.le
      have hd' : (d : ℝ) ≤ N := by exact_mod_cast hd
      exact mul_nonneg hs0.le (sub_nonneg.mpr hd')
    have hqdiv : 1 / (q - 1) ≤ q / (q - 1) :=
      div_le_div_of_nonneg_right hq.le hq1.le
    exact hqdiv.trans (le_mul_of_one_le_right (div_nonneg hq0.le hq1.le) hge)
  · rw [ite_eq_right hd, zero_sub, abs_neg,
      abs_of_nonneg (mul_nonneg (div_nonneg hq0.le hq1.le) (Real.rpow_nonneg hq0.le _))]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hq0.le hq1.le)
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    have hd' : (N : ℝ) < d := by exact_mod_cast Nat.lt_of_not_ge hd
    nlinarith

-- A single summable majorant controls the sieve for any family of bounded-degree monics.
private theorem bFree_sieve_bound {F : Type*} [Field F] [Fintype F]
    (κ : F[X] → ℕ) (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P)
    {s : ℝ} (hs0 : 0 < s) (hsk : 1 < s * (kappaMin κ : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (U : F[X] → Prop), (∀ f, U f → f.Monic ∧ f.natDegree ≤ N) →
      ∀ M R : ℝ, (∀ a : F[X], a.Monic →
        |(Nat.card {f : F[X] // U f ∧ a ∣ f} : ℝ) -
            M * (Fintype.card F : ℝ) ^ (-(a.natDegree : ℝ))| ≤
          R * (Fintype.card F : ℝ) ^ (-s * (a.natDegree : ℝ))) →
      |(Nat.card {f : F[X] // U f ∧ IsBFree κ f} : ℝ) - M *
        ∏' P : {P : F[X] // P.Monic ∧ Irreducible P}, (1 - 1 / fqNorm P.val ^ κ P)| ≤ C * R := by
  classical
  let w (t : Finset {P : F[X] // P.Monic ∧ Irreducible P}) :=
    ∏ P ∈ t, primeWeight κ s P
  have hw : Summable w := summable_subsetWeight κ hs0 hsk
  let v (t : Finset {P : F[X] // P.Monic ∧ Irreducible P}) :=
    ∏ P ∈ t, -primeWeight κ 1 P
  have hv : Summable v := by
    apply summable_finsetProd_of_summable_norm
    have hk : 1 < (1 : ℝ) * (kappaMin κ : ℝ) := by
      have h := kappaMin_ge_two κ hκ
      exact_mod_cast (show 1 < 1 * kappaMin κ by omega)
    convert summable_primeWeight κ (s := 1) zero_lt_one hk using 1
    funext P
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg]
    exact Real.rpow_nonneg (by positivity) _
  refine ⟨∑' t, w t, tsum_nonneg fun t => ?_, ?_⟩
  · rw [show w t = _ from subsetWeight_eq_rpow κ s t]
    exact Real.rpow_nonneg (by positivity) _
  intro N U hU M R hR
  let a (t : Finset {P : F[X] // P.Monic ∧ Irreducible P}) :=
    (-1 : ℝ) ^ t.card * (Nat.card {f : F[X] // U f ∧ subsetProduct κ t ∣ f} : ℝ)
  have ha0 (t) (ht : t ∉ (primesUpTo N).powerset) : a t = 0 := by
    have hd : ¬ subsetDegree κ t ≤ N := fun h =>
      ht (Finset.mem_powerset.mpr (subset_primesUpTo_of_degree_le κ hκ N t h))
    have : IsEmpty {f : F[X] // U f ∧ subsetProduct κ t ∣ f} := by
      refine ⟨fun f => hd ?_⟩
      rw [← subsetProduct_degree]
      exact (natDegree_le_of_dvd f.property.2 (hU _ f.property.1).1.ne_zero).trans
        (hU _ f.property.1).2
    simp [a]
  have ha : Summable a := summable_of_ne_finset_zero ha0
  have hasum : ∑' t, a t = (Nat.card {f : F[X] // U f ∧ IsBFree κ f} : ℝ) := by
    rw [tsum_eq_sum ha0, bFree_card_eq_sieve κ hκ N U hU]
  have hbound (t) : ‖a t - M * v t‖ ≤ R * w t := by
    change |a t - M * v t| ≤ _
    dsimp only [a, v, w]
    rw [Finset.prod_neg, subsetWeight_eq_rpow κ 1 t, subsetWeight_eq_rpow κ s t,
      neg_mul, one_mul, mul_left_comm M, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, ← subsetProduct_degree]
    exact hR _ (subsetProduct_monic κ t)
  have hdom : Summable fun t => R * w t := hw.mul_left _
  have hnorm : Summable fun t => ‖a t - M * v t‖ :=
    hdom.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  rw [eulerProduct_eq_tsum κ hκ, ← hasum, ← hv.tsum_mul_left M, ← ha.tsum_sub (hv.mul_left M),
    ← Real.norm_eq_abs]
  calc
    _ ≤ ∑' t, ‖a t - M * v t‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' t, R * w t := hnorm.tsum_le_tsum hbound hdom
    _ = _ := by rw [hw.tsum_mul_left, mul_comm]

private theorem bFreeDivisorSum_error_isBigO {F : Type*} [Field F] [Fintype F]
    (κ : F[X] → ℕ) (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hsk : 1 < s * (kappaMin κ : ℝ)) :
    (fun N : ℕ => (bFreeDivisorSum κ 1 N : ℝ) -
        (Fintype.card F : ℝ) ^ N / (1 - 1 / (Fintype.card F : ℝ)) *
          ∏' P : {P : F[X] // P.Monic ∧ Irreducible P},
            (1 - 1 / fqNorm (P : F[X]) ^ κ P))
      =O[atTop] fun N : ℕ => (Fintype.card F : ℝ) ^ (s * N) := by
  let q : ℝ := Fintype.card F
  have hq : 1 < q := by
    dsimp [q]
    exact_mod_cast Fintype.one_lt_card (α := F)
  obtain ⟨C, _, hC⟩ := bFree_sieve_bound κ hκ hs0 hsk
  apply IsBigO.of_bound (C * (q / (q - 1)))
  filter_upwards [] with N
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
    bFreeDivisorSum_eq_card, mul_assoc]
  refine hC N (fun f => f.Monic ∧ f.natDegree ≤ N) (fun _ h => h) _ _ ?_
  intro a ha
  simp only [and_assoc, monic_multiple_count ha]
  exact sieveTerm_error_le hq hs0 hs1 N a.natDegree

/-- **Choice of sieve exponent.** Let $F$ be a field and $\kappa : F[T] \to \mathbb{N}$
satisfy $\kappa(P) \ge 2$ for every monic irreducible polynomial $P$. Let $\kappa_{\min}$ be
the minimum of $\kappa(P)$ over these polynomials. For every real $\varepsilon > 0$ there is
a real $s$ with $0 < s < 1$, $1 < s\kappa_{\min}$ and $s \le 1/\kappa_{\min} + \varepsilon$. -/
theorem exists_sieve_exponent {F : Type*} [Field F] (κ : F[X] → ℕ)
    (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ 1 < s * (kappaMin κ : ℝ) ∧ s ≤ 1 / (kappaMin κ : ℝ) + ε := by
  have hk : (2 : ℝ) ≤ kappaMin κ := by exact_mod_cast kappaMin_ge_two κ hκ
  have hk0 : (0 : ℝ) < kappaMin κ := by linarith
  have hrec_le : 1 / (kappaMin κ : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ hk0).mpr
    linarith
  let δ := min ε (1 / 2)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  let s := 1 / (kappaMin κ : ℝ) + δ / 2
  have hs0 : 0 < s := add_pos (div_pos zero_lt_one hk0) (by positivity)
  have hs1 : s < 1 := by
    have hδle : δ ≤ 1 / 2 := min_le_right _ _
    dsimp [s]
    linarith
  have hsk : 1 < s * (kappaMin κ : ℝ) := by
    have hrec := one_div_mul_cancel hk0.ne'
    dsimp [s]
    nlinarith [mul_pos hδ hk0]
  have hsle : s ≤ 1 / (kappaMin κ : ℝ) + ε := by
    have hδle : δ ≤ ε := min_le_left _ _
    dsimp [s]
    linarith
  exact ⟨s, hs0, hs1, hsk, hsle⟩

/-- **Asymptotic count of B-free polynomials.** Let $F$ be a finite field with $q$ elements, write
$|f| = q^{\deg f}$ for nonzero $f \in F[T]$, and let $\kappa$ assign a natural number to each
polynomial in $F[T]$, with $\kappa(P) \ge 2$ for every monic irreducible $P$; let $\kappa_{\min}$
be the minimum of $\kappa(P)$ over the monic irreducible $P$. Let $\tilde D_{\kappa,1}(N)$ be the
sum of $d_1(f)$ (which is $1$ for monic $f$) over the monic $B_\kappa$-free $f$ of degree at most
$N$, where $f$ is $B_\kappa$-free when no $P^{\kappa(P)}$ with $P$ monic irreducible divides it.
Then for every $\varepsilon > 0$,
$$
\tilde D_{\kappa,1}(N) - \frac{q^N}{1 - 1/q} \prod_P \bigl(1 - |P|^{-\kappa(P)}\bigr) =
O\bigl(q^{(1/\kappa_{\min} + \varepsilon) N}\bigr)
$$
as $N \to \infty$, the product running over the monic irreducible $P$.

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Theorem 1, first formula
(`integers-2026-A80-thm-1`). -/
public theorem bFreeDivisorSum_one_isBigO {F : Type*} [Field F] [Fintype F]
    (κ : F[X] → ℕ) (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ => (bFreeDivisorSum κ 1 N : ℝ) -
        (Fintype.card F : ℝ) ^ N / (1 - 1 / (Fintype.card F : ℝ)) *
          ∏' P : {P : F[X] // P.Monic ∧ Irreducible P}, (1 - 1 / fqNorm (P : F[X]) ^ κ P))
      =O[atTop] fun N : ℕ => (Fintype.card F : ℝ) ^ ((1 / (kappaMin κ : ℝ) + ε) * N)
    := by
  obtain ⟨s, hs0, hs1, hsk, hsle⟩ := exists_sieve_exponent κ hκ hε
  refine (bFreeDivisorSum_error_isBigO κ hκ hs0 hs1 hsk).trans (IsBigO.of_bound 1 ?_)
  filter_upwards [] with N
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  apply Real.rpow_le_rpow_of_exponent_le (by
    exact_mod_cast (Fintype.one_lt_card (α := F)).le)
  exact mul_le_mul_of_nonneg_right hsle (Nat.cast_nonneg N)

-- For a small divisor, the multiples in the interval are an affine copy of a degree space.
private theorem interval_multiple_count {F : Type*} [Field F] [Fintype F]
    (A : F[X]) {a : F[X]} (ha : a.Monic) {Δ : ℕ} (hd : a.natDegree ≤ Δ) :
    Nat.card {f : F[X] // (f - A).degree ≤ Δ ∧ a ∣ f} = Fintype.card F ^ (Δ - a.natDegree + 1) := by
  let b := a * (A /ₘ a)
  have hb : (b - A).degree ≤ Δ := by
    have he : b - A = -(A %ₘ a) := by
      rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_add_neg, eq_sub_iff_add_eq']
      exact modByMonic_add_div A a
    rw [he, degree_neg]
    exact (degree_modByMonic_lt A ha).le.trans (degree_le_of_natDegree_le hd)
  let n := Δ - a.natDegree + 1
  let φ : degreeLT F n → {f : F[X] // (f - A).degree ≤ Δ ∧ a ∣ f} := fun g =>
    ⟨b + a * g.val, by
      rw [add_comm, add_sub_assoc]
      refine degree_add_le_of_degree_le (degree_le_of_natDegree_le (natDegree_mul_le.trans ?_)) hb
      have hg : g.val.natDegree < n := by
        by_cases h : g.val = 0
        · simp [h, n]
        exact (natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp g.property)
      dsimp [n] at hg
      omega, dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)⟩
  have hφ : Function.Bijective φ := by
    constructor
    · intro g h e
      exact Subtype.ext (mul_left_cancel₀ ha.ne_zero (add_left_cancel (congrArg Subtype.val e)))
    · intro f
      obtain ⟨g, hg⟩ := dvd_sub f.property.2 (show a ∣ b from dvd_mul_right _ _)
      have hdeg : (a * g).degree ≤ Δ := by
        rw [← hg, ← sub_sub_sub_cancel_right f.val b A]
        exact (degree_sub_le _ _).trans (max_le f.property.1 hb)
      have hm : g ∈ degreeLT F n := by
        rw [mem_degreeLT]
        by_cases h : g = 0
        · simp [h]
        apply (natDegree_lt_iff_degree_lt h).mp
        rw [← natDegree_le_iff_degree_le, natDegree_mul ha.ne_zero h] at hdeg
        dsimp [n]
        omega
      exact ⟨⟨g, hm⟩, Subtype.ext ((add_comm b (a * g)).trans (sub_eq_iff_eq_add.mp hg).symm)⟩
  rw [← Nat.card_eq_of_bijective φ hφ, Nat.card_congr (degreeLTEquiv F n).toEquiv]
  simp [Nat.card_eq_fintype_card, n]

-- Above the interval length there is at most one multiple; above the degree there are none.
private theorem interval_multiple_error {F : Type*} [Field F] [Fintype F]
    (A : F[X]) {N Δ : ℕ} (hΔ : Δ < N)
    (hU : ∀ f : F[X], (f - A).degree ≤ Δ → f.Monic ∧ f.natDegree ≤ N)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (a : F[X]) (ha : a.Monic) :
    |(Nat.card {f : F[X] // (f - A).degree ≤ Δ ∧ a ∣ f} : ℝ) -
        (Fintype.card F : ℝ) ^ (Δ + 1) * (Fintype.card F : ℝ) ^ (-(a.natDegree : ℝ))| ≤
      (Fintype.card F : ℝ) ^ (s * N) * (Fintype.card F : ℝ) ^ (-s * a.natDegree) := by
  have hq : 1 ≤ (Fintype.card F : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := F)).le
  have hq0 : 0 < (Fintype.card F : ℝ) := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_add hq0, ← Real.rpow_add hq0]
  by_cases hd : a.natDegree ≤ Δ
  · rw [interval_multiple_count A ha hd, Nat.cast_pow, ← Real.rpow_natCast,
      show ((Δ - a.natDegree + 1 : ℕ) : ℝ) = ((Δ + 1 : ℕ) : ℝ) + -(a.natDegree : ℝ) by
        rw [Nat.cast_add, Nat.cast_sub hd, Nat.cast_add]; ring,
      sub_self, abs_zero]
    exact Real.rpow_nonneg hq0.le _
  have hlt : ((Δ + 1 : ℕ) : ℝ) ≤ a.natDegree := by exact_mod_cast Nat.lt_of_not_ge hd
  by_cases hN : a.natDegree ≤ N
  · have hcard : Nat.card {f : F[X] // (f - A).degree ≤ Δ ∧ a ∣ f} ≤ 1 := by
      refine Nat.card_le_card_of_injective (fun _ => ()) ?_ |>.trans (by simp)
      intro f g _
      apply Subtype.ext
      by_contra hne
      apply hd
      refine (natDegree_le_of_dvd (dvd_sub f.property.2 g.property.2)
        (sub_ne_zero.mpr hne)).trans ?_
      rw [← sub_sub_sub_cancel_right f.val g.val A]
      exact natDegree_le_of_degree_le ((degree_sub_le _ _).trans (max_le f.property.1 g.property.1))
    have hN' : (a.natDegree : ℝ) ≤ N := by exact_mod_cast hN
    refine le_trans ?_ (Real.one_le_rpow hq (by nlinarith))
    have hmain := Real.rpow_le_one_of_one_le_of_nonpos hq
      (show ((Δ + 1 : ℕ) : ℝ) + -(a.natDegree : ℝ) ≤ 0 by linarith)
    have hc : (Nat.card {f : F[X] // (f - A).degree ≤ Δ ∧ a ∣ f} : ℝ) ≤ 1 := by
      exact_mod_cast hcard
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (Real.rpow_nonneg hq0.le _)).trans hc,
      (sub_le_self _ (Nat.cast_nonneg _)).trans hmain⟩
  · have : IsEmpty {f : F[X] // (f - A).degree ≤ Δ ∧ a ∣ f} :=
      ⟨fun f => hN ((natDegree_le_of_dvd f.property.2 (hU _ f.property.1).1.ne_zero).trans
        (hU _ f.property.1).2)⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (Real.rpow_nonneg hq0.le _)]
    apply Real.rpow_le_rpow_of_exponent_le hq
    have hΔ' : ((Δ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hΔ
    have hN' : (N : ℝ) < a.natDegree := by exact_mod_cast Nat.lt_of_not_ge hN
    nlinarith

-- The elementary sieve gives a uniform estimate even without reciprocal symmetry or a
-- lower bound on the length. It also saves the factor q^((N - Δ)/2) in the stated error.
private theorem bFree_interval_bound {F : Type*} [Field F] [Fintype F]
    (κ : F[X] → ℕ) (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (A : F[X]), A.Monic → A.natDegree = N → ∀ Δ : ℕ, Δ < N →
      |(∑ᶠ f ∈ {f : F[X] | (f - A).degree ≤ Δ ∧ IsBFree κ f}, (monicDivisorCount 1 f : ℝ)) -
          (Fintype.card F : ℝ) ^ (Δ + 1) *
            ∏' P : {P : F[X] // P.Monic ∧ Irreducible P}, (1 - 1 / fqNorm P.val ^ κ P)| ≤
        C * (Fintype.card F : ℝ) ^ ((1 / (kappaMin κ : ℝ) + ε) * N) := by
  classical
  obtain ⟨s, hs0, hs1, hsk, hsle⟩ := exists_sieve_exponent κ hκ hε
  obtain ⟨C, hc, hC⟩ := bFree_sieve_bound κ hκ hs0 hsk
  refine ⟨C, hc, ?_⟩
  intro N A hm hN Δ hΔ
  have hU (f : F[X]) (hf : (f - A).degree ≤ Δ) : f.Monic ∧ f.natDegree ≤ N := by
    have hlt : (f - A).degree < A.degree := by
      rw [degree_eq_natDegree hm.ne_zero, hN]
      exact hf.trans_lt (by exact_mod_cast hΔ)
    rw [show f = A + (f - A) by abel]
    exact ⟨hm.add_of_left hlt, (natDegree_add_eq_left_of_degree_lt hlt).trans_le hN.le⟩
  have hfinite : {f : F[X] | (f - A).degree ≤ Δ ∧ IsBFree κ f}.Finite :=
    (finite_monics N).subset fun f hf => hU f hf.1
  have hcount : (∑ᶠ f ∈ {f : F[X] | (f - A).degree ≤ Δ ∧ IsBFree κ f},
      (monicDivisorCount 1 f : ℝ)) =
      (Nat.card {f : F[X] // (f - A).degree ≤ Δ ∧ IsBFree κ f} : ℝ) := by
    change _ = (Nat.card {f : F[X] | (f - A).degree ≤ Δ ∧ IsBFree κ f} : ℝ)
    rw [finsum_mem_eq_finite_toFinset_sum _ hfinite, Nat.card_eq_card_finite_toFinset hfinite]
    calc
      _ = ∑ _f ∈ hfinite.toFinset, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun f hf => ?_
        rw [monicDivisorCount_one_left (hU f (hfinite.mem_toFinset.mp hf).1).1, Nat.cast_one]
      _ = _ := by simp
  rw [hcount]
  refine (hC N _ hU _ _ (interval_multiple_error A hΔ hU hs0 hs1)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hc
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Fintype.one_lt_card (α := F)).le)
    (mul_le_mul_of_nonneg_right hsle (Nat.cast_nonneg N))

/-- **B-free polynomials in short intervals.** Let $F$ be a finite field with $q$ elements, write
$|f| = q^{\deg f}$ for nonzero $f \in F[T]$, and let $\kappa$ assign a natural number to each
polynomial in $F[T]$, with $\kappa(P) \ge 2$ for every monic irreducible $P$; let $\kappa_{\min}$
be the minimum of $\kappa(P)$ over the monic irreducible $P$. Assume $\kappa$ is symmetric:
$\kappa(P^*) = \kappa(P)$ for every monic irreducible $P$ with $P(0) \ne 0$, where $P^*$ is the
monic scalar multiple of the reversed polynomial $T^{\deg P} P(1/T)$. Let
$c > (1 + 2/\kappa_{\min})/3$ and $\varepsilon > 0$. Then there is a constant $C$ such that for
all sufficiently large $N$, every monic $A \in F[T]$ of degree $N$ and every natural number
$\Delta$ with $cN \le \Delta \le N - 2$,
$$
\Bigl|\sum_f d_1(f) - q^{\Delta + 1} \prod_P \bigl(1 - |P|^{-\kappa(P)}\bigr)\Bigr| \le
C q^{(N - \Delta)/2 + (1/\kappa_{\min} + \varepsilon) N},
$$
where $f$ runs over the $B_\kappa$-free $f \in F[T]$ with $f = A$ or $\deg(f - A) \le \Delta$,
$d_1(f)$ is $1$ if $f$ is monic and $0$ otherwise, $f$ is $B_\kappa$-free when no $P^{\kappa(P)}$
with $P$ monic irreducible divides it, and $P$ runs over the monic irreducible polynomials.

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Theorem 5, case `h = 1`
(`integers-2026-A80-thm-5`). -/
public theorem bFreeDivisorSum_shortInterval_one {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (κ : F[X] → ℕ) (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P)
    (hsymm : ∀ P : F[X], P.Monic → Irreducible P → P.coeff 0 ≠ 0 →
      κ (normalize P.reverse) = κ P)
    {c : ℝ} (hc : (1 + 2 / (kappaMin κ : ℝ)) / 3 < c) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ N in atTop, ∀ A : F[X], A.Monic → A.natDegree = N → ∀ Δ : ℕ,
      c * N ≤ Δ → Δ + 2 ≤ N →
        |(∑ᶠ f ∈ {f : F[X] | (f - A).degree ≤ Δ ∧ IsBFree κ f}, (monicDivisorCount 1 f : ℝ)) -
            (Fintype.card F : ℝ) ^ (Δ + 1) *
              ∏' P : {P : F[X] // P.Monic ∧ Irreducible P}, (1 - 1 / fqNorm (P : F[X]) ^ κ P)| ≤
          C * (Fintype.card F : ℝ) ^ (((N : ℝ) - Δ) / 2 + (1 / (kappaMin κ : ℝ) + ε) * N) := by
  -- Retain the named hypotheses of the statement; the stronger bound needs neither.
  have _ := hsymm
  have _ := hc
  obtain ⟨C, hC, hbound⟩ := bFree_interval_bound κ hκ hε
  refine ⟨C, Eventually.of_forall fun N A hm hN Δ _ hΔ => ?_⟩
  refine (hbound N A hm hN Δ (by omega)).trans (mul_le_mul_of_nonneg_left ?_ hC)
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Fintype.one_lt_card (α := F)).le)
  have hle : (Δ : ℝ) ≤ N := by exact_mod_cast (show Δ ≤ N by omega)
  exact le_add_of_nonneg_left (div_nonneg (sub_nonneg.mpr hle) (by norm_num))

end

end MetaMathlibExt
