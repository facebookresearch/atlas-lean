/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FunctionField.BFreeConvolution
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import MathlibExt.NumberTheory.FunctionField.MonicCount

/-!
# Counting B-free polynomials over a finite field

This file defines the polynomial norm, divisor count, and B-free divisor sum, and proves the
asymptotic count for exponents at least two on monic irreducibles using finite inclusion-exclusion
and a summable expansion of the Euler product.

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

private theorem monicDivisorCount_one_local {F : Type*} [Field F] {f : F[X]} (hf : f.Monic) :
    monicDivisorCount 1 f = 1 := by
  let e : {v : Fin 1 → F[X] // (∀ i, (v i).Monic) ∧ ∏ i, v i = f} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨fun _ => f, fun _ => hf, by simp⟩
      left_inv := by
        intro v
        apply Subtype.ext
        funext i
        have hv : v.val 0 = f := by simpa using v.property.2
        simpa [Fin.eq_zero i] using hv.symm
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (by simp)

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
      Nat.card {f : F[X] // f.Monic ∧ f.natDegree ≤ N ∧ IsBFree κ f} := by
  classical
  have hS : {f : F[X] | f.Monic ∧ f.natDegree ≤ N ∧ IsBFree κ f}.Finite :=
    (finite_monics N).subset fun _ hf => ⟨hf.1, hf.2.1⟩
  rw [bFreeDivisorSum, finsum_mem_eq_finite_toFinset_sum _ hS]
  change _ = Nat.card {f : F[X] | f.Monic ∧ f.natDegree ≤ N ∧ IsBFree κ f}
  rw [Nat.card_eq_card_finite_toFinset hS]
  simpa using Finset.sum_congr rfl (fun f hf =>
    monicDivisorCount_one_local ((hS.mem_toFinset.mp hf).1))

private theorem monic_count_real {F : Type*} [Field F] [Fintype F] (N : ℕ) :
    (Nat.card {f : F[X] // f.Monic ∧ f.natDegree ≤ N} : ℝ) =
      ((Fintype.card F : ℝ) ^ (N + 1) - 1) / (Fintype.card F - 1) := by
  exact_mod_cast monic_count_natDegree_le (F := F) N

theorem kappaMin_ge_two {F : Type*} [Field F] (κ : F[X] → ℕ)
    (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) :
    2 ≤ kappaMin κ := by
  let : Nonempty {P : F[X] // P.Monic ∧ Irreducible P} :=
    ⟨⟨X, monic_X, irreducible_X⟩⟩
  exact le_ciInf fun P => hκ P P.property.1 P.property.2

private theorem summable_monic_weight {F : Type*} [Field F] [Fintype F]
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
noncomputable def primeWeight {F : Type*} [Field F] [Fintype F]
    (κ : F[X] → ℕ) (s : ℝ) (P : {P : F[X] // P.Monic ∧ Irreducible P}) : ℝ :=
  (Fintype.card F : ℝ) ^ (-s * (κ P * P.val.natDegree : ℕ))

theorem summable_primeWeight {F : Type*} [Field F] [Fintype F]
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
    exact monic_count_real _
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

private noncomputable def sieveSubsets {F : Type*} [Field F] [Finite F]
    (κ : F[X] → ℕ) (N : ℕ) : Finset (Finset {P : F[X] // P.Monic ∧ Irreducible P}) :=
  open scoped Classical in
  (primesUpTo N).powerset.filter (fun t => subsetDegree κ t ≤ N)

private theorem mem_sieveSubsets {F : Type*} [Field F] [Finite F]
    (κ : F[X] → ℕ) (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) (N : ℕ)
    (t : Finset {P : F[X] // P.Monic ∧ Irreducible P}) :
    t ∈ sieveSubsets κ N ↔ subsetDegree κ t ≤ N := by
  classical
  simp only [sieveSubsets, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun h => h.2, fun hd => ⟨?_, hd⟩⟩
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

private theorem bFreeDivisorSum_eq_sieve {F : Type*} [Field F] [Fintype F]
    (κ : F[X] → ℕ) (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) (N : ℕ) :
    (bFreeDivisorSum κ 1 N : ℝ) =
      ∑ t ∈ sieveSubsets κ N, (-1 : ℝ) ^ t.card *
        (((Fintype.card F : ℝ) ^ (N - subsetDegree κ t + 1) - 1) /
          (Fintype.card F - 1)) := by
  classical
  let M := {f : F[X] // f.Monic ∧ f.natDegree ≤ N}
  let : Fintype M := (finite_monics N).fintype
  let S (P : {P : F[X] // P.Monic ∧ Irreducible P}) : Finset M :=
    Finset.univ.filter (fun f => P.val ^ κ P ∣ f.val)
  have hleft :
      (∑ f ∈ (primesUpTo N).inf (fun P => (S P)ᶜ), (1 : ℝ)) =
        (bFreeDivisorSum κ 1 N : ℝ) := by
    rw [bFreeDivisorSum_eq_card]
    let e : {f : M // f ∈ (primesUpTo N).inf (fun P => (S P)ᶜ)} ≃
        {f : F[X] // f.Monic ∧ f.natDegree ≤ N ∧ IsBFree κ f} :=
      { toFun := fun f => ⟨f.val.val, f.val.property.1, f.val.property.2,
          (bFree_iff_primesUpTo κ hκ N f.val.property.1 f.val.property.2).mpr (by
            simpa only [Finset.mem_inf, Finset.mem_compl, S, Finset.mem_filter,
              Finset.mem_univ, true_and] using f.property)⟩
        invFun := fun f => ⟨⟨f.val, f.property.1, f.property.2.1⟩, by
          simpa only [Finset.mem_inf, Finset.mem_compl, S, Finset.mem_filter,
            Finset.mem_univ, true_and] using
            (bFree_iff_primesUpTo κ hκ N f.property.1 f.property.2.1).mp f.property.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← Nat.card_congr e]
    congr 1
    exact ((Nat.card_eq_fintype_card).trans
      (Fintype.card_coe ((primesUpTo N).inf (fun P => (S P)ᶜ)))).symm
  have hright (t : Finset {P : F[X] // P.Monic ∧ Irreducible P}) :
      (∑ f ∈ t.inf S, (1 : ℝ)) =
        (Nat.card {f : F[X] // f.Monic ∧ f.natDegree ≤ N ∧ subsetProduct κ t ∣ f} : ℝ) := by
    let e : {f : M // f ∈ t.inf S} ≃
        {f : F[X] // f.Monic ∧ f.natDegree ≤ N ∧ subsetProduct κ t ∣ f} :=
      { toFun := fun f => ⟨f.val.val, f.val.property.1, f.val.property.2,
          (subsetProduct_dvd_iff κ t f.val.val).mpr (by
            simpa only [Finset.mem_inf, S, Finset.mem_filter, Finset.mem_univ,
              true_and] using f.property)⟩
        invFun := fun f => ⟨⟨f.val, f.property.1, f.property.2.1⟩, by
          simpa only [Finset.mem_inf, S, Finset.mem_filter, Finset.mem_univ,
            true_and] using (subsetProduct_dvd_iff κ t f.val).mp f.property.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← Nat.card_congr e]
    congr 1
    exact ((Nat.card_eq_fintype_card).trans (Fintype.card_coe (t.inf S))).symm
  rw [← hleft, Finset.inclusion_exclusion_sum_inf_compl]
  simp_rw [hright, monic_multiple_count (subsetProduct_monic κ _), subsetProduct_degree]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [sieveSubsets, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  split <;> simp_all

private theorem sieveTerm_error_le {q s : ℝ} (hq : 1 < q) (hs0 : 0 < s) (hs1 : s < 1)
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

private theorem bFreeDivisorSum_error_isBigO {F : Type*} [Field F] [Fintype F]
    (κ : F[X] → ℕ) (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hsk : 1 < s * (kappaMin κ : ℝ)) :
    (fun N : ℕ => (bFreeDivisorSum κ 1 N : ℝ) -
        (Fintype.card F : ℝ) ^ N / (1 - 1 / (Fintype.card F : ℝ)) *
          ∏' P : {P : F[X] // P.Monic ∧ Irreducible P},
            (1 - 1 / fqNorm (P : F[X]) ^ κ P))
      =O[atTop] fun N : ℕ => (Fintype.card F : ℝ) ^ (s * N) := by
  classical
  let q : ℝ := Fintype.card F
  have hq : 1 < q := by
    change 1 < (Fintype.card F : ℝ)
    exact_mod_cast Fintype.one_lt_card (α := F)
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
  apply IsBigO.of_bound (q / (q - 1) * ∑' t, w t)
  filter_upwards [] with N
  let a (t : Finset {P : F[X] // P.Monic ∧ Irreducible P}) :=
    (-1 : ℝ) ^ t.card *
      if subsetDegree κ t ≤ N then (q ^ (N - subsetDegree κ t + 1) - 1) / (q - 1) else 0
  have ha0 (t) (ht : t ∉ sieveSubsets κ N) : a t = 0 := by
    have hd := (mem_sieveSubsets κ hκ N t).not.mp ht
    simp [a, hd]
  have ha : Summable a := summable_of_ne_finset_zero ha0
  have hasum : ∑' t, a t = (bFreeDivisorSum κ 1 N : ℝ) := by
    rw [tsum_eq_sum ha0, bFreeDivisorSum_eq_sieve κ hκ N]
    apply Finset.sum_congr rfl
    intro t ht
    simp only [a, q, ite_eq_left ((mem_sieveSubsets κ hκ N t).mp ht)]
  let c := q ^ N / (1 - 1 / q)
  have hbound (t) : ‖a t - c * v t‖ ≤
      (q / (q - 1) * q ^ (s * (N : ℝ))) * w t := by
    change |a t - c * v t| ≤ _
    dsimp [a, v, c]
    rw [Finset.prod_neg, subsetWeight_eq_rpow κ 1 t]
    simp only [neg_mul, one_mul]
    rw [show q ^ N / (1 - 1 / q) *
        ((-1 : ℝ) ^ t.card * q ^ (-(subsetDegree κ t : ℝ))) =
        (-1 : ℝ) ^ t.card * (q ^ N / (1 - 1 / q) *
          q ^ (-(subsetDegree κ t : ℝ))) by ring,
      ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    dsimp only [w]
    rw [subsetWeight_eq_rpow]
    exact sieveTerm_error_le hq hs0 hs1 N (subsetDegree κ t)
  have hdom : Summable fun t => (q / (q - 1) * q ^ (s * (N : ℝ))) * w t :=
    hw.mul_left _
  have hnorm : Summable fun t => ‖a t - c * v t‖ :=
    hdom.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  rw [eulerProduct_eq_tsum κ hκ]
  change ‖(bFreeDivisorSum κ 1 N : ℝ) - c * ∑' t, v t‖ ≤ _
  rw [← hasum, ← hv.tsum_mul_left c, ← ha.tsum_sub (hv.mul_left c)]
  calc
    _ ≤ ∑' t, ‖a t - c * v t‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' t, (q / (q - 1) * q ^ (s * (N : ℝ))) * w t :=
      hnorm.tsum_le_tsum hbound hdom
    _ = (q / (q - 1) * ∑' t, w t) * ‖q ^ (s * (N : ℝ))‖ := by
      rw [hw.tsum_mul_left, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      ring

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
  refine (bFreeDivisorSum_error_isBigO κ hκ hs0 hs1 hsk).trans (IsBigO.of_bound 1 ?_)
  filter_upwards [] with N
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  apply Real.rpow_le_rpow_of_exponent_le (by
    exact_mod_cast (Fintype.one_lt_card (α := F)).le)
  have hsle : s ≤ 1 / (kappaMin κ : ℝ) + ε := by
    have hδle : δ ≤ ε := min_le_left _ _
    dsimp [s]
    linarith
  exact mul_le_mul_of_nonneg_right hsle (Nat.cast_nonneg N)

end

end MetaMathlibExt
