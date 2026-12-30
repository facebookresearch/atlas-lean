/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import MathlibExt.AlgebraicGeometry.BrillNoetherCech
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.Tactic

@[expose] public noncomputable section

/-!
# Dimension of a cone from Čech exactness

Linear normalization over an infinite field for a nonzero algebra with a finite generating family
in a specified linear space. For finite-dimensional `D ≤ M` over an algebraically closed field,
`chart_bound` bounds the dimension of the projection chart of a locus by `q` under the hypothesis
`Vanishing` of exactness above `q` on the cone of maximal minors.
-/

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

universe u
variable {k E : Type u} [Field k] [AddCommGroup E] [Module k E]

-- Vanishing on noninjective tuples and change of sign under transpositions.
private def Skew {ι : Type*} {n : ℕ} (f : Tuple ι E n) : Prop :=
  (∀ t, ¬ Function.Injective t → f t = 0) ∧
    ∀ (t : Fin n → ι) (i j : Fin n), i ≠ j → f (t ∘ Equiv.swap i j) = - f t

private theorem skew_ins {ι : Type*} {n : ℕ} {f : Tuple ι E (n + 1)}
    (h : Skew f) (x : ι) : Skew (insert x f) := by
  constructor
  · intro a ha
    apply h.1
    intro hin
    apply ha
    intro i j hij
    apply Fin.succ_injective _
    apply hin
    simpa using hij
  · intro a i j hij
    have he : (Fin.cons x (a ∘ Equiv.swap i j) : Fin (n + 1) → ι) =
        (Fin.cons x a : Fin (n + 1) → ι) ∘ Equiv.swap i.succ j.succ := by
      ext m
      refine Fin.cases ?_ (fun r ↦ ?_) m
      · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm
          (Fin.succ_ne_zero j).symm]; simp
      · by_cases hi : r = i
        · subst r; simp
        by_cases hj : r = j
        · subst r; simp
        simp [Equiv.swap_apply_def, hi, hj]
    unfold insert; rw [he]; exact h.2 _ _ _ (by simpa using hij)

private theorem skew_alt {ι : Type*} {n : ℕ} {f : Tuple ι E n} (h : Skew f) : Alt n f := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => trivial
    | 1 => trivial
    | n + 2 =>
      refine ⟨fun x ↦ ih _ (by omega) (skew_ins h x), fun x ↦ ?_, fun x y ↦ ?_⟩
      · funext t; apply h.1
        intro hin
        have h0 : (0 : Fin (n + 2)) = Fin.succ 0 := hin (by simp)
        exact Fin.succ_ne_zero _ h0.symm
      · funext t
        let a : Fin (n + 2) → ι := Fin.cons x (Fin.cons y t)
        have he : (Fin.cons y (Fin.cons x t) : Fin (n + 2) → ι) =
            a ∘ Equiv.swap 0 (Fin.succ 0) := by
          funext j
          refine Fin.cases ?_ (fun i ↦ ?_) j
          · simp [a]
          · refine Fin.cases ?_ (fun m ↦ ?_) i
            · simp [a]
            · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
                (fun e ↦ Fin.succ_ne_zero _ (Fin.succ_injective _ e))]
              simp [a]
        change f (Fin.cons y (Fin.cons x t)) = - f a
        rw [he]; exact h.2 _ _ _ (Fin.succ_ne_zero _).symm

private def signMatrix {n : ℕ} (k : Type u) [Field k] (a : Fin n → Fin n) :
    Matrix (Fin n) (Fin n) k := (1 : Matrix (Fin n) (Fin n) k).submatrix a id

private theorem repeat_sign {n : ℕ} (a : Fin n → Fin n) (hne : ¬Function.Injective a) :
    (signMatrix k a).det = 0 := by
  obtain ⟨i, j, h, hn⟩ := Function.not_injective_iff.mp hne
  apply Matrix.det_zero_of_row_eq hn
  funext j'
  exact congrArg (fun r ↦ (1 : Matrix (Fin n) (Fin n) k) r j') h

private theorem sign_alt (n : ℕ) (v : E) :
    Alt n (fun a : Fin n → Fin n ↦ (signMatrix k a).det • v) := by
  apply skew_alt
  constructor
  · intro t ht; exact (congrArg (· • v) (repeat_sign (k := k) t ht)).trans (zero_smul _ _)
  · intro t i j hij
    change (signMatrix k (t ∘ Equiv.swap i j)).det • v = -((signMatrix k t).det • v)
    have h : signMatrix k (t ∘ Equiv.swap i j) =
        (signMatrix k t).submatrix (Equiv.swap i j) id := rfl
    rw [h, Matrix.det_permute, Equiv.Perm.sign_swap hij]
    simp

private theorem del_mem {ι : Type*} (S : Submodule k E) (n : ℕ) (f : Tuple ι E n)
    (h : ∀ t, f t ∈ S) (t : Fin (n + 1) → ι) : del n f t ∈ S := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    exact S.sub_mem (h (Fin.tail t))
      (ih (insert (t 0) f) (fun x ↦ h (Fin.cons (t 0) x)) (Fin.tail t))

-- A nonzero class modulo the sum of the proper intersections obstructs exactness in top length.
private theorem top_class {n : ℕ} (A : Set (Fin (n + 1)) → Submodule k E) (v : E)
    (hv : v ∈ A Set.univ) (S : Submodule k E) (hne : v ∉ S)
    (hs : ∀ i, A ({i} : Set (Fin (n + 1)))ᶜ ≤ S) (hA : Monotone A) : ¬ ExactAt A n := by
  let z := fun a : Fin (n + 1) → Fin (n + 1) ↦ (signMatrix k a).det • v
  have hz : z ∈ sections _ A (n + 1) := by
    refine ⟨sign_alt _ _, fun t ↦ ?_⟩
    by_cases ht : Function.Injective t
    · rw [Set.range_eq_univ.mpr (Finite.surjective_of_injective ht)]
      exact (A _).smul_mem _ hv
    · simp [z, repeat_sign t ht]
  have hd : del (n + 1) z = 0 := hz.1.d.too_long (by simp)
  intro h
  obtain ⟨w, hw, he⟩ := h z hz hd
  have hmem (t : Fin n → Fin (n + 1)) : w t ∈ S := by
    have hn : ¬Function.Surjective t := fun h ↦ by
      have hh := Fintype.card_le_of_surjective t h
      simp at hh
    unfold Function.Surjective at hn
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    refine hs i (hA ?_ (hw.2 t))
    rintro _ ⟨a, rfl⟩
    exact hi a
  have ht := del_mem S n w hmem id
  rw [he] at ht
  apply hne
  simpa [z, signMatrix] using ht

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

universe u v
open Submodule

section Projection

variable {R : Type u} [CommRing R] [IsDomain R] {M : Type v} [AddCommGroup M] [Module R M]

private def Detects (v : M) (U : Submodule R M) : Prop :=
  ∃ hv : v ∈ U, ∃ l : U →ₗ[R] R, l ⟨v, hv⟩ ≠ 0

private theorem detects_step {v : M} {U : Submodule R M} (hu : Detects v U) (x : M) :
    Detects v (U ⊔ R ∙ x) := by
  obtain ⟨hv, l, hl⟩ := hu
  let W := U ⊔ R ∙ x
  have h : U ≤ W := le_sup_left
  refine ⟨h hv, ?_⟩
  by_cases hdep : ∃ a : R, a ≠ 0 ∧ a • x ∈ U
  · obtain ⟨a, ha, hx⟩ := hdep
    let f : W →ₗ[R] M := a • W.subtype
    have hf (y : W) : f y ∈ U := by
      change a • y.val ∈ U
      obtain ⟨b, hb, c, hc, he⟩ := Submodule.mem_sup.mp y.property
      obtain ⟨d, rfl⟩ := mem_span_singleton.mp hc
      rw [← he, smul_add, smul_comm a d]
      exact U.add_mem (U.smul_mem _ hb) (U.smul_mem _ hx)
    refine ⟨l ∘ₗ f.codRestrict U hf, ?_⟩
    change l (a • (⟨v, hv⟩ : U)) ≠ 0
    rw [map_smul, smul_eq_mul]; exact mul_ne_zero ha hl
  · let F := U.subtype.coprod (R ∙ x).subtype
    have hin : Function.Injective F := by
      apply (injective_iff_map_eq_zero F).mpr
      rintro ⟨u, w⟩ he
      change u.val + w.val = 0 at he
      obtain ⟨r, hr⟩ := mem_span_singleton.mp w.property
      have hr0 : r = 0 := by
        by_contra hr'
        exact hdep ⟨r, hr', by rw [hr, eq_neg_of_add_eq_zero_right he]; exact U.neg_mem u.property⟩
      have hw : w = 0 := Subtype.ext (hr.symm.trans (by simp [hr0]))
      subst w
      exact Prod.ext (Subtype.ext (by simpa using he)) rfl
    let e := LinearEquiv.ofInjective F hin
    have hle : W ≤ F.range := by
      intro y hy
      obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp hy
      exact ⟨(⟨b, hb⟩, ⟨c, hc⟩), rfl⟩
    let j := e.symm.toLinearMap ∘ₗ inclusion hle
    refine ⟨l ∘ₗ LinearMap.fst R U (R ∙ x) ∘ₗ j, ?_⟩
    have hj : j ⟨v, h hv⟩ = (⟨v, hv⟩, 0) := by
      apply e.injective
      change e (e.symm _) = _
      rw [e.apply_symm_apply]
      exact Subtype.ext (show v = v + 0 from (add_zero _).symm)
    change l (j ⟨v, h hv⟩).1 ≠ 0
    rw [hj]; exact hl

private theorem detects_finite (U : Submodule R M) (h : U.FG) (v : M) :
    ∀ W : Submodule R M, Detects v W → Detects v (W ⊔ U) := by
  induction U, h using Submodule.fg_induction with
  | singleton x => exact fun _ h ↦ detects_step h x
  | sup U V _ _ ih ik =>
    intro W hw
    rw [← sup_assoc]; exact ik _ (ih _ hw)

-- A linear functional nonzero at the unit for a finite injective algebra over a domain.
private theorem finite_projection (R : Type u) [CommRing R] [IsDomain R] (S : Type v) [CommRing S]
    [Algebra R S] [Module.Finite R S] (h : Function.Injective (algebraMap R S)) :
    ∃ l : S →ₗ[R] R, l 1 ≠ 0 := by
  let f := Algebra.linearMap R S
  let e := LinearEquiv.ofInjective f h
  have h' : Detects (1 : S) f.range := by
    have h1 : (e 1).val = 1 := map_one (algebraMap R S)
    refine ⟨⟨1, h1⟩, e.symm.toLinearMap, ?_⟩
    change e.symm _ ≠ 0
    rw [show (⟨1, ⟨1, h1⟩⟩ : f.range) = e 1 from Subtype.ext h1.symm, e.symm_apply_apply]
    exact one_ne_zero
  have ht := detects_finite ⊤ Module.Finite.fg_top 1 f.range h'
  rw [sup_eq_right.mpr le_top] at ht
  obtain ⟨_, l, hl⟩ := ht
  exact ⟨l ∘ₗ Submodule.topEquiv.symm.toLinearMap, hl⟩

end Projection

open MvPolynomial

variable {k : Type u} [Field k] {ι : Type} [Fintype ι]

private theorem obstruction (p : MvPolynomial ι k) (hp : p ≠ 0) :
    ∃ d : ℕ, ∀ m : ℕ, ∀ c : ι → MvPolynomial ι k,
      (∑ i, c i * X i ^ (m + d)) ≠ p * (∏ i, X i) ^ m := by
  classical
  obtain ⟨a, ha⟩ := support_nonempty.mpr hp
  let d := Finset.univ.sup (fun i ↦ a i) + 1
  refine ⟨d, fun m c he ↦ ?_⟩
  let b : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ ↦ m)
  have hmon : (∏ i, X (R := k) i) ^ m = monomial b 1 := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_one, one_mul,
      ← Finset.prod_pow]
    rfl
  have hzero (i : ι) : (c i * X i ^ (m + d)).coeff (a + b) = 0 := by
    rw [X_pow_eq_monomial, coeff_mul_monomial', ite_eq_right]
    intro h
    have h' := h i
    rw [Finsupp.single_eq_same, Finsupp.add_apply] at h'
    have hi : a i ≤ Finset.univ.sup (fun i ↦ a i) := Finset.le_sup (f := fun i ↦ a i)
      (Finset.mem_univ i)
    have hbi : b i = m := rfl
    unfold d at h'; omega
  rw [hmon] at he
  have H := congrArg (fun q : MvPolynomial ι k ↦ q.coeff (a + b)) he
  rw [coeff_sum, Finset.sum_eq_zero (fun i _ ↦ hzero i), coeff_mul_monomial, mul_one] at H
  exact mem_support_iff.mp ha H.symm

-- The diagonal monomial obstruction persists after a finite injective extension.
private theorem monomial_obstruction {S : Type v} (b : ι → S) [CommRing S]
    [Algebra (MvPolynomial ι k) S] [Module.Finite (MvPolynomial ι k) S]
    (h : Function.Injective (algebraMap (MvPolynomial ι k) S))
    (hb : ∀ i, algebraMap (MvPolynomial ι k) S (X i) = b i) :
    ∃ d : ℕ, ∀ m : ℕ, ∀ c : ι → S, (∑ i, c i * b i ^ (m + d)) ≠ (∏ i, b i) ^ m := by
  obtain ⟨l, hl⟩ := finite_projection _ _ h
  obtain ⟨d, hd⟩ := obstruction _ hl
  refine ⟨d, fun m c he ↦ hd m (fun i ↦ l (c i)) ?_⟩
  have H := congrArg l he
  have eq (a : MvPolynomial ι k) (z : S) :
      l (z * algebraMap (MvPolynomial ι k) S a) = l z * a := by
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  rw [map_sum] at H
  calc
    _ = ∑ i, l (c i * b i ^ (m + d)) := by
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [← eq, map_pow, hb]
    _ = _ := H.trans (by
      rw [← eq, map_pow (algebraMap (MvPolynomial ι k) S),
        map_prod (algebraMap (MvPolynomial ι k) S), one_mul]
      simp_rw [hb])

section Nonvanishing

variable {Y : Type u} {A : Subalgebra k (Y → k)}

private theorem denom_all (b : ι → A) : denominator b Set.univ = ∏ i, b i := by
  unfold denominator
  congr 1
  ext i
  simp

private theorem denom_omit (b : ι → A) (i : ι) :
    denominator b ({i} : Set ι)ᶜ * b i = denominator b Set.univ := by
  classical
  rw [denom_all]
  have aux (s : Set ι) (h : ∀ j, j ∈ s ↔ j ≠ i) :
      denominator b s = ∏ j ∈ Finset.univ.erase i, b j := by
    unfold denominator
    refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
    ext j; simp [h]
  rw [aux _ (by simp)]
  exact Finset.prod_erase_mul _ _ (Finset.mem_univ i)

private theorem clear_omission (b : ι → A) (i : ι) (z : Y → k)
    (hz : z ∈ principals b ({i} : Set ι)ᶜ) :
    ∃ n : ℕ, ∀ m > n, ∃ c : A, c.val * (b i).val ^ m =
      (denominator b Set.univ).val ^ m * z := by
  let t := denominator b ({i} : Set ι)ᶜ
  obtain ⟨n, q, hq, h⟩ := hz
  refine ⟨n, fun m hm ↦ ?_⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨t ^ (1 + s) * ⟨q, hq⟩, ?_⟩
  rw [← denom_omit b i]
  funext y
  change (t.val y ^ (1 + s) * q y) * (b i).val y ^ (n + 1 + s) =
    (t.val y * (b i).val y) ^ (n + 1 + s) * z y
  by_cases hy : t.val y = 0
  · simp [hy, pow_add]
  · rw [← h y hy, mul_pow]
    change (t.val y ^ (1 + s) * (t.val y ^ n * z y)) * _ = _
    simp only [pow_add]; ring

private theorem not_sum (b : ι → A) (d : ℕ)
    (h : ∀ m : ℕ, ∀ c : ι → A, (∑ i, c i * b i ^ (m + d)) ≠ (∏ i, b i) ^ m) :
    (fun y ↦ ((denominator b Set.univ).val y ^ d)⁻¹) ∉
      ⨆ i, principals b ({i} : Set ι)ᶜ := by
  classical
  intro hm
  obtain ⟨f, hf, he⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hm
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at he
  choose n hn using fun i ↦ clear_omission b i (f i) (hf i)
  let m := Finset.univ.sup n + 1
  have hm' : 0 < m := Nat.succ_pos _
  choose c hc using fun i ↦ hn i (m + d)
    (by have := Finset.le_sup (f := n) (Finset.mem_univ i); unfold m; omega)
  apply h m c
  apply Subtype.ext
  change A.val (∑ i, c i * b i ^ (m + d)) = A.val ((∏ i, b i) ^ m)
  rw [map_sum, ← denom_all, map_pow]
  change ∑ i, (c i).val * (b i).val ^ (m + d) = _
  simp_rw [hc]
  rw [← Finset.mul_sum, he]
  ext y
  change (denominator b Set.univ).val y ^ (m + d) *
    ((denominator b Set.univ).val y ^ d)⁻¹ = (denominator b Set.univ).val y ^ m
  rw [pow_add, mul_assoc]
  by_cases hy : (denominator b Set.univ).val y = 0
  · simp [hy, zero_pow hm'.ne']
  · rw [mul_inv_cancel₀ (pow_ne_zero _ hy), mul_one]

-- Nonvanishing in the top length for the principal system of a finite injective polynomial
-- normalization.
private theorem top_nonvanishing {n : ℕ} (b : Fin (n + 1) → A)
    [Algebra (MvPolynomial (Fin (n + 1)) k) A] [Module.Finite (MvPolynomial (Fin (n + 1)) k) A]
    (h : Function.Injective (algebraMap (MvPolynomial (Fin (n + 1)) k) A))
    (hb : ∀ i, algebraMap (MvPolynomial (Fin (n + 1)) k) A (X i) = b i) :
    ¬ ExactAt (principals b) n := by
  obtain ⟨d, hd⟩ := monomial_obstruction b h hb
  refine top_class (principals b) _ ?_ _ (not_sum b d hd)
    (fun i ↦ le_iSup (fun j ↦ principals b ({j} : Set (Fin (n + 1)))ᶜ) i) (principals_mono b)
  exact ⟨d, 1, one_mem _, fun y hy ↦ mul_inv_cancel₀ (pow_ne_zero _ hy)⟩

end Nonvanishing
end MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {ι : Type} [Fintype ι]

open MvPolynomial

omit [Fintype ι] in
private theorem top_prod (s : Finset ι) (f : ι → Polynomial R) (d : ι → ℕ)
    (h : ∀ i, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i ∧
      (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    exact ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add (h _) ih.1),
      (Polynomial.coeff_mul_add_eq_of_natDegree_le (h _) ih.1).trans (by rw [ih.2])⟩

private theorem top_monomial (w : ι → Polynomial R) (c : ι → k)
    (hw : ∀ i, (w i).natDegree ≤ 1) (hc : ∀ i, (w i).coeff 1 = algebraMap k R (c i))
    (d : ι →₀ ℕ) (a : k) :
    (aeval w (monomial d a)).natDegree ≤ (∑ i, d i) ∧
      (aeval w (monomial d a)).coeff (∑ i, d i) =
        algebraMap k R (aeval c (monomial d a)) := by
  have hh (i : ι) : (w i ^ d i).natDegree ≤ d i := by
    simpa using Polynomial.natDegree_pow_le_of_le (d i) (hw i)
  have ht := top_prod Finset.univ (fun i ↦ w i ^ d i) d hh
  have he (i : ι) : (w i ^ d i).coeff (d i) = algebraMap k R (c i) ^ d i := by
    simpa [hc] using Polynomial.coeff_pow_of_natDegree_le (m := d i) (hw i)
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Polynomial.algebraMap_apply]
  refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans ht.1, ?_⟩
  rw [Polynomial.coeff_C_mul, ht.2, map_mul, map_prod]
  simp only [he, map_pow]; rfl

private theorem scale_top (p : MvPolynomial ι k) (w : ι → Polynomial R) (c : ι → k)
    (hw : ∀ i, (w i).natDegree ≤ 1) (hc : ∀ i, (w i).coeff 1 = algebraMap k R (c i))
    (n : ℕ) (hn : ∀ d ∈ p.support, ∑ i, d i ≤ n) :
    (aeval w p).natDegree ≤ n ∧ (aeval w p).coeff n =
      algebraMap k R (aeval c (∑ d ∈ p.support, if (∑ i, d i) = n then
        monomial d (p.coeff d) else 0)) := by
  have h (d : ι →₀ ℕ) := top_monomial w c hw hc d (p.coeff d)
  have e := congrArg (aeval w) p.support_sum_monomial_coeff
  rw [map_sum] at e
  rw [← e, Polynomial.finsetSum_coeff, map_sum, map_sum]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ (fun d hd ↦
    (h d).1.trans (hn d hd)), Finset.sum_congr rfl (fun d hd ↦ ?_)⟩
  by_cases he : ∑ i, d i = n
  · rw [ite_eq_left he, ← he]; exact (h d).2
  · rw [ite_eq_right he, map_zero, map_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((h d).1.trans_lt (lt_of_le_of_ne (hn d hd) he))

omit [Fintype ι] in
private theorem direction [Finite ι] [Infinite k] (p : MvPolynomial ι k) (hp : p ≠ 0) (i : ι) :
    ∃ c : ι → k, c i ≠ 0 ∧ ∃ n : ℕ, ∃ a : k, a ≠ 0 ∧
      ∀ (B : Type u) [CommRing B] [Algebra k B] (w : ι → Polynomial B),
      (∀ j, (w j).natDegree ≤ 1) → (∀ j, (w j).coeff 1 = algebraMap k B (c j)) →
      (aeval w p).natDegree ≤ n ∧ (aeval w p).coeff n = algebraMap k B a := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image p.support (fun d ↦ ∑ i, d i)
    (support_nonempty.mpr hp)
  let n := ∑ i, v i
  let t : MvPolynomial ι k := ∑ d ∈ p.support, if (∑ i, d i) = n then monomial d (p.coeff d) else 0
  have ht : t ≠ 0 := by
    intro h
    have he := congrArg (fun q : MvPolynomial ι k ↦ q.coeff v) h
    simp only [t, coeff_sum] at he
    rw [Finset.sum_eq_single_of_mem v hv] at he
    · simp [n, coeff_monomial, mem_support_iff.mp hv] at he
    · intro b _ hb; split <;> simp [coeff_monomial, hb]
  have hex : ∃ c : ι → k, c i ≠ 0 ∧ aeval c t ≠ 0 := by
    by_contra! h
    apply ht
    apply MvPolynomial.funext_set (fun _ ↦ (Set.univ \ {0} : Set k))
      (fun _ ↦ (Set.infinite_univ (α := k)).sdiff (Set.finite_singleton 0))
    intro c hc
    rw [map_zero, ← aeval_eq_eval]
    exact h c (hc i (Set.mem_univ i)).2
  obtain ⟨c, hi, he⟩ := hex
  exact ⟨c, hi, n, _, he, fun _ _ _ w hw hc ↦ scale_top p w c hw hc n hmax⟩

private theorem projection [Infinite k] {n : ℕ} (V : Submodule k R) (x : Fin (n + 1) → R)
    (hx : ∀ i, x i ∈ V) (hgen : Algebra.adjoin k (Set.range x) = ⊤)
    (p : MvPolynomial (Fin (n + 1)) k) (hp : p ≠ 0) (he : aeval x p = 0) :
    ∃ y : Fin n → R, (∀ i, y i ∈ V) ∧ Module.Finite (Algebra.adjoin k (Set.range y)) R := by
  obtain ⟨c, hc, m, a, ha, ht⟩ := direction p hp 0
  let t := (c 0)⁻¹ • x 0
  let y (i : Fin n) := x i.succ - c i.succ • t
  let S := Algebra.adjoin k (Set.range y)
  refine ⟨y, fun i ↦ V.sub_mem (hx _) (V.smul_mem _ (V.smul_mem _ (hx _))), ?_⟩
  have hy (i : Fin (n + 1)) : x i - c i • t ∈ S := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [show c 0 • t = x 0 from smul_inv_smul₀ hc _, sub_self]; exact S.zero_mem
    · exact Algebra.mem_adjoin_of_mem (Set.mem_range_self j)
  let z (i : Fin (n + 1)) : S := ⟨_, hy i⟩
  let w (i : Fin (n + 1)) : Polynomial S :=
    Polynomial.C (z i) + Polynomial.C (algebraMap k S (c i)) * Polynomial.X
  have hw (i : Fin (n + 1)) : (w i).natDegree ≤ 1 := by
    apply Polynomial.natDegree_add_le_of_degree_le (by simp)
    exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  have hw' (i : Fin (n + 1)) : (w i).coeff 1 = algebraMap k S (c i) := by simp [w]
  obtain ⟨hdeg, hco⟩ := ht S w hw hw'
  let e := (Polynomial.aeval (R := S) t).restrictScalars k
  have hw'' (i : Fin (n + 1)) : e (w i) = x i := by
    change Polynomial.aeval t (w i) = x i
    simp only [w, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    change x i - c i • t + algebraMap k R (c i) * t = x i
    rw [← Algebra.smul_def, sub_add_cancel]
  have root : Polynomial.aeval t (aeval w p) = 0 := by
    change (e.comp (aeval w)) p = 0
    rw [comp_aeval, show (fun i ↦ e (w i)) = x from funext hw'']; exact he
  have hi : IsIntegral S t := by
    refine ⟨Polynomial.C (algebraMap k S a⁻¹) * aeval w p,
      Polynomial.monic_of_natDegree_le_of_coeff_eq_one m
        ((Polynomial.natDegree_C_mul_le _ _).trans hdeg) ?_, ?_⟩
    · rw [Polynomial.coeff_C_mul, hco, ← map_mul, inv_mul_cancel₀ ha, map_one]
    · rw [← Polynomial.aeval_def, map_mul, root, mul_zero]
  have hint (i : Fin (n + 1)) : IsIntegral S (x i) := by
    have H := (isIntegral_algebraMap (R := S) (A := R) (x := z i)).add (hi.smul (c i))
    change IsIntegral S (x i - c i • t + c i • t) at H
    rwa [sub_add_cancel] at H
  have : Algebra.IsIntegral S R := by
    constructor
    intro r
    have hr : r ∈ Algebra.adjoin k (Set.range x) := hgen.symm ▸ Algebra.mem_top
    induction hr using Algebra.adjoin_induction with
    | mem u hu => obtain ⟨j, rfl⟩ := hu; exact hint j
    | algebraMap b => exact isIntegral_algebraMap (R := S) (A := R) (x := algebraMap k S b)
    | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
    | mul _ _ _ _ h₁ h₂ => exact h₁.mul h₂
  have hft : Algebra.FiniteType k R := ⟨⟨Set.finite_range x |>.toFinset,
    by simpa using hgen⟩⟩
  have := Algebra.FiniteType.of_restrictScalars_finiteType k S R
  exact Algebra.IsIntegral.finite

-- Linear normalization over an infinite field for a nonzero algebra with the specified finite
-- generating family.
theorem linear_normalization [Infinite k] [Nontrivial R] (V : Submodule k R)
    {n : ℕ} (x : Fin n → R) (hx : ∀ i, x i ∈ V) (hgen : Algebra.adjoin k (Set.range x) = ⊤) :
    ∃ (m : ℕ) (b : Fin m → R), (∀ j, b j ∈ V) ∧ Function.Injective (aeval (R := k) b) ∧
      (aeval (R := k) b).toRingHom.Finite := by
  induction n generalizing R with
  | zero =>
    have hsur := (AlgHom.range_eq_top _).mp
      ((Algebra.adjoin_range_eq_range_aeval k x).symm.trans hgen)
    have he : aeval (R := k) x =
        (Algebra.ofId k R).comp (isEmptyAlgEquiv k (Fin 0)).toAlgHom := by
      ext i; exact Fin.elim0 i
    refine ⟨0, x, hx, ?_, RingHom.Finite.of_surjective _ hsur⟩
    rw [he]; exact (algebraMap k R).injective.comp (isEmptyAlgEquiv k (Fin 0)).injective
  | succ n ih =>
    by_cases h : Function.Injective (aeval (R := k) x)
    · exact ⟨_, x, hx, h, RingHom.Finite.of_surjective _
        ((AlgHom.range_eq_top _).mp ((Algebra.adjoin_range_eq_range_aeval k x).symm.trans hgen))⟩
    obtain ⟨p, hp, hne⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr
      (mt (RingHom.injective_iff_ker_eq_bot (aeval (R := k) x)).mpr h))
    obtain ⟨y, hy, hfin⟩ := projection V x hx hgen p hne hp
    let S := Algebra.adjoin k (Set.range y)
    let z (i : Fin n) : S := ⟨y i, Algebra.mem_adjoin_of_mem (Set.mem_range_self i)⟩
    have hz : Algebra.adjoin k (Set.range z) = ⊤ := by
      apply top_unique
      intro r _
      let T := Algebra.adjoin k (Set.range z)
      have ht : S ≤ T.map S.val := by
        refine Algebra.adjoin_le ?_
        rintro _ ⟨i, rfl⟩
        exact ⟨z i, Algebra.mem_adjoin_of_mem (Set.mem_range_self i), rfl⟩
      obtain ⟨s, hs, hs'⟩ := ht r.property
      exact (show s = r from Subtype.ext hs') ▸ hs
    obtain ⟨m, b, hb, hin, hf⟩ := ih (V.comap S.val.toLinearMap) z hy hz
    refine ⟨m, fun i ↦ S.val (b i), hb, ?_, ?_⟩
    · rw [← comp_aeval]
      exact (show Function.Injective S.val from Subtype.val_injective).comp hin
    · rw [← comp_aeval]
      exact (RingHom.finite_algebraMap.mpr (show Module.Finite S R from hfin)).comp hf

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

universe u
open scoped ENat
open MvPolynomial
variable {k R Y : Type u} [Field k] [CommRing R] [Algebra k R]

-- Krull dimension bound for an algebra finite over a polynomial ring over a field.
omit [Algebra k R] in
private theorem finite_dimension {m : ℕ} [Algebra (MvPolynomial (Fin m) k) R]
    [Module.Finite (MvPolynomial (Fin m) k) R] : ringKrullDim R ≤ (m : WithBot ℕ∞) := by
  let P := MvPolynomial (Fin m) k
  have h : ringKrullDim R ≤ ringKrullDim P := by
    refine Order.krullDim_le_of_strictMono (fun I ↦ ⟨I.asIdeal.under P, inferInstance⟩) ?_
    intro I J hij
    exact Ideal.IsIntegral.under_lt_under (R := P) (show I.asIdeal < J.asIdeal from hij)
  unfold P at h
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_fin] at h
  exact h

-- Rescalability of characters on the specified space of generators.
def Conical (V : Submodule k R) : Prop :=
  ∀ (φ : R →ₐ[k] k) (c : k), ∃ ψ : R →ₐ[k] k, ∀ v ∈ V, ψ v = c * φ v

private theorem fixed_fibre {P : Type u} [CommRing P] [Algebra P R] [Infinite k]
    (x : R) (hx : IsIntegral P x) (f : P →+* k)
    (h : ∀ c : k, ∃ φ : R →ₐ[k] k, φ x = c ∧ φ.toRingHom.comp (algebraMap P R) = f) : False := by
  obtain ⟨p, hp, he⟩ := hx
  apply (hp.map f).ne_zero
  apply Polynomial.funext
  intro c
  obtain ⟨φ, hφ, heq⟩ := h c
  rw [Polynomial.eval_zero, ← hφ, ← heq, Polynomial.eval_map]
  exact (Polynomial.hom_eval₂ p (algebraMap P R) φ.toRingHom x).symm.trans
    ((congrArg φ.toRingHom he).trans (map_zero _))

-- Detection of the vertex by finite normalization coordinates and rescaling of characters, over an
-- infinite field.
theorem detects_vertex [Infinite k] (V : Submodule k R) (hc : Conical V)
    {m : ℕ} (b : Fin m → R) (hb : ∀ i, b i ∈ V)
    [Algebra (MvPolynomial (Fin m) k) R] [Module.Finite (MvPolynomial (Fin m) k) R]
    (ha : algebraMap (MvPolynomial (Fin m) k) R = (aeval b).toRingHom) (φ : R →ₐ[k] k) :
    (∃ v ∈ V, φ v ≠ 0) ↔ ∃ i, φ (b i) ≠ 0 := by
  refine ⟨?_, fun ⟨i, hi⟩ ↦ ⟨_, hb i, hi⟩⟩
  rintro ⟨v, hv, hne⟩
  by_contra! h
  apply fixed_fibre v (Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin m) k) v)
    (aeval (R := k) (0 : Fin m → k)).toRingHom
  intro c
  obtain ⟨ψ, hψ⟩ := hc φ (c / φ v)
  refine ⟨ψ, by rw [hψ v hv, div_mul_cancel₀ c hne], ?_⟩
  rw [ha]
  change (ψ.comp (aeval b)).toRingHom = _
  rw [comp_aeval, show (fun i ↦ ψ (b i)) = 0 from funext fun i ↦ by
    rw [hψ _ (hb i), h, mul_zero]; rfl]

-- Dimension estimate from vanishing above `r` under the cone and principal cover hypotheses, over
-- an algebraically closed field.
private theorem cone_dimension [IsAlgClosed k] {A : Subalgebra k (Y → k)} [Nontrivial A]
    [Algebra.FiniteType k A] (V : Submodule k A) (hc : Conical V) {s : ℕ}
    (x : Fin s → A) (hx : ∀ i, x i ∈ V) (hgen : Algebra.adjoin k (Set.range x) = ⊤)
    {ι : Type} [Fintype ι] [Nonempty ι] (a : ι → A)
    (ha : ∀ φ : A →ₐ[k] k, (∃ i, φ (a i) ≠ 0) ↔ ∃ v ∈ V, φ v ≠ 0)
    (r : ℕ) (hex : ∀ n, r < n → ExactAt (principals a) n) :
    ringKrullDim A ≤ ((r + 1 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨m, b, hb, hin, hf⟩ := linear_normalization V x hx hgen
  by_cases hm : m ≤ r + 1
  · let := (aeval (R := k) b).toRingHom.toAlgebra
    have hfin : Module.Finite (MvPolynomial (Fin m) k) A := hf
    exact (finite_dimension (m := m) (k := k) (R := A)).trans (by exact_mod_cast hm)
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 + 1 := ⟨m - 2, by omega⟩
  let := (aeval (R := k) b).toRingHom.toAlgebra
  have hfin : Module.Finite (MvPolynomial (Fin (n + 2)) k) A := hf
  apply False.elim
  apply top_nonvanishing b hin (fun i ↦ aeval_X b i)
  exact compare_principal a b (fun φ ↦ (ha φ).trans (detects_vertex V hc b hb rfl φ)) n
    (hex _ (by omega))

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

universe u
open scoped ENat nonZeroDivisors
variable {k Z W : Type u} [Field k] {ι : Type} (g : ι → Z → k)

-- The cone algebra of functions generated by the scaled homogeneous coordinates.
def coneRing : Subalgebra k (k × Z → k) :=
  Algebra.adjoin k (Set.range fun i ↦ fun z : k × Z ↦ z.1 * g i z.2)

-- The coordinate indexed by `i` on the cone.
def axis (i : ι) : coneRing g := ⟨_, Algebra.subset_adjoin (Set.mem_range_self i)⟩

-- The scaled coordinate functions generate the whole cone algebra.
theorem generates : Algebra.adjoin k (Set.range (axis g)) = ⊤ := by
  let T := Algebra.adjoin k (Set.range (axis g))
  have h : coneRing g ≤ T.map (coneRing g).val := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact ⟨axis g i, Algebra.subset_adjoin (Set.mem_range_self i), rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y, hy, he⟩ := h x.property
  exact (show y = x from Subtype.ext he) ▸ hy

private theorem rescale (c : k) : ∃ e : coneRing g →ₐ[k] coneRing g,
    ∀ i, e (axis g i) = c • axis g i := by
  let f : coneRing g →ₐ[k] (k × Z → k) :=
    AlgHom.pi fun z ↦ (Pi.evalAlgHom k _ (c * z.1, z.2)).comp (coneRing g).val
  have he (i : ι) : f (axis g i) = (c • axis g i).val := by
    funext z
    change c * z.1 * g i z.2 = c * (z.1 * g i z.2)
    rw [mul_assoc]
  have hf : ∀ x, f x ∈ coneRing g := by
    intro x
    have hx : x ∈ Algebra.adjoin k (Set.range (axis g)) := by rw [generates]; exact Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem u h => obtain ⟨i, rfl⟩ := h; rw [he]; exact (c • axis g i).property
    | algebraMap r => rw [AlgHom.commutes]; exact (coneRing g).algebraMap_mem r
    | add _ _ _ _ hu hv => rw [map_add]; exact add_mem hu hv
    | mul _ _ _ _ hu hv => rw [map_mul]; exact mul_mem hu hv
  exact ⟨f.codRestrict _ hf, fun i ↦ Subtype.ext (he i)⟩

-- The coordinate span of a cone admits rescaling on all characters.
theorem conical_span : Conical (Submodule.span k (Set.range (axis g))) := by
  intro φ c
  obtain ⟨e, he⟩ := rescale g c
  refine ⟨φ.comp e, fun v hv ↦ ?_⟩
  induction hv using Submodule.span_induction with
  | mem x h => obtain ⟨i, rfl⟩ := h; rw [AlgHom.comp_apply, he, map_smul, smul_eq_mul]
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, mul_add]
  | smul a _ _ h => rw [map_smul, h, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]

private theorem orbit (a : coneRing g) (z : Z) :
    ∃ p : Polynomial k, ∀ t, a.val (t, z) = p.eval t := by
  obtain ⟨a, ha⟩ := a
  change a ∈ Algebra.adjoin k (Set.range fun i ↦ fun z : k × Z ↦ z.1 * g i z.2) at ha
  change ∃ p : Polynomial k, ∀ t, a (t, z) = p.eval t
  induction ha using Algebra.adjoin_induction with
  | mem v h =>
    obtain ⟨i, rfl⟩ := h
    exact ⟨Polynomial.X * Polynomial.C (g i z), fun _ ↦ by rw [Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C]⟩
  | algebraMap c => exact ⟨Polynomial.C c, fun _ ↦ (Polynomial.eval_C).symm⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨p, hp⟩ := h₁
    obtain ⟨q, hq⟩ := h₂
    exact ⟨p + q, fun t ↦ by rw [Pi.add_apply, hp, hq, Polynomial.eval_add]⟩
  | mul _ _ _ _ h₁ h₂ =>
    obtain ⟨p, hp⟩ := h₁
    obtain ⟨q, hq⟩ := h₂
    exact ⟨p * q, fun t ↦ by rw [Pi.mul_apply, hp, hq, Polynomial.eval_mul]⟩

private theorem regular_hyperplane [Infinite k] (a : coneRing g)
    (ha : ∀ z, a.val (0, z) = 0) : a - 1 ∈ (coneRing g)⁰ := by
  rw [mem_nonZeroDivisors_iff_right]
  intro b hb
  apply Subtype.ext
  apply funext
  rintro ⟨t, z⟩
  obtain ⟨p, hp⟩ := orbit g a z
  obtain ⟨q, hq⟩ := orbit g b z
  have h : q * (p - 1) = 0 := by
    apply Polynomial.funext
    intro u
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_zero,
      ← hp, ← hq]
    exact congrFun (congrArg Subtype.val hb) (u, z)
  have hne : p - 1 ≠ 0 := by
    intro he
    have hh := hp 0
    rw [ha, sub_eq_zero.mp he, Polynomial.eval_one] at hh
    exact zero_ne_one hh
  rw [hq, (mul_eq_zero.mp h).resolve_right hne, Polynomial.eval_zero]; rfl

-- Pullback to an affine slice of the cone.
private def slice (f : W → Z) : coneRing g →ₐ[k] (W → k) :=
  AlgHom.pi fun w ↦ (Pi.evalAlgHom k _ (1, f w)).comp (coneRing g).val

-- Dimension bound for a nonempty finitely generated cone from exactness above `r` on its
-- coordinate cover, over an algebraically closed field.
private theorem cone_bound [IsAlgClosed k] [Nonempty Z] [Fintype ι] [Nonempty ι]
    (r : ℕ) (hex : ∀ n, r < n → ExactAt (principals (axis g)) n) :
    ringKrullDim (coneRing g) ≤ ((r + 1 : ℕ) : WithBot ℕ∞) := by
  have : Algebra.FiniteType k (coneRing g) :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  let V := Submodule.span k (Set.range (axis g))
  let e := (Fintype.equivFin ι).symm
  let x := axis g ∘ e
  have hx : Set.range x = Set.range (axis g) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨e i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨e.symm i, by simp [x]⟩
  refine cone_dimension V (conical_span g) x (fun i ↦ Submodule.subset_span
    (Set.mem_range_self (e i))) (by rw [hx, generates]) (axis g) ?_ r hex
  intro φ
  constructor
  · rintro ⟨i, hi⟩; exact ⟨_, Submodule.subset_span (Set.mem_range_self i), hi⟩
  · rintro ⟨x, hx, hne⟩
    by_contra! h
    have hle : V ≤ φ.toLinearMap.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩; exact h i
    exact hne (hle hx)

-- Krull dimension bound for a slice cut out by a normalized coordinate, from exactness above `r` on
-- the coordinate cover over an algebraically closed field.
private theorem slice_dimension [IsAlgClosed k] [Nonempty Z] [Fintype ι] [Nonempty ι]
    (f : W → Z) (a : coneRing g) (ha : ∀ z, a.val (0, z) = 0) (hu : slice g f a = 1)
    (r : ℕ) (hex : ∀ n, r < n → ExactAt (principals (axis g)) n) (d : ℕ)
    (hd : (d : WithBot ℕ∞) ≤ ringKrullDim (slice g f).range) : d ≤ r := by
  have hz : (slice g f).rangeRestrict (a - 1) = 0 := by
    apply Subtype.ext; change slice g f (a - 1) = 0; rw [map_sub, hu, map_one, sub_self]
  have h := ringKrullDim_succ_le_of_surjective (slice g f).rangeRestrict.toRingHom
    (slice g f).rangeRestrict_surjective (regular_hyperplane g a ha) hz
  have hh : (d : WithBot ℕ∞) + 1 ≤ ((r + 1 : ℕ) : WithBot ℕ∞) :=
    (add_le_add_left hd 1).trans (h.trans (cone_bound g r hex))
  have h' : d + 1 ≤ r + 1 := by exact_mod_cast hh
  omega

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open Module Cover
open scoped ENat
universe u
variable {k U V Z W : Type u} [Field k] [AddCommGroup U] [Module k U] [Module.Finite k U]
  [AddCommGroup V] [Module k V] [Module.Finite k V]

-- The chosen basis maps indexing the maximal minors of a matrix from `U` to `V`.
def columnSet (k U V : Type u) [Field k] [AddCommGroup U] [Module k U] [Module.Finite k U]
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    (a : Fin (finrank k V) → Fin (finrank k U)) : V →ₗ[k] U :=
  (Module.finBasis k V).constr k (fun i ↦ Module.finBasis k U (a i))

-- Maximal minors, over arbitrary framed quotients.
def minors (p : Z → U →ₗ[k] V) (a : Fin (finrank k V) → Fin (finrank k U)) (z : Z) : k :=
  LinearMap.det (p z ∘ₗ columnSet k U V a)

-- Expansion of an arbitrary maximal minor in the fixed basis minors.
theorem minor_expansion (p : U →ₗ[k] V) (g : V →ₗ[k] U) :
    LinearMap.det (p ∘ₗ g) = ∑ a : Fin (finrank k V) → Fin (finrank k U),
      (∏ i, (Module.finBasis k U).repr (g (Module.finBasis k V i)) (a i)) *
        LinearMap.det (p ∘ₗ columnSet k U V a) := by
  let b := Module.finBasis k U
  let c := Module.finBasis k V
  let w (i : Fin (finrank k V)) (j : Fin (finrank k U)) := b.repr (g (c i)) j • p (b j)
  have hw : (p ∘ₗ g) ∘ c = fun i ↦ ∑ j, w i j := by
    funext i
    have h := congrArg p (b.sum_repr (g (c i)))
    rw [map_sum] at h
    simpa only [w, map_smul, Function.comp_apply, LinearMap.comp_apply] using h.symm
  have he (f : V →ₗ[k] V) : LinearMap.det f = c.det.toMultilinearMap (f ∘ c) := by
    change _ = c.det (f ∘ c)
    rw [Basis.det_comp, Basis.det_self, mul_one]
  rw [he, hw, MultilinearMap.map_sum _ w]
  refine Finset.sum_congr rfl (fun a _ ↦ ?_)
  rw [he]
  have hz : (p ∘ₗ columnSet k U V a) ∘ c = fun i ↦ p (b (a i)) := by
    funext i; simp [c, b, columnSet]
  rw [hz]
  exact c.det.map_smul_univ (fun i ↦ b.repr (g (c i)) (a i)) (fun i ↦ p (b (a i)))

-- Expansion of determinant functions in the fixed basis minors.
theorem minor_mem (p : Z → U →ₗ[k] V) (g : V →ₗ[k] U) :
    (fun z : k × Z ↦ z.1 * LinearMap.det (p z.2 ∘ₗ g)) ∈ coneRing (minors p) := by
  let C := coneRing (minors p)
  let r (a : Fin (finrank k V) → Fin (finrank k U)) :=
    ∏ i, (Module.finBasis k U).repr (g (Module.finBasis k V i)) (a i)
  have he : (fun z : k × Z ↦ z.1 * LinearMap.det (p z.2 ∘ₗ g)) =
      ∑ a, r a • (axis (minors p) a).val := by
    funext z
    rw [minor_expansion, Finset.mul_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun a _ ↦ ?_)
    exact mul_left_comm z.1 (r a) _
  rw [he]
  exact C.sum_mem fun a _ ↦ C.smul_mem (axis (minors p) a).property _

-- The determinant of the specified columns as an element of the cone ring.
def minor (p : Z → U →ₗ[k] V) (g : V →ₗ[k] U) : coneRing (minors p) := ⟨_, minor_mem p g⟩

-- Generation of the normalized chart coordinates by restricted minors.
private theorem minor_slice (p : Z → U →ₗ[k] V) (f : W → Z) (g : V →ₗ[k] U)
    (hs : ∀ w, p (f w) ∘ₗ g = LinearMap.id) :
    (slice (minors p) f).range =
      Algebra.adjoin k {a | ∃ x : U, ∃ l : V →ₗ[k] k, a = fun w ↦ l (p (f w) x)} := by
  let S := Algebra.adjoin k {a | ∃ x : U, ∃ l : V →ₗ[k] k, a = fun w ↦ l (p (f w) x)}
  let F := slice (minors p) f
  have hp : Regular S (fun w ↦ p (f w)) := fun x l ↦ Algebra.subset_adjoin ⟨x, l, rfl⟩
  have hev (u : V →ₗ[k] U) (w : W) : F (minor p u) w = LinearMap.det (p (f w) ∘ₗ u) :=
    one_mul _
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have h : x ∈ Algebra.adjoin k (Set.range (axis (minors p))) := by
      rw [Cover.generates]; exact Algebra.mem_top
    change F x ∈ S
    induction h using Algebra.adjoin_induction with
    | mem a h =>
      obtain ⟨i, rfl⟩ := h
      have he : F (axis (minors p) i) = fun w ↦ LinearMap.det (p (f w) ∘ₗ columnSet k U V i) :=
        funext (hev _)
      rw [he]; exact (hp.comp (Regular.const S _)).det
    | algebraMap r => rw [AlgHom.commutes]; exact S.algebraMap_mem _
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | mul _ _ _ _ h₁ h₂ => rw [map_mul]; exact mul_mem h₁ h₂
  · apply Algebra.adjoin_le
    rintro _ ⟨x, l, rfl⟩
    refine ⟨minor p (g + l.smulRight x) - 1, ?_⟩
    change F (_ - 1) = _
    rw [map_sub, map_one]
    funext w
    have h : p (f w) ∘ₗ (g + l.smulRight x) = LinearMap.transvection l (p (f w) x) := by
      rw [LinearMap.comp_add, hs]; ext; simp [LinearMap.transvection.apply]
    rw [Pi.sub_apply, hev, h, LinearMap.transvection.det, Pi.one_apply]; ring

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open Module Cover
open scoped ENat
universe u
variable {k E : Type u} [Field k] [AddCommGroup E] [Module k E]
  (Y : Set (Submodule k E)) (M D : Submodule k E)

-- All frames for codimension-`dim D` quotients with kernel in the given locus.
def QuotientFrames := {p : M →ₗ[k] D | Function.Surjective p ∧ plane p ∈ Y}

-- The universal framed quotient.
def quotientFamily (p : QuotientFrames Y M D) : M →ₗ[k] D := p.val

variable [Module.Finite k M] [Module.Finite k D]

-- Exactness of the Plücker coordinate cover above degree `q`, on the cone of `Y`.
def Vanishing (q : ℕ) : Prop :=
  ∀ n, q < n → ExactAt (principals (axis (minors (quotientFamily Y M D)))) n

-- Dimension bound for a graph chart with `D ≤ M` from `Vanishing` on the Plücker cone, over an
-- algebraically closed field.
theorem chart_bound [IsAlgClosed k] (hD : D ≤ M) (d q : ℕ) (h : Large Y M D d)
    (hv : Vanishing Y M D q) : d ≤ q := by
  classical
  let g : D →ₗ[k] M := Submodule.inclusion hD
  have split (p : Projections Y M D) : p.val ∘ₗ g = LinearMap.id := by
    ext x; exact congrArg Subtype.val (p.property.1 (g x) x rfl)
  let f : Projections Y M D → QuotientFrames Y M D := fun p ↦
    ⟨p.val, fun x ↦ ⟨g x, LinearMap.congr_fun (split p) x⟩, p.property.2⟩
  have hne : Nonempty (Projections Y M D) := by
    by_contra! hn
    have ht : Subsingleton (chartRing Y M D) := inferInstance
    have hh : (d : WithBot ℕ∞) ≤ ringKrullDim (chartRing Y M D) := h
    rw [ringKrullDim_eq_bot_of_subsingleton] at hh
    exact WithBot.coe_ne_bot (show ((d : ℕ∞) : WithBot ℕ∞) = ⊥ from le_bot_iff.mp hh)
  have : Nonempty (QuotientFrames Y M D) := hne.map f
  have : Nonempty (Fin (finrank k D) → Fin (finrank k M)) :=
    ⟨Fin.castLE (Submodule.finrank_mono hD)⟩
  let p := quotientFamily Y M D
  have he : (slice (minors p) f).range = chartRing Y M D := minor_slice p f g split
  have hs : slice (minors p) f (minor p g) = 1 := by
    funext w
    change 1 * LinearMap.det (w.val ∘ₗ g) = (1 : k)
    rw [split, LinearMap.det_id, one_mul]
  exact slice_dimension (minors p) f (minor p g) (fun _ ↦ zero_mul _) hs q hv d
    (by rw [he]; exact h)

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal
