/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal.PerField

/-!
# Van der Waerden's conjecture: polynomials of large index modulo a prime

In degrees four and five, a trace-zero monic polynomial modulo a prime `ℓ > n` with index at least
`w ≥ 2` is determined, up to six choices, by its coefficients of degrees `w` to `n - 2`; and the
count of integer polynomials in a box with such reductions.

M. Bhargava, "Galois groups of random integer polynomials and van der Waerden's Conjecture",
Annals of Mathematics 201 (2025), no. 2.

This proof uses ideas from the works above and makes no claim of independence or priority.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal

open Function Polynomial Filter

noncomputable section

attribute [local instance] algClosureK algClosedK normalK galoisK splitK

open scoped Pointwise ComplexConjugate
open MulAction

variable {a b n H : ℕ} {g : Fin a → K[X]} {p : ℤ[X]}
variable {t : ℕ}
variable {p' : ℤ[X]} {g' : Fin a → K[X]}

open NumberField
open scoped NumberField

attribute [local instance] nf galL

attribute [local instance] field_nf

section FourFive

open scoped NNReal IntermediateField
/-- Monic polynomials of degree `n` with trace zero whose coefficients of degrees `w` to `n - 2`
are prescribed by `t`. -/
def topFibre (F : Type) [Field F] (n w : ℕ) (t : ℕ → F) : Set F[X] :=
  {f | f.Monic ∧ f.natDegree = n ∧ f.coeff (n - 1) = 0 ∧
    ∀ i, w ≤ i → i < n - 1 → f.coeff i = t i}

/-- A monic polynomial of degree two, written out. -/
private lemma monic_two_eq {F : Type} [Field F] {q : F[X]} (hq : q.Monic) (hd : q.natDegree = 2) :
    q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
  conv_lhs => rw [hq.as_sum, hd]
  simp [Finset.sum_range_succ]
  ring

/-- A monic polynomial of degree one, written out. -/
private lemma monic_one_eq {F : Type} [Field F] {q : F[X]} (hq : q.Monic) (hd : q.natDegree = 1) :
    q = X + C (q.coeff 0) := hq.eq_X_add_C hd

/-- Over a field of characteristic neither 2 nor 3, a monic singular quartic of trace zero is
determined, up to three choices, by its coefficient of degree two. -/
lemma singular_fibre_four {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) (t : ℕ → F) :
    (singular 4 F ∩ topFibre F 4 2 t).Finite ∧ (singular 4 F ∩ topFibre F 4 2 t).ncard ≤ 3 := by
  classical
  -- the two shapes
  let fA : F[X] := (X ^ 2 + C (t 2 / 2)) ^ 2
  let fB : F → F[X] := fun a ↦ (X + C a) ^ 3 * (X + C (-3 * a))
  let P : F[X] := C 6 * X ^ 2 + C (t 2)
  have h6 : (6 : F) ≠ 0 := by
    have : (6 : F) = 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h2 h3
  have hP0 : P ≠ 0 := by
    intro h
    have := congrArg (fun g : F[X] ↦ g.coeff 2) h
    exact h6 (by simpa [P, coeff_X_pow] using this)
  have hsub : singular 4 F ∩ topFibre F 4 2 t ⊆
      {fA} ∪ fB '' (P.roots.toFinset : Set F) := by
    rintro f ⟨⟨hf, hd, q, hq, hcase⟩, ⟨-, -, h3c, htop⟩⟩
    have h2c : f.coeff 2 = t 2 := htop 2 le_rfl (by norm_num)
    have h3c' : f.coeff 3 = 0 := h3c
    rcases hcase with ⟨hq2, ⟨r, hr⟩⟩ | ⟨hq1, ⟨r, hr⟩⟩
    · -- f = q ^ 2 * r with q of degree two
      have hrm : r.Monic := (hq.pow 2).of_mul_monic_left (hr ▸ hf)
      have hdeg : 2 * q.natDegree + r.natDegree = 4 := by
        rw [← hd, hr, (hq.pow 2).natDegree_mul hrm, natDegree_pow]
      have hqd : q.natDegree = 2 := by omega
      have hrd : r.natDegree = 0 := by omega
      have hr1 : r = 1 := eq_one_of_monic_natDegree_zero hrm hrd
      set a := q.coeff 1
      set b := q.coeff 0
      have hqe : q = X ^ 2 + C a * X + C b := monic_two_eq hq hqd
      have hfe : f = X ^ 4 + C (2 * a) * X ^ 3 + C (a ^ 2 + 2 * b) * X ^ 2 +
          C (2 * a * b) * X + C (b ^ 2) := by
        rw [hr, hr1, mul_one, hqe]
        simp only [map_add, map_mul, map_pow, map_ofNat]
        ring
      have ha : a = 0 := by
        have := h3c'; rw [hfe] at this
        simp only [coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C] at this
        norm_num at this
        exact this.resolve_left h2
      have e2 : a ^ 2 + 2 * b = t 2 := by
        have := h2c; rw [hfe] at this
        simp only [coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C] at this
        norm_num at this
        linear_combination this
      have hb : b = t 2 / 2 := by
        rw [ha] at e2
        field_simp
        linear_combination e2
      left
      rw [Set.mem_singleton_iff, hr, hr1, mul_one, hqe, ha, hb]
      simp [fA]
    · -- f = q ^ 3 * r with q of degree one
      have hrm : r.Monic := (hq.pow 3).of_mul_monic_left (hr ▸ hf)
      have hdeg : 3 * q.natDegree + r.natDegree = 4 := by
        rw [← hd, hr, (hq.pow 3).natDegree_mul hrm, natDegree_pow]
      have hrd : r.natDegree = 1 := by omega
      set a := q.coeff 0
      set e := r.coeff 0
      have hqe : q = X + C a := monic_one_eq hq hq1
      have hre : r = X + C e := monic_one_eq hrm hrd
      have hfe : f = X ^ 4 + C (3 * a + e) * X ^ 3 + C (3 * a ^ 2 + 3 * a * e) * X ^ 2 +
          C (a ^ 3 + 3 * a ^ 2 * e) * X + C (a ^ 3 * e) := by
        rw [hr, hqe, hre]
        simp only [map_add, map_mul, map_pow, map_ofNat]
        ring
      have e3 : 3 * a + e = 0 := by
        have := h3c'; rw [hfe] at this
        simp only [coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C] at this
        norm_num at this
        linear_combination this
      have e2 : 3 * a ^ 2 + 3 * a * e = t 2 := by
        have := h2c; rw [hfe] at this
        simp only [coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C] at this
        norm_num at this
        linear_combination this
      have he : e = -3 * a := by linear_combination e3
      right
      refine ⟨a, ?_, ?_⟩
      · rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP0]
        simp only [P, IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X]
        rw [he] at e2
        linear_combination (-1 : F) * e2
      · change (X + C a) ^ 3 * (X + C (-3 * a)) = f
        rw [hr, hqe, hre, he]
  refine ⟨(Set.finite_singleton _).union ((Finset.finite_toSet _).image _) |>.subset hsub, ?_⟩
  have hfin : ({fA} ∪ fB '' (P.roots.toFinset : Set F)).Finite :=
    (Set.finite_singleton _).union ((Finset.finite_toSet _).image _)
  refine (Set.ncard_le_ncard hsub hfin).trans ?_
  refine (Set.ncard_union_le _ _).trans ?_
  rw [Set.ncard_singleton]
  have h1 : (fB '' (P.roots.toFinset : Set F)).ncard ≤ 2 := by
    refine (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine (Multiset.toFinset_card_le _).trans ((card_roots' P).trans ?_)
    have : P.natDegree ≤ 2 := by
      simp only [P]
      compute_degree!
    exact this
  omega

/-- Over a field of characteristic neither 2 nor 5, a monic singular quintic of trace zero is
determined, up to six choices, by its coefficients of degrees two and three. -/
lemma singular_fibre_five {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    (h5 : (5 : F) ≠ 0) (t : ℕ → F) :
    (singular 5 F ∩ topFibre F 5 2 t).Finite ∧ (singular 5 F ∩ topFibre F 5 2 t).ncard ≤ 6 := by
  classical
  let fA : F → F[X] := fun a ↦
    (X ^ 2 + C a * X + C ((t 3 + 3 * a ^ 2) / 2)) ^ 2 * (X + C (-2 * a))
  let fB : F → F[X] := fun a ↦ (X + C a) ^ 3 * (X ^ 2 + C (-3 * a) * X + C (t 3 + 6 * a ^ 2))
  let PA : F[X] := C 5 * X ^ 3 + C (t 3) * X + C (t 2)
  let PB : F[X] := C 10 * X ^ 3 + C (3 * t 3) * X - C (t 2)
  have h10 : (10 : F) ≠ 0 := by
    have : (10 : F) = 2 * 5 := by norm_num
    rw [this]; exact mul_ne_zero h2 h5
  have hPA : PA ≠ 0 := by
    intro h
    have := congrArg (fun g : F[X] ↦ g.coeff 3) h
    exact h5 (by simpa [PA, coeff_X_pow] using this)
  have hPB : PB ≠ 0 := by
    intro h
    have := congrArg (fun g : F[X] ↦ g.coeff 3) h
    exact h10 (by simpa [PB, coeff_X_pow] using this)
  have hsub : singular 5 F ∩ topFibre F 5 2 t ⊆
      fA '' (PA.roots.toFinset : Set F) ∪ fB '' (PB.roots.toFinset : Set F) := by
    rintro f ⟨⟨hf, hd, q, hq, hcase⟩, ⟨-, -, h4c, htop⟩⟩
    have h2c : f.coeff 2 = t 2 := htop 2 le_rfl (by norm_num)
    have h3c : f.coeff 3 = t 3 := htop 3 (by norm_num) (by norm_num)
    have h4c' : f.coeff 4 = 0 := h4c
    rcases hcase with ⟨hq2, ⟨r, hr⟩⟩ | ⟨hq1, ⟨r, hr⟩⟩
    · have hrm : r.Monic := (hq.pow 2).of_mul_monic_left (hr ▸ hf)
      have hdeg : 2 * q.natDegree + r.natDegree = 5 := by
        rw [← hd, hr, (hq.pow 2).natDegree_mul hrm, natDegree_pow]
      have hqd : q.natDegree = 2 := by omega
      have hrd : r.natDegree = 1 := by omega
      set a := q.coeff 1
      set b := q.coeff 0
      set e := r.coeff 0
      have hqe : q = X ^ 2 + C a * X + C b := monic_two_eq hq hqd
      have hre : r = X + C e := monic_one_eq hrm hrd
      have hfe : f = X ^ 5 + C (2 * a + e) * X ^ 4 + C (a ^ 2 + 2 * b + 2 * a * e) * X ^ 3 +
          C (2 * a * b + a ^ 2 * e + 2 * b * e) * X ^ 2 + C (b ^ 2 + 2 * a * b * e) * X +
          C (b ^ 2 * e) := by
        rw [hr, hqe, hre]
        simp only [map_add, map_mul, map_pow, map_ofNat]
        ring
      have e4 : 2 * a + e = 0 := by
        have := h4c'; rw [hfe] at this
        simp only [coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C] at this
        norm_num at this
        linear_combination this
      have e3 : a ^ 2 + 2 * b + 2 * a * e = t 3 := by
        have := h3c; rw [hfe] at this
        simp only [coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C] at this
        norm_num at this
        linear_combination this
      have e2 : 2 * a * b + a ^ 2 * e + 2 * b * e = t 2 := by
        have := h2c; rw [hfe] at this
        simp only [coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C] at this
        norm_num at this
        linear_combination this
      have he : e = -2 * a := by linear_combination e4
      have hb : b = (t 3 + 3 * a ^ 2) / 2 := by
        rw [he] at e3
        field_simp
        linear_combination e3
      left
      refine ⟨a, ?_, ?_⟩
      · rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hPA]
        simp only [PA, IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X]
        rw [he, hb] at e2
        field_simp at e2
        linear_combination (-1 : F) * e2
      · change (X ^ 2 + C a * X + C ((t 3 + 3 * a ^ 2) / 2)) ^ 2 * (X + C (-2 * a)) = f
        rw [hr, hqe, hre, ← hb, ← he]
    · have hrm : r.Monic := (hq.pow 3).of_mul_monic_left (hr ▸ hf)
      have hdeg : 3 * q.natDegree + r.natDegree = 5 := by
        rw [← hd, hr, (hq.pow 3).natDegree_mul hrm, natDegree_pow]
      have hrd : r.natDegree = 2 := by omega
      set a := q.coeff 0
      set b := r.coeff 1
      set c := r.coeff 0
      have hqe : q = X + C a := monic_one_eq hq hq1
      have hre : r = X ^ 2 + C b * X + C c := monic_two_eq hrm hrd
      have hfe : f = X ^ 5 + C (b + 3 * a) * X ^ 4 + C (c + 3 * a * b + 3 * a ^ 2) * X ^ 3 +
          C (3 * a * c + 3 * a ^ 2 * b + a ^ 3) * X ^ 2 + C (3 * a ^ 2 * c + a ^ 3 * b) * X +
          C (a ^ 3 * c) := by
        rw [hr, hqe, hre]
        simp only [map_add, map_mul, map_pow, map_ofNat]
        ring
      have e4 : b + 3 * a = 0 := by
        have := h4c'; rw [hfe] at this
        simp only [coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C] at this
        norm_num at this
        linear_combination this
      have e3 : c + 3 * a * b + 3 * a ^ 2 = t 3 := by
        have := h3c; rw [hfe] at this
        simp only [coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C] at this
        norm_num at this
        linear_combination this
      have e2 : 3 * a * c + 3 * a ^ 2 * b + a ^ 3 = t 2 := by
        have := h2c; rw [hfe] at this
        simp only [coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C] at this
        norm_num at this
        linear_combination this
      have hb : b = -3 * a := by linear_combination e4
      have hc : c = t 3 + 6 * a ^ 2 := by rw [hb] at e3; linear_combination e3
      right
      refine ⟨a, ?_, ?_⟩
      · rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hPB]
        simp only [PB, IsRoot, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
        rw [hb, hc] at e2
        linear_combination e2
      · change (X + C a) ^ 3 * (X ^ 2 + C (-3 * a) * X + C (t 3 + 6 * a ^ 2)) = f
        rw [hr, hqe, hre, ← hb, ← hc]
  have hfin : (fA '' (PA.roots.toFinset : Set F) ∪ fB '' (PB.roots.toFinset : Set F)).Finite :=
    ((Finset.finite_toSet _).image _).union ((Finset.finite_toSet _).image _)
  refine ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans ?_⟩
  refine (Set.ncard_union_le _ _).trans ?_
  have hA : (fA '' (PA.roots.toFinset : Set F)).ncard ≤ 3 := by
    refine (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine (Multiset.toFinset_card_le _).trans ((card_roots' PA).trans ?_)
    simp only [PA]
    compute_degree!
  have hB : (fB '' (PB.roots.toFinset : Set F)).ncard ≤ 3 := by
    refine (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine (Multiset.toFinset_card_le _).trans ((card_roots' PB).trans ?_)
    simp only [PB]
    compute_degree!
  omega

/-- For `n ≥ 3` and prime `ℓ > n`, a monic polynomial over `ZMod ℓ` of degree `n` with trace zero
and index at least `n - 1` is `X ^ n`. -/
private lemma extreme_reduced {n : ℕ} (hn : 3 ≤ n) {ℓ : ℕ} [hl : Fact ℓ.Prime] (hℓ : n < ℓ)
    {f : (ZMod ℓ)[X]} (hf : f.Monic) (hfd : f.natDegree = n) (h₀ : f.coeff (n - 1) = 0)
    (hi : n - 1 ≤ gi f) : f = X ^ n := by
  classical
  have h₁ : f.coeff n = 1 := hfd ▸ hf.coeff_natDegree
  have hc' : (derivative f).coeff (n - 1) = n := by
    rw [coeff_derivative, ← Nat.cast_succ, Nat.sub_add_cancel (by omega),
      show (n - 1).succ = n by omega, h₁, one_mul]
  have hnp : (n : ZMod ℓ) ≠ 0 := fun h ↦ (Nat.not_dvd_of_pos_of_lt (by omega) hℓ)
    ((CharP.cast_eq_zero_iff _ _ n).mp h)
  have hne : derivative f ≠ 0 := by intro he; rw [he, coeff_zero] at hc'; exact hnp hc'.symm
  let d := EuclideanDomain.gcd f (derivative f)
  have hd₁ : d ∣ f := EuclideanDomain.gcd_dvd_left _ _
  have hd₂ : d ∣ derivative f := EuclideanDomain.gcd_dvd_right _ _
  have he : gi f = d.natDegree := rfl
  have hle := natDegree_le_of_dvd hd₂ hne
  have hder := natDegree_derivative_le f
  have hde : d.natDegree = n - 1 := by omega
  let v := C (n : ZMod ℓ) * f - X * derivative f
  have hv (j : ℕ) : v.coeff j = ((n : ZMod ℓ) - j) * f.coeff j := by
    rw [show v = _ from rfl, coeff_sub, coeff_C_mul]
    cases j with
    | zero => simp
    | succ j => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]; ring
  have hz : v = 0 := by
    by_contra h
    have hvd : d ∣ v := dvd_sub (dvd_mul_of_dvd_right hd₁ _) (dvd_mul_of_dvd_right hd₂ _)
    have hj := natDegree_le_of_dvd hvd h
    apply leadingCoeff_ne_zero.mpr h
    rw [leadingCoeff, hv]
    rcases lt_trichotomy v.natDegree n with hlt | he | hgt
    · rw [show v.natDegree = n - 1 by omega, h₀, mul_zero]
    · rw [he, sub_self, zero_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (hfd.trans_lt hgt), mul_zero]
  have hcoef : ∀ i < n, f.coeff i = 0 := by
    intro i hi
    have h := hv i
    rw [hz, coeff_zero] at h
    have ha : (n : ZMod ℓ) - i ≠ 0 := by
      rw [← Nat.cast_sub hi.le]
      exact fun h ↦ (Nat.not_dvd_of_pos_of_lt (by omega) (by omega : n - i < ℓ))
        ((CharP.cast_eq_zero_iff (ZMod ℓ) ℓ _).mp h)
    exact (mul_eq_zero.mp h.symm).resolve_left ha
  ext i
  rw [coeff_X_pow]
  rcases lt_trichotomy i n with h | rfl | h
  · rw [hcoef i h, ite_eq_right (by omega)]
  · rw [h₁, ite_eq_left rfl]
  · rw [coeff_eq_zero_of_natDegree_lt (hfd ▸ h), ite_eq_right (by omega)]

/-- For `n ≥ 3` and prime `ℓ > n`, the monic trace-zero fibre of index at least `n - 1` has at
most one element. -/
lemma fibre_extreme {n : ℕ} (hn : 3 ≤ n) {ℓ : ℕ} [hl : Fact ℓ.Prime] (hℓ : n < ℓ)
    (t : ℕ → ZMod ℓ) :
    (topFibre (ZMod ℓ) n (n - 1) t ∩ {f | n - 1 ≤ gi f}).Finite ∧
    (topFibre (ZMod ℓ) n (n - 1) t ∩ {f | n - 1 ≤ gi f}).ncard ≤ 1 := by
  have hsub : topFibre (ZMod ℓ) n (n - 1) t ∩ {f | n - 1 ≤ gi f} ⊆ {X ^ n} := by
    rintro f ⟨⟨hf, hd, h0, -⟩, hi⟩
    exact extreme_reduced hn hℓ hf hd h0 hi
  exact ⟨(Set.finite_singleton _).subset hsub,
    (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (Set.ncard_singleton _).le⟩

/-- For prime `ℓ > 5`, at most five monic trace-zero quintics over `ZMod ℓ` of index at least
three have a prescribed cubic coefficient. -/
lemma fibre_three_five {ℓ : ℕ} [hl : Fact ℓ.Prime] (hℓ : 5 < ℓ) (t : ℕ → ZMod ℓ) :
    (topFibre (ZMod ℓ) 5 3 t ∩ {f | 3 ≤ gi f}).Finite ∧
    (topFibre (ZMod ℓ) 5 3 t ∩ {f | 3 ≤ gi f}).ncard ≤ 5 := by
  classical
  let φ := algebraMap (ZMod ℓ) (Cl ℓ)
  have hc : ∀ m : ℕ, 0 < m → m < ℓ → (m : Cl ℓ) ≠ 0 := by
    intro m hm hml h
    have h' : φ (m : ZMod ℓ) = 0 := by rw [map_natCast]; exact h
    have h'' : (m : ZMod ℓ) = 0 := φ.injective (by rw [h', map_zero])
    exact Nat.not_dvd_of_pos_of_lt hm hml ((CharP.cast_eq_zero_iff (ZMod ℓ) ℓ m).mp h'')
  have h2 : (2 : Cl ℓ) ≠ 0 := by exact_mod_cast hc 2 (by norm_num) (by omega)
  have h5 : (5 : Cl ℓ) ≠ 0 := by exact_mod_cast hc 5 (by norm_num) (by omega)
  have h10 : (10 : Cl ℓ) ≠ 0 := by
    have : (10 : Cl ℓ) = 2 * 5 := by norm_num
    rw [this]; exact mul_ne_zero h2 h5
  have h15 : (15 : Cl ℓ) ≠ 0 := by
    have h3 : (3 : Cl ℓ) ≠ 0 := by exact_mod_cast hc 3 (by norm_num) (by omega)
    have : (15 : Cl ℓ) = 3 * 5 := by norm_num
    rw [this]; exact mul_ne_zero h3 h5
  set τ : Cl ℓ := φ (t 3) with hτ
  let M1 : Cl ℓ → Multiset (Cl ℓ) := fun u ↦ 4 • {u} + {-4 * u}
  let M2 : Cl ℓ → Multiset (Cl ℓ) := fun u ↦ 3 • {u} + 2 • {-3 * u / 2}
  let P1 : (Cl ℓ)[X] := C 10 * X ^ 2 + C τ
  let P2 : (Cl ℓ)[X] := C 15 * X ^ 2 + C (4 * τ)
  have hP1 : P1 ≠ 0 := by
    intro h
    have := congrArg (fun g : (Cl ℓ)[X] ↦ g.coeff 2) h
    exact h10 (by simpa [P1, coeff_X_pow] using this)
  have hP2 : P2 ≠ 0 := by
    intro h
    have := congrArg (fun g : (Cl ℓ)[X] ↦ g.coeff 2) h
    exact h15 (by simpa [P2, coeff_X_pow] using this)
  let T : Set (Multiset (Cl ℓ)) := {5 • {0}} ∪ M1 '' (P1.roots.toFinset : Set (Cl ℓ)) ∪
    M2 '' (P2.roots.toFinset : Set (Cl ℓ))
  have hT : T.Finite := ((Set.finite_singleton _).union ((Finset.finite_toSet _).image _)).union
    ((Finset.finite_toSet _).image _)
  have hTc : T.ncard ≤ 5 := by
    have h1 : (M1 '' (P1.roots.toFinset : Set (Cl ℓ))).ncard ≤ 2 := by
      refine (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_
      rw [Set.ncard_coe_finset]
      refine (Multiset.toFinset_card_le _).trans ((card_roots' P1).trans ?_)
      simp only [P1]; compute_degree!
    have h2' : (M2 '' (P2.roots.toFinset : Set (Cl ℓ))).ncard ≤ 2 := by
      refine (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_
      rw [Set.ncard_coe_finset]
      refine (Multiset.toFinset_card_le _).trans ((card_roots' P2).trans ?_)
      simp only [P2]; compute_degree!
    refine (Set.ncard_union_le _ _).trans ?_
    have := (Set.ncard_union_le ({5 • {0}} : Set (Multiset (Cl ℓ)))
      (M1 '' (P1.roots.toFinset : Set (Cl ℓ))))
    rw [Set.ncard_singleton] at this
    omega
  have hsub : ∀ f ∈ topFibre (ZMod ℓ) 5 3 t ∩ {f | 3 ≤ gi f}, rr f ∈ T := by
    rintro f ⟨⟨hf, hd, h4, htop⟩, hi⟩
    have h3c : f.coeff 3 = t 3 := htop 3 le_rfl (by norm_num)
    have h4c : f.coeff 4 = 0 := h4
    -- at most two distinct roots
    let g := normalize (EuclideanDomain.gcd f (derivative f))
    have hdiv : g ∣ f := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left _ _)
    have hgm : g.Monic := monic_normalize (ne_zero_of_dvd_ne_zero hf.ne_zero
      (EuclideanDomain.gcd_dvd_left _ _))
    obtain ⟨q, hfq⟩ := hdiv
    have hqm := hgm.of_mul_monic_left (hfq ▸ hf)
    have hg' : g ∣ derivative f := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _)
    have hdg : g.natDegree = gi f := natDegree_normalize
    have hi' : 3 ≤ gi f := hi
    have hdq : q.natDegree ≤ 2 := by
      have h5 := hd
      rw [hfq, hgm.natDegree_mul hqm, hdg] at h5
      omega
    have hle := squarefree_part_roots (by norm_num : 3 ≤ 5) hℓ hf hd hfq hg'
    set M := rr f with hM
    have hMc : M.card = 5 := by rw [hM, rr_card hf, hd]
    have hsupp : M.toFinset.card ≤ 2 := by
      have hs : M.toFinset ⊆ (rr q).toFinset := by
        intro x hx
        rw [Multiset.mem_toFinset] at hx ⊢
        exact Multiset.mem_of_mem_nsmul (Multiset.mem_of_le hle hx)
      refine (Finset.card_le_card hs).trans ((Multiset.toFinset_card_le _).trans ?_)
      rw [rr_card hqm]; exact hdq
    -- a root of multiplicity at least three
    obtain ⟨u, hu⟩ : ∃ u, 3 ≤ M.count u := by
      by_contra hno
      push Not at hno
      have hsum := Multiset.toFinset_sum_count_eq M
      have : ∑ a ∈ M.toFinset, M.count a ≤ ∑ _a ∈ M.toFinset, 2 :=
        Finset.sum_le_sum fun a _ ↦ by have := hno a; omega
      rw [Finset.sum_const, smul_eq_mul] at this
      omega
    obtain ⟨M', hM'⟩ : ∃ M', M = 3 • {u} + M' := by
      refine ⟨M - 3 • {u}, ?_⟩
      rw [add_tsub_cancel_of_le]
      rw [Multiset.le_iff_count]
      intro x
      rw [Multiset.count_nsmul, Multiset.count_singleton]
      split_ifs with h
      · subst h; omega
      · omega
    have hM'c : M'.card = 2 := by
      have := hMc; rw [hM', Multiset.card_add, Multiset.card_nsmul, Multiset.card_singleton] at this
      omega
    obtain ⟨y, z, hyz⟩ := Multiset.card_eq_two.mp hM'c
    -- the product formula
    have hprod : f.map φ = (M.map fun x ↦ X - C x).prod := by
      rw [hM]
      exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hf.map _)
        (by rw [hf.natDegree_map]; exact rr_card hf)).symm
    have hc4 : (f.map φ).coeff 4 = 0 := by rw [coeff_map, h4c, map_zero]
    have hc3 : (f.map φ).coeff 3 = τ := by rw [coeff_map, h3c]
    have hyM : y ∈ M.toFinset := by
      rw [Multiset.mem_toFinset, hM', hyz]; simp
    have hzM : z ∈ M.toFinset := by
      rw [Multiset.mem_toFinset, hM', hyz]; simp
    have huM : u ∈ M.toFinset := by
      rw [Multiset.mem_toFinset, hM']; simp
    -- the shapes
    have shape : (y = u ∧ z = u) ∨ (y = u ∧ z ≠ u) ∨ (y ≠ u ∧ z = u) ∨ (y ≠ u ∧ z ≠ u ∧ y = z) := by
      by_cases hy : y = u <;> by_cases hz : z = u
      · exact Or.inl ⟨hy, hz⟩
      · exact Or.inr (Or.inl ⟨hy, hz⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hy, hz⟩))
      · refine Or.inr (Or.inr (Or.inr ⟨hy, hz, ?_⟩))
        by_contra hyz'
        have hsub3 : ({u, y, z} : Finset (Cl ℓ)) ⊆ M.toFinset := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hcard3 : ({u, y, z} : Finset (Cl ℓ)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simpa using hyz'
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨Ne.symm hy, Ne.symm hz⟩
        have := Finset.card_le_card hsub3
        omega
    have hexp : f.map φ = X ^ 5 + C (-(y + z + 3 * u)) * X ^ 4 +
        C (y * z + 3 * u * (y + z) + 3 * u ^ 2) * X ^ 3 +
        C (-(3 * u * y * z + 3 * u ^ 2 * (y + z) + u ^ 3)) * X ^ 2 +
        C (3 * u ^ 2 * y * z + u ^ 3 * (y + z)) * X + C (-(u ^ 3 * y * z)) := by
      rw [hprod, hM', hyz]
      simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_nsmul, Multiset.prod_nsmul,
        Multiset.map_singleton, Multiset.prod_singleton, Multiset.insert_eq_cons,
        Multiset.map_cons, Multiset.prod_cons]
      simp only [map_add, map_mul, map_neg, map_pow, map_ofNat]
      ring
    have e4 : -(y + z + 3 * u) = 0 := by
      have := hc4; rw [hexp] at this
      simp only [coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C] at this
      norm_num at this
      linear_combination this
    have e3 : y * z + 3 * u * (y + z) + 3 * u ^ 2 = τ := by
      have := hc3; rw [hexp] at this
      simp only [coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C] at this
      norm_num at this
      linear_combination this
    have hpair : ∀ a b : Cl ℓ, ({a, b} : Multiset (Cl ℓ)) = {a} + {b} := by
      intro a b; rw [Multiset.insert_eq_cons, Multiset.singleton_add]
    rcases shape with ⟨hy, hz⟩ | ⟨hy, hz⟩ | ⟨hy, hz⟩ | ⟨hy, hz, hyz'⟩
    · -- five equal roots
      rw [hy, hz] at e4
      have hu0 : u = 0 := by
        have h5' : (5 : Cl ℓ) * u = 0 := by linear_combination -e4
        exact (mul_eq_zero.mp h5').resolve_left h5
      left; left
      rw [Set.mem_singleton_iff, hM', hyz, hy, hz, hpair, hu0, ← add_assoc, ← succ_nsmul,
        ← succ_nsmul]
    · -- four equal roots
      rw [hy] at e4 e3
      have hz' : z = -4 * u := by linear_combination -e4
      left; right
      refine ⟨u, ?_, ?_⟩
      · rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP1]
        simp only [P1, IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X]
        rw [hz'] at e3
        linear_combination (-1 : Cl ℓ) * e3
      · change 4 • {u} + {-4 * u} = M
        rw [hM', hyz, hy, hpair, ← add_assoc, ← succ_nsmul, hz']
    · -- four equal roots, the other order
      rw [hz] at e4 e3
      have hy' : y = -4 * u := by linear_combination -e4
      left; right
      refine ⟨u, ?_, ?_⟩
      · rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP1]
        simp only [P1, IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X]
        rw [hy'] at e3
        linear_combination (-1 : Cl ℓ) * e3
      · change 4 • {u} + {-4 * u} = M
        rw [hM', hyz, hz, Multiset.pair_comm, hpair, ← add_assoc, ← succ_nsmul, hy']
    · -- three and two equal roots
      rw [← hyz'] at e4 e3
      have hy' : y = -3 * u / 2 := by
        field_simp
        linear_combination (-1 : Cl ℓ) * e4
      right
      refine ⟨u, ?_, ?_⟩
      · rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP2]
        simp only [P2, IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X]
        rw [hy'] at e3
        field_simp at e3
        linear_combination (-1 : Cl ℓ) * e3
      · change 3 • {u} + 2 • {-3 * u / 2} = M
        rw [hM', hyz, ← hyz', hpair, ← hy', two_nsmul]
  have hinj : Set.InjOn rr (topFibre (ZMod ℓ) 5 3 t ∩ {f | 3 ≤ gi f}) :=
    fun f hf g hg he ↦ rr_inj hf.1.1 hg.1.1 he
  refine ⟨Set.Finite.of_finite_image ?_ hinj, ?_⟩
  · exact hT.subset (by rintro _ ⟨f, hf, rfl⟩; exact hsub f hf)
  · exact (Set.ncard_le_ncard_of_injOn rr hsub hinj hT).trans hTc

/-- The polynomials of `topFibre` over `ZMod ℓ` with index at least `w`. -/
def idxFibre (ℓ : ℕ) [Fact ℓ.Prime] (n w : ℕ) (t : ℕ → ZMod ℓ) : Set (ZMod ℓ)[X] :=
  topFibre (ZMod ℓ) n w t ∩ {f | w ≤ gi f}

/-- Counting monic trace-zero integer polynomials of degree `n` in a box whose reductions modulo
the primes of `s` have large index, given bounds on the fibres over the top coefficients. -/
theorem box_index_count {n : ℕ} (B : ℕ → ℝ) (hB : ∀ i, 0 ≤ B i) (s : Finset ℕ)
    (hs : ∀ ℓ ∈ s, ℓ.Prime) (w : ℕ → ℕ) (K : ℕ)
    (hfib : ∀ ℓ (hℓ : ℓ ∈ s) (t : ℕ → ZMod ℓ),
      (@idxFibre ℓ ⟨hs ℓ hℓ⟩ n (w ℓ) t).Finite ∧ (@idxFibre ℓ ⟨hs ℓ hℓ⟩ n (w ℓ) t).ncard ≤ K) :
    {q : ℤ[X] | q.Monic ∧ q.natDegree = n ∧ q.coeff (n - 1) = 0 ∧
      (∀ i < n - 1, |(q.coeff i : ℝ)| ≤ B i) ∧ ∀ ℓ ∈ s, w ℓ ≤ idx q ℓ}.Finite ∧
    (({q : ℤ[X] | q.Monic ∧ q.natDegree = n ∧ q.coeff (n - 1) = 0 ∧
      (∀ i < n - 1, |(q.coeff i : ℝ)| ≤ B i) ∧ ∀ ℓ ∈ s, w ℓ ≤ idx q ℓ}.ncard : ℝ) ≤
      ∏ i ∈ Finset.range (n - 1), ((K : ℝ) ^ (s.filter fun ℓ ↦ i < w ℓ).card *
        (2 * B i / (∏ ℓ ∈ s.filter (fun ℓ ↦ i < w ℓ), (ℓ : ℝ)) + 1))) := by
  classical
  set S := {q : ℤ[X] | q.Monic ∧ q.natDegree = n ∧ q.coeff (n - 1) = 0 ∧
      (∀ i < n - 1, |(q.coeff i : ℝ)| ≤ B i) ∧ ∀ ℓ ∈ s, w ℓ ≤ idx q ℓ} with hSdef
  -- moduli
  let sf : ℕ → Finset ℕ := fun i ↦ s.filter fun ℓ ↦ i < w ℓ
  let D : ℕ → ℝ := fun i ↦ ∏ ℓ ∈ sf i, (ℓ : ℝ)
  have hD : ∀ i, 0 < D i := fun i ↦ Finset.prod_pos fun ℓ hℓ ↦
    by exact_mod_cast (hs ℓ (Finset.mem_filter.mp hℓ).1).pos
  -- allowed residues
  let R : ∀ ℓ : s, ℕ → (ℕ → ZMod ℓ) → Set (ZMod ℓ) := fun ℓ i h ↦
    (fun f : (ZMod ℓ)[X] ↦ f.coeff i) ''
      {f ∈ @idxFibre ℓ ⟨hs ℓ ℓ.2⟩ n (w ℓ) h | ∀ j, i < j → j < n - 1 → f.coeff j = h j}
  have hRfin : ∀ ℓ i h, (R ℓ i h).Finite := fun ℓ i h ↦
    ((hfib ℓ ℓ.2 h).1.subset (Set.sep_subset _ _)).image _
  have hRcard : ∀ ℓ i h, (R ℓ i h).ncard ≤ K := fun ℓ i h ↦
    (Set.ncard_image_le ((hfib ℓ ℓ.2 h).1.subset (Set.sep_subset _ _))).trans
      ((Set.ncard_le_ncard (Set.sep_subset _ _) (hfib ℓ ℓ.2 h).1).trans (hfib ℓ ℓ.2 h).2)
  let enc : ∀ ℓ : s, ℕ → (ℕ → ZMod ℓ) → ZMod ℓ → ℕ := fun ℓ i h x ↦
    if hx : x ∈ R ℓ i h then
      ((hRfin ℓ i h).toFinset.equivFin ⟨x, (hRfin ℓ i h).mem_toFinset.mpr hx⟩ : ℕ)
    else 0
  have henc_lt : ∀ ℓ i h x, x ∈ R ℓ i h → enc ℓ i h x < K := by
    intro ℓ i h x hx
    simp only [enc, dite_eq_left hx]
    refine lt_of_lt_of_le (Fin.is_lt _) ?_
    rw [← Set.ncard_eq_toFinset_card _ (hRfin ℓ i h)]
    exact hRcard ℓ i h
  have henc_inj : ∀ ℓ i h x y, x ∈ R ℓ i h → y ∈ R ℓ i h → enc ℓ i h x = enc ℓ i h y → x = y := by
    intro ℓ i h x y hx hy he
    simp only [enc, dite_eq_left hx, dite_eq_left hy] at he
    have := (hRfin ℓ i h).toFinset.equivFin.injective (Fin.ext he)
    exact congrArg Subtype.val this
  -- the truncated higher coefficients
  let hi : ℤ[X] → ℕ → ∀ ℓ : s, ℕ → ZMod ℓ := fun q i ℓ j ↦
    if i < j ∧ j < n - 1 then (q.coeff j : ZMod ℓ) else 0
  -- membership of the residues
  have hmemR : ∀ q ∈ S, ∀ ℓ : s, ∀ i, i < w ℓ → (q.coeff i : ZMod ℓ) ∈ R ℓ i (hi q i ℓ) := by
    intro q hq ℓ i hiw
    have : Fact (ℓ : ℕ).Prime := ⟨hs ℓ ℓ.2⟩
    obtain ⟨hm, hd, h0, -, hidx⟩ := hq
    refine ⟨reduce q ℓ, ⟨⟨⟨hm.map _, (hm.natDegree_map _).trans hd, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simp [reduce, coeff_map, h0]
    · intro j hj hjn
      simp only [hi, reduce, coeff_map, eq_intCast]
      rw [ite_eq_left ⟨by omega, hjn⟩]
    · change w ℓ ≤ gi (reduce q ℓ)
      have := hidx ℓ ℓ.2
      rw [idx_eq] at this
      exact this
    · intro j hj hjn
      simp only [hi, reduce, coeff_map, eq_intCast]
      rw [ite_eq_left ⟨hj, hjn⟩]
    · simp [reduce, coeff_map]
  -- the code
  let code : S → (Fin (n - 1) → ℤ × (s → ℕ)) := fun q i ↦
    (⌊((q.val.coeff i : ℝ) + B i) / D i⌋,
      fun ℓ ↦ if (i : ℕ) < w ℓ then enc ℓ i (hi q.val i ℓ) (q.val.coeff i : ZMod ℓ) else 0)
  let T : Finset (Fin (n - 1) → ℤ × (s → ℕ)) := Fintype.piFinset fun i ↦
    (Finset.Icc 0 ⌊2 * B i / D i⌋) ×ˢ
      Fintype.piFinset (fun ℓ : s ↦ if (i : ℕ) < w ℓ then Finset.range K else {0})
  have hcodeT : ∀ q : S, code q ∈ T := by
    intro q
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_product, Finset.mem_Icc, Fintype.mem_piFinset]
    have hb := q.2.2.2.2.1 i i.2
    have hb' := abs_le.mp hb
    refine ⟨⟨?_, ?_⟩, fun ℓ ↦ ?_⟩
    · exact Int.floor_nonneg.mpr (div_nonneg (by linarith) (hD i).le)
    · apply Int.floor_mono
      exact div_le_div_of_nonneg_right (by linarith) (hD i).le
    · simp only [code]
      split_ifs with h
      · exact Finset.mem_range.mpr (henc_lt ℓ i _ _ (hmemR q.val q.2 ℓ i h))
      · exact Finset.mem_singleton_self 0
  have hinj : Injective code := by
    intro q q' he
    apply Subtype.ext
    have key : ∀ k, ∀ j, j < n - 1 → n - 1 - j ≤ k → q.val.coeff j = q'.val.coeff j := by
      intro k
      induction k with
      | zero => intro j hj hk; omega
      | succ k ih =>
        intro j hj hk
        have hhigh : ∀ j', j < j' → j' < n - 1 → q.val.coeff j' = q'.val.coeff j' :=
          fun j' hj' hj'n ↦ ih j' hj'n (by omega)
        have hcode := congrFun he ⟨j, hj⟩
        simp only [code, Prod.mk.injEq] at hcode
        obtain ⟨hfl, hres⟩ := hcode
        -- congruent modulo every relevant prime
        have hhi : ∀ ℓ : s, hi q.val j ℓ = hi q'.val j ℓ := by
          intro ℓ
          funext j'
          simp only [hi]
          split_ifs with h
          · rw [hhigh j' h.1 h.2]
          · rfl
        have hcong : ∀ ℓ ∈ sf j, (ℓ : ℤ) ∣ q.val.coeff j - q'.val.coeff j := by
          intro ℓ hℓ
          obtain ⟨hℓs, hjw⟩ := Finset.mem_filter.mp hℓ
          have h1 := congrFun hres ⟨ℓ, hℓs⟩
          simp only [ite_eq_left hjw] at h1
          rw [hhi ⟨ℓ, hℓs⟩] at h1
          have hx := hmemR q.val q.2 ⟨ℓ, hℓs⟩ j hjw
          have hy := hmemR q'.val q'.2 ⟨ℓ, hℓs⟩ j hjw
          rw [hhi ⟨ℓ, hℓs⟩] at hx
          have heq := henc_inj ⟨ℓ, hℓs⟩ j _ _ _ hx hy h1
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, heq, sub_self]
        have hdvd : (∏ ℓ ∈ sf j, (ℓ : ℤ)) ∣ q.val.coeff j - q'.val.coeff j := by
          apply Finset.prod_dvd_of_coprime
          · intro a ha b hb hab
            apply Int.isCoprime_iff_nat_coprime.mpr
            rw [Int.natAbs_natCast, Int.natAbs_natCast]
            exact (Nat.coprime_primes (hs a (Finset.mem_filter.mp ha).1)
              (hs b (Finset.mem_filter.mp hb).1)).mpr hab
          · exact hcong
        -- close by the floors
        have hlt : |((q.val.coeff j - q'.val.coeff j : ℤ) : ℝ)| < D j := by
          have h1 := Int.floor_le (((q.val.coeff j : ℝ) + B j) / D j)
          have h2 := Int.lt_floor_add_one (((q.val.coeff j : ℝ) + B j) / D j)
          have h3 := Int.floor_le (((q'.val.coeff j : ℝ) + B j) / D j)
          have h4 := Int.lt_floor_add_one (((q'.val.coeff j : ℝ) + B j) / D j)
          rw [hfl] at h1 h2
          have hDj := hD j
          rw [abs_lt]
          push_cast
          constructor
          · have h5 : -1 < ((q.val.coeff j : ℝ) + B j) / D j -
              ((q'.val.coeff j : ℝ) + B j) / D j := by
              linarith
            rw [← sub_div, lt_div_iff₀ hDj] at h5
            linarith
          · have h5 : ((q.val.coeff j : ℝ) + B j) / D j - ((q'.val.coeff j : ℝ) + B j) / D j <
              1 := by
              linarith
            rw [← sub_div, div_lt_iff₀ hDj] at h5
            linarith
        have hD' : ((∏ ℓ ∈ sf j, (ℓ : ℤ) : ℤ) : ℝ) = D j := by push_cast; rfl
        have hz := Int.eq_zero_of_abs_lt_dvd hdvd (by
          have : ((|q.val.coeff j - q'.val.coeff j| : ℤ) : ℝ) <
              ((∏ ℓ ∈ sf j, (ℓ : ℤ) : ℤ) : ℝ) := by
            rw [hD']; push_cast; push_cast at hlt; exact hlt
          exact_mod_cast this)
        linarith
    ext j
    rcases lt_or_ge j (n - 1) with hj | hj
    · exact key (n - 1 - j) j hj le_rfl
    · obtain ⟨hm, hd, h0, -⟩ := q.2
      obtain ⟨hm', hd', h0', -⟩ := q'.2
      have hcn : ∀ p : ℤ[X], p.Monic → p.natDegree = n → p.coeff n = 1 :=
        fun p hp hpd ↦ hpd ▸ hp.coeff_natDegree
      rcases Nat.lt_trichotomy j n with h | h | h
      · have : j = n - 1 := by omega
        rw [this, h0, h0']
      · rw [h, hcn _ hm hd, hcn _ hm' hd']
      · rw [coeff_eq_zero_of_natDegree_lt (hd ▸ h), coeff_eq_zero_of_natDegree_lt (hd' ▸ h)]
  have hinjT : Injective (fun q : S ↦ (⟨code q, hcodeT q⟩ : T)) := by
    intro a b hab
    exact hinj (congrArg Subtype.val hab)
  have hfinS : S.Finite := by
    have : Finite S := Finite.of_injective _ hinjT
    exact Set.toFinite S
  refine ⟨hfinS, ?_⟩
  have hcard : S.ncard ≤ T.card := by
    rw [← Nat.card_coe_set_eq]
    have := Nat.card_le_card_of_injective _ hinjT
    simpa [Nat.card_eq_fintype_card] using this
  refine (Nat.cast_le.mpr hcard).trans ?_
  have hinner : ∀ i : ℕ, (∏ ℓ : s, (if i < w ℓ then Finset.range K else {0}).card) =
      K ^ (sf i).card := by
    intro i
    rw [Finset.prod_coe_sort s (fun ℓ ↦ (if i < w ℓ then Finset.range K else {0}).card)]
    simp only [apply_ite Finset.card, Finset.card_range, Finset.card_singleton]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hTcard : (T.card : ℝ) = ∏ i ∈ Finset.range (n - 1),
      (((⌊2 * B i / D i⌋ + 1).toNat : ℝ) * (K : ℝ) ^ (sf i).card) := by
    rw [Fintype.card_piFinset, Nat.cast_prod, ← Fin.prod_univ_eq_prod_range
      (fun i ↦ (((⌊2 * B i / D i⌋ + 1).toNat : ℝ) * (K : ℝ) ^ (sf i).card)) (n - 1)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.card_product, Int.card_Icc, sub_zero, Fintype.card_piFinset, Nat.cast_mul,
      hinner i]
    push_cast
    rfl
  rw [hTcard]
  apply Finset.prod_le_prod₀ (fun i _ ↦ by positivity)
  intro i _
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h0 : 0 ≤ ⌊2 * B i / D i⌋ := Int.floor_nonneg.mpr (div_nonneg (by linarith [hB i]) (hD i).le)
  have h1 : ((⌊2 * B i / D i⌋ + 1).toNat : ℝ) = (⌊2 * B i / D i⌋ : ℝ) + 1 := by
    rw [show ((⌊2 * B i / D i⌋ + 1).toNat : ℝ) = (((⌊2 * B i / D i⌋ + 1).toNat : ℤ) : ℝ) from rfl,
      Int.toNat_of_nonneg (by omega)]
    push_cast; ring
  rw [h1]
  linarith [Int.floor_le (2 * B i / D i)]

end FourFive

end

end MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal
