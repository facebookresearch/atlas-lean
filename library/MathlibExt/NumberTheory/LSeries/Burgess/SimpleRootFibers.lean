/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Power fibers of a polynomial with a simple zero

The auxiliary polynomial uses blocks separated by the order of vanishing at zero.
Frobenius reduces the number of linear conditions needed to give it high multiplicity
throughout a prescribed fiber.
-/

open Finset

namespace Polynomial

variable {F : Type*} [Field F]

private lemma hasse_dvd (f g : F[X]) (e j : ℕ) :
    f ^ e ∣ f ^ j * hasseDeriv j (g * f ^ e) := by
  induction e generalizing j with
  | zero => simp
  | succ e ih =>
    rw [pow_succ f e, ← mul_assoc, hasseDeriv_mul, Finset.mul_sum]
    apply Finset.dvd_sum
    rintro ⟨a, b⟩ hab
    have he : a + b = j := by simpa using hab
    subst j
    simp only
    cases b with
    | zero =>
      rw [Nat.add_zero, hasseDeriv_zero', ← mul_assoc]
      exact mul_dvd_mul (ih a) (dvd_refl _)
    | succ b =>
      obtain ⟨u, hu⟩ := ih a
      refine ⟨u * f ^ b * hasseDeriv (b + 1) f, ?_⟩
      rw [pow_add, pow_succ, show f ^ a * (f ^ b * f) *
        (hasseDeriv a (g * f ^ e) * hasseDeriv (b + 1) f) =
        (f ^ a * hasseDeriv a (g * f ^ e)) * (f ^ b * f) * hasseDeriv (b + 1) f by ring,
        hu]
      ring

private lemma hasse_reduced_degree {f g u : F[X]} {e j : ℕ} (hf : f ≠ 0)
    (hu : f ^ j * hasseDeriv j (g * f ^ e) = f ^ e * u) :
    u.natDegree ≤ g.natDegree + j * f.natDegree := by
  by_cases h : u = 0
  · simp [h]
  have h₁ := natDegree_mul_le (p := f ^ j) (q := hasseDeriv j (g * f ^ e))
  rw [hu, natDegree_mul (pow_ne_zero e hf) h, natDegree_pow, natDegree_pow] at h₁
  have h₂ := natDegree_hasseDeriv_le (g * f ^ e) j
  have h₃ := natDegree_mul_le (p := g) (q := f ^ e)
  rw [natDegree_pow] at h₃
  omega

private lemma sum_ne_zero_of_trailing {ι : Type*} [Fintype ι] (G : ι → F[X])
    (hg : ∀ i, G i ≠ 0) (hinj : Function.Injective fun i => (G i).natTrailingDegree)
    (v : ι → F) (hv : v ≠ 0) : ∑ i, C (v i) * G i ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  let s := univ.filter fun j => v j ≠ 0
  obtain ⟨j, hj, hmin⟩ := s.exists_min_image (fun k => (G k).natTrailingDegree)
    ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  intro heq
  have he := congrArg (fun p : F[X] => p.coeff (G j).natTrailingDegree) heq
  simp only [finsetSum_coeff, coeff_C_mul, coeff_zero] at he
  rw [sum_eq_single j] at he
  · exact mul_ne_zero (mem_filter.mp hj).2 (coeff_natTrailingDegree_ne_zero.mpr (hg j)) he
  · intro k _ hne
    by_cases hk : v k = 0
    · rw [hk, zero_mul]
    have hlt := lt_of_le_of_ne (hmin k (mem_filter.mpr ⟨mem_univ _, hk⟩))
      (fun h => hne (hinj h.symm))
    rw [coeff_eq_zero_of_lt_natTrailingDegree hlt, mul_zero]
  · simp

private lemma fiber_kernel {ι : Type*} [Fintype ι] [Finite F] {M D : ℕ}
    (R : ℕ → ι → F[X]) (hr : ∀ j < M, ∀ i, (R j i).natDegree < D)
    (hd : M * D < Fintype.card ι) :
    ∃ v : ι → F, v ≠ 0 ∧ ∀ j < M, ∑ i, C (v i) * R j i = 0 := by
  classical
  let := Fintype.ofFinite F
  let L (v : ι → F) (jk : Fin M × Fin D) :=
    (∑ i, C (v i) * R jk.1 i).coeff jk.2
  have hc : Fintype.card (Fin M × Fin D → F) < Fintype.card (ι → F) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    exact pow_lt_pow_right₀ Fintype.one_lt_card hd
  obtain ⟨v, w, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt L hc
  refine ⟨v - w, sub_ne_zero.mpr hne, fun j hj => ?_⟩
  ext k
  by_cases hk : k < D
  · simpa only [L, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, coeff_sub,
      coeff_zero, sub_eq_zero] using congrFun heq (⟨j, hj⟩, ⟨k, hk⟩)
  rw [coeff_zero, finsetSum_coeff]
  exact sum_eq_zero fun i _ => coeff_eq_zero_of_natDegree_lt
    ((lt_of_le_of_lt (natDegree_C_mul_le _ _) (hr j hj i)).trans_le (le_of_not_gt hk))

variable [Fintype F]

private lemma frobenius_coeff (x : F) (b j : ℕ) (hj : j < Fintype.card F) (g : F[X]) :
    (taylor x (X ^ (Fintype.card F * b) * g)).coeff j =
      x ^ b * (taylor x g).coeff j := by
  have hF : (X + C x : F[X]) ^ Fintype.card F = X ^ Fintype.card F + C x := by
    obtain ⟨n, hp, hn⟩ := FiniteField.card F (ringChar F)
    have := Fact.mk hp
    rw [hn, add_pow_char_pow, ← hn, ← map_pow, FiniteField.pow_card]
  have hdiv : X ^ Fintype.card F ∣ ((X + C x : F[X]) ^ Fintype.card F) ^ b - C (x ^ b) := by
    rw [hF, map_pow]
    simpa using sub_dvd_pow_sub_pow ((X : F[X]) ^ Fintype.card F + C x) (C x) b
  have h := X_pow_dvd_iff.mp (dvd_mul_of_dvd_left hdiv (taylor x g)) j hj
  rw [sub_mul, coeff_sub, coeff_C_mul, sub_eq_zero] at h
  rw [taylor_mul, taylor_X_pow, pow_mul]
  exact h

private lemma block_inj {Q B E r : ℕ} (hQ : Q = E * r + 1) :
    Function.Injective fun i : Fin E × Fin B × Fin r =>
      Q * i.2.1.val + (i.1.val + E * i.2.2.val) := by
  have split {n a b c d : ℕ} (ha : a < n) (hc : c < n)
      (h : n * b + a = n * d + c) : a = c ∧ b = d := by
    have h₁ := congrArg (· % n) h
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at h₁
    subst c
    exact ⟨rfl, Nat.mul_left_cancel (Nat.zero_lt_of_lt ha) (Nat.add_right_cancel h)⟩
  have small (a : Fin E) (c : Fin r) : a.val + E * c.val < Q := by
    have h := Nat.mul_le_mul_left E c.isLt
    rw [Nat.mul_succ] at h
    omega
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  obtain ⟨h₁, h₂⟩ := split (small a c) (small a' c') h
  rw [add_comm, add_comm a'.val] at h₁
  obtain ⟨h₃, h₄⟩ := split a.isLt a'.isLt h₁
  exact Prod.ext (Fin.ext h₃) (Prod.ext (Fin.ext h₂) (Fin.ext h₄))

private lemma fiber_auxiliary {E B r M : ℕ} (f : F[X]) (hf : f.natTrailingDegree = 1)
    (hQ : Fintype.card F = E * r + 1) (hM : M ≤ Fintype.card F)
    (hd : M * (E + B + M * f.natDegree) < E * (B * r)) (η : F) (hη : η ≠ 0) :
    ∃ P : F[X], P ≠ 0 ∧ P.natDegree ≤ E + Fintype.card F * B + f.natDegree * Fintype.card F ∧
      ∀ x : F, f.eval x ^ E = η → M ≤ rootMultiplicity x P := by
  classical
  have hf₀ : f ≠ 0 := by rintro rfl; simp at hf
  let I := Fin E × Fin B × Fin r
  let G (i : I) := X ^ (Fintype.card F * i.2.1.val) *
    (X ^ i.1.val * f ^ (E * i.2.2.val))
  have hg (i : I) : G i ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero _ X_ne_zero)
      (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hf₀))
  have hinj : Function.Injective fun i => (G i).natTrailingDegree := by
    have ht (n : ℕ) : (f ^ n).natTrailingDegree = n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, natTrailingDegree_mul (pow_ne_zero n hf₀) hf₀, ih, hf]
    simp only [G, natTrailingDegree_mul (pow_ne_zero _ X_ne_zero)
      (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hf₀)),
      natTrailingDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hf₀),
      ht, natTrailingDegree_X_pow]
    exact block_inj hQ
  choose U hu using fun (j : ℕ) (i : I) => hasse_dvd f (X ^ i.1.val) (E * i.2.2.val) j
  let R (j : ℕ) (i : I) := C (η ^ i.2.2.val) * (X ^ i.2.1.val * U j i)
  have hr (j : ℕ) (hj : j < M) (i : I) : (R j i).natDegree < E + B + M * f.natDegree := by
    apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
    apply lt_of_le_of_lt natDegree_mul_le
    have h := hasse_reduced_degree hf₀ (hu j i)
    rw [natDegree_X_pow] at h ⊢
    have h' := Nat.mul_le_mul_right f.natDegree hj.le
    omega
  obtain ⟨v, hv, hzero⟩ := fiber_kernel R hr (by simpa only [I, Fintype.card_prod,
    Fintype.card_fin] using hd)
  have hp := sum_ne_zero_of_trailing G hg hinj v hv
  refine ⟨_, hp, natDegree_sum_le_of_forall_le _ _ ?_, ?_⟩
  · intro i _
    apply (natDegree_C_mul_le _ _).trans
    apply natDegree_mul_le.trans
    apply (Nat.add_le_add_left natDegree_mul_le _).trans
    rw [natDegree_X_pow, natDegree_X_pow, natDegree_pow, mul_comm _ f.natDegree]
    have hc : E * i.2.2.val ≤ Fintype.card F :=
      (Nat.mul_le_mul_left E i.2.2.isLt.le).trans (by omega)
    rw [← add_assoc, add_comm (Fintype.card F * _)]
    exact Nat.add_le_add (Nat.add_le_add i.1.isLt.le
      (Nat.mul_le_mul_left _ i.2.1.isLt.le)) (Nat.mul_le_mul_left _ hc)
  intro x hx
  rw [le_rootMultiplicity_iff hp, X_sub_C_pow_dvd_iff, ← taylor_apply, X_pow_dvd_iff]
  intro j hj
  have hx₀ : f.eval x ≠ 0 := by
    have hE : E ≠ 0 := by intro he; simp [he] at hd
    intro h
    exact hη (hx.symm.trans (by rw [h, zero_pow hE]))
  apply mul_left_cancel₀ (pow_ne_zero j hx₀)
  rw [map_sum, finsetSum_coeff, Finset.mul_sum, mul_zero]
  have hz := congrArg (eval x) (hzero j hj)
  rw [eval_finsetSum, eval_zero] at hz
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hz
  have h := congrArg (eval x) (hu j i)
  simp only [eval_mul, eval_pow, pow_mul (f.eval x), hx] at h
  rw [taylor_mul, taylor_C, coeff_C_mul, frobenius_coeff x _ _ (hj.trans_le hM),
    taylor_coeff, eval_mul, eval_C]
  simp only [R, eval_mul, eval_C, eval_pow, eval_X]
  linear_combination v i * x ^ i.2.1.val * h

/-- Over a field of size `Q = E r + 1`, let `f` have degree `d` and a simple
zero at the origin. If `M ≤ Q` and `M(E + B + Md) < EBr`, every subset of
a nonzero fiber of `f ^ E` has size `N` satisfying `NM ≤ E + QB + dQ`. -/
public theorem card_pow_fiber_mul_le {E B r M : ℕ} (f : F[X]) (hf : f.natTrailingDegree = 1)
    (hQ : Fintype.card F = E * r + 1) (hM : M ≤ Fintype.card F)
    (hd : M * (E + B + M * f.natDegree) < E * (B * r)) (η : F) (hη : η ≠ 0)
    (s : Finset F) (hs : ∀ x ∈ s, f.eval x ^ E = η) :
    #s * M ≤ E + Fintype.card F * B + f.natDegree * Fintype.card F := by
  classical
  obtain ⟨p, _, hp, hroot⟩ := fiber_auxiliary f hf hQ hM hd η hη
  calc
    _ = ∑ _x ∈ s, M := by simp
    _ ≤ ∑ x ∈ s, Multiset.count x p.roots := by
      apply sum_le_sum
      intro x hx
      rw [count_roots]
      exact hroot x (hs x hx)
    _ ≤ ∑ x : F, Multiset.count x p.roots :=
      sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = p.roots.card := Multiset.sum_count_eq_card fun _ _ => mem_univ _
    _ ≤ _ := (card_roots' p).trans hp

private lemma fiber_dimension {E B M r d : ℕ} (hB : B * B ≤ E * r + 1)
    (hE : 0 < E) (hr : 0 < r) (hM : M + 4 * r ^ 2 * (1 + r * d) = B * r) :
    M * (E + B + M * d) < E * (B * r) := by
  have hm : M ≤ B * r := by omega
  have hb : B * B ≤ 2 * (E * r) := by have := Nat.mul_pos hE hr; omega
  have h : M * (B + M * d) ≤ 2 * (E * r) * r * (1 + r * d) := by
    calc
      _ ≤ B * r * (B + B * r * d) := by gcongr
      _ = B * B * r * (1 + r * d) := by ring
      _ ≤ _ := by gcongr
  rw [← hM]
  have hp := Nat.mul_pos (Nat.mul_pos hE (pow_pos hr 2)) (Nat.zero_lt_succ (r * d))
  rw [add_comm 1] at h ⊢
  linarith

/-- Over a field of size `Q = E r + 1`, let `f` have degree at most `d` and
a simple zero at the origin. For any subset of a nonzero fiber of `f ^ E`
of size `N`, we have `Nr ≤ Q + (1 + d + 4r²(1 + rd))(⌊√Q⌋ + 3)`. -/
public theorem card_pow_fiber_le {E r d : ℕ} (f : F[X]) (hf : f.natTrailingDegree = 1)
    (hd : f.natDegree ≤ d) (hQ : Fintype.card F = E * r + 1) (η : F) (hη : η ≠ 0)
    (s : Finset F) (hs : ∀ x ∈ s, f.eval x ^ E = η) :
    #s * r ≤ Fintype.card F +
      (1 + d + 4 * r ^ 2 * (1 + r * d)) * (Nat.sqrt (Fintype.card F) + 3) := by
  let Q := Fintype.card F
  let B := Nat.sqrt Q
  let C := 4 * r ^ 2 * (1 + r * f.natDegree)
  have hq : 1 < Q := Fintype.one_lt_card
  change Q = _ at hQ
  have hE : 0 < E := Nat.pos_of_ne_zero (by intro h; simp [hQ, h] at hq)
  have hr : 0 < r := Nat.pos_of_ne_zero (by intro h; simp [hQ, h] at hq)
  have hb : B * B ≤ Q := Nat.sqrt_le _
  have hb' : Q < (B + 1) * (B + 1) := Nat.lt_succ_sqrt _
  have hb₀ : 0 < B := Nat.pos_of_ne_zero (by intro h; simp [h] at hb'; omega)
  have hsq : Q ≤ B * (B + 3) := by nlinarith
  have hcard : #s ≤ Q := card_le_univ _
  have h : #s * (B * r) ≤ Q * B + (1 + f.natDegree + C) * Q := by
    by_cases hsmall : B * r ≤ C
    · have := Nat.mul_le_mul hcard hsmall
      nlinarith
    have hM : B * r - C + C = B * r := Nat.sub_add_cancel (le_of_not_ge hsmall)
    have hrB : r ≤ B := by
      by_contra! h
      have := Nat.mul_le_mul_right r h.le
      unfold C at hsmall
      nlinarith [Nat.zero_le (r ^ 2 * (r * f.natDegree))]
    have hm : B * r - C ≤ Q :=
      (Nat.sub_le _ _).trans ((Nat.mul_le_mul_left B hrB).trans hb)
    have dim := fiber_dimension (hb.trans_eq hQ) hE hr hM
    have haux := card_pow_fiber_mul_le f hf hQ hm dim η hη s hs
    change #s * (B * r - C) ≤ E + Q * B + f.natDegree * Q at haux
    have he : E ≤ Q := by nlinarith
    rw [← hM, Nat.mul_add]
    linarith [Nat.mul_le_mul_right C hcard]
  apply Nat.le_of_mul_le_mul_left _ hb₀
  calc
    B * (#s * r) = #s * (B * r) := by ring
    _ ≤ _ := h
    _ ≤ Q * B + (1 + d + 4 * r ^ 2 * (1 + r * d)) * (B * (B + 3)) := by
      unfold C
      gcongr
    _ = _ := by change _ = B * (Q + _ * (B + 3)); ring

private lemma pow_eq_of_mulChar_eq {E : ℕ} (χ : MulChar F ℂ)
    (hQ : Fintype.card F - 1 = orderOf χ * E) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : χ x = χ y) : x ^ E = y ^ E := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp
    (mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 (x / y) (div_ne_zero hx hy))))
  have he : g.val ^ n = x / y := by rw [← Units.val_pow_eq_pow_val, hn]; rfl
  have hd : orderOf χ ∣ n := by
    apply orderOf_dvd_of_pow_eq_one
    rw [MulChar.eq_iff hg, MulChar.pow_apply_coe, MulChar.one_apply_coe, ← map_pow, he]
    apply mul_right_cancel₀ (MulChar.apply_ne_zero_iff.mpr hy.isUnit : χ y ≠ 0)
    rw [← map_mul, div_mul_cancel₀ _ hy, h, one_mul]
  obtain ⟨k, rfl⟩ := hd
  rw [← div_eq_one_iff_eq (pow_ne_zero E hy), ← div_pow, ← he, ← pow_mul,
    mul_right_comm, ← hQ, pow_mul, FiniteField.pow_card_sub_one_eq_one _ g.ne_zero, one_pow]

omit [Fintype F] in
private lemma char_image [Finite F] (χ : MulChar F ℂ) (hχ : χ ≠ 1) :
    ∃ t : Finset ℂ, (∀ z, z ∈ t ↔ ∃ a : Fˣ, χ a = z) ∧
      (∀ z ∈ t, ‖z‖ = 1) ∧ #t ≤ orderOf χ ∧ ∑ z ∈ t, z = 0 := by
  classical
  let := Fintype.ofFinite F
  let t := univ.image fun a : Fˣ => χ a
  have ht (z) : z ∈ t ↔ ∃ a : Fˣ, χ a = z := by simp [t]
  have hmul (u : Fˣ) (z : ℂ) (hz : z ∈ t) : χ u * z ∈ t := by
    obtain ⟨v, rfl⟩ := (ht z).mp hz
    exact (ht _).mpr ⟨u * v, by rw [Units.val_mul, map_mul]⟩
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨a, rfl⟩ := (ht z).mp hz
    exact Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity a)
  · rw [← natDegree_X_pow_sub_C (n := orderOf χ) (1 : ℂ)]
    apply card_le_degree_of_subset_roots
    intro z hz
    obtain ⟨a, rfl⟩ := (ht z).mp hz
    rw [mem_roots (X_pow_sub_C_ne_zero χ.orderOf_pos _), IsRoot, eval_sub, eval_C,
      eval_pow, eval_X, ← MulChar.pow_apply_coe, pow_orderOf_eq_one, MulChar.one_apply_coe,
      sub_self]
  · obtain ⟨u, hu⟩ := MulChar.ne_one_iff.mp hχ
    apply eq_zero_of_mul_eq_self_left hu
    rw [Finset.mul_sum]
    apply sum_nbij' (χ u * ·) (χ ↑(u⁻¹) * ·) (hmul u) (hmul u⁻¹)
    · intro z _
      rw [← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one,
        one_mul]
    · intro z _
      rw [← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one,
        one_mul]
    · exact fun _ _ => rfl

private lemma phase_bound {t : Finset ℂ} {r Q D d : ℕ} (N : ℂ → ℕ) (hr : 0 < r)
    (ht : #t ≤ r) (hu : ∀ z ∈ t, ‖z‖ = 1) (hz : ∑ z ∈ t, z = 0)
    (hn : ∀ z ∈ t, N z * r ≤ Q + D) (hm : Q ≤ (∑ z ∈ t, N z) + d) :
    ‖∑ z ∈ t, (N z : ℂ) * z‖ ≤ (D : ℝ) + d := by
  let A (z : ℂ) := Q + D - N z * r
  have hs : (∑ z ∈ t, A z) + (∑ z ∈ t, N z) * r = #t * (Q + D) := by
    rw [Finset.sum_mul, ← sum_add_distrib]
    exact sum_const_nat fun z h => Nat.sub_add_cancel (hn z h)
  have ha : ∑ z ∈ t, A z ≤ r * (D + d) := by
    have h := Nat.mul_le_mul_right (Q + D) ht
    have h' := Nat.mul_le_mul_right r hm
    linarith
  have he : ∑ z ∈ t, (A z : ℂ) * z = -(r : ℂ) * ∑ z ∈ t, (N z : ℂ) * z := by
    calc
      _ = ∑ z ∈ t, (((Q + D : ℕ) : ℂ) * z + -(r : ℂ) * (N z * z)) := by
        apply sum_congr rfl
        intro z h
        unfold A
        rw [Nat.cast_sub (hn z h), Nat.cast_mul]
        ring
      _ = _ := by rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hz, mul_zero,
        zero_add]
  apply le_of_mul_le_mul_left _ (show 0 < (r : ℝ) by exact_mod_cast hr)
  rw [← Complex.norm_natCast r, ← norm_neg, ← norm_mul, ← he, norm_neg, Complex.norm_natCast]
  apply (norm_sum_le _ _).trans
  calc
    _ = ∑ z ∈ t, (A z : ℝ) := sum_congr rfl fun z h => by
      rw [norm_mul, hu z h, Complex.norm_natCast, mul_one]
    _ ≤ _ := by exact_mod_cast ha

/-- For a nontrivial complex multiplicative character of order `r` over a
field of size `Q`, let `f` have degree at most `d` and a simple zero at the
origin. The sum of the character on `f(x)` over the field has absolute value
at most `(4(1 + d + 4r²(1 + rd)) + d) √Q`. -/
public theorem norm_sum_mulChar_eval_le {d r : ℕ} (χ : MulChar F ℂ) (hχ : χ ≠ 1)
    (hr : orderOf χ = r) (f : F[X]) (hf : f.natTrailingDegree = 1) (hd : f.natDegree ≤ d) :
    ‖∑ x : F, χ (f.eval x)‖ ≤
      ((4 * (1 + d + 4 * r ^ 2 * (1 + r * d)) + d : ℕ) : ℝ) * Real.sqrt (Fintype.card F) := by
  classical
  subst r
  obtain ⟨t, ht, hu, ht', hz⟩ := char_image χ hχ
  obtain ⟨E, he⟩ := MulChar.orderOf_dvd_card_sub_one F χ
  have hQ : Fintype.card F = E * orderOf χ + 1 := by
    rw [mul_comm, ← he, Nat.sub_add_cancel Fintype.card_pos]
  let s := univ.filter fun x => f.eval x ≠ 0
  let g (x : F) := χ (f.eval x)
  let S (z : ℂ) := s.filter fun x => g x = z
  have hs (x) (h : x ∈ s) : g x ∈ t :=
    (ht _).mpr ⟨Units.mk0 _ (mem_filter.mp h).2, rfl⟩
  have hsum : ∑ x : F, g x = ∑ z ∈ t, ((S z).card : ℂ) * z := by
    have h : ∑ x ∈ s, g x = ∑ x : F, g x := by
      apply sum_filter_of_ne
      intro x _ hx heval
      exact hx (by rw [show g x = χ (f.eval x) from rfl, heval, χ.map_zero])
    rw [← h, ← sum_fiberwise_of_maps_to hs g]
    apply sum_congr rfl
    intro z _
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => (mem_filter.mp hx).2
  have hm : Fintype.card F ≤ (∑ z ∈ t, (S z).card) + d := by
    have hroot : #(univ.filter fun x => f.eval x = 0) ≤ d := by
      have hf₀ : f ≠ 0 := by rintro rfl; simp at hf
      apply le_trans _ hd
      apply card_le_degree_of_subset_roots
      intro x hx
      exact (mem_roots hf₀).mpr (mem_filter.mp hx).2
    have h := card_filter_add_card_filter_not (s := univ) (fun x => f.eval x = 0)
    rw [card_univ] at h
    have heq : #s = ∑ z ∈ t, (S z).card :=
      card_eq_sum_card_fiberwise (f := g) (fun x hx => hs x hx)
    rw [← heq, ← h, add_comm]
    exact Nat.add_le_add_left hroot _
  let K := 1 + d + 4 * orderOf χ ^ 2 * (1 + orderOf χ * d)
  have hn (z) (hz : z ∈ t) :
      (S z).card * orderOf χ ≤ Fintype.card F + K * (Nat.sqrt (Fintype.card F) + 3) := by
    obtain ⟨a, rfl⟩ := (ht z).mp hz
    apply card_pow_fiber_le f hf hd hQ (a.val ^ E) (pow_ne_zero _ a.ne_zero)
    intro x hx
    obtain ⟨hx', hχx⟩ := mem_filter.mp hx
    exact pow_eq_of_mulChar_eq χ he (mem_filter.mp hx').2 a.ne_zero hχx
  change ‖∑ x : F, g x‖ ≤ ((4 * K + d : ℕ) : ℝ) * _
  rw [hsum]
  apply (phase_bound _ χ.orderOf_pos ht' hu hz hn hm).trans
  have h₁ : (Nat.sqrt (Fintype.card F) : ℝ) ≤ Real.sqrt (Fintype.card F) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast Nat.sqrt_le (Fintype.card F)
  have h₂ : 1 ≤ Real.sqrt (Fintype.card F) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (Fintype.card_pos (α := F) : 1 ≤ Fintype.card F))
  rw [Nat.cast_mul K, Nat.cast_add (Nat.sqrt _), Nat.cast_add (4 * K), Nat.cast_mul 4 K,
    add_mul, mul_comm (↑(4 : ℕ) : ℝ) (K : ℝ), mul_assoc]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg K)
    norm_num
    linarith
  · exact le_mul_of_one_le_right (Nat.cast_nonneg _) h₂

end Polynomial
