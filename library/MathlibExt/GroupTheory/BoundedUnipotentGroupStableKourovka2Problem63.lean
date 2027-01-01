/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.CharZero.Defs
public import MathlibExt.GroupTheory.StableSeriesShared
import Mathlib.Algebra.Lie.Nilpotent
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer
import MathlibExt.Algebra.Lie.BoundedEngelUniform

/-!
# Unipotent groups of bounded index in characteristic zero

This file proves `boundedUnipotentGroupFinitelyStable_holds`: a group of linear automorphisms of a
vector space over a field of characteristic zero, all of whose elements `g` satisfy
`(g - 1) ^ m = 0` for one fixed `m`, has a finite stable series. The logarithms of the group
elements span a Lie algebra of nilpotent operators; a uniform bound on the products of such
operators (from `MathlibExt.Algebra.Lie.BoundedEngelUniform`) then gives the stable series.
-/

namespace MathlibExt.GroupTheory.BoundedUnipotentGroupStableKourovka2Problem63Wanted

open MathlibExt.GroupTheory.StableSeriesShared

namespace Internal

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

section Envelope

variable {E : Type} [Ring E] [Algebra K E]

/- A product of elements of a subspace `M` lies in the matching power of `M`. -/
omit [CharZero K] in
private theorem list_prod_mem_pow (M : Submodule K E) (l : List E) (hl : ∀ x ∈ l, x ∈ M) :
    l.prod ∈ M ^ l.length := by
  induction l with
  | nil =>
    simp only [List.prod_nil, List.length_nil, pow_zero]
    exact Submodule.one_le.mp le_rfl
  | cons a l ih =>
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact Submodule.mul_mem_mul (hl a (by simp)) (ih fun x hx => hl x (by simp [hx]))

/- A power of a subspace lies in `P` once all products of that many of its elements do. -/
omit [CharZero K] in
private theorem pow_le_of_forall_list_prod_mem (M P : Submodule K E) (k : ℕ)
    (h : ∀ l : List E, l.length = k → (∀ x ∈ l, x ∈ M) → l.prod ∈ P) : M ^ k ≤ P := by
  induction k generalizing P with
  | zero =>
    rw [pow_zero, Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
    simpa using h [] rfl (by simp)
  | succ k ih =>
    rw [pow_succ', Submodule.mul_le]
    intro x hx y hy
    have := ih (P.comap (LinearMap.mulLeft K x)) (fun l hl hlM => by
      simpa using h (x :: l) (by simp [hl]) (by simpa [hx] using hlM)) hy
    simpa using this

end Envelope

/- A Lie algebra of operators with `x ^ m = 0` generates a nilpotent non-unital associative
algebra. -/
private theorem lie_nil_prod_eq_zero (L : LieSubalgebra K (Module.End K V)) (m : ℕ)
    (hm : ∀ x ∈ L, x ^ m = 0) :
    ∃ N : ℕ, ∀ f : Fin N → Module.End K V, (∀ i, f i ∈ L) → (List.ofFn f).prod = 0 :=
  LieAlgebra.BoundedEngel.Internal.prod_eq_zero_of_uniform L m hm

section Logarithm

variable {E : Type} [Ring E] [Algebra K E]

/- Evaluation at a scalar `t` of a polynomial with coefficients in `E`. -/
private noncomputable def evalAt (t : K) : Polynomial E →+* E :=
  Polynomial.eval₂RingHom' (RingHom.id E) (algebraMap K E t) fun a => (Algebra.commutes t a).symm

omit [CharZero K] in
private theorem evalAt_apply (t : K) (p : Polynomial E) :
    evalAt t p = ∑ i ∈ Finset.range (p.natDegree + 1), t ^ i • p.coeff i := by
  change p.eval₂ (RingHom.id E) (algebraMap K E t) = _
  rw [Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RingHom.id_apply, ← map_pow, Algebra.smul_def, Algebra.commutes]

omit [CharZero K] in
private theorem evalAt_C (t : K) (a : E) : evalAt t (Polynomial.C a) = a := by
  simp [evalAt_apply]

omit [CharZero K] in
private theorem evalAt_map_algebraMap (t : K) (p : Polynomial K) :
    evalAt t (p.map (algebraMap K E)) = algebraMap K E (p.eval t) := by
  change (p.map (algebraMap K E)).eval₂ (RingHom.id E) (algebraMap K E t) = _
  rw [Polynomial.eval₂_map, RingHom.id_comp, Polynomial.eval₂_hom]

/- A polynomial with coefficients in `E` whose values at all natural numbers lie in a subspace
`J` has all its coefficients in `J`. -/
private theorem coeff_mem_of_forall_natCast_mem (J : Submodule K E) (p : Polynomial E)
    (h : ∀ t : ℕ, evalAt (t : K) p ∈ J) (i : ℕ) : p.coeff i ∈ J := by
  by_cases hi : i ≤ p.natDegree
  · rw [← Submodule.Quotient.mk_eq_zero]
    refine (Module.forall_dual_apply_eq_zero_iff K _).mp fun φ => ?_
    let ψ : E →ₗ[K] K := φ ∘ₗ J.mkQ
    have hψ : ∀ x ∈ J, ψ x = 0 := fun x hx => by
      simp [ψ, (Submodule.Quotient.mk_eq_zero J).mpr hx]
    let q : Polynomial K := ∑ j ∈ Finset.range (p.natDegree + 1),
      Polynomial.C (ψ (p.coeff j)) * Polynomial.X ^ j
    have hq : q = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.infinite_of_injective_forall_mem (Nat.cast_injective (R := K)) fun t => ?_
      have h2 := hψ _ (h t)
      rw [evalAt_apply] at h2
      simp only [map_sum, map_smul, smul_eq_mul] at h2
      simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, q, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [← h2]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hc := congrArg (fun r => r.coeff i) hq
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj])
      (fun hi' => absurd (Finset.mem_range.mpr (by omega)) hi')] at hc
    simpa [ψ] using hc
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact J.zero_mem

/- The coefficient of `X` in the falling factorial `X (X - 1) ⋯ (X - j)`. -/
omit [CharZero K] in
private theorem descPochhammer_coeff_one (j : ℕ) :
    (descPochhammer K (j + 1)).coeff 1 = (-1) ^ j * (j.factorial : K) := by
  induction j with
  | zero => simp [descPochhammer_one]
  | succ j ih =>
    rw [descPochhammer_succ_right, ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_X_sub_C, ih,
      Polynomial.coeff_zero_eq_eval_zero, descPochhammer_eval_zero, ite_eq_right (by omega),
      Nat.factorial_succ]
    push_cast
    ring

variable (K) in
/- The truncated logarithm `log (1 + u) = u - u ^ 2 / 2 + ⋯` (with `m` terms). -/
private noncomputable def lg (m : ℕ) (u : E) : E :=
  ∑ k ∈ Finset.range m, ((-1) ^ k / (k + 1 : K)) • u ^ (k + 1)

variable (K) in
/- The polynomial in `t` equal to `(1 + u) ^ t` at every natural number `t` once `u ^ (m + 1) = 0`:
`∑ j ≤ m, (t choose j) u ^ j`. -/
private noncomputable def binomPoly (m : ℕ) (u : E) : Polynomial E :=
  ∑ j ∈ Finset.range (m + 1), Polynomial.C (((j.factorial : K)⁻¹) • u ^ j) *
    (descPochhammer K j).map (algebraMap K E)

private theorem evalAt_binomPoly (m : ℕ) (u : E) (hu : u ^ (m + 1) = 0) (t : ℕ) :
    evalAt (t : K) (binomPoly K m u) = (1 + u) ^ t := by
  have hterm : ∀ j, evalAt (t : K) (Polynomial.C (((j.factorial : K)⁻¹) • u ^ j) *
      (descPochhammer K j).map (algebraMap K E)) = (t.choose j : K) • u ^ j := by
    intro j
    rw [map_mul, evalAt_C, evalAt_map_algebraMap, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, ← Algebra.commutes, ← Algebra.smul_def,
      smul_smul]
    congr 1
    have : (j.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    push_cast
    field_simp
  have hzero : ∀ j, m + 1 ≤ j → u ^ j = 0 := fun j hj => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [pow_add, hu, zero_mul]
  simp only [binomPoly, map_sum, hterm]
  rw [add_comm (1 : E) u, (Commute.one_right u).add_pow]
  simp only [one_pow, mul_one]
  have hL : ∑ x ∈ Finset.range (m + 1), (t.choose x : K) • u ^ x =
      ∑ x ∈ Finset.range (m + 1 + (t + 1)), t.choose x • u ^ x := by
    rw [Finset.sum_congr rfl fun x _ => Nat.cast_smul_eq_nsmul K (t.choose x) (u ^ x)]
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro x _ hx'
    rw [Finset.mem_range, not_lt] at hx'
    rw [hzero x hx', smul_zero]
  have hR : ∑ x ∈ Finset.range (t + 1), u ^ x * (t.choose x : E) =
      ∑ x ∈ Finset.range (m + 1 + (t + 1)), t.choose x • u ^ x := by
    rw [Finset.sum_congr rfl fun x _ => (nsmul_eq_mul' (u ^ x) (t.choose x)).symm]
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro x _ hx'
    rw [Finset.mem_range, not_lt] at hx'
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_smul]
  rw [hL, hR]

omit [CharZero K] in
private theorem binomPoly_coeff_zero (m : ℕ) (u : E) : (binomPoly K m u).coeff 0 = 1 := by
  rw [binomPoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero,
      descPochhammer_eval_zero, ite_eq_right hj, map_zero, mul_zero]
  · intro h; simp at h

private theorem binomPoly_coeff_one (m : ℕ) (u : E) : (binomPoly K m u).coeff 1 = lg K m u := by
  simp only [binomPoly, lg, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_map]
  rw [Finset.sum_range_succ']
  simp only [descPochhammer_zero, Polynomial.coeff_one, one_ne_zero, ite_false, map_zero, mul_zero,
    add_zero, descPochhammer_coeff_one]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Algebra.commutes, ← Algebra.smul_def, smul_smul]
  congr 1
  have : (k.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [Nat.factorial_succ]
  push_cast
  field_simp

end Logarithm

section LogFacts

omit [CharZero K]

variable {E : Type} [Ring E] [Algebra K E]

variable (K) in
/- The truncated logarithm as a polynomial over `K`. -/
private noncomputable def logPoly (n : ℕ) : Polynomial K :=
  ∑ k ∈ Finset.range n, Polynomial.C ((-1) ^ k / (k + 1 : K)) * Polynomial.X ^ (k + 1)

private theorem lg_eq_aeval (n : ℕ) (u : E) : lg K n u = Polynomial.aeval u (logPoly K n) := by
  simp only [lg, logPoly, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
    Algebra.smul_def]

private theorem logPoly_succ_eq (n : ℕ) :
    ∃ Q : Polynomial K, logPoly K (n + 1) = Polynomial.X + Polynomial.X ^ 2 * Q := by
  refine ⟨∑ k ∈ Finset.range n,
    Polynomial.C ((-1) ^ (k + 1) / ((k + 1 : ℕ) + 1 : K)) * Polynomial.X ^ k, ?_⟩
  rw [logPoly, Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp
  · exact Finset.sum_congr rfl fun k _ => by ring

private theorem pow_eq_logPoly_pow_add (n j : ℕ) : ∃ R : Polynomial K,
    (Polynomial.X : Polynomial K) ^ j = logPoly K (n + 1) ^ j + Polynomial.X ^ (j + 1) * R := by
  obtain ⟨Q, hQ⟩ := logPoly_succ_eq (K := K) n
  obtain ⟨S, hS⟩ := sub_dvd_pow_sub_pow (1 + Polynomial.X * Q) (1 : Polynomial K) j
  rw [one_pow, add_sub_cancel_left] at hS
  have h1 : (1 + Polynomial.X * Q) ^ j = 1 + Polynomial.X * Q * S := by
    rw [← hS]; ring
  refine ⟨-(Q * S), ?_⟩
  rw [hQ, show (Polynomial.X + Polynomial.X ^ 2 * Q : Polynomial K) =
    Polynomial.X * (1 + Polynomial.X * Q) by ring, mul_pow, h1]
  ring

/- `u` is a linear combination of the powers of `log (1 + u)`, when `u` is nilpotent. -/
private theorem mem_span_lg_pow (n N : ℕ) (u : E) (hu : u ^ N = 0) :
    u ∈ Submodule.span K (Set.range fun i : ℕ => lg K (n + 1) u ^ (i + 1)) := by
  set Y := Submodule.span K (Set.range fun i : ℕ => lg K (n + 1) u ^ (i + 1))
  have hyY : ∀ k, 1 ≤ k → lg K (n + 1) u ^ k ∈ Y := fun k hk => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 1 + i = i + 1 by omega]
    exact Submodule.subset_span ⟨i, rfl⟩
  have key : ∀ d k, N - d ≤ k → 1 ≤ k → u ^ k ∈ Y := by
    intro d
    induction d with
    | zero =>
      intro k hk _
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (by omega : N ≤ k)
      rw [pow_add, hu, zero_mul]
      exact Y.zero_mem
    | succ d ih =>
      intro k hk hk1
      by_cases hkd : N - d ≤ k
      · exact ih k hkd hk1
      obtain ⟨R, hR⟩ := pow_eq_logPoly_pow_add (K := K) n k
      have h := congrArg (Polynomial.aeval u) hR
      simp only [map_add, map_mul, map_pow, Polynomial.aeval_X] at h
      rw [← lg_eq_aeval, Polynomial.aeval_eq_sum_range, Finset.mul_sum] at h
      rw [h]
      refine Y.add_mem (hyY k hk1) (Y.sum_mem fun i _ => ?_)
      rw [mul_smul_comm, ← pow_add]
      exact Y.smul_mem _ (ih _ (by omega) (by omega))
  simpa using key N 1 (by omega) le_rfl

/- `log (1 + u)` is nilpotent with the index of `u`. -/
private theorem lg_pow_eq_zero (n N : ℕ) (u : E) (hu : u ^ N = 0) : lg K n u ^ N = 0 := by
  set W : Polynomial K := ∑ k ∈ Finset.range n,
    Polynomial.C ((-1) ^ k / (k + 1 : K)) * Polynomial.X ^ k
  have hX : logPoly K n = Polynomial.X * W := by
    rw [logPoly, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h1 : lg K n u = u * Polynomial.aeval u W := by
    rw [lg_eq_aeval, hX, map_mul, Polynomial.aeval_X]
  have hc : Commute u (Polynomial.aeval u W) := by
    have := congrArg (Polynomial.aeval u) (mul_comm Polynomial.X W)
    rw [map_mul, map_mul, Polynomial.aeval_X] at this
    exact this
  rw [h1, hc.mul_pow, hu, zero_mul]

/- The logarithm commutes with conjugation. -/
private theorem lg_conj (n : ℕ) (u a b : E) (hab : b * a = 1) :
    lg K n (a * u * b) = a * lg K n u * b := by
  have hp : ∀ k, (a * u * b) ^ (k + 1) = a * u ^ (k + 1) * b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ u (k + 1)]
      generalize u ^ (k + 1) = v
      calc a * v * b * (a * u * b) = a * v * (b * a) * u * b := by noncomm_ring
        _ = a * (v * u) * b := by rw [hab]; noncomm_ring
  simp only [lg, hp, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

end LogFacts

section PolyCoeff

variable {E : Type} [Ring E] [Algebra K E]

omit [CharZero K] in
private theorem coeff_zero_pow' (p : Polynomial E) (n : ℕ) : (p ^ n).coeff 0 = p.coeff 0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Polynomial.mul_coeff_zero, ih, pow_succ]

omit [CharZero K] in
private theorem coeff_one_mul' (p q : Polynomial E) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]
  simp

omit [CharZero K] in
private theorem exists_eq_X_mul (p : Polynomial E) (hp : p.coeff 0 = 0) :
    ∃ q : Polynomial E, p = Polynomial.X * q := by
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hp
  exact ⟨q, hq⟩

omit [CharZero K] in
private theorem coeff_pow_self (p : Polynomial E) (hp : p.coeff 0 = 0) (n : ℕ) :
    (p ^ n).coeff n = p.coeff 1 ^ n := by
  obtain ⟨q, rfl⟩ := exists_eq_X_mul p hp
  rw [(Polynomial.commute_X q).mul_pow, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl,
    Nat.sub_self, coeff_zero_pow', show (1 : ℕ) = 0 + 1 from rfl, Polynomial.coeff_X_mul]

omit [CharZero K] in
private theorem coeff_one_pow_eq_zero (p : Polynomial E) (hp : p.coeff 0 = 0) (k : ℕ) :
    (p ^ (k + 2)).coeff 1 = 0 := by
  obtain ⟨q, rfl⟩ := exists_eq_X_mul p hp
  rw [(Polynomial.commute_X q).mul_pow, Polynomial.coeff_X_pow_mul', ite_eq_right (by omega)]

omit [CharZero K] in
private theorem coeff_one_pow_of_coeff_zero_eq_one (p : Polynomial E) (hp : p.coeff 0 = 1) (c : ℕ) :
    (p ^ c).coeff 1 = c • p.coeff 1 := by
  induction c with
  | zero => rw [pow_zero, Polynomial.coeff_one, ite_eq_right one_ne_zero, zero_smul]
  | succ c ih =>
    rw [pow_succ, coeff_one_mul', ih, coeff_zero_pow', hp, one_pow, one_mul, mul_one, succ_nsmul,
      add_comm]

omit [CharZero K] in
private theorem coeff_list_prod (l : List (Polynomial E)) (hl : ∀ p ∈ l, p.coeff 0 = 1) :
    l.prod.coeff 0 = 1 ∧ l.prod.coeff 1 = (l.map fun p => p.coeff 1).sum := by
  induction l with
  | nil => simp [Polynomial.coeff_one]
  | cons p l ih =>
    obtain ⟨h0, h1⟩ := ih fun q hq => hl q (by simp [hq])
    have hp := hl p (by simp)
    refine ⟨by rw [List.prod_cons, Polynomial.mul_coeff_zero, hp, h0, one_mul], ?_⟩
    rw [List.prod_cons, coeff_one_mul', hp, h0, h1, one_mul, mul_one, List.map_cons,
      List.sum_cons, add_comm]

private theorem eq_zero_of_forall_natCast (F : Polynomial E) (h : ∀ t : ℕ, evalAt (t : K) F = 0) :
    F = 0 := by
  ext i
  have := coeff_mem_of_forall_natCast_mem (⊥ : Submodule K E) F (fun t => by simp [h t]) i
  simpa using this

end PolyCoeff

omit [CharZero K] in
private theorem evalAt_X {E : Type} [Ring E] [Algebra K E] (t : K) :
    evalAt t (Polynomial.X : Polynomial E) = algebraMap K E t := by
  change (Polynomial.X : Polynomial E).eval₂ (RingHom.id E) (algebraMap K E t) = _
  rw [Polynomial.eval₂_X]

/- The `K`-span of the logarithms of a bounded unipotent group is a Lie algebra of operators
with `x ^ m = 0`, whose generated algebra contains every `g - 1`. -/
private theorem exists_lie_of_unipotent (G : Subgroup (V ≃ₗ[K] V)) (m : ℕ)
    (hG : ∀ g ∈ G, ((g : V →ₗ[K] V) - 1) ^ m = 0) :
    ∃ (L : LieSubalgebra K (Module.End K V)) (m' : ℕ), (∀ x ∈ L, x ^ m' = 0) ∧
      ∀ N : ℕ, (∀ f : Fin N → Module.End K V, (∀ i, f i ∈ L) → (List.ofFn f).prod = 0) →
        ∀ g : Fin N → V ≃ₗ[K] V, (∀ i, g i ∈ G) →
          (List.ofFn fun i => ((g i : V →ₗ[K] V) - 1)).prod = 0 := by
  classical
  let φ : (V ≃ₗ[K] V) →* Module.End K V := LinearEquiv.automorphismGroup.toLinearMapMonoidHom
  have hφ : ∀ g : V ≃ₗ[K] V, φ g = (g : V →ₗ[K] V) := fun g => rfl
  have hinv : ∀ g : V ≃ₗ[K] V, φ g⁻¹ * φ g = 1 := fun g => by
    rw [← map_mul, inv_mul_cancel, map_one]
  have hinv' : ∀ g : V ≃ₗ[K] V, φ g * φ g⁻¹ = 1 := fun g => by
    rw [← map_mul, mul_inv_cancel, map_one]
  have hGm : ∀ g ∈ G, (φ g - 1) ^ m = 0 := fun g hg => by rw [hφ]; exact hG g hg
  have hG2 : ∀ g ∈ G, (φ g - 1) ^ (m + 1 + 1) = 0 := fun g hg => by
    rw [show m + 1 + 1 = m + 2 from rfl, pow_add, hGm g hg, zero_mul]
  let y : (V ≃ₗ[K] V) → Module.End K V := fun g => lg K (m + 1) (φ g - 1)
  let S : Submodule K (Module.End K V) := Submodule.span K (y '' (G : Set (V ≃ₗ[K] V)))
  have hyS : ∀ g ∈ G, y g ∈ S := fun g hg => Submodule.subset_span ⟨g, hg, rfl⟩
  let P : (V ≃ₗ[K] V) → Polynomial (Module.End K V) := fun g => binomPoly K (m + 1) (φ g - 1)
  have hPev : ∀ g ∈ G, ∀ t : ℕ, evalAt (t : K) (P g) = φ (g ^ t) := fun g hg t => by
    simp only [P]
    rw [evalAt_binomPoly (K := K) (m + 1) _ (hG2 g hg), add_sub_cancel, map_pow]
  have hP0 : ∀ g, (P g).coeff 0 = 1 := fun g => binomPoly_coeff_zero _ _
  have hP1 : ∀ g, (P g).coeff 1 = y g := fun g => binomPoly_coeff_one _ _
  -- `log (g⁻¹) = - log g`
  have hyinv : ∀ g ∈ G, y g⁻¹ = -y g := fun g hg => by
    have hPQ : P g * P g⁻¹ = 1 := by
      have := eq_zero_of_forall_natCast (P g * P g⁻¹ - 1) fun t => by
        rw [map_sub, map_mul, hPev g hg, hPev g⁻¹ (G.inv_mem hg), map_one, inv_pow,
          ← map_mul, mul_inv_cancel, map_one, sub_self]
      exact sub_eq_zero.mp this
    have h1 := congrArg (fun p => p.coeff 1) hPQ
    simp only [coeff_one_mul', hP0, hP1, one_mul, mul_one, Polynomial.coeff_one, one_ne_zero,
      ite_false] at h1
    exact eq_neg_of_add_eq_zero_left h1
  -- brackets of logarithms
  have hbr : ∀ g ∈ G, ∀ h ∈ G, y g * y h - y h * y g ∈ S := fun g hg h hh => by
    let C := P g * Polynomial.C (y h) * P g⁻¹
    have hC : ∀ t : ℕ, evalAt (t : K) C ∈ S := fun t => by
      have hmem : g ^ t * h * (g ^ t)⁻¹ ∈ G :=
        G.mul_mem (G.mul_mem (G.pow_mem hg t) hh) (G.inv_mem (G.pow_mem hg t))
      have heq : evalAt (t : K) C = y (g ^ t * h * (g ^ t)⁻¹) := by
        simp only [C, map_mul, evalAt_C, hPev g hg, hPev g⁻¹ (G.inv_mem hg), inv_pow, y]
        rw [← lg_conj (K := K) (m + 1) (φ h - 1) (φ (g ^ t)) (φ (g ^ t)⁻¹) (hinv _)]
        congr 1
        rw [mul_sub, sub_mul, mul_one, hinv']
      rw [heq]
      exact hyS _ hmem
    have h1 := coeff_mem_of_forall_natCast_mem S C hC 1
    have hC1 : C.coeff 1 = y g * y h - y h * y g := by
      simp only [C]
      rw [coeff_one_mul', coeff_one_mul', Polynomial.mul_coeff_zero, hP0, hP1, hP0, hP1,
        hyinv g hg, Polynomial.coeff_C_zero, Polynomial.coeff_C, ite_eq_right one_ne_zero]
      noncomm_ring
    rw [← hC1]
    exact h1
  have hbrS : ∀ x ∈ S, ∀ x' ∈ S, x * x' - x' * x ∈ S := by
    intro x hx x' hx'
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      induction hx' using Submodule.span_induction with
      | mem x' hx' =>
        obtain ⟨h, hh, rfl⟩ := hx'
        exact hbr g hg h hh
      | zero => simp
      | add a b _ _ ha hb =>
        have : y g * (a + b) - (a + b) * y g = (y g * a - a * y g) + (y g * b - b * y g) := by
          noncomm_ring
        rw [this]; exact S.add_mem ha hb
      | smul r a _ ha =>
        have : y g * (r • a) - (r • a) * y g = r • (y g * a - a * y g) := by
          rw [mul_smul_comm, smul_mul_assoc, smul_sub]
        rw [this]; exact S.smul_mem r ha
    | zero => simp
    | add a b _ _ ha hb =>
      have : (a + b) * x' - x' * (a + b) = (a * x' - x' * a) + (b * x' - x' * b) := by
        noncomm_ring
      rw [this]; exact S.add_mem ha hb
    | smul r a _ ha =>
      have : (r • a) * x' - x' * (r • a) = r • (a * x' - x' * a) := by
        rw [mul_smul_comm, smul_mul_assoc, smul_sub]
      rw [this]; exact S.smul_mem r ha
  let L : LieSubalgebra K (Module.End K V) :=
    { S with
      lie_mem' := fun {x x'} hx hx' => by
        rw [Ring.lie_def]
        exact hbrS x hx x' hx' }
  -- nilpotency, first for natural coefficients
  have hB1 : ∀ (n : ℕ) (g : Fin n → V ≃ₗ[K] V), (∀ i, g i ∈ G) → ∀ c : Fin n → ℕ,
      (∑ i, (c i : K) • y (g i)) ^ m = 0 := by
    intro n g hg c
    let H : Polynomial (Module.End K V) := (List.ofFn fun i => P (g i) ^ c i).prod
    have hHev : ∀ t : ℕ, evalAt (t : K) H = φ ((List.ofFn fun i => g i ^ (t * c i)).prod) :=
      fun t => by
        simp only [H]
        rw [map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
        refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
        simp only [Function.comp_apply, map_pow, hPev _ (hg i), pow_mul]
    have hHmem : ∀ t : ℕ, (List.ofFn fun i => g i ^ (t * c i)).prod ∈ G := fun t =>
      G.list_prod_mem fun x hx => by
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hx
        exact G.pow_mem (hg i) _
    have hH := coeff_list_prod (List.ofFn fun i => P (g i) ^ c i) (fun p hp => by
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hp
      rw [coeff_zero_pow', hP0, one_pow])
    have hH1 : H.coeff 1 = ∑ i, (c i : K) • y (g i) := by
      simp only [H]
      rw [hH.2, List.map_ofFn, List.sum_ofFn]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Function.comp_apply]
      rw [coeff_one_pow_of_coeff_zero_eq_one _ (hP0 _), hP1, Nat.cast_smul_eq_nsmul]
    let D := H - 1
    have hH0 : H.coeff 0 = 1 := hH.1
    have hD0 : D.coeff 0 = 0 := by
      simp [D, hH0]
    let LG : Polynomial (Module.End K V) := ∑ k ∈ Finset.range (m + 1),
      Polynomial.C (algebraMap K (Module.End K V) ((-1) ^ k / (k + 1 : K))) * D ^ (k + 1)
    have hLGev : ∀ t : ℕ, evalAt (t : K) LG = lg K (m + 1) (evalAt (t : K) H - 1) := fun t => by
      simp only [LG, D, map_sum, map_mul, evalAt_C, map_pow, map_sub, map_one, lg,
        Algebra.smul_def]
    have hLGm : LG ^ m = 0 := eq_zero_of_forall_natCast _ fun t => by
      rw [map_pow, hLGev, hHev]
      exact lg_pow_eq_zero _ _ _ (hGm _ (hHmem t))
    have hLG0 : LG.coeff 0 = 0 := by
      simp only [LG, Polynomial.finsetSum_coeff, Polynomial.mul_coeff_zero, coeff_zero_pow', hD0,
        zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero]
    have hLG1 : LG.coeff 1 = H.coeff 1 := by
      simp only [LG, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single 0]
      · simp [D, Polynomial.coeff_one]
      · intro k _ hk
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        rw [Polynomial.coeff_C_mul, show k' + 1 + 1 = k' + 2 from rfl,
          coeff_one_pow_eq_zero D hD0 k', mul_zero]
      · intro h; simp at h
    have := congrArg (fun p => p.coeff m) hLGm
    simp only [Polynomial.coeff_zero] at this
    rw [coeff_pow_self LG hLG0, hLG1, hH1] at this
    exact this
  -- then for arbitrary coefficients, one coordinate at a time
  have hB2 : ∀ (n : ℕ) (g : Fin n → V ≃ₗ[K] V), (∀ i, g i ∈ G) → ∀ a : Fin n → K,
      (∑ i, a i • y (g i)) ^ m = 0 := by
    intro n g hg
    have key : ∀ j ≤ n, ∀ a : Fin n → K, (∀ i : Fin n, j ≤ i.val → ∃ c : ℕ, a i = c) →
        (∑ i, a i • y (g i)) ^ m = 0 := by
      intro j
      induction j with
      | zero =>
        intro _ a ha
        choose c hc using fun i => ha i (Nat.zero_le _)
        rw [show a = fun i => (c i : K) from funext hc]
        exact hB1 n g hg c
      | succ j ih =>
        intro hj a ha
        let i₀ : Fin n := ⟨j, by omega⟩
        let R := ∑ i, (Function.update a i₀ 0) i • y (g i)
        have hsplit : ∀ s : K, ∑ i, (Function.update a i₀ s) i • y (g i) = R + s • y (g i₀) := by
          intro s
          have hpt : ∀ i, (Function.update a i₀ s) i • y (g i) =
              (Function.update a i₀ 0) i • y (g i) + (Pi.single i₀ s : Fin n → K) i • y (g i) := by
            intro i
            by_cases h : i = i₀
            · subst h; simp
            · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]
          rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib]
          congr 1
          rw [Fintype.sum_eq_single i₀ (fun i hi => by simp [Pi.single_eq_of_ne hi])]
          simp
        have hzero : ∀ t : ℕ, (R + (t : K) • y (g i₀)) ^ m = 0 := fun t => by
          rw [← hsplit]
          apply ih (by omega)
          intro i hi
          by_cases h : i = i₀
          · exact ⟨t, by rw [h, Function.update_self]⟩
          · have hne : i.val ≠ j := fun h' => h (Fin.ext h')
            obtain ⟨c, hc⟩ := ha i (by omega)
            exact ⟨c, by rw [Function.update_of_ne h, hc]⟩
        let F : Polynomial (Module.End K V) :=
          (Polynomial.C R + Polynomial.X * Polynomial.C (y (g i₀))) ^ m
        have hFev : ∀ s : K, evalAt s F = (R + s • y (g i₀)) ^ m := fun s => by
          simp only [F, map_pow, map_add, map_mul, evalAt_C, evalAt_X, Algebra.smul_def]
        have hF : F = 0 := eq_zero_of_forall_natCast F fun t => by rw [hFev]; exact hzero t
        have h2 := hFev (a i₀)
        rw [hF, map_zero] at h2
        rw [show a = Function.update a i₀ (a i₀) by simp, hsplit]
        exact h2.symm
    exact fun a => key n le_rfl a fun i hi => absurd hi (by have := i.isLt; omega)
  have hS : ∀ x ∈ S, x ^ m = 0 := by
    intro x hx
    obtain ⟨n, a, f, rfl⟩ := (Submodule.mem_span_set' (R := K)).mp hx
    choose g hg hgy using fun i => (f i).2
    have : ∑ i, a i • (f i : Module.End K V) = ∑ i, a i • y (g i) :=
      Finset.sum_congr rfl fun i _ => by rw [hgy i]
    rw [this]
    exact hB2 n g hg a
  refine ⟨L, m, hS, fun N hN g hg => ?_⟩
  -- every `g - 1` lies in `S * A`, where `A` is the algebra generated by `S`
  let A : Subalgebra K (Module.End K V) := Algebra.adjoin K (S : Set (Module.End K V))
  let A' : Submodule K (Module.End K V) := Subalgebra.toSubmodule A
  have hSA : ∀ x ∈ S, x ∈ A' := fun x hx => Algebra.subset_adjoin hx
  have hAA : A' * A' ≤ A' := Submodule.mul_le.mpr fun a ha b hb => A.mul_mem ha hb
  have hAS : A' * S ≤ S * A' := by
    rw [Submodule.mul_le]
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact fun x hx => Submodule.mul_mem_mul ha (hSA x hx)
    | algebraMap r =>
      intro x hx
      rw [Algebra.commutes]
      exact Submodule.mul_mem_mul hx (A.algebraMap_mem r)
    | add a b _ _ ha hb =>
      intro x hx
      rw [add_mul]
      exact add_mem (ha x hx) (hb x hx)
    | mul a b _ _ ha hb =>
      intro x hx
      rw [mul_assoc]
      have hbx := hb x hx
      have hle : ∀ z ∈ S * A', a * z ∈ S * A' := by
        intro z hz
        induction hz using Submodule.mul_induction_on' with
        | mem_mul_mem s hs c hc =>
          rw [← mul_assoc]
          have h1 : a * s * c ∈ S * A' * A' := Submodule.mul_mem_mul (ha s hs) hc
          have h2 : S * A' * A' ≤ S * A' := by rw [mul_assoc]; exact mul_le_mul' le_rfl hAA
          exact h2 h1
        | add z w _ _ hz hw => rw [mul_add]; exact add_mem hz hw
      exact hle _ hbx
  have hgS : ∀ i, φ (g i) - 1 ∈ S * A' := fun i => by
    have hmem := mem_span_lg_pow (K := K) m m (φ (g i) - 1) (hGm _ (hg i))
    refine Submodule.span_le.mpr ?_ hmem
    rintro _ ⟨j, rfl⟩
    dsimp only
    rw [pow_succ']
    exact Submodule.mul_mem_mul (hyS _ (hg i)) (A.pow_mem (hSA _ (hyS _ (hg i))) j)
  have hpow : ∀ k, (S * A') ^ k ≤ S ^ k * A' := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, one_mul]; exact Submodule.one_le.mpr A.one_mem
    | succ k ih =>
      calc (S * A') ^ (k + 1) = (S * A') ^ k * (S * A') := pow_succ _ _
        _ ≤ S ^ k * A' * (S * A') := mul_le_mul' ih le_rfl
        _ = S ^ k * (A' * S) * A' := by simp only [mul_assoc]
        _ ≤ S ^ k * (S * A') * A' := mul_le_mul' (mul_le_mul' le_rfl hAS) le_rfl
        _ = S ^ (k + 1) * (A' * A') := by rw [pow_succ]; simp only [mul_assoc]
        _ ≤ S ^ (k + 1) * A' := mul_le_mul' le_rfl hAA
  have hSN : S ^ N = ⊥ := by
    refine le_bot_iff.mp (pow_le_of_forall_list_prod_mem S ⊥ N fun l hl hlS => ?_)
    subst hl
    have := hN l.get (fun i => hlS _ (List.get_mem _ _))
    rw [List.ofFn_get] at this
    rw [this]
    exact Submodule.zero_mem _
  have hmem := list_prod_mem_pow (S * A') (List.ofFn fun i => φ (g i) - 1) (fun x hx => by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hx
    exact hgS i)
  rw [List.length_ofFn] at hmem
  have := hpow N hmem
  rw [hSN, Submodule.bot_mul, Submodule.mem_bot] at this
  exact this

/- Products of `N` factors `g - 1` vanishing give a stable series. -/
omit [CharZero K] in
private theorem hasStableSeries_of_prod (G : Subgroup (V ≃ₗ[K] V)) (N : ℕ)
    (h : ∀ g : Fin N → V ≃ₗ[K] V, (∀ i, g i ∈ G) →
      (List.ofFn fun i => ((g i : V →ₗ[K] V) - 1)).prod = 0) :
    HasStableSeries (G : Set (V ≃ₗ[K] V)) := by
  classical
  -- `T k` is spanned by the images of products of `k` factors `g - 1`.
  let T : ℕ → Submodule K V := fun k => Nat.rec ⊤
    (fun _ W => ⨆ g ∈ G, W.map ((g : V →ₗ[K] V) - 1)) k
  have hT0 : T 0 = ⊤ := rfl
  have hTs : ∀ k, T (k + 1) = ⨆ g ∈ G, (T k).map ((g : V →ₗ[K] V) - 1) := fun _ => rfl
  have hmono : ∀ k, T (k + 1) ≤ T k := by
    intro k
    induction k with
    | zero => exact le_top
    | succ k ih =>
      rw [hTs (k + 1), hTs k]
      exact iSup₂_mono fun g _ => Submodule.map_mono ih
  have hker : ∀ k (φ : Module.End K V), (∀ g : Fin k → V ≃ₗ[K] V, (∀ i, g i ∈ G) →
      φ * (List.ofFn fun i => ((g i : V →ₗ[K] V) - 1)).prod = 0) → T k ≤ LinearMap.ker φ := by
    intro k
    induction k with
    | zero =>
      intro φ hφ
      have := hφ Fin.elim0 (fun i => i.elim0)
      simp only [List.ofFn_zero, List.prod_nil, mul_one] at this
      simp [this, hT0]
    | succ k ih =>
      intro φ hφ
      rw [hTs k]
      refine iSup₂_le fun g hg => ?_
      rw [Submodule.map_le_iff_le_comap, ← LinearMap.ker_comp]
      refine ih (φ * ((g : V →ₗ[K] V) - 1)) fun g' hg' => ?_
      have := hφ (Fin.cons g g') (fun i => Fin.cases hg hg' i)
      simpa [List.ofFn_succ, mul_assoc] using this
  have hTN : T N = ⊥ := by
    have := hker N 1 (fun g hg => by rw [one_mul]; exact h g hg)
    rw [Module.End.one_eq_id, LinearMap.ker_id] at this
    exact le_bot_iff.mp this
  refine ⟨N, fun i => T (N - i), by simpa using hTN, by simp [hT0], ?_, ?_⟩
  · intro i
    have : N - (i : ℕ) = (N - ((i : ℕ) + 1)) + 1 := by omega
    simp only [Fin.val_castSucc, Fin.val_succ]
    rw [this]
    exact hmono _
  · intro i g hg w hw
    have hi : N - (i : ℕ) = (N - ((i : ℕ) + 1)) + 1 := by omega
    simp only [Fin.val_castSucc, Fin.val_succ] at hw ⊢
    rw [hi, hTs]
    refine Submodule.mem_iSup_of_mem g (Submodule.mem_iSup_of_mem hg ?_)
    exact ⟨w, hw, by simp⟩

private theorem boundedUnipotentGroupFinitelyStable_of (G : Subgroup (V ≃ₗ[K] V)) (m : ℕ)
    (hG : ∀ g ∈ G, ((g : V →ₗ[K] V) - 1) ^ m = 0) :
    HasStableSeries (G : Set (V ≃ₗ[K] V)) := by
  obtain ⟨L, m', hL, hprod⟩ := exists_lie_of_unipotent G m hG
  obtain ⟨N, hN⟩ := lie_nil_prod_eq_zero L m' hL
  exact hasStableSeries_of_prod (K := K) G N (hprod N hN)

end Internal

/-- The Archive's strengthening of Kourovka 2.63: such a group `G` is finitely stable, that is,
`G` itself has a finite stable series. -/
@[expose] public def boundedUnipotentGroupFinitelyStable : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (V : Type) [AddCommGroup V] [Module K V]
    (G : Subgroup (V ≃ₗ[K] V)) (m : ℕ), (∀ g ∈ G, ((g : V →ₗ[K] V) - 1) ^ m = 0) →
      HasStableSeries (G : Set (V ≃ₗ[K] V))

/--
Resolved true: the Kourovka Archive adds that such a group is even finitely stable, as follows from
Zel'manov (1990). Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory:
The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem
2.63 (B. I. Plotkin); resolution: H. Heineken, Arch. Math. (Basel) 13 (1962), 29-37; E. I.
Zel'manov, Math. USSR-Sb. 66 (1990), no. 1, 159-168, Kourovka Archive, Problem 2.63: Yes, it must,
which follows from Heineken; moreover, such a group is even finitely stable, as follows from
Zel'manov, https://arxiv.org/abs/1401.0300v49.
-/
public theorem boundedUnipotentGroupFinitelyStable_holds :
    boundedUnipotentGroupFinitelyStable := by
  intro K _ _ V _ _ G m hG
  exact Internal.boundedUnipotentGroupFinitelyStable_of G m hG

/-!
## Local finite stability

UnsolvedMath record UM-00700133 (`KOU-2.63`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

/-- Kourovka 2.63 (B. I. Plotkin): a group `G` of automorphisms of a vector space over a field of
characteristic `0` all of whose elements are unipotent with uniformly bounded index
(`(g - 1)ᵐ = 0` for all `g ∈ G`, `m` fixed) is locally finitely stable: every finitely generated
subgroup of `G` has a finite stable series. -/
@[expose] public def boundedUnipotentGroupLocallyFinitelyStable : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (V : Type) [AddCommGroup V] [Module K V]
    (G : Subgroup (V ≃ₗ[K] V)) (m : ℕ), (∀ g ∈ G, ((g : V →ₗ[K] V) - 1) ^ m = 0) →
      ∀ s : Finset (V ≃ₗ[K] V), (s : Set (V ≃ₗ[K] V)) ⊆ G →
        HasStableSeries (Subgroup.closure (s : Set (V ≃ₗ[K] V)) : Set (V ≃ₗ[K] V))

/--
Over a field of characteristic zero, every finitely generated subgroup of a group of linear
automorphisms with uniformly bounded unipotency index has a finite stable series.

Source: The Kourovka Notebook, 21st issue, Problem 2.63 (not read; unverified).
Resolution: H. Heineken, Arch. Math. (Basel) 13 (1962), 29-37 (not read; unverified).
For finite stability of the whole group, E. I. Zel'manov, Math. USSR-Sb. 66 (1990), no. 1,
159-168 (not read; unverified).
-/
public theorem boundedUnipotentGroupLocallyFinitelyStable_holds :
    boundedUnipotentGroupLocallyFinitelyStable := by
  intro K _ _ V _ _ G m hG s hs
  exact boundedUnipotentGroupFinitelyStable_holds K V (Subgroup.closure ↑s) m
    fun g hg => hG g ((Subgroup.closure_le G).mpr hs hg)

end MathlibExt.GroupTheory.BoundedUnipotentGroupStableKourovka2Problem63Wanted
