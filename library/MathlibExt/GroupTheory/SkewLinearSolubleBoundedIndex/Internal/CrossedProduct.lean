/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Cyclic crossed products inside a matrix algebra

Let `ι` be a ring map from a field `L` to the `l × l` matrices over a division ring, `l ≠ 0`, and
let a matrix `v` act on `L` as an automorphism `σ`, that is `v * ι a = ι (σ a) * v` for all `a`. Let
`n ≠ 0`, `σ ^ n = 1`, and let some `ξ ∈ L` be fixed by `σ ^ i` only when `n ∣ i`. If `v ^ n = ι ε`
with `ε ≠ 0`, and `ε` is a norm, `ε = x * σ x * ⋯ * σ ^ (n - 1) x`, then `n ≤ l` (`split_bound`).

Replacing `v` by `ι x⁻¹ * v` gives the case `v ^ n = 1`. There the powers `ξ ^ i`, `i < n`, and a
dual family for the trace give `n` nonzero orthogonal idempotents, and `l × l` matrices have at most
`l` of these (`card_le_of_orthogonal`).

Three facts on automorphisms are used with it: `v ^ k` acts as `σ ^ k` (`pow_mul_eq`); if `ξ` has
prime order `q` and `σ ^ i` fixes it only when `N ∣ i`, then `N ∣ q - 1`
(`dvd_sub_one_of_faithful`); if `σ ^ p ^ (t + 1) = 1` for a prime `p` and `σ ^ p ^ t` moves `ξ`,
then `σ ^ i` fixes `ξ` only when `p ^ (t + 1) ∣ i` (`dvd_of_pow_fixed`).
-/

open scoped Matrix

namespace MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal

variable {L E : Type*} [Field L] [DivisionRing E] {l n : ℕ}

-- Conjugation by powers of `w` follows the powers of `σ`.
public theorem pow_mul_eq {R : Type*} [Ring R] (ι : L →+* R) (σ : L ≃+* L) (w : R)
    (hc : ∀ a, w * ι a = ι (σ a) * w) (k : ℕ) (a : L) :
    w ^ k * ι a = ι ((σ ^ k) a) * w ^ k := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    calc _ = w ^ k * (ι (σ a) * w) := by rw [pow_succ, mul_assoc, hc]
      _ = ι ((σ ^ k) (σ a)) * (w ^ k * w) := by rw [← mul_assoc, ih, mul_assoc]
      _ = _ := by rw [pow_succ, pow_succ]; rfl

-- With `w ^ n = 1`, the sum `S` of the first `n` powers of `w` satisfies
-- `S * ι y * S = ι (∑ k < n, σ ^ k y) * S`.
private theorem sum_pow_mul_mul_sum_pow (ι : L →+* Matrix (Fin l) (Fin l) E) (σ : L ≃+* L)
    (w : Matrix (Fin l) (Fin l) E) (hc : ∀ a, w * ι a = ι (σ a) * w) (hw : w ^ n = 1) (y : L) :
    (∑ k ∈ Finset.range n, w ^ k) * ι y * (∑ k ∈ Finset.range n, w ^ k) =
      ι (∑ k ∈ Finset.range n, (σ ^ k) y) * (∑ k ∈ Finset.range n, w ^ k) := by
  have hS1 : w * (∑ j ∈ Finset.range n, w ^ j) = ∑ j ∈ Finset.range n, w ^ j := by
    rw [Finset.mul_sum]
    simp_rw [← pow_succ']
    have h : (∑ j ∈ Finset.range n, w ^ (j + 1)) + w ^ 0 =
        (∑ j ∈ Finset.range n, w ^ j) + w ^ n := by
      rw [← Finset.sum_range_succ', Finset.sum_range_succ]
    rw [hw, pow_zero] at h
    exact add_right_cancel h
  have hS (k : ℕ) : w ^ k * (∑ j ∈ Finset.range n, w ^ j) = ∑ j ∈ Finset.range n, w ^ j := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, hS1, ih]
  rw [Finset.sum_mul, Finset.sum_mul, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_mul_eq ι σ w hc, mul_assoc, hS]

-- A trace-dual pair of families for an automorphism of exact order `n` on some element.
private theorem exists_trace_dual [NeZero n] (σ : L ≃+* L) (ξ : L) (hσ : σ ^ n = 1)
    (hξ : ∀ i : ℕ, (σ ^ i) ξ = ξ → n ∣ i) :
    ∃ b c : Fin n → L, (∀ k : ℕ, k < n →
        ∑ i, b i * (σ ^ k) (c i) = if k = 0 then 1 else 0) ∧
      (∀ i j, ∑ k ∈ Finset.range n, (σ ^ k) (c i * b j) = if i = j then 1 else 0) ∧
      (∀ i, c i ≠ 0) ∧ ∀ i, b i ≠ 0 := by
  classical
  have hmod (a : ℕ) : σ ^ a = σ ^ (a % n) := pow_eq_pow_mod a hσ
  let v : Fin n → L := fun k => (σ ^ (k : ℕ)) ξ
  have hv : Function.Injective v := by
    have key (a b : Fin n) (hab : (a : ℕ) ≤ b) (h : v a = v b) : a = b := by
      have h1 : (σ ^ (a : ℕ)) ((σ ^ ((b : ℕ) - a)) ξ) = (σ ^ (a : ℕ)) ξ := by
        rw [← RingAut.mul_apply, ← pow_add, Nat.add_sub_cancel' hab]
        exact h.symm
      have h2 := hξ _ ((σ ^ (a : ℕ)).injective h1)
      have h3 : (b : ℕ) - a < n := lt_of_le_of_lt (Nat.sub_le _ _) b.isLt
      have h4 : (b : ℕ) - a = 0 := Nat.eq_zero_of_dvd_of_lt h2 h3
      exact Fin.ext (by omega)
    intro a b h
    rcases le_total (a : ℕ) b with hab | hab
    · exact key a b hab h
    · exact (key b a hab h.symm).symm
  let c : Fin n → L := fun i => ξ ^ (i : ℕ)
  let N : Matrix (Fin n) (Fin n) L := Matrix.vandermonde v
  have hN (k i : Fin n) : N k i = (σ ^ (k : ℕ)) (c i) := by
    simp [N, c, v, Matrix.vandermonde_apply, map_pow]
  have hdet : IsUnit N.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hv)
  let b : Fin n → L := N⁻¹ *ᵥ Pi.single 0 1
  have hNb : N *ᵥ b = Pi.single 0 1 := by
    simp only [b, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have h1 (k : Fin n) : ∑ i, (σ ^ (k : ℕ)) (c i) * b i = if k = 0 then 1 else 0 := by
    have h := congrFun hNb k
    simp only [Matrix.mulVec, dotProduct, hN] at h
    rw [h, Pi.single_apply]
  have hpow (m k : Fin n) : σ ^ ((m + k : Fin n) : ℕ) = σ ^ (m : ℕ) * σ ^ (k : ℕ) := by
    rw [Fin.val_add, ← hmod, pow_add]
  let A : Matrix (Fin n) (Fin n) L := Matrix.of fun m i => (σ ^ (m : ℕ)) (c i)
  let B : Matrix (Fin n) (Fin n) L := Matrix.of fun m i => (σ ^ (m : ℕ)) (b i)
  have hAB : A * B.transpose = 1 := by
    ext r m
    have hr : r = m + (r - m) := (add_sub_cancel m r).symm
    simp only [A, B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [hr, hpow]
    simp only [RingAut.mul_apply, ← map_mul, ← map_sum, h1]
    rw [Matrix.one_apply]
    by_cases hk : r - m = 0
    · simp [hk]
    · have hrm : ¬r = m := fun h => hk (sub_eq_zero.mpr h)
      simp [hk, hrm]
  have hBA : B.transpose * A = 1 := mul_eq_one_comm.mp hAB
  have h2 (i j : Fin n) :
      ∑ k ∈ Finset.range n, (σ ^ k) (c i * b j) = if i = j then 1 else 0 := by
    have h := congrFun (congrFun hBA j) i
    simp only [A, B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply] at h
    rw [← Fin.sum_univ_eq_sum_range (fun k => (σ ^ k) (c i * b j)) n]
    simp only [map_mul, mul_comm ((σ ^ _) (c i))]
    rw [h]
    simp only [eq_comm]
  refine ⟨b, c, fun k hk => ?_, h2, fun i => ?_, fun i hb => ?_⟩
  · have h := h1 ⟨k, hk⟩
    simp only [Fin.ext_iff, Fin.val_zero] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · by_cases hξ0 : ξ = 0
    · have h := hξ 1 (by rw [hξ0, map_zero])
      have hn : n = 1 := Nat.dvd_one.mp h
      have hi : (i : ℕ) = 0 := by have := i.isLt; omega
      simp [c, hi]
    · exact pow_ne_zero _ hξ0
  · have h := h2 i i
    simp [hb] at h

-- At most `l` nonzero pairwise orthogonal idempotents in `M_l(E)`.
public theorem card_le_of_orthogonal {ι' : Type*} [Fintype ι'] (e : ι' → Matrix (Fin l) (Fin l) E)
    (hne : ∀ i, e i ≠ 0) (hsq : ∀ i, e i * e i = e i) (ho : ∀ i j, i ≠ j → e i * e j = 0) :
    Fintype.card ι' ≤ l := by
  classical
  have hv (i : ι') : ∃ v : Fin l → E, v ᵥ* e i ≠ 0 := by
    by_contra! h
    exact hne i (Matrix.ext_iff_vecMul.mpr fun v => (h v).trans (Matrix.vecMul_zero v).symm)
  choose v hv using hv
  have hli : LinearIndependent E (fun i => v i ᵥ* e i) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have h := congrArg (fun x => x ᵥ* e j) ha
    simp only [Matrix.sum_vecMul, Matrix.zero_vecMul, Matrix.smul_vecMul,
      Matrix.vecMul_vecMul] at h
    rw [Finset.sum_eq_single j (fun i _ hij => by rw [ho i j hij, Matrix.vecMul_zero, smul_zero])
      (by simp), hsq] at h
    exact (smul_eq_zero.mp h).resolve_right (hv j)
  simpa using hli.fintype_card_le_finrank

-- The case `w ^ n = 1` of `split_bound`.
private theorem le_of_split_cyclic [NeZero l] [NeZero n] (ι : L →+* Matrix (Fin l) (Fin l) E)
    (σ : L ≃+* L) (ξ : L) (w : Matrix (Fin l) (Fin l) E) (hσ : σ ^ n = 1)
    (hξ : ∀ i : ℕ, (σ ^ i) ξ = ξ → n ∣ i) (hw : w ^ n = 1)
    (hc : ∀ a, w * ι a = ι (σ a) * w) : n ≤ l := by
  classical
  obtain ⟨b, c, hbc, htr, hc0, hb0⟩ := exists_trace_dual σ ξ hσ hξ
  set S := ∑ k ∈ Finset.range n, w ^ k with hSdef
  let e (i : Fin n) : Matrix (Fin l) (Fin l) E := ι (b i) * S * ι (c i)
  have hprod (i j : Fin n) : e i * e j = if i = j then e i else 0 := by
    have h1 : e i * e j = ι (b i) * (S * ι (c i * b j) * S) * ι (c j) := by
      simp only [e, map_mul, mul_assoc]
    rw [h1, sum_pow_mul_mul_sum_pow ι σ w hc hw, htr]
    split_ifs with h
    · subst h
      simp only [e, map_one, one_mul, mul_assoc]
      rfl
    · simp
  have hsum : ∑ i, e i = 1 := by
    have h1 (i : Fin n) : e i = ∑ k ∈ Finset.range n, ι (b i * (σ ^ k) (c i)) * w ^ k := by
      simp only [e, hSdef, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc, pow_mul_eq ι σ w hc, map_mul, mul_assoc]
    simp_rw [h1]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum]
    rw [Finset.sum_eq_single 0]
    · rw [hbc 0 (NeZero.pos n)]
      simp
    · intro k hk hk0
      rw [hbc k (Finset.mem_range.mp hk)]
      simp [hk0]
    · intro h
      exact absurd (Finset.mem_range.mpr (NeZero.pos n)) h
  have hunit (a : L) (ha : a ≠ 0) : ι a * ι a⁻¹ = 1 ∧ ι a⁻¹ * ι a = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha, inv_mul_cancel₀ ha, map_one]
    exact ⟨rfl, rfl⟩
  have hS : S ≠ 0 := by
    intro h0
    have h1 : ∑ i, e i = 0 := Finset.sum_eq_zero fun i _ => by simp [e, h0]
    rw [hsum] at h1
    exact one_ne_zero h1
  have hne (i : Fin n) : e i ≠ 0 := by
    intro h0
    apply hS
    have h1 : ι (b i)⁻¹ * e i * ι (c i)⁻¹ = S := by
      simp only [e, ← mul_assoc, (hunit _ (hb0 i)).2, one_mul]
      rw [mul_assoc, (hunit _ (hc0 i)).1, mul_one]
    rw [← h1, h0, mul_zero, zero_mul]
  have := card_le_of_orthogonal e hne (fun i => by simp [hprod])
    (fun i j h => by simp [hprod, h])
  simpa using this

-- If an automorphism `σ` of a field acts with exact order `N` on an element `ξ` of prime order `q`,
-- then `N ∣ q - 1`.
public theorem dvd_sub_one_of_faithful (σ : L ≃+* L) (ξ : L) {q N : ℕ} (hq : q.Prime)
    (hord : orderOf ξ = q) (hξ : ∀ i : ℕ, (σ ^ i) ξ = ξ → N ∣ i) : N ∣ q - 1 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hprim : IsPrimitiveRoot ξ q := hord ▸ IsPrimitiveRoot.orderOf ξ
  have h1 : (σ ξ) ^ q = 1 := by rw [← map_pow, hprim.pow_eq_one, map_one]
  obtain ⟨a, -, ha⟩ := hprim.eq_pow_of_pow_eq_one h1
  have hpow (i : ℕ) : (σ ^ i) ξ = ξ ^ (a ^ i) := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', RingAut.mul_apply, ih, map_pow, ← ha, ← pow_mul, pow_succ']
  have hcop : ¬q ∣ a := by
    intro hqa
    have h2 : σ ξ = 1 := by rw [← ha, hprim.pow_eq_one_iff_dvd]; exact hqa
    have h3 : ξ = 1 := σ.injective (h2.trans (map_one σ).symm)
    have h4 := hord ▸ (orderOf_eq_one_iff.mpr h3)
    exact hq.one_lt.ne h4.symm
  have hfermat : a ^ (q - 1) % q = 1 := by
    have h5 := Nat.ModEq.pow_totient ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr
      hcop)))
    rw [Nat.totient_prime hq] at h5
    rw [h5, Nat.one_mod_eq_one.mpr hq.one_lt.ne']
  apply hξ
  rw [hpow, ← Nat.mod_add_div (a ^ (q - 1)) q, hfermat, pow_add, pow_one, pow_mul,
    hprim.pow_eq_one, one_pow, mul_one]

-- An automorphism `σ` with `σ ^ p ^ (t + 1) = 1` and `σ ^ p ^ t` moving `ξ` has a full orbit on
-- `ξ`: `σ ^ i` fixes `ξ` only when `p ^ (t + 1) ∣ i`.
public theorem dvd_of_pow_fixed {p t : ℕ} (hp : p.Prime) (σ : L ≃+* L) (ξ : L)
    (hσ : σ ^ p ^ (t + 1) = 1) (hξ : (σ ^ p ^ t) ξ ≠ ξ) (i : ℕ) (hi : (σ ^ i) ξ = ξ) :
    p ^ (t + 1) ∣ i := by
  have h : MulAction.period σ ξ = p ^ (t + 1) := Nat.eq_prime_pow_of_dvd_least_prime_pow hp
    (fun h => hξ (MulAction.pow_smul_eq_iff_period_dvd.mpr h))
    (MulAction.pow_smul_eq_iff_period_dvd.mp (by rw [hσ, one_smul]))
  exact h ▸ MulAction.pow_smul_eq_iff_period_dvd.mp hi

-- If `v` acts on `L` as `σ'`, which has exact order `n` on some element, and `v ^ n` is the image
-- of a nonzero norm for `σ'`, then `n ≤ l`.
public theorem split_bound [NeZero l] [NeZero n]
    (ι : L →+* Matrix (Fin l) (Fin l) E) (σ' : L ≃+* L) (ξ ε x : L)
    (v : Matrix (Fin l) (Fin l) E) (hv : ∀ a, v * ι a = ι (σ' a) * v) (hvn : v ^ n = ι ε)
    (hσ' : σ' ^ n = 1) (hfaith' : ∀ i : ℕ, (σ' ^ i) ξ = ξ → n ∣ i) (hε0 : ε ≠ 0)
    (hxn : (∏ i ∈ Finset.range n, (σ' ^ i) x) = ε) : n ≤ l := by
  let w := ι x⁻¹ * v
  have hw (a : L) : w * ι a = ι (σ' a) * w := by
    simp only [w, mul_assoc, hv]
    rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_comm x⁻¹]
  have hwk (k : ℕ) : w ^ k = ι (∏ i ∈ Finset.range k, (σ' ^ i) x)⁻¹ * v ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : v ^ k * ι x⁻¹ = ι ((σ' ^ k) x)⁻¹ * v ^ k := by
        rw [pow_mul_eq ι σ' v hv k, map_inv₀]
      calc w ^ (k + 1) = w ^ k * w := pow_succ _ _
        _ = ι (∏ i ∈ Finset.range k, (σ' ^ i) x)⁻¹ * (v ^ k * ι x⁻¹) * v := by
          rw [ih]; simp only [w, mul_assoc]
        _ = ι (∏ i ∈ Finset.range k, (σ' ^ i) x)⁻¹ * ι ((σ' ^ k) x)⁻¹ * (v ^ k * v) := by
          rw [hk]; simp only [mul_assoc]
        _ = _ := by rw [Finset.prod_range_succ, mul_inv, map_mul, ← pow_succ]
  have hwn : w ^ n = 1 := by
    rw [hwk, hxn, hvn, ← map_mul, inv_mul_cancel₀ hε0, map_one]
  exact le_of_split_cyclic ι σ' ξ w hσ'
    hfaith' hwn hw

end MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal
