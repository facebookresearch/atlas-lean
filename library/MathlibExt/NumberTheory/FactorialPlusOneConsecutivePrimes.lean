/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Factorials plus one supported on the next two primes

We prove finiteness directly, without seeking the last solution. Take `d` just large enough
that `4 * n < 2 ^ d`, and put `M = 100 * d ^ 7`. For large `n`, the factorial is divisible by
`2 ^ (M + d)`. A solution therefore gives a relation between two odd primes modulo this power
of two. After removing common factors of two from the exponents, `grid` converts the relation
into many small pairs `(t, y)` satisfying `y ≡ w * g ^ t` modulo `2 ^ M`.

The difference of two polynomials of bidegree less than `(d ^ 6, d ^ 2)` vanishes on this
exponential sequence modulo `2 ^ M`: `auxiliary` uses finite differences to reduce infinitely
many constraints to a finite pigeonhole argument. On the grid, the bounds in `small_value`
turn modular equality into equality in `ℕ`. But the grid contains enough translates of each
point for `zero_bound` to produce a nonzero determinant with more roots than its degree.

Source: T. F. Bloom, Erdős Problems, Problem #1058, https://www.erdosproblems.com/1058 (status
PROVED). UnsolvedMath record UM-30007149 (`EP-1058`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FactorialPlusOneConsecutivePrimesErdosProblem1058Wanted

/-- `n ≥ 1` lies in `[p_{k-1}, p_k)` for the `k`-th prime `p_k` (here `Nat.nth Nat.Prime k`,
indexed from `0`; for `k = 0` the interval is `[1, 2)`) and every prime factor of `n! + 1` is `p_k`
or `p_{k+1}`. -/
def IsErdosStewartSolution (n : ℕ) : Prop :=
  0 < n ∧ ∃ k : ℕ, (k = 0 ∨ Nat.nth Nat.Prime (k - 1) ≤ n) ∧ n < Nat.nth Nat.Prime k ∧
    ∀ r : ℕ, r.Prime → r ∣ n.factorial + 1 → r = Nat.nth Nat.Prime k ∨ r = Nat.nth Nat.Prime (k + 1)

/-- Erdős Problem 1058 (Erdős and Stewart): only finitely many `n` have this property. -/
def erdosStewartSolutionsFinite : Prop :=
  {n : ℕ | IsErdosStewartSolution n}.Finite

open Finset Polynomial Filter

private def value {L K H : ℕ} (c : Fin L → Fin K → Fin H) (t y : ℕ) : ℕ :=
  ∑ j, (∑ k, (c j k).val * t ^ k.val) * y ^ j.val

private lemma auxiliary {d g w : ℕ} (hd : 1000 ≤ d) (hg : Odd g) :
    ∃ c e : Fin (d ^ 2) → Fin (d ^ 6) → Fin (2 ^ (25 * d ^ 7)), c ≠ e ∧
      ∀ t, value c t (w * g ^ t) ≡ value e t (w * g ^ t) [MOD 2 ^ (100 * d ^ 7)] := by
  let M := 100 * d ^ 7
  let : NeZero (2 ^ M : ℕ) := ⟨by positivity⟩
  let A := Fin (d ^ 2) → Fin (d ^ 6) → Fin (2 ^ (25 * d ^ 7))
  let F (c : A) (t : ℕ) : ZMod (2 ^ M) := value c t (w * g ^ t)
  -- Each difference either lowers the degree in `t` or introduces a factor of `z - 1`.
  have hdiff (z : ZMod (2 ^ M)) (n k : ℕ) (a : ZMod (2 ^ M)) (hk : k ≤ n)
      (ha : a * (z - 1) ^ (n - k) = 0) :
      (fwdDiff 1)^[n] (fun t : ℕ ↦ a * t ^ k * z ^ t) = 0 := by
    induction n generalizing k a with
    | zero =>
      simp only [Nat.zero_sub, pow_zero, mul_one] at ha
      simp [ha, funext_iff]
    | succ n ih =>
      by_cases h : k = n + 1
      · simp [h] at ha
        simp [ha, fwdDiff_iter_eq_sum_shift, funext_iff]
      have hk' : k ≤ n := by omega
      have hex : fwdDiff 1 (fun t : ℕ ↦ a * t ^ k * z ^ t) =
          (fun t : ℕ ↦ a * (z - 1) * t ^ k * z ^ t) +
          ∑ i ∈ range k, (fun t : ℕ ↦ a * z * (k.choose i) * t ^ i * z ^ t) := by
        ext t
        simp only [fwdDiff, Nat.cast_add, Nat.cast_one, add_pow, one_pow, mul_one,
          sum_range_succ, Nat.choose_self, pow_succ z, Pi.add_apply, Finset.sum_apply]
        rw [show (∑ i ∈ range k, a * z * (k.choose i) * (t : ZMod (2 ^ M)) ^ i * z ^ t) =
            a * z * (∑ i ∈ range k, (t : ZMod (2 ^ M)) ^ i * (k.choose i)) * z ^ t by
              rw [mul_sum, sum_mul]; exact sum_congr rfl fun i _ ↦ by ring]
        ring
      rw [Function.iterate_succ_apply, hex, fwdDiff_iter_add, fwdDiff_iter_finsetSum,
        ih k _ hk' (by rw [mul_assoc, ← pow_succ', show n - k + 1 = n + 1 - k by omega]; exact ha),
        zero_add]
      refine sum_eq_zero fun i hi ↦ ih i _ (by have := mem_range.mp hi; omega) ?_
      have := mem_range.mp hi
      obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (show n + 1 - k ≤ n - i by omega)
      rw [hl, pow_add, show a * z * (k.choose i) * ((z - 1) ^ (n + 1 - k) * (z - 1) ^ l) =
          a * (z - 1) ^ (n + 1 - k) * (z * (k.choose i) * (z - 1) ^ l) by ring, ha, zero_mul]
  have vanish (c : A) (n : ℕ) (hn : M + d ^ 6 ≤ n) : (fwdDiff 1)^[n] (F c) = 0 := by
    have he : F c = ∑ j : Fin (d ^ 2), ∑ k : Fin (d ^ 6), fun t : ℕ ↦
        ((c j k).val : ZMod (2 ^ M)) * w ^ j.val * t ^ k.val *
          ((g : ZMod (2 ^ M)) ^ j.val) ^ t := by
      ext t
      simp only [F, value, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_apply]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [sum_mul, mul_pow, pow_right_comm (g : ZMod (2 ^ M))]
      exact sum_congr rfl fun k _ ↦ by ring
    rw [he, fwdDiff_iter_finsetSum]
    refine sum_eq_zero fun j _ ↦ ?_
    rw [fwdDiff_iter_finsetSum]
    refine sum_eq_zero fun k _ ↦ hdiff _ _ _ _ (by omega) ?_
    obtain ⟨r, hr⟩ := (hg.pow : Odd (g ^ j.val))
    have heq : (g : ZMod (2 ^ M)) ^ j.val - 1 = 2 * r := by
      rw [← Nat.cast_pow, hr]; push_cast; ring
    rw [heq, mul_pow, show (2 : ZMod (2 ^ M)) ^ (n - k.val) = 0 from
      pow_eq_zero_of_le (show M ≤ n - k.val by omega) (by exact_mod_cast ZMod.natCast_self (2 ^ M)),
      zero_mul, mul_zero]
  have hcard : Fintype.card (Fin (M + d ^ 6) → ZMod (2 ^ M)) < Fintype.card A := by
    simp only [A, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]
    apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    dsimp [M]
    nlinarith [show 0 < d ^ 13 by positivity,
      Nat.mul_le_mul_right (d ^ 13) (show 1 ≤ d by omega), Nat.mul_le_mul_right (d ^ 14) hd]
  obtain ⟨c, e, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun c : A ↦ fun t : Fin (M + d ^ 6) ↦ F c t.val) hcard
  refine ⟨c, e, hne, fun t ↦ (ZMod.natCast_eq_natCast_iff _ _ (2 ^ M)).mp ?_⟩
  change F c t = F e t
  have hh (f : ℕ → ZMod (2 ^ M)) := shift_eq_sum_fwdDiff_iter 1 f t 0
  simp only [smul_eq_mul, mul_one, zero_add] at hh
  rw [hh (F c), hh (F e)]
  refine sum_congr rfl fun k _ ↦ ?_
  by_cases hk : M + d ^ 6 ≤ k
  · rw [vanish c k hk, vanish e k hk]
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  simp only [smul_eq_mul, mul_one, zero_add]
  rw [show F c i = F e i from congrFun he ⟨i, by have := mem_range.mp hi; omega⟩]

private lemma zero_bound {L K H R b P : ℕ} (hP : 1 < P) (hsize : K * L < R * R)
    (x y : Fin R × Fin R → ℕ) (hx : Function.Injective x) (hy : ∀ u, y u ≠ 0)
    {c e : Fin L → Fin K → Fin H} (hne : c ≠ e)
    (hz : ∀ u (i : Fin L), value c (x u + b * i.val) (y u * P ^ i.val) =
      value e (x u + b * i.val) (y u * P ^ i.val)) : False := by
  classical
  let f (j : Fin L) : ℤ[X] := ∑ k : Fin K,
    C (((c j k).val : ℤ) - (e j k).val) * X ^ k.val
  have hf : ∃ j, f j ≠ 0 := by
    by_contra! h
    apply hne
    funext j k
    have he := congrArg (fun p : ℤ[X] ↦ p.coeff k.val) (h j)
    simp only [f, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj, coeff_zero] at he
    simp at he
    exact Fin.ext (by omega)
  -- Pad missing columns with ones. Their entries in the kernel vector will be zero.
  let F (j : Fin L) := if f j = 0 then (1 : ℤ[X]) else f j
  have hF (j) : F j ≠ 0 := by
    by_cases h : f j = 0 <;> simp [F, h]
  let V := Matrix.vandermonde fun i : Fin L ↦ (P : ℤ) ^ i.val
  have hV : V.det ≠ 0 := by
    apply Matrix.det_vandermonde_ne_zero_iff.mpr
    intro i j hij
    have hp : 1 < (P : ℤ) := by exact_mod_cast hP
    exact Fin.ext ((pow_right_strictMono₀ hp).injective hij)
  have hv (i j : Fin L) : V i j ≠ 0 := by
    change ((P : ℤ) ^ i.val) ^ j.val ≠ 0
    positivity
  -- Row `i` records the substitution `(X,Y) ↦ (X + b*i, P^i * Y)`. Translation in
  -- `X` preserves leading coefficients, giving a scaled Vandermonde in degree `D`.
  let A : Matrix (Fin L) (Fin L) ℤ[X] := Matrix.of fun i j ↦
    C (V i j) * taylor ((b : ℤ) * i.val) (F j)
  let D := ∑ j : Fin L, (F j).natDegree
  have ha (i j) : (A i j).natDegree = (F j).natDegree := by
    simp only [A, Matrix.of_apply, natDegree_C_mul (hv i j), natDegree_taylor]
  have ha' (i j) : A i j ≠ 0 := by
    simp only [A, Matrix.of_apply, ne_eq, mul_eq_zero, C_eq_zero, hv, false_or]
    intro h
    have := congrArg leadingCoeff h
    rw [leadingCoeff_taylor, leadingCoeff_zero] at this
    exact hF j (leadingCoeff_eq_zero.mp this)
  have hprod (σ : Equiv.Perm (Fin L)) : (∏ j, A (σ j) j).natDegree = D := by
    rw [natDegree_prod _ _ (fun j _ ↦ ha' _ _)]
    simp only [ha, D]
  have hdeg : A.det.natDegree ≤ D := by
    rw [Matrix.det_apply]
    apply natDegree_sum_le_of_forall_le
    intro σ _
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, one_smul, hprod]
    · rw [h, Units.neg_smul, one_smul, natDegree_neg, hprod]
  have hlead : A.det.coeff D = (∏ j, (F j).leadingCoeff) * V.det := by
    rw [← Matrix.det_mul_row (fun j ↦ (F j).leadingCoeff) V, Matrix.det_apply,
      finsetSum_coeff, Matrix.det_apply]
    refine sum_congr rfl fun σ _ ↦ ?_
    have hsm (p : ℤ[X]) : (Equiv.Perm.sign σ • p).coeff D = Equiv.Perm.sign σ • p.coeff D := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · rw [h, one_smul, one_smul]
      · rw [h, Units.neg_smul, Units.neg_smul, one_smul, one_smul, coeff_neg]
    rw [hsm, ← hprod σ, ← leadingCoeff, leadingCoeff_prod]
    simp only [A, Matrix.of_apply, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_taylor, mul_comm]
  have hD : D ≤ K * L := by
    rw [mul_comm]
    simpa using (sum_le_card_nsmul (univ : Finset (Fin L)) (fun j ↦ (F j).natDegree) K
      (by
        intro j _
        unfold F
        split
        · simp
        exact natDegree_sum_le_of_forall_le _ _ fun k _ ↦
          (natDegree_C_mul_X_pow_le _ _).trans k.isLt.le))
  have heval (u) : A.det.eval (x u : ℤ) = 0 := by
    let v (j : Fin L) : ℤ := if f j = 0 then 0 else (y u : ℤ) ^ j.val
    have hne' : v ≠ 0 := by
      obtain ⟨j, hj⟩ := hf
      intro h
      have := congrFun h j
      simp [v, hj, hy u] at this
    change (evalRingHom (x u : ℤ)) A.det = 0
    rw [RingHom.map_det]
    by_contra h
    apply hne'
    apply Matrix.eq_zero_of_mulVec_eq_zero h
    funext i
    change (∑ j, (A i j).eval (x u : ℤ) * v j) = 0
    have hi := congrArg (Nat.cast : ℕ → ℤ) (hz u i)
    rw [← sub_eq_zero] at hi
    simp only [value, Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      ← sum_sub_distrib] at hi
    refine Eq.trans (sum_congr rfl fun j _ ↦ ?_) hi
    rw [← sub_mul, ← sum_sub_distrib]
    have he' : (F j).eval ((x u : ℤ) + b * (i.val : ℤ)) * v j =
        (f j).eval ((x u : ℤ) + b * (i.val : ℤ)) * (y u : ℤ) ^ j.val := by
      by_cases hj : f j = 0 <;> simp [F, v, hj]
    simp only [A, Matrix.of_apply, eval_mul, eval_C, taylor_eval, mul_assoc, he', f,
      eval_finsetSum, eval_pow, eval_X, sub_mul, V, Matrix.vandermonde_apply, mul_pow]
    ring
  have hzero := A.det.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (f := fun u ↦ (x u : ℤ)) (fun _ _ h ↦ hx (Int.ofNat_inj.mp h)) heval
    (by simpa using (hdeg.trans hD).trans_lt hsize)
  rw [hzero, coeff_zero] at hlead
  exact (mul_ne_zero (prod_ne_zero_iff.mpr fun j _ ↦ leadingCoeff_ne_zero.mpr (hF j)) hV) hlead.symm

private lemma normalizedFactors {n d : ℕ} (hd : 1000 ≤ d) (hn : 300 * d ^ 7 ≤ n)
    (hn' : 4 * n < 2 ^ d) (hs : IsErdosStewartSolution n) :
    ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Odd p ∧ Odd q ∧ p < 2 ^ d ∧ q < 2 ^ d ∧
      a + b < 2 ^ d ∧ Odd b ∧ (p ^ 2) ^ a * (q ^ 2) ^ b ≡ 1 [MOD 2 ^ (100 * d ^ 7)] := by
  let M := 100 * d ^ 7
  have hd7 := Nat.le_self_pow (by decide : 7 ≠ 0) d
  have hn0 : 3 ≤ n := by omega
  have hnext (m k : ℕ) (hm : 0 < m) (h : k = 0 ∨ Nat.nth Nat.Prime (k - 1) ≤ m) :
      Nat.nth Nat.Prime k ≤ 2 * m := by
    obtain ⟨r, hr, hmr, hrm⟩ := Nat.exists_prime_lt_and_le_two_mul m hm.ne'
    refine le_trans ?_ hrm
    have hmono := Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime
    have hk : k ≤ Nat.count Nat.Prime r := by
      by_contra! hk
      have hle := hmono.monotone (show Nat.count Nat.Prime r ≤ k - 1 by omega)
      rw [Nat.nth_count hr] at hle
      omega
    exact (hmono.monotone hk).trans_eq (Nat.nth_count hr)
  have hfac : ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n < p ∧ n < q ∧ p < 2 ^ d ∧
      q < 2 ^ d ∧ 0 < a + b ∧ a + b < 2 ^ d ∧ p ^ a * q ^ b = n.factorial + 1 := by
    obtain ⟨hnpos, k, hk, hnp, hs⟩ := hs
    let p := Nat.nth Nat.Prime k
    let q := Nat.nth Nat.Prime (k + 1)
    have hpq : p < q :=
      Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime k.lt_succ_self
    have hp := hnext n k hnpos hk
    have hq := hnext p (k + 1) (by omega) (Or.inr le_rfl)
    change p ≤ _ at hp
    change q ≤ _ at hq
    change n < p at hnp
    let m := n.factorial + 1
    let a := m.factorization p
    let b := m.factorization q
    have hprod : p ^ a * q ^ b = m := by
      have hsub : m.primeFactors ⊆ {p, q} := by
        intro r hr
        obtain ⟨hpr, hdv, _⟩ := Nat.mem_primeFactors.mp hr
        simpa only [mem_insert, mem_singleton] using hs r hpr hdv
      have he := Nat.prod_primeFactors_pow_factorization (n := m) (by unfold m; omega)
      have hh : (∏ r ∈ m.primeFactors, r ^ m.factorization r) =
          ∏ r ∈ ({p, q} : Finset ℕ), r ^ m.factorization r := by
        apply prod_subset hsub
        intro r _ hr
        rw [show m.factorization r = 0 by
          by_contra h
          exact hr (by simpa using (Finsupp.mem_support_iff.mpr h)), pow_zero]
      rw [hh, prod_pair hpq.ne] at he
      exact he.symm
    refine ⟨p, q, a, b, Nat.prime_nth_prime _, Nat.prime_nth_prime _, hpq.ne, hnp, by omega,
      by omega, by omega, ?_, ?_, hprod⟩
    · by_contra! h
      rw [show a = 0 by omega, show b = 0 by omega, pow_zero, pow_zero, one_mul] at hprod
      have := Nat.factorial_pos n
      unfold m at hprod
      omega
    have hle : (n + 1) ^ (a + b) ≤ (n + 1) ^ (n + 1) := by
      rw [pow_add]
      refine (Nat.mul_le_mul (Nat.pow_le_pow_left hnp a)
        (Nat.pow_le_pow_left (show n + 1 ≤ q by omega) b)).trans ?_
      rw [hprod, pow_succ]
      have hfl := (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left n.le_succ n)
      have := Nat.factorial_pos n
      unfold m
      nlinarith
    have := (Nat.pow_le_pow_iff_right (show 1 < n + 1 by omega)).mp hle
    omega
  have hdiv (l : ℕ) : 2 ^ l ∣ (2 * l).factorial := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ', Nat.mul_succ, Nat.factorial_succ]
      exact Nat.mul_dvd_mul (by omega) (ih.trans (Nat.factorial_dvd_factorial (by omega)))
  -- Squaring first ensures that halving both exponents costs only one bit:
  -- for odd `x`, the factor `x^2 + 1` is twice an odd number.
  have halve (x l : ℕ) (hx : Odd x) (he : (x ^ 2) ^ 2 ≡ 1 [MOD 2 ^ (l + 1)]) :
      x ^ 2 ≡ 1 [MOD 2 ^ l] := by
    obtain ⟨r, rfl⟩ := hx
    let z := (2 * r + 1) ^ 2
    have hz : 1 ≤ z := one_le_pow₀ (by omega : 1 ≤ 2 * r + 1)
    have h : 2 ^ (l + 1) ∣ z ^ 2 - 1 :=
      (Nat.modEq_iff_dvd' (by exact one_le_pow₀ hz)).mp he.symm
    have heq : z ^ 2 - 1 = (z + 1) * (z - 1) := by simpa using Nat.sq_sub_sq z 1
    have ho : Odd (2 * (r * r + r) + 1) := ⟨_, rfl⟩
    rw [pow_succ', heq, show z + 1 = 2 * (2 * (r * r + r) + 1) by unfold z; ring,
      mul_assoc] at h
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' hz).mpr
    exact ((Nat.coprime_two_left.mpr ho).pow_left l).dvd_of_dvd_mul_left
      (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h)
  have hnorm : ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Odd p ∧ Odd q ∧ p < 2 ^ d ∧
      q < 2 ^ d ∧ a + b < 2 ^ d ∧ Odd b ∧ (p ^ 2) ^ a * (q ^ 2) ^ b ≡ 1 [MOD 2 ^ M] := by
    obtain ⟨p, q, a, b, hp, hq, hpq, hnp, hnq, hpd, hqd, hab, hab', he⟩ := hfac
    have hop := hp.odd_of_ne_two (by omega)
    have hoq := hq.odd_of_ne_two (by omega)
    have cut (l a b : ℕ) (h : 0 < a + b) (hl : a + b < 2 ^ l)
        (heq : (p ^ a * q ^ b) ^ 2 ≡ 1 [MOD 2 ^ (M + l)]) :
        ∃ s t : ℕ, s + t < 2 ^ l ∧ (Odd s ∨ Odd t) ∧ (p ^ s * q ^ t) ^ 2 ≡ 1 [MOD 2 ^ M] := by
      induction l generalizing a b with
      | zero => simp at hl; omega
      | succ l ih =>
        by_cases hodd : Odd a ∨ Odd b
        · exact ⟨a, b, hl, hodd, heq.of_dvd (pow_dvd_pow _ (by omega))⟩
        push Not at hodd
        obtain ⟨s, rfl⟩ := hodd.1
        obtain ⟨t, rfl⟩ := hodd.2
        rw [pow_succ] at hl
        rw [pow_add p, pow_add q, ← sq, ← sq, ← mul_pow] at heq
        obtain ⟨u, v, huv, hrest⟩ := ih s t (by omega) (by omega)
          (halve _ (M + l) (hop.pow.mul hoq.pow) heq)
        exact ⟨u, v, by rw [pow_succ]; omega, hrest⟩
    have hdv : 2 ^ (M + d) ∣ n.factorial := (hdiv _).trans
      (Nat.factorial_dvd_factorial (by dsimp [M]; omega))
    have hm : p ^ a * q ^ b ≡ 1 [MOD 2 ^ (M + d)] := by
      rw [he]; simpa using (Nat.modEq_zero_iff_dvd.mpr hdv).add_right 1
    obtain ⟨s, t, hst, ho, hm'⟩ := cut d a b hab hab' (by simpa using hm.pow 2)
    rw [mul_pow, pow_right_comm p, pow_right_comm q] at hm'
    rcases ho with ho | ho
    · exact ⟨q, p, t, s, hq, hp, hpq.symm, hoq, hop, hqd, hpd, by omega, ho,
        by rw [mul_comm]; exact hm'⟩
    exact ⟨p, q, s, t, hp, hq, hpq, hop, hoq, hpd, hqd, hst, ho, hm'⟩
  exact hnorm

private lemma grid {n d : ℕ} (hd : 1000 ≤ d) (hn : 300 * d ^ 7 ≤ n) (hn' : 4 * n < 2 ^ d)
    (hs : IsErdosStewartSolution n) :
    ∃ b P g w : ℕ, 1 < P ∧ Odd g ∧ ∃ x y : Fin (2 * d ^ 4) × Fin (2 * d ^ 4) → ℕ,
      Function.Injective x ∧ (∀ u, y u ≠ 0) ∧ ∀ u (i : Fin (d ^ 2)),
        x u + b * i.val ≤ 2 ^ (5 * d) ∧ y u * P ^ i.val ≤ 2 ^ (12 * d ^ 5) ∧
        y u * P ^ i.val ≡ w * g ^ (x u + b * i.val) [MOD 2 ^ (100 * d ^ 7)] := by
  let M := 100 * d ^ 7
  obtain ⟨p, q, a, b, hp, hq, hpq, hop, hoq, hpd, hqd, hab, hb, hrel⟩ :=
    normalizedFactors hd hn hn' hs
  -- Exponentiation by `u` inverts the `b`th power map on odd residues.
  let u := b ^ ((2 ^ M).totient - 1)
  have hi : u * b ≡ 1 [MOD 2 ^ M] := by
    have ht : 0 < (2 ^ M).totient := Nat.totient_pos.mpr (by positivity)
    unfold u
    rw [← pow_succ, Nat.sub_add_cancel ht]
    exact Nat.ModEq.pow_totient ((Nat.coprime_two_right.mpr hb).pow_right _)
  have hinv (z : ℕ) (hz : Odd z) : (z ^ u) ^ b ≡ z [MOD 2 ^ M] := by
    have hpow := Nat.ModEq.pow_totient ((Nat.coprime_two_right.mpr hz).pow_right (M + 1))
    rw [Nat.totient_prime_pow_succ Nat.prime_two, show 2 - 1 = 1 by rfl, mul_one] at hpow
    have hpow' := hpow.of_dvd (pow_dvd_pow 2 (show M ≤ M + 1 by omega))
    have hb' : 0 < b := by obtain ⟨r, hr⟩ := hb; omega
    have hpos : 1 ≤ u * b := by exact Nat.succ_le_of_lt (by unfold u; positivity)
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hpos).mp hi.symm
    rw [← pow_mul, show u * b = 2 ^ M * k + 1 by omega, pow_succ z, pow_mul z]
    simpa using (hpow'.pow k).mul_right z
  let g := (p ^ 2) ^ u
  have hg : Odd g := hop.pow.pow
  have hg₁ : g ^ b ≡ p ^ 2 [MOD 2 ^ M] := hinv _ hop.pow
  have hg₂ : g ^ a * q ^ 2 ≡ 1 [MOD 2 ^ M] := by
    have hr := hrel.pow u
    rw [mul_pow, pow_right_comm (p ^ 2), pow_right_comm (q ^ 2), one_pow] at hr
    exact ((hinv (q ^ 2) hoq.pow).symm.mul_left _).trans hr
  let R := 2 * d ^ 4
  let x (v : Fin R × Fin R) := b * v.1.val + a * v.2.val
  let y (v : Fin R × Fin R) := (p ^ 2) ^ v.1.val * (q ^ 2) ^ (R - v.2.val)
  let w := (q ^ 2) ^ R
  have hcm (v : Fin R × Fin R) (i : ℕ) :
      y v * (p ^ 2) ^ i ≡ w * g ^ (x v + b * i) [MOD 2 ^ M] := by
    unfold x w y
    have hqsplit : (q ^ 2) ^ R = (q ^ 2) ^ (R - v.2.val) * (q ^ 2) ^ v.2.val := by
      rw [← pow_add, Nat.sub_add_cancel v.2.isLt.le]
    rw [pow_add g, pow_add g, pow_mul g b, pow_mul g a, pow_mul g b, hqsplit]
    have hv := hg₂.pow v.2.val
    rw [mul_pow, one_pow] at hv
    symm
    convert (((hg₁.pow v.1.val).mul (hv.mul_left ((q ^ 2) ^ (R - v.2.val)))).mul
      (hg₁.pow i)) using 1 <;> ring
  have hd24 : d ^ 2 ≤ d ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hd47 : d ^ 4 ≤ d ^ 7 := Nat.pow_le_pow_right (by omega) (by decide)
  have hsmall (v : Fin R × Fin R) (i : ℕ) (hi : i ≤ d ^ 2) :
      y v * (p ^ 2) ^ i ≤ 2 ^ (12 * d ^ 5) := by
    have hv := v.1.isLt
    have hw := v.2.isLt
    unfold y
    refine (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left hpd.le 2) v.1.val)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left hqd.le 2) (R - v.2.val)))
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left hpd.le 2) i)).trans ?_
    rw [← pow_add, ← pow_add, ← pow_mul, ← pow_mul]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    have he : v.1.val + (R - v.2.val) + i ≤ 6 * d ^ 4 := by unfold R at *; omega
    nlinarith [Nat.mul_le_mul_left (d * 2) he]
  -- Equal abscissas give congruent ordinates. Smallness makes them equal,
  -- so unique factorisation recovers both grid indices.
  have hx : Function.Injective x := by
    intro v z h
    have hym (t : Fin R × Fin R) : y t ≡ w * g ^ x t [MOD 2 ^ M] := by simpa using hcm t 0
    have hlt (t : Fin R × Fin R) : y t < 2 ^ M := by
      have h5 : d ^ 5 ≤ d ^ 7 := Nat.pow_le_pow_right (by omega) (by decide)
      have hd7 : 0 < d ^ 7 := by positivity
      have hle := hsmall t 0 (by omega)
      rw [pow_zero, mul_one] at hle
      exact hle.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by unfold M; omega))
    have hmod := hym v
    rw [h] at hmod
    have he := (hmod.trans (hym z).symm).eq_of_lt_of_lt (hlt v) (hlt z)
    have hp0 := hp.pos
    have hq0 := hq.pos
    have hf (t : Fin R × Fin R) : (y t).factorization =
        Finsupp.single p (2 * t.1.val) + Finsupp.single q (2 * (R - t.2.val)) := by
      unfold y
      rw [← pow_mul, ← pow_mul, Nat.factorization_mul (by positivity) (by positivity),
        hp.factorization_pow, hq.factorization_pow]
    have hf' := hf v
    rw [he, hf z] at hf'
    have h₁ := DFunLike.congr_fun hf' p
    have h₂ := DFunLike.congr_fun hf' q
    simp [hpq, hpq.symm] at h₁ h₂
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  refine ⟨b, p ^ 2, g, w, one_lt_pow₀ hp.one_lt (by decide), hg, x, y, hx, ?_, ?_⟩
  · intro v
    have := hp.pos
    have := hq.pos
    unfold y
    positivity
  intro v i
  refine ⟨?_, hsmall v i.val i.isLt.le, hcm v i.val⟩
  have hr : R + d ^ 2 ≤ 2 ^ d := by unfold R; omega
  have hv : v.1.val + i.val ≤ 2 ^ d := by omega
  have hw : v.2.val ≤ 2 ^ d := by omega
  unfold x
  calc
    _ = b * (v.1.val + i.val) + a * v.2.val := by ring
    _ ≤ b * 2 ^ d + a * 2 ^ d :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hv) (Nat.mul_le_mul_left _ hw)
    _ = (a + b) * 2 ^ d := by ring
    _ ≤ 2 ^ d * 2 ^ d := Nat.mul_le_mul_right _ hab.le
    _ ≤ 2 ^ (5 * d) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma small_value {d t y : ℕ} (hd : 1000 ≤ d)
    (c : Fin (d ^ 2) → Fin (d ^ 6) → Fin (2 ^ (25 * d ^ 7)))
    (ht : t ≤ 2 ^ (5 * d)) (hy : y ≤ 2 ^ (12 * d ^ 5)) :
    value c t y < 2 ^ (100 * d ^ 7) := by
  have htwo : d ≤ 2 ^ d := Nat.lt_two_pow_self.le
  have hpow {m s z r : ℕ} (hz : z ≤ 2 ^ s) (hr : r ≤ m) : z ^ r ≤ 2 ^ (s * m) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hz _).trans (Nat.pow_le_pow_right (by positivity) hr)
  have hi (j : Fin (d ^ 2)) :
      (∑ k : Fin (d ^ 6), (c j k).val * t ^ k.val) ≤
        2 ^ (6 * d + (25 * d ^ 7 + 5 * d * d ^ 6)) := by
    rw [pow_add, pow_add 2 (25 * d ^ 7)]
    refine (sum_le_card_nsmul _ _ _ fun k _ ↦
      Nat.mul_le_mul (c j k).isLt.le (hpow ht k.isLt.le)).trans ?_
    rw [card_univ, Fintype.card_fin, smul_eq_mul, mul_comm 6 d]
    exact Nat.mul_le_mul_right _ (hpow htwo le_rfl)
  unfold value
  refine (sum_le_card_nsmul _ _ _ fun j _ ↦ Nat.mul_le_mul (hi j) (hpow hy j.isLt.le)).trans_lt ?_
  rw [card_univ, Fintype.card_fin, smul_eq_mul]
  refine (Nat.mul_le_mul_right _ (hpow htwo (le_refl 2))).trans_lt ?_
  rw [← pow_add, ← pow_add]
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  nlinarith [Nat.le_self_pow (by decide : 7 ≠ 0) d]

private lemma parameters :
    ∀ᶠ n : ℕ in atTop, ∃ d : ℕ, 1000 ≤ d ∧ 300 * d ^ 7 ≤ n ∧ 4 * n < 2 ^ d := by
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt 7 (by norm_num : (1 : ℝ) < 2)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2400))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlim
  filter_upwards [eventually_ge_atTop (2 ^ (N + 1000) : ℕ)] with n hn
  let d := (Nat.log 2 (4 * n)).succ
  have hu : 4 * n < 2 ^ d := Nat.lt_pow_succ_log_self (by decide) _
  have hd : N + 1000 < d := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  refine ⟨d, by omega, ?_, hu⟩
  have h : (d : ℝ) ^ 7 / 2 ^ d < 1 / 2400 := hN d (by omega)
  have hl : 2400 * d ^ 7 < 2 ^ d := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm] at h
    exact_mod_cast h
  have hp : 2 ^ d ≤ 4 * n * 2 := by
    have : 0 < 2 ^ (N + 1000) := by positivity
    rw [show d = Nat.log 2 (4 * n) + 1 by rfl, pow_succ]
    exact Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 (by omega))
  omega

/--
**Finitely many n with n! + 1 divisible only by the next two primes.**
Only finitely many positive integers $n$ are Erdős–Stewart solutions, where a positive integer $n$
is an Erdős–Stewart solution when, with $p_0 = 2 < p_1 = 3 < \cdots$ the primes, there is $k$ with
$p_{k-1} \le n < p_k$ (just $n < 2$ when $k = 0$) such that every prime factor of $n! + 1$ is $p_k$
or $p_{k+1}$.

It asserts the proposition [Erdős Problem 1058 (n! + 1 divisible only by the next two
primes)](erdos-stewart-solutions-finite.md).

Sources:
- T. F. Bloom, Erdős Problems, Problem #1058, https://www.erdosproblems.com/1058 (page read 11
  December 2026, in a stored copy of 28 November 2026; records: "The only known cases are
  $n=1,2,3,4,5$. Luca [Lu01] proved that indeed these are the only solutions.").
- F. Luca, On a conjecture of Erdős and Stewart, Math. Comp. (2001), 893–896.
-/
public theorem erdosStewartSolutionsFinite_holds : erdosStewartSolutionsFinite := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 parameters
  refine (Set.finite_Iio N).subset fun n hs ↦ ?_
  change n < N
  by_contra! hn
  obtain ⟨d, hd, h₁, h₂⟩ := hN n hn
  obtain ⟨b, P, g, w, hP, hg, x, y, hx, hy, hxy⟩ := grid hd h₁ h₂ hs
  obtain ⟨c, e, hne, he⟩ := auxiliary (w := w) hd hg
  apply zero_bound (b := b) hP (by nlinarith [show 0 < d ^ 8 by positivity]) x y hx hy hne
  intro u i
  obtain ⟨ht, hv, hmod⟩ := hxy u i
  have hval (f : Fin (d ^ 2) → Fin (d ^ 6) → Fin (2 ^ (25 * d ^ 7))) :
      value f (x u + b * i.val) (y u * P ^ i.val) ≡
        value f (x u + b * i.val) (w * g ^ (x u + b * i.val)) [MOD 2 ^ (100 * d ^ 7)] := by
    rw [← ZMod.natCast_eq_natCast_iff] at hmod ⊢
    push_cast at hmod
    simp only [value, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, hmod]
  exact ((hval c).trans ((he _).trans (hval e).symm)).eq_of_lt_of_lt
    (small_value hd c ht hv) (small_value hd e ht hv)

end MathlibExt.NumberTheory.FactorialPlusOneConsecutivePrimesErdosProblem1058Wanted
