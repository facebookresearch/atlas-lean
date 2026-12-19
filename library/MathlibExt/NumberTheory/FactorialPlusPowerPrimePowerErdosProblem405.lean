/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Padics.Factorial
import MathlibExt.NumberTheory.ThreePowEqSqAddTwoIff

/-!
# The equation (p - 1)! + a^(p-1) = p^k (Erdős Problem 405)

Source: T. F. Bloom, Erdős Problems, Problem #405, https://www.erdosproblems.com/405 (status PROVED
(LEAN)). UnsolvedMath record UM-30006858 (`EP-405`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

## Proof

For `p ≥ 5`, reduction modulo twice the largest power of two dividing `p - 1` forces `k` to be
even. Factoring a difference of squares then bounds `k` by `2p` and `a` by `p²`. For `p = 3` we
use `MetaMathlibExt.three_pow_eq_sq_add_two_iff`.

To bound `p`, write `B` for its bit length. For large `p`, the factorial is divisible by
`2^(m+B)` with `m = B^52`. Cancel the gcd of the exponents in the resulting congruence, squaring
to remove the sign ambiguity. Bézout's identity then gives a common parameter `u` modulo `2^m`:
`a² = u^l` and `p² = u^r`, where `l/r = k/(p-1)` in lowest terms.

Consider the distinct exponents `n = li + rj` with `0 ≤ i,j < B^10`. The residues `u^n` have
small integer representatives `a^(2i) p^(2j)`. By pigeonholing the first `B^18` binomial moments,
construct a nonzero integer polynomial supported on this grid with small coefficients and a zero
of order at least `B^18` at `1`. At every `u^s` with `0 ≤ s < B^6`, divisibility by powers of two
forces the first `B^16` scaled Taylor coefficients to vanish: their integer representatives are
smaller than the powers dividing them. Combining these zeros costs some precision because their
differences need not be units. We bound this loss using `u^r = p²`. The resulting `B^22` linear
factors, all congruent to `X - 1` modulo two, force the first `B^20` binomial moments to vanish
as integers. This is impossible for a nonzero polynomial with at most `B^20` terms.
-/

open Polynomial Finset

namespace MathlibExt.NumberTheory.FactorialPlusPowerPrimePowerErdosProblem405Wanted

/-- Erdős Problem 405: the equation `(p - 1)! + a ^ (p - 1) = p ^ k`, with `p` an odd prime, has
only finitely many solutions `(a, k, p)`. -/
@[expose] public def finitelyManyFactorialPowerSolutions : Prop :=
  {(a, k, p) : ℕ × ℕ × ℕ | p.Prime ∧ Odd p ∧ Nat.factorial (p - 1) + a ^ (p - 1) = p ^ k}.Finite

section Interpolation

variable {A : Type*} [CommRing A]

-- Combine two divisors even when the linear factors are not relatively prime.
private lemma combine {P Q : A[X]} {z : A} {R : ℕ}
    (hz : (X - C z) ^ R ∣ P) (hq : Q ∣ P) :
    (X - C z) ^ R * Q ∣ C (Q.eval z ^ R) * P := by
  let U := C (Q.eval z) - Q
  have hU : X - C z ∣ U := by
    simpa [U, neg_sub] using (X_sub_C_dvd_sub_C_eval (p := Q) (a := z)).neg_right
  have hQ : Q ∣ C (Q.eval z) ^ R - U ^ R := by
    apply dvd_trans _ (sub_dvd_pow_sub_pow _ _ R)
    simp [U]
  rw [map_pow, ← sub_add_cancel (C (Q.eval z) ^ R) (U ^ R), add_mul]
  refine dvd_add ?_ (mul_dvd_mul (pow_dvd_pow_of_dvd hU _) hq)
  rw [mul_comm _ P]
  exact mul_dvd_mul hz hQ

private lemma combine_many (z : ℕ → A) (P : A[X]) (R H S : ℕ)
    (hz : ∀ i < S, (X - C (z i)) ^ R ∣ P)
    (hd : ∀ i < S, ∀ j < i, z i - z j ∣ 2 ^ H) :
    (∏ i ∈ range S, (X - C (z i)) ^ R) ∣ C (2 ^ (H * R * R * S ^ 2)) * P := by
  induction S with
  | zero => simp
  | succ S ih =>
    let Q := ∏ j ∈ range S, (X - C (z j)) ^ R
    let e := H * R * R * S ^ 2
    have hQ : Q ∣ C (2 ^ e) * P :=
      ih (fun i hi => hz i (by omega)) (fun i hi => hd i (by omega))
    have he : Q.eval (z S) ∣ 2 ^ (H * R * S) := by
      simp only [Q, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
      convert prod_dvd_prod_of_dvd (s := range S) (fun j => (z S - z j) ^ R)
        (fun _ => ((2 : A) ^ H) ^ R)
        (fun j hj => pow_dvd_pow_of_dvd (hd S (by omega) j (mem_range.mp hj)) R) using 1
      rw [prod_const, card_range, ← pow_mul, ← pow_mul, mul_assoc]
    have h := combine ((hz S (by omega)).mul_left (C (2 ^ e))) hQ
    rw [prod_range_succ, mul_comm]
    rw [← mul_assoc, ← map_mul] at h
    refine h.trans (mul_dvd_mul_right (map_dvd C ?_) _)
    have h₁ := mul_dvd_mul_right (pow_dvd_pow_of_dvd he R) (2 ^ e)
    rw [← pow_mul, ← pow_add] at h₁
    refine h₁.trans (pow_dvd_pow _ ?_)
    dsimp [e]
    nlinarith only [Nat.zero_le (H * R * R * S), Nat.zero_le (H * R * R)]

-- A polynomial is deep of order N when its t-th coefficient is divisible by 2^(N-t).
-- Each linear factor with even constant term contributes one to this order.
private def deep (N : ℕ) (P : A[X]) : Prop := ∀ t, (2 : A) ^ (N - t) ∣ P.coeff t

private lemma deep_mul {P Q : A[X]} {m n : ℕ} (hp : deep m P) (hq : deep n Q) :
    deep (m + n) (P * Q) := by
  intro t
  rw [coeff_mul]
  apply Finset.dvd_sum
  intro x hx
  have he := mem_antidiagonal.mp hx
  refine dvd_trans ?_ (mul_dvd_mul (hp x.1) (hq x.2))
  rw [← pow_add]
  exact pow_dvd_pow _ (by omega)

private lemma deep_pow {P : A[X]} (hp : deep 1 P) (n : ℕ) : deep n (P ^ n) := by
  induction n with
  | zero => intro t; simp
  | succ n ih => rw [pow_succ]; exact deep_mul ih hp

private lemma deep_linear {x y : A} (h : 2 ∣ y - x) : deep 1 (taylor y (X - C x)) := by
  intro t
  cases t with
  | zero => simpa [taylor_coeff_zero] using h
  | succ t => simp

private lemma deep_of_dvd {P Q : A[X]} {n : ℕ} (hq : deep n Q) (h : Q ∣ P) : deep n P := by
  obtain ⟨B, rfl⟩ := h
  exact deep_mul (n := 0) hq (by intro t; simp)

private lemma deep_prod (z : ℕ → A) (R S : ℕ) (ho : ∀ i, 2 ∣ 1 - z i) :
    deep (S * R) (taylor 1 (∏ i ∈ range S, (X - C (z i)) ^ R)) := by
  induction S with
  | zero => intro t; simp
  | succ S ih =>
    rw [prod_range_succ, taylor_mul, taylor_pow, Nat.succ_mul]
    exact deep_mul ih (deep_pow (deep_linear (ho S)) R)

private lemma kill {m e n : ℕ} {x : ZMod (2 ^ m)} (h : 2 ^ e * x = 0) (hle : n + e ≤ m) :
    2 ^ n ∣ x := by
  have h' : (2 ^ m : ℕ) ∣ 2 ^ e * x.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa using h
  have he := (pow_dvd_pow 2 hle).trans h'
  rw [add_comm, pow_add] at he
  obtain ⟨a, ha⟩ := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2 ^ e) he
  exact ⟨a, by simpa using congrArg (Nat.cast : ℕ → ZMod (2 ^ m)) ha⟩

-- The product Q divides 2^e P. Since Q is monic, 2^e kills the remainder of P modulo Q,
-- so we can still recover divisibility of the coefficients up to precision m - e.
private lemma propagate {m R S H : ℕ} (z : ℕ → ZMod (2 ^ m)) (P : (ZMod (2 ^ m))[X])
    (ho : ∀ i, 2 ∣ 1 - z i) (hd : ∀ i < S, ∀ j < i, z i - z j ∣ 2 ^ H)
    (hz : ∀ i < S, (X - C (z i)) ^ R ∣ P)
    (hm : S * R + H * R * R * S ^ 2 ≤ m) : deep (S * R) (taylor 1 P) := by
  let Q := ∏ i ∈ range S, (X - C (z i)) ^ R
  have hQ : Q.Monic := monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C _).pow _
  have h := (modByMonic_eq_zero_iff_dvd hQ).mpr (combine_many z P R H S hz hd)
  rw [C_mul', smul_modByMonic] at h
  have h₁ : deep (S * R) (taylor 1 (P %ₘ Q)) := by
    intro t
    apply kill (e := H * R * R * S ^ 2) _ (by omega)
    simpa using congrArg (fun f => (taylor 1 f).coeff t) h
  have h₂ : deep (S * R) (taylor 1 (Q * (P /ₘ Q))) := by
    rw [taylor_mul]
    exact deep_of_dvd (deep_prod z R S ho) (dvd_mul_right _ _)
  have he := congrArg (taylor 1) (modByMonic_add_div P Q)
  rw [map_add] at he
  rw [← he]
  intro t
  rw [coeff_add]
  exact dvd_add (h₁ t) (h₂ t)

end Interpolation

section Moments

variable {ι : Type*} [Fintype ι]

-- For weights x i = z^(n i), the t-th moment is z^t times the t-th Taylor coefficient at z.
private def moment (n : ι → ℕ) (c : ι → ℤ) (x : ι → ℕ) (t : ℕ) : ℤ :=
  ∑ i, c i * (n i).choose t * x i

private lemma aux_exists (n : ι → ℕ) {b f L T : ℕ}
    (hn : ∀ i, n i ≤ 2 ^ b) (hf : Fintype.card ι ≤ 2 ^ f)
    (h : (f + L + b * T + 1) * T < L * Fintype.card ι) :
    ∃ c : ι → ℤ, c ≠ 0 ∧ (∀ i, |c i| ≤ (2 : ℤ) ^ L) ∧
      ∀ t < T, moment n c (fun _ => 1) t = 0 := by
  classical
  let B := f + L + b * T + 1
  let F : (ι → Fin (2 ^ L)) → Fin T → Fin (2 ^ B) := fun v t =>
    ⟨∑ i, (v i).val * (n i).choose t.val, by
      calc
        _ ≤ ∑ _i : ι, 2 ^ L * (2 ^ b) ^ T := by
          apply sum_le_sum
          intro i _
          exact Nat.mul_le_mul (v i).isLt.le ((Nat.choose_le_pow _ _).trans
            ((Nat.pow_le_pow_left (hn i) _).trans (Nat.pow_le_pow_right (by positivity) t.isLt.le)))
        _ ≤ 2 ^ f * (2 ^ L * (2 ^ b) ^ T) := by
          rw [sum_const, card_univ, smul_eq_mul]
          exact Nat.mul_le_mul_right _ hf
        _ < 2 ^ B := by
          rw [← mul_assoc, ← pow_mul, ← pow_add, ← pow_add]
          exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)⟩
  obtain ⟨u, v, huv, he⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by
    simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) h)
  refine ⟨fun i => ((u i).val : ℤ) - (v i).val, ?_, ?_, ?_⟩
  · intro hz
    apply huv
    ext i
    have heq := congrFun hz i
    simpa [sub_eq_zero] using heq
  · intro i
    have hu : ((u i).val : ℤ) < 2 ^ L := by exact_mod_cast (u i).isLt
    have hv : ((v i).val : ℤ) < 2 ^ L := by exact_mod_cast (v i).isLt
    dsimp only
    exact abs_le.mpr (by constructor <;> omega)
  · intro t ht
    have h' : ∑ i, (u i).val * (n i).choose t = ∑ i, (v i).val * (n i).choose t :=
      congrArg Fin.val (congrFun he ⟨t, ht⟩)
    simp only [moment, Nat.cast_one, mul_one, sub_mul, sum_sub_distrib, sub_eq_zero]
    exact_mod_cast h'

private lemma moment_bound (n : ι → ℕ) (c : ι → ℤ) (x : ι → ℕ) {b f L K : ℕ}
    (hn : ∀ i, n i ≤ 2 ^ b) (hf : Fintype.card ι ≤ 2 ^ f)
    (hc : ∀ i, |c i| ≤ (2 : ℤ) ^ L) (hx : ∀ i, x i ≤ 2 ^ K) (t : ℕ) :
    |moment n c x t| ≤ 2 ^ (f + L + b * t + K) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : ι, (2 : ℤ) ^ L * (2 ^ b) ^ t * 2 ^ K := by
      apply sum_le_sum
      intro i _
      rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
      have hn' := (Nat.choose_le_pow (n i) t).trans (Nat.pow_le_pow_left (hn i) t)
      gcongr
      · apply hc
      · exact_mod_cast hn'
      · exact_mod_cast hx i
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, pow_add, pow_add, pow_add, pow_mul,
        mul_assoc, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hf) (by positivity)

private lemma choose_step (n t : ℕ) :
    (n.choose (t + 1) : ℤ) * (t + 1) = (n.choose t : ℤ) * ((n : ℤ) - t) := by
  by_cases h : t ≤ n
  · simpa [Nat.cast_sub h] using congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq n t)
  · simp [Nat.choose_eq_zero_of_lt (show n < t by omega),
      Nat.choose_eq_zero_of_lt (show n < t + 1 by omega)]

-- Annihilate one term at a time by replacing c_i by (n_i - n_a)c_i.
omit [Fintype ι] in
private lemma determinate (n : ι → ℕ) (hi : Function.Injective n) (s : Finset ι) (c : ι → ℤ)
    (hz : ∀ t < s.card, ∑ i ∈ s, c i * (n i).choose t = 0) : ∀ i ∈ s, c i = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha] at hz
    have he := ih (fun i => c i * ((n i : ℤ) - n a)) (by
      intro t ht
      let F := fun i => c i * ((n i : ℤ) - n a) * (n i).choose t
      change ∑ i ∈ s, F i = 0
      have hF : F a = 0 := by simp [F]
      rw [← zero_add (∑ i ∈ s, F i), ← hF, ← sum_insert ha]
      calc
        _ = (∑ i ∈ insert a s, c i * (n i).choose (t + 1)) * (t + 1 : ℤ) +
            (∑ i ∈ insert a s, c i * (n i).choose t) * ((t : ℤ) - n a) := by
          rw [sum_mul, sum_mul, ← sum_add_distrib]
          refine sum_congr rfl fun i _ => ?_
          rw [mul_assoc (c i) _ ((t : ℤ) + 1), choose_step]
          dsimp [F]
          ring
        _ = F a := by rw [hz _ (by omega), hz _ (by omega), hF]; ring)
    have hs : ∀ i ∈ s, c i = 0 := fun i h => (mul_eq_zero.mp (he i h)).resolve_right
      (sub_ne_zero.mpr (by exact_mod_cast hi.ne (ne_of_mem_of_not_mem h ha)))
    intro i hi'
    rcases mem_insert.mp hi' with rfl | h
    · simpa [sum_insert ha, sum_eq_zero hs] using hz 0 (by omega)
    · exact hs i h

end Moments

section Extrapolation

variable {ι : Type*} [Fintype ι] {m : ℕ}

private noncomputable def auxPoly (m : ℕ) (n : ι → ℕ) (c : ι → ℤ) : (ZMod (2 ^ m))[X] :=
  ∑ i, monomial (n i) (c i : ZMod (2 ^ m))

private lemma scale_coeff (n : ι → ℕ) (c : ι → ℤ) (x : ι → ℕ) (z : ZMod (2 ^ m))
    (hx : ∀ i, z ^ n i = x i) (t : ℕ) :
    (taylor z (auxPoly m n c)).coeff t * z ^ t = (moment n c x t : ZMod (2 ^ m)) := by
  rw [taylor_coeff]
  simp only [auxPoly, map_sum, eval_finsetSum, sum_mul, moment,
    Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  refine sum_congr rfl fun i _ => ?_
  rw [hasseDeriv_monomial, eval_monomial, ← hx i]
  by_cases h : t ≤ n i
  · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h]
    ring
  · simp [Nat.choose_eq_zero_of_lt (not_le.mp h)]

private lemma root_of_moments (n : ι → ℕ) (c : ι → ℤ) (x : ι → ℕ) (z : ZMod (2 ^ m))
    (hu : IsUnit z) (hx : ∀ i, z ^ n i = x i) {N : ℕ}
    (he : ∀ t < N, moment n c x t = 0) : (X - C z) ^ N ∣ auxPoly m n c := by
  rw [X_sub_C_pow_dvd_iff, ← taylor_apply, X_pow_dvd_iff]
  intro t ht
  apply (hu.pow t).mul_right_cancel
  rw [scale_coeff n c x z hx, he t ht, Int.cast_zero, zero_mul]

private lemma small_of_dvd {N : ℕ} {w : ℤ} (hm : N ≤ m)
    (hw : |w| < (2 : ℤ) ^ N) (hd : (2 : ZMod (2 ^ m)) ^ N ∣ (w : ZMod (2 ^ m))) : w = 0 := by
  let f := ZMod.castHom (pow_dvd_pow (2 : ℕ) hm) (ZMod (2 ^ N))
  have h := map_dvd f hd
  have hz : (2 : ZMod (2 ^ N)) ^ N = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (ZMod.natCast_eq_zero_iff (2 ^ N) (2 ^ N)).mpr (dvd_refl _)
  rw [map_pow, map_ofNat, hz, zero_dvd_iff, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h
  simpa using (show w.natAbs < 2 ^ N by exact_mod_cast (Int.natCast_natAbs w ▸ hw :
    (w.natAbs : ℤ) < 2 ^ N))

-- Start with T vanishing moments at 1. The inequality h₁ propagates R of them to each
-- of the S units z s. After combining the SR factors, h₂ gives enough moments back at 1
-- to determine every coefficient. The last two inequalities budget the modular precision.
private lemma no_cluster (n : ι → ℕ) (x : ℕ → ι → ℕ) (z : ℕ → ZMod (2 ^ m))
    {b f L T S R H K : ℕ}
    (hi : Function.Injective n) (hn : ∀ i, n i ≤ 2 ^ b) (hf : Fintype.card ι ≤ 2 ^ f)
    (hx : ∀ s < S, ∀ i, x s i ≤ 2 ^ K) (hu : ∀ s, IsUnit (z s))
    (ho : ∀ s, 2 ∣ 1 - z s) (hz : ∀ s i, z s ^ n i = x s i)
    (hd : ∀ i < S, ∀ j < i, z i - z j ∣ 2 ^ H)
    (hp : (f + L + b * T + 1) * T < L * Fintype.card ι)
    (h₁ : f + L + b * R + K + R < T) (h₂ : f + L + b * Fintype.card ι + Fintype.card ι < S * R)
    (ht : T ≤ m) (hm : S * R + H * R * R * S ^ 2 ≤ m) : False := by
  obtain ⟨c, hc, hb, he⟩ := aux_exists n hn hf hp
  have ha := root_of_moments n c (fun _ => 1) (1 : ZMod (2 ^ m)) isUnit_one (by simp) he
  have hroot : ∀ s < S, (X - C (z s)) ^ R ∣ auxPoly m n c := by
    intro s hs
    apply root_of_moments n c (x s) (z s) (hu s) (hz s)
    intro t ht'
    apply small_of_dvd (m := m) (N := T - t) (by omega)
    · refine (moment_bound n c (x s) hn hf hb (hx s hs) t).trans_lt ?_
      exact pow_lt_pow_right₀ (by decide) (by have := Nat.mul_le_mul_left b ht'.le; omega)
    · rw [← scale_coeff n c _ _ (hz s)]
      refine dvd_mul_of_dvd_left ?_ _
      have hd' := deep_pow (deep_linear (show 2 ∣ z s - 1 by
        simpa using (ho s).neg_right)) T
      obtain ⟨W, hW⟩ := ha
      rw [hW, taylor_mul, taylor_pow]
      exact deep_mul (n := 0) hd' (by intro j; simp) t
  have hc' := propagate z _ ho hd hroot hm
  apply hc
  funext i
  refine determinate n hi univ c ?_ i (mem_univ _)
  intro t ht'
  rw [card_univ] at ht'
  suffices moment n c (fun _ => 1) t = 0 by simpa [moment] using this
  apply small_of_dvd (m := m) (N := S * R - t) (by omega)
  · refine (moment_bound n c (fun _ => 1) hn hf hb (K := 0) (by simp) t).trans_lt ?_
    exact pow_lt_pow_right₀ (by decide) (by have := Nat.mul_le_mul_left b ht'.le; omega)
  · rw [← scale_coeff n c _ (1 : ZMod (2 ^ m)) (by simp), one_pow, mul_one]
    exact hc' t

end Extrapolation

section Powers

private lemma parametrize {G : Type*} [CommGroup G] {a p : G} {k d : ℕ}
    (h : k.Coprime d) (he : a ^ d = p ^ k) : ∃ u : G, u ^ k = a ∧ u ^ d = p := by
  let r := k.gcdA d
  let s := k.gcdB d
  have hb : (k : ℤ) * r + d * s = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, h.gcd_eq_one, Nat.cast_one]
  refine ⟨a ^ r * p ^ s, ?_, ?_⟩
  · rw [mul_pow, ← zpow_natCast (a ^ r), ← zpow_natCast (p ^ s), ← zpow_mul, ← zpow_mul,
      mul_comm r, mul_comm s, zpow_mul p, zpow_natCast, ← he, ← zpow_natCast a d, ← zpow_mul,
      ← zpow_add, hb, zpow_one]
  · rw [mul_pow, ← zpow_natCast (a ^ r), ← zpow_natCast (p ^ s), ← zpow_mul, ← zpow_mul,
      mul_comm r, mul_comm s, zpow_mul a, zpow_natCast, he, ← zpow_natCast p k, ← zpow_mul,
      ← zpow_add, hb, zpow_one]

-- Cancelling the gcd of the two exponents loses at most its bit length,
-- provided both bases are squared to remove the sign ambiguity.
private lemma reduce_exponent {x y g m B : ℕ} (hx : Odd x) (hy : Odd y)
    (hg : 0 < g) (hb : g < 2 ^ B) (hlt : y ^ g < x ^ g)
    (h : 2 ^ (m + B) ∣ x ^ g - y ^ g) : 2 ^ m ∣ x ^ 2 - y ^ 2 := by
  have hyx := (Nat.pow_lt_pow_iff_left hg.ne').mp hlt
  have hxy := even_iff_two_dvd.mp (Nat.Odd.sub_odd hx hy)
  have hd := h.trans (Nat.sub_dvd_pow_sub_pow _ _ 2)
  rw [← pow_mul, ← pow_mul] at hd
  have hg' : g * 2 ≠ 0 := by positivity
  have hm := (multiplicity_dvd_iff_le (Nat.sub_ne_zero_of_lt
    (Nat.pow_lt_pow_left hyx hg'))).mp hd
  have hev : Even (g * 2) := by simp
  have he := Nat.multiplicity_pow_two_sub_pow hyx hxy hx.not_two_dvd_nat hg' hev
  have he' := Nat.multiplicity_pow_two_sub_pow hyx hxy hx.not_two_dvd_nat
    (by decide : 2 ≠ 0) (by decide)
  have hm' : multiplicity 2 (g * 2) < B + 1 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_succ]
    exact (Nat.le_of_dvd (by positivity) (pow_multiplicity_dvd 2 (g * 2))).trans_lt
      (Nat.mul_lt_mul_of_pos_right hb (by decide))
  exact (multiplicity_dvd_iff_le (Nat.sub_ne_zero_of_lt
    (Nat.pow_lt_pow_left hyx (by decide : 2 ≠ 0)))).mpr (by omega)

private lemma power_parameter {a p k d m B : ℕ} (ha : Odd a) (hp : Odd p)
    (hd : 0 < d) (hk : 0 < k) (hb : d < 2 ^ B) (hlt : a ^ d < p ^ k)
    (h : 2 ^ (m + B) ∣ p ^ k - a ^ d) :
    ∃ (u : ZMod (2 ^ m)) (l r : ℕ), IsUnit u ∧ 0 < l ∧ l ≤ k ∧ r ≤ d ∧
      u ^ l = (a : ZMod (2 ^ m)) ^ 2 ∧ u ^ r = (p : ZMod (2 ^ m)) ^ 2 := by
  let g := k.gcd d
  let l := k / g
  let r := d / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left d hk
  have hl : l * g = k := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hr : r * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hh : 2 ^ m ∣ (p ^ l) ^ 2 - (a ^ r) ^ 2 := by
    apply reduce_exponent (g := g) hp.pow ha.pow hg ((Nat.gcd_le_right k hd).trans_lt hb)
    · rwa [← pow_mul, ← pow_mul, hl, hr]
    · rwa [← pow_mul, ← pow_mul, hl, hr]
  have hlt' : a ^ r < p ^ l := by
    apply (Nat.pow_lt_pow_iff_left hg.ne').mp
    rwa [← pow_mul, ← pow_mul, hl, hr]
  have hmod := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hlt'.le 2)).mpr hh
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  push_cast at hcast
  have hua := ((ZMod.isUnit_iff_coprime a (2 ^ m)).mpr
    ((Nat.coprime_two_right.mpr ha).pow_right _)).pow 2
  have hup := ((ZMod.isUnit_iff_coprime p (2 ^ m)).mpr
    ((Nat.coprime_two_right.mpr hp).pow_right _)).pow 2
  obtain ⟨v, hv, hw⟩ := parametrize (a := hua.unit) (p := hup.unit)
    (k := l) (d := r) (Nat.coprime_div_gcd_div_gcd hg) (by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, IsUnit.unit_spec, IsUnit.unit_spec,
        ← pow_mul, ← pow_mul, mul_comm 2 r, mul_comm 2 l, pow_mul, pow_mul]
      exact hcast)
  refine ⟨v, l, r, v.isUnit, Nat.div_pos (Nat.gcd_le_left d hk) hg,
    Nat.div_le_self _ _, Nat.div_le_self _ _, ?_, ?_⟩
  · rw [← Units.val_pow_eq_pow_val, hv, IsUnit.unit_spec]
  · rw [← Units.val_pow_eq_pow_val, hw, IsUnit.unit_spec]

private lemma unit_odd {m : ℕ} (hm : 0 < m) {z : ZMod (2 ^ m)} (hz : IsUnit z) :
    2 ∣ 1 - z := by
  have hu : IsUnit (z.val : ZMod (2 ^ m)) := by simpa using hz
  have hc := (ZMod.isUnit_iff_coprime _ _).mp hu
  obtain ⟨t, ht⟩ := Nat.coprime_two_right.mp ((Nat.coprime_pow_right_iff hm _ _).mp hc)
  have he : z = 2 * (t : ZMod (2 ^ m)) + 1 := by
    simpa using congrArg (Nat.cast : ℕ → ZMod (2 ^ m)) ht
  exact ⟨-(t : ZMod (2 ^ m)), by rw [he]; ring⟩

private lemma separate {m p B i j r : ℕ} (u : ZMod (2 ^ m)) (hp : 1 < p) (hb : p < 2 ^ B)
    (hu : u ^ r = (p : ZMod (2 ^ m)) ^ 2) (hj : j < i) :
    u ^ i - u ^ j ∣ 2 ^ (B * (2 * i)) := by
  have he : u ^ i - u ^ j ∣ ((p ^ (2 * i) - p ^ (2 * j) : ℕ) : ZMod (2 ^ m)) := by
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) (by omega)), Nat.cast_pow, Nat.cast_pow,
      pow_mul, pow_mul, ← hu, ← pow_mul, ← pow_mul, mul_comm r, mul_comm r, pow_mul, pow_mul]
    exact sub_dvd_pow_sub_pow _ _ _
  have hlt := Nat.pow_lt_pow_right hp (show 2 * j < 2 * i by omega)
  obtain ⟨e, t, ht, heq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.sub_ne_zero_of_lt hlt)
  have he' : e ≤ B * (2 * i) := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    refine (Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) ?_).trans
      ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left hb.le _))
    rw [heq]
    exact dvd_mul_right _ _
  rw [heq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at he
  have ht' := (ZMod.isUnit_iff_coprime t (2 ^ m)).mpr ((Nat.coprime_two_right.mpr ht).pow_right _)
  exact (ht'.dvd_mul_right.mp he).trans (pow_dvd_pow _ he')

end Powers

section Grid

-- The two integer coordinates i,j index the powers a^(2i) p^(2j).
private abbrev Grid (B : ℕ) := Fin (B ^ 10) × Fin (B ^ 10)

private def weight (a p : ℕ) {B : ℕ} (s : ℕ) (i : Grid B) : ℕ :=
  (p ^ (2 * i.2.val) * a ^ (2 * i.1.val)) ^ s

private lemma weight_bound {a p B : ℕ} (ha : a ≤ p ^ 2) (hb : p < 2 ^ B)
    (s : ℕ) (hs : s < B ^ 6) (i : Grid B) : weight a p s i ≤ 2 ^ (6 * B ^ 17) := by
  calc
    _ ≤ ((2 ^ B) ^ (2 * B ^ 10) * ((2 ^ B) ^ 2) ^ (2 * B ^ 10)) ^ (B ^ 6) := by
      unfold weight
      have ha' := ha.trans (Nat.pow_le_pow_left hb.le 2)
      gcongr <;>
        first | exact Nat.succ_le_of_lt (by positivity) | exact i.2.isLt.le | exact i.1.isLt.le
    _ = _ := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      ring

-- Equal indices give congruent weights. The weights fit below the modulus, so their
-- p-adic valuations agree, recovering the second coordinate even when a = 1.
private lemma index_injective {a p B l r m : ℕ} (hp : p.Prime) (ha : ¬p ∣ a)
    (hl : 0 < l) (u : ZMod (2 ^ m)) (he : ∀ i : Grid B, u ^ (l * i.1.val + r * i.2.val) =
      (weight a p 1 i : ZMod (2 ^ m))) (hw : ∀ i : Grid B, weight a p 1 i < 2 ^ m) :
    Function.Injective (fun i : Grid B => l * i.1.val + r * i.2.val) := by
  have hval (i : Grid B) : multiplicity p (weight a p 1 i) = 2 * i.2.val := by
    have ha' : a ≠ 0 := by rintro rfl; simp at ha
    rw [weight, pow_one, multiplicity_base_pow_mul hp.one_lt (pow_ne_zero _ ha'),
      multiplicity_eq_zero_of_not_dvd (mt hp.dvd_of_dvd_pow ha), zero_add]
  intro i j hij
  change l * i.1.val + r * i.2.val = l * j.1.val + r * j.2.val at hij
  have he' := (ZMod.natCast_eq_natCast_iff _ _ _).mp ((he i).symm.trans
    ((congrArg (u ^ ·) hij).trans (he j)))
  have heq := he'.eq_of_lt_of_lt (hw i) (hw j)
  have h₂ : i.2.val = j.2.val := by
    have h := congrArg (multiplicity p) heq
    rw [hval, hval] at h
    omega
  rw [h₂] at hij
  exact Prod.ext (Fin.ext (Nat.mul_left_cancel hl (Nat.add_right_cancel hij))) (Fin.ext h₂)

private lemma grid_impossible {a p B l r : ℕ} (hB : 100 ≤ B) (hp : p.Prime) (ha : ¬p ∣ a)
    (hap : a ≤ p ^ 2) (hb : p < 2 ^ B) (hbig : B ^ 20 ≤ p)
    (hl : 0 < l) (hkl : l ≤ 2 * p) (hr : r ≤ p)
    (u : ZMod (2 ^ (B ^ 52))) (hu : IsUnit u)
    (hua : u ^ l = (a : ZMod (2 ^ (B ^ 52))) ^ 2)
    (hup : u ^ r = (p : ZMod (2 ^ (B ^ 52))) ^ 2) : False := by
  have hB1 : 1 < B := by omega
  have hpos : 0 < B := by omega
  let n (i : Grid B) := l * i.1.val + r * i.2.val
  have hz (s : ℕ) (i : Grid B) : (u ^ s) ^ n i = (weight a p s i : ZMod (2 ^ (B ^ 52))) := by
    rw [← pow_mul, mul_comm s, pow_mul]
    simp only [n, pow_add, pow_mul, hua, hup, weight, Nat.cast_pow, Nat.cast_mul]
    rw [mul_comm]
  have hn (i : Grid B) : n i ≤ 2 ^ (4 * B) := by
    have hD := (Nat.pow_le_pow_right hpos (show 10 ≤ 20 by decide)).trans hbig
    calc
      _ ≤ (2 * p) * p + p * p := Nat.add_le_add (Nat.mul_le_mul hkl (i.1.isLt.le.trans hD))
          (Nat.mul_le_mul hr (i.2.isLt.le.trans hD))
      _ ≤ p ^ 2 * p ^ 2 := by
        have h := hp.two_le
        have hsq : 3 ≤ p ^ 2 := by nlinarith
        nlinarith only [Nat.mul_le_mul_right (p ^ 2) hsq]
      _ ≤ (2 ^ B) ^ 2 * (2 ^ B) ^ 2 := by gcongr
      _ = _ := by rw [← pow_add, ← pow_mul, mul_comm B]
  have hi : Function.Injective n := by
    apply index_injective hp ha hl u (by simpa using hz 1)
    intro i
    apply (weight_bound hap hb 1 (Nat.one_lt_pow (by decide) hB1) i).trans_lt
    apply Nat.pow_lt_pow_right (by decide)
    calc
      _ < B * B ^ 17 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = B ^ 18 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hpos (by decide)
  have hcard : Fintype.card (Grid B) = B ^ 20 := by simp [Grid]; ring
  -- Bound coefficients by 2^L and weights by 2^K. We need T to dominate L + K + bR
  -- and SR to dominate the bit size of the first B^20 moments at 1.
  refine no_cluster n (weight a p) (fun s => u ^ s) (b := 4 * B) (f := B)
    (L := 10 * B ^ 17) (T := B ^ 18) (S := B ^ 6) (R := B ^ 16) (H := 2 * B ^ 7)
    (K := 6 * B ^ 17) hi hn (by rw [hcard]; exact hbig.trans hb.le) (weight_bound hap hb)
    (fun s => hu.pow s) (fun s => unit_odd (by positivity) (hu.pow s)) hz ?_ ?_ ?_ ?_ ?_ ?_
  · intro i h j hj
    apply (separate u hp.one_lt hb hup hj).trans
    apply pow_dvd_pow
    nlinarith only [Nat.mul_le_mul_left B h.le]
  · rw [hcard]
    have h₁ : B ^ 18 ≤ B ^ 35 := Nat.pow_le_pow_right hpos (by decide)
    have h₂ : B ^ 19 ≤ B ^ 35 := Nat.pow_le_pow_right hpos (by decide)
    have h₃ : 100 * B ^ 35 ≤ B ^ 36 := by
      exact (Nat.mul_le_mul_right _ hB).trans_eq (pow_succ' _ _).symm
    have h₄ : B ^ 36 < B ^ 37 := Nat.pow_lt_pow_right hB1 (by decide)
    nlinarith only [h₁, h₂, h₃, h₄, Nat.zero_le (B ^ 35)]
  · have h₁ : B ≤ B ^ 17 := Nat.le_self_pow (by decide) _
    have h₂ : B ^ 16 ≤ B ^ 17 := Nat.pow_le_pow_right hpos (by decide)
    have h₃ : 100 * B ^ 17 ≤ B ^ 18 := by
      exact (Nat.mul_le_mul_right _ hB).trans_eq (pow_succ' _ _).symm
    nlinarith only [h₁, h₂, h₃, show 0 < B ^ 17 by positivity]
  · rw [hcard]
    have h₁ : B ≤ B ^ 21 := Nat.le_self_pow (by decide) _
    have h₂ : B ^ 17 ≤ B ^ 21 := Nat.pow_le_pow_right hpos (by decide)
    have h₃ : B ^ 20 ≤ B ^ 21 := Nat.pow_le_pow_right hpos (by decide)
    have h₄ : 100 * B ^ 21 ≤ B ^ 22 := by
      exact (Nat.mul_le_mul_right _ hB).trans_eq (pow_succ' _ _).symm
    nlinarith only [h₁, h₂, h₃, h₄, show 0 < B ^ 21 by positivity]
  · exact Nat.pow_le_pow_right hpos (by decide)
  · have h₁ : B ^ 22 ≤ B ^ 51 := Nat.pow_le_pow_right hpos (by decide)
    have h₂ : 100 * B ^ 51 ≤ B ^ 52 := by
      exact (Nat.mul_le_mul_right _ hB).trans_eq (pow_succ' _ _).symm
    nlinarith only [h₁, h₂, Nat.zero_le (B ^ 51)]

end Grid

section Equation

-- Modulo twice the 2-part of p - 1 the right side is 1, but p is not.
private lemma exponent_even {p a k : ℕ} (hp : Odd p) (ha : Odd a) (h5 : 5 ≤ p)
    (he : (p - 1).factorial + a ^ (p - 1) = p ^ k) : Even k := by
  let v := multiplicity 2 (p - 1)
  let M := 2 ^ (v + 1)
  have hd : 2 ^ v ∣ p - 1 := pow_multiplicity_dvd _ _
  have hF : M ∣ (p - 1).factorial := by
    have h : (p - 1).factorial = (p - 1) * (p - 2).factorial := by
      simpa [show p - 2 + 1 = p - 1 by omega] using Nat.factorial_succ (p - 2)
    rw [h, show M = 2 ^ v * 2 from pow_succ _ _]
    exact Nat.mul_dvd_mul hd (Nat.dvd_factorial (by decide) (by omega))
  have ht (x : ℕ) (hx : Odd x) : (x : ZMod M) ^ (2 ^ v) = 1 := by
    have h := Nat.ModEq.pow_totient ((Nat.coprime_two_right.mpr hx).pow_right (v + 1))
    rw [Nat.totient_prime_pow Nat.prime_two (by omega), Nat.succ_sub_one, show 2 - 1 = 1 by rfl,
      mul_one] at h
    simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ M).mpr h
  have h₁ : (a : ZMod M) ^ (p - 1) = 1 := by
    obtain ⟨w, hw⟩ := hd
    rw [hw, pow_mul, ht a ha, one_pow]
  have h₂ := congrArg (Nat.cast : ℕ → ZMod M) he
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, (ZMod.natCast_eq_zero_iff _ M).mpr hF, h₁,
    zero_add] at h₂
  by_contra hk
  have hc := (Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp hk)).pow_right v
  have hg := pow_gcd_eq_one.mpr ⟨h₂.symm, ht p hp⟩
  rw [hc.gcd_eq_one, pow_one] at hg
  have hmp : M ∣ p - 1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp
    ((ZMod.natCast_eq_natCast_iff _ _ M).mp (by simpa using hg.symm))
  have hle : v + 1 ≤ v := (multiplicity_dvd_iff_le (by omega : p - 1 ≠ 0)).mp hmp
  omega

private lemma size_bounds {p a k : ℕ} (hp : p.Prime) (ho : Odd p) (h5 : 5 ≤ p)
    (he : (p - 1).factorial + a ^ (p - 1) = p ^ k) :
    Odd a ∧ ¬p ∣ a ∧ 0 < k ∧ k ≤ 2 * p ∧ a ≤ p ^ 2 := by
  have hF : 2 ∣ (p - 1).factorial := Nat.dvd_factorial (by decide) (by omega)
  have hpos := Nat.factorial_pos (p - 1)
  have hk : 0 < k := by
    by_contra! h
    have h₀ : k = 0 := by omega
    rw [h₀, pow_zero] at he
    omega
  have ha : Odd a := by
    apply Nat.not_even_iff_odd.mp
    intro h
    apply (ho.pow (n := k)).not_two_dvd_nat
    rw [← he]
    exact dvd_add hF ((even_iff_two_dvd.mp h).trans (dvd_pow_self _ (by omega)))
  have hpa : ¬p ∣ a := by
    intro h
    have h₁ := h.trans (dvd_pow_self a (by omega : p - 1 ≠ 0))
    have h₂ := (Nat.dvd_add_iff_left h₁).mpr (he.symm ▸ dvd_pow_self p hk.ne')
    exact (by omega : ¬ p ≤ p - 1) (hp.dvd_factorial.mp h₂)
  refine ⟨ha, hpa, hk, ?_⟩
  have hlt : a ^ (p - 1) < p ^ k := by omega
  have hbound : k ≤ 2 * (p - 1) := by
    obtain ⟨s, hs⟩ := exponent_even ho ha h5 he
    obtain ⟨t, ht⟩ := hp.even_sub_one (by omega)
    have he' : (p - 1).factorial = (p ^ s + a ^ t) * (p ^ s - a ^ t) := by
      rw [← Nat.sq_sub_sq, ← pow_mul, ← pow_mul, mul_two, mul_two, ← ht, ← hs]
      omega
    have hd : p ^ s + a ^ t ∣ (p - 1).factorial := ⟨_, he'⟩
    have hle := (Nat.le_add_right _ _).trans (Nat.le_of_dvd hpos hd)
    have hs' : s ≤ p - 1 := (Nat.pow_le_pow_iff_right hp.one_lt).mp
      (hle.trans ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (Nat.sub_le p 1) _)))
    omega
  refine ⟨by omega, ?_⟩
  apply (Nat.pow_le_pow_iff_left (by omega : p - 1 ≠ 0)).mp
  rw [← pow_mul]
  exact hlt.le.trans (Nat.pow_le_pow_right hp.pos hbound)

open Filter in
private lemma bit_threshold : ∃ N : ℕ, ∀ p : ℕ, N ≤ p →
    ∃ B : ℕ, 100 ≤ B ∧ p < 2 ^ B ∧ B ^ 20 ≤ p ∧ 2 * (B ^ 52 + B) ≤ p - 1 := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 52 (by norm_num : (1 : ℝ) < 2)
  have hsmall := ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  obtain ⟨n, hn⟩ := eventually_atTop.1 hsmall
  refine ⟨2 ^ (n + 100), fun p hp => ?_⟩
  let B := Nat.log 2 p + 1
  have hB : n + 100 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) hp
  have hb : 100 ≤ B := by unfold B; omega
  have h₁ : 16 * B ^ 52 < 2 ^ B := by
    have h : (B : ℝ) ^ 52 / (2 : ℝ) ^ B < 1 / 16 := hn B (by unfold B; omega)
    have he := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ B) (by norm_num : (0 : ℝ) < 16)).mp h
    rw [mul_comm, one_mul] at he
    exact_mod_cast he
  have h₂ : 2 ^ B ≤ p * 2 := by
    rw [show B = Nat.log 2 p + 1 from rfl, pow_succ]
    exact Nat.mul_le_mul_right 2 (Nat.pow_log_le_self _ (ne_of_gt (lt_of_lt_of_le
      (by positivity) hp)))
  have h₃ : B ^ 20 ≤ B ^ 52 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₄ : B ≤ B ^ 52 := Nat.le_self_pow (by decide) _
  exact ⟨B, hb, Nat.lt_pow_succ_log_self (by decide) p, by omega, by omega⟩

private lemma bounded : ∃ N : ℕ, ∀ a k p : ℕ, p.Prime → Odd p →
    (p - 1).factorial + a ^ (p - 1) = p ^ k → a ≤ N ^ 2 ∧ k ≤ 2 * N ∧ p ≤ N := by
  obtain ⟨N, hN⟩ := bit_threshold
  refine ⟨N + 5, fun a k p hp ho he => ?_⟩
  by_cases h5 : 5 ≤ p
  · obtain ⟨ha, hpa, hk, hkl, hap⟩ := size_bounds hp ho h5 he
    by_cases h : p ≤ N + 5
    · exact ⟨hap.trans (Nat.pow_le_pow_left h 2), by omega, h⟩
    obtain ⟨B, hB, hb, hbig, hfact⟩ := hN p (by omega)
    have hd := (Nat.pow_dvd_factorial_mul (by decide : 0 < 2) _).trans
      (Nat.factorial_dvd_factorial hfact)
    have hlt : a ^ (p - 1) < p ^ k := by have := Nat.factorial_pos (p - 1); omega
    rw [show (p - 1).factorial = p ^ k - a ^ (p - 1) by omega] at hd
    obtain ⟨u, l, r, hu, hl, hlk, hr, hua, hup⟩ :=
      power_parameter ha ho (by omega) hk (by omega : p - 1 < 2 ^ B) hlt hd
    exact (grid_impossible hB hp hpa hap hb hbig hl (hlk.trans hkl) (by omega : r ≤ p)
      u hu hua hup).elim
  · have hp3 : p = 3 := by have := hp.two_le; rw [Nat.odd_iff] at ho; omega
    subst p
    have h3 : 3 ^ k = a ^ 2 + 2 := by rw [← he, add_comm]; rfl
    have ht := (MetaMathlibExt.three_pow_eq_sq_add_two_iff k a).mp h3
    simp only [Prod.mk.injEq] at ht
    have : 5 ≤ (N + 5) ^ 2 := (show 5 ≤ N + 5 by omega).trans (Nat.le_self_pow (by decide) _)
    omega

end Equation

/--
Resolved true: Brindza and Erdős proved that there are only finitely many solutions;
erdosproblems.com/405 lists the problem as proved. The list of all solutions, `2! + 1² = 3`,
`2! + 5² = 3³` and `4! + 1⁴ = 5²`, due to Yu and Liu (cited below), is not proved here. Source: T.
F. Bloom, Erdős Problems, Problem #405, https://www.erdosproblems.com/405 (status PROVED (LEAN));
resolution: B. Brindza and P. Erdős, On some Diophantine problems involving powers and factorials,
J. Austral. Math. Soc. Ser. A 51 (1991), 1-7; K. Yu and D. Liu, A complete resolution of a problem
of Erdős and Graham, Rocky Mountain J. Math. (1996), 1235-1244, Brindza-Erdős, Theorem 2: all
solutions in positive integers a, k and primes p > 2 are bounded by an effective absolute constant;
Yu-Liu: the only ones are 2! + 1² = 3, 2! + 5² = 3³, 4! + 1⁴ = 5².
-/
public theorem finitelyManyFactorialPowerSolutions_holds :
    finitelyManyFactorialPowerSolutions := by
  obtain ⟨N, hN⟩ := bounded
  refine ((Set.finite_Iic (N ^ 2)).prod ((Set.finite_Iic (2 * N)).prod
    (Set.finite_Iic N))).subset ?_
  rintro ⟨a, k, p⟩ ⟨hp, ho, he⟩
  exact hN a k p hp ho he

end MathlibExt.NumberTheory.FactorialPlusPowerPrimePowerErdosProblem405Wanted
