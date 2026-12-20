/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessMulEMul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import MathlibExt.NumberTheory.GeneralizedMarkovTreeComputation
import MathlibExt.NumberTheory.GeneralizedMarkovCongruence
import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessPairwiseCoprime
import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessStep
import Mathlib.Data.Nat.Prime.Int

/-!
# Counting generalized Markov triples with a given maximum

The theorem bounds the number of sorted endpoint pairs with a fixed maximum.
The proof encodes triples by quadratic-congruence roots using generalized Cohn trees,
counts roots through the distinct odd prime factors, and pairs complementary roots.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Theorem 4.20.
-/

namespace MetaMathlibExt

private theorem discriminant_square_not_dvd {k p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : (4 ≤ k ∧ Even k ∧ Squarefree (k / 2 + 1) ∧ Squarefree (k / 2 - 1)) ∨
      (Odd k ∧ Squarefree ((k : ℤ) + 2) ∧ Squarefree ((k : ℤ) - 2))) :
    ¬ (p : ℤ) ^ 2 ∣ (k : ℤ) ^ 2 - 4 := by
  have hp' := Nat.prime_iff_prime_int.mp hp
  have htwo : ¬ (p : ℤ) ∣ 2 := by
    exact_mod_cast mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
  have hfour : ¬ (p : ℤ) ∣ (4 : ℤ) := by
    convert hp'.not_dvd_mul htwo htwo using 1; norm_num
  intro hd
  have hf : (p : ℤ) ^ 2 ∣ ((k : ℤ) - 2) * ((k : ℤ) + 2) := by
    convert hd using 1; ring
  have hf1 : (p : ℤ) ∣ ((k : ℤ) - 2) * ((k : ℤ) + 2) :=
    (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)).trans hf
  have hfactor : (p : ℤ) ^ 2 ∣ (k : ℤ) + 2 ∨ (p : ℤ) ^ 2 ∣ (k : ℤ) - 2 := by
    rcases hp'.dvd_or_dvd hf1 with hminus | hplus
    · right
      have hnot : ¬ (p : ℤ) ∣ (k : ℤ) + 2 := fun h =>
        hfour (by convert dvd_sub h hminus using 1; ring)
      exact hp'.pow_dvd_of_dvd_mul_right 2 hnot hf
    · left
      have hnot : ¬ (p : ℤ) ∣ (k : ℤ) - 2 := fun h =>
        hfour (by convert dvd_sub hplus h using 1; ring)
      exact hp'.pow_dvd_of_dvd_mul_left 2 hnot hf
  rcases hk with ⟨hk4, ⟨s, rfl⟩, hsplus, hsminus⟩ | ⟨_, hsplus, hsminus⟩
  · have hs : 1 ≤ s := by omega
    have hhalf : (s + s) / 2 = s := by omega
    rw [hhalf] at hsplus hsminus
    have hcancel : IsCoprime ((p : ℤ) ^ 2) (2 : ℤ) := by
      have hcop : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr
        (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))
      exact_mod_cast hcop.pow_left (n := 2)
    rcases hfactor with hdplus | hdminus
    · have hdiv : (p : ℤ) ^ 2 ∣ (2 : ℤ) * ((s : ℤ) + 1) := by
        convert hdplus using 1; push_cast; ring
      have hn : p ^ 2 ∣ s + 1 := by
        exact_mod_cast hcancel.dvd_of_dvd_mul_left hdiv
      exact hp.ne_one (Nat.isUnit_iff.mp (hsplus p (by simpa [pow_two] using hn)))
    · have hdiv : (p : ℤ) ^ 2 ∣ (2 : ℤ) * ((s : ℤ) - 1) := by
        convert hdminus using 1; push_cast; ring
      have hn : p ^ 2 ∣ s - 1 := Int.natCast_dvd_natCast.mp
        (by simpa only [Nat.cast_pow, Int.natCast_sub hs, Int.natCast_one] using
          hcancel.dvd_of_dvd_mul_left hdiv)
      exact hp.ne_one (Nat.isUnit_iff.mp (hsminus p (by simpa [pow_two] using hn)))
  · rcases hfactor with h | h
    · exact (Int.squarefree_iff_prime_sq_not_dvd.mp hsplus p hp) h
    · exact (Int.squarefree_iff_prime_sq_not_dvd.mp hsminus p hp) h

private theorem root_discriminant_not_dvd {k p x : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : (4 ≤ k ∧ Even k ∧ Squarefree (k / 2 + 1) ∧ Squarefree (k / 2 - 1)) ∨
      (Odd k ∧ Squarefree ((k : ℤ) + 2) ∧ Squarefree ((k : ℤ) - 2)))
    (hx : p ^ 2 ∣ x ^ 2 + k * x + 1) : ¬ (p : ℤ) ∣ (k : ℤ) ^ 2 - 4 := by
  intro hd
  have hp' := Nat.prime_iff_prime_int.mp hp
  have hroot : (p : ℤ) ^ 2 ∣ (x : ℤ) ^ 2 + k * x + 1 := by exact_mod_cast hx
  have hroot1 : (p : ℤ) ∣ (x : ℤ) ^ 2 + k * x + 1 :=
    (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)).trans hroot
  have hderiv : (p : ℤ) ∣ (2 * (x : ℤ) + k) ^ 2 := by
    convert dvd_add (dvd_mul_of_dvd_right hroot1 (4 : ℤ)) hd using 1; ring
  have hderiv2 := pow_dvd_pow_of_dvd (hp'.dvd_of_dvd_pow hderiv) 2
  apply discriminant_square_not_dvd hp hp2 hk
  convert dvd_sub hderiv2 (dvd_mul_of_dvd_right hroot (4 : ℤ)) using 1; ring

private theorem roots_two_le_one (k : ℕ) : genMarkovCongruenceCount k 2 ≤ 1 := by
  unfold genMarkovCongruenceCount
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have hxlt := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
  have hylt := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
  have hxpos : x ≠ 0 := by
    intro h
    have hr := (Finset.mem_filter.mp hx).2
    simp [h] at hr
  have hypos : y ≠ 0 := by
    intro h
    have hr := (Finset.mem_filter.mp hy).2
    simp [h] at hr
  omega

open Finset in
private theorem congruence_count_le {k b : ℕ} (hb0 : b ≠ 0) (hb4 : ¬ 4 ∣ b)
    (hk : (4 ≤ k ∧ Even k ∧ Squarefree (k / 2 + 1) ∧ Squarefree (k / 2 - 1)) ∨
      (Odd k ∧ Squarefree ((k : ℤ) + 2) ∧ Squarefree ((k : ℤ) - 2))) :
    genMarkovCongruenceCount k b ≤ 2 ^ ((b.primeFactors.filter (· ≠ 2)).card) := by
  classical
  let S := (range b).filter fun x => b ∣ x ^ 2 + k * x + 1
  by_cases hS : S.Nonempty
  swap
  · simp only [not_nonempty_iff_eq_empty] at hS
    change S.card ≤ _
    simp [hS]
  obtain ⟨x0, hx0⟩ := hS
  let R (p : b.primeFactors) :=
    (range (p.val ^ b.factorization p.val)).filter fun x =>
      p.val ^ b.factorization p.val ∣ x ^ 2 + k * x + 1
  have hdiv (p : b.primeFactors) : p.val ^ b.factorization p.val ∣ b :=
    ((Nat.mem_primeFactors.mp p.property).1.pow_dvd_iff_le_factorization hb0).mpr le_rfl
  have hpos (p : b.primeFactors) : 0 < p.val ^ b.factorization p.val :=
    pow_pos (Nat.mem_primeFactors.mp p.property).1.pos _
  let f : S → (p : b.primeFactors) → R p := fun x p =>
    ⟨x.val % (p.val ^ b.factorization p.val), by
      have hmod := Nat.mod_modEq x.val (p.val ^ b.factorization p.val)
      have hr := ((hmod.pow 2).add (hmod.mul_left k)).add_right 1
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (hpos p)),
        Nat.modEq_zero_iff_dvd.mp (hr.trans (Nat.modEq_zero_iff_dvd.mpr
          ((hdiv p).trans (mem_filter.mp x.property).2)))⟩⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have hparts (p : b.primeFactors) :
        (p.val : ℤ) ^ b.factorization p.val ∣ (y.val : ℤ) - x.val := by
      have he := congrArg Subtype.val (congrFun hxy p)
      exact_mod_cast Nat.modEq_iff_dvd.mp he
    have hpair : (↑(univ : Finset b.primeFactors) : Set b.primeFactors).Pairwise
        (Function.onFun IsCoprime (fun p => (p.val : ℤ) ^ b.factorization p.val)) := by
      intro p _ q _ hpq
      have hc := (Nat.pairwise_coprime_pow_primeFactors_factorization (n := b) hpq).isCoprime
      simpa only [Nat.cast_pow] using hc
    have hprod := Finset.prod_dvd_of_coprime hpair (fun p _ => hparts p)
    have hbprod : (b : ℤ) = ∏ p : b.primeFactors, (p.val : ℤ) ^ b.factorization p.val := by
      exact_mod_cast Nat.prod_primeFactors_coe_pow_factorization hb0
    rw [← hbprod] at hprod
    exact (Nat.modEq_iff_dvd.mpr (by exact_mod_cast hprod)).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp x.property).1) (mem_range.mp (mem_filter.mp y.property).1)
  have hcard (p : b.primeFactors) : (R p).card ≤ if p.val = 2 then 1 else 2 := by
    have hp := (Nat.mem_primeFactors.mp p.property).1
    have hepos : 1 ≤ b.factorization p.val :=
      (hp.dvd_iff_one_le_factorization hb0).mp (Nat.mem_primeFactors.mp p.property).2.1
    by_cases hp2 : p.val = 2
    · have he : b.factorization p.val = 1 := by
        by_contra hne
        have hd : 2 ^ 2 ∣ b := by
          rw [← hp2]
          exact (hp.pow_dvd_iff_le_factorization hb0).mpr (by omega)
        exact hb4 (by simpa [pow_two] using hd)
      have he2 : b.factorization 2 = 1 := hp2 ▸ he
      simpa only [R, hp2, he2, pow_one, ite_true, genMarkovCongruenceCount] using roots_two_le_one k
    · simp only [hp2, ite_false]
      by_cases he : b.factorization p.val = 1
      · simpa [R, he, genMarkovCongruenceCount] using genMarkovCongruenceCount_prime_le_two hp k
      · have he2 : 2 ≤ b.factorization p.val := by omega
        have hd2 : p.val ^ 2 ∣ b := (hp.pow_dvd_iff_le_factorization hb0).mpr he2
        have hd := root_discriminant_not_dvd hp hp2 hk
          (hd2.trans (mem_filter.mp hx0).2)
        exact genMarkovCongruenceCount_prime_pow_le_two hp hp2 he2 hd
  calc
    genMarkovCongruenceCount k b = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card ((p : b.primeFactors) → R p) := Fintype.card_le_of_injective f hinj
    _ = ∏ p : b.primeFactors, (R p).card := by simp only [Fintype.card_pi, Fintype.card_coe]
    _ ≤ ∏ p : b.primeFactors, if p.val = 2 then 1 else 2 := prod_le_prod (fun p _ => hcard p)
    _ = 2 ^ ((b.primeFactors.filter (· ≠ 2)).card) := by
      change (∏ p ∈ b.primeFactors.attach, if p.val = 2 then 1 else 2) = _
      rw [prod_attach b.primeFactors (fun p : ℕ => if p = 2 then 1 else 2)]
      simp [prod_ite, prod_const]

private theorem cohn_middle_bounds {k a b c : ℕ} {P Q R : Matrix (Fin 2) (Fin 2) ℤ}
    (h : IsGenCohnTriple k P Q R a b c) (hPlo : -(k : ℤ) ≤ P 0 0)
    (hRhi : ((k : ℤ) + 2) * R 0 0 ≤ R 0 1) :
    0 < Q 0 0 ∧ ((k : ℤ) + 2) * Q 0 0 < Q 0 1 := by
  obtain ⟨hP, hQ, hR, he, hp, hq, hr, ht⟩ := h
  obtain ⟨ha0, hb0, hc0, _⟩ := isGenMarkovTriple_iff.mp ht
  have ha : (0 : ℤ) < a := by exact_mod_cast ha0
  have hb : (0 : ℤ) < b := by exact_mod_cast hb0
  have hc : (0 : ℤ) < c := by exact_mod_cast hc0
  have hk : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have hprod : P * R = Q + genCohnS k := (eq_sub_iff_add_eq.mp he).symm
  have hleft : P.adjugate * (Q + genCohnS k) = R := by
    rw [← hprod, ← mul_assoc, Matrix.adjugate_mul, hP.det_eq_one, one_smul, one_mul]
  have hright : (Q + genCohnS k) * R.adjugate = P := by
    rw [← hprod, mul_assoc, Matrix.mul_adjugate, hR.det_eq_one, one_smul, mul_one]
  have hl := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) hleft
  have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) hright
  simp only [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.add_apply, genCohnS, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, add_zero] at hl hh
  have tp : P 0 0 + P 1 1 = (3 + 3 * (k : ℤ)) * a - k := by
    obtain ⟨n, hn, _, htrace⟩ := hP.2
    rw [← hn, hp, Matrix.trace_fin_two] at htrace
    exact htrace
  have tq : Q 0 0 + Q 1 1 = (3 + 3 * (k : ℤ)) * b - k := by
    obtain ⟨n, hn, _, htrace⟩ := hQ.2
    rw [← hn, hq, Matrix.trace_fin_two] at htrace
    exact htrace
  simp only [hp, hq, hr] at hl hh hRhi ⊢
  have hpositive : 0 < (a : ℤ) * Q 0 0 := by
    calc
      0 < (P 0 0 + k) * b + c :=
        add_pos_of_nonneg_of_pos (mul_nonneg (by omega) hb.le) hc
      _ = (a : ℤ) * Q 0 0 := by linear_combination -hl - (a : ℤ) * tq + (b : ℤ) * tp
  refine ⟨(mul_pos_iff_of_pos_left ha).mp hpositive, ?_⟩
  have hbc := mul_le_mul_of_nonneg_left hRhi hb.le
  have hscaled := congrArg (fun z : ℤ => ((k : ℤ) + 2) * z) hh
  have hka : 0 < ((k : ℤ) + 2) * a := mul_pos (by omega) ha
  have hkc : 0 ≤ ((k : ℤ) + 2) * k * c := mul_nonneg (mul_nonneg (by omega) hk) hc.le
  have hlt : (((k : ℤ) + 2) * Q 0 0) * c < (b : ℤ) * c := by
    nlinarith
  exact (mul_lt_mul_iff_left₀ hc).mp hlt

private theorem left_cohn_bounds (k : ℕ) (w : List Bool) :
    let T := genCohnTree k (-(k : ℤ)) (false :: w);
    0 < T.2.1 0 0 ∧ ((k : ℤ) + 2) * T.2.1 0 0 < T.2.1 0 1 := by
  have hinvariant (w : List Bool) :
      let T := genCohnTree k (-(k : ℤ)) (false :: w);
      -(k : ℤ) ≤ T.1 0 0 ∧ ((k : ℤ) + 2) * T.2.2 0 0 ≤ T.2.2 0 1 := by
    induction w using List.reverseRecOn with
    | nil =>
      norm_num [genCohnTree_foldl, genCohnStep_false, wideGenCohnTree_nil,
        genCohnP1, genCohnQ1, genCohnS]
      ring_nf
      omega
    | append_singleton w d ih =>
      have ht := genCohnTree_isGenCohnTriple k (-(k : ℤ)) (false :: w)
      have hmid := cohn_middle_bounds ht ih.1 ih.2
      have hstep : genCohnTree k (-(k : ℤ)) (false :: (w ++ [d])) =
          genCohnStep k d (genCohnTree k (-(k : ℤ)) (false :: w)) := by
        simpa only [genCohnTree_eq_wideGenCohnTree, List.cons_append] using
          wideGenCohnTree_append_singleton k (-(k : ℤ)) (false :: false :: w) d
      dsimp only at ih hmid ⊢
      rw [hstep]
      generalize genCohnTree k (-(k : ℤ)) (false :: w) = T at ih hmid ⊢
      obtain ⟨P, Q, R⟩ := T
      dsimp only at ih hmid
      cases d
      · simp only [genCohnStep_false]
        exact ⟨ih.1, hmid.2.le⟩
      · simp only [genCohnStep_true]
        exact ⟨by have hk := Int.natCast_nonneg k; omega, ih.2⟩
  have ht := genCohnTree_isGenCohnTriple k (-(k : ℤ)) (false :: w)
  exact cohn_middle_bounds ht (hinvariant w).1 (hinvariant w).2

private theorem reflect_markov_tree (k : ℕ) (w : List Bool) :
    genMarkovTree k (w.map Bool.not) =
      ((genMarkovTree k w).2.2, (genMarkovTree k w).2.1, (genMarkovTree k w).1) := by
  induction w using List.reverseRecOn with
  | nil => simp [genMarkovTree_nil]
  | append_singleton w d ih =>
    simp only [List.map_append, List.map_cons, List.map_nil, genMarkovTree_append_singleton, ih]
    generalize genMarkovTree k w = T
    obtain ⟨a, b, c⟩ := T
    cases d <;> simp [genMarkovVieta, Nat.mul_comm, Nat.mul_left_comm,
      Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

private theorem left_cohn_root (k : ℕ) (w : List Bool) :
    let T := genCohnTree k (-(k : ℤ)) (false :: w)
    let u := (T.2.1 0 0).toNat
    0 < u ∧ 2 * u + k < (genMarkovTree k (false :: w)).2.1 ∧
      (genMarkovTree k (false :: w)).2.1 ∣ u ^ 2 + k * u + 1 := by
  have ht := genCohnTree_isGenCohnTriple k (-(k : ℤ)) (false :: w)
  have hbds := left_cohn_bounds k w
  generalize genCohnTree k (-(k : ℤ)) (false :: w) = T at ht hbds ⊢
  generalize genMarkovTree k (false :: w) = U at ht ⊢
  obtain ⟨P, Q, R⟩ := T
  obtain ⟨a, b, c⟩ := U
  dsimp only at ht hbds ⊢
  have hq := ht.2.2.2.2.2.1
  have hQ := ht.2.1
  have hu : ((Q 0 0).toNat : ℤ) = Q 0 0 := Int.toNat_of_nonneg hbds.1.le
  have hupos : 0 < (Q 0 0).toNat := by omega
  refine ⟨hupos, ?_, ?_⟩
  · have hbound := hbds.2
    rw [hq, ← hu] at hbound
    have hk : (0 : ℤ) ≤ k := Int.natCast_nonneg k
    have humul : (k : ℤ) ≤ k * ((Q 0 0).toNat : ℤ) := by
      nlinarith [Int.natCast_nonneg ((Q 0 0).toNat - 1)]
    have hi : 2 * ((Q 0 0).toNat : ℤ) + k < b := by nlinarith
    exact_mod_cast hi
  · obtain ⟨n, hn, _, htrace⟩ := hQ.2
    rw [← hn, hq, Matrix.trace_fin_two] at htrace
    have hdet := hQ.det_eq_one
    rw [Matrix.det_fin_two, hq] at hdet
    have hd : (b : ℤ) ∣ Q 0 0 ^ 2 + k * Q 0 0 + 1 := by
      refine ⟨(3 + 3 * (k : ℤ)) * Q 0 0 - Q 1 0, ?_⟩
      linear_combination -hdet + Q 0 0 * htrace
    rw [← hu] at hd
    exact_mod_cast hd

private theorem left_paths_eq_of_entries {k b : ℕ} (hb : 0 < b) (w w' : List Bool)
    (h01 : (genCohnTree k (-(k : ℤ)) (false :: w)).2.1 0 1 = b)
    (h01' : (genCohnTree k (-(k : ℤ)) (false :: w')).2.1 0 1 = b)
    (h00 : (genCohnTree k (-(k : ℤ)) (false :: w)).2.1 0 0 =
      (genCohnTree k (-(k : ℤ)) (false :: w')).2.1 0 0) : w = w' := by
  have hQ := (genCohnTree_isGenCohnTriple k (-(k : ℤ)) (false :: w)).2.1
  have hQ' := (genCohnTree_isGenCohnTriple k (-(k : ℤ)) (false :: w')).2.1
  suffices hm : (genCohnTree k (-(k : ℤ)) (false :: w)).2.1 =
      (genCohnTree k (-(k : ℤ)) (false :: w')).2.1 by
    exact (List.cons.inj (genCohnTree_snd_injective k (-(k : ℤ)) hm)).2
  generalize (genCohnTree k (-(k : ℤ)) (false :: w)).2.1 = Q at hQ h01 h00 ⊢
  generalize (genCohnTree k (-(k : ℤ)) (false :: w')).2.1 = Q' at hQ' h01' h00 ⊢
  have ht : Q.trace = Q'.trace := by
    obtain ⟨n, hn, _, htrace⟩ := hQ.2
    obtain ⟨n', hn', _, htrace'⟩ := hQ'.2
    have he : n = n' := by exact_mod_cast hn.symm.trans (h01.trans (h01'.symm.trans hn'))
    rw [htrace, htrace', he]
  have h11 : Q 1 1 = Q' 1 1 := by
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two, h00] at ht
    omega
  have h10 : Q 1 0 = Q' 1 0 := by
    have hd := hQ.det_eq_one.trans hQ'.det_eq_one.symm
    rw [Matrix.det_fin_two, Matrix.det_fin_two, h00, h11, h01, h01'] at hd
    apply (Int.mul_eq_mul_left_iff (c := (b : ℤ)) (by exact_mod_cast hb.ne')).mp
    omega
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01.trans h01'.symm
  · exact h10
  · exact h11

private def smallRoots (k b : ℕ) : Finset ℕ :=
  (Finset.range b).filter fun x => 0 < x ∧ 2 * x + k < b ∧ b ∣ x ^ 2 + k * x + 1

open Finset in
private theorem smallRoots_card_le {k b : ℕ} (hb0 : b ≠ 0) (hb4 : ¬ 4 ∣ b)
    (hk : (4 ≤ k ∧ Even k ∧ Squarefree (k / 2 + 1) ∧ Squarefree (k / 2 - 1)) ∨
      (Odd k ∧ Squarefree ((k : ℤ) + 2) ∧ Squarefree ((k : ℤ) - 2)))
    (hn : 1 ≤ (b.primeFactors.filter (· ≠ 2)).card) :
    (smallRoots k b).card ≤ 2 ^ ((b.primeFactors.filter (· ≠ 2)).card - 1) := by
  classical
  let H := smallRoots k b
  let S := (range b).filter fun x => b ∣ x ^ 2 + k * x + 1
  let f (x : ℕ) := b - k - x
  have hsmall {x : ℕ} (hx : x ∈ H) : 0 < x ∧ 2 * x + k < b ∧ b ∣ x ^ 2 + k * x + 1 :=
    (mem_filter.mp hx).2
  have hsub : H ⊆ S := fun x hx => mem_filter.mpr
    ⟨(mem_filter.mp hx).1, (hsmall hx).2.2⟩
  have hfsub : H.image f ⊆ S := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨hx0, hxb, hxroot⟩ := hsmall hx
    have hfcast : ((f x : ℕ) : ℤ) = (b : ℤ) - k - x := by dsimp [f]; omega
    have hr : (b : ℤ) ∣ ((f x : ℕ) : ℤ) ^ 2 + k * f x + 1 := by
      obtain ⟨z, hz⟩ : (b : ℤ) ∣ (x : ℤ) ^ 2 + k * x + 1 := by exact_mod_cast hxroot
      refine ⟨z + b - k - 2 * x, ?_⟩
      rw [hfcast]
      linear_combination hz
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp [f]; omega), by exact_mod_cast hr⟩
  have hdisjoint : Disjoint H (H.image f) := by
    apply disjoint_left.mpr
    intro y hy hyf
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hyf
    have hxsmall := hsmall hx
    have hysmall := hsmall hy
    dsimp only [f] at hysmall
    omega
  have hinj : Set.InjOn f H := by
    intro x hx y hy hxy
    have hxs := hsmall hx
    have hys := hsmall hy
    dsimp only [f] at hxy
    omega
  have ht : 2 * H.card ≤ genMarkovCongruenceCount k b := by
    calc
      2 * H.card = H.card + (H.image f).card := by rw [card_image_of_injOn hinj]; omega
      _ = (H ∪ H.image f).card := (card_union_of_disjoint hdisjoint).symm
      _ ≤ S.card := card_le_card (union_subset hsub hfsub)
      _ = genMarkovCongruenceCount k b := rfl
  have hcount := congruence_count_le hb0 hb4 hk
  have hp : 2 ^ (b.primeFactors.filter (· ≠ 2)).card =
      2 * 2 ^ ((b.primeFactors.filter (· ≠ 2)).card - 1) := by
    conv_lhs => rw [show (b.primeFactors.filter (· ≠ 2)).card =
      ((b.primeFactors.filter (· ≠ 2)).card - 1) + 1 by omega]
    rw [pow_succ, Nat.mul_comm]
  rw [hp] at hcount
  change H.card ≤ _
  omega

private theorem triple_path {k a b c : ℕ} (hb : 1 < b) (ht : IsGenMarkovTriple k a b c)
    (hab : a ≤ b) (hcb : c ≤ b) :
    (a = 1 ∧ b = k + 2 ∧ c = 1) ∨ ∃ w : List Bool,
      genMarkovTree k (false :: w) = (a, b, c) ∨ genMarkovTree k (false :: w) = (c, b, a) := by
  have hab' : a < b := lt_of_le_of_ne hab (by
    intro he
    have hcop := ht.pairwise_coprime.1
    rw [he, Nat.coprime_self] at hcop
    omega)
  have hcb' : c < b := lt_of_le_of_ne hcb (by
    intro he
    have hcop := ht.pairwise_coprime.2.1
    rw [he, Nat.coprime_self] at hcop
    omega)
  obtain ⟨w, hw, _⟩ := (genMarkovTree_isGenMarkovTriple_and_once k).2 a b c ht hab' hcb'
  cases w with
  | nil =>
    left
    rw [genMarkovTree_nil] at hw
    simpa only [Prod.mk.injEq, and_true] using hw.symm
  | cons d w =>
    right
    cases d
    · exact ⟨w, Or.inl hw⟩
    · refine ⟨w.map Bool.not, Or.inr ?_⟩
      have hr := reflect_markov_tree k (true :: w)
      rw [hw] at hr
      simpa only [List.map_cons, Bool.not_true] using hr

private def Encodes (k b : ℕ) (q : ℕ × ℕ) (w : List Bool) : Prop :=
  genMarkovTree k (false :: w) = (q.1, b, q.2) ∨
    genMarkovTree k (false :: w) = (q.2, b, q.1)

private theorem encoding_middle {k b : ℕ} {q : ℕ × ℕ} {w : List Bool}
    (h : Encodes k b q w) : (genMarkovTree k (false :: w)).2.1 = b := by
  rcases h with h | h <;> rw [h]

private theorem sorted_pair_eq {k b : ℕ} {q q' : ℕ × ℕ} {w : List Bool}
    (h : Encodes k b q w) (h' : Encodes k b q' w) (hq : q.1 ≤ q.2) (hq' : q'.1 ≤ q'.2) :
    q = q' := by
  rcases h with h | h <;> rcases h' with h' | h'
  all_goals
    have he := h.symm.trans h'
    simp only [Prod.mk.injEq] at he
    apply Prod.ext <;> omega

open Finset Classical in
private theorem triples_card_le {k b : ℕ} (hb : 1 < b) :
    ((range (b + 1) ×ˢ range (b + 1)).filter fun q =>
        q.1 ≤ q.2 ∧ IsGenMarkovTriple k q.1 b q.2).card ≤
      if b = k + 2 then 1 else (smallRoots k b).card := by
  classical
  let S := ((range (b + 1) ×ˢ range (b + 1)).filter fun q =>
    q.1 ≤ q.2 ∧ IsGenMarkovTriple k q.1 b q.2)
  have hpath (q : S) : (q.val.1 = 1 ∧ b = k + 2 ∧ q.val.2 = 1) ∨
      ∃ w : List Bool, Encodes k b q.val w := by
    have hq := mem_filter.mp q.property
    have hrange := mem_product.mp hq.1
    exact triple_path hb hq.2.2 (by have := mem_range.mp hrange.1; omega)
      (by have := mem_range.mp hrange.2; omega)
  by_cases hbroot : b = k + 2
  · rw [ite_eq_left hbroot]
    apply card_le_one.mpr
    intro q hq q' hq'
    have hone (r : S) : r.val = (1, 1) := by
      rcases hpath r with hroot | ⟨w, hw⟩
      · exact Prod.ext hroot.1 hroot.2.2
      · have hr := left_cohn_root k w
        have hm := encoding_middle hw
        dsimp only at hr
        rw [hm, hbroot] at hr
        omega
    exact (hone ⟨q, hq⟩).trans (hone ⟨q', hq'⟩).symm
  · rw [ite_eq_right hbroot]
    have hex (q : S) : ∃ w : List Bool, Encodes k b q.val w := by
      rcases hpath q with hroot | h
      · exact (hbroot hroot.2.1).elim
      · exact h
    choose w hw using hex
    have hroot (q : S) :
        ((genCohnTree k (-(k : ℤ)) (false :: w q)).2.1 0 0).toNat ∈ smallRoots k b := by
      have hr := left_cohn_root k (w q)
      dsimp only at hr
      rw [encoding_middle (hw q)] at hr
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), hr⟩
    let f : S → smallRoots k b := fun q => ⟨_, hroot q⟩
    have hinj : Function.Injective f := by
      intro q q' he
      have hu := congrArg Subtype.val he
      change ((genCohnTree k (-(k : ℤ)) (false :: w q)).2.1 0 0).toNat =
        ((genCohnTree k (-(k : ℤ)) (false :: w q')).2.1 0 0).toNat at hu
      have h01 (r : S) : (genCohnTree k (-(k : ℤ)) (false :: w r)).2.1 0 1 = b := by
        have ht := (genCohnTree_isGenCohnTriple k (-(k : ℤ)) (false :: w r)).upper_right_entries
        exact ht.2.1.trans (by exact_mod_cast encoding_middle (hw r))
      have h00 : (genCohnTree k (-(k : ℤ)) (false :: w q)).2.1 0 0 =
          (genCohnTree k (-(k : ℤ)) (false :: w q')).2.1 0 0 := by
        have hpos := (left_cohn_bounds k (w q)).1.le
        have hpos' := (left_cohn_bounds k (w q')).1.le
        rw [← Int.toNat_of_nonneg hpos, ← Int.toNat_of_nonneg hpos']
        exact_mod_cast hu
      have hww := left_paths_eq_of_entries (by omega : 0 < b) (w q) (w q') (h01 q) (h01 q') h00
      apply Subtype.ext
      apply sorted_pair_eq (hw q)
      · simpa only [hww] using hw q'
      · exact (mem_filter.mp q.property).2.1
      · exact (mem_filter.mp q'.property).2.1
    change S.card ≤ _
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj

open Finset

open Classical in
/-- **Bound on the number of generalized Markov triples with a given maximum.** Let $k$ be a
natural number such that either $k \ge 4$ is even and $k/2 + 1$ and $k/2 - 1$ are squarefree,
or $k$ is odd and the integers $k + 2$ and $k - 2$ are squarefree. Let $b$ be a $k$-generalized
Markov number that is not divisible by $4$, and suppose that the number $n$ of odd primes
dividing $b$ is at least $1$; equivalently, $b = p_1^{a_1} \cdots p_n^{a_n}$ or
$b = 2 p_1^{a_1} \cdots p_n^{a_n}$ for distinct odd primes $p_1, \dots, p_n$ with $n \ge 1$.
Then there are at most $2^{n-1}$ pairs of natural numbers $(a, c)$ with $a \le c \le b$ such
that $(a, b, c)$ is a $k$-generalized Markov triple; that is, $b$ is the maximum of at most
$2^{n-1}$ such triples up to order.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Theorem 4.20. -/
public theorem card_maxGenMarkovTriples_le {k b : ℕ}
    (hk : (4 ≤ k ∧ Even k ∧ Squarefree (k / 2 + 1) ∧ Squarefree (k / 2 - 1)) ∨
      (Odd k ∧ Squarefree ((k : ℤ) + 2) ∧ Squarefree ((k : ℤ) - 2)))
    (hb : IsGenMarkovNumber k b) (hb4 : ¬ 4 ∣ b)
    (hn : 1 ≤ (b.primeFactors.filter (· ≠ 2)).card) :
    ((range (b + 1) ×ˢ range (b + 1)).filter fun q =>
        q.1 ≤ q.2 ∧ IsGenMarkovTriple k q.1 b q.2).card ≤
      2 ^ ((b.primeFactors.filter (· ≠ 2)).card - 1)
    := by
  have hb0 : 0 < b := by
    obtain ⟨a, c, ht⟩ := hb
    exact ht.2.1
  have hb1 : b ≠ 1 := by
    intro he
    simp [he] at hn
  have hbound := triples_card_le (k := k) (by omega : 1 < b)
  by_cases he : b = k + 2
  · rw [ite_eq_left he] at hbound
    exact hbound.trans (by
      have hp := pow_pos (by decide : (0 : ℕ) < 2)
        ((b.primeFactors.filter (· ≠ 2)).card - 1)
      omega)
  · rw [ite_eq_right he] at hbound
    exact hbound.trans (smallRoots_card_le hb0.ne' hb4 hk hn)

end MetaMathlibExt
