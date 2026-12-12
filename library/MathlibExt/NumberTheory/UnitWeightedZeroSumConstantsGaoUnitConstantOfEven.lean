/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import MathlibExt.NumberTheory.EvenIntersectionSubset
import MathlibExt.NumberTheory.UnitWeightedZeroSumPrimePowerParity
import Mathlib.Algebra.BigOperators.Fin


/-!
# Unit-weighted Erdős–Ginzburg–Ziv constant for even moduli

For positive even `n`, `gao_unit_constant_of_even` proves that the least positive length
forcing a unit-weighted zero-sum subsequence of exactly `n` terms in `ZMod n` is `n + Ω n`.
The upper bound selects a subset with even intersections and combines prime-power weights.
The lower bound pads a unit-weighted zero-sum-free sequence with `n - 1` zeros.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38 (arXiv:2203.02665).
-/

open scoped ArithmeticFunction.Omega

namespace MetaMathlibExt

@[expose] public section

private theorem cast_parity {m n k : ℕ} (hn : 0 < n) (hd : m ∣ n)
    (x : Fin k → ZMod n) {d : ℕ} (hm : d ∣ m) :
    (Finset.univ.filter fun i => ¬ d ∣
      (ZMod.castHom hd (ZMod m) (x i)).val) =
      (Finset.univ.filter fun i => ¬ d ∣ (x i).val) := by
  have : NeZero n := ⟨hn.ne'⟩
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.castHom_apply,
    ZMod.cast_eq_val, ZMod.val_natCast, Nat.dvd_mod_iff hm]

private theorem weights_of_parity (n : ℕ) : ∀ {k : ℕ}, 0 < n →
    ∀ x : Fin k → ZMod n,
    (∀ p r : ℕ, p.Prime → p ^ r ∣ n →
      Even (Finset.univ.filter fun i => ¬ p ^ r ∣ (x i).val).card) →
    ∃ a : Fin k → ZMod n, (∀ i, IsUnit (a i)) ∧ ∑ i, a i * x i = 0 := by
  classical
  induction n using Nat.recOnPrimeCoprime with
  | zero => intro k hn; omega
  | prime_pow p r hp =>
    intro k hn x h
    exact unitWeightedZeroSum_of_even_nonDivisible hp x
      (fun i hi => h p i hp (pow_dvd_pow p (Finset.mem_Icc.mp hi).2))
  | coprime m n hm hn hmn ihm ihn =>
    intro k hpos x h
    let f := ZMod.castHom (dvd_mul_right m n) (ZMod m)
    let g := ZMod.castHom (dvd_mul_left n m) (ZMod n)
    obtain ⟨a, ha, hza⟩ := ihm (by omega) (fun i => f (x i)) (by
      intro p r hp hd
      rw [cast_parity hpos _ x hd]
      exact h p r hp (hd.trans (dvd_mul_right m n)))
    obtain ⟨b, hb, hzb⟩ := ihn (by omega) (fun i => g (x i)) (by
      intro p r hp hd
      rw [cast_parity hpos _ x hd]
      exact h p r hp (hd.trans (dvd_mul_left n m)))
    let e := ZMod.chineseRemainder hmn
    have hf : (RingHom.fst (ZMod m) (ZMod n)).comp e.toRingHom = f :=
      RingHom.ext_zmod _ _
    have hg : (RingHom.snd (ZMod m) (ZMod n)).comp e.toRingHom = g :=
      RingHom.ext_zmod _ _
    have he (z : ZMod (m * n)) : e z = (f z, g z) :=
      Prod.ext (RingHom.congr_fun hf z) (RingHom.congr_fun hg z)
    let c (i : Fin k) := e.symm (a i, b i)
    refine ⟨c, fun i => ?_, e.injective ?_⟩
    · exact (Prod.isUnit_iff.mpr ⟨ha i, hb i⟩).map e.symm
    · rw [map_sum, map_zero]
      simp only [map_mul, c, e.apply_symm_apply]
      simp only [he]
      apply Prod.ext
      · simpa only [Prod.fst_sum, Prod.fst_mul, Prod.fst_zero, Prod.fst] using hza
      · simpa only [Prod.snd_sum, Prod.snd_mul, Prod.snd_zero, Prod.snd] using hzb

private theorem upper_bound {n : ℕ} (hn : 0 < n) (he : Even n)
    (x : Fin (n + ArithmeticFunction.cardFactors n) → ZMod n) :
    ∃ I : Finset (Fin (n + ArithmeticFunction.cardFactors n)), I.card = n ∧
      ∃ a : Fin (n + ArithmeticFunction.cardFactors n) → ZMod n,
        (∀ i ∈ I, IsUnit (a i)) ∧ ∑ i ∈ I, a i * x i = 0 := by
  classical
  let T := Σ p : n.primeFactors, Fin (n.factorization p)
  have hT : Fintype.card T = ArithmeticFunction.cardFactors n := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization]
    change ∑ p : n.primeFactors, n.factorization p =
      ∑ p ∈ n.factorization.support, n.factorization p
    rw [Nat.support_factorization]
    exact (Finset.sum_subtype n.primeFactors (fun _ => Iff.rfl) (fun p => n.factorization p)).symm
  let e : Fin (ArithmeticFunction.cardFactors n) ≃ T :=
    Fintype.equivOfCardEq (by simpa using hT.symm)
  have hbound : 2 ^ ArithmeticFunction.cardFactors n ≤ n := by
    have h := List.pow_length_le_prod n.primeFactorsList 2
      (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)
    simpa only [ArithmeticFunction.cardFactors_apply, Nat.prod_primeFactorsList hn.ne'] using h
  let xx (j : ℕ) : ZMod n := if hj : j < n + ArithmeticFunction.cardFactors n then x ⟨j, hj⟩ else 0
  let X (t : T) := (Finset.Icc 1 (n + ArithmeticFunction.cardFactors n)).filter
    (fun j => ¬ (t.1 : ℕ) ^ (t.2.val + 1) ∣ (xx (j - 1)).val)
  obtain ⟨Y, hY, hYn, hYe⟩ := exists_card_even_inter he hbound (fun i => X (e i))
  let ey : Fin n ≃ Y := Fintype.equivOfCardEq (by simp [hYn])
  let f : Fin n ↪ Fin (n + ArithmeticFunction.cardFactors n) :=
    { toFun := fun i => ⟨(ey i).val - 1, by
        have := Finset.mem_Icc.mp (hY (ey i).property)
        omega⟩
      inj' := by
        intro i j hij
        apply ey.injective
        apply Subtype.ext
        have hi := Finset.mem_Icc.mp (hY (ey i).property)
        have hj := Finset.mem_Icc.mp (hY (ey j).property)
        have := congrArg Fin.val hij
        dsimp at this
        omega }
  have hxf (i : Fin n) : xx ((ey i).val - 1) = x (f i) := by
    change (if hj : (ey i).val - 1 < n + ArithmeticFunction.cardFactors n then
      x ⟨(ey i).val - 1, hj⟩ else 0) = x (f i)
    have hi : (ey i).val - 1 < n + ArithmeticFunction.cardFactors n := (f i).isLt
    rw [dite_eq_left hi]
    rfl
  have hpar (t : T) : Even (Finset.univ.filter fun i : Fin n =>
      ¬ (t.1 : ℕ) ^ (t.2.val + 1) ∣ (x (f i)).val).card := by
    have hcard : (Finset.univ.filter fun i : Fin n =>
        ¬ (t.1 : ℕ) ^ (t.2.val + 1) ∣ (x (f i)).val).card = (Y ∩ X t).card := by
      apply Finset.card_bij (fun i _ => (ey i).val)
      · intro i hi
        have hi' := (Finset.mem_filter.mp hi).2
        simp only [Finset.mem_inter, X, Finset.mem_filter]
        exact ⟨(ey i).property, hY (ey i).property, by simpa [hxf] using hi'⟩
      · intro i hi j hj hij
        exact ey.injective (Subtype.ext hij)
      · intro j hj
        obtain ⟨hjY, hjX⟩ := Finset.mem_inter.mp hj
        refine ⟨ey.symm ⟨j, hjY⟩, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h := (Finset.mem_filter.mp hjX).2
        simpa [← hxf] using h
    rw [hcard]
    simpa using hYe (e.symm t)
  obtain ⟨a, ha, hz⟩ := weights_of_parity n hn (fun i => x (f i)) (by
    intro p r hp hd
    by_cases hr : r = 0
    · simp [hr]
    · have hpY : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
        ⟨hp, (dvd_pow_self p hr).trans hd, hn.ne'⟩
      have hrf := (hp.pow_dvd_iff_le_factorization hn.ne').mp hd
      let t : T := ⟨⟨p, hpY⟩, ⟨r - 1, by change r - 1 < n.factorization p; omega⟩⟩
      simpa [t, Nat.sub_add_cancel (by omega : 1 ≤ r)] using hpar t)
  refine ⟨Finset.univ.map f, by simp, Function.extend f a (fun _ => 1), ?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    simpa [f.injective.extend_apply] using ha i
  · simpa [Finset.sum_map, f.injective.extend_apply] using hz

private theorem cast_zero_of_mul_zero {p m : ℕ} (hp : 0 < p) (hm : 0 < m)
    (w : ZMod (p * m)) (hw : (p : ZMod (p * m)) * w = 0) :
    ZMod.castHom (dvd_mul_left m p) (ZMod m) w = 0 := by
  have : NeZero (p * m) := ⟨(Nat.mul_pos hp hm).ne'⟩
  have hdiv : p * m ∣ p * w.val := (ZMod.natCast_eq_zero_iff _ _).mp (by
    simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using hw)
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  exact (Nat.mul_dvd_mul_iff_left hp).mp hdiv

private theorem exists_free (n : ℕ) (hn : 0 < n) :
    ∃ x : Fin (ArithmeticFunction.cardFactors n) → ZMod n,
      ∀ I : Finset (Fin (ArithmeticFunction.cardFactors n)), I.Nonempty →
      ∀ a : Fin (ArithmeticFunction.cardFactors n) → ZMod n,
        (∀ i ∈ I, IsUnit (a i)) → ∑ i ∈ I, a i * x i ≠ 0 := by
  classical
  induction n using induction_on_primes with
  | zero => omega
  | one =>
    rw [ArithmeticFunction.cardFactors_one]
    refine ⟨fun i => Fin.elim0 i, ?_⟩
    intro I hI
    obtain ⟨i, hi⟩ := hI
    exact Fin.elim0 i
  | prime_mul p m hp ih =>
    have hm : 0 < m := Nat.pos_of_mul_pos_left hn
    obtain ⟨x, hx⟩ := ih hm
    rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hm.ne',
      ArithmeticFunction.cardFactors_apply_prime hp, Nat.add_comm 1]
    let y : Fin (ArithmeticFunction.cardFactors m + 1) → ZMod (p * m) :=
      Fin.cons 1 (fun i => (p : ZMod (p * m)) * (x i).val)
    refine ⟨y, ?_⟩
    intro I hI a ha hz
    let g := ZMod.castHom (dvd_mul_right p m) (ZMod p)
    let : Fact p.Prime := ⟨hp⟩
    have hred (i : Fin (ArithmeticFunction.cardFactors m + 1)) (hi : i ≠ 0) : g (y i) = 0 := by
      cases i using Fin.cases with
      | zero => exact False.elim (hi rfl)
      | succ i => simp [y, g, map_mul, map_natCast]
    have h0 : (0 : Fin (ArithmeticFunction.cardFactors m + 1)) ∉ I := by
      intro hI0
      have hsingle : ∑ i ∈ I, g (a i * y i) = g (a 0) := by
        rw [Finset.sum_eq_single_of_mem 0 hI0]
        · simp [y]
        · intro i hi hne
          rw [map_mul, hred i hne, mul_zero]
      have hzero : g (a 0) = 0 := by
        rw [← hsingle, ← map_sum, hz, map_zero]
      exact ((ha 0 hI0).map g).ne_zero hzero
    let J := I.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective _ h)
    have hJ : J.Nonempty := by
      obtain ⟨i, hi⟩ := hI
      cases i using Fin.cases with
      | zero => exact False.elim (h0 hi)
      | succ i => exact ⟨i, Finset.mem_preimage.mpr hi⟩
    have hsum : ∑ i ∈ J, a i.succ * y i.succ = 0 := by
      refine (Finset.sum_preimage Fin.succ I (fun _ _ _ _ h => Fin.succ_injective _ h)
        (fun i => a i * y i) ?_).trans hz
      intro i hi hnot
      cases i using Fin.cases with
      | zero => exact False.elim (h0 hi)
      | succ i => exact False.elim (hnot ⟨i, rfl⟩)
    let f := ZMod.castHom (dvd_mul_left m p) (ZMod m)
    apply hx J hJ (fun i => f (a i.succ)) (fun i hi => (ha _ (Finset.mem_preimage.mp hi)).map f)
    have hmul : (p : ZMod (p * m)) * ∑ i ∈ J, a i.succ * (x i).val = 0 := by
      rw [Finset.mul_sum]
      simpa [y, mul_left_comm] using hsum
    have : NeZero m := ⟨hm.ne'⟩
    have hcast := cast_zero_of_mul_zero hp.pos hm _ hmul
    simpa only [f, map_sum, map_mul, map_natCast, ZMod.natCast_zmod_val] using hcast

private theorem lower_bound {n k : ℕ} (hn : 0 < n)
    (h : 0 < k ∧ ∀ x : Fin k → ZMod n,
      ∃ I : Finset (Fin k), I.card = n ∧ ∃ a : Fin k → ZMod n,
        (∀ i ∈ I, IsUnit (a i)) ∧ ∑ i ∈ I, a i * x i = 0) :
    n + ArithmeticFunction.cardFactors n ≤ k := by
  classical
  obtain ⟨x, hx⟩ := exists_free n hn
  let z : Fin (ArithmeticFunction.cardFactors n) ⊕ Fin (n - 1) → ZMod n :=
    Sum.elim x (fun _ => 0)
  have hz (I : Finset (Fin (ArithmeticFunction.cardFactors n) ⊕ Fin (n - 1)))
      (hI : I.card = n) (a : Fin (ArithmeticFunction.cardFactors n) ⊕ Fin (n - 1) → ZMod n)
      (ha : ∀ i ∈ I, IsUnit (a i)) : ∑ i ∈ I, a i * z i ≠ 0 := by
    have hleft : I.toLeft.Nonempty := by
      by_contra hempty
      have he := Finset.not_nonempty_iff_eq_empty.mp hempty
      have hc := Finset.card_toLeft_add_card_toRight (u := I)
      have hb := Finset.card_le_card (Finset.subset_univ I.toRight)
      simp only [he, Finset.card_empty, zero_add, hI] at hc
      simp only [Finset.card_univ, Fintype.card_fin] at hb
      omega
    intro hzero
    apply hx I.toLeft hleft (fun i => a (Sum.inl i))
      (fun i hi => ha _ (Finset.mem_toLeft.mp hi))
    simpa [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight, z] using hzero
  by_contra hlt
  have hk : k ≤ ArithmeticFunction.cardFactors n + (n - 1) := by omega
  let e : Fin k ↪ Fin (ArithmeticFunction.cardFactors n) ⊕ Fin (n - 1) :=
    (Fin.castLEEmb hk).trans finSumFinEquiv.symm.toEmbedding
  obtain ⟨I, hI, a, ha, hsum⟩ := h.2 (fun i => z (e i))
  apply hz (I.map e) (by simpa using hI) (Function.extend e a (fun _ => 1))
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    simpa [e.injective.extend_apply] using ha i hi
  · simpa [Finset.sum_map, e.injective.extend_apply] using hsum

set_option quotPrecheck false in
local notation "HasUnitWeightedZeroSumOfCard" n:max L:max x:max =>
  ∃ I : Finset _, I.card = L ∧
    ∃ a : _ → ZMod n, (∀ i ∈ I, IsUnit (a i)) ∧ ∑ i ∈ I, a i * x i = 0

/-- **Unit-weighted Erdős–Ginzburg–Ziv constant of $\mathbb{Z}_n$ for even $n$.** Let $n$ be a
positive even integer, let $U(n)$ be the set of units of $\mathbb{Z}_n = \mathbb{Z}/n\mathbb{Z}$,
and let $\Omega(n)$ be the number of prime factors of $n$ counted with multiplicity. Then
$E_{U(n)}(n) = n + \Omega(n)$, where $E_{U(n)}(n)$ is the least positive integer $k$ such that
for every sequence $(x_1, \dots, x_k)$ in $\mathbb{Z}_n$ there are a set $I$ of exactly $n$
indices and units $a_i \in U(n)$ for $i \in I$ with $\sum_{i \in I} a_i x_i = 0$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38, Theorem 6.3 (`integers-2024-A38-thm-6-3`). -/
public theorem gao_unit_constant_of_even {n : ℕ} (hn : 0 < n) (he : Even n) :
    IsLeast {k : ℕ | 0 < k ∧ ∀ x : Fin k → ZMod n, HasUnitWeightedZeroSumOfCard n n x}
      (n + Ω n) := by
  refine ⟨⟨Nat.add_pos_left hn _, upper_bound hn he⟩, ?_⟩
  intro k hk
  exact lower_bound hn hk

end

end MetaMathlibExt
