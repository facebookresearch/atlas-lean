/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.IrregularRecurrenceCharacteristicRoots

public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.Recurrences.SubsequenceSecondOrderRecurrence
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import MathlibExt.NumberTheory.Recurrences.IrregularRecurrenceDivisibility
public import MathlibExt.NumberTheory.Recurrences.IrregularRecurrenceInitialZero
public import MathlibExt.NumberTheory.Recurrences.RegularRecurrencePeriods
public import MathlibExt.NumberTheory.Recurrences.UniformDistributionMod
public import MathlibExt.NumberTheory.VelezUniformDistributionUniformlyDistributedModTwoPowIff
public import MathlibExt.NumberTheory.VelezUniformDistributionUniformlyDistributedModPrimeIff

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Periodic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Uniform distribution modulo prime powers

`MetaMathlibExt.uniformlyDistributedMod_prime_pow_iff_of_five_le` gives the
criterion for uniform distribution and the ordinary and restricted periods for `p ≥ 5`.
`MetaMathlibExt.uniformlyDistributed_subsequence_residueCount` counts residues along
subsequences of a uniformly distributed recurrence for every prime `p`.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

private theorem period_mem {w : ℕ → ℤ} {m : ℕ}
    (h : 0 < recurrencePeriodMod w m) :
    0 < recurrencePeriodMod w m ∧
      ∀ n : ℕ, w (n + recurrencePeriodMod w m) ≡ w n [ZMOD m] := by
  exact Nat.sInf_mem (by
    by_contra hn
    have he : {ℓ | 0 < ℓ ∧ ∀ n : ℕ, w (n + ℓ) ≡ w n [ZMOD m]} = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hn
    simp [recurrencePeriodMod, he] at h)

private theorem period_dvd {w : ℕ → ℤ} {m q : ℕ}
    (hl : 0 < recurrencePeriodMod w m) (hq : ∀ n, w (n + q) ≡ w n [ZMOD m]) :
    recurrencePeriodMod w m ∣ q := by
  let l := recurrencePeriodMod w m
  have hf : Function.Periodic (fun n => (w n : ZMod m)) l :=
    fun n => (ZMod.intCast_eq_intCast_iff _ _ _).mpr ((period_mem hl).2 n)
  have hr : ∀ n, w (n + q % l) ≡ w n [ZMOD m] := by
    intro n
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    calc
      (w (n + q % l) : ZMod m) = w ((n + q % l) % l) := (hf.map_mod_nat _).symm
      _ = w ((n + q) % l) := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = w (n + q) := hf.map_mod_nat _
      _ = w n := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hq n)
  apply Nat.dvd_of_mod_eq_zero
  by_contra hn
  have hm : q % l ∈ {ℓ | 0 < ℓ ∧ ∀ n : ℕ, w (n + ℓ) ≡ w n [ZMOD m]} :=
    ⟨Nat.pos_of_ne_zero hn, hr⟩
  exact Nat.not_le_of_gt (Nat.mod_lt q hl) (Nat.sInf_le hm)

private theorem periodic_count_mul (p : ℕ → Prop) [DecidablePred p] {L : ℕ}
    (hp : Function.Periodic p L) (k : ℕ) : Nat.count p (L * k) = k * Nat.count p L := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.count_add, ih, Nat.succ_mul]
    congr 1
    congr 1
    funext n
    simpa [mul_comm, add_comm] using (hp.const_add n).nat_mul_eq k

private theorem residueCount_mul {w : ℕ → ℤ} {m L : ℕ}
    (hp : Function.Periodic (fun n => w n % (m : ℤ)) L) (k : ℕ) (x : ℤ) :
    residueCount w m (L * k) x = k * residueCount w m L x := by
  classical
  simp only [residueCount_eq_card_filter, ← Nat.count_eq_card_filter_range]
  apply periodic_count_mul
  intro n
  change (w (n + L) % (m : ℤ) = x % (m : ℤ)) = (w n % (m : ℤ) = x % (m : ℤ))
  have h := hp n
  dsimp at h
  rw [h]

-- Group the residues modulo M by their images modulo m.
private theorem projected_count {w : ℕ → ℤ} {m M L : ℕ}
    (hm : 0 < m) (hM : 0 < M) (hd : m ∣ M) (hcount : ∀ x : ℤ, M * residueCount w M L x = L)
    (x : ℤ) : M * residueCount w m L x = (M / m) * L := by
  classical
  let t : Finset ℕ := (Finset.range M).filter (fun r : ℕ => (r : ℤ) ≡ x [ZMOD m])
  let f := fun n => (w n % (M : ℤ)).toNat
  have hmod (n : ℕ) : w n ≡ (f n : ℤ) [ZMOD M] := by
    dsimp [f]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact (Int.mod_modEq _ _).symm
  have hlt (n : ℕ) : f n < M := by
    dsimp [f]
    have hnonneg : 0 ≤ w n % (M : ℤ) := Int.emod_nonneg _ (by omega)
    have hh : w n % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos _ (by omega)
    rw [← Int.toNat_of_nonneg hnonneg] at hh
    exact_mod_cast hh
  have hfiber (r : ℕ) (hr : r ∈ t) :
      ((Finset.range L).filter fun n => f n = r).card = residueCount w M L r := by
    rw [residueCount_eq_card_filter]
    congr 1
    ext n
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h
      simpa [h] using hmod n
    · intro h
      have hfr := (hmod n).symm.trans h
      change (f n : ℤ) % M = (r : ℤ) % M at hfr
      rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt n),
        Int.emod_eq_of_lt (by omega)
          (by exact_mod_cast (Finset.mem_range.mp (Finset.mem_filter.mp hr).1))] at hfr
      exact_mod_cast hfr
  have hsum := Finset.sum_card_fiberwise_eq_card_filter (Finset.range L) t f
  have hfilter : ((Finset.range L).filter fun n => f n ∈ t).card = residueCount w m L x := by
    rw [residueCount_eq_card_filter]
    congr 1
    ext n
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    simp only [t, Finset.mem_filter, Finset.mem_range, hlt, true_and]
    have hh := (hmod n).of_dvd (by exact_mod_cast hd : (m : ℤ) ∣ (M : ℤ))
    exact ⟨hh.trans, fun h => hh.symm.trans h⟩
  have ht : t.card = M / m := by
    change residueCount (fun n => n) m M x = M / m
    obtain ⟨q, hq⟩ := hd
    have hp : Function.Periodic (fun n : ℕ => (n : ℤ) % m) m := by
      intro n
      simp
    have hi : residueCount (fun n => n) m m x = 1 := by
      let y := (x % m).toNat
      have hy : (y : ℤ) = x % m := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      have hlt : y < m := by
        exact_mod_cast (show (y : ℤ) < m by rw [hy]; exact Int.emod_lt_of_pos _ (by omega))
      rw [residueCount_eq_card_filter, Finset.card_eq_one]
      refine ⟨y, ?_⟩
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hi, hx⟩
        change (i : ℤ) % m = x % m at hx
        rw [Int.emod_eq_of_lt (by omega) (by omega), ← hy] at hx
        omega
      · rintro rfl
        exact ⟨hlt, by change (y : ℤ) % m = x % m; rw [hy, Int.emod_emod]⟩
    rw [hq, residueCount_mul hp, hi, mul_one, Nat.mul_div_right _ hm]
  calc
    M * residueCount w m L x = M * ∑ r ∈ t, residueCount w M L r := by
      rw [← hfilter, ← hsum]
      congr 1
      exact Finset.sum_congr rfl hfiber
    _ = ∑ r ∈ t, M * residueCount w M L r := Finset.mul_sum ..
    _ = t.card * L := Finset.sum_const_nat (fun r _ => hcount r)
    _ = (M / m) * L := by rw [ht]

private theorem descend {w : ℕ → ℤ} {m M : ℕ} (hm : 0 < m) (hM : 0 < M)
    (hd : m ∣ M) (hu : IsUniformlyDistributedMod w M) : IsUniformlyDistributedMod w m := by
  have hper (n : ℕ) : w (n + recurrencePeriodMod w M) ≡ w n [ZMOD m] :=
    ((period_mem hu.1).2 n).of_dvd (by exact_mod_cast hd)
  have hl := (recurrencePeriodMod_isLeast ⟨_, hu.1, hper⟩).1.1
  refine ⟨hl, fun x => ?_⟩
  obtain ⟨k, hk⟩ := period_dvd hl hper
  have hk0 : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hu.1)
  have hc := projected_count hm hM hd hu.2 x
  have hf : Function.Periodic (fun n => w n % (m : ℤ)) (recurrencePeriodMod w m) :=
    (period_mem hl).2
  rw [hk, residueCount_mul hf] at hc
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hM hd) hm) hk0)
  calc
    _ = (m * (M / m)) * (k * residueCount w m (recurrencePeriodMod w m) x) := by ring
    _ = _ := by rw [Nat.mul_div_cancel' hd, hc]; ring

variable {a b : ℤ} {w : ℕ → ℤ} {p E k t : ℕ}

private def Sol (a b : ℤ) (v : ℕ → ℤ) : Prop :=
  ∀ n, v (n + 2) = a * v (n + 1) + b * v n

private def diff (t : ℕ) (v : ℕ → ℤ) (n : ℕ) := v (n + t) - v n

private lemma quotientSol (hw : Sol a b w) {c q : ℤ} (hq : q ≠ 0)
    (h : ∀ n, q ∣ w (n + t) - c * w n) :
    ∃ v, Sol a b v ∧ ∀ n, w (n + t) - c * w n = q * v n := by
  choose v hv using h
  refine ⟨v, fun n => ?_, hv⟩
  apply mul_left_cancel₀ hq
  rw [mul_add, mul_left_comm q a, mul_left_comm q b, ← hv, ← hv, ← hv,
    Nat.add_right_comm n 2 t, Nat.add_right_comm n 1 t, hw (n + t), hw n]
  ring

private lemma diffSol (hw : Sol a b w) (t : ℕ) : Sol a b (diff t w) := by
  intro n
  unfold diff
  rw [Nat.add_right_comm n 2 t, Nat.add_right_comm n 1 t, hw (n + t), hw n]
  ring

variable [Fact p.Prime]

private lemma rootFormula (hp : 5 ≤ p) (hb : ¬ (p : ℤ) ∣ b)
    (hD : (p : ℤ) ∣ a ^ 2 + 4 * b) (hw : Sol a b w) :
    let r := (a : ZMod p) * (2 : ZMod p)⁻¹
    ∃ d : ZMod p, ∀ n : ℕ, (w n : ZMod p) = (w 0 + d * n) * r ^ n := by
  let r := (a : ZMod p) * (2 : ZMod p)⁻¹
  have h2 : (2 : ZMod p) ≠ 0 := fun h =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p)
      ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  have hD0 : (a : ZMod p) ^ 2 + 4 * (b : ZMod p) = 0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hD
  have ha : (a : ZMod p) = 2 * r := by unfold r; field_simp
  have hb' : (b : ZMod p) = -r ^ 2 := by
    unfold r
    field_simp
    linear_combination hD0
  have hr : r ≠ 0 := by
    intro h
    apply hb
    rw [h, zero_pow two_ne_zero, neg_zero] at hb'
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb'
  change ∃ d : ZMod p, ∀ n : ℕ, (w n : ZMod p) = (w 0 + d * n) * r ^ n
  refine ⟨w 1 / r - w 0, fun n => ?_⟩
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [div_mul_cancel₀ _ hr]
  | more n hn hn1 =>
    rw [hw, Int.cast_add, Int.cast_mul, Int.cast_mul, ha, hb', hn, hn1]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_add, pow_one]
    ring

private lemma divideSol (hw : Sol a b w) {q : ℤ} (hq : q ≠ 0)
    (h : ∀ n, q ∣ w n) : ∃ v, Sol a b v ∧ ∀ n, w n = q * v n := by
  choose v hv using h
  refine ⟨v, fun n => ?_, hv⟩
  apply mul_left_cancel₀ hq
  rw [mul_add, mul_left_comm q a, mul_left_comm q b, ← hv, ← hv, ← hv, hw]

-- Newton's expansion terminates after the cubic term modulo the given modulus.
private lemma cubic {q : ℤ}
    (h : ∀ n, q ∣ diff t (diff t (diff t (diff t w))) n) (i n : ℕ) :
    w (n + i * t) ≡ w n + i * diff t w n +
      (i.choose 2 : ℤ) * diff t (diff t w) n +
      (i.choose 3 : ℤ) * diff t (diff t (diff t w)) n [ZMOD q] := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_mul, Nat.add_comm (i * t), ← Nat.add_assoc]
    apply (ih (n + t)).trans
    have hh : diff t (diff t (diff t w)) (n + t) ≡
        diff t (diff t (diff t w)) n [ZMOD q] := (Int.modEq_iff_dvd.mpr (h n)).symm
    rw [show (i + 1).choose 3 = i.choose 2 + i.choose 3 from Nat.choose_succ_succ ..,
      show (i + 1).choose 2 = i.choose 1 + i.choose 2 from Nat.choose_succ_succ ..,
      Nat.choose_one_right]
    apply (Int.ModEq.add (Int.ModEq.refl _) (hh.mul_left (i.choose 3 : ℤ))).trans
    unfold Int.ModEq
    congr 1
    push_cast
    unfold diff
    ring

private lemma liftStep (hp : 5 ≤ p)
    (h2 : ∀ v, Sol a b v → ∀ n, (p : ℤ) ^ (k + 1) ∣ diff t (diff t v) n)
    (hw : Sol a b w) (n : ℕ) :
    diff (p * t) w n ≡ p * diff t w n [ZMOD (p : ℤ) ^ (k + 2)] := by
  have pp := (Fact.out : p.Prime)
  have hp0 : (p : ℤ) ≠ 0 := by omega
  obtain ⟨v, hv, hv'⟩ := divideSol (diffSol (diffSol hw t) t)
    (pow_ne_zero _ hp0) (h2 w hw)
  have h4 (s : ℕ) : (p : ℤ) ^ (k + 2) ∣ diff t (diff t (diff t (diff t w))) s := by
    have hd := dvd_trans (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero k)) (h2 v hv s)
    rw [pow_succ]
    convert mul_dvd_mul_left ((p : ℤ) ^ (k + 1)) hd using 1
    have heq : diff t (diff t w) = fun i => (p : ℤ) ^ (k + 1) * v i := funext hv'
    rw [heq]
    unfold diff
    ring
  have hz (j : ℕ) (hj : j ≠ 0) (hj' : j < p) (z : ℤ)
      (hd : (p : ℤ) ^ (k + 1) ∣ z) :
      (p.choose j : ℤ) * z ≡ 0 [ZMOD (p : ℤ) ^ (k + 2)] := by
    rw [Int.modEq_zero_iff_dvd, pow_succ']
    exact mul_dvd_mul (by exact_mod_cast pp.dvd_choose hj' (by omega : p - j < p) le_rfl) hd
  have h := cubic h4 p n
  have h' := (h.trans (((Int.ModEq.refl _).add
    (hz 2 (by decide) (by omega) _ (h2 w hw n))).add
    (hz 3 (by decide) (by omega) _ (h2 _ (diffSol hw t) n)))).sub (Int.ModEq.refl (w n))
  simpa [diff, add_sub_cancel_left] using h'

-- Each increase in the exponent multiplies the first difference by p to one extra digit.
private lemma liftDiff (hp : 5 ≤ p)
    (hbase : ∀ v, Sol a b v → ∀ n, (p : ℤ) ∣ diff E (diff E v) n)
    (k : ℕ) (hw : Sol a b w) (n : ℕ) :
    diff (p ^ k * E) w n ≡ (p : ℤ) ^ k * diff E w n [ZMOD (p : ℤ) ^ (k + 1)] := by
  induction k generalizing w n with
  | zero => simp
  | succ k ih =>
    have hd (v) (hv : Sol a b v) (s : ℕ) : (p : ℤ) ^ k ∣ diff (p ^ k * E) v s := by
      apply Int.modEq_zero_iff_dvd.mp
      exact ((ih hv s).of_dvd (pow_dvd_pow _ (Nat.le_succ k))).trans
        (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right ..))
    have h2 (v) (hv : Sol a b v) (s : ℕ) :
        (p : ℤ) ^ (k + 1) ∣ diff (p ^ k * E) (diff (p ^ k * E) v) s := by
      by_cases hk : k = 0
      · simpa [hk] using hbase v hv s
      obtain ⟨u, hu, hu'⟩ := divideSol (diffSol hv (p ^ k * E))
        (pow_ne_zero _ (by omega : (p : ℤ) ≠ 0)) (hd v hv)
      have hpu := dvd_trans (dvd_pow_self (p : ℤ) hk) (hd u hu s)
      rw [pow_succ]
      convert mul_dvd_mul_left ((p : ℤ) ^ k) hpu using 1
      rw [diff, hu', hu', diff, mul_sub]
    rw [pow_succ' p, mul_assoc]
    apply (liftStep hp h2 hw n).trans
    rw [pow_succ' (p : ℤ) k, mul_assoc, pow_succ' (p : ℤ) (k + 1)]
    exact (ih hw n).mul_left'

-- A return to the same residue along the stride E takes a multiple of p^k steps.
private lemma strideDvd (hp : 5 ≤ p)
    (hbase : ∀ v, Sol a b v → ∀ n, (p : ℤ) ∣ diff E (diff E v) n)
    (hw : Sol a b w) (hn : ∀ n, ¬ (p : ℤ) ∣ diff E w n)
    (k n i : ℕ) (h : w (n + i * E) ≡ w n [ZMOD (p : ℤ) ^ k]) : p ^ k ∣ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨j, rfl⟩ := ih (h.of_dvd (pow_dvd_pow _ (Nat.le_succ k)))
    have hf : Function.Periodic (fun s => diff E w s % (p : ℤ)) E :=
      fun s => (Int.modEq_iff_dvd.mpr (hbase w hw s)).symm
    have hlin (l : ℕ) : diff (p ^ k * l * E) w n ≡
        (p : ℤ) ^ k * (l * diff E w n) [ZMOD (p : ℤ) ^ (k + 1)] := by
      induction l with
      | zero => simp [diff]
      | succ l ihl =>
        let s := n + p ^ k * l * E
        have hs : diff E w s ≡ diff E w n [ZMOD p] := hf.nat_mul (p ^ k * l) n
        have hh : diff (p ^ k * E) w s ≡
            (p : ℤ) ^ k * diff E w n [ZMOD (p : ℤ) ^ (k + 1)] := by
          apply (liftDiff hp hbase k hw s).trans
          rw [pow_succ]
          exact hs.mul_left'
        rw [Nat.mul_succ, Nat.add_mul, Nat.cast_succ, add_mul, one_mul, mul_add]
        convert ihl.add hh using 1
        unfold diff s
        rw [← Nat.add_assoc]
        ring
    have hz := (hlin j).symm.trans (show diff (p ^ k * j * E) w n ≡ 0
        [ZMOD (p : ℤ) ^ (k + 1)] from Int.modEq_zero_iff_dvd.mpr h.symm.dvd)
    have hd := Int.modEq_zero_iff_dvd.mp hz
    rw [pow_succ] at hd
    have hd' := (mul_dvd_mul_iff_left (pow_ne_zero k (by omega : (p : ℤ) ≠ 0))).mp hd
    have hj := ((Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).dvd_mul.mp hd').resolve_right
      (hn n)
    rw [pow_succ]
    exact Nat.mul_dvd_mul_left _ (Int.natCast_dvd_natCast.mp hj)

private lemma countStride {m : ℕ} (hm : 0 < m) (hE : 0 < E)
    (hd : ∀ n i, w (n + i * E) ≡ w n [ZMOD m] → m ∣ i) (x : ℤ) :
    residueCount w m (m * E) x = E := by
  have hinj (s i j : ℕ) (hi : i < m) (hj : j < m)
      (h : w (s + i * E) ≡ w (s + j * E) [ZMOD m]) : i = j := by
    wlog hij : j ≤ i generalizing i j
    · exact (this j i hj hi h.symm (by omega)).symm
    have hx := hd (s + j * E) (i - j) (by
      rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hij]
      exact h)
    by_contra hne
    exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < i - j) (by omega : i - j < m)) hx
  unfold residueCount
  conv_rhs => rw [← Finset.card_range E]
  apply Finset.card_bij (fun n _ => n % E)
  · exact fun n _ => Finset.mem_range.mpr (Nat.mod_lt n hE)
  · intro i hi j hj hij
    obtain ⟨hi, hix⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj, hjx⟩ := Finset.mem_filter.mp hj
    have heq (u : ℕ) : u % E + u / E * E = u := by
      rw [Nat.mul_comm, Nat.mod_add_div]
    have hq := hinj (j % E) (i / E) (j / E)
      ((Nat.div_lt_iff_lt_mul hE).mpr (Finset.mem_range.mp hi))
      ((Nat.div_lt_iff_lt_mul hE).mpr (Finset.mem_range.mp hj)) (by
        rw [heq j, ← hij, heq i]
        exact hix.trans hjx.symm)
    rw [← heq i, ← heq j, hij, hq]
  · intro s hs
    have : NeZero m := ⟨hm.ne'⟩
    let f : Fin m → ZMod m := fun i => w (s + i.val * E)
    have hf : Function.Injective f := fun i j h => Fin.ext
      (hinj s i j i.isLt j.isLt ((ZMod.intCast_eq_intCast_iff _ _ _).mp h))
    obtain ⟨i, hi⟩ := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf, by rw [Fintype.card_fin, ZMod.card]⟩ |>.2 (x : ZMod m)
    refine ⟨s + i.val * E, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
      (ZMod.intCast_eq_intCast_iff _ _ _).mp hi⟩, ?_⟩
    · calc
        _ < (i.val + 1) * E := by
          rw [Nat.succ_mul, Nat.add_comm]
          exact Nat.add_lt_add_left (Finset.mem_range.mp hs) _
        _ ≤ m * E := Nat.mul_le_mul_right E i.isLt
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Finset.mem_range.mp hs)]

-- A scalar shift modulo p lifts by taking its p-th power at each step.
omit [Fact p.Prime] in
private lemma scalarLift (hp : 5 ≤ p) {c : ℤ} (hc : IsCoprime c (p : ℤ))
    (hs : ∀ v, Sol a b v → ∀ n, v (n + p) ≡ c * v n [ZMOD p])
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℤ, IsCoprime C ((p : ℤ) ^ k) ∧
      ∀ v, Sol a b v → ∀ n, v (n + p ^ k) ≡ C * v n [ZMOD (p : ℤ) ^ k] := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨c, by simpa using hc, by simpa using hs⟩
  | succ k hk ih =>
    obtain ⟨C, hC, hshift⟩ := ih
    have hCp : IsCoprime C (p : ℤ) := hC.of_isCoprime_of_dvd_right
      (dvd_pow_self _ (by omega))
    refine ⟨C ^ p, hCp.pow_left.pow_right, fun v hv n => ?_⟩
    obtain ⟨u, hu, hu'⟩ := quotientSol hv (c := C) (t := p ^ k)
      (pow_ne_zero k (by omega : (p : ℤ) ≠ 0)) (fun s => (hshift v hv s).symm.dvd)
    have hd (s : ℕ) : u (s + p ^ k) ≡ C * u s [ZMOD p] :=
      (hshift u hu s).of_dvd (dvd_pow_self _ (by omega))
    have hlin (i s : ℕ) : v (s + (i + 1) * p ^ k) ≡
        C ^ (i + 1) * v s + (p : ℤ) ^ k * ((i + 1 : ℤ) * C ^ i * u s)
          [ZMOD (p : ℤ) ^ (k + 1)] := by
      induction i generalizing s with
      | zero =>
        simp only [zero_add, one_mul, pow_one, pow_zero, Nat.cast_zero]
        rw [sub_eq_iff_eq_add.mp (hu' s), add_comm (_ * u s)]
      | succ i ih =>
        rw [Nat.succ_mul (i + 1), Nat.add_comm ((i + 1) * p ^ k), ← Nat.add_assoc]
        apply (ih (s + p ^ k)).trans
        rw [pow_succ (p : ℤ) k]
        have he := (hd s).mul_left (((i : ℤ) + 1) * C ^ i)
        apply ((Int.ModEq.refl _).add he.mul_left').trans
        rw [sub_eq_iff_eq_add.mp (hu' s)]
        unfold Int.ModEq
        congr 1
        push_cast
        ring
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    have hl := hlin j n
    change p = j + 1 at hj
    rw [← Nat.cast_add_one, ← hj, ← pow_succ' p k] at hl
    apply hl.trans
    have hz : (p : ℤ) ^ k * ((p : ℤ) * C ^ j * u n) ≡ 0 [ZMOD (p : ℤ) ^ (k + 1)] := by
      rw [Int.modEq_zero_iff_dvd, pow_succ]
      exact ⟨C ^ j * u n, by ring⟩
    simpa only [add_zero] using (Int.ModEq.refl (C ^ p * v n)).add hz

-- A scalar shift preserves zeros. Iterating it E times gives a return along the stride E.
private lemma restricted {m : ℕ} (hm : 0 < m) (hE : 0 < E)
    (hd : ∀ n i, w (n + i * E) ≡ w n [ZMOD m] → m ∣ i)
    (hs : ∃ C : ℤ, IsCoprime C m ∧ ∀ n, w (n + m) ≡ C * w n [ZMOD m]) :
    recurrenceRestrictedPeriodMod w m = m := by
  have hz : 0 < residueCount w m (m * E) 0 := by rw [countStride hm hE hd]; exact hE
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hz
  have hn0 := (Finset.mem_filter.mp hn).2
  unfold recurrenceRestrictedPeriodMod
  refine le_antisymm (Nat.sInf_le ?_) (le_csInf ?_ ?_)
  · exact ⟨hm, hs⟩
  · exact ⟨m, hm, hs⟩
  rintro f ⟨hf, M, _, hM⟩
  have hzero (i : ℕ) : w (n + f * i) ≡ 0 [ZMOD m] := by
    induction i with
    | zero => simpa using hn0
    | succ i ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (hM _).trans (by simpa using ih.mul_left M)
  exact Nat.le_of_dvd hf (hd n f ((hzero E).trans hn0.symm))

private lemma scalarBase (hp : 5 ≤ p) (hb : ¬ (p : ℤ) ∣ b)
    (hD : (p : ℤ) ∣ a ^ 2 + 4 * b) (ha : ¬ (p : ℤ) ∣ a) :
    ∃ c : ℤ, IsCoprime c (p : ℤ) ∧
      ∀ v, Sol a b v → ∀ n, v (n + p) ≡ c * v n [ZMOD p] := by
  let r := (a : ZMod p) * (2 : ZMod p)⁻¹
  have hr : r ≠ 0 := mul_ne_zero
    (fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h))
    (inv_ne_zero (fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p)
      ((ZMod.natCast_eq_zero_iff 2 p).mp h)))
  let c := (r ^ p).val
  have hc : (c : ZMod p) = r ^ p := ZMod.natCast_zmod_val _
  refine ⟨c, ?_, fun v hv n => ?_⟩
  · have hnd : ¬ p ∣ c := fun h => pow_ne_zero p hr
      (hc.symm.trans ((ZMod.natCast_eq_zero_iff c p).mpr h))
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    simpa [Int.gcd] using ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hnd).symm
  · obtain ⟨d, hd⟩ := rootFormula hp hb hD hv
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    rw [Int.cast_mul, Int.cast_natCast, hc, hd (n + p), hd n, Nat.cast_add, ZMod.natCast_self,
      add_zero, pow_add]
    unfold r
    ring

private lemma ordinary (hp : 5 ≤ p) (hk : 1 ≤ k) (hE : 0 < E)
    (hL : recurrencePeriodMod w p = p * E) (hw : Sol a b w)
    (hbase : ∀ v, Sol a b v → ∀ n, (p : ℤ) ∣ diff E (diff E v) n)
    (hd : ∀ n i, w (n + i * E) ≡ w n [ZMOD (p ^ k : ℕ)] → p ^ k ∣ i) :
    recurrencePeriodMod w (p ^ k) = p ^ k * E := by
  have hper (n : ℕ) : w (n + p ^ k * E) ≡ w n [ZMOD (p ^ k : ℕ)] := by
    rw [Int.natCast_pow]
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    apply Int.modEq_zero_iff_dvd.mp
    exact ((liftDiff hp hbase k hw n).of_dvd (pow_dvd_pow _ (Nat.le_succ k))).trans
      (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right ..))
  have hl := recurrencePeriodMod_isLeast ⟨_, by positivity, hper⟩
  refine le_antisymm (hl.2 ⟨by positivity, hper⟩) ?_
  have hlow (n : ℕ) : w (n + recurrencePeriodMod w (p ^ k)) ≡ w n [ZMOD p] :=
    (hl.1.2 n).of_dvd (by exact_mod_cast dvd_pow_self p (by omega : k ≠ 0))
  have hdiv := period_dvd (by rw [hL]; positivity) hlow
  rw [hL] at hdiv
  obtain ⟨i, hi⟩ := (dvd_mul_left E p).trans hdiv
  rw [Nat.mul_comm] at hi
  have hh := hl.1
  rw [hi] at hh
  rw [hi]
  exact Nat.mul_le_mul_right E (Nat.le_of_dvd (Nat.pos_of_mul_pos_right hh.1) (hd 0 i (hh.2 0)))

private lemma powerResults (hw : Sol a b w) (hp : 5 ≤ p) (hk : 1 ≤ k)
    (hb : ¬ (p : ℤ) ∣ b) (hu : IsUniformlyDistributedMod w p) :
    let E := recurrencePeriodMod w p / p
    IsUniformlyDistributedMod w (p ^ k) ∧ recurrenceRestrictedPeriodMod w (p ^ k) = p ^ k ∧
      recurrencePeriodMod w (p ^ k) = p ^ k * E := by
  let E := recurrencePeriodMod w p / p
  have hprime := uniformlyDistributedMod_prime_iff hw hb
  have hD := (hprime.1.mp hu).1
  obtain ⟨_, hroot, _, hdvd⟩ := hprime.2 hu
  obtain ⟨ha, horder⟩ := hroot (by omega)
  have hL : recurrencePeriodMod w p = p * E :=
    (Nat.mul_div_cancel' (show p ∣ recurrencePeriodMod w p from ⟨_, (hu.2 0).symm⟩)).symm
  have hE : 0 < E := Nat.pos_of_mul_pos_left (hL ▸ hu.1)
  have hcop : E.Coprime p :=
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (fun h =>
      Nat.not_dvd_of_pos_of_lt (by omega : 0 < p - 1) (by omega : p - 1 < p)
        (dvd_trans h hdvd))).symm
  have hn (n : ℕ) : ¬ (p : ℤ) ∣ diff E w n := by
    obtain ⟨A, B, hB, h⟩ := bumby_uniformlyDistributed_arithmeticProgression hw hb hu
      (dvd_refl E) hcop n
    have hh : diff E w n ≡ B [ZMOD p] := by
      simpa [diff] using (h 1 (by omega)).sub (h 0 (by omega))
    exact fun hdiv => hB (Int.modEq_zero_iff_dvd.mp
      (hh.symm.trans (Int.modEq_zero_iff_dvd.mpr hdiv)))
  have hbase (v : ℕ → ℤ) (hv : Sol a b v) (n : ℕ) :
      (p : ℤ) ∣ diff E (diff E v) n := by
    obtain ⟨d, h⟩ := rootFormula hp hb hD hv
    have hr : ((a : ZMod p) * (2 : ZMod p)⁻¹) ^ E = 1 := by
      rw [show E = _ from horder, pow_orderOf_eq_one]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    unfold diff
    simp only [Int.cast_sub, h (n + E + E), h (n + E), h n, Nat.cast_add, pow_add, hr]
    ring
  have hd (n i : ℕ) (h : w (n + i * E) ≡ w n [ZMOD (p ^ k : ℕ)]) : p ^ k ∣ i :=
    strideDvd hp hbase hw hn k n i (by simpa only [Int.natCast_pow] using h)
  have hl := ordinary hp hk hE hL hw hbase hd
  refine ⟨⟨by rw [hl]; positivity, fun x => ?_⟩, restricted (by positivity) hE hd ?_, hl⟩
  · rw [hl, countStride (by positivity) hE hd]
  · obtain ⟨c, hc, hs⟩ := scalarBase hp hb hD ha
    obtain ⟨C, hC, hshift⟩ := scalarLift hp hc hs k hk
    rw [Int.natCast_pow]
    exact ⟨C, hC, hshift w hw⟩

end Helpers

/-- **Theorem 2.3 (ii).** For a prime `p ≥ 5`, `e ≥ 2`, `p ∤ b`: `w(a, b)` is uniformly distributed
modulo `pᵉ` iff `p ∣ D` and `w` is `p`-regular. In this case `a ≢ 0 (mod p)`, `h(pᵉ) = pᵉ`,
`E(p) = λ(p)/p = ord_p(a/2)`, `λ(pᵉ) = pᵉ E(p)`, and `E(p) ∣ p - 1`. Here
`w_{n+2} = a w_{n+1} + b w_n` and `D = a² + 4b`.

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Theorem 2.3 (ii) (`integers-2025-A1-thm-2-3`). -/
public theorem uniformlyDistributedMod_prime_pow_iff_of_five_le
    {a b : ℤ} {w : ℕ → ℤ} (hw : ∀ n : ℕ, w (n + 2) = a * w (n + 1) + b * w n) {p e : ℕ}
        [Fact p.Prime] (hp : 5 ≤ p) (he : 2 ≤ e)
    (hb : ¬ (p : ℤ) ∣ b) :
    let E := recurrencePeriodMod w p / p
    (IsUniformlyDistributedMod w (p ^ e) ↔ (p : ℤ) ∣ a ^ 2 + 4 * b ∧ IsRegularMod w p) ∧
      (IsUniformlyDistributedMod w (p ^ e) →
        ¬ (p : ℤ) ∣ a ∧ recurrenceRestrictedPeriodMod w (p ^ e) = p ^ e ∧
          E = orderOf ((a : ZMod p) * (2 : ZMod p)⁻¹) ∧
          recurrencePeriodMod w (p ^ e) = p ^ e * E ∧ E ∣ p - 1)
    := by
  have hprime := uniformlyDistributedMod_prime_iff hw hb
  have hdown (h : IsUniformlyDistributedMod w (p ^ e)) : IsUniformlyDistributedMod w p :=
    descend (by omega) (by positivity) (dvd_pow_self _ (by omega)) h
  refine ⟨⟨fun h => hprime.1.mp (hdown h), fun h =>
    (powerResults hw hp (by omega : 1 ≤ e) hb (hprime.1.mpr h)).1⟩, fun h => ?_⟩
  obtain ⟨_, hr, _, hd⟩ := hprime.2 (hdown h)
  obtain ⟨ha, ho⟩ := hr (by omega)
  obtain ⟨_, hf, hl⟩ := powerResults hw hp (by omega : 1 ≤ e) hb (hdown h)
  exact ⟨ha, hf, ho, hl, hd⟩

-- Over one old period the first differences, divided by p^k, form another solution.
-- Its period modulo p makes the p successive lifts an arithmetic progression.
private lemma liftUniformStride {a b : ℤ} {w : ℕ → ℤ} {p E k : ℕ} [Fact p.Prime]
    (hw : Sol a b w) (hreg : IsRegularMod w p) (hk : 1 ≤ k) (hE : 0 < E) (hlt : E < p)
    (hu : IsUniformlyDistributedMod w (p ^ (k + 1)))
    (hl : recurrencePeriodMod w (p ^ k) = p ^ k * E)
    (hd : ∀ n i, w (n + i * E) ≡ w n [ZMOD (p ^ k : ℕ)] → p ^ k ∣ i) :
    recurrencePeriodMod w (p ^ (k + 1)) = p ^ (k + 1) * E ∧
      ∀ n i, w (n + i * E) ≡ w n [ZMOD (p ^ (k + 1) : ℕ)] → p ^ (k + 1) ∣ i := by
  let m := p ^ k
  let L := m * E
  have hp := (Fact.out : p.Prime)
  have hm : 0 < m := pow_pos hp.pos _
  have hL : 0 < L := Nat.mul_pos hm hE
  have hlpos : 0 < recurrencePeriodMod w m := hl.symm ▸ hL
  have hper : ∀ n, w (n + L) ≡ w n [ZMOD m] := by
    simpa only [hl, L, m] using (period_mem hlpos).2
  obtain ⟨v, hv, hv'⟩ := quotientSol hw (t := L) (c := 1) (q := m) (by omega)
    (fun n => by simpa only [one_mul] using (hper n).symm.dvd)
  simp only [one_mul] at hv'
  have hperiod : Function.Periodic (fun n => v n % (p : ℤ)) L := by
    intro n
    have h := hreg.transfer_shift hw hv k L 1 (by simpa only [one_mul] using hper) n
    rw [one_mul] at h
    exact h.of_dvd (by exact_mod_cast dvd_pow_self p (by omega : k ≠ 0))
  have hlin (n i : ℕ) : w (n + i * L) ≡ w n + m * (i * v n) [ZMOD (m * p : ℕ)] := by
    rw [Int.natCast_mul]
    induction i with
    | zero => simp [Int.ModEq.refl]
    | succ i ih =>
      have hs : v (n + i * L) ≡ v n [ZMOD p] := hperiod.nat_mul i n
      rw [Nat.succ_mul, ← Nat.add_assoc, sub_eq_iff_eq_add.mp (hv' _), Int.natCast_succ,
        add_mul, one_mul, mul_add, ← add_assoc, add_comm (↑m * v _)]
      exact ih.add hs.mul_left'
  have hret (n i : ℕ) (h : (p : ℤ) ∣ i * v n) :
      w (n + i * L) ≡ w n [ZMOD (m * p : ℕ)] := by
    apply (hlin n i).trans
    rw [Int.natCast_mul]
    simpa only [add_zero, mul_zero] using
      (Int.ModEq.refl (w n)).add ((Int.modEq_zero_iff_dvd.mpr h).mul_left' (c := (m : ℤ)))
  rw [pow_succ] at hu ⊢
  have hlen : recurrencePeriodMod w (m * p) = m * p * E := by
    refine le_antisymm (Nat.sInf_le ?_) (Nat.le_of_dvd hu.1 ?_)
    · rw [show m * p * E = p * L by unfold L; ring]
      exact ⟨Nat.mul_pos hp.pos hL, fun n => hret n p (dvd_mul_right ..)⟩
    · have hcop : Nat.Coprime (m * p) E := by
        rw [show m * p = p ^ (k + 1) from (pow_succ _ _).symm]
        exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hE hlt)).pow_left _
      apply hcop.mul_dvd_of_dvd_of_dvd ⟨_, (hu.2 0).symm⟩
      have hz : E ∣ recurrencePeriodMod w m := by rw [hl]; exact dvd_mul_left ..
      exact hz.trans (period_dvd hlpos fun n => ((period_mem hu.1).2 n).of_dvd
        (by rw [Int.natCast_mul]; exact dvd_mul_right ..))
  -- A zero difference would give p copies of a single residue, but each occurs E < p times.
  have hn (n : ℕ) : ¬ (p : ℤ) ∣ v n := by
    intro hz
    let s := n % L
    have hs : s < L := Nat.mod_lt _ hL
    have hvs : (p : ℤ) ∣ v s := Int.modEq_zero_iff_dvd.mp
      ((show v s ≡ v n [ZMOD p] from hperiod.map_mod_nat n).trans hz.modEq_zero_int)
    have hc := hu.2 (w s)
    rw [hlen] at hc
    have heq := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hm hp.pos) hc
    apply Nat.not_le_of_lt hlt
    rw [← heq, residueCount_eq_card_filter]
    conv_lhs => rw [← Finset.card_range p]
    apply Finset.card_le_card_of_injOn (fun i => s + i * L)
    · intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
        hret s i (dvd_mul_of_dvd_right hvs _)⟩
      calc
        s + i * L < (i + 1) * L := by
          rw [Nat.succ_mul, Nat.add_comm]
          exact Nat.add_lt_add_left hs _
        _ ≤ p * L := Nat.mul_le_mul_right L (Finset.mem_range.mp hi)
        _ = m * p * E := by unfold L; ring
    · intro i _ j _ hij
      exact Nat.eq_of_mul_eq_mul_right hL (Nat.add_left_cancel hij)
  refine ⟨hlen, fun n i hi => ?_⟩
  obtain ⟨j, rfl⟩ := hd n i (hi.of_dvd (by rw [Int.natCast_mul]; exact dvd_mul_right ..))
  rw [show p ^ k * j * E = j * L by unfold L m; ring] at hi
  have hz := ((hlin n j).symm.trans hi).dvd
  rw [Int.natCast_mul, sub_add_cancel_left, dvd_neg] at hz
  have hj := (mul_dvd_mul_iff_left (by omega : (m : ℤ) ≠ 0)).mp hz
  exact Nat.mul_dvd_mul_left m (Int.natCast_dvd_natCast.mp
    (((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hj).resolve_right (hn n)))

/-- **Theorem 1.3.** Let `p` be prime and `w(a, b)` uniformly distributed modulo `pᵉ` (`e ≥ 1`,
`p ∤ b`) with `λ_w(pᵉ) = pᵉ E`. For `g > 0` coprime to `p`, `d = gcd(g, E)`, `r = E/d`, and any
`s ≥ 0`, each residue modulo `pᵉ` appears exactly `r` times among `w_{s + n g}`, `0 ≤ n < pᵉ r`.
Further, if `p ≥ 3` then `a ≢ 0 (mod p)` and `E = ord_p(a/2)`, while `E = 1` if `p = 2`.

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Theorem 1.3 (`integers-2025-A1-thm-1-3`) (not read; unverified). -/
public theorem uniformlyDistributed_subsequence_residueCount
    {a b : ℤ} {w : ℕ → ℤ} (hw : ∀ n : ℕ, w (n + 2) = a * w (n + 1) + b * w n) {p e : ℕ}
        [Fact p.Prime] (he : 1 ≤ e)
    (hb : ¬ (p : ℤ) ∣ b) (hud : IsUniformlyDistributedMod w (p ^ e)) {g : ℕ} (hg : 0 < g)
    (hgp : Nat.Coprime g p) (s : ℕ) :
    let E := recurrencePeriodMod w (p ^ e) / p ^ e
    let r := E / Nat.gcd g E
    (∀ x : ℤ, residueCount (fun n => w (s + n * g)) (p ^ e) (p ^ e * r) x = r) ∧
      (3 ≤ p → ¬ (p : ℤ) ∣ a ∧ E = orderOf ((a : ZMod p) * (2 : ZMod p)⁻¹)) ∧
      (p = 2 → E = 1) := by
  have hp := (Fact.out : p.Prime)
  have hu := descend hp.pos (pow_pos hp.pos e) (dvd_pow_self p (by omega)) hud
  have hprime := uniformlyDistributedMod_prime_iff hw hb
  obtain ⟨_, ho, ht, hdvd⟩ := hprime.2 hu
  let E := recurrencePeriodMod w p / p
  have hL : recurrencePeriodMod w p = p * E :=
    (Nat.mul_div_cancel' (show p ∣ recurrencePeriodMod w p from ⟨_, (hu.2 0).symm⟩)).symm
  have hE : 0 < E := Nat.pos_of_mul_pos_left (hL ▸ hu.1)
  have hlt : E < p := Nat.lt_of_le_pred hp.pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hdvd)
  have hcop : E.Coprime p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hE hlt)).symm
  -- A return along stride E takes a multiple of p^k steps at every level k ≤ e.
  have hall (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ e) :
      recurrencePeriodMod w (p ^ k) = p ^ k * E ∧
        ∀ n i, w (n + i * E) ≡ w n [ZMOD (p ^ k : ℕ)] → p ^ k ∣ i := by
    induction k, hk using Nat.le_induction with
    | base =>
      rw [pow_one]
      refine ⟨hL, fun n i hi => ?_⟩
      by_contra hpi
      have hc := (hp.coprime_iff_not_dvd.mpr hpi).symm.mul_left hcop
      obtain ⟨A, B, hB, h⟩ := bumby_uniformlyDistributed_arithmeticProgression hw hb hu
        (dvd_mul_left E i) hc n
      have h₁ : w (n + i * E) ≡ A + B [ZMOD p] := by simpa using h 1 hp.one_lt
      have h₀ : w n ≡ A [ZMOD p] := by simpa using h 0 hp.pos
      exact hB (by simpa using (h₀.symm.trans (hi.symm.trans h₁)).dvd)
    | succ k hk ih =>
      have hu' := descend (pow_pos hp.pos _) (pow_pos hp.pos _) (pow_dvd_pow p hk') hud
      obtain ⟨hl, hd⟩ := ih (by omega)
      exact liftUniformStride hw (hprime.1.mp hu).2 hk hE hlt hu' hl hd
  obtain ⟨hl, hd⟩ := hall e he le_rfl
  dsimp only
  rw [hl, Nat.mul_div_right _ (pow_pos hp.pos e)]
  refine ⟨?_, ho, ht⟩
  -- Taking every r-th term of the subsequence amounts to taking stride (g/d) * E.
  let d := Nat.gcd g E
  let r := E / d
  have hdg : d ∣ g := Nat.gcd_dvd_left ..
  have hdE : d ∣ E := Nat.gcd_dvd_right ..
  have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd hE hdE) (Nat.gcd_pos_of_pos_left E hg)
  have hrg : r * g = g / d * E := by
    calc
      r * g = r * (d * (g / d)) := by rw [Nat.mul_div_cancel' hdg]
      _ = g / d * (r * d) := by ring
      _ = g / d * E := by rw [Nat.div_mul_cancel hdE]
  apply countStride (pow_pos hp.pos e) hr
  intro n i hi
  have hcg : (p ^ e).Coprime (g / d) := (hgp.symm.of_dvd_right (Nat.div_dvd_of_dvd hdg)).pow_left e
  apply hcg.dvd_of_dvd_mul_right
  apply hd (s + n * g)
  simpa only [Nat.add_mul, Nat.add_assoc, Nat.mul_assoc, hrg] using hi

end

end MetaMathlibExt
