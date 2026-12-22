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

/-!
# Uniform distribution of recurrences modulo powers of three

This module proves `MetaMathlibExt.uniformlyDistributedMod_three_pow_iff`.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

private theorem normalized_coefficients {a b : ℤ}
    (ha : a ≡ 2 [ZMOD 3]) (hb : b ≡ 2 [ZMOD 3])
    (h9 : ¬ a ^ 2 + 4 * b ≡ 6 [ZMOD 9]) :
    ∃ t u : ℤ, a ^ 2 + b = 3 * t ∧ a * b = 1 + 3 * u ∧
      ¬ (3 : ℤ) ∣ t ∧ (3 : ℤ) ∣ t + u := by
  obtain ⟨α, hα⟩ := Int.modEq_iff_dvd.mp ha.symm
  obtain ⟨β, hβ⟩ := Int.modEq_iff_dvd.mp hb.symm
  have ea : a = 2 + 3 * α := by linear_combination hα
  have eb : b = 2 + 3 * β := by linear_combination hβ
  let t := 2 + 4 * α + 3 * α ^ 2 + β
  let u := 1 + 2 * α + 2 * β + 3 * α * β
  refine ⟨t, u, ?_, ?_, ?_, ?_⟩
  · rw [ea, eb]; dsimp [t]; ring
  · rw [ea, eb]; dsimp [u]; ring
  · rintro ⟨v, hv⟩
    apply h9
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(4 * v - 2 - 4 * α - 3 * α ^ 2), ?_⟩
    rw [ea, eb]
    dsimp [t] at hv
    linear_combination -12 * hv
  · refine ⟨1 + 2 * α + α ^ 2 + β + α * β, ?_⟩
    dsimp [t, u]
    ring

private theorem triple_coefficients {a b q r s t u : ℤ}
    (hq : (3 : ℤ) ∣ q) (hr : r ≡ q * t [ZMOD 3 * q])
    (hs : s ≡ 1 + q * u [ZMOD 3 * q]) :
    (a ^ 2 + b) * r ^ 3 + 3 * a * r ^ 2 * s + 3 * r * s ^ 2 ≡
        3 * q * t [ZMOD 9 * q] ∧
      a * b * r ^ 3 + 3 * b * r ^ 2 * s + s ^ 3 ≡
        1 + 3 * q * u [ZMOD 9 * q] := by
  obtain ⟨z, hz⟩ := hq
  obtain ⟨x, hx⟩ := Int.modEq_iff_dvd.mp hr.symm
  obtain ⟨y, hy⟩ := Int.modEq_iff_dvd.mp hs.symm
  have er : r = q * (t + 3 * x) := by linear_combination hx
  have es : s = 1 + q * (u + 3 * y) := by linear_combination hy
  let R := t + 3 * x
  let S := u + 3 * y
  constructor
  · apply Int.modEq_iff_dvd.mpr
    refine ⟨-(x + 2 * z * R * S + q * z * R * S ^ 2 +
      z * R ^ 2 * a + q * z * R ^ 2 * a * S + z ^ 2 * R ^ 3 * (a ^ 2 + b)), ?_⟩
    rw [er, es, hz]
    dsimp [R, S]
    ring
  · apply Int.modEq_iff_dvd.mpr
    refine ⟨-(y + z * S ^ 2 + z ^ 2 * S ^ 3 +
      b * z * R ^ 2 + b * q * z * R ^ 2 * S + a * b * z ^ 2 * R ^ 3), ?_⟩
    rw [er, es, hz]
    dsimp [R, S]
    ring

private theorem normalized_shifts {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n) {t u : ℤ}
    (ht : a ^ 2 + b = 3 * t) (hu : a * b = 1 + 3 * u) (k : ℕ) :
    ∃ r s : ℤ, (∀ n, w (n + 3 ^ (k + 1)) = r * w (n + 1) + s * w n) ∧
      r ≡ 3 ^ (k + 1) * t [ZMOD 3 ^ (k + 2)] ∧
      s ≡ 1 + 3 ^ (k + 1) * u [ZMOD 3 ^ (k + 2)] := by
  induction k with
  | zero =>
    refine ⟨a ^ 2 + b, a * b, ?_, ?_, ?_⟩
    · intro n
      have hn : n + 3 = (n + 1) + 2 := by omega
      change w (n + 3) = _
      rw [hn, hw, hw]
      ring
    · simp [ht]
    · simp [hu]
  | succ k ih =>
    obtain ⟨r, s, hshift, hr, hs⟩ := ih
    have hc := triple_coefficients (a := a) (b := b)
      (dvd_pow_self (3 : ℤ) (by omega : k + 1 ≠ 0))
      (by simpa [pow_succ, mul_comm] using hr)
      (by simpa [pow_succ, mul_comm] using hs)
    refine ⟨(a ^ 2 + b) * r ^ 3 + 3 * a * r ^ 2 * s + 3 * r * s ^ 2,
      a * b * r ^ 3 + 3 * b * r ^ 2 * s + s ^ 3, ?_, ?_, ?_⟩
    · intro n
      let q := 3 ^ (k + 1)
      have hn : n + 3 ^ (k + 1 + 1) = ((n + q) + q) + q := by
        dsimp [q]
        rw [pow_succ]
        omega
      have hh (i : ℕ) : w (i + q) = r * w (i + 1) + s * w i := hshift i
      rw [hn, hh, show n + q + q + 1 = (n + q + 1) + q by omega,
        hh, hh, show n + q + 1 + 1 = (n + 2) + q by omega,
        hh, show n + q + 1 = (n + 1) + q by omega, hh, hh, hw, hw]
      ring
    · convert hc.1 using 1 <;> simp only [pow_succ] <;> ring
    · convert hc.2 using 1 <;> simp only [pow_succ] <;> ring

private theorem normalized_difference {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n)
    (ha : a ≡ 2 [ZMOD 3]) (hb : b ≡ 2 [ZMOD 3]) (n : ℕ) :
    w (n + 1) - w n ≡ w 1 - w 0 [ZMOD 3] := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (ha.mul_right (w (n + 1))).add (hb.mul_right (w n))
    have hh : w (n + 2) - w (n + 1) ≡ w (n + 1) - w n [ZMOD 3] := by
      rw [hw]
      apply ((h.sub_right (w (n + 1))).trans ?_)
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-w n, by ring⟩
    exact hh.trans ih

private theorem normalized_increment {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n)
    (ha : a ≡ 2 [ZMOD 3]) (hb : b ≡ 2 [ZMOD 3])
    (hi : ¬ w 0 ≡ w 1 [ZMOD 3]) {t u : ℤ}
    (ht : ¬ (3 : ℤ) ∣ t) (htu : (3 : ℤ) ∣ t + u) (n : ℕ) :
    ¬ (3 : ℤ) ∣ t * w (n + 1) + u * w n := by
  have hu : u ≡ -t [ZMOD 3] := by
    apply Int.modEq_iff_dvd.mpr
    convert dvd_neg.mpr htu using 1; ring
  have h : t * w (n + 1) + u * w n ≡ t * (w 1 - w 0) [ZMOD 3] := by
    have hh := (hu.mul_right (w n)).add_left (t * w (n + 1))
    have hh' : t * w (n + 1) + u * w n ≡ t * (w (n + 1) - w n) [ZMOD 3] := by
      convert hh using 1; ring
    exact hh'.trans ((normalized_difference hw ha hb n).mul_left t)
  intro hd
  have hd' := h.dvd_iff.mp hd
  rcases (Int.prime_three.dvd_mul).mp hd' with h | h
  · exact ht h
  · exact hi (Int.modEq_iff_dvd.mpr h)

private theorem normalized_lift {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n) {t u : ℤ}
    (ht : a ^ 2 + b = 3 * t) (hu : a * b = 1 + 3 * u) (k n : ℕ) :
    w (n + 3 ^ (k + 1)) ≡
      w n + 3 ^ (k + 1) * (t * w (n + 1) + u * w n) [ZMOD 3 ^ (k + 2)] := by
  obtain ⟨r, s, hshift, hr, hs⟩ := normalized_shifts hw ht hu k
  rw [hshift]
  convert (hr.mul_right (w (n + 1))).add (hs.mul_right (w n)) using 1
  ring

private theorem normalized_period {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n) {t u : ℤ}
    (ht : a ^ 2 + b = 3 * t) (hu : a * b = 1 + 3 * u) (k n : ℕ) :
    w (n + 3 ^ (k + 1)) ≡ w n [ZMOD 3 ^ (k + 1)] := by
  have h := (normalized_lift hw ht hu k n).of_dvd
    (pow_dvd_pow 3 (by omega : k + 1 ≤ k + 2))
  exact h.trans (Int.modEq_iff_dvd.mpr ⟨-(t * w (n + 1) + u * w n), by ring⟩)

private theorem normalized_affine {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n)
    (ha : a ≡ 2 [ZMOD 3]) (hb : b ≡ 2 [ZMOD 3]) (n : ℕ) :
    w n ≡ w 0 + n * (w 1 - w 0) [ZMOD 3] := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (normalized_difference hw ha hb n).add ih
    convert h using 1 <;> push_cast <;> ring

private theorem normalized_lift_multiple {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n) {t u : ℤ}
    (ht : a ^ 2 + b = 3 * t) (hu : a * b = 1 + 3 * u) (k n j : ℕ) :
    w (n + j * 3 ^ (k + 1)) ≡
      w n + j * 3 ^ (k + 1) * (t * w (n + 1) + u * w n) [ZMOD 3 ^ (k + 2)] := by
  let q := 3 ^ (k + 1)
  let B := fun n => t * w (n + 1) + u * w n
  have hper : Function.Periodic (fun n => w n % 3) q := by
    intro n
    exact (normalized_period hw ht hu k n).of_dvd (dvd_pow_self 3 (by omega))
  induction j with
  | zero => simp
  | succ j ih =>
    have h0 : w (n + j * q) ≡ w n [ZMOD 3] := by
      simpa [Int.ModEq, Nat.mul_comm] using hper.nat_mul j n
    have h1 : w (n + j * q + 1) ≡ w (n + 1) [ZMOD 3] := by
      simpa [Int.ModEq, Nat.add_right_comm, Nat.mul_comm] using hper.nat_mul j (n + 1)
    have hB : B (n + j * q) ≡ B n [ZMOD 3] := (h1.mul_left t).add (h0.mul_left u)
    have hB' : (q : ℤ) * B (n + j * q) ≡ q * B n [ZMOD 3 ^ (k + 2)] := by
      simpa [q, pow_succ, mul_comm] using hB.mul_left' (c := (q : ℤ))
    have h := (normalized_lift hw ht hu k (n + j * q)).trans (ih.add hB')
    convert h using 1 <;> simp only [q, B, Nat.succ_mul, Nat.cast_add,
      Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] <;> ring_nf

private theorem normalized_injective {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n)
    (ha : a ≡ 2 [ZMOD 3]) (hb : b ≡ 2 [ZMOD 3])
    (hi : ¬ w 0 ≡ w 1 [ZMOD 3]) {t u : ℤ}
    (ht : a ^ 2 + b = 3 * t) (hu : a * b = 1 + 3 * u)
    (ht3 : ¬ (3 : ℤ) ∣ t) (htu : (3 : ℤ) ∣ t + u) (k : ℕ) :
    ∀ i j : ℕ, i < 3 ^ (k + 1) → j < 3 ^ (k + 1) →
      w i ≡ w j [ZMOD 3 ^ (k + 1)] → i = j := by
  induction k with
  | zero =>
    intro i j hi' hj' hij
    have hd : ((w 1 - w 0 : ℤ) : ZMod 3) ≠ 0 := by
      intro h
      exact hi (Int.modEq_iff_dvd.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h))
    have hx := (ZMod.intCast_eq_intCast_iff _ _ 3).mpr
      ((normalized_affine hw ha hb i).symm.trans (hij.trans (normalized_affine hw ha hb j)))
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hx
    have he : (i : ZMod 3) = j := mul_right_cancel₀ hd (add_left_cancel hx)
    have hv := congrArg ZMod.val he
    simpa [Nat.mod_eq_of_lt (show i < 3 by simpa using hi'),
      Nat.mod_eq_of_lt (show j < 3 by simpa using hj')] using hv
  | succ k ih =>
    intro i j hi' hj' hij
    let q := 3 ^ (k + 1)
    have hq : 0 < q := pow_pos (by decide) _
    have hper : Function.Periodic (fun n => w n % (q : ℤ)) q := normalized_period hw ht hu k
    have him : w (i % q) ≡ w i [ZMOD q] := hper.map_mod_nat i
    have hjm : w (j % q) ≡ w j [ZMOD q] := hper.map_mod_nat j
    have hmod : i % q = j % q := ih _ _ (Nat.mod_lt _ hq) (Nat.mod_lt _ hq)
      (him.trans ((hij.of_dvd (by simpa [q] using
        (pow_dvd_pow (3 : ℤ) (by omega : k + 1 ≤ k + 1 + 1)))).trans hjm.symm))
    let B := t * w (i % q + 1) + u * w (i % q)
    have hB : ¬ (3 : ℤ) ∣ B := normalized_increment hw ha hb hi ht3 htu _
    have hl (x : ℕ) : w (x % q + x / q * q) ≡
        w (x % q) + (x / q : ℕ) * q *
          (t * w (x % q + 1) + u * w (x % q)) [ZMOD 3 ^ (k + 2)] :=
      normalized_lift_multiple hw ht hu k (x % q) (x / q)
    have hli := hl i
    have hlj := hl j
    rw [Nat.mul_comm (i / q) q, Nat.mod_add_div] at hli
    rw [Nat.mul_comm (j / q) q, Nat.mod_add_div] at hlj
    have hij' : w i ≡ w j [ZMOD 3 ^ (k + 2)] := by simpa [Nat.add_assoc] using hij
    have hx' := hli.symm.trans (hij'.trans hlj)
    rw [← hmod] at hx'
    have hd : (3 : ℤ) * q ∣ (q : ℤ) * (((j / q : ℕ) : ℤ) - (i / q : ℕ)) * B := by
      convert hx'.dvd using 1 <;>
        simp only [q, B, pow_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] <;> ring
    have hd' : (3 : ℤ) ∣ (((j / q : ℕ) : ℤ) - (i / q : ℕ)) * B := by
      obtain ⟨z, hz⟩ := hd
      refine ⟨z, ?_⟩
      apply mul_left_cancel₀ (show (q : ℤ) ≠ 0 by exact_mod_cast hq.ne')
      linear_combination hz
    have hd'' := ((Int.prime_three.dvd_mul).mp hd').resolve_right hB
    have hqi : i / q < 3 := (Nat.div_lt_iff_lt_mul hq).mpr (by
      simpa [q, pow_succ, mul_comm] using hi')
    have hqj : j / q < 3 := (Nat.div_lt_iff_lt_mul hq).mpr (by
      simpa [q, pow_succ, mul_comm] using hj')
    have he : j / q = i / q := by
      have hh := Int.modEq_iff_dvd.mpr hd''
      change ((i / q : ℕ) : ℤ) % 3 = ((j / q : ℕ) : ℤ) % 3 at hh
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hqi),
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hqj)] at hh
      exact_mod_cast hh.symm
    rw [← Nat.mod_add_div i q, ← Nat.mod_add_div j q, hmod, he]

private theorem normalized_results {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n)
    (ha : a ≡ 2 [ZMOD 3]) (hb : b ≡ 2 [ZMOD 3])
    (hi : ¬ w 0 ≡ w 1 [ZMOD 3]) (h9 : ¬ a ^ 2 + 4 * b ≡ 6 [ZMOD 9]) (k : ℕ) :
    IsUniformlyDistributedMod w (3 ^ (k + 1)) ∧
      recurrencePeriodMod w (3 ^ (k + 1)) = 3 ^ (k + 1) ∧
      Function.Bijective (fun i : Fin (3 ^ (k + 1)) => (w i : ZMod (3 ^ (k + 1)))) := by
  classical
  obtain ⟨t, u, ht, hu, ht3, htu⟩ := normalized_coefficients ha hb h9
  let m := 3 ^ (k + 1)
  have hm : 0 < m := pow_pos (by decide) _
  have hper : Function.Periodic (fun n => w n % (m : ℤ)) m := normalized_period hw ht hu k
  have hinj := normalized_injective hw ha hb hi ht hu ht3 htu k
  have hbij : Function.Bijective (fun i : Fin m => (w i : ZMod m)) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro i j h
      apply Fin.ext
      exact hinj i j i.isLt j.isLt ((ZMod.intCast_eq_intCast_iff _ _ _).mp h)
    · simp [m]
  have hleast := recurrencePeriodMod_isLeast (w := w) ⟨m, hm, hper⟩
  have hl : recurrencePeriodMod w m = m := by
    have hle := hleast.2 ⟨hm, hper⟩
    have hpos := hleast.1.1
    by_contra hne
    have hlt : recurrencePeriodMod w m < m := by omega
    have hz := hinj _ _ hm hlt (by simpa [m] using (hleast.1.2 0).symm)
    omega
  have hc (x : ℤ) : residueCount w m m x = 1 := by
    rw [residueCount_eq_card_filter, Finset.card_eq_one_iff_existsUnique]
    obtain ⟨i, hi'⟩ := hbij.2 (x : ZMod m)
    have hix := (ZMod.intCast_eq_intCast_iff _ _ _).mp hi'
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, hix⟩, ?_⟩
    intro j hj
    obtain ⟨hj', hjx⟩ := Finset.mem_filter.mp hj
    exact hinj j i (Finset.mem_range.mp hj') i.isLt (hjx.trans hix.symm)
  refine ⟨?_, hl, hbij⟩
  rw [isUniformlyDistributedMod_iff, hl]
  exact ⟨hm, fun x => by rw [hc, mul_one]⟩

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
private theorem period_least {w : ℕ → ℤ} {m : ℕ}
    (h : 0 < recurrencePeriodMod w m) :
    IsLeast {l | 0 < l ∧ ∀ n, w (n + l) ≡ w n [ZMOD m]} (recurrencePeriodMod w m) := by
  apply recurrencePeriodMod_isLeast
  by_contra hn
  have he : {l | 0 < l ∧ ∀ n, w (n + l) ≡ w n [ZMOD m]} = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp hn
  simp [recurrencePeriodMod, he] at h

private theorem uniform_from_period {w : ℕ → ℤ} {m L : ℕ}
    (hL : 0 < L) (hp : Function.Periodic (fun n => w n % (m : ℤ)) L)
    (hc : ∀ x, m * residueCount w m L x = L) : IsUniformlyDistributedMod w m := by
  have hl := recurrencePeriodMod_isLeast (w := w) ⟨L, hL, hp⟩
  refine ⟨hl.1.1, fun x => ?_⟩
  have h := residueCount_mul hp (recurrencePeriodMod w m) x
  rw [mul_comm L, residueCount_mul hl.1.2 L] at h
  have he := congrArg (fun z => m * z) h
  have he' : L * (m * residueCount w m (recurrencePeriodMod w m) x) =
      L * recurrencePeriodMod w m := by
    calc
      _ = recurrencePeriodMod w m * (m * residueCount w m L x) := by nlinarith [he]
      _ = _ := by rw [hc]; ring
  exact Nat.eq_of_mul_eq_mul_left hL he' 

private theorem identity_count {d : ℕ} (hd : 0 < d) (x : ℤ) :
    residueCount (fun n => n) d d x = 1 := by
  classical
  rw [residueCount_eq_card_filter, Finset.card_eq_one_iff_existsUnique]
  let r := (x % (d : ℤ)).toNat
  have hnonneg : 0 ≤ x % (d : ℤ) := Int.emod_nonneg _ (by omega)
  have hr : (r : ℤ) = x % (d : ℤ) := Int.toNat_of_nonneg hnonneg
  have hlt : r < d := by
    have hh := Int.emod_lt_of_pos x (show (0 : ℤ) < d by exact_mod_cast hd)
    rw [← hr] at hh
    exact_mod_cast hh
  have hx : (r : ℤ) ≡ x [ZMOD d] := by
    change (r : ℤ) % d = x % d
    rw [hr, Int.emod_emod]
  refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hx⟩, ?_⟩
  intro j hj
  obtain ⟨hj, he⟩ := Finset.mem_filter.mp hj
  change (j : ℤ) % d = x % d at he
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast Finset.mem_range.mp hj), ← hr] at he
  exact_mod_cast he

private theorem projected_count {w : ℕ → ℤ} {M L d : ℕ}
    (hM : 0 < M) (hd0 : 0 < d) (hd : d ∣ M) (hcount : ∀ x : ℤ, M * residueCount w M L x = L)
    (x : ℤ) : M * residueCount w d L x = (M / d) * L := by
  classical
  let t : Finset ℕ := (Finset.range M).filter (fun r : ℕ => (r : ℤ) ≡ x [ZMOD d])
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
  have hfilter : ((Finset.range L).filter fun n => f n ∈ t).card = residueCount w d L x := by
    rw [residueCount_eq_card_filter]
    congr 1
    ext n
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    simp only [t, Finset.mem_filter, Finset.mem_range, hlt, true_and]
    have hh := (hmod n).of_dvd (by exact_mod_cast hd : (d : ℤ) ∣ (M : ℤ))
    exact ⟨hh.trans, fun h => hh.symm.trans h⟩
  have ht : t.card = M / d := by
    change residueCount (fun n => n) d M x = M / d
    obtain ⟨q, hq⟩ := hd
    have hp : Function.Periodic (fun n : ℕ => (n : ℤ) % (d : ℤ)) d := by
      intro n
      simp
    rw [hq, residueCount_mul hp, identity_count hd0, mul_one, Nat.mul_div_right _ hd0]
  calc
    M * residueCount w d L x = M * ∑ r ∈ t, residueCount w M L r := by
      rw [← hfilter, ← hsum]
      congr 1
      exact Finset.sum_congr rfl hfiber
    _ = ∑ r ∈ t, M * residueCount w M L r := Finset.mul_sum ..
    _ = t.card * L := Finset.sum_const_nat (fun r _ => hcount r)
    _ = (M / d) * L := by rw [ht]

private theorem uniform_of_dvd {w : ℕ → ℤ} {M d : ℕ}
    (hM : 0 < M) (hd0 : 0 < d) (hd : d ∣ M) (hu : IsUniformlyDistributedMod w M) :
    IsUniformlyDistributedMod w d := by
  let L := recurrencePeriodMod w M
  have hL : 0 < L := hu.1
  have hp : Function.Periodic (fun n => w n % (d : ℤ)) L := by
    intro n
    exact ((period_least hu.1).1.2 n).of_dvd (by exact_mod_cast hd)
  have hl := recurrencePeriodMod_isLeast (w := w) ⟨L, hL, hp⟩
  let l := recurrencePeriodMod w d
  have hq : 0 < M / d := Nat.div_pos (Nat.le_of_dvd hM hd) hd0
  have hMd : M = d * (M / d) := (Nat.mul_div_cancel' hd).symm
  refine ⟨hl.1.1, fun x => ?_⟩
  have h := residueCount_mul hp l x
  rw [mul_comm L, residueCount_mul hl.1.2 L] at h
  have he := congrArg (fun z => M * z) h
  have hc := projected_count hM hd0 hd hu.2 x
  have he' : L * (M * residueCount w d l x) = L * (l * (M / d)) := by
    calc
      L * (M * residueCount w d l x) = l * (M * residueCount w d L x) := by
        nlinarith [he]
      _ = L * (l * (M / d)) := by rw [hc]; ring
  have he'' := Nat.eq_of_mul_eq_mul_left hL he'
  conv_lhs at he'' => rw [hMd]
  have hcancel : (M / d) * (d * residueCount w d l x) = (M / d) * l := by
    nlinarith [he'']
  exact Nat.eq_of_mul_eq_mul_left hq hcancel

private theorem necessary_nine {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n)
    (hb : ¬ (3 : ℤ) ∣ b) (hud : IsUniformlyDistributedMod w 9) :
    ¬ a ^ 2 + 4 * b ≡ 6 [ZMOD 9] := by
  intro hD
  have hb9 : (b : ZMod 9) = 1 ∨ (b : ZMod 9) = 2 ∨ (b : ZMod 9) = 4 ∨
      (b : ZMod 9) = 5 ∨ (b : ZMod 9) = 7 ∨ (b : ZMod 9) = 8 := by
    have hn : b % 3 ≠ 0 := fun h => hb (Int.dvd_iff_emod_eq_zero.mpr h)
    have hh : b % 9 = 1 ∨ b % 9 = 2 ∨ b % 9 = 4 ∨ b % 9 = 5 ∨
        b % 9 = 7 ∨ b % 9 = 8 := by omega
    change b % 9 = 1 % 9 ∨ b % 9 = 2 % 9 ∨ b % 9 = 4 % 9 ∨
      b % 9 = 5 % 9 ∨ b % 9 = 7 % 9 ∨ b % 9 = 8 % 9 at hh
    rcases hh with h | h | h | h | h | h
    · exact Or.inl ((ZMod.intCast_eq_intCast_iff b 1 9).mpr h)
    · exact Or.inr (Or.inl ((ZMod.intCast_eq_intCast_iff b 2 9).mpr h))
    · exact Or.inr (Or.inr (Or.inl ((ZMod.intCast_eq_intCast_iff b 4 9).mpr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((ZMod.intCast_eq_intCast_iff b 5 9).mpr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((ZMod.intCast_eq_intCast_iff b 7 9).mpr h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((ZMod.intCast_eq_intCast_iff b 8 9).mpr h)))))
  have hf : ∀ a b : ZMod 9,
      (b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 5 ∨ b = 7 ∨ b = 8) →
      a ^ 2 + 4 * b = 6 → a ^ 2 + b = 0 ∧ (a * b) ^ 2 = 1 := by decide +kernel
  have hD9 : (a : ZMod 9) ^ 2 + 4 * (b : ZMod 9) = 6 := by
    simpa using (ZMod.intCast_eq_intCast_iff _ _ 9).mpr hD
  obtain ⟨hr, hs⟩ := hf a b hb9 hD9
  have hrec (n : ℕ) : (w (n + 3) : ZMod 9) =
      ((a : ZMod 9) ^ 2 + b) * w (n + 1) + (a : ZMod 9) * b * w n := by
    have hn : n + 3 = (n + 1) + 2 := by omega
    rw [hn, hw, hw]
    push_cast
    ring
  have hshift (n : ℕ) : (w (n + 3) : ZMod 9) = (a : ZMod 9) * b * w n := by
    rw [hrec, hr, zero_mul, zero_add]
  have hp : Function.Periodic (fun n => w n % 9) 6 := by
    intro n
    apply (ZMod.intCast_eq_intCast_iff _ _ 9).mp
    rw [show n + 6 = (n + 3) + 3 by omega, hshift, hshift, ← mul_assoc, ← pow_two, hs, one_mul]
  have hl := recurrencePeriodMod_isLeast (w := w) (m := 9) ⟨6, by decide, hp⟩
  have hle := hl.2 ⟨by decide, hp⟩
  have hc : 9 * residueCount w 9 (recurrencePeriodMod w 9) 0 = recurrencePeriodMod w 9 := hud.2 0
  have hpos : 0 < recurrencePeriodMod w 9 := hud.1
  omega

private def signedSequence (s : ℤ) (w : ℕ → ℤ) (n : ℕ) : ℤ := s ^ n * w n

private theorem sign_square {s : ℤ} (hs : s = 1 ∨ s = -1) (n : ℕ) : s ^ n * s ^ n = 1 := by
  rw [← mul_pow]
  rcases hs with rfl | rfl <;> norm_num

private theorem signed_recurrence {a b s : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n) (hs : s = 1 ∨ s = -1) (n : ℕ) :
    signedSequence s w (n + 2) = (s * a) * signedSequence s w (n + 1) +
      b * signedSequence s w n := by
  have hss : s ^ 2 = 1 := by simpa [pow_two] using sign_square hs 1
  simp only [signedSequence, hw, pow_add, pow_one, hss]
  calc
    s ^ n * 1 * (a * w (n + 1) + b * w n) =
        s * a * (s ^ n * s * w (n + 1)) + b * (s ^ n * w n) := by
      linear_combination -(s ^ n * a * w (n + 1)) * hss

private theorem signed_transport {s : ℤ} {w : ℕ → ℤ} {m : ℕ}
    (hs : s = 1 ∨ s = -1) (hm : 0 < m) (hm2 : Nat.Coprime 2 m)
    (hp : Function.Periodic (fun n => signedSequence s w n % (m : ℤ)) m)
    (hb : Function.Bijective (fun i : Fin m => (signedSequence s w i : ZMod m))) :
    IsUniformlyDistributedMod w m ∧ recurrenceRestrictedPeriodMod w m = m ∧
      recurrencePeriodMod w m ≤ 2 * m ∧ (s = 1 → recurrencePeriodMod w m ≤ m) := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  let v := signedSequence s w
  have hv : Function.Periodic (fun n => (v n : ZMod m)) m := by
    intro n
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hp n)
  have hsq (n : ℕ) : (s : ZMod m) ^ n * (s : ZMod m) ^ n = 1 := by
    have h := congrArg (fun z : ℤ => (z : ZMod m)) (sign_square hs n)
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_one] using h
  have hss : (s : ZMod m) ^ 2 = 1 := by simpa [pow_two] using hsq 1
  have hrepr (n : ℕ) : (w n : ZMod m) = (s : ZMod m) ^ n * v n := by
    simp only [v, signedSequence, Int.cast_mul, Int.cast_pow]
    rw [← mul_assoc, hsq, one_mul]
  have hshift (n : ℕ) : w (n + m) ≡ s ^ m * w n [ZMOD m] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    have hvn : (v (n + m) : ZMod m) = v n := hv n
    rw [hrepr, hvn, Int.cast_mul, Int.cast_pow, hrepr n, pow_add]
    ring
  have hperiod : Function.Periodic (fun n => w n % (m : ℤ)) (2 * m) := by
    intro n
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    have hvn : (v (n + 2 * m) : ZMod m) = v n := by simpa using hv.nat_mul 2 n
    rw [hrepr, hvn, pow_add, pow_mul, hss, one_pow, mul_one, ← hrepr]
  have h2 : IsUnit (2 : ZMod m) := (ZMod.isUnit_iff_coprime 2 m).mpr hm2
  have hpar (j : ℕ) : Function.Bijective (fun i : Fin m => (w (2 * i + j) : ZMod m)) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by simp⟩
    intro i i' he
    change (w (2 * i + j) : ZMod m) = w (2 * i' + j) at he
    have he' : (v (2 * i + j) : ZMod m) = v (2 * i' + j) := by
      rw [hrepr, hrepr, pow_add, pow_add, pow_mul, pow_mul, hss, one_pow, one_mul,
        one_pow, one_mul] at he
      have hh := congrArg (fun z : ZMod m => (s : ZMod m) ^ j * z) he
      simpa only [← mul_assoc, hsq, one_mul] using hh
    have hidx : (2 * i.val + j) % m = (2 * i'.val + j) % m := by
      have hh : (⟨(2 * i.val + j) % m, Nat.mod_lt _ hm⟩ : Fin m) =
          ⟨(2 * i'.val + j) % m, Nat.mod_lt _ hm⟩ := hb.1
        ((hv.map_mod_nat _).trans (he'.trans (hv.map_mod_nat _).symm))
      exact congrArg Fin.val hh
    have hc : (2 : ZMod m) * (i : ℕ) + j = 2 * (i' : ℕ) + j := by
      have hh := congrArg (fun n : ℕ => (n : ZMod m)) hidx
      simpa only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hh
    have hi := h2.mul_right_injective (add_right_cancel hc)
    apply Fin.ext
    have hh := congrArg ZMod.val hi
    simpa [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt i'.isLt] using hh
  have hcount (x : ℤ) : residueCount w m (2 * m) x = 2 := by
    rw [residueCount_eq_card_filter]
    conv_rhs => rw [← Finset.card_range 2]
    apply Finset.card_bij (fun n _ => n % 2)
    · intro n _
      exact Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
    · intro i hi j hj hij
      obtain ⟨hi, hix⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj, hjx⟩ := Finset.mem_filter.mp hj
      have hi' : i / 2 < m := (Nat.div_lt_iff_lt_mul (by decide)).mpr
        (by simpa [mul_comm] using Finset.mem_range.mp hi)
      have hj' : j / 2 < m := (Nat.div_lt_iff_lt_mul (by decide)).mpr
        (by simpa [mul_comm] using Finset.mem_range.mp hj)
      have he : (w (2 * (i / 2) + i % 2) : ZMod m) = w (2 * (j / 2) + i % 2) := by
        rw [Nat.div_add_mod, hij, Nat.div_add_mod]
        exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hix.trans hjx.symm)
      have hh := (hpar (i % 2)).1 (a₁ := ⟨i / 2, hi'⟩) (a₂ := ⟨j / 2, hj'⟩) he
      have hdiv : i / 2 = j / 2 := congrArg Fin.val hh
      omega
    · intro j hj
      have hj' : j < 2 := Finset.mem_range.mp hj
      obtain ⟨i, hi⟩ := (hpar j).2 (x : ZMod m)
      refine ⟨2 * i + j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        (ZMod.intCast_eq_intCast_iff _ _ _).mp hi⟩, ?_⟩
      simp [Nat.add_mod, Nat.mod_eq_of_lt hj']
  have hud : IsUniformlyDistributedMod w m := uniform_from_period (by omega) hperiod
    (fun x => by rw [hcount]; omega)
  have hsbase : IsCoprime s (m : ℤ) := by
    rcases hs with rfl | rfl
    · exact isCoprime_one_left
    · exact isCoprime_one_left.neg_left
  have hsm : IsCoprime (s ^ m) (m : ℤ) := hsbase.pow_left
  have hmem : m ∈ {f | 0 < f ∧ ∃ M : ℤ, IsCoprime M m ∧
      ∀ n, w (n + f) ≡ M * w n [ZMOD m]} := ⟨hm, s ^ m, hsm, hshift⟩
  have hl := Nat.sInf_mem ⟨m, hmem⟩
  change 0 < recurrenceRestrictedPeriodMod w m ∧ ∃ M : ℤ, IsCoprime M m ∧
    ∀ n, w (n + recurrenceRestrictedPeriodMod w m) ≡ M * w n [ZMOD m] at hl
  have hres : recurrenceRestrictedPeriodMod w m = m := by
    have hle := Nat.sInf_le hmem
    obtain ⟨M, _, hM⟩ := hl.2
    obtain ⟨i, hi⟩ := hb.2 0
    change (v i : ZMod m) = 0 at hi
    have hw0 : (w i : ZMod m) = 0 := by rw [hrepr, hi, mul_zero]
    have hz : (v (i + recurrenceRestrictedPeriodMod w m) : ZMod m) = 0 := by
      have hh := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hM i)
      rw [Int.cast_mul, hw0, mul_zero] at hh
      simp only [v, signedSequence, Int.cast_mul, Int.cast_pow, hh, mul_zero]
    have he : (i.val + recurrenceRestrictedPeriodMod w m) % m = i.val := by
      have hh : (⟨(i.val + recurrenceRestrictedPeriodMod w m) % m, Nat.mod_lt _ hm⟩ : Fin m) = i :=
        hb.1 ((hv.map_mod_nat _).trans (hz.trans hi.symm))
      exact congrArg Fin.val hh
    have hmod : i.val + recurrenceRestrictedPeriodMod w m ≡ i.val [MOD m] := by
      change _ % m = _ % m
      simpa [Nat.mod_eq_of_lt i.isLt] using he
    have hd : m ∣ recurrenceRestrictedPeriodMod w m :=
      Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' i.val (by simpa using hmod))
    exact le_antisymm hle (Nat.le_of_dvd hl.1 hd)
  refine ⟨hud, hres, (period_least hud.1).2 ⟨by omega, hperiod⟩, ?_⟩
  intro hs1
  subst s
  exact (period_least hud.1).2 ⟨hm, by simpa [signedSequence, Int.ModEq] using hp⟩

private theorem least_period_dvd {w : ℕ → ℤ} {m ℓ c : ℕ}
    (hℓ : IsLeast {k | 0 < k ∧ ∀ n, w (n + k) ≡ w n [ZMOD m]} ℓ)
    (hc : ∀ n, w (n + c) ≡ w n [ZMOD m]) : ℓ ∣ c := by
  apply Nat.dvd_of_mod_eq_zero
  by_contra hne
  have hper : Function.Periodic (fun n => w n % (m : ℤ)) ℓ := hℓ.1.2
  have hrem (n : ℕ) : w (n + c % ℓ) ≡ w n [ZMOD m] :=
    ((hper.const_add n).map_mod_nat c).trans (hc n)
  exact (Nat.not_le_of_lt (Nat.mod_lt c hℓ.1.1)) (hℓ.2 ⟨Nat.pos_of_ne_zero hne, hrem⟩)

private theorem sufficient_three {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n) {e : ℕ} (he : 1 ≤ e)
    (hb : ¬ (3 : ℤ) ∣ b) (hD : (3 : ℤ) ∣ a ^ 2 + 4 * b)
    (h9 : ¬ a ^ 2 + 4 * b ≡ 6 [ZMOD 9]) (hr : IsRegularMod w 3) :
    IsUniformlyDistributedMod w (3 ^ e) ∧
      recurrenceRestrictedPeriodMod w (3 ^ e) = 3 ^ e ∧
      recurrencePeriodMod w (3 ^ e) = 3 ^ e * (recurrencePeriodMod w 3 / 3) := by
  have hf : ∀ a b : ZMod 3, b ≠ 0 → a ^ 2 + 4 * b = 0 →
      (a = 1 ∨ a = 2) ∧ b = 2 := by decide
  have hb0 : (b : ZMod 3) ≠ 0 := fun h => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have hD0 : (a : ZMod 3) ^ 2 + 4 * (b : ZMod 3) = 0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hD
  obtain ⟨ha0, hb2⟩ := hf a b hb0 hD0
  have hb3 : b ≡ 2 [ZMOD 3] := (ZMod.intCast_eq_intCast_iff _ _ _).mp hb2
  obtain ⟨s, hs, ha⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ s * a ≡ 2 [ZMOD 3] := by
    rcases ha0 with ha1 | ha2
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have h := (ZMod.intCast_eq_intCast_iff a 1 3).mp ha1
      simpa using h.neg.trans (by decide : (-1 : ℤ) ≡ 2 [ZMOD 3])
    · exact ⟨1, Or.inl rfl, by simpa using (ZMod.intCast_eq_intCast_iff a 2 3).mp ha2⟩
  let v := signedSequence s w
  have hvrec : ∀ n, v (n + 2) = (s * a) * v (n + 1) + b * v n := signed_recurrence hw hs
  have hr' : IsRegularMod v 3 := by
    rcases hs with hs | hs <;> simpa [v, signedSequence, hs, IsRegularMod] using hr
  have h9' : ¬ (s * a) ^ 2 + 4 * b ≡ 6 [ZMOD 9] := by
    rcases hs with hs | hs <;> simpa [hs] using h9
  have ha3 : ((s * a : ℤ) : ZMod 3) = 2 := (ZMod.intCast_eq_intCast_iff _ _ _).mpr ha
  have hi : ¬ v 0 ≡ v 1 [ZMOD 3] := by
    intro h
    have h01 := (ZMod.intCast_eq_intCast_iff _ _ _).mpr h
    have hrec := congrArg (fun z : ℤ => (z : ZMod 3)) (hvrec 0)
    simp only [Int.cast_add, Int.cast_mul] at hrec
    have ha3' : (s : ZMod 3) * (a : ZMod 3) = 2 := by simpa using ha3
    change (v 2 : ZMod 3) = (s : ZMod 3) * (a : ZMod 3) * v 1 + (b : ZMod 3) * v 0 at hrec
    rw [ha3', hb2, ← h01] at hrec
    apply (not_isRegularMod_iff_cast_det_eq_zero (w := v) (p := 3)).mpr ?_ hr'
    rw [hrec, ← h01]
    linear_combination (v 0 : ZMod 3) ^ 2 * (ZMod.natCast_self 3)
  have hindex : e - 1 + 1 = e := by omega
  have hn := normalized_results hvrec ha hb3 hi h9' (e - 1)
  rw [hindex] at hn
  have hp : Function.Periodic (fun n => v n % ((3 ^ e : ℕ) : ℤ)) (3 ^ e) := by
    have hh := (period_least hn.1.1).1.2
    rw [hn.2.1] at hh
    exact hh
  have hm : 0 < (3 : ℕ) ^ e := pow_pos (by decide) _
  have hm2 : Nat.Coprime 2 (3 ^ e) := (by decide : Nat.Coprime 2 3).pow_right e
  obtain ⟨hud, hres, hle, hle1⟩ := signed_transport hs hm hm2 hp hn.2.2
  have hu3 := (uniformlyDistributedMod_prime_iff hw hb).1.mpr ⟨hD, hr⟩
  have hE := ((uniformlyDistributedMod_prime_iff hw hb).2 hu3).2.1 (by decide)
  have hmd : 3 ^ e ∣ recurrencePeriodMod w (3 ^ e) := ⟨_, (hud.2 0).symm⟩
  have hlpos : 0 < recurrencePeriodMod w (3 ^ e) := hud.1
  refine ⟨hud, hres, ?_⟩
  rcases hs with hs1 | hsneg
  · have hroot : (a : ZMod 3) * (2 : ZMod 3)⁻¹ = 1 := by
      have ha' : (a : ZMod 3) = 2 := by simpa [hs1] using ha3
      rw [ha']
      exact mul_inv_cancel₀ (by decide)
    have he1 : recurrencePeriodMod w 3 / 3 = 1 := by rw [hE.2, hroot, orderOf_one]
    rw [he1, mul_one]
    exact le_antisymm (hle1 hs1) (Nat.le_of_dvd hlpos hmd)
  · have ha' : -(a : ZMod 3) = 2 := by simpa [hsneg] using ha3
    have hfin : ∀ a : ZMod 3, -a = 2 → a = 1 := by decide
    have hroot : (a : ZMod 3) * (2 : ZMod 3)⁻¹ = 2 := by
      rw [hfin a ha', one_mul]
      apply inv_eq_of_mul_eq_one_left
      decide
    have ho : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
    have he2 : recurrencePeriodMod w 3 / 3 = 2 := by rw [hE.2, hroot, ho]
    have h3dvd : 3 ∣ recurrencePeriodMod w 3 := ⟨_, (hu3.2 0).symm⟩
    have hl3 : recurrencePeriodMod w 3 = 6 := by
      have hh := Nat.mul_div_cancel' h3dvd
      rw [he2] at hh
      exact hh.symm
    have hper3 : ∀ n, w (n + recurrencePeriodMod w (3 ^ e)) ≡ w n [ZMOD 3] := by
      intro n
      exact ((period_least hud.1).1.2 n).of_dvd (by
        exact_mod_cast dvd_pow_self (3 : ℕ) (by omega : e ≠ 0))
    have hd := least_period_dvd (period_least hu3.1) hper3
    rw [hl3] at hd
    have h2d : 2 ∣ recurrencePeriodMod w (3 ^ e) := (by decide : 2 ∣ 6).trans hd
    have hboth := hm2.symm.mul_dvd_of_dvd_of_dvd hmd h2d
    rw [he2]
    exact le_antisymm (by simpa [mul_comm] using hle) (Nat.le_of_dvd hlpos hboth)

end Helpers

/-- **Theorem 2.3 (iii).** For `e ≥ 2` and `3 ∤ b`: `w(a, b)` is uniformly distributed modulo
`3ᵉ` iff `3 ∣ D`, `D ≢ 6 (mod 9)`, and `w` is `3`-regular. In this case `a ≢ 0 (mod 3)`,
`h(3ᵉ) = 3ᵉ`, `E(3) = λ(3)/3 = ord_3(a/2)`, `λ(3ᵉ) = 3ᵉ E(3)`, and `E(3) ∣ 2`.

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Theorem 2.3 (iii) (`integers-2025-A1-thm-2-3`) (not read; unverified). -/
public theorem uniformlyDistributedMod_three_pow_iff
    {a b : ℤ} {w : ℕ → ℤ} (hw : ∀ n : ℕ, w (n + 2) = a * w (n + 1) + b * w n) {e : ℕ} (he : 2 ≤ e)
        (hb : ¬ (3 : ℤ) ∣ b) :
    let E := recurrencePeriodMod w 3 / 3
    (IsUniformlyDistributedMod w (3 ^ e) ↔
        (3 : ℤ) ∣ a ^ 2 + 4 * b ∧ ¬ a ^ 2 + 4 * b ≡ 6 [ZMOD 9] ∧ IsRegularMod w 3) ∧
      (IsUniformlyDistributedMod w (3 ^ e) →
        ¬ (3 : ℤ) ∣ a ∧ recurrenceRestrictedPeriodMod w (3 ^ e) = 3 ^ e ∧
          E = orderOf ((a : ZMod 3) * (2 : ZMod 3)⁻¹) ∧
          recurrencePeriodMod w (3 ^ e) = 3 ^ e * E ∧ E ∣ 2)
    := by
  have hm : 0 < (3 : ℕ) ^ e := pow_pos (by decide) _
  have hd3 : 3 ∣ (3 : ℕ) ^ e := dvd_pow_self 3 (by omega)
  have hd9 : 9 ∣ (3 : ℕ) ^ e := by
    refine ⟨3 ^ (e - 2), ?_⟩
    rw [show e = 2 + (e - 2) by omega, pow_add]
    norm_num
  have necessary (hu : IsUniformlyDistributedMod w (3 ^ e)) :
      (3 : ℤ) ∣ a ^ 2 + 4 * b ∧ ¬ a ^ 2 + 4 * b ≡ 6 [ZMOD 9] ∧ IsRegularMod w 3 := by
    have hu3 := uniform_of_dvd hm (by decide) hd3 hu
    obtain ⟨hD, hr⟩ := (uniformlyDistributedMod_prime_iff hw hb).1.mp hu3
    exact ⟨hD, necessary_nine hw hb (uniform_of_dvd hm (by decide) hd9 hu), hr⟩
  refine ⟨⟨necessary, ?_⟩, ?_⟩
  · rintro ⟨hD, h9, hr⟩
    exact (sufficient_three hw (e := e) (by omega) hb hD h9 hr).1
  · intro hu
    obtain ⟨hD, h9, hr⟩ := necessary hu
    have hu3 := uniform_of_dvd hm (by decide) hd3 hu
    obtain ⟨_, hA, _, hE⟩ := (uniformlyDistributedMod_prime_iff hw hb).2 hu3
    obtain ⟨ha, horder⟩ := hA (by decide)
    have hp := sufficient_three hw (e := e) (by omega) hb hD h9 hr
    exact ⟨ha, hp.2.1, horder, hp.2.2, hE⟩


end

end MetaMathlibExt
