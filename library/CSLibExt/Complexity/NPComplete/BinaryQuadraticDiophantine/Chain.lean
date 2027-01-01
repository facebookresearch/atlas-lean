/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BinaryQuadraticDiophantine.Scale
import Mathlib.Algebra.Ring.GeomSum

/-!
# Congruences and exact division in quadratic certificates

The modulus before a scaled squaring contains the entire denominator of that squaring, in
addition to the modulus needed afterwards. This is what permits lifting each transition to an
identity of integral quadratic numbers, even if the moduli and denominators have common factors.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BinaryQuadraticDiophantine

open Zsqrtd

/-- A modulus, two residues, an exact norm and the scaling data for the incoming edge. -/
structure Row where
  m : ℤ
  u : ℤ
  r : ℤ
  n : ℤ
  q : ℤ
  a : ℤ
  b : ℤ

/-- The representative of a row at discriminant `D`. -/
def Row.rep (s : Row) (D : ℤ) : ℤ√D := ⟨s.u, s.r⟩

/-- The multiplier of the incoming edge. -/
def Row.factor (s : Row) (D : ℤ) : ℤ√D := ⟨s.a, s.b⟩

/-- A bound on every field of a row, including both multiplier coordinates. -/
def Row.Bounded (s : Row) (K : ℤ) : Prop :=
  |s.m| ≤ K ∧ |s.u| ≤ K ∧ |s.r| ≤ K ∧ |s.n| ≤ K ∧ |s.q| ≤ K ∧ |s.a| ≤ K ∧ |s.b| ≤ K

/-- A row with a fully specified large representative for the start of the chain. -/
def Start (B : ℕ) (D : ℤ) (s : Row) : Prop :=
  0 < s.m ∧ (s.rep D).norm = s.n ∧ (B : ℝ) ^ 12 ≤ value (s.rep D)

/-- The local checks for one scaled squaring or a copy of the preceding row. -/
def Step (B : ℕ) (D : ℤ) (s t : Row) : Prop :=
  (s.m = t.m ∧ s.n = t.n ∧ Matches t.m (s.rep D) (t.rep D)) ∨
  (0 < t.m ∧ 0 < t.q ∧ s.m = t.q * t.m ∧
    Matches s.m ((s.rep D) ^ 2 * t.factor D) ((t.q : ℤ√D) * t.rep D) ∧
    s.n ^ 2 * (t.factor D).norm = t.q ^ 2 * t.n ∧
    (t.q : ℝ) ≤ (B : ℝ) ^ 12 * value (t.factor D))

/-- A chain is checked on the zip of its two overlapping sublists. -/
def Path (B : ℕ) (D : ℤ) (s : Row) (xs : List Row) (t : Row) : Prop :=
  ∀ p ∈ (s :: xs).zip (xs ++ [t]), Step B D p.1 p.2

variable {D : ℤ} {B : ℕ} {s t : Row}

private def Realizes (B : ℕ) (D : ℤ) (s : Row) : Prop :=
  ∃ v : ℤ√D, Matches s.m v (s.rep D) ∧ v.norm = s.n ∧ (B : ℝ) ^ 12 ≤ value v

private theorem lift_step (hD : 0 < D) (hB : 100 ≤ B) (h : Step B D s t)
    (hs : Realizes B D s) : Realizes B D t := by
  obtain ⟨v, hv, hn, hl⟩ := hs
  rcases h with ⟨hm, he, hd⟩ | ⟨_, hq, hm, hc, he, hg⟩
  · rw [hm] at hv
    refine ⟨v, ?_, hn.trans he, hl⟩
    unfold Matches at *
    simpa using dvd_add hv hd
  have hd : (s.m : ℤ√D) ∣ v ^ 2 * t.factor D - (t.q : ℤ√D) * t.rep D := by
    have h₁ := dvd_mul_of_dvd_left (dvd_trans hv (sub_dvd_pow_sub_pow v (s.rep D) 2)) (t.factor D)
    rw [sub_mul] at h₁
    simpa using dvd_add h₁ hc
  -- The difference is a multiple of the product, not just of the new modulus.
  rw [hm, Int.cast_mul] at hd
  obtain ⟨k, hk⟩ := hd
  let w := t.rep D + (t.m : ℤ√D) * k
  have hw : v ^ 2 * t.factor D = (t.q : ℤ√D) * w := by
    rw [sub_eq_iff_eq_add.mp hk, add_comm, mul_assoc, ← mul_add]
  refine ⟨w, ⟨k, add_sub_cancel_left _ _⟩, ?_, ?_⟩
  · have hnorm := congrArg Zsqrtd.norm hw
    rw [pow_two, norm_mul, norm_mul, hn, norm_mul, norm_intCast, ← pow_two, ← pow_two, he] at hnorm
    exact (mul_left_cancel₀ (pow_ne_zero 2 hq.ne') hnorm).symm
  · have hval := congrArg (toReal hD.le) hw
    rw [map_mul, map_pow, map_mul, map_intCast, ← value_eq, ← value_eq, ← value_eq] at hval
    have hq' : (0 : ℝ) < t.q := by exact_mod_cast hq
    have hb : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
    have hL : (0 : ℝ) < (B : ℝ) ^ 12 := by positivity
    have hf := pos_of_mul_pos_right (hq'.trans_le hg) hL.le
    have hz := hL.trans_le hl
    apply hl.trans
    apply le_of_mul_le_mul_left _ hq'
    rw [← hval, pow_two, mul_assoc, mul_comm _ (value v)]
    exact mul_le_mul_of_nonneg_left (hg.trans (mul_le_mul_of_nonneg_right hl hf.le)) hz.le

/-- For `D > 0` and `B ≥ 100`, a checked path from a valid start has an integral endpoint
matching the last residue and norm, with real value at least `B^12`. -/
theorem lift_path (hD : 0 < D) (hB : 100 ≤ B) {xs : List Row}
    (hs : Start B D s) (h : Path B D s xs t) :
    ∃ v : ℤ√D, Matches t.m v (t.rep D) ∧ v.norm = t.n ∧ (B : ℝ) ^ 12 ≤ value v := by
  have h₀ : Realizes B D s := ⟨s.rep D, by simp [Matches], hs.2⟩
  clear hs
  induction xs generalizing s with
  | nil => exact lift_step hD hB (h (s,t) (by simp)) h₀
  | cons r rs ih =>
    apply ih (s := r)
    · exact fun p hp => h p (by simp only [List.cons_append, List.zip_cons_cons]; exact .tail _ hp)
    · exact lift_step hD hB (h (s,r) (by simp)) h₀

/-- A checked path from a valid start to modulus `M` and norm `N`, with at most `k` interior
rows and all fields bounded in absolute value by `B^(2k + 25) M`. -/
def Trace (B : ℕ) (D M N : ℤ) (k : ℕ) (t : Row) : Prop :=
  ∃ s xs, Start B D s ∧ Path B D s xs t ∧ t.m = M ∧ t.n = N ∧ xs.length ≤ k ∧
    ∀ r ∈ s :: t :: xs, r.Bounded ((B : ℤ) ^ (2 * k + 25) * M)

private theorem predecessor (h : ScaleBound B D) {w : ℤ√D} (hw : Large B w)
    (hh : (B : ℝ) ^ 24 ≤ value w) :
    ∃ v δ : ℤ√D, ∃ q : ℤ, Large B v ∧ value v ≤ 2 * B * Real.sqrt (value w) ∧
      0 < q ∧ q ≤ (B : ℤ) ^ 2 ∧ |δ.re| ≤ (B : ℤ) ^ 6 ∧ |δ.im| ≤ (B : ℤ) ^ 6 ∧
      v ^ 2 * δ = q * w ∧ (q : ℝ) ≤ (B : ℝ) ^ 12 * value δ := by
  have hb : (100 : ℝ) ≤ B := by exact_mod_cast h.1
  have hb1 : (1 : ℝ) ≤ B := by linarith
  have hD := h.2.1
  have hl : (1 : ℝ) ≤ (B : ℝ) ^ 12 := one_le_pow₀ hb1
  have hw1 := hl.trans hw.2.2
  have hw0 : 0 < value w := zero_lt_one.trans_le hw1
  have hs := Real.one_le_sqrt.mpr hw1
  have hn : 0 < ⌈Real.sqrt (value w)⌉₊ := Nat.ceil_pos.mpr (zero_lt_one.trans_le hs)
  obtain ⟨v, hvn, hvb, hlo, hhi⟩ := exists_scale h hn
  have hmin := (Nat.le_ceil _).trans hlo
  have hmax : value v ≤ 2 * B * Real.sqrt (value w) := by
    have hu := Nat.ceil_lt_add_one (Real.sqrt_nonneg (value w))
    nlinarith only [hhi, mul_le_mul_of_nonneg_left (show (⌈Real.sqrt (value w)⌉₊ : ℝ) ≤
      2 * Real.sqrt (value w) by linarith only [hu, hs]) (Nat.cast_nonneg (α := ℝ) B)]
  have hv : Large B v := by
    refine ⟨hvn, hvb, le_trans ?_ hmin⟩
    rw [Real.le_sqrt (by positivity) hw0.le, ← pow_mul]
    exact hh
  have hs₁ : value w ≤ value v ^ 2 := (Real.sqrt_le_left (by linarith)).mp hmin
  have hs₂ : value v ^ 2 ≤ 4 * (B : ℝ) ^ 2 * value w := by
    calc
      _ ≤ (2 * B * Real.sqrt (value w)) ^ 2 := pow_le_pow_left₀ (by linarith) hmax _
      _ = _ := by rw [mul_pow, Real.sq_sqrt hw0.le]; ring
  let q := v.norm ^ 2
  let δ := w * star v ^ 2
  have hq : 0 < q := sq_pos_of_ne_zero hvn
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hqB : q ≤ (B : ℤ) ^ 2 := by simpa [q] using pow_le_pow_left₀ (abs_nonneg _) hvb 2
  have he : v ^ 2 * δ = (q : ℤ√D) * w := by
    unfold δ q
    rw [Int.cast_pow, norm_eq_mul_conj]
    ring
  have he' := congrArg (toReal hD.le) he
  rw [map_mul, map_mul _ (q : ℤ√D) w, map_pow, map_intCast, ← value_eq, ← value_eq,
    ← value_eq] at he'
  have hd : 0 < value δ := pos_of_mul_pos_right (by rw [he']; exact mul_pos hq' hw0 :
    0 < value v ^ 2 * value δ) (sq_nonneg _)
  have hdq : value δ ≤ q := by
    apply le_of_mul_le_mul_left _ hw0
    exact (mul_le_mul_of_nonneg_right hs₁ hd.le).trans (by rw [he', mul_comm])
  have h4 : (4 : ℝ) ≤ B := by linarith
  have hg : (q : ℝ) ≤ (B : ℝ) ^ 12 * value δ := by
    apply le_of_mul_le_mul_right _ hw0
    rw [← he']
    calc
      _ ≤ (4 * (B : ℝ) ^ 2 * value w) * value δ := mul_le_mul_of_nonneg_right hs₂ hd.le
      _ = (4 * (B : ℝ) ^ 2 * value δ) * value w := by ring
      _ ≤ _ := by
        gcongr
        calc
          _ ≤ (B : ℝ) * B ^ 2 := by gcongr
          _ = (B : ℝ) ^ 3 := by ring
          _ ≤ _ := pow_le_pow_right₀ hb1 (by decide)
  have hn' : value w * |value (star w)| ≤ B := by
    have h₀ : |(w.norm : ℝ)| ≤ B := by exact_mod_cast hw.2.1
    rwa [← value_prod hD.le, abs_mul, abs_of_pos hw0] at h₀
  have hc : |value (star δ)| ≤ (B : ℝ) ^ 6 := by
    rw [show star δ = star w * v ^ 2 by simp [δ, mul_comm], value_eq hD.le, map_mul,
      map_pow, ← value_eq, ← value_eq, abs_mul, abs_of_nonneg (sq_nonneg (value v))]
    calc
      _ ≤ |value (star w)| * (4 * (B : ℝ) ^ 2 * value w) := by gcongr
      _ = 4 * (B : ℝ) ^ 2 * (value w * |value (star w)|) := by ring
      _ ≤ (B : ℝ) * B ^ 2 * B := by gcongr
      _ = (B : ℝ) ^ 4 := by ring
      _ ≤ _ := pow_le_pow_right₀ hb1 (by decide)
  have hd' : |value δ| ≤ (B : ℝ) ^ 6 := by
    rw [abs_of_pos hd]
    exact hdq.trans ((show (q : ℝ) ≤ (B : ℝ) ^ 2 by exact_mod_cast hqB).trans
      (pow_le_pow_right₀ hb1 (by decide)))
  obtain ⟨h₁, h₂⟩ := coords_le hD δ (C := (B : ℤ) ^ 6) (by push_cast; exact hd')
    (by push_cast; exact hc)
  exact ⟨v, δ, q, hv, hmax, hq, hqB, h₁, h₂, he, hg⟩

/-- Under `ScaleBound B D`, if `Large B w` and the real value of `w` is at most `B^(2^k + 6)`,
then for each positive modulus `M` there is a `Trace` with at most `k` interior rows whose
endpoint has the norm of `w` and matches `w` modulo `M`. -/
theorem trace_of_bound (h : ScaleBound B D) {w : ℤ√D} (hw : Large B w)
    {k : ℕ} (hk : value w ≤ (B : ℝ) ^ (2 ^ k + 6)) {M : ℤ} (hM : 0 < M) :
    ∃ t : Row, Trace B D M w.norm k t ∧ Matches M w (t.rep D) := by
  have hb : (100 : ℝ) ≤ B := by exact_mod_cast h.1
  have hb1 : (1 : ℝ) ≤ B := by linarith
  have hbz : (1 : ℤ) ≤ B := by have := h.1; omega
  have hD := h.2.1
  induction k using Nat.strong_induction_on generalizing w M with
  | ind k ih =>
  let K := (B : ℤ) ^ (2 * k + 25) * M
  have hKM : M ≤ K := le_mul_of_one_le_left hM.le (one_le_pow₀ hbz)
  have hK (j : ℕ) (hj : j ≤ 2 * k + 25) : (B : ℤ) ^ j ≤ K :=
    (pow_le_pow_right₀ hbz hj).trans (le_mul_of_one_le_right (by positivity) (by omega))
  have hKB : (B : ℤ) ≤ K := by simpa using hK 1 (by omega)
  have hKN : |w.norm| ≤ K := hw.2.1.trans hKB
  by_cases hsmall : value w ≤ (B : ℝ) ^ 24
  · have h₁ := (one_le_pow₀ hb1 (n := 12)).trans hw.2.2
    have hw' : |value (star w)| ≤ B := by
      have hn : |(w.norm : ℝ)| ≤ B := by exact_mod_cast hw.2.1
      rw [← value_prod hD.le, abs_mul, abs_of_pos (zero_lt_one.trans_le h₁)] at hn
      exact (le_mul_of_one_le_left (abs_nonneg _) h₁).trans hn
    obtain ⟨hu, hr⟩ := coords_le hD w (C := K)
      (by rw [abs_of_pos (zero_lt_one.trans_le h₁)]
          exact hsmall.trans (by exact_mod_cast hK 24 (by omega)))
      (hw'.trans (by exact_mod_cast hKB))
    let s : Row := ⟨M, w.re, w.im, w.norm, 0, 0, 0⟩
    have hm : Matches M w (s.rep D) := by simp [Matches, s, Row.rep]
    refine ⟨s, ⟨s, [], ⟨hM, rfl, hw.2.2⟩, ?_, rfl, rfl, Nat.zero_le _, ?_⟩, hm⟩
    · simp only [Path, List.nil_append, List.zip_cons_cons, List.zip_nil_left,
        List.forall_mem_singleton]
      exact Or.inl ⟨rfl, rfl, hm⟩
    · have hs : s.Bounded K := ⟨by simpa [s, abs_of_pos hM] using hKM, hu, hr, hKN,
        by simp [s]; omega, by simp [s]; omega, by simp [s]; omega⟩
      simpa using hs
  cases k with
  | zero => exact (hsmall (hk.trans (pow_le_pow_right₀ hb1 (by decide)))).elim
  | succ k =>
  obtain ⟨v, δ, q, hv, hu, hq, hqB, hr, hi, he, hg⟩ := predecessor h hw (le_of_not_ge hsmall)
  have hvb : value v ≤ (B : ℝ) ^ (2 ^ k + 6) := by
    have hs : Real.sqrt (value w) ≤ (B : ℝ) ^ (2 ^ k + 3) := by
      rw [Real.sqrt_le_left (by positivity), ← pow_mul, show (2 ^ k + 3) * 2 = 2 ^ (k + 1) + 6 by
        rw [pow_succ]; omega]
      exact hk
    calc
      _ ≤ _ := hu
      _ ≤ (B : ℝ) * B * (B : ℝ) ^ (2 ^ k + 3) := by gcongr; linarith
      _ = (B : ℝ) ^ (2 ^ k + 5) := by rw [← pow_two, ← pow_add]; congr 1; omega
      _ ≤ _ := pow_le_pow_right₀ hb1 (by omega)
  obtain ⟨r, ⟨s, xs, hs, hpath, hm, hn, hlen, hrows⟩, hvres⟩ :=
    ih k (Nat.lt_succ_self _) hv hvb (mul_pos hq hM)
  let t : Row := ⟨M, w.re % M, w.im % M, w.norm, q, δ.re, δ.im⟩
  have ht : Matches M w (t.rep D) := matches_iff.mpr ⟨Int.dvd_self_sub_emod, Int.dvd_self_sub_emod⟩
  have hedge : Step B D r t := by
    refine Or.inr ⟨hM, hq, hm, ?_, ?_, hg⟩
    · rw [hm]
      change Matches (q * M) ((r.rep D) ^ 2 * δ) ((q : ℤ√D) * t.rep D)
      have hmul := dvd_mul_of_dvd_left
        (dvd_trans hvres (sub_dvd_pow_sub_pow v (r.rep D) 2)) δ
      rw [sub_mul, he] at hmul
      have hdiv := mul_dvd_mul_left (q : ℤ√D) ht
      rw [mul_sub, ← Int.cast_mul] at hdiv
      unfold Matches
      simpa using dvd_sub hdiv hmul
    · change r.n ^ 2 * δ.norm = q ^ 2 * w.norm
      rw [hn, pow_two, pow_two]
      have hnorm := congrArg Zsqrtd.norm he
      rwa [pow_two, norm_mul, norm_mul, norm_mul, norm_intCast] at hnorm
  refine ⟨t, ⟨s, xs ++ [r], hs, ?_, rfl, rfl, by simp; omega, ?_⟩, ht⟩
  · have hl : (s :: xs).length = (xs ++ [r]).length := by simp
    unfold Path
    rw [← List.cons_append, List.zip_append hl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.forall_mem_append,
      List.forall_mem_singleton]
    exact ⟨hpath, hedge⟩
  · have hbound : (B : ℤ) ^ (2 * k + 25) * (q * M) ≤ K := by
      calc
        _ ≤ (B : ℤ) ^ (2 * k + 25) * ((B : ℤ) ^ 2 * M) := by gcongr
        _ = K := by rw [← mul_assoc, ← pow_add, show 2 * k + 25 + 2 = 2 * (k + 1) + 25 by omega]
    have hres (x : ℤ) : |x % M| ≤ K := by
      rw [abs_of_nonneg (Int.emod_nonneg _ hM.ne')]
      exact (Int.emod_lt_of_pos _ hM).le.trans hKM
    have hbt : t.Bounded K := ⟨by simpa [t, abs_of_pos hM] using hKM, hres _, hres _, hKN,
      by simpa [t, abs_of_pos hq] using hqB.trans (hK 2 (by omega)),
      hr.trans (hK 6 (by omega)), hi.trans (hK 6 (by omega))⟩
    intro a ha
    by_cases hat : a = t
    · exact hat.symm ▸ hbt
    have ha' : a ∈ s :: r :: xs := by simp at ha ⊢; tauto
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hrows a ha'
    exact ⟨h₁.trans hbound, h₂.trans hbound, h₃.trans hbound, h₄.trans hbound,
      h₅.trans hbound, h₆.trans hbound, h₇.trans hbound⟩

end MetaMathlibExt.Complexity.NPComplete.BinaryQuadraticDiophantine
