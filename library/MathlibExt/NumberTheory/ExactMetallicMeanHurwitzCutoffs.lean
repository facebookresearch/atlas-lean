/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-!
# Exact approximation cutoffs for constant continued-fraction digits
-/

namespace MetallicCutoff
private def U (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | j + 2 => m * U m (j + 1) + U m j

private noncomputable def root (m : ℕ) : ℝ :=
  Real.sqrt ((m : ℝ) ^ 2 + 4)

private noncomputable def alpha (m : ℕ) : ℝ :=
  ((m : ℝ) + root m) / 2

private lemma roots (m : ℕ) (hm : 0 < m) :
    2 < root m ∧
      1 < alpha m ∧ alpha m ^ 2 = m * alpha m + 1 ∧ root m = alpha m + 1 / alpha m := by
  have e := Real.sq_sqrt (show (0 : ℝ) ≤ (m : ℝ) ^ 2 + 4 by positivity)
  have p := Real.sqrt_nonneg ((m : ℝ) ^ 2 + 4)
  have h : (0 : ℝ) < m := by exact_mod_cast hm
  have r : 2 < root m := by dsimp [root]; nlinarith [sq_pos_of_pos h]
  have a : 1 < alpha m := by dsimp [alpha]; linarith
  have q : alpha m ^ 2 = m * alpha m + 1 := by dsimp [alpha, root]; nlinarith
  refine ⟨r, a, q, ?_⟩; field_simp [show alpha m ≠ 0 by linarith]
  have z : root m = 2 * alpha m - m := by dsimp [alpha]; ring
  rw [z]; nlinarith

private lemma posU {m : ℕ} (hm : 0 < m) (k : ℕ) : 0 < U m (k + 1) := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    change 0 < m * U m (k + 1) + U m k
    exact Nat.add_pos_left (Nat.mul_pos hm ih) _

private lemma gcdU (m j : ℕ) : Nat.Coprime (U m (j + 1)) (U m j) := by
  induction j with
  | zero => exact Nat.coprime_one_left _
  | succ k ih =>
    change Nat.Coprime (m * U m (k + 1) + U m k) (U m (k + 1))
    simpa [Nat.Coprime, Nat.gcd_add_mul_right_left] using ih.symm

private lemma stepError (m : ℕ) (hm : 0 < m) (j : ℕ) :
    (U m (j + 1) : ℝ) - alpha m * U m j = (-1 / alpha m) ^ j := by
  obtain ⟨_, a, q, _⟩ := roots m hm
  induction j with
  | zero => simp [U]
  | succ j ih =>
    change ((m * U m (j + 1) + U m j : ℕ) : ℝ) - _ = _; push_cast
    rw [pow_succ, ← ih]; field_simp [show alpha m ≠ 0 by linarith]
    linear_combination -(U m (j + 1) : ℝ) * q

private lemma binet (m : ℕ) (hm : 0 < m) (j : ℕ) :
    root m * U m j = alpha m ^ j - (-1 / alpha m) ^ j := by
  obtain ⟨r, a, q, sep⟩ := roots m hm
  induction j with
  | zero => simp [U]
  | succ j ih =>
    have h := stepError m hm j; rw [pow_succ, pow_succ]
    calc
      root m * (U m (j + 1) : ℝ) = root m * ((-1 / alpha m) ^ j + alpha m * U m j) := by
        rw [← h]; ring
      _ = _ := by
        rw [mul_add, show root m * (alpha m * U m j) = alpha m * (root m * U m j) by ring,
          ih]
        rw [sep]; ring

private lemma scaled (m : ℕ) (hm : 0 < m) (j : ℕ) (hj : 0 < j) :
    root m * (U m j : ℝ) ^ 2 * |alpha m - (U m (j + 1) : ℝ) / U m j| =
      1 - (-1 / (alpha m) ^ 2) ^ j := by
  obtain ⟨r, a, q, sep⟩ := roots m hm
  have n : 0 < U m j := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact posU hm k
  have hp : (0 : ℝ) < U m j := by exact_mod_cast n
  have az : alpha m ≠ 0 := by linarith
  have e : alpha m - (U m (j + 1) : ℝ) / U m j = -((-1 / alpha m) ^ j) / (U m j : ℝ) := by
    field_simp; linear_combination -(stepError m hm j)
  rw [e, abs_div, abs_neg, abs_pow, abs_div, abs_neg, abs_one,
    abs_of_pos (show 0 < alpha m by linarith), abs_of_pos hp]
  have b := binet m hm j; rw [div_pow] at b
  have mulb : root m * (U m j : ℝ) * (alpha m) ^ j = ((alpha m) ^ j) ^ 2 - (-1) ^ j := by
    field_simp [az] at b; linear_combination b
  rw [div_pow, one_pow, div_pow, ← pow_mul, mul_comm 2 j, pow_mul]
  field_simp [az, hp.ne']; linear_combination mulb

private lemma crit (m : ℕ) (hm : 0 < m) (k : ℝ) (ge : root m ≤ k) (j : ℕ) (hj : 0 < j) :
    |alpha m - (U m (j + 1) : ℝ) / U m j| < 1 / (k * (U m j : ℝ) ^ 2) ↔
      ∃ r : ℕ, 0 < r ∧ j = 2 * r ∧ (k - root m) * alpha m ^ (4 * r) < k := by
  have ⟨rp, ap, _, _⟩ := roots m hm; have kp : 0 < k := by linarith
  have rpos : 0 < root m := by linarith
  have apos : 0 < alpha m := by linarith
  have nz : 0 < U m j := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact posU hm l
  have yp : (0 : ℝ) < U m j := by exact_mod_cast nz
  have f := scaled m hm j hj; rw [lt_div_iff₀ (mul_pos kp (sq_pos_of_pos yp))]
  have g :
    |alpha m - (U m (j + 1) : ℝ) / U m j| * (k * (U m j : ℝ) ^ 2) < 1 ↔
      k * (1 - (-1 / alpha m ^ 2) ^ j) < root m :=
    by rw [← f]; convert (mul_lt_mul_iff_right₀ rpos).symm using 2 <;> ring
  rw [g]; rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
  · have jj : j = 2 * r := by omega
    rw [jj]; have p : 0 < alpha m ^ (4 * r) := pow_pos apos _
    have z : (-1 / alpha m ^ 2) ^ (2 * r) = 1 / alpha m ^ (4 * r) := by
      rw [pow_mul]
      rw [show (-1 / alpha m ^ 2) ^ 2 = 1 / alpha m ^ 4 by ring, div_pow, one_pow, ←
        pow_mul]
    rw [z]; constructor
    · intro h; refine ⟨r, by omega, rfl, ?_⟩; field_simp [p.ne'] at h; linarith
    · rintro ⟨l, _, e, h⟩; have : r = l := by omega
      subst l; field_simp [p.ne']; linarith
  · have neg : (-1 / alpha m ^ 2) ^ j < 0 :=
      Odd.pow_neg (show Odd j from ⟨r, hr⟩)
        (div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos apos))
    constructor
    · intro h; exfalso; nlinarith [mul_neg_of_pos_of_neg kp neg]
    · rintro ⟨u, _, e, _⟩; omega

private abbrev Pair :=
  ℤ × ℕ

private def pair (m r : ℕ) : Pair :=
  ((U m (2 * r + 1) : ℤ), U m (2 * r))

private def good (m : ℕ) (k : ℝ) (z : Pair) : Prop :=
  0 < z.2 ∧ Nat.Coprime z.1.natAbs z.2 ∧ |alpha m - z.1 / z.2| < 1 / (k * (z.2 : ℝ) ^ 2)

private def leg (m : ℕ) : Prop :=
  ∀ p : ℤ,
    ∀ q : ℕ,
      0 < q →
        Nat.Coprime p.natAbs q →
          |alpha m - p / q| < 1 / (2 * (q : ℝ) ^ 2) →
            ∃ j : ℕ, 0 < j ∧ p = U m (j + 1) ∧ q = U m j

private lemma cutoff (m : ℕ) (hm : 0 < m) (k : ℝ) (ge : root m ≤ k) (h : leg m)
    (z : Pair) :
    good m k z ↔ ∃ r : ℕ, 0 < r ∧ z = pair m r ∧ (k - root m) * alpha m ^ (4 * r) < k := by
  obtain ⟨rp, _, _, _⟩ := roots m hm; constructor
  · rintro ⟨pos, cop, approx⟩; have qpos : 0 < (z.2 : ℝ) := by exact_mod_cast pos
    have a : 1 / (k * (z.2 : ℝ) ^ 2) ≤ 1 / (2 * (z.2 : ℝ) ^ 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    obtain ⟨j, hj, p, q⟩ := h z.1 z.2 pos cop (approx.trans_le a); rw [p, q] at approx
    push_cast at approx; obtain ⟨r, hr, rfl, v⟩ := (crit m hm k ge j hj).mp approx
    exact ⟨r, hr, Prod.ext p q, v⟩
  · rintro ⟨r, hr, rfl, v⟩; have j : 0 < 2 * r := by omega
    have d : 0 < U m (2 * r) := by
      obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero j.ne'
      rw [e]; exact posU hm n
    refine ⟨d, gcdU m _, ?_⟩
    change |alpha m - ((U m (2 * r + 1) : ℤ) : ℝ) / (U m (2 * r) : ℝ)| < _; push_cast
    exact (crit m hm k ge _ j).mpr ⟨r, hr, rfl, v⟩

private lemma monotonePair (m : ℕ) (hm : 0 < m) : Function.Injective (pair m) := by
  have mono : StrictMono (fun r => U m (2 * r)) := by
    apply strictMono_nat_of_lt_succ
    intro n; change U m (2 * n) < U m (2 * n + 2)
    change U m (2 * n) < m * U m (2 * n + 1) + U m (2 * n)
    have := Nat.mul_pos hm (posU hm (2 * n)); omega
  exact fun _ _ e => mono.injective (congrArg Prod.snd e)

private noncomputable def bound (m : ℕ) (k : ℝ) : ℝ :=
  Real.log (k / (k - root m)) / (4 * Real.log (alpha m))

private lemma logCut (m : ℕ) (hm : 0 < m) (k : ℝ) (greater : root m < k) (r : ℕ) :
    (k - root m) * alpha m ^ (4 * r) < k ↔ r < ⌈bound m k⌉₊ := by
  obtain ⟨rp, ap, _, _⟩ := roots m hm; have a : 0 < alpha m := by linarith
  have g := sub_pos.mpr greater; have n : 0 < k := by linarith
  rw [mul_comm, ← lt_div_iff₀ g, ← Real.log_lt_log_iff (pow_pos a _) (div_pos n g),
    Real.log_pow, Nat.lt_ceil]
  change _ ↔ (r : ℝ) < _ / (4 * Real.log (alpha m))
  rw [lt_div_iff₀ (mul_pos (by norm_num) (Real.log_pos ap))]; push_cast; ring_nf

private lemma cardGood (m : ℕ) (hm : 0 < m) (k : ℝ) (greater : root m < k) (h : leg m) :
    Nat.card { z : Pair // good m k z } = ⌈bound m k⌉₊ - 1 := by
  classical
  let S := Finset.Ico 1 ⌈bound m k⌉₊
  let f : S → { z : Pair // good m k z } := fun r =>
    ⟨pair m r.val,
      (cutoff m hm k greater.le h _).mpr
        ⟨r.val, (Finset.mem_Ico.mp r.prop).1, rfl,
          (logCut m hm k greater _).mpr (Finset.mem_Ico.mp r.prop).2⟩⟩
  have inj : Function.Injective f := fun _ _ e =>
    Subtype.ext (monotonePair m hm (congrArg Subtype.val e))
  have sur : Function.Surjective f := by
    rintro ⟨z, hz⟩
    obtain ⟨r, hr, rfl, v⟩ := (cutoff m hm k greater.le h _).mp hz
    exact ⟨⟨r, Finset.mem_Ico.mpr ⟨hr, (logCut m hm k greater r).mp v⟩⟩, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f ⟨inj, sur⟩).symm, Nat.card_eq_fintype_card,
    Fintype.card_coe, Nat.card_Ico]

private lemma sample {m L : ℕ} (hm : 0 < m) (k : ℝ) (g : root m < k)
    (yes : (k - root m) * alpha m ^ (4 * L) < k)
    (no : k ≤ (k - root m) * alpha m ^ (4 * (L + 1))) :
    ∀ r : ℕ, (k - root m) * alpha m ^ (4 * r) < k ↔ r ≤ L := by
  have hm' : StrictMono (fun r : ℕ => (k - root m) * alpha m ^ (4 * r)) := fun i j lt =>
    mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (roots m hm).2.1 (by omega))
      (sub_pos.mpr g)
  intro r; constructor
  · intro H; by_contra! N; exact H.not_ge (no.trans (hm'.monotone N))
  · intro H; exact (hm'.monotone H).trans_lt yes

private lemma sampleBounds (m L : ℕ) (hm : 0 < m) (k l h : ℝ) (g : root m < k)
    (lo : 0 < l) (a : l ≤ root m) (b : root m ≤ h) (hg : h < k)
    (up : (k - l) * (((m : ℝ) + h) / 2) ^ (4 * L) < k)
    (low : k ≤ (k - h) * (((m : ℝ) + l) / 2) ^ (4 * (L + 1))) :
    ∀ r : ℕ, (k - root m) * alpha m ^ (4 * r) < k ↔ r ≤ L := by
  have rr : 0 < root m := lo.trans_le a
  have kl : 0 ≤ k - l := (sub_pos.mpr (a.trans_lt (b.trans_lt hg))).le
  apply sample hm k g
  · apply lt_of_le_of_lt _ up; unfold alpha; gcongr
  · apply le_trans low; unfold alpha; gcongr

private lemma sampleOne :
    root 1 < 9 / 4 ∧
      (∀ r : ℕ, ((9 : ℝ) / 4 - root 1) * alpha 1 ^ (4 * r) < 9 / 4 ↔ r ≤ 2) := by
  have sqr := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5); have pos := Real.sqrt_nonneg 5
  have l : (2236067 : ℝ) / 1000000 ≤ root 1 := by norm_num [root]; nlinarith
  have h : root 1 ≤ (2236068 : ℝ) / 1000000 := by norm_num [root]; nlinarith
  have g : root 1 < 9 / 4 := by linarith
  exact
    ⟨g,
      sampleBounds 1 2 (by decide) _ _ _ g (by norm_num) l h (by norm_num) (by norm_num)
        (by norm_num)⟩

private lemma sampleTwo :
    root 2 < 17 / 6 ∧
      (∀ r : ℕ, ((17 : ℝ) / 6 - root 2) * alpha 2 ^ (4 * r) < 17 / 6 ↔ r ≤ 1) := by
  have sqr := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8); have pos := Real.sqrt_nonneg 8
  have l : (2828427 : ℝ) / 1000000 ≤ root 2 := by norm_num [root]; nlinarith
  have h : root 2 ≤ (2828428 : ℝ) / 1000000 := by norm_num [root]; nlinarith
  have g : root 2 < 17 / 6 := by linarith
  exact
    ⟨g,
      sampleBounds 2 1 (by decide) _ _ _ g (by norm_num) l h (by norm_num) (by norm_num)
        (by norm_num)⟩

/-- **Exact approximation cutoffs for metallic means.**
Let $m$ be a positive integer, let $s=\sqrt{m^2+4}$ and let $a=(m+s)/2$.
Start a sequence at zero and one, with each new term equal to $m$ times
its predecessor plus the preceding term. Use the constant-digit convergent
criterion: a reduced fraction with positive denominator within $1/(2q^2)$
of $a$ is a quotient of successive terms, with their given numerator and
denominator. The recurrence gives coprimality and the exact scaled error.

For $k>s$, precisely the pairs $(U_{2r+1},U_{2r})$ with $r$ positive and
$a^{4r}<k/(k-s)$ satisfy the strict error bound $1/(kq^2)$. Their number
is the ceiling of $\log(k/(k-s))/(4\log a)$ minus one. At $k=s$ every
positive $r$ qualifies and no other reduced fraction does. For $m=1$ and
$k=9/4$ the answers are $2/1$ and $5/3$; for $m=2$ and $k=17/6$ the only
answer is $5/2$.

Source: Abhinav Kumar, MIT 18.781, [problem set 9](https://ocw.mit.edu/courses/18-781-theory-of-numbers-spring-2012/3ba143589e7761bc8fb11725db334f8a_MIT18_781S12_pset9.pdf#page=2),
problems 4, 5 and 9, pp. 1–2, pose the convergent criterion, golden-ratio
finiteness and the constant-digit recurrence. The exact list and cutoff
are derived here. -/
public theorem exact_metallic_mean_hurwitz_cutoffs (m : ℕ) (hm : 0 < m) :
    ∃ u : ℕ → ℕ,
      u 0 = 0 ∧
        u 1 = 1 ∧
          (∀ j, u (j + 2) = m * u (j + 1) + u j) ∧
            (∀ j, Nat.Coprime (u (j + 1)) (u j)) ∧
              let s := Real.sqrt ((m : ℝ) ^ 2 + 4)
              let a := ((m : ℝ) + s) / 2
              let good (k : ℝ) (z : ℤ × ℕ) :=
                0 < z.2 ∧
                  Nat.Coprime z.1.natAbs z.2 ∧ |a - z.1 / z.2| < 1 / (k * (z.2 : ℝ) ^ 2)
              (∀ j,
                  0 < j →
                    s * (u j : ℝ) ^ 2 * |a - (u (j + 1) : ℝ) / u j| =
                      1 - (-1 / a ^ 2) ^ j) ∧
                ((∀ p : ℤ,
                    ∀ q : ℕ,
                      0 < q →
                        Nat.Coprime p.natAbs q →
                          |a - p / q| < 1 / (2 * (q : ℝ) ^ 2) →
                            ∃ j : ℕ, 0 < j ∧ p = u (j + 1) ∧ q = u j) →
                  (∀ k : ℝ,
                      s < k →
                        (∀ z : ℤ × ℕ,
                            good k z ↔
                              ∃ r : ℕ,
                                0 < r ∧
                                  z = ((u (2 * r + 1) : ℤ), u (2 * r)) ∧
                                    a ^ (4 * r) < k / (k - s)) ∧
                          Nat.card { z // good k z } =
                            ⌈Real.log (k / (k - s)) / (4 * Real.log a)⌉₊ - 1) ∧
                    (∀ z : ℤ × ℕ,
                        good s z ↔
                          ∃ r : ℕ, 0 < r ∧ z = ((u (2 * r + 1) : ℤ), u (2 * r))) ∧
                      (m = 1 → ∀ z : ℤ × ℕ, good (9 / 4) z ↔ z = (2, 1) ∨ z = (5, 3)) ∧
                        (m = 2 → ∀ z : ℤ × ℕ, good (17 / 6) z ↔ z = (5, 2))) := by
  refine ⟨U m, rfl, rfl, fun _ => rfl, gcdU m, ?_⟩; intro s a G; refine ⟨scaled m hm, ?_⟩
  intro h; refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk; refine ⟨?_, cardGood m hm k hk h⟩; intro z
    rw [show G k z ↔ _ from cutoff m hm k hk.le h z]; apply exists_congr; intro r
    rw [lt_div_iff₀ (sub_pos.mpr hk), mul_comm (a ^ (4 * r))]; rfl
  · intro z; rw [show G s z ↔ _ from cutoff m hm s le_rfl h z]
    have pos : 0 < s := lt_trans (by norm_num : 0 < (2 : ℝ)) (roots m hm).1
    change (∃ r : ℕ, 0 < r ∧ z = pair m r ∧ (s - s) * a ^ (4 * r) < s) ↔ _
    simp [pos, pair]
  · rintro rfl z
    rw [show G _ z ↔ _ from cutoff 1 (by decide) (9 / 4) sampleOne.1.le h z]
    simp_rw [sampleOne.2]; constructor
    · rintro ⟨r, hr, rfl, le⟩; interval_cases r <;> decide
    · rintro (rfl | rfl)
      · exact ⟨1, by decide, rfl, by decide⟩
      · exact ⟨2, by decide, rfl, by decide⟩
  · rintro rfl z
    rw [show G _ z ↔ _ from cutoff 2 (by decide) (17 / 6) sampleTwo.1.le h z]
    simp_rw [sampleTwo.2]; constructor
    · rintro ⟨r, hr, rfl, le⟩; interval_cases r; rfl
    · rintro rfl; exact ⟨1, by decide, rfl, by decide⟩


end MetallicCutoff
