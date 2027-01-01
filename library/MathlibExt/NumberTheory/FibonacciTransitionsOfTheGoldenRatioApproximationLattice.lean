/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic

/-! # Shortest vectors in the golden-ratio approximation lattice -/
namespace MetaMathlibExt
namespace GoldenWeight
private abbrev V :=
  ℤ × ℤ

private noncomputable abbrev g :=
  Real.goldenRatio

private def v (n : ℕ) : V :=
  (Nat.fib (n + 1), Nat.fib n)

private abbrev a : V :=
  (1, 0)

private def w : ℕ → V
  | 0 => a
  | n + 1 => v (n + 2)

private noncomputable def err (x : V) : ℝ :=
  x.1 - g * x.2

private noncomputable def q (N : ℝ) (x : V) : ℝ :=
  N * (err x) ^ 2 + (x.2 : ℝ) ^ 2

private noncomputable def dot (N : ℝ) (x y : V) : ℝ :=
  N * err x * err y + (x.2 : ℝ) * y.2

private abbrev f (n : ℕ) : ℝ :=
  Nat.fib n

private noncomputable def t : ℕ → ℝ
  | 0 => 1 / (1 - (2 - g) ^ 2)
  | n + 1 => (f (n + 3) ^ 2 - f (n + 2) ^ 2) * g ^ (2 * (n + 2) + 1)

private def sign (x y : V) : Prop :=
  x = y ∨ x = -y

private lemma gr : g ^ 2 = g + 1 :=
  Real.goldenRatio_sq

private lemma gb : 3 / 2 < g ∧ g < 2 := by
  have h := Real.one_lt_goldenRatio;
  constructor <;> nlinarith [gr]

private lemma rec (n : ℕ) : f (n + 2) = f n + f (n + 1) := by simp [f, Nat.fib_add_two]

private lemma der (n : ℕ) : g * err (v (n + 1)) = -err (v n) := by
  dsimp [err, v];
  push_cast [Nat.fib_add_two]; linear_combination -(Nat.fib (n + 1) : ℝ) * gr

private lemma esq (n : ℕ) : g ^ (2 * n) * err (v n) ^ 2 = 1 := by
  induction n with
  | zero => norm_num [err, v]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add, mul_assoc, ← mul_pow, der, neg_sq];
    exact ih

private lemma detv (n : ℕ) :
    (v n).1 * (v (n + 1)).2 - (v n).2 * (v (n + 1)).1 = (-1 : ℤ) ^ n := by
  induction n with
  | zero => decide
  | succ n
    ih =>
    change
      (Nat.fib (n + 2) : ℤ) * (Nat.fib (n + 2) : ℤ) -
          (Nat.fib (n + 1) : ℤ) * Nat.fib (n + 3) =
        _;
    change
      (Nat.fib (n + 1) : ℤ) * (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ) * Nat.fib (n + 2) =
        _ at ih
    rw [Nat.fib_add_two (n := n + 1), Nat.cast_add, pow_succ];
    rw [Nat.fib_add_two (n := n), Nat.cast_add] at *; linear_combination -ih

private lemma unimod (n : ℕ) :
    let d := (w n).1 * (w (n + 1)).2 - (w n).2 * (w (n + 1)).1;
    d = 1 ∨ d = -1 := by
  cases n with
  | zero => decide
  | succ n =>
    change _ = 1 ∨ _ = -1
    rw [show
        (w (n + 1)).1 * (w (n + 2)).2 - (w (n + 1)).2 * (w (n + 2)).1 = (-1 : ℤ) ^ (n + 2)
        from detv _];
    rcases Nat.even_or_odd (n + 2) with h | h <;> simp [h.neg_one_pow]

private lemma eqfirst :
    q (t 0) (w 0) = q (t 0) (w 1) ∧ |2 * dot (t 0) (w 0) (w 1)| < q (t 0) (w 0) := by
  have d : 0 < 1 - (2 - g) ^ 2 := by nlinarith [gb.1, gb.2, gr]
  have p : 0 < t 0 := one_div_pos.mpr d
  have h : t 0 * (1 - (2 - g) ^ 2) = 1 := div_mul_cancel₀ _ d.ne'
  have U : w 0 = (1, 0) := rfl; have V : w 1 = (2, 1) := by decide
  rw [U, V];
  simp only [q, err, dot, Int.cast_one, Int.cast_zero, mul_zero, sub_zero, one_pow, mul_one,
    zero_pow (by decide : 2 ≠ 0), add_zero, Int.cast_ofNat]
  constructor
  · linear_combination h
  · rw [abs_of_nonneg (mul_nonneg (by norm_num) (mul_nonneg p.le (by linarith [gb.2])))];
    nlinarith [mul_pos p (by linarith [gb.1] : 0 < 2 * g - 3)]

private lemma atT (n : ℕ) :
    q (t (n + 1)) (v (n + 2)) = q (t (n + 1)) (v (n + 3)) ∧
      dot (t (n + 1)) (v (n + 2)) (v (n + 3)) = (-1 : ℝ) ^ (n + 3) ∧
        2 < q (t (n + 1)) (v (n + 2)) := by
  let m := n + 2; let d := f (m + 1) ^ 2 - f m ^ 2; have G := Real.one_lt_goldenRatio;
  have h := esq m; have j := der m
  have e : t (n + 1) = d * g ^ (2 * m) * g := by dsimp [t, d, m]; rw [pow_succ]; ring
  have A : t (n + 1) * err (v m) ^ 2 = d * g := by rw [e]; linear_combination d * g * h
  have B : t (n + 1) * err (v m) * err (v (m + 1)) = -d := by
    rw [e];
    linear_combination d * g ^ (2 * m) * err (v m) * j - d * h
  have L : t (n + 1) * err (v (m + 1)) ^ 2 = d * (g - 1) := by
    apply mul_left_cancel₀ (a := g) (by positivity); rw [e];
    calc
      _ = d * g ^ (2 * m) * (g * err (v (m + 1))) ^ 2 := by ring
      _ = _ := by rw [j, neg_sq]; linear_combination d * h - d * gr
  have F : f m ≥ 1 := by exact_mod_cast Nat.fib_pos.mpr (by dsimp [m]; omega)
  have F' : f (m + 1) ≥ f m + 1 := by
    have H : 0 < Nat.fib (n + 1) := Nat.fib_pos.mpr (by omega); dsimp only [m, f];
    exact_mod_cast
      (show Nat.fib (n + 2) + 1 ≤ Nat.fib (n + 3) by
        rw [Nat.fib_add_two (n := n + 1)];
        change _ ≤ Nat.fib (n + 1) + Nat.fib (n + 2); omega)
  change _ ∧ _; constructor
  · change t _ * err (v m) ^ 2 + f m ^ 2 = t _ * err (v (m + 1)) ^ 2 + f (m + 1) ^ 2;
    rw [A, L]; dsimp [d]; ring
  constructor
  · change t _ * err (v m) * err (v (m + 1)) + f m * f (m + 1) = _; rw [B];
    have S := congrArg (fun z : ℤ ↦ (z : ℝ)) (detv m); dsimp [v] at S; push_cast at S;
    change f (m + 1) * f (m + 1) - f m * f (m + 2) = (-1 : ℝ) ^ m at S; rw [rec m] at S;
    change -d + f m * f (m + 1) = (-1 : ℝ) ^ (m + 1); rw [pow_succ]; dsimp [d];
    linear_combination -S
  · change 2 < t _ * err (v m) ^ 2 + f m ^ 2; rw [A];
    have H : 3 ≤ d := by
      dsimp [d];
      nlinarith [sq_nonneg (f (m + 1) - f m - 1),
        mul_nonneg (sub_nonneg.mpr F') (by linarith : 0 ≤ f (m + 1) + f m + 1)]
    nlinarith [sq_nonneg (f m - 1), mul_pos (by linarith : 0 < d) (by linarith : 0 < g - 1)]

private lemma boundaries (n : ℕ) :
    q (t n) (w n) = q (t n) (w (n + 1)) ∧ |2 * dot (t n) (w n) (w (n + 1))| < q (t n) (w n) := by
  cases n with
  | zero => exact eqfirst
  | succ n =>
    obtain ⟨A, B, C⟩ := atT n; refine ⟨A, ?_⟩
    change |2 * dot _ (v (n + 2)) (v (n + 3))| < _; rw [B, abs_mul, abs_pow];
    simpa [w] using C

private def minim (N : ℝ) (x : V) : Prop :=
  x ≠ 0 ∧ ∀ y : V, y ≠ 0 → q N x ≤ q N y

private lemma decomp (u v z : V)
    (D : u.1 * v.2 - u.2 * v.1 = 1 ∨ u.1 * v.2 - u.2 * v.1 = -1) :
    ∃ i j : ℤ, z = (i * u.1 + j * v.1, i * u.2 + j * v.2) := by
  rcases D with H | H
  · use z.1 * v.2 - z.2 * v.1, u.1 * z.2 - u.2 * z.1;
    apply Prod.ext <;> dsimp <;>
      first
      | linear_combination -z.1 * H
      | linear_combination -z.2 * H
  · use -(z.1 * v.2 - z.2 * v.1), -(u.1 * z.2 - u.2 * z.1);
    apply Prod.ext <;> dsimp <;>
      first
      | linear_combination z.1 * H
      | linear_combination z.2 * H

private lemma qneg (N : ℝ) (z : V) : q N (-z) = q N z := by dsimp [q, err]; push_cast; ring

private lemma bd (n : ℕ) (z : V) (Z : z ≠ 0) :
    q (t n) (w n) ≤ q (t n) z ∧
      (q (t n) z = q (t n) (w n) ↔ sign z (w n) ∨ sign z (w (n + 1))) := by
  let u := w n; let v := w (n + 1); let N := t n; obtain ⟨E, B⟩ := boundaries n;
  change q N u = q N v at E; change |2 * dot N u v| < q N u at B
  obtain ⟨i, j, H⟩ := decomp u v z (unimod n);
  have A : q N z = (i : ℝ) ^ 2 * q N u + (j : ℝ) ^ 2 * q N v + 2 * i * j * dot N u v := by
    rw [H]; dsimp [q, dot, err]; push_cast; ring
  have pos : 0 < q N u := (abs_nonneg _).trans_lt B
  have S : 1 ≤ i ^ 2 + j ^ 2 := by
    by_contra! h;
    have A : i = 0 := by
      nlinarith [sq_nonneg j, sq_nonneg i, sq_nonneg (i - 1), sq_nonneg (i + 1)]
    have b : j = 0 := by
      nlinarith [sq_nonneg i, sq_nonneg j, sq_nonneg (j - 1), sq_nonneg (j + 1)]
    apply Z; change z = (0, 0); simpa [A, b] using H
  have iffS : i ^ 2 + j ^ 2 = 1 → sign z u ∨ sign z v := by
    intro h;
    have ranges (x y : ℤ) (T : x ^ 2 + y ^ 2 = 1) : -1 ≤ x ∧ x ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg y, sq_nonneg (x - 1), sq_nonneg (x + 1)]
    obtain ⟨_, _⟩ := ranges i j h; obtain ⟨_, _⟩ := ranges j i (by linarith);
    interval_cases i <;> interval_cases j <;> simp_all [sign, Prod.ext_iff]
  have Bnd : i ^ 2 + j ^ 2 > 1 → q N u < q N z := by
    intro hi;
    have K : 2 ≤ (i : ℝ) ^ 2 + (j : ℝ) ^ 2 := by
      exact_mod_cast (show (2 : ℤ) ≤ i ^ 2 + j ^ 2 by omega)
    have T : 2 * |(i : ℝ) * (j : ℝ)| ≤ (i : ℝ) ^ 2 + (j : ℝ) ^ 2 := by
      rw [abs_mul];
      nlinarith [sq_nonneg (|(i : ℝ)| - |(j : ℝ)|), sq_abs (i : ℝ), sq_abs (j : ℝ)]
    have h := neg_abs_le (2 * (i : ℝ) * j * dot N u v);
    have U : |2 * (i : ℝ) * j * dot N u v| = |(i : ℝ) * j| * |2 * dot N u v| := by
      rw [← abs_mul]; congr 1; ring
    rw [U] at h; rw [A, ← E];
    nlinarith [mul_le_mul_of_nonneg_right T (abs_nonneg (2 * dot N u v)),
      mul_pos (by linarith : 0 < q N u - |2 * dot N u v|)
        (by linarith : 0 < (i : ℝ) ^ 2 + (j : ℝ) ^ 2),
      mul_nonneg (sub_nonneg.mpr K) pos.le]
  have T : sign z u ∨ sign z v → q N z = q N u := by
    rintro ((rfl | rfl) | (rfl | rfl)) <;> simp [qneg, E]
  by_cases eq : i ^ 2 + j ^ 2 = 1;
  · exact ⟨(T (iffS eq)).ge, iff_of_true (T (iffS eq)) (iffS eq)⟩
  have h := Bnd (by omega); exact ⟨h.le, ⟨fun e ↦ (h.ne' e).elim, T⟩⟩

private lemma incF (n : ℕ) : f (n + 2) + 1 ≤ f (n + 3) := by
  have H : 1 ≤ Nat.fib (n + 1) := Nat.fib_pos.mpr (by omega)
  change (Nat.fib (n + 2) : ℝ) + 1 ≤ Nat.fib (n + 3)
  exact_mod_cast
    (show Nat.fib (n + 2) + 1 ≤ Nat.fib (n + 3) by
      rw [Nat.fib_add_two (n := n + 1)];
      change _ ≤ Nat.fib (n + 1) + Nat.fib (n + 2); omega)

private lemma deltaPos (n : ℕ) : 1 ≤ f (n + 3) ^ 2 - f (n + 2) ^ 2 := by
  have H := incF n;
  have A : 0 ≤ f (n + 2) := Nat.cast_nonneg _;
  nlinarith [mul_nonneg (sub_nonneg.mpr H) (show 0 ≤ f (n + 3) + f (n + 2) + 1 by linarith)]

private lemma mono : StrictMono t := by
  apply strictMono_nat_of_lt_succ; intro n;
  cases n with
  | zero =>
    change 1 / (1 - (2 - g) ^ 2) < (f 3 ^ 2 - f 2 ^ 2) * g ^ 5;
    rw [show f 3 ^ 2 - f 2 ^ 2 = 3 by norm_num [f, Nat.fib]];
    rw [div_lt_iff₀ (by nlinarith [gb.1, gb.2, gr])]
    have h : 1 < g ^ 5 := one_lt_pow₀ Real.one_lt_goldenRatio (by decide);
    nlinarith [mul_pos (by linarith : 0 < g ^ 5)
        (by nlinarith [gr, gb.1, gb.2] : 0 < 1 - (2 - g) ^ 2 - 1 / 2)]
  | succ n =>
    let a := f (n + 2); let b := f (n + 3);
    have A : 1 ≤ a := by
      change (1 : ℝ) ≤ Nat.fib (n + 2);
      exact_mod_cast (show 1 ≤ Nat.fib (n + 2) from Nat.fib_pos.mpr (by omega))
    have B : a + 1 ≤ b := incF n
    have C : b ≤ 2 * a := by
      dsimp only [a, b]; rw [rec (n + 1)]; change f (n + 1) + f (n + 2) ≤ _;
      have H : f (n + 1) ≤ f (n + 2) := by exact_mod_cast (Nat.fib_le_fib_succ (n := n + 1))
      linarith
    have h : f (n + 4) = a + b := rec (n + 2);
    have I : b ^ 2 - a ^ 2 < (a + b) ^ 2 - b ^ 2 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ b) (sub_nonneg.mpr C), sq_nonneg (a - 1)]
    change
      (b ^ 2 - a ^ 2) * g ^ (2 * (n + 2) + 1) <
        (f (n + 4) ^ 2 - b ^ 2) * g ^ (2 * (n + 3) + 1);
    rw [h]; apply mul_lt_mul_of_pos_right I (pow_pos Real.goldenRatio_pos _) |>.trans_le;
    apply
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ Real.one_lt_goldenRatio.le (by omega))
        (by linarith [deltaPos n])

private lemma cover (N : ℝ) : ∃ n, N ≤ t n := by
  obtain ⟨n, h⟩ :=
    Filter.eventually_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt Real.one_lt_goldenRatio).eventually_ge_atTop N);
  use n + 1; have K := h (2 * (n + 2) + 1) (by omega);
  change _ ≤ (f (n + 3) ^ 2 - f (n + 2) ^ 2) * g ^ _;
  exact K.trans (le_mul_of_one_le_left (pow_nonneg Real.goldenRatio_pos.le _) (deltaPos n))

private lemma mid {l N h : ℝ} (L : l < N) (H : N < h) {u z : V} (a : q l u ≤ q l z)
    (b : q h u ≤ q h z) : q N u ≤ q N z ∧ (q N z = q N u → q l z = q l u ∧ q h z = q h u) := by
  have eq :
    (h - l) * (q N z - q N u) = (h - N) * (q l z - q l u) + (N - l) * (q h z - q h u) := by
    dsimp [q]; ring
  have A := mul_nonneg (sub_nonneg.mpr H.le) (sub_nonneg.mpr a);
  have B := mul_nonneg (sub_nonneg.mpr L.le) (sub_nonneg.mpr b); constructor
  · by_contra! v; nlinarith [mul_neg_of_pos_of_neg (by linarith : 0 < h - l) (sub_neg.mpr v)]
  · intro v; rw [v, sub_self, mul_zero] at eq;
    constructor <;> apply le_antisymm _ (by assumption) <;> by_contra! C
    · nlinarith [mul_pos (sub_pos.mpr H) (sub_pos.mpr C)]
    · nlinarith [mul_pos (sub_pos.mpr L) (sub_pos.mpr C)]

private lemma nonzero (n : ℕ) : w n ≠ 0 := by
  intro H; have E := unimod n; rw [H] at E;
  norm_num at E

private lemma sep {i j : ℕ} (H : i < j) : ¬sign (w i) (w j) := by
  have T : StrictMono fun n ↦ (w n).1 := by
    apply strictMono_nat_of_lt_succ; intro n;
    cases n with
    | zero => decide
    | succ n =>
      change (Nat.fib (n + 3) : ℤ) < Nat.fib (n + 4)
      rw [Nat.fib_add_two (n := n + 2)];
      have O : 0 < Nat.fib (n + 2) := Nat.fib_pos.mpr (by omega);
      exact_mod_cast Nat.lt_add_of_pos_left O
  have A : 0 < (w i).1 :=
    lt_of_lt_of_le (show 0 < (w 0).1 by decide) (T.monotone (Nat.zero_le i));
  have B : (w i).1 < (w j).1 := T H; rintro (E | E)
  · have M := congrArg Prod.fst E; omega
  · have M : (w i).1 = -(w j).1 := congrArg Prod.fst E; omega

private lemma casesMin (N : ℝ) (N0 : 0 < N) (z : V) :
    minim N z ↔
      (N < t 0 ∧ sign z (w 0)) ∨
        (∃ n, N = t n ∧ (sign z (w n) ∨ sign z (w (n + 1)))) ∨
          (∃ n, t n < N ∧ N < t (n + 1) ∧ sign z (w (n + 1))) := by
  classical
  have standard (j : ℕ) (small : ∀ y : V, y ≠ 0 → q N (w j) ≤ q N y) :
    minim N z ↔ z ≠ 0 ∧ q N z = q N (w j) := by
    constructor
    · intro ⟨Z, M⟩; exact ⟨Z, le_antisymm (M _ (nonzero _)) (small _ Z)⟩
    · rintro ⟨Z, E⟩; exact ⟨Z, fun y Y ↦ E ▸ small y Y⟩
  have sn (j : ℕ) (h : sign z (w j)) : z ≠ 0 ∧ q N z = q N (w j) := by
    rcases h with rfl | rfl
    · exact ⟨nonzero _, rfl⟩
    · exact ⟨neg_ne_zero.mpr (nonzero _), qneg ..⟩
  have bdary (j : ℕ) (h : N = t j) : minim N z ↔ sign z (w j) ∨ sign z (w (j + 1)) := by
    rw [standard j (by rw [h]; exact fun y Y ↦ (bd j y Y).1)]; constructor
    · rintro ⟨Z, E⟩; apply (bd j z Z).2.mp; simpa [← h] using E
    · intro E; have Z : z ≠ 0 := by rcases E with E | E <;> exact (sn _ E).1
      exact ⟨Z, h ▸ (bd j z Z).2.mpr E⟩
  have lo (h : N < t 0) : minim N z ↔ sign z (w 0) := by
    have L (y : V) : q 0 (w 0) ≤ q 0 y := by simp [q, w, a, sq_nonneg]
    have M (y : V) (Y : y ≠ 0) := mid N0 h (L y) (bd 0 y Y).1
    rw [standard 0 (fun y Y ↦ (M y Y).1)]; constructor
    · rintro ⟨Z, E⟩; obtain ⟨A, B⟩ := (M z Z).2 E; rcases (bd 0 z Z).2.mp B with T | T;
      · exact T
      · rcases T with rfl | rfl <;> norm_num [w, a, v, q, err, Nat.fib] at A
    · exact sn 0
  have interior (j : ℕ) (L : t j < N) (H : N < t (j + 1)) : minim N z ↔ sign z (w (j + 1)) := by
    have M (y : V) (Y : y ≠ 0) :=
      mid L H (u := w (j + 1)) (z := y) (by rw [← (boundaries j).1]; exact (bd j y Y).1)
        (bd (j + 1) y Y).1
    rw [standard _ (fun y Y ↦ (M y Y).1)]; constructor
    · rintro ⟨Z, E⟩; obtain ⟨A, B⟩ := (M z Z).2 E; rw [← (boundaries j).1] at A;
      rcases (bd j z Z).2.mp A with T | T
      · rcases (bd (j + 1) z Z).2.mp B with R | R
        · exact R
        · rcases T with T | T <;> rcases R with R | R <;> exfalso <;>
            apply sep (i := j) (j := j + 2) (by omega) <;>
          dsimp [sign] <;>
            grind
      · exact T
    · exact sn _
  constructor
  · intro M; let j := Nat.find (cover N); have H : N ≤ t j := Nat.find_spec (cover N);
    rcases H.eq_or_lt with E | H; · exact Or.inr (Or.inl ⟨j, E, (bdary j E).mp M⟩)
    cases J : j with
    | zero => rw [J] at H; exact Or.inl ⟨H, (lo H).mp M⟩
    | succ i =>
      have G : t i < N := lt_of_not_ge (Nat.find_min (cover N) (show i < j by omega));
      rw [J] at H; exact Or.inr (Or.inr ⟨i, G, H, (interior i G H).mp M⟩)
  · rintro (⟨h, s⟩ | ⟨j, E, s⟩ | ⟨j, L, H, s⟩)
    · exact (lo h).mpr s
    · exact (bdary j E).mpr s
    · exact (interior j L H).mpr s

end GoldenWeight
open GoldenWeight

/-- **Fibonacci transitions of the golden-ratio approximation lattice.**

For $N>0$ minimize $N(x-\varphi y)^2+y^2$ among nonzero integer pairs, where
$\varphi=(1+\sqrt5)/2$. Start with $(1,0)$, followed by $(F_{k+1},F_k)$ for $k\ge2$.
The first change is at $1/(1-(2-\varphi)^2)$. For $k\ge2$ the transition from index $k$
to $k+1$ is at $(F_{k+1}^2-F_k^2)\varphi^{2k+1}$. The transition weights strictly
increase without bound. Between them precisely one pair up to sign minimizes. At each
transition both adjacent pairs and their negatives minimize, and there are no others.
The two Fibonacci vectors at a common transition have inner product $(-1)^{k+1}$.

Source: H. W. Lenstra, Jr., [Lattices](https://library.slmath.org/books/Book44/files/06hwl.pdf#page=13),
§7, pp. 139–140, constructs the weighted form. Its complete transition law at the golden
ratio is derived here. -/
public theorem fibonacci_transitions_of_the_golden_ratio_lattice :
    let g := Real.goldenRatio;
    let v : ℕ → ℤ × ℤ
      | 0 => (1, 0)
      | n + 1 => (Nat.fib (n + 3), Nat.fib (n + 2));
    let t : ℕ → ℝ
      | 0 => 1 / (1 - (2 - g) ^ 2)
      | n + 1 =>
        ((Nat.fib (n + 3) : ℝ) ^ 2 - (Nat.fib (n + 2) : ℝ) ^ 2) * g ^ (2 * (n + 2) + 1)
    let q (N : ℝ) (z : ℤ × ℤ) := N * ((z.1 : ℝ) - g * z.2) ^ 2 + (z.2 : ℝ) ^ 2;
    let s (x y : ℤ × ℤ) := x = y ∨ x = -y
    StrictMono t ∧
      (∀ N : ℝ, ∃ n, N ≤ t n) ∧
        (∀ n : ℕ,
            let x := v (n + 1);
            let y := v (n + 2);
            t (n + 1) * ((x.1 : ℝ) - g * x.2) * ((y.1 : ℝ) - g * y.2) + (x.2 : ℝ) * y.2 =
              (-1 : ℝ) ^ (n + 3)) ∧
          ∀ (N : ℝ),
            0 < N →
              ∀ z : ℤ × ℤ,
                (z ≠ 0 ∧ ∀ y : ℤ × ℤ, y ≠ 0 → q N z ≤ q N y) ↔
                  (N < t 0 ∧ s z (v 0)) ∨
                    (∃ n, N = t n ∧ (s z (v n) ∨ s z (v (n + 1)))) ∨
                      ∃ n, t n < N ∧ N < t (n + 1) ∧ s z (v (n + 1)) :=
  by exact ⟨mono, cover, fun n ↦ (atT n).2.1, casesMin⟩

end MetaMathlibExt
