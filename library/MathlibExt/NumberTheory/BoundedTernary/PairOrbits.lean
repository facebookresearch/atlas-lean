/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BoundedTernary.RootPair
import Mathlib.Tactic.FinCases
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Integral conjugacy with three controlled slopes

Let `t² = n` and `R ≥ 2`. Consider an integral matrix of determinant one that
simultaneously conjugates one pair of root matrices to another. For each pair take
the two slopes at `t` and the first slope at `-t`. Assume both triples satisfy
`Separated` at `t, R`. Each slope has magnitude at most `R` and the first two are
distinct and each at least `1/R` from the third. If the distances between the first
two slopes agree within a factor of two across the triples, the determinant identity
bounds the magnitude of every entry of the conjugator by `R¹¹`.
-/

namespace MathlibExt.NumberTheory.BoundedTernary

open Matrix

variable {R : ℝ}

private lemma three_factors {u v w : ℝ} (hr : 2 ≤ R)
    (hu : 0 ≤ u) (hw : 0 ≤ w)
    (huv : u * v ≤ R ^ 3) (huw : u * w ≤ R ^ 3) (hvw : 1 ≤ R ^ 3 * (v * w)) :
    u ≤ R ^ 6 := by
  have h : 1 ≤ R := by linarith
  apply (sq_le_sq₀ hu (by positivity : 0 ≤ R ^ 6)).mp
  calc
    u ^ 2 ≤ u ^ 2 * (R ^ 3 * (v * w)) := le_mul_of_one_le_right (sq_nonneg _) hvw
    _ = R ^ 3 * (u * v) * (u * w) := by ring
    _ ≤ R ^ 3 * R ^ 3 * R ^ 3 := by gcongr
    _ = R ^ 9 := by ring
    _ ≤ (R ^ 6) ^ 2 := by rw [← pow_mul]; exact pow_le_pow_right₀ h (by decide)

private lemma two_values {u w a b : ℝ} (hr : 2 ≤ R) (hu : |u| ≤ R)
    (hs : 1 ≤ R * |u - w|) (h₁ : |a * u + b| ≤ R ^ 7) (h₂ : |a * w + b| ≤ R ^ 7) :
    |a| ≤ R ^ 11 ∧ |b| ≤ R ^ 11 := by
  have h : 1 ≤ R := by linarith
  have ha : |a| ≤ R ^ 9 := calc
    |a| ≤ |a| * (R * |u - w|) := le_mul_of_one_le_right (abs_nonneg _) hs
    _ = R * |a * u + b - (a * w + b)| := by
      rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul]; ring
    _ ≤ R * (|a * u + b| + |a * w + b|) := by gcongr; exact abs_sub _ _
    _ ≤ R * (R ^ 7 + R ^ 7) := by gcongr
    _ = 2 * R ^ 8 := by ring
    _ ≤ R * R ^ 8 := by gcongr
    _ = R ^ 9 := by ring
  refine ⟨ha.trans (pow_le_pow_right₀ h (by decide)), ?_⟩
  calc
    |b| = |a * u + b - a * u| := by rw [add_sub_cancel_left]
    _ ≤ |a * u + b| + |a * u| := abs_sub _ _
    _ ≤ R ^ 10 + R ^ 9 * R := by
      rw [abs_mul]
      exact add_le_add (h₁.trans (pow_le_pow_right₀ h (by decide)))
        (mul_le_mul ha hu (abs_nonneg _) (by positivity))
    _ = 2 * R ^ 10 := by ring
    _ ≤ R * R ^ 10 := by gcongr
    _ = R ^ 11 := by ring

private lemma scale_distance {a b c d x y x' y' : ℝ} (hd : a * d - b * c = 1)
    (hx : a * x + b = x' * (c * x + d)) (hy : a * y + b = y' * (c * y + d)) :
    |x - y| = |x' - y'| * (|c * x + d| * |c * y + d|) := by
  rw [← abs_mul, ← abs_mul]
  congr 1
  linear_combination -(x - y) * hd + (c * y + d) * hx - (c * x + d) * hy

-- Each positive-to-negative distance lies between 1/R and 2R.
private lemma scale_bound {a b u v : ℝ} (hr : 2 ≤ R)
    (hu : 1 ≤ R * u) (hu' : u ≤ 2 * R) (hv : 1 ≤ R * v) (hv' : v ≤ 2 * R)
    (he : u = v * (a * b)) : a * b ≤ R ^ 3 ∧ 1 ≤ R ^ 3 * (a * b) := by
  have hr0 : 0 < R := by linarith
  have hv0 : 0 < v := pos_of_mul_pos_right (by linarith : 0 < R * v) hr0.le
  have h : 2 * R ^ 2 ≤ R ^ 3 := by nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg R)]
  constructor
  · apply le_of_mul_le_mul_left _ hv0
    rw [← he]
    exact hu'.trans (calc
      2 * R ≤ 2 * R * (R * v) := le_mul_of_one_le_right (by positivity) hv
      _ = v * (2 * R ^ 2) := by ring
      _ ≤ _ := by gcongr)
  · have hab : 0 ≤ a * b := nonneg_of_mul_nonneg_right (by rw [← he]; nlinarith) hv0
    rw [he, ← mul_assoc] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (by nlinarith) hab)

private lemma entries_bound {a b c d u v w x y z : ℝ}
    (hr : 2 ≤ R) (hd : a * d - b * c = 1)
    (hu : |u| ≤ R) (hv : |v| ≤ R) (hw : |w| ≤ R)
    (hx : |x| ≤ R) (hy : |y| ≤ R) (hz : |z| ≤ R)
    (huw : 1 ≤ R * |u - w|) (hvw : 1 ≤ R * |v - w|)
    (hxz : 1 ≤ R * |x - z|) (hyz : 1 ≤ R * |y - z|)
    (hxy : 0 < |x - y|) (h₁ : |u - v| ≤ 2 * |x - y|) (h₂ : |x - y| ≤ 2 * |u - v|)
    (hu' : a * u + b = x * (c * u + d)) (hv' : a * v + b = y * (c * v + d))
    (hw' : a * w + b = z * (c * w + d)) :
    (|a| ≤ R ^ 11 ∧ |b| ≤ R ^ 11) ∧ (|c| ≤ R ^ 11 ∧ |d| ≤ R ^ 11) := by
  have h : 1 ≤ R := by linarith
  have h3 : 2 ≤ R ^ 3 := hr.trans (le_self_pow₀ h (by decide))
  have bound {i j : ℝ} (hi : |i| ≤ R) (hj : |j| ≤ R) : |i - j| ≤ 2 * R :=
    (abs_sub _ _).trans (by linarith)
  obtain ⟨h₃, _⟩ := scale_bound hr huw (bound hu hw) hxz (bound hx hz)
    (scale_distance hd hu' hw')
  obtain ⟨h₅, h₆⟩ := scale_bound hr hvw (bound hv hw) hyz (bound hy hz)
    (scale_distance hd hv' hw')
  rw [scale_distance hd hu' hv'] at h₁ h₂
  have h₇ : |c * u + d| * |c * v + d| ≤ R ^ 3 := by
    rw [mul_comm 2] at h₁
    exact (le_of_mul_le_mul_left h₁ hxy).trans h3
  have h₈ : 1 ≤ R ^ 3 * (|c * u + d| * |c * v + d|) := by
    rw [mul_left_comm 2] at h₂
    exact (le_of_mul_le_mul_left ((mul_one _).le.trans h₂) hxy).trans
      (mul_le_mul_of_nonneg_right h3 (by positivity))
  have hcu := three_factors hr (abs_nonneg _) (abs_nonneg _) h₇ h₃ h₆
  rw [mul_comm] at h₃ h₅
  have hcw := three_factors hr (abs_nonneg _) (abs_nonneg _) h₃ h₅ h₈
  have h67 : R ^ 6 ≤ R ^ 7 := pow_le_pow_right₀ h (by decide)
  refine ⟨two_values hr hu huw ?_ ?_, two_values hr hu huw (hcu.trans h67) (hcw.trans h67)⟩
  · rw [hu', abs_mul, pow_succ']
    gcongr
  · rw [hw', abs_mul, pow_succ']
    gcongr

namespace RootDatum

variable {n : ℕ}

/-- The three slopes `p.root t`, `q.root t`, `p.root (-t)` have magnitude at most `R`.
The first two are distinct and the distance from each to the third, multiplied by `R`,
is at least one. -/
@[expose] public def Separated (p q : RootDatum n) (t R : ℝ) : Prop :=
  |p.root t| ≤ R ∧ |q.root t| ≤ R ∧ |p.root (-t)| ≤ R ∧
    1 ≤ R * |p.root t - p.root (-t)| ∧ 1 ≤ R * |q.root t - p.root (-t)| ∧
    0 < |p.root t - q.root t|

private lemma matrix_bound {p q u v : RootDatum n} {t : ℝ} (ht : t ^ 2 = n) (hr : 2 ≤ R)
    (hp : p.Separated q t R) (hu : u.Separated v t R)
    (h₁ : |p.root t - q.root t| ≤ 2 * |u.root t - v.root t|)
    (h₂ : |u.root t - v.root t| ≤ 2 * |p.root t - q.root t|)
    {G : Matrix (Fin 2) (Fin 2) ℤ} (hd : G.det = 1)
    (hx : u.mat * G = G * p.mat) (hy : v.mat * G = G * q.mat) :
    ∀ i j, |(G i j : ℝ)| ≤ R ^ 11 := by
  obtain ⟨ha, hb, hc, hd₁, hd₂, _⟩ := hp
  obtain ⟨hx₁, hy₁, hz₁, hd₃, hd₄, hxy⟩ := hu
  have hdet : (G 0 0 : ℝ) * G 1 1 - G 0 1 * G 1 0 = 1 := by
    rw [det_fin_two] at hd
    exact_mod_cast hd
  obtain ⟨⟨h₀, h₁'⟩, h₂', h₃⟩ := entries_bound hr hdet ha hb hc hx₁ hy₁ hz₁
    hd₁ hd₂ hd₃ hd₄ hxy h₁ h₂ (p.map_root u hx ht) (q.map_root v hy ht)
    (p.map_root u hx (t := -t) (by rw [neg_sq, ht]))
  intro i j
  fin_cases i <;> fin_cases j
  · exact h₀
  · exact h₁'
  · exact h₂'
  · exact h₃

/-- Consider an injectively indexed finite family of pairs at positive `n`, with
common pairing `k`, `k² ≠ 4n²`, and a real `t` with `t² = n`. Suppose each pair
satisfies `Separated` at `t` and `R ≥ 2`, and the distances of the two roots at `t`
vary by a factor of at most two across the family. Then its size is at most
`2 τ(|4n² - k²|)² gcd(2n,k - 2n) (2 ⌊R¹¹⌋ + 1)⁴`, where `τ` counts positive divisors. -/
public theorem card_at_pairing {ι : Type*} [Fintype ι] (x y : ι → RootDatum n)
    (hinj : Function.Injective fun i => (x i, y i))
    {t : ℝ} {k : ℤ} (ht : t ^ 2 = n) (hr : 2 ≤ R)
    (hn : 0 < n) (hk : k ^ 2 ≠ 4 * (n : ℤ) ^ 2) (he : ∀ i, (x i).pairing (y i) = k)
    (hs : ∀ i, (x i).Separated (y i) t R)
    (hb : ∀ i j, |(x i).root t - (y i).root t| ≤ 2 * |(x j).root t - (y j).root t|) :
    Fintype.card ι ≤ 2 * (4 * (n : ℤ) ^ 2 - k ^ 2).natAbs.divisors.card ^ 2 *
      Int.gcd (2 * (n : ℤ)) (k - 2 * n) * (2 * ⌊R ^ 11⌋₊ + 1) ^ 4 := by
  classical
  rcases isEmpty_or_nonempty ι with hi | hi
  · simp
  obtain ⟨L, f, hfin, hcard, hg⟩ := labels x y hi.some hn hk he
  let : Fintype L := Fintype.ofFinite L
  let rep := Function.invFun f
  have heq (i) : f (rep (f i)) = f i := Function.invFun_eq ⟨i, rfl⟩
  choose G hd hx hy using fun i => hg _ _ (heq i)
  let m := ⌊R ^ 11⌋₊
  let box := Finset.Icc (-(m : ℤ)) (m : ℤ)
  have mem (i : ι) (a b) : G i a b ∈ box := by
    have h := matrix_bound ht hr (hs _) (hs _) (hb _ _) (hb _ _) (hd i) (hx i) (hy i) a b
    have h' : (G i a b).natAbs ≤ m := Nat.le_floor (by simpa using h)
    rw [Finset.mem_Icc]
    omega
  let code (i : ι) : L × (Fin 2 → Fin 2 → ↥box) :=
    (f i, fun a b => ⟨G i a b, mem i a b⟩)
  have inj : Function.Injective code := by
    intro i j h
    have hf : f i = f j := congrArg Prod.fst h
    have hG : G i = G j := Matrix.ext fun a b =>
      congrArg (fun z : L × (Fin 2 → Fin 2 → ↥box) => (z.2 a b).val) h
    have reg := (isRegular_of_isLeftRegular_det
      (IsRegular.of_ne_zero (show (G j).det ≠ 0 by rw [hd]; decide)).left).right
    apply hinj
    refine Prod.ext (mat_injective (reg ?_)) (mat_injective (reg ?_))
    · change (x i).mat * G j = (x j).mat * G j
      simpa only [hf, hG, hx j] using hx i
    · change (y i).mat * G j = (y j).mat * G j
      simpa only [hf, hG, hy j] using hy i
  have hbox : box.card = 2 * m + 1 := by
    rw [Int.card_Icc]
    omega
  have h := Fintype.card_le_of_injective code inj
  rw [Nat.card_eq_fintype_card] at hcard
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe,
    hbox, Fintype.card_fin, ← pow_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ hcard)

end RootDatum
end MathlibExt.NumberTheory.BoundedTernary
