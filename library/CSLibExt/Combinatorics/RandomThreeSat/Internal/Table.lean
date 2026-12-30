/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Transport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reading the clock-normalised moments from the triangular Horner scheme
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Rates

noncomputable section

open Finset

/-- Ordered pairs of positive integers strictly below the cutoff. -/
def square (n : ℕ) : Finset (ℕ × ℕ) := Ico 1 n ×ˢ Ico 1 n

private def triangle : Finset (ℕ × ℕ) := (square 17).filter fun p => p.2 ≤ p.1

private def mult (i j : ℕ) : ℝ := if i = j then 1 else 2

private theorem mem_square {n : ℕ} {p : ℕ × ℕ} :
    p ∈ square n ↔ (1 ≤ p.1 ∧ p.1 < n) ∧ 1 ≤ p.2 ∧ p.2 < n := by
  simp only [square, mem_product, mem_Ico]

private theorem sum_triangle (f : ℕ → ℕ → ℝ) (hsymm : ∀ i j, f i j = f j i) :
    ∑ p ∈ triangle, mult p.1 p.2 * f p.1 p.2 = ∑ p ∈ square 17, f p.1 p.2 := by
  let part (i j : ℕ) := if j ≤ i then if i = j then f i j / 2 else f i j else 0
  have he (i j : ℕ) : f i j = part i j + part j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [part, h.le, h.ne', not_le.mpr h, hsymm j i]
    · subst j; simp [part]
    · simp [part, h.le, h.ne', not_le.mpr h]
  have hswap : ∑ p ∈ square 17, part p.2 p.1 = ∑ p ∈ square 17, part p.1 p.2 := by
    rw [square, sum_product, sum_product, sum_comm]
  rw [show ∑ p ∈ square 17, f p.1 p.2 = _ from sum_congr rfl (fun p _ => he p.1 p.2),
    sum_add_distrib, hswap, ← sum_add_distrib, triangle, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  simp only [part, mult]
  split_ifs <;> ring

private theorem diagonalIndex (f : ℕ → ℕ → ℝ) :
    (∑ k ∈ range 31, ∑ l ∈ range ((32-k)/2),
      if 32-k-(l+1) ≤ 16 then f (32-k-(l+1)) (l+1) else 0) =
      ∑ p ∈ triangle, f p.1 p.2 := by
  rw [sum_sigma' (σ := fun _ => ℕ)]
  change (∑ p ∈ (range 31).sigma (fun k => range ((32-k)/2)),
    if 32-p.1-(p.2+1) ≤ 16 then f (32-p.1-(p.2+1)) (p.2+1) else 0) = _
  rw [← sum_filter]
  refine sum_bij (fun p _ => (32-p.1-(p.2+1), p.2+1)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨k,l⟩ hp
    simp only [mem_filter, mem_sigma, mem_range, triangle, mem_square] at hp ⊢
    omega
  · rintro ⟨k,l⟩ ha ⟨k',l'⟩ hb he
    simp only [mem_filter, mem_sigma, mem_range, Prod.mk.injEq] at ha hb he
    have : l = l' := by omega
    have : k = k' := by omega
    subst k' l'
    rfl
  · rintro ⟨i,j⟩ hp
    simp only [triangle, mem_filter, mem_square] at hp
    refine ⟨⟨32-(i+j), j-1⟩, ?_, ?_⟩
    · simp only [mem_filter, mem_sigma, mem_range]
      omega
    · simp only [Prod.mk.injEq]
      omega

private theorem horner {X : Moments ℝ → ℝ}
    (hx : ∀ v w p r, X (combine v w p r) = X v * p + X w * r)
    (s : Slab) (x z b r : ℝ) (k : ℕ) :
    X (total s x z (b*r) r k) =
      (∑ l ∈ range (k+1), X (diagonal s x z (32-l) ((32-l)/2)) * b^(k-l)) * r^k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total, hx, ih, sum_range_succ _ (k+1), Nat.sub_self, pow_zero, mul_one,
      show 32 - (k + 1) = 31-k by omega]
    have hsum : (∑ l ∈ range (k+1), X (diagonal s x z (32-l) ((32-l)/2)) * b^(k+1-l)) =
        (∑ l ∈ range (k+1), X (diagonal s x z (32-l) ((32-l)/2)) * b^(k-l)) * b := by
      rw [sum_mul]
      refine sum_congr rfl fun l hl => ?_
      simp only [mem_range] at hl
      rw [show k+1-l = k-l+1 by omega, pow_succ, mul_assoc]
    rw [hsum, pow_succ r]
    ring

private theorem column {X : Moments ℝ → ℝ} {s : Slab} {x z c : ℝ} {f : ℕ → ℕ → ℝ}
    (hz : X ⟨0, 0, 0, 0, 0⟩ = 0)
    (ha : ∀ (v : Moments ℝ) (i j : ℕ), 1 ≤ j → j ≤ i → i ≤ 16 →
      X (addCell v i j (mult i j * (s.entry i j).eval x z) (mult i j * s.rate i j x z)) =
        X v + c * mult i j * f i j)
    (d l : ℕ) (hl : l ≤ d / 2) :
    X (diagonal s x z d l) = ∑ k ∈ range l,
      if d-(k+1) ≤ 16 then c * mult (d-(k+1)) (k+1) * f (d-(k+1)) (k+1) else 0 := by
  induction l with
  | zero => simp [diagonal, hz]
  | succ l ih =>
    rw [diagonal, sum_range_succ, ← ih (by omega)]
    by_cases h : d-(l+1) ≤ 16
    · simp only [h, not_lt.mpr h, ↓reduceIte]
      exact ha _ _ _ (by omega) (by omega) h
    · simp only [h, not_le.mp h, ↓reduceIte, add_zero]

private theorem project {X : Moments ℝ → ℝ} {s : Slab} {x z b r c : ℝ} {f : ℕ → ℕ → ℝ}
    (hx : ∀ v w p q, X (combine v w p q) = X v * p + X w * q)
    (hz : X ⟨0, 0, 0, 0, 0⟩ = 0)
    (ha : ∀ (v : Moments ℝ) (i j : ℕ), 1 ≤ j → j ≤ i → i ≤ 16 →
      X (addCell v i j (mult i j * (s.entry i j).eval x z) (mult i j * s.rate i j x z)) =
        X v + c * mult i j * f i j)
    (hsymm : ∀ i j, f i j = f j i) :
    X (total s x z (b*r) r 30) =
      (∑ p ∈ square 17, f p.1 p.2 * b^(p.1+p.2-2)) * c * r^30 := by
  let g := fun i j => f i j * b^(i+j-2)
  have hg : ∀ i j, g i j = g j i := fun i j => by unfold g; rw [hsymm i j, add_comm i]
  rw [horner hx, ← sum_triangle g hg, ← diagonalIndex (fun i j => mult i j * g i j)]
  apply congrArg (· * r ^ 30)
  rw [sum_mul]
  refine sum_congr rfl fun k hk => ?_
  rw [column hz ha _ _ le_rfl, sum_mul, sum_mul]
  refine sum_congr rfl fun l hl => ?_
  simp only [mem_range] at hk hl
  unfold g
  split
  · rw [show 32-k-(l+1)+(l+1)-2 = 30-k by omega]
    ring
  · ring

-- Exchanging the two signs preserves the decoded quartic.
theorem Slab.entry_symm (s : Slab) (i j : ℕ) : s.entry i j = s.entry j i := by
  simp only [Slab.entry, initial, max_comm i j, min_comm i j, add_comm i j,
    mul_right_comm _ i.factorial j.factorial]

private theorem Slab.U_symm (s : Slab) (u : ℝ) (i j : ℕ) : s.U u i j = s.U u j i := by
  simp only [Slab.U, max_comm i j, Slab.entry_symm s i j, uncut, factor, add_comm i j,
    mul_comm (i.factorial : ℝ) (j.factorial : ℝ)]

private theorem Slab.R_symm (s : Slab) (u : ℝ) (i j : ℕ) : s.R u i j = s.R u j i := by
  have h (g : Curve → ℕ) : (i+1) * g (s.entry (i+1) j) + (j+1) * g (s.entry i (j+1)) =
      (j+1) * g (s.entry (j+1) i) + (i+1) * g (s.entry j (i+1)) := by
    rw [s.entry_symm (i+1) j, s.entry_symm i (j+1), add_comm (_ * _)]
  simp only [Slab.R, max_comm i j, Slab.rate, s.entry_symm i j, h Curve.u₀, h Curve.u₁,
    h Curve.u₂, h Curve.u₃, h Curve.u₄]

/-- Sum over the square with one rescaling factor per excess occurrence. -/
def weight (s : Slab) (u : ℝ) (n : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ p ∈ square n, f p.1 p.2 * s.B u ^ (p.1+p.2-2)

/-- Degree-weighted contribution of one cell to the first moment. -/
def sizeTerm (s : Slab) (u : ℝ) (i j : ℕ) : ℝ := ((i : ℝ)+j) * s.U u i j

/-- Same-sign ordered pair contribution before density rescaling. -/
def sameTerm (s : Slab) (u : ℝ) (i j : ℕ) : ℝ := (falling i + falling j) * s.U u i j

/-- Product of the two signed degrees times the unscaled envelope. -/
def mixTerm (s : Slab) (u : ℝ) (i j : ℕ) : ℝ := (i : ℝ) * j * s.U u i j

/-- Majority occurrences requested at the given free action rate. -/
def posTerm (s : Slab) (u : ℝ) (i j : ℕ) : ℝ := (max i j : ℕ) * s.R u i j

/-- Minority occurrences requested at the given free action rate. -/
def negTerm (s : Slab) (u : ℝ) (i j : ℕ) : ℝ := (min i j : ℕ) * s.R u i j

private theorem eval_U (s : Slab) (u : ℝ) {i j : ℕ} (hj : j ≤ i) (hi : i ≤ 16) :
    (s.entry i j).eval (1-u) u = (scale : ℝ) * s.U u i j := by
  unfold Slab.U
  simp only [not_lt.mpr (max_le hi (hj.trans hi)), ↓reduceIte, mul_div_cancel₀ _ scale_pos.ne']

private theorem eval_R (s : Slab) (u : ℝ) {i j : ℕ} (hj : j ≤ i) (hi : i ≤ 16) :
    s.rate i j (1-u) u = (scale * (clock : ℝ)^2) * s.R u i j := by
  have hs := scale_pos
  have hc := clock_pos
  have h : (scale : ℝ) * (clock : ℝ) ^ 2 ≠ 0 := by positivity
  unfold Slab.R
  simp only [not_lt.mpr (max_le hi (hj.trans hi)), ↓reduceIte, mul_div_cancel₀ _ h]

-- The triangular evaluation computes the five sums on the stored square.
theorem table_eq (s : Slab) (u : ℝ) :
    total s (1-u) u (s.B u * (clock : ℝ)^2) ((clock : ℝ)^2) 30 =
      ⟨weight s u 17 (sizeTerm s u) * scale * ((clock : ℝ)^2)^30,
       weight s u 17 (sameTerm s u) * scale * ((clock : ℝ)^2)^30,
       weight s u 17 (mixTerm s u) * scale * ((clock : ℝ)^2)^30,
       weight s u 17 (posTerm s u) * (scale * (clock : ℝ)^2) * ((clock : ℝ)^2)^30,
       weight s u 17 (negTerm s u) * (scale * (clock : ℝ)^2) * ((clock : ℝ)^2)^30⟩ := by
  ext
  · apply project (X := Moments.size) (f := sizeTerm s u) (fun _ _ _ _ => rfl) rfl
    · intro v i j _ hj hi
      simp only [addCell, sizeTerm, eval_U s u hj hi, Nat.cast_add]
      ring
    · intro i j; rw [sizeTerm, sizeTerm, s.U_symm u i j, add_comm]
  · apply project (X := Moments.same) (f := sameTerm s u) (fun _ _ _ _ => rfl) rfl
    · intro v i j _ hj hi
      simp only [addCell, sameTerm, falling, eval_U s u hj hi, Nat.cast_add, Nat.cast_mul]
      ring
    · intro i j; rw [sameTerm, sameTerm, s.U_symm u i j, add_comm]
  · apply project (X := Moments.mixed) (f := mixTerm s u) (fun _ _ _ _ => rfl) rfl
    · intro v i j _ hj hi
      simp only [addCell, mixTerm, eval_U s u hj hi, Nat.cast_mul]
      ring
    · intro i j; rw [mixTerm, mixTerm, s.U_symm u i j, mul_comm (i : ℝ)]
  · apply project (X := Moments.pos) (f := posTerm s u) (fun _ _ _ _ => rfl) rfl
    · intro v i j _ hj hi
      simp only [addCell, posTerm, max_eq_left hj, eval_R s u hj hi]
      ring
    · intro i j; rw [posTerm, posTerm, s.R_symm u i j, max_comm]
  · apply project (X := Moments.neg) (f := negTerm s u) (fun _ _ _ _ => rfl) rfl
    · intro v i j _ hj hi
      simp only [addCell, negTerm, min_eq_right hj, eval_R s u hj hi]
      ring
    · intro i j; rw [negTerm, negTerm, s.R_symm u i j, min_comm]

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Rates
