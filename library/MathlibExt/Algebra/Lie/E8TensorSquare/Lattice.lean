/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Lie.E8TensorSquare.Action

/-!
# Dominant vectors of the root lattice of type `E₈`

Reflections, heights, fundamental weights, an induction principle that moves a lattice vector
to a dominant one, and the list of the dominant vectors of norm at most `10`.
-/

@[expose] public section

open Module Set

namespace MathlibExt.Algebra.Lie.E8TensorSquare

/-- The form `ip` is compatible with subtraction in its second argument. -/
theorem ip_sub_right (x y z : Q) : ip x (y - z) = ip x y - ip x z := by
  rw [sub_eq_add_neg, ip_add_right, ip_neg_right, sub_eq_add_neg]

/-- The form `ip` is compatible with subtraction in its first argument. -/
theorem ip_sub_left (x y z : Q) : ip (x - y) z = ip x z - ip y z := by
  rw [sub_eq_add_neg, ip_add_left, ip_neg_left, sub_eq_add_neg]

/-- The form `ip` is homogeneous in its second argument. -/
theorem ip_zsmul_right (x : Q) (c : ℤ) (y : Q) : ip x (c • y) = c * ip x y := by
  simp only [ip, B, Pi.smul_apply, smul_eq_mul]; ring

/-- The form `ip` is homogeneous in its first argument. -/
theorem ip_zsmul_left (c : ℤ) (x : Q) (y : Q) : ip (c • x) y = c * ip x y := by
  simp only [ip, B, Pi.smul_apply, smul_eq_mul]; ring

/-- The form `ip` commutes with finite sums in its second argument. -/
theorem ip_sum_right {κ : Type*} (x : Q) (s : Finset κ) (y : κ → Q) :
    ip x (∑ k ∈ s, y k) = ∑ k ∈ s, ip x (y k) :=
  map_sum (AddMonoidHom.mk' (ip x) (ip_add_right x)) y s

/-- The map `x ↦ x - ip b x • b`, which is the reflection in `b` when `b` is a root. -/
def srefl (b x : Q) : Q := x - ip b x • b

/-- The reflection in a root is an involution. -/
theorem srefl_srefl {b : Q} (hb : IsRoot b) (x : Q) : srefl b (srefl b x) = x := by
  rw [srefl, srefl, ip_sub_right, ip_zsmul_right, hb.ip_self]
  module

/-- The reflection in a root preserves the form `ip`. -/
theorem ip_srefl_srefl {b : Q} (hb : IsRoot b) (x y : Q) :
    ip (srefl b x) (srefl b y) = ip x y := by
  simp only [srefl, ip_sub_right, ip_sub_left, ip_zsmul_right, ip_zsmul_left, hb.ip_self,
    ip_comm x b]
  ring

/-- The reflection in a root preserves the norm. -/
theorem ip_srefl {b : Q} (hb : IsRoot b) (x : Q) : ip (srefl b x) (srefl b x) = ip x x :=
  ip_srefl_srefl hb x x

/-- The height of a lattice vector, the sum of its coordinates. -/
def ht (x : Q) : ℤ := ∑ i, x i

private theorem ht_srefl (i : Fin 8) (x : Q) : ht (srefl (al i) x) = ht x - ip (al i) x := by
  simp only [ht, srefl, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  simp [al]

-- Half the sum of the positive roots.
private def rho : Q := ![46, 68, 91, 135, 110, 84, 57, 29]

private theorem ip_rho (x : Q) : ip rho x = ht x := by
  simp [ip, B, rho, ht, Fin.sum_univ_eight]
  ring

/-- The Cauchy–Schwarz inequality for the form `ip`. -/
theorem cauchy (x y : Q) : ip x y ^ 2 ≤ ip x x * ip y y := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => vec2 x k) (fun k => vec2 y k)
  have h1 := vec2_dot x y
  have h2 := vec2_dot x x
  have h3 := vec2_dot y y
  simp only [sq] at h ⊢
  rw [h1, h2, h3] at h
  nlinarith

private theorem ht_le (x : Q) : ht x ≤ 620 * ip x x := by
  have h := cauchy rho x
  rw [ip_rho, show ip rho rho = 620 by decide] at h
  have h0 := ip_self_nonneg x
  by_contra hlt
  push Not at hlt
  nlinarith

/-- A lattice vector is dominant if its pairings with the simple roots are nonnegative. -/
def Dominant (x : Q) : Prop := ∀ i, 0 ≤ ip (al i) x

/-- Induction from dominant vectors along simple reflections that raise the height. -/
theorem dominant_induction {p : Q → Prop} (h1 : ∀ x, Dominant x → p x)
    (h2 : ∀ i x, ip (al i) x < 0 → p (srefl (al i) x) → p x) (x : Q) : p x := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 620 * ip x x - ht x = n :=
    ⟨(620 * ip x x - ht x).toNat, by have := ht_le x; omega⟩
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hd : Dominant x
    · exact h1 x hd
    · simp only [Dominant, not_forall, not_le] at hd
      obtain ⟨i, hi⟩ := hd
      refine h2 i x hi ?_
      have h3 := ht_le (srefl (al i) x)
      rw [ip_srefl (isRoot_al i), ht_srefl] at h3
      refine ih (620 * ip x x - (ht x - ip (al i) x)).toNat (by omega) (srefl (al i) x) ?_
      rw [ip_srefl (isRoot_al i), ht_srefl]
      omega

/-- The fundamental weights in terms of the simple roots. -/
def fw : Fin 8 → Q :=
  ![![4, 5, 7, 10, 8, 6, 4, 2], ![5, 8, 10, 15, 12, 9, 6, 3], ![7, 10, 14, 20, 16, 12, 8, 4],
    ![10, 15, 20, 30, 24, 18, 12, 6], ![8, 12, 16, 24, 20, 15, 10, 5],
    ![6, 9, 12, 18, 15, 12, 8, 4], ![4, 6, 8, 12, 10, 8, 6, 3], ![2, 3, 4, 6, 5, 4, 3, 2]]

/-- A lattice vector is the sum of the fundamental weights scaled by its pairings `ip (al i) x`. -/
theorem eq_sum_fw (x : Q) : x = ∑ i, ip (al i) x • fw i := by
  funext j
  simp only [Fin.sum_univ_eight, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases j <;> simp [fw, ip, B, al] <;> ring

-- The norm of a nonnegative combination of the fundamental weights bounds that of every summand.
private theorem sq_mul_ip_fw_le {n : Fin 8 → ℤ} (hn : ∀ i, 0 ≤ n i) (i : Fin 8) :
    n i ^ 2 * ip (fw i) (fw i) ≤ ip (∑ j, n j • fw j) (∑ j, n j • fw j) := by
  have h0 : ∀ i j, 0 ≤ ip (fw i) (fw j) := by decide
  have h1 : ip (∑ j, n j • fw j) (∑ j, n j • fw j) =
      ∑ i, ∑ j, n i * n j * ip (fw i) (fw j) := by
    rw [ip_sum_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ip_comm, ip_sum_right]
    exact Finset.sum_congr rfl fun j _ => by rw [ip_zsmul_left, ip_zsmul_right]; ring
  have h2 : ∀ i j, 0 ≤ n i * n j * ip (fw i) (fw j) := fun i j =>
    mul_nonneg (mul_nonneg (hn i) (hn j)) (h0 i j)
  rw [h1, sq]
  exact (Finset.single_le_sum (fun j _ => h2 i j) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, n i * n j * ip (fw i) (fw j))
      (fun i _ => Finset.sum_nonneg fun j _ => h2 i j) (Finset.mem_univ i))

/-- A dominant vector of norm at most `10` is one of seven explicit vectors. -/
theorem dominant_small {x : Q} (hx : Dominant x) (h : ip x x ≤ 10) :
    x = 0 ∨ x = fw 7 ∨ x = fw 0 ∨ x = fw 6 ∨ x = 2 • fw 7 ∨ x = fw 1 ∨ x = fw 0 + fw 7 := by
  obtain ⟨n, hn⟩ : ∃ n : Fin 8 → ℤ, n = fun i => ip (al i) x := ⟨_, rfl⟩
  have hn0 : ∀ i, 0 ≤ n i := fun i => by rw [hn]; exact hx i
  have hx' : x = ∑ i, n i • fw i := by rw [hn]; exact eq_sum_fw x
  have hc : ∀ i, n i ≤ (![1, 1, 0, 0, 0, 0, 1, 2] : Q) i := fun i => by
    have h1 : 0 ≤ (![1, 1, 0, 0, 0, 0, 1, 2] : Q) i ∧ 0 ≤ ip (fw i) (fw i) ∧
        10 < ((![1, 1, 0, 0, 0, 0, 1, 2] : Q) i + 1) ^ 2 * ip (fw i) (fw i) := by revert i; decide
    have h2 := (sq_mul_ip_fw_le hn0 i).trans (hx' ▸ h)
    by_contra hlt
    have h3 : ((![1, 1, 0, 0, 0, 0, 1, 2] : Q) i + 1) ^ 2 ≤ n i ^ 2 :=
      pow_le_pow_left₀ (by omega) (by omega) 2
    have h4 := mul_le_mul_of_nonneg_right h3 h1.2.1
    omega
  have z2 : n 2 = 0 := le_antisymm (hc 2) (hn0 2)
  have z3 : n 3 = 0 := le_antisymm (hc 3) (hn0 3)
  have z4 : n 4 = 0 := le_antisymm (hc 4) (hn0 4)
  have z5 : n 5 = 0 := le_antisymm (hc 5) (hn0 5)
  have a0 := hn0 0
  have a1 := hn0 1
  have a6 := hn0 6
  have a7 := hn0 7
  have c0 : n 0 ≤ 1 := hc 0
  have c1 : n 1 ≤ 1 := hc 1
  have c6 : n 6 ≤ 1 := hc 6
  have c7 : n 7 ≤ 2 := hc 7
  rw [Fin.sum_univ_eight, z2, z3, z4, z5] at hx'
  clear hc hn0 hn z2 z3 z4 z5 hx
  generalize n 0 = m0 at *
  generalize n 1 = m1 at *
  generalize n 6 = m6 at *
  generalize n 7 = m7 at *
  subst hx'
  interval_cases m0 <;> interval_cases m1 <;> interval_cases m6 <;> interval_cases m7 <;>
    first
    | exact absurd h (by decide)
    | simp

end MathlibExt.Algebra.Lie.E8TensorSquare
