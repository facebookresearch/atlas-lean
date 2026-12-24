/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import MathlibExt.NumberTheory.QuadraticPackingPolynomials
public import MathlibExt.NumberTheory.QuadraticPackingPolynomialsShearedCriterion
public import MathlibExt.NumberTheory.QuadraticPackingPolynomialsStaircaseCongruence
public import MathlibExt.NumberTheory.QuadraticPackingPolynomialRationalForm
public import MathlibExt.NumberTheory.QuadraticPackingPolynomialsQuadraticPackingPolynomialFirstStepValue

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Form of a quadratic packing polynomial on a sector

This module proves `MetaMathlibExt.quadraticPackingPolynomial_sector_form`.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

open quadraticPackingPolynomial_staircase_congruence

private theorem count_diagonals_le {L : Type} [Fintype L] {a c : ℕ}
    {f : L × (ℕ × ℕ) → ℕ} (hf : Function.Injective f)
    (hupper : ∀ p, 2 * f p ≤ a * (p.2.1 + p.2.2) ^ 2 + c * (p.2.1 + p.2.2 + 1)) :
    Fintype.card L ≤ a := by
  classical
  let M := Fintype.card L
  let R := 2 * (M + c + a + 3)
  let s := (Finset.univ : Finset L) ×ˢ rows R
  have mem (p : L × ℕ × ℕ) : p ∈ s ↔ p.2.1 + p.2.2 < R := by simp [s, mem_rows]
  have hcard : (s.image f).card * 2 = M * R * (R + 1) := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_product, mul_assoc, rows_card]
    simp [M, mul_assoc]
  have hbig : (M + c) * R + c + 3 < R ^ 2 := by dsimp [R]; nlinarith
  by_contra! h
  let U := a * R ^ 2 + c * (R + 1)
  have hsub : s.image f ⊆ Finset.range (U / 2 + 1) := by
    rintro _ hf'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hf'
    have ht := (mem p).mp hp
    have hU : 2 * f p ≤ U := (hupper p).trans (by dsimp [U]; gcongr)
    simp only [Finset.mem_range]
    omega
  have hsize := Finset.card_le_card hsub
  rw [Finset.card_range] at hsize
  have hcard' : M * R * (R + 1) ≤ U + 2 := by omega
  have hgap := Nat.mul_le_mul_right (R ^ 2) (show a + 1 ≤ M from h)
  dsimp only [U] at hcard'
  nlinarith [Nat.zero_le (M * R)]

private theorem count_diagonals_ge {L : Type} [Fintype L] {a c : ℕ}
    {f : L × (ℕ × ℕ) → ℕ} (hf : Function.Surjective f) (ha : 0 < a)
    (hlower : ∀ p, a * (p.2.1 + p.2.2) ^ 2 ≤ 2 * f p + c * (p.2.1 + p.2.2 + 1)) :
    a ≤ Fintype.card L := by
  classical
  let M := Fintype.card L
  let R := 2 * (M + c + a + 3)
  let s := (Finset.univ : Finset L) ×ˢ rows R
  have mem (p : L × ℕ × ℕ) : p ∈ s ↔ p.2.1 + p.2.2 < R := by simp [s, mem_rows]
  have hcard : (s.image f).card * 2 ≤ M * R * (R + 1) := by
    calc
      _ ≤ s.card * 2 := Nat.mul_le_mul_right 2 (Finset.card_image_le)
      _ = _ := by rw [Finset.card_product, mul_assoc, rows_card]; simp [M, mul_assoc]
  have hbig : (M + c) * R + c + 3 < R ^ 2 := by dsimp [R]; nlinarith
  by_contra! h
  let V := (a * R ^ 2 - c * (R + 1)) / 2
  have hsub : Finset.range V ⊆ s.image f := by
    intro z hz
    obtain ⟨p, rfl⟩ := hf z
    refine Finset.mem_image.mpr ⟨p, (mem p).mpr ?_, rfl⟩
    by_contra! ht
    let t := p.2.1 + p.2.2
    have ht' : R ≤ t := ht
    have hR : c ≤ a * (t + R) := by
      have hRc : c ≤ R := by dsimp [R]; omega
      exact hRc.trans ((by omega : R ≤ t + R).trans (Nat.le_mul_of_pos_left _ ha))
    have hmono := Nat.mul_le_mul_right (t - R) hR
    have htR := Nat.sub_add_cancel ht'
    have hdiff : a * R ^ 2 + c * (t + 1) ≤ a * t ^ 2 + c * (R + 1) := by
      zify at hmono ⊢
      push_cast [Nat.cast_sub ht'] at hmono
      nlinarith
    have hlow : a * t ^ 2 ≤ 2 * f p + c * (t + 1) := hlower p
    have hv : f p < (a * R ^ 2 - c * (R + 1)) / 2 := Finset.mem_range.mp hz
    omega
  have hsize := Finset.card_le_card hsub
  rw [Finset.card_range] at hsize
  dsimp [V] at hsize
  have hcard' : a * R ^ 2 ≤ M * R * (R + 1) + c * (R + 1) + 2 := by omega
  have hgap := Nat.mul_le_mul_right (R ^ 2) (show M + 1 ≤ a from h)
  nlinarith

private theorem integral_values_sector {α : ℝ} (hα : 0 < α)
    {P : ℝ → ℝ → ℝ} (hP : IsQuadraticPackingPolynomial (sectorLatticePoints α) P)
    (x y : ℤ) : ∃ z : ℤ, (z : ℝ) = P x y := by
  obtain ⟨a, b, c, d, e, f, -, h⟩ := hP.1
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / α)
  have hmα : 1 < α * (m : ℝ) := by
    have := (div_lt_iff₀ hα).mp hm
    nlinarith
  let u : ℤ := m
  let t : ℤ := max 0 (max (-y) ⌈((y : ℝ) - α * x) / (α * u - 1)⌉)
  have H (j : ℤ) (hj : 1 ≤ j) :
      ∃ w : ℕ, (w : ℝ) = P (x + (j * t : ℤ) * u) (y + j * t : ℤ) := by
    have ht : 0 ≤ t ∧ -y ≤ t ∧ ⌈((y : ℝ) - α * x) / (α * u - 1)⌉ ≤ t := by
      dsimp [t]; omega
    have hjt : t ≤ j * t := le_mul_of_one_le_left ht.1 hj
    have hy : 0 ≤ y + j * t := by omega
    have htR : ((y : ℝ) - α * x) / (α * u - 1) ≤ (j * t : ℤ) :=
      (Int.le_ceil _).trans (by exact_mod_cast ht.2.2.trans hjt)
    have hu : 0 < α * (u : ℝ) - 1 := by dsimp [u]; exact sub_pos.mpr hmα
    have hbound := (div_le_iff₀ hu).mp htR
    obtain ⟨w, hw⟩ := hP.exists_nat_eq
      (show (((x + (j * t) * u : ℤ) : ℝ), ((y + j * t : ℤ) : ℝ)) ∈
        sectorLatticePoints α from ⟨_, _, rfl, by exact_mod_cast hy, by
          push_cast at hbound ⊢; nlinarith⟩)
    exact ⟨w, by simpa only [Prod.fst, Prod.snd, Int.cast_add, Int.cast_mul] using hw⟩
  obtain ⟨w₁, h₁⟩ := H 1 le_rfl
  obtain ⟨w₂, h₂⟩ := H 2 (by decide)
  obtain ⟨w₃, h₃⟩ := H 3 (by decide)
  refine ⟨3 * (w₁ : ℤ) - 3 * w₂ + w₃, ?_⟩
  push_cast at *
  rw [h₁, h₂, h₃]
  simp only [h]
  ring

private theorem integral_coefficients_sector {α : ℝ} (hα : 0 < α)
    {P : ℝ → ℝ → ℝ} (hP : IsQuadraticPackingPolynomial (sectorLatticePoints α) P) :
    ∃ A B C D E F : ℤ, ∀ x y, 2 * P x y =
      A * x ^ 2 + 2 * B * x * y + C * y ^ 2 + D * x + E * y + F := by
  obtain ⟨a, b, c, d, e, f, -, h⟩ := hP.1
  choose z hz using integral_values_sector hα hP
  let A := z 1 0 + z (-1) 0 - 2 * z 0 0
  let B := z 1 1 - z 1 0 - z 0 1 + z 0 0
  let C := z 0 1 + z 0 (-1) - 2 * z 0 0
  let D := z 1 0 - z (-1) 0
  let E := z 0 1 - z 0 (-1)
  let F := 2 * z 0 0
  have hA : (A : ℝ) = 2 * a := by simp [A, hz, h]; ring
  have hB : (B : ℝ) = b := by simp [B, hz, h]; ring
  have hC : (C : ℝ) = 2 * c := by simp [C, hz, h]; ring
  have hD : (D : ℝ) = 2 * d := by simp [D, hz, h]; ring
  have hE : (E : ℝ) = 2 * e := by simp [E, hz, h]; ring
  have hF : (F : ℝ) = 2 * f := by simp [F, hz, h]
  refine ⟨A, B, C, D, E, F, fun x y => ?_⟩
  rw [hA, hB, hC, hD, hE, hF, h]
  ring

private theorem sector_mono {α β : ℝ} (hα : 0 < α) (h : α ≤ β) :
    sectorLatticePoints α ⊆ sectorLatticePoints β := by
  rintro _ ⟨x, y, rfl, hy, hxy⟩
  have hx : 0 ≤ (x : ℝ) := by
    by_contra! hx
    have := mul_neg_of_pos_of_neg hα hx
    linarith
  exact ⟨x, y, rfl, hy, hxy.trans (mul_le_mul_of_nonneg_right h hx)⟩

private theorem positive_sector {α : ℝ} (hα : 0 < α) {P : ℝ → ℝ → ℝ}
    (hP : IsQuadraticPackingPolynomial (sectorLatticePoints α) P)
    {A B C D E F : ℤ} (hform : ∀ x y : ℝ, 2 * P x y =
      A * x ^ 2 + 2 * B * x * y + C * y ^ 2 + D * x + E * y + F) :
    0 < A ∧ A * C = B ^ 2 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / α)
  have hmR : 0 < (m : ℝ) := (div_pos zero_lt_one hα).trans hm
  have hmN : 0 < m := by exact_mod_cast hmR
  have hq : (1 : ℝ) / m < α := by
    rw [div_lt_iff₀ hmR]
    have := (div_lt_iff₀ hα).mp hm
    nlinarith
  let H := A * m + B
  let K := A * m ^ 2 + 2 * B * m + C
  let J := D * m + E
  have hgeom (x y : ℤ) : (poly A H K D J F x y : ℝ) =
      2 * P (x + m * y) y := by
    rw [hform]
    dsimp [poly, H, K, J]
    push_cast
    ring
  have hmem (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      ((x + (m : ℝ) * y), (y : ℝ)) ∈ sectorLatticePoints α := by
    apply sector_mono (div_pos zero_lt_one hmR) hq.le
    have hc : InCone m 1 (x + m * y) y := ⟨hy, by
      simp only [Nat.cast_one, one_mul]; nlinarith [mul_nonneg (Int.natCast_nonneg m) hx]⟩
    simpa using cone_mem hmN hc
  have hinj : QuadInjective (poly A H K D J F) := by
    intro x y u v hx hy hu hv heq
    have hval := congrArg (Int.cast (R := ℝ)) heq
    rw [hgeom, hgeom] at hval
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj
      (hP.2.injOn (hmem _ _ hx hy) (hmem _ _ hu hv) (by dsimp; linarith))
    have hy' : y = v := by exact_mod_cast h₂
    subst v
    exact ⟨by exact_mod_cast (add_right_cancel h₁), rfl⟩
  have hnn (x : ℤ) (hx : 0 ≤ x) : 0 ≤ poly A H K D J F x 0 := by
    obtain ⟨t, ht⟩ := hP.exists_nat_eq (hmem x 0 hx le_rfl)
    have hg := hgeom x 0
    have : 0 ≤ (poly A H K D J F x 0 : ℝ) := by rw [hg, ← ht]; positivity
    exact_mod_cast this
  obtain ⟨hA, _, hdet⟩ := positive_coefficients hinj hnn
  refine ⟨hA, ?_⟩
  dsimp [K, H] at hdet
  linear_combination hdet

private theorem count_polynomial {L : Type} [Fintype L] {a : ℕ} (ha : 0 < a)
    (z : L × ℕ × ℕ → ℤ) (D E F : L → ℤ)
    (heq : ∀ (l : L) (u v : ℕ), 2 * z (l, u, v) =
      a * (u + v : ℤ) ^ 2 + D l * u + E l * v + F l) :
    ((∀ p, 0 ≤ z p) → Function.Injective z → Fintype.card L ≤ a) ∧
      ((∀ n : ℕ, ∃ p, z p = n) → a ≤ Fintype.card L) := by
  classical
  let c := ∑ l : L, ((D l).natAbs + (E l).natAbs + (F l).natAbs)
  have h (l : L) : (D l).natAbs + (E l).natAbs + (F l).natAbs ≤ c :=
    Finset.single_le_sum (f := fun l : L => (D l).natAbs + (E l).natAbs + (F l).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  have hlim (l : L) (u v : ℕ) :
      |D l * u + E l * v + F l| ≤ (c : ℤ) * (u + v + 1) := by
    have hc : |D l| + |E l| + |F l| ≤ (c : ℤ) := by
      have hh := Int.ofNat_le.mpr (h l)
      simpa using hh
    have hu : |D l| ≤ (c : ℤ) := by linarith [abs_nonneg (E l), abs_nonneg (F l)]
    have hv : |E l| ≤ (c : ℤ) := by linarith [abs_nonneg (D l), abs_nonneg (F l)]
    have hw : |F l| ≤ (c : ℤ) := by linarith [abs_nonneg (D l), abs_nonneg (E l)]
    calc _ ≤ |D l * u| + |E l * v| + |F l| := by grw [abs_add_le, abs_add_le]
         _ ≤ (c : ℤ) * (u + v + 1) := by
           simp only [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
           nlinarith [mul_le_mul_of_nonneg_right hu (Int.natCast_nonneg u),
             mul_le_mul_of_nonneg_right hv (Int.natCast_nonneg v)]
  let f := fun p => (z p).toNat
  constructor
  · intro hnonneg hinj
    apply count_diagonals_le (f := f) (c := c)
    · intro p q hpq
      apply hinj
      have h := congrArg (Nat.cast (R := ℤ)) hpq
      change ((z p).toNat : ℤ) = (z q).toNat at h
      simpa only [Int.toNat_of_nonneg (hnonneg p), Int.toNat_of_nonneg (hnonneg q)] using h
    · rintro ⟨l, u, v⟩
      have hz : (f (l, u, v) : ℤ) = z (l, u, v) := Int.toNat_of_nonneg (hnonneg _)
      zify
      rw [hz]
      linarith [(abs_le.mp (hlim l u v)).2, heq l u v]
  · intro hsurj
    refine count_diagonals_ge (f := f) (c := c) ?_ ha ?_
    · intro n
      obtain ⟨p, hp⟩ := hsurj n
      exact ⟨p, by simp [f, hp]⟩
    · rintro ⟨l, u, v⟩
      have hz : z (l, u, v) ≤ (f (l, u, v) : ℤ) := Int.self_le_toNat _
      zify
      linarith [(abs_le.mp (hlim l u v)).1, heq l u v]

private theorem count_sector {α : ℝ} (hα : 0 < α) {P : ℝ → ℝ → ℝ}
    (hP : IsQuadraticPackingPolynomial (sectorLatticePoints α) P)
    {A B C D E F : ℤ} (hform : ∀ x y : ℝ, 2 * P x y =
      A * x ^ 2 + 2 * B * x * y + C * y ^ 2 + D * x + E * y + F)
    (hA : 0 < A) (hdisc : A * C = B ^ 2) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hH : 0 < A * m + B * n) :
    (((n : ℝ) / m ≤ α) → (n : ℤ) ≤ A * m + B * n) ∧
      ((α ≤ (n : ℝ) / m) → A * m + B * n ≤ n) := by
  classical
  let H := A * m + B * n
  let a := A.toNat
  let b := H.toNat
  have ha : (a : ℤ) = A := Int.toNat_of_nonneg hA.le
  have hb : (b : ℤ) = H := Int.toNat_of_nonneg hH.le
  have ha' : 0 < a := by omega
  have hb' : 0 < b := by omega
  have : NeZero a := ⟨ha'.ne'⟩
  have : NeZero b := ⟨hb'.ne'⟩
  let L := Fin n × Fin b × Fin a
  let coord : L × ℕ × ℕ → ℝ × ℝ := conePoint m n ∘ refineCoords n a b
  have hc : Set.BijOn coord Set.univ (sectorLatticePoints ((n : ℝ) / m)) :=
    (conePoint_bij hm hn).comp (refineCoords_bij n a b).bijOn_univ
  let X (l : L) : ℤ := baseX m n l.1 + (l.2.1 : ℕ) + (l.2.2 : ℕ) * m
  let Y (l : L) : ℤ := (l.2.2 : ℕ) * n + (l.1 : ℕ)
  let d (l : L) := 2 * A * X l + 2 * B * Y l + D
  let e (l : L) := 2 * B * X l + 2 * C * Y l + E
  choose z hz using integral_values_sector hα hP
  let f : L × ℕ × ℕ → ℤ := fun ⟨l, u, v⟩ =>
    z (X l + (u : ℤ) * b + (v : ℤ) * a * m) (Y l + (v : ℤ) * a * n)
  have hf (p : L × ℕ × ℕ) : (f p : ℝ) = P (coord p).1 (coord p).2 := by
    obtain ⟨⟨r, s, t⟩, u, v⟩ := p
    dsimp only [f]
    rw [hz]
    congr 1 <;> dsimp [coord, conePoint, refineCoords, X, Y] <;> push_cast <;> ring
  have hcount := count_polynomial (show 0 < a * b ^ 2 by positivity) f
    (fun l => H * d l) (fun l => A * (m * d l + n * e l))
    (fun l => poly A B C D E F (X l) (Y l)) (by
      intro l u v
      let x := X l + (u : ℤ) * b + (v : ℤ) * a * m
      let y := Y l + (v : ℤ) * a * n
      have heq : (2 : ℤ) * f (l, u, v) = poly A B C D E F x y := by
        apply Int.cast_injective (α := ℝ)
        push_cast
        change 2 * (z x y : ℝ) = _
        rw [hz, hform]
        simp [poly]
      rw [heq]
      dsimp only [poly, x, y, d, e]
      push_cast
      rw [ha, hb]
      dsimp only [H]
      linear_combination (v : ℤ) ^ 2 * A * (n : ℤ) ^ 2 * hdisc)
  have hq : 0 < (n : ℝ) / m := div_pos (by exact_mod_cast hn) (by exact_mod_cast hm)
  constructor
  · intro hinner
    have hmem (p) : coord p ∈ sectorLatticePoints α :=
      sector_mono hq hinner (hc.mapsTo (Set.mem_univ p))
    have hnonneg (p) : 0 ≤ f p := by
      obtain ⟨w, hw⟩ := hP.exists_nat_eq (hmem p)
      have hval : (f p : ℝ) = w := (hf p).trans hw.symm
      exact_mod_cast (show 0 ≤ (f p : ℝ) by rw [hval]; positivity)
    have hinj : Function.Injective f := by
      intro p q heq
      apply hc.injOn (Set.mem_univ p) (Set.mem_univ q)
      apply hP.2.injOn (hmem p) (hmem q)
      dsimp only
      rw [← hf, ← hf, heq]
    have hcard : n * b * a ≤ a * b ^ 2 := by
      simpa [L, Nat.mul_assoc] using hcount.1 hnonneg hinj
    have hnb : n ≤ b := by
      apply (mul_le_mul_iff_left₀ (Nat.mul_pos hb' ha')).mp
      nlinarith only [hcard]
    have hnbZ : (n : ℤ) ≤ b := by exact_mod_cast hnb
    simpa only [hb] using hnbZ
  · intro houter
    have hsurj (w : ℕ) : ∃ p, f p = w := by
      obtain ⟨p, hp, hval⟩ := hP.2.surjOn (Set.mem_range_self w)
      obtain ⟨q, -, hcoord⟩ := hc.surjOn (sector_mono hα houter hp)
      refine ⟨q, ?_⟩
      apply Int.cast_injective (α := ℝ)
      rw [hf, hcoord]
      exact hval
    have hcard : a * b ^ 2 ≤ n * b * a := by
      simpa [L, Nat.mul_assoc] using hcount.2 hsurj
    have hbn : b ≤ n := by
      apply (mul_le_mul_iff_left₀ (Nat.mul_pos hb' ha')).mp
      nlinarith only [hcard]
    have hbnZ : (b : ℤ) ≤ n := by exact_mod_cast hbn
    simpa only [hb] using hbnZ

private theorem rational_between {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ x < (n : ℝ) / m ∧ (n : ℝ) / m < y := by
  obtain ⟨q, hqx, hqy⟩ := exists_rat_btwn hxy
  have hq : 0 < q := by exact_mod_cast hx.trans_lt hqx
  have hnum : 0 < q.num := Rat.num_pos.mpr hq
  have hn : 0 < q.num.toNat := by omega
  have heq : (q.num.toNat : ℝ) / q.den = q := by
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast Int.toNat_of_nonneg hnum.le
  exact ⟨q.den, q.num.toNat, q.pos, hn, heq ▸ hqx, heq ▸ hqy⟩

private theorem slope_relation {α : ℝ} (hα : 0 < α) {P : ℝ → ℝ → ℝ}
    (hP : IsQuadraticPackingPolynomial (sectorLatticePoints α) P)
    {A B C D E F : ℤ} (hform : ∀ x y : ℝ, 2 * P x y =
      A * x ^ 2 + 2 * B * x * y + C * y ^ 2 + D * x + E * y + F)
    (hA : 0 < A) (hdisc : A * C = B ^ 2) : α = (A : ℝ) / (1 - B) := by
  have hAR : 0 < (A : ℝ) := by exact_mod_cast hA
  have hB : B < 1 := by
    by_contra! hB
    obtain ⟨m, n, hm, hn, hq, -⟩ := rational_between hα.le (lt_add_one α)
    have hH : 0 < A * (m : ℤ) + B * n := by
      have hBm : 0 ≤ B * (n : ℤ) := mul_nonneg (by omega) (by positivity)
      exact add_pos_of_pos_of_nonneg (mul_pos hA (by exact_mod_cast hm)) hBm
    have hc := (count_sector hα hP hform hA hdisc hm hn hH).2 hq.le
    have hBn : (n : ℤ) ≤ B * n := le_mul_of_one_le_left (by positivity) hB
    nlinarith [mul_pos hA (show (0 : ℤ) < m by exact_mod_cast hm)]
  have hden : 0 < (1 : ℝ) - B := by exact_mod_cast (sub_pos.mpr hB)
  have htarget : 0 < (A : ℝ) / (1 - B) := div_pos hAR hden
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨m, n, hm, hn, hq₁, hq₂⟩ := rational_between htarget.le hlt
    have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
    have hH : 0 < A * (m : ℤ) + B * n := by
      -- Injectivity rules out a kernel ray inside this smaller sector.
      let H := A * (m : ℤ) + B * n
      let K := A * (m : ℤ) ^ 2 + 2 * B * m * n + C * (n : ℤ) ^ 2
      let J := D * (m : ℤ) + E * n
      have hgeom (x y : ℤ) : (poly A H K D J F x y : ℝ) =
          2 * P (x + m * y) (n * y) := by
        rw [hform]
        dsimp [poly, H, K, J]
        push_cast
        ring
      have hmem (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
          ((x + (m : ℝ) * y), ((n : ℝ) * y)) ∈ sectorLatticePoints α := by
        apply sector_mono (div_pos (by exact_mod_cast hn) hmR) hq₂.le
        have hc : InCone m n (x + m * y) (n * y) := ⟨by positivity, by
          nlinarith [mul_nonneg (Int.natCast_nonneg n) hx]⟩
        simpa using cone_mem hm hc
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have hinj : QuadInjective (poly A H K D J F) := by
        intro x y u v hx hy hu hv heq
        have hval := congrArg (Int.cast (R := ℝ)) heq
        rw [hgeom, hgeom] at hval
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj
          (hP.2.injOn (hmem _ _ hx hy) (hmem _ _ hu hv) (by dsimp; linarith))
        have hy' := mul_left_cancel₀ hnR h₂
        rw [hy', add_left_inj] at h₁
        exact ⟨by exact_mod_cast h₁, by exact_mod_cast hy'⟩
      have hnn (x : ℤ) (hx : 0 ≤ x) : 0 ≤ poly A H K D J F x 0 := by
        obtain ⟨t, ht⟩ := hP.exists_nat_eq (hmem x 0 hx le_rfl)
        have hg := hgeom x 0
        have : 0 ≤ (poly A H K D J F x 0 : ℝ) := by rw [hg, ← ht]; positivity
        exact_mod_cast this
      exact (positive_coefficients hinj hnn).2.1
    have hcZ := (count_sector hα hP hform hA hdisc hm hn hH).1 hq₂.le
    have hc : (n : ℝ) ≤ A * m + B * n := by exact_mod_cast hcZ
    have hq := (div_lt_iff₀ hden).mp hq₁
    have hratio : (n : ℝ) / m * (1 - B) ≤ A := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hmR).mpr
      nlinarith
    linarith
  · by_contra! hlt
    obtain ⟨m, n, hm, hn, hq₁, hq₂⟩ := rational_between hα.le hlt
    have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
    have hratio := (lt_div_iff₀ hden).mp hq₂
    have hineq : (n : ℝ) * (1 - B) < A * m := by
      have h := mul_lt_mul_of_pos_right hratio hmR
      have hm0 := hmR.ne'
      field_simp [hm0] at h
      nlinarith
    have hH : 0 < A * (m : ℤ) + B * n := by
      have : 0 < (A : ℝ) * m + B * n := by
        nlinarith [show (0 : ℝ) < n by exact_mod_cast hn]
      exact_mod_cast this
    have hcZ := (count_sector hα hP hform hA hdisc hm hn hH).2 hq₁.le
    have hc : (A : ℝ) * m + B * n ≤ n := by exact_mod_cast hcZ
    linarith

end Helpers

/-- **Form of a quadratic packing polynomial on a sector (Gjaldbæk).** Let $\alpha > 0$ be a real
number and let $P$ be a quadratic packing polynomial on the lattice sector $I(\alpha)$. Then there
are integers $A, B, C, D, E, F$ with $A > 0$, $B^2 = AC$ and $\alpha = A/(1 - B)$ such that for
all real $x, y$
$$P(x, y) = \tfrac{A}{2} x(x - 1) + Bxy + \tfrac{C}{2} y(y - 1) + Dx + Ey + F.$$
In particular $\alpha$ is rational.

Source: Brandt and Gjaldbæk, *Classification of Quadratic Packing Polynomials on Sectors of
R^2*, INTEGERS 25 (2025), Article A81, Theorem 1 (`integers-2025-A81-thm-1`). -/
public theorem quadraticPackingPolynomial_sector_form {α : ℝ} (hα : 0 < α)
    {P : ℝ → ℝ → ℝ} (hP : IsQuadraticPackingPolynomial (sectorLatticePoints α) P) :
    ∃ A B C D E F : ℤ,
      (∀ x y, P x y = (A : ℝ) / 2 * x * (x - 1) + B * x * y + (C : ℝ) / 2 * y * (y - 1) +
        D * x + E * y + F) ∧
      0 < A ∧ B ^ 2 = A * C ∧ α = (A : ℝ) / (1 - B)
    := by
  obtain ⟨A, B, C, d, e, f, hform⟩ := integral_coefficients_sector hα hP
  obtain ⟨hA, hdisc⟩ := positive_sector hα hP hform
  have hslope := slope_relation hα hP hform hA hdisc
  obtain ⟨F, hF⟩ := integral_values_sector hα hP 0 0
  obtain ⟨X, hX⟩ := integral_values_sector hα hP 1 0
  obtain ⟨Y, hY⟩ := integral_values_sector hα hP 0 1
  refine ⟨A, B, C, X - F, Y - F, F, ?_, hA, hdisc.symm, hslope⟩
  intro x y
  have h₀ := hform 0 0
  have h₁ := hform 1 0
  have h₂ := hform 0 1
  norm_num only [Int.cast_zero, Int.cast_one] at hF hX hY
  rw [← hF] at h₀
  rw [← hX] at h₁
  rw [← hY] at h₂
  push_cast
  linear_combination hform x y / 2 - x * h₁ / 2 - y * h₂ / 2 + (x + y - 1) * h₀ / 2

end

end MetaMathlibExt
