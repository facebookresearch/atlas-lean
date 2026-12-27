/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.RegularOverpartition
public import MathlibExt.NumberTheory.SquareRepresentationCongruences
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Congruences modulo seven for regular overpartitions

Removing multiples of seven from the overpartition product gives the sixth power of
`θ(-X)` modulo seven. We dissect `θ(X)` by the parity of the square root. The change of
variables `(x, y) ↦ (x + y, x - y)` for two squares then allows us to extract the terms
of degree `4` modulo `16` in the sixth power.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt
namespace regularOverpartition_seven_ramanujan_congruences

private noncomputable abbrev allParts := Nat.Partition.genFun (fun _ _ => (2 : ℤ))
private noncomputable abbrev regular :=
  Nat.Partition.genFun (fun i _ => if 7 ∣ i then (0 : ℤ) else 2)

/-- Splitting off the part sizes divisible by seven. -/
private lemma split_product : regular * expand 7 (by decide) allParts = allParts := by
  let factor (i : ℕ) : ℤ⟦X⟧ := 1 + ∑' j : ℕ, (2 : ℤ) • X ^ (i * (j + 1))
  have h : HasProd (fun i => factor (i + 1)) allParts := Nat.Partition.hasProd_genFun _
  have hc : Continuous (expand 7 (by decide) (R := ℤ)) := by
    rw [continuous_iff_continuousAt]
    intro F
    rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
    intro n
    by_cases hd : 7 ∣ n
    · simpa [coeff_expand, hd] using (WithPiTopology.continuous_coeff ℤ (n / 7)).tendsto F
    · simp [coeff_expand, hd]
  let g (i : ℕ) := if 7 ∣ i + 1 then factor (i + 1) else 1
  have hg : HasProd g (expand 7 (by decide) allParts) := by
    let u (i : ℕ) := 7 * i + 6
    have hu : Function.Injective u := by intro a b hab; unfold u at hab; omega
    apply (hu.hasProd_iff (f := g) (fun i hi => ite_eq_right (by
      intro hd
      exact hi ⟨i / 7, by unfold u; omega⟩))).mp
    apply (h.map _ hc).congr_fun
    intro i
    have hi : u i + 1 = 7 * (i + 1) := by unfold u; omega
    simp only [Function.comp_apply, g, hi, dvd_mul_right, ite_true, factor, map_add, map_one]
    have hs : Summable (fun j : ℕ => (2 : ℤ) • (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) :=
      Nat.Partition.summable_genFun_term (fun _ _ => (2 : ℤ)) i
    rw [hs.map_tsum _ hc]
    congr 1
    apply tsum_congr
    intro j
    rw [map_zsmul, map_pow, expand_X, ← pow_mul, mul_assoc]
  have hr : HasProd (fun i => if 7 ∣ i + 1 then 1 else factor (i + 1)) regular := by
    apply (Nat.Partition.hasProd_genFun (fun i _ => if 7 ∣ i then (0 : ℤ) else 2)).congr_fun
    intro i
    by_cases hi : 7 ∣ i + 1 <;> simp [hi, factor, PowerSeries.smul_eq_C_mul]
  exact (hr.mul hg).unique (h.congr_fun fun i => by by_cases hi : 7 ∣ i + 1 <;> simp [g, hi])

/-- The generating series for 7-regular overpartitions agrees coefficientwise modulo seven
with $\theta(-q)^6$, where $\theta(q) = \sum_{m \in \mathbb{Z}} q^{m^2}$.

Source: [Murugan P and Fathima S. N, *Arithmetic Density of Certain ℓ-Regular Overpartitions*
(INTEGERS 25 (2025), Article A3, equation (30))][muruganFathima2025regular]. -/
public lemma reduce_regular :
    map (Int.castRingHom (ZMod 7))
        (Nat.Partition.genFun (fun i _ => if 7 ∣ i then (0 : ℤ) else 2)) =
      map (Int.castRingHom (ZMod 7)) (rescale (-1 : ℤ) (squareThetaSeries ^ 6)) := by
  let sevenPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
  let f := map (Int.castRingHom (ZMod 7))
  have h := congrArg (rescale (-1 : ℤ)) overpartitionOdd_square_recurrence.theta_mul_rescale_genFun
  simp only [map_mul, rescale_rescale, neg_mul_neg, one_mul, rescale_one, RingHom.id_apply,
    map_one] at h
  have hi : f (rescale (-1 : ℤ) squareThetaSeries) * f allParts = 1 := by
    rw [← map_mul, h, map_one]
  have hf : expand 7 (by decide) (f allParts) = f allParts ^ 7 := by
    simpa only [ZMod.card] using FiniteField.PowerSeries.expand_card (f allParts)
  have hs := congrArg f split_product
  rw [map_mul, show f (expand 7 (by decide) allParts) = expand 7 (by decide) (f allParts) from
    map_expand _ _ _ _, hf] at hs
  rw [map_pow, map_pow]
  calc
    f regular = f regular * f allParts ^ 7 * f (rescale (-1 : ℤ) squareThetaSeries) ^ 7 := by
      rw [mul_assoc, ← mul_pow, mul_comm (f allParts), hi, one_pow, mul_one]
    _ = _ := by rw [hs, pow_succ, mul_comm (f allParts), mul_assoc, hi, mul_one]

local notation "θ" => squareThetaSeries
local notation "E" => expand 4 (by decide) squareThetaSeries
local notation "O" => (squareThetaSeries - E)

/-- Doubling the represented number does not change the number of representations by two
squares, since the two coordinates of a representation of an even number have equal parity. -/
private lemma two_squares (n : ℕ) : coeff (2 * n) (θ ^ 2) = coeff n (θ ^ 2) := by
  rw [coeff_squareThetaSeries_sq, coeff_squareThetaSeries_sq]
  have parity (x : ℤ) : x ^ 2 % 2 = x % 2 := by
    rw [sq, Int.mul_emod]
    rcases show x % 2 = 0 ∨ x % 2 = 1 by omega with h | h <;> rw [h] <;> decide
  have same (x y : ℤ) (h : x ^ 2 + y ^ 2 = ((2 * n : ℕ) : ℤ)) : x % 2 = y % 2 := by
    have := parity x
    have := parity y
    omega
  apply congrArg Nat.cast
  symm
  apply Nat.card_congr
  refine {
    toFun := fun ⟨⟨x, y⟩, h⟩ => ⟨(x + y, x - y), ?_⟩
    invFun := fun ⟨⟨x, y⟩, h⟩ => ⟨((x + y) / 2, (x - y) / 2), ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · dsimp at h ⊢
    linear_combination 2 * h
  · have := same x y h
    have ha : x + y = 2 * ((x + y) / 2) := by omega
    have hb : x - y = 2 * ((x - y) / 2) := by omega
    dsimp at h ⊢
    nlinarith [congrArg (fun a : ℤ => a ^ 2) ha, congrArg (fun a : ℤ => a ^ 2) hb]
  · rintro ⟨⟨x, y⟩, _⟩
    ext <;> dsimp <;> omega
  · rintro ⟨⟨x, y⟩, h⟩
    have := same x y h
    ext <;> dsimp <;> omega

/-- At indices divisible by four, dividing an even square root by two gives the
corresponding square root of the reduced index. -/
private lemma theta_four (n : ℕ) : coeff (4 * n) θ = coeff n θ := by
  by_cases hn : n = 0
  · simp [hn]
  have h : 4 * n ∈ (Finset.Icc 1 (4 * n)).image (fun m => m ^ 2) ↔
      n ∈ (Finset.Icc 1 n).image (fun m => m ^ 2) := by
    constructor
    · intro hs
      obtain ⟨m, hm₀, hm⟩ := Finset.mem_image.mp hs
      have hm₁ := (Finset.mem_Icc.mp hm₀).1
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hk : k ^ 2 = n := by nlinarith
        exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr
          ⟨by omega, hk ▸ Nat.le_self_pow (by decide : 2 ≠ 0) k⟩, hk⟩
      · rw [show (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 by ring] at hm
        omega
    · intro hs
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hs
      rw [Finset.mem_Icc] at hm
      exact Finset.mem_image.mpr ⟨2 * m, Finset.mem_Icc.mpr (by omega), by ring⟩
  simp only [coeff_squareThetaSeries, h, hn, mul_eq_zero, OfNat.ofNat_ne_zero, or_self]

private lemma odd_support (n : ℕ) (hn : coeff n O ≠ 0) : n % 4 = 1 := by
  rw [map_sub] at hn
  by_cases hd : 4 ∣ n
  · obtain ⟨n, rfl⟩ := hd
    rw [theta_four, coeff_expand_mul, sub_self] at hn
    contradiction
  rw [coeff_expand_of_not_dvd _ _ _ hd, sub_zero, coeff_squareThetaSeries,
    ite_eq_right (show n ≠ 0 by omega)] at hn
  split_ifs at hn with h
  · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp h
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact (hd ⟨k ^ 2, by ring⟩).elim
    · rw [show (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 by ring]
      omega
  · contradiction

/-- Only the number of odd squares matters for the residue of a sum modulo four. -/
private lemma off_residue (i j n : ℕ) (hn : n % 4 ≠ j % 4) :
    coeff n (E ^ i * O ^ j) = 0 := by
  induction j generalizing n with
  | zero =>
    rw [pow_zero, mul_one, ← map_pow, coeff_expand_of_not_dvd _ _ _ (by omega)]
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, coeff_mul]
    refine Finset.sum_eq_zero fun ⟨a, b⟩ hab => ?_
    have he : a + b = n := Finset.mem_antidiagonal.mp hab
    by_cases hb : coeff b O = 0
    · exact mul_eq_zero_of_right _ hb
    · have := odd_support b hb
      exact mul_eq_zero_of_left (ih a (by omega)) _

/-- Extract the even part of the two-square series. -/
private lemma even_square : E ^ 2 + O ^ 2 = expand 2 two_ne_zero (θ ^ 2) := by
  ext n
  by_cases h : 2 ∣ n
  · obtain ⟨n, rfl⟩ := h
    rw [coeff_expand_mul, ← two_squares, show θ ^ 2 = E ^ 2 + O ^ 2 + 2 * (E ^ 1 * O ^ 1)
      by ring]
    simp only [map_add, coeff_ofNat_mul, off_residue 1 1 (2 * n) (by omega), mul_zero,
      add_zero]
  · have he := off_residue 2 0 n (by omega)
    have ho := off_residue 0 2 n (by omega)
    rw [pow_zero, mul_one] at he
    rw [pow_zero, one_mul] at ho
    rw [coeff_expand_of_not_dvd _ _ _ h, map_add, he, ho, add_zero]

/-- Iterating the even-part identity expresses four odd squares using a series at `X⁴`. -/
private lemma odd_fourth : O ^ 4 = expand 4 (by decide) (8 * (E * O * (E ^ 2 + O ^ 2))) := by
  have he : E ^ 2 = expand 2 two_ne_zero (E ^ 2 + O ^ 2) := by
    rw [even_square, ← expand_mul, map_pow]
  have h : O ^ 2 = expand 2 two_ne_zero (2 * (E * O)) := by
    calc
      O ^ 2 = expand 2 two_ne_zero (θ ^ 2) - E ^ 2 := by rw [← even_square, add_sub_cancel_left]
      _ = _ := by rw [he, ← map_sub]; congr 1; ring
  calc
    O ^ 4 = (O ^ 2) ^ 2 := by ring
    _ = expand 2 two_ne_zero (4 * (E ^ 2 * O ^ 2)) := by
      conv_lhs => rw [h, ← map_pow]
      congr 1
      ring
    _ = _ := by
      conv_lhs => rw [h, he]
      refine Eq.trans ?_ (expand_mul 2 two_ne_zero 2 two_ne_zero _).symm
      congr 1
      simp only [map_mul, map_ofNat]
      ring

/-- For a multiple of four there must be zero or four odd squares. -/
private lemma sixth_four (m : ℕ) :
    coeff (4 * m) (θ ^ 6) = coeff m (θ ^ 6 + 120 * (θ ^ 2 * (E * O * (E ^ 2 + O ^ 2)))) := by
  have he : θ ^ 6 = E ^ 6 + 15 * (E ^ 2 * O ^ 4) + 6 * (E ^ 5 * O ^ 1) +
      15 * (E ^ 4 * O ^ 2) + 20 * (E ^ 3 * O ^ 3) + 6 * (E ^ 1 * O ^ 5) + E ^ 0 * O ^ 6 := by
    ring
  calc
    coeff (4 * m) (θ ^ 6) = coeff (4 * m) (E ^ 6 + 15 * (E ^ 2 * O ^ 4)) := by
      rw [he]
      simp only [map_add, coeff_ofNat_mul, off_residue 5 1 (4 * m) (by omega),
        off_residue 4 2 (4 * m) (by omega), off_residue 3 3 (4 * m) (by omega),
        off_residue 1 5 (4 * m) (by omega), off_residue 0 6 (4 * m) (by omega), mul_zero,
        add_zero]
    _ = _ := by
      rw [odd_fourth, ← coeff_expand_mul 4 (by decide) _ m]
      congr 1
      simp only [map_add, map_pow, map_mul, map_ofNat]
      ring

/-- In degree `4n+1` after extraction, the terms with one or five odd squares survive.
Both have weight `126 = 6 + 15 * 8`. -/
private lemma seven_dvd (n : ℕ) : 7 ∣ coeff (16 * n + 4) (θ ^ 6) := by
  let m := 4 * n + 1
  have he : θ ^ 6 + 120 * (θ ^ 2 * (E * O * (E ^ 2 + O ^ 2))) =
      126 * (E ^ 5 * O ^ 1 + E ^ 1 * O ^ 5) + E ^ 6 * O ^ 0 + 255 * (E ^ 4 * O ^ 2) +
        260 * (E ^ 3 * O ^ 3) + 255 * (E ^ 2 * O ^ 4) + E ^ 0 * O ^ 6 := by ring
  rw [show 16 * n + 4 = 4 * m by unfold m; ring, sixth_four, he]
  have hm : m % 4 = 1 := by unfold m; omega
  simp only [map_add, coeff_ofNat_mul, off_residue 6 0 m (by omega),
    off_residue 4 2 m (by omega), off_residue 3 3 m (by omega), off_residue 2 4 m (by omega),
    off_residue 0 6 m (by omega), mul_zero, add_zero]
  exact dvd_mul_of_dvd_left (by decide : (7 : ℤ) ∣ 126) _

private lemma progression (n : ℕ) : Nat.ModEq 7 (regularOverpartitionCount 7 (16 * n + 4)) 0 := by
  rw [Nat.modEq_zero_iff_dvd, ← ZMod.natCast_eq_zero_iff]
  have h := congrArg (coeff (16 * n + 4)) reduce_regular
  simp only [coeff_map, coeff_genFun_regularOverpartition, Int.coe_castRingHom,
    Int.cast_natCast, coeff_rescale, Int.cast_mul] at h
  rw [h]
  apply mul_eq_zero_of_right
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr (by simpa using seven_dvd n)

end regularOverpartition_seven_ramanujan_congruences

open regularOverpartition_seven_ramanujan_congruences in
/--
**Ramanujan-type congruences modulo 7 for 7-regular overpartitions.** Write $A_7(m)$ for the
number of overpartitions of $m$ none of whose parts is divisible by $7$. For every natural number
$n$, we have $A_7(16n+4) \equiv 0 \pmod 7$; $A_7(64n+i) \equiv 0 \pmod 7$ for every natural
number $i < 64$ with $i \equiv 4 \pmod{32}$; $A_7(256n+i) \equiv 0 \pmod 7$ for every natural
number $i < 256$ with $i \equiv 4 \pmod{32}$; and $A_7(1024n+i) \equiv 0 \pmod 7$ for every
natural number $i < 1024$ with $i \equiv 4 \pmod{32}$.

Source: Murugan P and Fathima S. N, *Arithmetic Density of Certain ℓ-Regular Overpartitions*,
INTEGERS 25 (2025), Article A3, Theorem 8.
-/
public theorem regularOverpartition_seven_ramanujan_congruences
    (n : ℕ) :
    Nat.ModEq 7 (regularOverpartitionCount 7 (16 * n + 4)) 0 ∧
    (∀ i : ℕ, i % 32 = 4 → i < 64 →
      Nat.ModEq 7 (regularOverpartitionCount 7 (64 * n + i)) 0) ∧
    (∀ j : ℕ, j % 32 = 4 → j < 256 →
      Nat.ModEq 7 (regularOverpartitionCount 7 (256 * n + j)) 0) ∧
    (∀ k : ℕ, k % 32 = 4 → k < 1024 →
      Nat.ModEq 7 (regularOverpartitionCount 7 (1024 * n + k)) 0) := by
  have h (m : ℕ) (hm : m % 16 = 4) : Nat.ModEq 7 (regularOverpartitionCount 7 m) 0 := by
    simpa only [show 16 * (m / 16) + 4 = m by omega] using progression (m / 16)
  exact ⟨progression n, fun i hi _ => h _ (by omega), fun j hj _ => h _ (by omega),
    fun k hk _ => h _ (by omega)⟩

end MetaMathlibExt
