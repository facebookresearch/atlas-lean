/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import MathlibExt.Combinatorics.Additive.RainbowPowerDifference
import MathlibExt.Combinatorics.Additive.RainbowPowerDifferenceExistsRainbowPowDiffOfCoprimePairs

/-!
# Small color classes in rainbow-free 3-colorings modulo an odd integer

Let `n` be odd and let `c` be a coloring of `ZMod n` with three colors that uses every color and
has no rainbow solution of `x - y = z ^ k`. Then some color class has at most
`n / n.minFac` elements, for every exponent `k`.

## Main results

* `exists_card_colorClass_le_div_minFac_of_rainbowFree_powDiff`: some color class has at most
  `n / n.minFac` elements.

## Implementation notes

The proof follows Ansaldi, Cowley, Green, Kim and Rapp. Lift `c` to the positive integers by
reduction modulo `n`; the lift is rainbow-free (`rainbowFree_powDiff_lift_of_zmod`) and the color
of `1` is dominant (`color_one_dominant_of_rainbowFree_powDiff`). If every color class had more
than `n / r` elements, `r = n.minFac`, each color would occur more than `t * (n / r)` times in
`{1, …, t * n}`, so Zhan's small-gap lemma (`exists_small_gap_of_limsup_count`) would give two
integers of each color at a distance `d < r`, hence coprime to `n`, and so
(`exists_coprime_same_colors_of_coprime_dist`) two coprime integers of each non-dominant color.
The coprime-pair criterion then gives a rainbow solution. That criterion is used in the form
`exists_rainbow_powDiff_of_coprime_pairs'`, which holds for every `k`, so no case of `k` is
treated apart; the source assumes `k ≥ 2` throughout.

## References

* Katie Ansaldi, Gabriel Cowley, Eric Green, Kihyun Kim and JT Rapp, *Rainbow-Free Colorings and
  Rainbow Numbers for x-y=z^k*, INTEGERS 24 (2024), Article A105, Theorem 4 and its proof
  (p. 10), from Lemmas 1 and 3 (p. 3), Theorem 1 (p. 5) and Lemmas 7 and 8 (p. 10).
-/

namespace MetaMathlibExt

open Finset

-- In a window of `n` consecutive integers, reduction modulo `n` meets each residue once, so each
-- color of the lifted coloring occurs there as often as in `ZMod n`.
private theorem card_filter_Ico_window (n : ℕ) [NeZero n] (c : ZMod n → Fin 3) (e : Fin 3)
    (s : ℕ) :
    ((Ico s (s + n)).filter fun x : ℕ => c x = e).card =
      (univ.filter fun a : ZMod n => c a = e).card := by
  classical
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod n)) (Ico s (s + n) : Set ℕ) := by
    intro x hx y hy hxy
    simp only [coe_Ico, Set.mem_Ico] at hx hy
    obtain ⟨i, rfl⟩ : ∃ i, x = s + i := ⟨x - s, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, y = s + j := ⟨y - s, by omega⟩
    have hij : i ≡ j [MOD n] :=
      Nat.ModEq.add_left_cancel' s ((ZMod.natCast_eq_natCast_iff _ _ n).1 hxy)
    rw [Nat.ModEq.eq_of_lt_of_lt hij (by omega) (by omega)]
  have himage : (Ico s (s + n)).image (fun x : ℕ => (x : ZMod n)) = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn hinj, Nat.card_Ico, ZMod.card]
    omega
  rw [← himage, filter_image, card_image_of_injOn (hinj.mono (coe_subset.2 (filter_subset _ _)))]

-- The lifted coloring takes each color `t` times as often on `{1, …, t * n}` as on `ZMod n`.
private theorem card_filter_Icc_mul (n : ℕ) [NeZero n] (c : ZMod n → Fin 3) (e : Fin 3)
    (t : ℕ) :
    ((Icc 1 (t * n)).filter fun x : ℕ => c x = e).card =
      t * (univ.filter fun a : ZMod n => c a = e).card := by
  classical
  induction t with
  | zero => simp
  | succ t ih =>
    have hsplit : Icc 1 ((t + 1) * n) = Icc 1 (t * n) ∪ Ico (t * n + 1) (t * n + 1 + n) := by
      rw [add_one_mul]
      generalize t * n = T
      ext x
      simp only [mem_union, mem_Icc, mem_Ico]
      omega
    have hdisj : Disjoint (Icc 1 (t * n)) (Ico (t * n + 1) (t * n + 1 + n)) := by
      rw [disjoint_left]
      intro x hx hx'
      simp only [mem_Icc, mem_Ico] at hx hx'
      omega
    rw [hsplit, filter_union, card_union_of_disjoint (disjoint_filter_filter hdisj), ih,
      card_filter_Ico_window, add_one_mul]

/-- **Small color classes in rainbow-free 3-colorings modulo an odd integer.** Let $n$ be an odd
natural number, let $r_1$ be its smallest prime factor (with $r_1 = 1$ when $n = 1$), let $k$ be a
natural number, and let $c$ be a coloring of $\mathbb{Z}/n\mathbb{Z}$ with three colors that uses
every color and is rainbow-free for $x - y = z^k$: no $x, y, z \in \mathbb{Z}/n\mathbb{Z}$ with
$x - y = z^k$ have $c(x), c(y), c(z)$ pairwise distinct. Then some color class has at most
$n / r_1$ elements.

Source: Katie Ansaldi, Gabriel Cowley, Eric Green, Kihyun Kim and JT Rapp, *Rainbow-Free
Colorings and Rainbow Numbers for x-y=z^k*, INTEGERS 24 (2024), Article A105, Theorem 4
(`integers-2024-A105-thm-4`), stated there for $k \ge 2$; the cases $k = 0$ and $k = 1$ are
derived here, by the same proof. -/
public theorem exists_card_colorClass_le_div_minFac_of_rainbowFree_powDiff
    (n k : ℕ) (hn : Odd n) (c : ZMod n → Fin 3) (hc : Function.Surjective c)
    (hrf : ∀ x y z : ZMod n, x - y = z ^ k → ¬ (c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z)) :
    ∃ i : Fin 3, Nat.card {a : ZMod n // c a = i} ≤ n / n.minFac := by
  classical
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  have hn0 : n ≠ 0 := hn.pos.ne'
  have : NeZero n := ⟨hn0⟩
  -- `ZMod 1` has one element, so a coloring of it misses two colors.
  have hn1 : n ≠ 1 := by
    rintro rfl
    obtain ⟨a, ha⟩ := hc 0
    obtain ⟨b, hb⟩ := hc 1
    have hab : a = b := Subsingleton.elim (α := Fin 1) a b
    rw [hab, hb] at ha
    exact absurd ha (by decide)
  set r := n.minFac with hr_def
  have hr : r.Prime := Nat.minFac_prime hn1
  have hr2 : 2 ≤ r := hr.two_le
  have hrn : r ∣ n := Nat.minFac_dvd n
  -- The lift of `c` to the positive integers.
  let c' : ℕ → Fin 3 := fun x => c x
  have hrf' : ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x = y + z ^ k →
      ¬ (c' x ≠ c' y ∧ c' y ≠ c' z ∧ c' x ≠ c' z) :=
    fun x y z hx hy hz h => rainbowFree_powDiff_lift_of_zmod n k c hrf x y z hx hy hz h
  have hpos (e : Fin 3) : ∃ x : ℕ, 0 < x ∧ c' x = e := by
    obtain ⟨a, ha⟩ := hc e
    refine ⟨a.val + n, by omega, ?_⟩
    simp only [c', Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero, ha]
  have hdom (i ℓ : ℕ) (hi : 0 < i) (hbi : ((Ico i (i + ℓ)).image c').card = 2) :
      c' 1 ∈ (Ico i (i + ℓ)).image c' :=
    color_one_dominant_of_rainbowFree_powDiff 3 k c' hpos hrf' i ℓ hi hbi
  -- Every color class has more than `n / r` elements, so each color occurs more than
  -- `t * (n / r)` times in `{1, …, t * n}`.
  have hcard (e : Fin 3) : n / r + 1 ≤ (univ.filter fun a : ZMod n => c a = e).card := by
    have h := hcon e
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    exact Nat.succ_le_of_lt h
  have hdens : ∀ M : ℝ, ∀ N₀ : ℕ, ∃ m : ℕ, N₀ ≤ m ∧ ∀ e : Fin 3,
      M < (((Icc 1 m).filter fun x => c' x = e).card : ℝ) - m / r := by
    intro M N₀
    obtain ⟨T, hT⟩ := exists_nat_gt M
    refine ⟨(N₀ + T + 1) * n, ?_, fun e => ?_⟩
    · calc N₀ ≤ N₀ + T + 1 := by omega
        _ = (N₀ + T + 1) * 1 := (mul_one _).symm
        _ ≤ (N₀ + T + 1) * n := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.2 hn0)
    · set t := N₀ + T + 1 with ht
      rw [card_filter_Icc_mul n c e t]
      have hdiv : ((t * n : ℕ) : ℝ) / r = t * ((n / r : ℕ) : ℝ) := by
        rw [Nat.cast_div hrn (by exact_mod_cast hr.ne_zero), Nat.cast_mul]
        ring
      have hle : ((n / r : ℕ) : ℝ) + 1 ≤ ((univ.filter fun a : ZMod n => c a = e).card : ℝ) := by
        exact_mod_cast hcard e
      have hM : M < t := by
        have : (T : ℝ) + 1 ≤ t := by rw [ht]; push_cast; linarith
        linarith
      have hprod := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) t)
      rw [hdiv, Nat.cast_mul]
      linarith
  -- Two integers of each color at a distance `d < r`, coprime to `n`, give two coprime integers of
  -- that color.
  have hpair (e : Fin 3) : ∃ j₁ j₂ : ℕ, 0 < j₁ ∧ 0 < j₂ ∧ Nat.Coprime j₁ j₂ ∧ c' j₁ = e ∧
      c' j₂ = e := by
    obtain ⟨d, hd1, hdr, hgap⟩ := exists_small_gap_of_limsup_count {x | c' x = e} r hr2
      (fun M N₀ => by
        obtain ⟨m, hm, hM⟩ := hdens M N₀
        exact ⟨m, hm, hM e⟩)
    obtain ⟨j, hj0, hj, hjd⟩ := hgap 0
    have hcop : Nat.Coprime d n := by
      by_contra h
      have hg : 2 ≤ Nat.gcd d n := by
        have := Nat.gcd_pos_of_pos_left n (show 0 < d by omega)
        unfold Nat.Coprime at h
        omega
      have h1 := Nat.minFac_le_of_dvd hg (Nat.gcd_dvd_right d n)
      have h2 := Nat.le_of_dvd (show 0 < d by omega) (Nat.gcd_dvd_left d n)
      omega
    have hdist : (((j + d : ℕ) : ℤ) - (j : ℤ)).natAbs = d := by
      push_cast
      simp
    obtain ⟨j₁, j₂, h₁, h₂, hj₁₂, hc₁, hc₂, -⟩ :=
      exists_coprime_same_colors_of_coprime_dist n c (j + d) j (by omega) hj0
        (by rw [hdist]; exact hcop)
    exact ⟨j₁, j₂, h₁, h₂, hj₁₂, hc₁.trans (show c' (j + d) = e from hjd),
      hc₂.trans (show c' j = e from hj)⟩
  obtain ⟨B, G, hRB, hRG, hBG⟩ : ∃ B G : Fin 3, c' 1 ≠ B ∧ c' 1 ≠ G ∧ B ≠ G := by
    have : ∀ R : Fin 3, ∃ B G : Fin 3, R ≠ B ∧ R ≠ G ∧ B ≠ G := by decide
    exact this (c' 1)
  obtain ⟨x, y, z, hx, hy, hz, hxyz, hcol⟩ := exists_rainbow_powDiff_of_coprime_pairs' k c' r hr2
    hdens (c' 1) B G hRB hRG hBG hdom (hpair B) (hpair G)
  exact hrf' x y z hx hy hz hxyz hcol

end MetaMathlibExt
