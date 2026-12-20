/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Periodic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathlibExt.Combinatorics.Additive.RainbowPowerDifference
import MathlibExt.Combinatorics.Additive.RainbowPowerDifferenceExistsRainbowPowDiffOfCoprimePairs

/-!
# Rainbow power differences on common dense prefixes

We prove the result using only unbounded simultaneous excess over one quarter. In a
rainbow-free coloring, call the color of one red. If blue has no consecutive pair, density
forces a consecutive green pair. The starts of green pairs have every blue number's
`k`-th power as a period. A prime dividing the least period must then divide every blue
number. Translating the blue numbers by a green `k`-th power not divisible by this prime
would give a second set of isolated points, all green, contradicting density again.
Thus both non-red colors have consecutive pairs, and the coprime-pairs criterion applies.
-/

namespace MetaMathlibExt
namespace RainbowPowerDifference

open Finset Function

/-- A nonconstant predicate on the naturals with a positive period has a prime factor
common to all its periods. -/
private lemma prime_of_periods (P : ℕ → Prop) (h0 : ¬ P 0) (hP : ∃ i, P i)
    (hex : ∃ d : ℕ, 0 < d ∧ Periodic P d) :
    ∃ p : ℕ, p.Prime ∧ ∀ d : ℕ, Periodic P d → p ∣ d := by
  classical
  let m := Nat.find hex
  have hm : 0 < m ∧ Periodic P m := Nat.find_spec hex
  have hne : m ≠ 1 := by
    intro h
    obtain ⟨i, hi⟩ := hP
    rw [← hm.2.map_mod_nat i, h, Nat.mod_one] at hi
    exact h0 hi
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hne
  refine ⟨p, hp, fun d hd => hpm.trans (Nat.dvd_of_mod_eq_zero ?_)⟩
  by_contra h
  have hmod : Periodic P (d % m) := by
    intro n
    rw [← hm.2.map_mod_nat (n + d % m), Nat.add_mod_mod, hm.2.map_mod_nat, hd]
  exact (Nat.find_min hex (Nat.mod_lt d hm.1)) ⟨Nat.pos_of_ne_zero h, hmod⟩

variable {k : ℕ} {c : ℕ → Fin 3} {B G : Fin 3}

private lemma adjacent_green
    (hrf : ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x = y + z ^ k →
      ¬ (c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z))
    (hB : c 1 ≠ B) (hG : c 1 ≠ G) (hne : B ≠ G)
    (hiso : ∀ i, 0 < i → c i = B → c (i + 1) ≠ B)
    (s t : Finset ℕ) (N : ℕ) (hs : ∀ i ∈ s, 0 < i ∧ i ≤ N ∧ c i = B)
    (ht : ∀ i ∈ t, 0 < i ∧ i ≤ N ∧ c i = G)
    (hsize : N + 1 < 2 * (s.card + t.card)) : ∃ i, i ∈ t ∧ i + 1 ∈ t := by
  by_contra! hno
  have hst : Disjoint s t := disjoint_left.mpr fun i hi hj =>
    hne ((hs i hi).2.2.symm.trans (ht i hj).2.2)
  have hsep : Disjoint (s ∪ t) ((s ∪ t).image (· + 1)) := by
    refine disjoint_left.mpr ?_
    intro j hj hshift
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hshift
    have hi' : 0 < i := (mem_union.mp hi).elim (fun h => (hs i h).1) (fun h => (ht i h).1)
    have hr := hrf (i + 1) i 1 (by omega) hi' (by decide) (by simp)
    rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
    · exact hiso i hi' (hs i hi).2.2 (hs _ hj).2.2
    · exact hr (by rw [(hs _ hi).2.2, (ht _ hj).2.2]; exact ⟨hne.symm, hB.symm, hG.symm⟩)
    · exact hr (by rw [(ht _ hi).2.2, (hs _ hj).2.2]; exact ⟨hne, hG.symm, hB.symm⟩)
    · exact hno i hi hj
  have hbound (i : ℕ) (hi : i ∈ s ∪ t) : 0 < i ∧ i ≤ N := by
    rcases mem_union.mp hi with h | h
    · exact ⟨(hs i h).1, (hs i h).2.1⟩
    · exact ⟨(ht i h).1, (ht i h).2.1⟩
  have hsub : (s ∪ t) ∪ (s ∪ t).image (· + 1) ⊆ Icc 1 (N + 1) := by
    intro j hj
    apply mem_Icc.mpr
    rcases mem_union.mp hj with h | h
    · have := hbound j h
      omega
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      have := hbound i hi
      omega
  have h := card_le_card hsub
  rw [card_union_of_disjoint hsep, card_image_of_injective _ (add_left_injective 1),
    card_union_of_disjoint hst, Nat.card_Icc] at h
  omega

private lemma consecutive_of_excess
    (hrf : ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x = y + z ^ k →
      ¬ (c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z))
    (hB : c 1 ≠ B) (hG : c 1 ≠ G) (hne : B ≠ G)
    (hd : ∀ M : ℕ, ∃ N : ℕ, ∀ e : Fin 3,
      N + M < 4 * ((Icc 1 N).filter fun x => c x = e).card) :
    ∃ i, 0 < i ∧ c i = B ∧ c (i + 1) = B := by
  by_contra! hiso
  have hadj := adjacent_green hrf hB hG hne hiso
  obtain ⟨N, hN⟩ := hd 1
  let S (e : Fin 3) := (Icc 1 N).filter fun x => c x = e
  have hmem (e : Fin 3) (i : ℕ) (hi : i ∈ S e) : 0 < i ∧ i ≤ N ∧ c i = e := by
    obtain ⟨h, he⟩ := mem_filter.mp hi
    exact ⟨(mem_Icc.mp h).1, (mem_Icc.mp h).2, he⟩
  obtain ⟨g, hg, hg'⟩ := hadj (S B) (S G) N (hmem B) (hmem G) (by
    have hb : N + 1 < 4 * (S B).card := hN B
    have ht : N + 1 < 4 * (S G).card := hN G
    omega)
  let P (n : ℕ) := c (n + 1) = G ∧ c (n + 1 + 1) = G
  have hperiod (b : ℕ) (hb : 0 < b) (hcb : c b = B) : Periodic P (b ^ k) := by
    intro n
    have h₁ := hrf (n + b ^ k + 1) (n + 1) b (by omega) (by omega) hb (by omega)
    have h₂ := hrf (n + b ^ k + 1 + 1) (n + 1 + 1) b (by omega) (by omega) hb (by omega)
    have hs := hiso (n + 1) (by omega)
    have ht := hiso (n + b ^ k + 1) (by omega)
    have hn := hrf (n + 1 + 1) (n + 1) 1 (by omega) (by omega) (by decide) (by simp)
    have hm := hrf (n + b ^ k + 1 + 1) (n + b ^ k + 1) 1 (by omega) (by omega)
      (by decide) (by simp)
    apply propext
    unfold P
    rw [hcb] at h₁ h₂
    grind
  have hpos : 0 < (S B).card := by
    have hb : N + 1 < 4 * (S B).card := hN B
    omega
  obtain ⟨b, hb⟩ := card_pos.mp hpos
  have hgp := hmem G g hg
  have hP : P (g - 1) := by
    unfold P
    rw [Nat.sub_add_cancel hgp.1]
    exact ⟨hgp.2.2, (hmem G _ hg').2.2⟩
  obtain ⟨p, hp, hdiv⟩ := prime_of_periods P (fun h => hG h.1) ⟨_, hP⟩
    ⟨b ^ k, Nat.pow_pos (hmem B b hb).1, hperiod b (hmem B b hb).1 (hmem B b hb).2.2⟩
  have hblue (i : ℕ) (hi : 0 < i) (hc : c i = B) : p ∣ i :=
    hp.dvd_of_dvd_pow (hdiv _ (hperiod i hi hc))
  have hgreen (z : ℕ) (hz : 0 < z) (hcz : c z = G) : p ∣ z := by
    by_contra hnot
    obtain ⟨n, hn⟩ := hd (z ^ k + 1)
    let s := (Icc 1 n).filter fun x => c x = B
    have hs (i : ℕ) (hi : i ∈ s) : 0 < i ∧ i ≤ n + z ^ k ∧ c i = B := by
      obtain ⟨h, he⟩ := mem_filter.mp hi
      exact ⟨(mem_Icc.mp h).1, (mem_Icc.mp h).2.trans (Nat.le_add_right _ _), he⟩
    have ht (j : ℕ) (hj : j ∈ s.image (· + z ^ k)) : 0 < j ∧ j ≤ n + z ^ k ∧ c j = G := by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      obtain ⟨hi', _, hci⟩ := hs i hi
      have hin := (mem_Icc.mp (mem_filter.mp hi).1).2
      refine ⟨by omega, by omega, ?_⟩
      have hneq : c (i + z ^ k) ≠ B := fun heq =>
        hnot (hp.dvd_of_dvd_pow ((Nat.dvd_add_right (hblue i hi' hci)).mp
          (hblue _ (by omega) heq)))
      by_contra hbad
      exact hrf _ i z (by omega) hi' hz rfl (by rw [hci, hcz]; exact ⟨hneq, hne, hbad⟩)
    obtain ⟨i, hi, hi'⟩ := hadj s (s.image (· + z ^ k)) (n + z ^ k) hs ht (by
      rw [card_image_of_injective _ (add_left_injective _)]
      have hl : n + (z ^ k + 1) < 4 * s.card := hn B
      omega)
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
    obtain ⟨a', ha', he⟩ := mem_image.mp hi'
    have he' : a' = a + 1 := by omega
    rw [he'] at ha'
    exact hiso a (hs a ha).1 (hs a ha).2.2 (hs _ ha').2.2
  exact hp.not_dvd_one ((Nat.dvd_add_right (hgreen _ hgp.1 hgp.2.2)).mp
    (hgreen (g + 1) (by omega) (hmem G _ hg').2.2))

private lemma rainbow_of_quarter_excess (k : ℕ) (c : ℕ → Fin 3)
    (hexcess : ∀ M : ℝ, ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ ∀ e : Fin 3,
      M < (((Icc 1 n).filter fun x => c x = e).card : ℝ) - n / 4) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x = y + z ^ k ∧
      c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z := by
  by_contra h
  have hrf : ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x = y + z ^ k →
      ¬ (c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z) :=
    fun x y z hx hy hz heq hr => h ⟨x, y, z, hx, hy, hz, heq, hr⟩
  have hd (M : ℕ) : ∃ n : ℕ, ∀ e : Fin 3,
      n + M < 4 * ((Icc 1 n).filter fun x => c x = e).card := by
    obtain ⟨n, _, hn⟩ := hexcess (M / 4) 0
    refine ⟨n, fun e => ?_⟩
    have hl : (n : ℝ) + M < 4 * ((Icc 1 n).filter fun x => c x = e).card := by
      linarith [hn e]
    exact_mod_cast hl
  have hc (e : Fin 3) : ∃ i, 0 < i ∧ c i = e := by
    obtain ⟨n, hn⟩ := hd 0
    have he := hn e
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < ((Icc 1 n).filter fun x => c x = e).card by omega)
    exact ⟨i, (mem_Icc.mp (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩
  have hcolors : ∃ B G : Fin 3, c 1 ≠ B ∧ c 1 ≠ G ∧ B ≠ G := by
    generalize c 1 = R
    revert R
    decide
  obtain ⟨B, G, hB, hG, hne⟩ := hcolors
  obtain ⟨i, hi, hci, hci'⟩ := consecutive_of_excess hrf hB hG hne hd
  obtain ⟨j, hj, hcj, hcj'⟩ := consecutive_of_excess hrf hG hB hne.symm hd
  apply h
  exact exists_rainbow_powDiff_of_coprime_pairs' k c 4 (by decide) (by simpa using hexcess)
    (c 1) B G hB hG hne (color_one_dominant_of_rainbowFree_powDiff 3 k c hc hrf)
    ⟨i, i + 1, hi, by omega, Nat.coprime_self_add_right.mpr (by simp), hci, hci'⟩
    ⟨j, j + 1, hj, by omega, Nat.coprime_self_add_right.mpr (by simp), hcj, hcj'⟩

end RainbowPowerDifference

/-- **Upper density threshold for rainbow solutions of $x - y = z^k$.** Let $k \ge 2$ be an
integer, $s = \lfloor k/2\rfloor$ and $\delta = (4^s-1)/(3\cdot 4^s)$. Color the positive integers
with three colors. Suppose there is an $\varepsilon>0$ such that for arbitrarily large $N$,
**every** color occurs more than $(\delta+\varepsilon)N$ times in the same prefix
$\{1,\ldots,N\}$. Then some positive $x,y,z$ satisfy $x=y+z^k$ and have pairwise distinct colors.

Source: Katie Ansaldi, Gabriel Cowley, Eric Green, Kihyun Kim and JT Rapp, *Rainbow-Free Colorings
and Rainbow Numbers for $x-y=z^k$*, INTEGERS 24 (2024), A105, [Lemma 6, pp. 8–9, and the proof of
Theorem 3, p. 9](https://math.colgate.edu/~integers/y105/y105.pdf#page=8). The hypothesis here is the common-prefix proportion
form: it implies, but is not identical to, the count condition printed in Lemma 6.

Source claims: Lemma 6 uses the minimum of three counts on one prefix. The printed statement of
Theorem 3 (p. 9) instead uses the separate upper density of each color class. That version is
false as stated; see
`MetaMathlibExt.RainbowPowerDifferenceCounterexample.not_exists_rainbow_powDiff_of_upperDensity`. -/
public theorem exists_rainbow_powDiff_of_upperDensity (k : ℕ) (hk : 2 ≤ k)
    (c : ℕ → Fin 3)
    (hdens : ∃ ε : ℝ, 0 < ε ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ ∀ i : Fin 3,
      ((4 : ℝ) ^ (k / 2) - 1) / (3 * 4 ^ (k / 2)) + ε <
        (((Finset.Icc 1 N).filter fun x => c x = i).card : ℝ) / N) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x = y + z ^ k ∧
      c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z := by
  apply RainbowPowerDifference.rainbow_of_quarter_excess
  obtain ⟨ε, hε, hd⟩ := hdens
  have hδ : (1 : ℝ) / 4 ≤ (4 ^ (k / 2) - 1) / (3 * 4 ^ (k / 2)) := by
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (show 1 ≤ k / 2 by omega)
    rw [le_div_iff₀ (by positivity)]
    linarith
  intro M N₀
  obtain ⟨m, hm⟩ := exists_nat_gt (M / ε)
  obtain ⟨N, hN, hall⟩ := hd (max N₀ (m + 1))
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hmn : (m : ℝ) ≤ N := by exact_mod_cast (show m ≤ N by omega)
  have hlarge := (div_lt_iff₀ hε).mp (hm.trans_le hmn)
  refine ⟨N, by omega, fun i => ?_⟩
  have hi := (lt_div_iff₀ hpos).mp ((add_le_add_left hδ ε).trans_lt (hall i))
  linarith

end MetaMathlibExt
