/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.ModularSchurNumbers
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Additive.ModularSchurNumberOneClass
import MathlibExt.Combinatorics.Additive.ModularSchurNumberPrime
import MathlibExt.Combinatorics.Additive.ModularSchurNumberPrimePowerLowerBound
import MathlibExt.Combinatorics.Additive.ModularSchurNumberVanishing

/-!
# Modular Schur numbers modulo 6 and 7

Exact formulas for the generalized modular Schur numbers `S_6(k, l)` and `S_7(k, l)` for all
positive numbers of colors `k` and summands `l`.

Modulo 6, vanishing (`l ≡ 1 [MOD 6]`), one-color values, and `l ≡ 3, 4, 5 [MOD 6]` follow from
the general vanishing, one-class, even-modulus, and gcd-obstruction criteria, while the even
residue classes `l ≡ 0, 2 [MOD 6]` split between `{1, 3}` / `{2}` (for `k = 2, l ≥ 6`), `{1, 4}` /
`{2, 3}` (for `k = 2, l = 2`), and `{1, 3, 5}` / `{2}` / `{4}` (for `k ≥ 3`).

Modulo 7, `l ≥ 6` is covered by the prime-modulus formula and `k ≥ 6` by the prime-power bound;
`l = 5` is resolved via pigeonhole over `Fin 6`, and the remaining small arities `l ∈ {2, 3, 4}`
use explicit two-element-class partitions and bipartite/triangle obstructions.

## References

* Jourdan D'orville, Kai An Sim, Kok Bin Wong, and Chee Kit Ho,
  *Modular Generalizations of Schur Numbers*, INTEGERS 25 (2025), Article A62, pp. 1–19,
  Theorems 7 and 10.
-/

namespace MetaMathlibExt

-- Any interval reaching `m` cannot be partitioned into `l`-sum-free classes modulo `m`.
private theorem modularSchurNumber_le_sub_one {m k l : ℕ} (hm : 0 < m) (hk : 0 < k) :
    modularSchurNumber m k l ≤ m - 1 := by
  by_contra! h
  obtain ⟨c, hc⟩ := (le_modularSchurNumber_iff hm hk).mp (by omega : m ≤ modularSchurNumber m k l)
  have hmem : (m : ℤ) ∈ {x : ℤ | ∃ a : ℕ, 1 ≤ a ∧ a ≤ m ∧ c a = c m ∧ x = a} :=
    ⟨m, hm, le_rfl, rfl, rfl⟩
  exact not_isSumFreeMod_of_dvd_mem m l hmem (dvd_refl _) (hc (c m))

-- Adding unused colors preserves admissibility of a modular sum-free partition.
private theorem hasSumFreePartitionMod_mono_colors {m k k' l n : ℕ} (hkk' : k ≤ k')
    (h : HasSumFreePartitionMod m k l n) : HasSumFreePartitionMod m k' l n := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun a => ⟨(c a).val, Nat.lt_of_lt_of_le (c a).isLt hkk'⟩, fun j x hx y hy hsum => ?_⟩
  by_cases hj : j.val < k
  · let j₀ : Fin k := ⟨j.val, hj⟩
    have hmem (z : ℤ) (hz : ∃ a : ℕ, 1 ≤ a ∧ a ≤ n ∧
        (⟨(c a).val, Nat.lt_of_lt_of_le (c a).isLt hkk'⟩ : Fin k') = j ∧ z = a) :
        z ∈ {w : ℤ | ∃ a : ℕ, 1 ≤ a ∧ a ≤ n ∧ c a = j₀ ∧ w = a} := by
      obtain ⟨a, ha, han, hca, rfl⟩ := hz
      exact ⟨a, ha, han, Fin.ext (congrArg (Fin.val : Fin k' → ℕ) hca), rfl⟩
    exact hc j₀ x (fun i => hmem _ (hx i)) y (hmem _ hy) hsum
  · obtain ⟨a, _, _, hca, _⟩ := hy
    have hlt : (c a).val < k := (c a).isLt
    have heq : (c a).val = j.val := congrArg Fin.val hca
    omega

private theorem le_modularSchurNumber_of_partition_le {m k k' l n : ℕ} (hm : 0 < m)
    (hk : 0 < k) (hkk' : k ≤ k') (h : HasSumFreePartitionMod m k l n) :
    n ≤ modularSchurNumber m k' l :=
  (le_modularSchurNumber_iff hm (Nat.lt_of_lt_of_le hk hkk')).mpr
    (hasSumFreePartitionMod_mono_colors hkk' h)

-- Any `l`-tuple taking values in `{a, b}` sums to `t * a + (l - t) * b` for some `t ≤ l`.
private theorem exists_linear_eq_sum_pair :
    ∀ {l : ℕ} (a b : ℤ) (x : Fin l → ℤ), (∀ i, x i = a ∨ x i = b) →
      ∃ t : ℕ, t ≤ l ∧ ∑ i, x i = (t : ℤ) * a + ((l - t : ℕ) : ℤ) * b
  | 0, _, _, _, _ => ⟨0, le_rfl, by simp⟩
  | l + 1, a, b, x, hx => by
    obtain ⟨t, ht, hsum⟩ :=
      exists_linear_eq_sum_pair a b (fun i => x i.succ) (fun i => hx i.succ)
    rcases hx 0 with h0 | h0
    · refine ⟨t + 1, Nat.succ_le_succ ht, ?_⟩
      rw [Fin.sum_univ_succ, h0, hsum]
      have hsub : ((l + 1 - (t + 1) : ℕ) : ℤ) = ((l - t : ℕ) : ℤ) := by omega
      rw [hsub, Nat.cast_add, Nat.cast_one]
      ring
    · refine ⟨t, Nat.le_succ_of_le ht, ?_⟩
      rw [Fin.sum_univ_succ, h0, hsum]
      have hsub : ((l + 1 - t : ℕ) : ℤ) = ((l - t : ℕ) : ℤ) + 1 := by omega
      rw [hsub]
      ring

private theorem hasSumFreePartitionMod_of_pair_classes {m k l n : ℕ} (hk : 0 < k)
    (c : Fin n → Fin k) (a b : Fin k → ℕ)
    (hmem : ∀ u : Fin n, u.val + 1 = a (c u) ∨ u.val + 1 = b (c u))
    (hsf : ∀ j : Fin k, ∀ t : Fin (l + 1),
      ¬ t.val * a j + (l - t.val) * b j ≡ a j [MOD m] ∧
      ¬ t.val * a j + (l - t.val) * b j ≡ b j [MOD m]) :
    HasSumFreePartitionMod m k l n := by
  rw [hasSumFreePartitionMod_iff_exists_fin_coloring hk]
  refine ⟨c, fun x y hcol hsum => ?_⟩
  let j := c y
  have hx' : ∀ i : Fin l,
      (((x i).val + 1 : ℕ) : ℤ) = (a j : ℤ) ∨ (((x i).val + 1 : ℕ) : ℤ) = (b j : ℤ) := by
    intro i
    have hi := hmem (x i)
    rw [hcol i] at hi
    rcases hi with hi | hi
    · exact Or.inl (congrArg (Nat.cast : ℕ → ℤ) hi)
    · exact Or.inr (congrArg (Nat.cast : ℕ → ℤ) hi)
  obtain ⟨t, ht, hlin⟩ := exists_linear_eq_sum_pair (a j : ℤ) (b j : ℤ)
    (fun i => (((x i).val + 1 : ℕ) : ℤ)) hx'
  have hcast : ((t * a j + (l - t) * b j : ℕ) : ℤ) = ∑ i, (((x i).val + 1 : ℕ) : ℤ) := by
    rw [hlin, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
  have hsum' : ∑ i, (((x i).val + 1 : ℕ) : ℤ) ≡ (((y.val + 1 : ℕ) : ℤ)) [ZMOD m] := by
    simpa only [Nat.cast_sum] using Int.natCast_modEq_iff.mpr hsum
  let t' : Fin (l + 1) := ⟨t, Nat.lt_succ_of_le ht⟩
  rcases hmem y with hy | hy
  · refine (hsf j t').1 ?_
    have hy' : (((y.val + 1 : ℕ) : ℤ)) = (a j : ℤ) := congrArg (Nat.cast : ℕ → ℤ) hy
    rw [← Int.natCast_modEq_iff, hcast, ← hy']
    exact hsum'
  · refine (hsf j t').2 ?_
    have hy' : (((y.val + 1 : ℕ) : ℤ)) = (b j : ℤ) := congrArg (Nat.cast : ℕ → ℤ) hy
    rw [← Int.natCast_modEq_iff, hcast, ← hy']
    exact hsum'

-- Rule out monochromatic combinations of `t` copies of `a` and `l - t` copies of `b` hitting `y`.
private theorem not_same_color_of_pair_sum {m k l n : ℕ} {c : ℕ → Fin k}
    (hc : ∀ j : Fin k, IsSumFreeMod m l {x : ℤ | ∃ u : ℕ, 1 ≤ u ∧ u ≤ n ∧ c u = j ∧ x = u})
    {a b y t : ℕ} (ha : 1 ≤ a) (han : a ≤ n) (hb : 1 ≤ b) (hbn : b ≤ n)
    (hy : 1 ≤ y) (hyn : y ≤ n) (ht : t ≤ l)
    (hca : c a = c y) (hcb : c b = c y)
    (hmod : t * a + (l - t) * b ≡ y [MOD m]) : False := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hmem_a : (a : ℤ) ∈ {x : ℤ | ∃ u : ℕ, 1 ≤ u ∧ u ≤ n ∧ c u = c y ∧ x = u} :=
    ⟨a, ha, han, hca, rfl⟩
  have hmem_b : (b : ℤ) ∈ {x : ℤ | ∃ u : ℕ, 1 ≤ u ∧ u ≤ n ∧ c u = c y ∧ x = u} :=
    ⟨b, hb, hbn, hcb, rfl⟩
  have hmem_y : (y : ℤ) ∈ {x : ℤ | ∃ u : ℕ, 1 ≤ u ∧ u ≤ n ∧ c u = c y ∧ x = u} :=
    ⟨y, hy, hyn, rfl, rfl⟩
  have hmem_all : ∀ i : Fin (t + s),
      Fin.append (fun _ : Fin t => (a : ℤ)) (fun _ : Fin s => (b : ℤ)) i ∈
        {x : ℤ | ∃ u : ℕ, 1 ≤ u ∧ u ≤ n ∧ c u = c y ∧ x = u} := by
    rw [Fin.forall_fin_add]
    simp only [Fin.append_left, Fin.append_right]
    exact ⟨fun _ => hmem_a, fun _ => hmem_b⟩
  refine hc (c y) (Fin.append (fun _ : Fin t => (a : ℤ)) (fun _ : Fin s => (b : ℤ)))
    hmem_all (y : ℤ) hmem_y ?_
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.sum_const, nsmul_eq_mul]
  rw [Nat.add_sub_cancel_left] at hmod
  simpa only [Nat.cast_add, Nat.cast_mul] using Int.natCast_modEq_iff.mpr hmod

-- There is no partition if every coloring makes some listed solution `t * a + (l - t) * b ≡ y`
-- monochromatic. In a list entry `(t, a, b, y)`, `i : Fin n` stands for the integer `i + 1`.
private theorem not_hasSumFreePartitionMod_of_pair_sums {m k l n : ℕ}
    (L : List (ℕ × Fin n × Fin n × Fin n))
    (hL : ∀ p ∈ L, p.1 ≤ l ∧
      p.1 * (p.2.1.val + 1) + (l - p.1) * (p.2.2.1.val + 1) ≡ p.2.2.2.val + 1 [MOD m])
    (hcol : ∀ c : Fin n → Fin k, ∃ p ∈ L, c p.2.1 = c p.2.2.2 ∧ c p.2.2.1 = c p.2.2.2) :
    ¬ HasSumFreePartitionMod m k l n := by
  rintro ⟨c, hc⟩
  obtain ⟨⟨t, a, b, y⟩, hp, ha, hb⟩ := hcol fun i => c (i.val + 1)
  exact not_same_color_of_pair_sum hc (Nat.succ_pos _) a.isLt (Nat.succ_pos _) b.isLt
    (Nat.succ_pos _) y.isLt (hL _ hp).1 ha hb (hL _ hp).2

-- Modulo 6, the odd numbers together and each of the even numbers `2`, `4` alone are `l`-sum-free
-- classes for all `l ≡ 0, 2 [MOD 6]`.
private theorem hasSumFreePartitionMod_six_even {k l : ℕ} (hk : k ≤ 2) (hl2 : l % 2 = 0)
    (hl3 : l % 3 ≠ 1) : HasSumFreePartitionMod 6 (k + 1) l (2 * k + 1) := by
  rw [hasSumFreePartitionMod_iff_exists_fin_coloring k.succ_pos]
  refine ⟨fun a => ⟨if a.val % 2 = 0 then 0 else (a.val + 1) / 2, by split <;> omega⟩,
    fun x y hcol hsum => ?_⟩
  simp only [Fin.mk.injEq] at hcol
  by_cases hy : y.val % 2 = 0
  · have hodd : ∑ i, ((x i).val + 1) ≡ ∑ _i : Fin l, 1 [MOD 2] :=
      Nat.ModEq.sum fun i _ => by have := hcol i; unfold Nat.ModEq; split_ifs at this <;> omega
    have hl := hodd.symm.trans (hsum.of_dvd (by decide))
    simp only [Fin.sum_const, smul_eq_mul, Nat.ModEq] at hl
    omega
  · have hx (i : Fin l) : (x i).val = y.val := by have := hcol i; split_ifs at this <;> omega
    simp only [hx, Fin.sum_const, smul_eq_mul, Nat.ModEq] at hsum
    rcases (by omega : y.val = 1 ∨ y.val = 3) with h | h <;> rw [h] at hsum <;> omega

private theorem not_hasSumFreePartitionMod_six_two_four {l : ℕ}
    (hl : l % 6 = 0 ∨ l % 6 = 2) (hl6 : 6 ≤ l) : ¬ HasSumFreePartitionMod 6 2 l 4 := by
  rcases hl with hl | hl
  · refine not_hasSumFreePartitionMod_of_pair_sums
      [(1, 1, 0, 0), (1, 3, 1, 1), (2, 2, 0, 3), (2, 2, 1, 1)] ?_ (by decide)
    simp [Nat.ModEq]
    omega
  · refine not_hasSumFreePartitionMod_of_pair_sums
      [(0, 0, 0, 1), (0, 1, 1, 3), (1, 2, 0, 3), (4, 2, 1, 1)] ?_ (by decide)
    simp [Nat.ModEq]
    omega

private theorem not_hasSumFreePartitionMod_six_two_two_five : ¬ HasSumFreePartitionMod 6 2 2 5 :=
  not_hasSumFreePartitionMod_of_pair_sums
    [(0, 0, 0, 1), (0, 1, 1, 3), (1, 0, 3, 4), (1, 0, 2, 3), (1, 2, 4, 1)] (by decide) (by decide)

private theorem false_of_lt_same_color_seven_five {k : ℕ} {c : ℕ → Fin k}
    (hc : ∀ j : Fin k, IsSumFreeMod 7 5 {x : ℤ | ∃ u : ℕ, 1 ≤ u ∧ u ≤ k + 1 ∧ c u = j ∧ x = u})
    (hk5 : k ≤ 5) {a b : ℕ} (ha1 : 1 ≤ a) (hab : a < b) (hb6 : b ≤ k + 1)
    (hcol : c a = c b) : False := by
  have hpair5 : ∀ u v : Fin 6, u < v →
      ∃ t : Fin 6,
        (t.val * (v.val + 1) + (5 - t.val) * (u.val + 1)) % 7 = (u.val + 1) % 7 ∨
        (t.val * (v.val + 1) + (5 - t.val) * (u.val + 1)) % 7 = (v.val + 1) % 7 := by
    decide
  obtain ⟨t, hmod | hmod⟩ :=
    hpair5 ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
  · have ha' : a - 1 + 1 = a := by omega
    have hb' : b - 1 + 1 = b := by omega
    simp only [ha', hb'] at hmod
    exact not_same_color_of_pair_sum hc (a := b) (b := a) (y := a) (t := t.val)
      (by omega) (by omega) ha1 (by omega) ha1 (by omega) (by omega) hcol.symm rfl hmod
  · have ha' : a - 1 + 1 = a := by omega
    have hb' : b - 1 + 1 = b := by omega
    simp only [ha', hb'] at hmod
    exact not_same_color_of_pair_sum hc (a := b) (b := a) (y := b) (t := t.val)
      (by omega) (by omega) ha1 (by omega) (by omega) hb6 (by omega) rfl hcol hmod

private theorem not_hasSumFreePartitionMod_seven_five_succ {k : ℕ} (hk5 : k ≤ 5) :
    ¬ HasSumFreePartitionMod 7 k 5 (k + 1) := by
  rintro ⟨c, hc⟩
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (k + 1) => c (i.val + 1)) (by simp)
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact false_of_lt_same_color_seven_five hc hk5 (Nat.succ_pos _) (by omega) j.isLt heq
  · exact false_of_lt_same_color_seven_five hc hk5 (Nat.succ_pos _) (by omega) i.isLt heq.symm

private theorem modularSchurNumber_seven_ge_five_le_six {k l : ℕ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5)
    (hl5 : 5 ≤ l) (h1 : ¬ l ≡ 1 [MOD 7]) : modularSchurNumber 7 k l = k := by
  rcases eq_or_lt_of_le hl5 with rfl | hl6
  · have hge : k ≤ modularSchurNumber 7 k 5 := by
      simpa only [pow_one] using le_modularSchurNumber_prime_pow 7 1 k 5 Nat.prime_seven
        (by decide) (by decide) h1 hk1 (by omega)
    have hle : modularSchurNumber 7 k 5 ≤ k := by
      by_contra! h
      exact not_hasSumFreePartitionMod_seven_five_succ hk5
        ((le_modularSchurNumber_iff (by decide) (by omega)).mp (by omega))
    omega
  · exact (modularSchurNumber_prime 7 l Nat.prime_seven (by omega) (by omega) h1).1 k hk1
      (by omega)

private theorem not_hasSumFreePartitionMod_seven_two_four : ¬ HasSumFreePartitionMod 7 2 4 3 :=
  not_hasSumFreePartitionMod_of_pair_sums
    [(0, 1, 1, 0), (3, 1, 2, 1), (2, 0, 2, 0)] (by decide) (by decide)

private theorem not_hasSumFreePartitionMod_seven_two_two : ¬ HasSumFreePartitionMod 7 2 2 4 :=
  not_hasSumFreePartitionMod_of_pair_sums
    [(0, 0, 0, 1), (0, 1, 1, 3), (0, 3, 3, 0)] (by decide) (by decide)

private theorem not_hasSumFreePartitionMod_seven_two_three : ¬ HasSumFreePartitionMod 7 2 3 4 :=
  not_hasSumFreePartitionMod_of_pair_sums
    [(0, 0, 0, 2), (0, 2, 2, 1), (2, 0, 1, 3), (1, 2, 3, 3)] (by decide) (by decide)

-- No class meets both `{1, 2, 4}` and `{3, 5, 6}`, and no class contains either of these triples.
private theorem not_hasSumFreePartitionMod_seven_three_three_six :
    ¬ HasSumFreePartitionMod 7 3 3 6 :=
  not_hasSumFreePartitionMod_of_pair_sums
    [(3, 0, 2, 2), (0, 0, 4, 0), (1, 0, 5, 5), (0, 1, 2, 1), (1, 1, 4, 4), (3, 1, 5, 5),
      (1, 3, 2, 2), (3, 3, 4, 4), (0, 3, 5, 3), (2, 0, 1, 3), (2, 2, 5, 4)]
    (by decide) (by decide +kernel)

@[expose] public section

/-- **Modular Schur numbers modulo 6.** Let $k$ and $l$ be positive integers and let $S_6(k, l)$
be the generalized Schur number modulo $6$. If $l \equiv 1 \pmod 6$, then $S_6(k, l) = 0$.
Otherwise $S_6(k, l) = 1$ if $k = 1$ and $l \ne 3$, or $k \ge 2$ and $l \equiv 4 \pmod 6$;
$S_6(k, l) = 2$ if $k = 1$ and $l = 3$, or $k \ge 2$ and $l \equiv 3$ or $5 \pmod 6$;
$S_6(k, l) = 3$ if $k = 2$, $l \equiv 0$ or $2 \pmod 6$, and $l \ge 6$; $S_6(k, l) = 4$ if
$k = l = 2$; and $S_6(k, l) = 5$ if $k \ge 3$ and $l \equiv 0$ or $2 \pmod 6$.

Source: Jourdan D'orville, Kai An Sim, Kok Bin Wong, and Chee Kit Ho, *Modular
Generalizations of Schur Numbers*, INTEGERS 25 (2025), Article A62, Theorem 7
(`integers-2025-A62-thm-7`). -/
theorem modularSchurNumber_six (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    (l ≡ 1 [MOD 6] → modularSchurNumber 6 k l = 0) ∧
      (¬ l ≡ 1 [MOD 6] →
        (((k = 1 ∧ l ≠ 3) ∨ (2 ≤ k ∧ l ≡ 4 [MOD 6])) → modularSchurNumber 6 k l = 1) ∧
        (((k = 1 ∧ l = 3) ∨ (2 ≤ k ∧ (l ≡ 3 [MOD 6] ∨ l ≡ 5 [MOD 6]))) →
          modularSchurNumber 6 k l = 2) ∧
        ((k = 2 ∧ (l ≡ 0 [MOD 6] ∨ l ≡ 2 [MOD 6]) ∧ 6 ≤ l) → modularSchurNumber 6 k l = 3) ∧
        ((k = 2 ∧ l = 2) → modularSchurNumber 6 k l = 4) ∧
        ((3 ≤ k ∧ (l ≡ 0 [MOD 6] ∨ l ≡ 2 [MOD 6])) → modularSchurNumber 6 k l = 5)) := by
  refine ⟨(modularSchurNumber_eq_zero_iff 6 k l (by decide) hk).mpr, ?_⟩
  intro h1
  have hl2 : 2 ≤ l := by
    change ¬ l % 6 = 1 % 6 at h1
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (⟨rfl, hl3⟩ | ⟨hk2, hl4⟩)
    · exact (modularSchurNumber_one_eq_one_iff l 6 hl2 (by decide) h1).mpr (by omega)
    · exact (modularSchurNumber_two_mul k l 3 hk2 (by decide) hl h1).1 hl4
  · rintro (⟨rfl, rfl⟩ | ⟨hk2, hl35⟩)
    · have hlt : modularSchurNumber 6 1 3 < 3 :=
        modularSchurNumber_lt_of_modEq 6 1 3 3 (by decide) (by decide) (by decide) (by decide)
          (by decide)
      have hge : 2 ≤ modularSchurNumber 6 1 3 :=
        (le_modularSchurNumber_iff (by decide) (by decide)).mpr
          (hasSumFreePartitionMod_of_pair_classes (by decide) ![0, 0] ![1] ![2]
            (by decide) (by decide))
      omega
    · have hgcd : 6 / Nat.gcd 3 6 = 2 := by decide
      have hlmod2 : l ≡ 1 [MOD 6 / Nat.gcd 3 6] := by
        rw [hgcd]
        change l % 2 = 1 % 2
        rcases hl35 with h3 | h5
        · change l % 6 = 3 % 6 at h3
          omega
        · change l % 6 = 5 % 6 at h5
          omega
      have hlt : modularSchurNumber 6 k l < 3 :=
        modularSchurNumber_lt_of_modEq 6 k l 3 hk hl (by decide) (by decide) hlmod2
      have hne4 : ¬ l ≡ 3 + 1 [MOD 2 * 3] := by
        intro h4
        change l % 6 = 4 % 6 at h4
        rcases hl35 with h3 | h5
        · change l % 6 = 3 % 6 at h3
          omega
        · change l % 6 = 5 % 6 at h5
          omega
      have hge : 2 ≤ modularSchurNumber 6 k l :=
        (modularSchurNumber_two_mul k l 3 hk2 (by decide) hl h1).2 hne4
      omega
  · rintro ⟨rfl, hl02, hl6⟩
    have hlmod : l % 6 = 0 ∨ l % 6 = 2 := by
      rcases hl02 with h0 | h2
      · change l % 6 = 0 % 6 at h0
        omega
      · change l % 6 = 2 % 6 at h2
        omega
    have hge : 3 ≤ modularSchurNumber 6 2 l :=
      (le_modularSchurNumber_iff (by decide) (by decide)).mpr
        (hasSumFreePartitionMod_six_even (k := 1) (by decide) (by omega) (by omega))
    have hle : modularSchurNumber 6 2 l ≤ 3 := by
      by_contra! h
      exact not_hasSumFreePartitionMod_six_two_four hlmod hl6
        ((le_modularSchurNumber_iff (by decide) (by decide)).mp (by omega))
    omega
  · rintro ⟨rfl, rfl⟩
    have hge : 4 ≤ modularSchurNumber 6 2 2 :=
      (le_modularSchurNumber_iff (by decide) (by decide)).mpr
        (hasSumFreePartitionMod_of_pair_classes (by decide) ![0, 1, 1, 0] ![1, 2] ![4, 3]
          (by decide) (by decide))
    have hle : modularSchurNumber 6 2 2 ≤ 4 := by
      by_contra! h
      exact not_hasSumFreePartitionMod_six_two_two_five
        ((le_modularSchurNumber_iff (by decide) (by decide)).mp (by omega))
    omega
  · rintro ⟨hk3, hl02⟩
    have hlmod : l % 6 = 0 ∨ l % 6 = 2 := by
      rcases hl02 with h0 | h2
      · change l % 6 = 0 % 6 at h0
        omega
      · change l % 6 = 2 % 6 at h2
        omega
    have hge : 5 ≤ modularSchurNumber 6 k l :=
      le_modularSchurNumber_of_partition_le (m := 6) (k := 3) (by decide) (by decide) hk3
        (hasSumFreePartitionMod_six_even (k := 2) (by decide) (by omega) (by omega))
    have hle : modularSchurNumber 6 k l ≤ 5 := modularSchurNumber_le_sub_one (by decide) hk
    omega

/-- **Modular Schur numbers modulo 7.** Let $k$ and $l$ be positive integers and let $S_7(k, l)$
be the generalized Schur number modulo $7$. If $l \equiv 1 \pmod 7$, then $S_7(k, l) = 0$.
Otherwise $S_7(k, l) = 1$ if $k = 1$ and $l \ne 3$; $S_7(k, l) = 2$ if $k = 1$ and $l = 3$, or
$k = 2$ and $l \ge 4$; $S_7(k, l) = 3$ if $k = 2$ and $l \in \{2, 3\}$, or $k = 3$ and $l \ge 5$;
$S_7(k, l) = 4$ if $k = 4$ and $l \ge 5$; $S_7(k, l) = 5$ if $k = 3$ and $l = 3$, or $k = 5$ and
$l \ge 5$; and $S_7(k, l) = 6$ if $k = 3$ and $l \in \{2, 4\}$, or $k \in \{4, 5\}$ and
$2 \le l \le 4$, or $k \ge 6$.

Source: Jourdan D'orville, Kai An Sim, Kok Bin Wong, and Chee Kit Ho, *Modular
Generalizations of Schur Numbers*, INTEGERS 25 (2025), Article A62, Theorem 10
(`integers-2025-A62-thm-10`). -/
theorem modularSchurNumber_seven (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    (l ≡ 1 [MOD 7] → modularSchurNumber 7 k l = 0) ∧
      (¬ l ≡ 1 [MOD 7] →
        ((k = 1 ∧ l ≠ 3) → modularSchurNumber 7 k l = 1) ∧
        (((k = 1 ∧ l = 3) ∨ (k = 2 ∧ 4 ≤ l)) → modularSchurNumber 7 k l = 2) ∧
        (((k = 2 ∧ (l = 2 ∨ l = 3)) ∨ (k = 3 ∧ 5 ≤ l)) → modularSchurNumber 7 k l = 3) ∧
        ((k = 4 ∧ 5 ≤ l) → modularSchurNumber 7 k l = 4) ∧
        (((k = 3 ∧ l = 3) ∨ (k = 5 ∧ 5 ≤ l)) → modularSchurNumber 7 k l = 5) ∧
        (((k = 3 ∧ (l = 2 ∨ l = 4)) ∨ ((k = 4 ∨ k = 5) ∧ 2 ≤ l ∧ l ≤ 4) ∨ 6 ≤ k) →
          modularSchurNumber 7 k l = 6)) := by
  refine ⟨(modularSchurNumber_eq_zero_iff 7 k l (by decide) hk).mpr, ?_⟩
  intro h1
  have hl2 : 2 ≤ l := by
    change ¬ l % 7 = 1 % 7 at h1
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨rfl, hl3⟩
    exact (modularSchurNumber_one_eq_one_iff l 7 hl2 (by decide) h1).mpr (by omega)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, hl4⟩)
    · have hge : 2 ≤ modularSchurNumber 7 1 3 :=
        (le_modularSchurNumber_iff (by decide) (by decide)).mpr
          (hasSumFreePartitionMod_of_pair_classes (by decide) ![0, 0] ![1] ![2]
            (by decide) (by decide))
      have hle : modularSchurNumber 7 1 3 ≤ 2 := by
        by_contra! h
        obtain ⟨c, hc⟩ := (le_modularSchurNumber_iff (by decide) (by decide)).mp
          (by omega : 3 ≤ modularSchurNumber 7 1 3)
        exact not_same_color_of_pair_sum hc (a := 1) (b := 1) (y := 3) (t := 0)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (Subsingleton.elim _ _) (Subsingleton.elim _ _) (by decide)
      omega
    · rcases eq_or_lt_of_le hl4 with rfl | hl5
      · have hge : 2 ≤ modularSchurNumber 7 2 4 := by
          simpa only [pow_one] using le_modularSchurNumber_prime_pow 7 1 2 4 Nat.prime_seven
            (by decide) (by decide) h1 (by decide) (by decide)
        have hle : modularSchurNumber 7 2 4 ≤ 2 := by
          by_contra! h
          exact not_hasSumFreePartitionMod_seven_two_four
            ((le_modularSchurNumber_iff (by decide) (by decide)).mp (by omega))
        omega
      · exact modularSchurNumber_seven_ge_five_le_six (by decide) (by decide) (by omega) h1
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, hl5⟩)
    · have hge : 3 ≤ modularSchurNumber 7 2 2 :=
        (le_modularSchurNumber_iff (by decide) (by decide)).mpr
          (hasSumFreePartitionMod_of_pair_classes (by decide) ![0, 1, 0] ![1, 2] ![3, 2]
            (by decide) (by decide))
      have hle : modularSchurNumber 7 2 2 ≤ 3 := by
        by_contra! h
        exact not_hasSumFreePartitionMod_seven_two_two
          ((le_modularSchurNumber_iff (by decide) (by decide)).mp (by omega))
      omega
    · have hge : 3 ≤ modularSchurNumber 7 2 3 :=
        (le_modularSchurNumber_iff (by decide) (by decide)).mpr
          (hasSumFreePartitionMod_of_pair_classes (by decide) ![0, 0, 1] ![1, 3] ![2, 3]
            (by decide) (by decide))
      have hle : modularSchurNumber 7 2 3 ≤ 3 := by
        by_contra! h
        exact not_hasSumFreePartitionMod_seven_two_three
          ((le_modularSchurNumber_iff (by decide) (by decide)).mp (by omega))
      omega
    · exact modularSchurNumber_seven_ge_five_le_six (by decide) (by decide) hl5 h1
  · rintro ⟨rfl, hl5⟩
    exact modularSchurNumber_seven_ge_five_le_six (by decide) (by decide) hl5 h1
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, hl5⟩)
    · have hge : 5 ≤ modularSchurNumber 7 3 3 :=
        (le_modularSchurNumber_iff (by decide) (by decide)).mpr
          (hasSumFreePartitionMod_of_pair_classes (by decide) ![0, 0, 1, 2, 1] ![1, 3, 4] ![2, 5, 4]
            (by decide) (by decide))
      have hle : modularSchurNumber 7 3 3 ≤ 5 := by
        by_contra! h
        exact not_hasSumFreePartitionMod_seven_three_three_six
          ((le_modularSchurNumber_iff (by decide) (by decide)).mp (by omega))
      omega
    · exact modularSchurNumber_seven_ge_five_le_six (by decide) (by decide) hl5 h1
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨hk45, hl2', hl4'⟩ | hk6)
    · have hge : 6 ≤ modularSchurNumber 7 3 2 :=
        (le_modularSchurNumber_iff (by decide) (by decide)).mpr
          (hasSumFreePartitionMod_of_pair_classes (by decide)
            ![0, 1, 0, 2, 1, 2] ![1, 2, 4] ![3, 5, 6] (by decide) (by decide))
      have hle : modularSchurNumber 7 3 2 ≤ 6 :=
        modularSchurNumber_le_sub_one (by decide) (by decide)
      omega
    · have hge : 6 ≤ modularSchurNumber 7 3 4 :=
        (le_modularSchurNumber_iff (by decide) (by decide)).mpr
          (hasSumFreePartitionMod_of_pair_classes (by decide)
            ![0, 1, 2, 2, 1, 0] ![1, 2, 3] ![6, 5, 4] (by decide) (by decide))
      have hle : modularSchurNumber 7 3 4 ≤ 6 :=
        modularSchurNumber_le_sub_one (by decide) (by decide)
      omega
    · have hk3 : 3 ≤ k := by omega
      have hk4 : 4 ≤ k := by omega
      have hle : modularSchurNumber 7 k l ≤ 6 := modularSchurNumber_le_sub_one (by decide) hk
      rcases (by omega : l = 2 ∨ l = 3 ∨ l = 4) with rfl | rfl | rfl
      · have hge : 6 ≤ modularSchurNumber 7 k 2 :=
          le_modularSchurNumber_of_partition_le (m := 7) (k := 3) (by decide) (by decide) hk3
            (hasSumFreePartitionMod_of_pair_classes (by decide)
              ![0, 1, 0, 2, 1, 2] ![1, 2, 4] ![3, 5, 6] (by decide) (by decide))
        omega
      · have hge : 6 ≤ modularSchurNumber 7 k 3 :=
          le_modularSchurNumber_of_partition_le (m := 7) (k := 4) (by decide) (by decide) hk4
            (hasSumFreePartitionMod_of_pair_classes (by decide)
              ![0, 0, 1, 2, 1, 3] ![1, 3, 4, 6] ![2, 5, 4, 6] (by decide) (by decide))
        omega
      · have hge : 6 ≤ modularSchurNumber 7 k 4 :=
          le_modularSchurNumber_of_partition_le (m := 7) (k := 3) (by decide) (by decide) hk3
            (hasSumFreePartitionMod_of_pair_classes (by decide)
              ![0, 1, 2, 2, 1, 0] ![1, 2, 3] ![6, 5, 4] (by decide) (by decide))
        omega
    · simpa only [pow_one] using modularSchurNumber_prime_pow_eq 7 1 k l Nat.prime_seven
        (by decide) hl h1 (by simpa only [pow_one] using hk6)

end -- public section

end MetaMathlibExt
