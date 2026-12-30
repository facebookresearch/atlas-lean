/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SemigroupPrimes.Triangle
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Strip approximations to the triangle

For coprime generators `1 < c < d` and `D > 0`, strip `i` runs from `ℓ + i / D`
(excluded) to `ℓ + (i + 1) / D` (included) in units of `cd`. The residue threshold
is `(i + a) / D`. The limit for the union of the first `J` strips assumes `0 < J ≤ D`
and `0 ≤ a ≤ 1`.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SemigroupPrimes.Generators

open Finset Filter Topology Real

/-- The height `ℓ + i / D` in units of the product of the generators, taking `i / 0 = 0`. -/
def level (ℓ : ℕ) (D : ℝ) (i : ℕ) := ℓ + i / D

/-- For coprime generators `1 < c < d`, the primes in the arc at level `i+1` outside the arc at
level `i`, both with residue threshold `(i + a) / D`. -/
def strip (g : Generators) (ℓ : ℕ) (D a : ℝ) (i : ℕ) :=
  g.arc (level ℓ D (i + 1)) ((i + a) / D) \ g.arc (level ℓ D i) ((i + a) / D)

/-- For coprime generators `1 < c < d`, the union of the first `J` strips at threshold `ℓ` with
denominator `D` and offset `a`. -/
def stairs (g : Generators) (ℓ J : ℕ) (D a : ℝ) := (range J).biUnion (g.strip ℓ D a)

variable (g : Generators) (ℓ : ℕ) {J : ℕ} {D a : ℝ}

/-- For `D > 0`, the levels `ℓ + i / D` are nondecreasing in the natural index `i`. -/
theorem level_mono (hD : 0 < D) : Monotone (level ℓ D) := by
  intro i j hij
  unfold level
  gcongr

private theorem level_nonneg (hD : 0 < D) (i : ℕ) : 0 ≤ level ℓ D i := by unfold level; positivity

private theorem mem_arc {t b : ℝ} (ht : 0 ≤ t) {n : ℕ} :
    n ∈ g.arc t b ↔ (n : ℝ) ≤ t * g.area ∧ n.Prime ∧ g.position n ≤ b := by
  rw [arc, mem_filter, Nat.mem_primesLE, Nat.le_floor_iff (mul_nonneg ht g.area_pos.le), and_assoc]

/-- For coprime generators `1 < c < d` and `D > 0`, a natural `n` lies in strip `i` exactly when
it is prime, `(ℓ + i / D)cd < n ≤ (ℓ + (i+1) / D)cd`, and its normalized residue is at most
`(i + a) / D`. -/
theorem mem_strip (hD : 0 < D) {i n : ℕ} :
    n ∈ g.strip ℓ D a i ↔ level ℓ D i * g.area < (n : ℝ) ∧
      (n : ℝ) ≤ level ℓ D (i + 1) * g.area ∧ n.Prime ∧ g.position n ≤ (i + a) / D := by
  rw [strip, Finset.mem_sdiff, g.mem_arc (level_nonneg _ hD _),
    g.mem_arc (level_nonneg _ hD _)]
  grind

private theorem strip_disjoint (hD : 0 < D) :
    Pairwise (Function.onFun Disjoint (g.strip ℓ D a)) := by
  have aux {i j : ℕ} (hi : i < j) : Disjoint (g.strip ℓ D a i) (g.strip ℓ D a j) := by
    refine disjoint_left.mpr fun n hn hn' => ?_
    exact (g.mem_strip ℓ hD |>.mp hn').1.not_ge
      ((g.mem_strip ℓ hD |>.mp hn).2.1.trans (mul_le_mul_of_nonneg_right
        (level_mono ℓ hD (show i + 1 ≤ j from hi)) g.area_pos.le))
  exact fun _ _ h => (lt_or_gt_of_ne h).elim aux fun h' => (aux h').symm

private theorem strip_limit (hD : 0 < D) (i : ℕ) (h : (i + a) / D ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun g : Generators => mass (g.strip ℓ D a i) / g.area)
      large (𝓝 (((i : ℝ) + a) / D ^ 2)) := by
  let b := (i + a) / D
  have hs (g : Generators) : g.arc (level ℓ D i) b ⊆ g.arc (level ℓ D (i + 1)) b := by
    intro p hp
    obtain ⟨hl, he⟩ := (g.mem_arc (level_nonneg _ hD _)).mp hp
    exact (g.mem_arc (level_nonneg _ hD _)).mpr ⟨hl.trans (mul_le_mul_of_nonneg_right
      (level_mono ℓ hD (Nat.le_succ i)) g.area_pos.le), he⟩
  have hl := (arc_limit h (level_nonneg ℓ hD (i + 1))).sub (arc_limit h (level_nonneg ℓ hD i))
  rw [show level ℓ D (i + 1) * ((i + a) / D) - level ℓ D i * ((i + a) / D) =
      (i + a) / D ^ 2 by unfold level; push_cast; ring] at hl
  refine hl.congr fun g => ?_
  rw [← sub_div, mass, mass, mass, strip, sum_sdiff_eq_sub (hs g)]

private theorem strip_sum (hJ : 0 < J) (D a : ℝ) :
    ∑ i ∈ range J, ((i : ℝ) + a) / D ^ 2 =
      (J : ℝ) / D * ((J : ℝ) / D + (2 * a - 1) / D) / 2 := by
  have h : ((∑ i ∈ range J, i : ℕ) : ℝ) * 2 = J * ((J : ℝ) - 1) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hJ]
    exact_mod_cast sum_range_id_mul_two J
  rw [Nat.cast_sum] at h
  rw [← sum_div, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    show ∑ i ∈ range J, (i : ℝ) = J * ((J : ℝ) - 1) / 2 by linarith]
  ring

/-- Fix natural `ℓ`, positive natural `J`, real `D ≥ J`, and `0 ≤ a ≤ 1`. As `c` tends to infinity
over coprime generators `1 < c < d`, the logarithmic mass of the first `J` strips divided by `cd`
tends to `(J/D) * (J/D + (2*a-1)/D) / 2`. -/
theorem stairs_limit (hJ : 0 < J) (hD : (J : ℝ) ≤ D) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun g : Generators => mass (g.stairs ℓ J D a) / g.area) large
      (𝓝 ((J : ℝ) / D * ((J : ℝ) / D + (2 * a - 1) / D) / 2)) := by
  have hD' : 0 < D := (Nat.cast_pos.mpr hJ).trans_le hD
  rw [← strip_sum hJ]
  have h (i : ℕ) (hi : i ∈ range J) := strip_limit ℓ hD' i (a := a) (by
    refine ⟨div_nonneg (add_nonneg (by positivity) ha.1) hD'.le,
      (div_le_one hD').mpr (le_trans ?_ hD)⟩
    have h : (i : ℝ) + 1 ≤ J := by exact_mod_cast mem_range.mp hi
    linarith [ha.2])
  refine (tendsto_finsetSum _ h).congr fun g => ?_
  rw [stairs, mass, sum_biUnion (fun _ _ _ _ hij => g.strip_disjoint ℓ hD' hij), sum_div]
  rfl

end MetaMathlibExt.SemigroupPrimes.Generators
