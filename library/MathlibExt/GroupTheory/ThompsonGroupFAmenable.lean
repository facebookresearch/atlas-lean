/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import MathlibExt.GroupTheory.AmenableGroup
public import MathlibExt.GroupTheory.SpecificGroups.ThompsonGroupF
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Thompson's group F is not amenable

`MathlibExt.GroupTheory.ThompsonGroupFAmenableWanted.conjecture` is the statement that Thompson's
group `F`, given by its two-generator, two-relator presentation, satisfies the Følner condition
`IsAmenable`.

## Main results

* `MathlibExt.GroupTheory.ThompsonGroupFAmenableWanted.conjecture_refuted`: Thompson's group `F`
  is not amenable.

## Proof

The group acts on `ℕ` by replacing finite strings of least significant binary digits. A *cone* is
the set of numbers with a given finite string of least significant digits, listed from the least
significant one, and dropping that string identifies the cone with `ℕ`. Every separated pair of
cones used in the correlation estimate lies in one orbit of the group, with these identifications
respected (the nested child–grandchild pairs are bounded separately).

Fix `m ≥ 2` pairwise separated cones, the *children* of `ℕ`. A finite set `Q` of natural numbers
gets a vector in the unit ball of the Hilbert space of square-summable sequences: zero if `Q`
misses a child, and otherwise (since `m ≥ 2` forces every child preimage to be strictly smaller)
the value of a map `f` at the average of the vectors that `Q` induces on the children. The map `f`
is uniformly continuous on the unit ball and moves every point by more than
`1 / 8`.

If the group were amenable, then averaging over a Følner set of translates of one finite set would
make the mean inner product of the vectors of two cones in such a pair almost independent of the
pair. Hence the average `u` of the vectors of the children is close in mean square to the average
`z i` of the vectors of the children of the `i`-th child, with an error that tends to zero as `m`
grows. The translates can be made to meet every child of every child, so `u` is also the average of
the vectors `f (z i)`. By uniform continuity `u` is then close to `f u`, which is impossible.

## References

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`OWR-4792-011`), CC BY 4.0. The record gives its source as S.-D. Friedman, M. Magidor and W. H.
Woodin, Set Theory, Oberwolfach Report 2/2011, Oberwolfach Rep. 8 (2011), no. 1, 85–140,
https://doi.org/10.4171/owr/2011/02.

The first proof that Thompson's group F is not amenable appeared in OpenAI, manuscript of 23
September 2026 (not read; unverified). This proof follows L. Bartholdi, "A one-page proof of
non-amenability of Thompson's group F", arXiv:2612.08669, and K. Juschenko, "A note on
non-amenability of Thompson's group F", arXiv:2612.04474; S.-h. Kim and Y. Lodha, "A note on the
proof of nonamenability of F", arXiv:2610.18360, was also read. This proof makes no claim of
independence or priority.
-/

namespace MathlibExt.GroupTheory.ThompsonGroupFAmenableWanted

open CannonFloydParry (ThompsonGroupF)

section Proof

open scoped RealInnerProductSpace Pointwise symmDiff

/-! ### An action of Thompson's group on the natural numbers -/

/-- The first generator acts on `ℕ`, viewed as the disjoint union of the even and the odd numbers:
`2 * n ↦ 4 * n`, `4 * n + 1 ↦ 4 * n + 2` and `4 * n + 3 ↦ 2 * n + 1`. -/
private def genA : Equiv.Perm ℕ where
  toFun n := if n % 2 = 0 then 2 * n else if n % 4 = 1 then n + 1 else n / 2
  invFun n := if n % 4 = 0 then n / 2 else if n % 4 = 2 then n - 1 else 2 * n + 1
  left_inv n := by dsimp only; split_ifs <;> omega
  right_inv n := by dsimp only; split_ifs <;> omega

/-- The second generator fixes the even numbers and acts on the odd numbers `2 * n + 1` as `genA`
acts on `n`. -/
private def genB : Equiv.Perm ℕ where
  toFun n := if n % 2 = 0 then n else 2 * genA (n / 2) + 1
  invFun n := if n % 2 = 0 then n else 2 * genA.symm (n / 2) + 1
  left_inv n := by
    dsimp only
    split_ifs with h h₁
    · rfl
    · omega
    · rw [show (2 * genA (n / 2) + 1) / 2 = genA (n / 2) by omega, Equiv.symm_apply_apply]
      omega
  right_inv n := by
    dsimp only
    split_ifs with h h₁
    · rfl
    · omega
    · rw [show (2 * genA.symm (n / 2) + 1) / 2 = genA.symm (n / 2) by omega,
        Equiv.apply_symm_apply]
      omega

/-- The embedding of `ℕ` onto the even numbers, which inserts `0` as the new least significant
binary digit. -/
private def zeroCone (n : ℕ) : ℕ := 2 * n

/-- The embedding of `ℕ` onto the odd numbers, which inserts `1` as the new least significant
binary digit. -/
private def oneCone (n : ℕ) : ℕ := 2 * n + 1

private theorem genA_zero (n : ℕ) : genA (zeroCone n) = zeroCone (zeroCone n) := by
  simp only [genA, zeroCone, Equiv.coe_fn_mk]; split_ifs <;> omega

private theorem genA_one_zero (n : ℕ) : genA (oneCone (zeroCone n)) = zeroCone (oneCone n) := by
  simp only [genA, zeroCone, oneCone, Equiv.coe_fn_mk]; split_ifs <;> omega

private theorem genA_one_one (n : ℕ) : genA (oneCone (oneCone n)) = oneCone n := by
  simp only [genA, oneCone, Equiv.coe_fn_mk]; split_ifs <;> omega

private theorem genB_zero (n : ℕ) : genB (zeroCone n) = zeroCone n := by
  simp only [genB, zeroCone, Equiv.coe_fn_mk]; split_ifs <;> omega

private theorem genB_one (n : ℕ) : genB (oneCone n) = oneCone (genA n) := by
  simp only [genB, oneCone, Equiv.coe_fn_mk]
  rw [ite_eq_right (by omega), show (2 * n + 1) / 2 = n by omega]

private theorem cone_cases (n : ℕ) : (∃ k, n = zeroCone k) ∨ ∃ k, n = oneCone k := by
  rcases Nat.even_or_odd' n with ⟨k, h | h⟩
  exacts [Or.inl ⟨k, h⟩, Or.inr ⟨k, h⟩]

private theorem genA_symm_zero_zero (n : ℕ) :
    genA.symm (zeroCone (zeroCone n)) = zeroCone n := by
  rw [Equiv.symm_apply_eq, genA_zero]

private theorem genA_symm_zero_one (n : ℕ) :
    genA.symm (zeroCone (oneCone n)) = oneCone (zeroCone n) := by
  rw [Equiv.symm_apply_eq, genA_one_zero]

private theorem genA_symm_one (n : ℕ) : genA.symm (oneCone n) = oneCone (oneCone n) := by
  rw [Equiv.symm_apply_eq, genA_one_one]

private theorem genB_symm_zero (n : ℕ) : genB.symm (zeroCone n) = zeroCone n := by
  rw [Equiv.symm_apply_eq, genB_zero]

private theorem genB_symm_one (n : ℕ) : genB.symm (oneCone n) = oneCone (genA.symm n) := by
  rw [Equiv.symm_apply_eq, genB_one, Equiv.apply_symm_apply]

private theorem genA_mul_genB_inv_fixed (n : ℕ) :
    (genA * genB⁻¹) (oneCone (oneCone n)) = oneCone (oneCone n) := by
  simp [Equiv.Perm.inv_def, genB_symm_one, genA_symm_one, genA_one_one]

/-- A permutation fixing the cones `0` and `10` has support disjoint from that of `genA * genB⁻¹`,
which fixes the cone `11`. -/
private theorem commute_of_fixed {g : Equiv.Perm ℕ} (h₀ : ∀ n, g (zeroCone n) = zeroCone n)
    (h₁ : ∀ n, g (oneCone (zeroCone n)) = oneCone (zeroCone n)) :
    Commute (genA * genB⁻¹) g := by
  apply Equiv.Perm.Disjoint.commute
  intro n
  rcases cone_cases n with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · exact Or.inr (h₀ n)
  rcases cone_cases n with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · exact Or.inr (h₁ n)
  · exact Or.inl (genA_mul_genB_inv_fixed n)

private theorem commute_one : Commute (genA * genB⁻¹) (genA⁻¹ * genB * genA) := by
  apply commute_of_fixed <;> intro n <;>
    simp [Equiv.Perm.inv_def, Equiv.symm_apply_eq, genA_zero, genA_one_zero, genB_zero]

private theorem commute_two : Commute (genA * genB⁻¹) (genA⁻¹ ^ 2 * genB * genA ^ 2) := by
  apply commute_of_fixed <;> intro n <;>
    simp [pow_two, Equiv.Perm.inv_def, Equiv.symm_apply_eq, genA_zero, genA_one_zero, genB_zero]

/-- The action of the presented group on `ℕ` in which the generators act as `genA` and `genB`. -/
private def coneAction : ThompsonGroupF →* Equiv.Perm ℕ :=
  PresentedGroup.toGroup (f := ![genA, genB]) (by
    intro r hr
    rcases hr with rfl | hr
    · simpa [commutatorElement_def] using commute_one.commutator_eq
    · obtain rfl := Set.mem_singleton_iff.mp hr
      simpa [commutatorElement_def] using commute_two.commutator_eq)

private theorem genA_mem : genA ∈ coneAction.range := ⟨PresentedGroup.of 0, by simp [coneAction]⟩

private theorem genB_mem : genB ∈ coneAction.range := ⟨PresentedGroup.of 1, by simp [coneAction]⟩

/-! ### Transitivity on pairs of separated cones -/

/-- The permutation `expander k` fixes the cones `1^(c+1) 0` with `c < k`, carries the halves
`1^(k+1) 0 0` and `1^(k+1) 0 1` of the cone `1^(k+1) 0` onto `1^(k+1) 0` and `1^(k+2) 0`, and
carries the cones `1^(c+1) 0` with `c > k` onto `1^(c+2) 0`. -/
private def expander : ℕ → Equiv.Perm ℕ
  | 0 => genB⁻¹
  | k + 1 => genA⁻¹ * expander k * genA

private theorem expander_mem (k : ℕ) : expander k ∈ coneAction.range := by
  induction k with
  | zero => exact inv_mem genB_mem
  | succ k ih => exact mul_mem (mul_mem (inv_mem genA_mem) ih) genA_mem

private theorem expander_succ_apply (k n : ℕ) :
    expander (k + 1) n = genA.symm (expander k (genA n)) := rfl

private theorem expander_zeroCone (k n : ℕ) : expander k (zeroCone n) = zeroCone n := by
  induction k generalizing n with
  | zero => exact genB_symm_zero n
  | succ k ih => rw [expander_succ_apply, genA_zero, ih, genA_symm_zero_zero]

private theorem genA_iterate (k n : ℕ) : genA (oneCone^[k + 2] n) = oneCone^[k + 1] n := by
  simp only [Function.iterate_succ_apply', genA_one_one]

private theorem genA_symm_iterate (k n : ℕ) :
    genA.symm (oneCone^[k + 1] n) = oneCone^[k + 2] n := by
  rw [Equiv.symm_apply_eq, genA_iterate]

private theorem expander_left {c k : ℕ} (h : c < k) (n : ℕ) :
    expander k (oneCone^[c + 1] (zeroCone n)) = oneCone^[c + 1] (zeroCone n) := by
  induction k generalizing c n with
  | zero => omega
  | succ k ih =>
    rw [expander_succ_apply]
    cases c with
    | zero =>
      simp only [zero_add, Function.iterate_one]
      rw [genA_one_zero, expander_zeroCone, genA_symm_zero_one]
    | succ c => rw [genA_iterate, ih (by omega), genA_symm_iterate]

private theorem expander_zero_zero (k n : ℕ) :
    expander k (oneCone^[k + 1] (zeroCone (zeroCone n))) = oneCone^[k + 1] (zeroCone n) := by
  induction k with
  | zero => exact (genB_symm_one _).trans (congrArg _ (genA_symm_zero_zero n))
  | succ k ih => rw [expander_succ_apply, genA_iterate, ih, genA_symm_iterate]

private theorem expander_zero_one (k n : ℕ) :
    expander k (oneCone^[k + 1] (zeroCone (oneCone n))) = oneCone^[k + 2] (zeroCone n) := by
  induction k with
  | zero => exact (genB_symm_one _).trans (congrArg _ (genA_symm_zero_one n))
  | succ k ih => rw [expander_succ_apply, genA_iterate, ih, genA_symm_iterate]

private theorem expander_right (k d n : ℕ) :
    expander k (oneCone^[k + 2 + d] n) = oneCone^[k + 3 + d] n := by
  induction k with
  | zero =>
    rw [show 0 + 2 + d = d + 1 + 1 by omega, show 0 + 3 + d = d + 2 + 1 by omega,
      Function.iterate_succ_apply', Function.iterate_succ_apply' (n := d + 2),
      ← genA_symm_iterate]
    exact genB_symm_one _
  | succ k ih =>
    rw [expander_succ_apply, show k + 1 + 2 + d = k + 1 + d + 2 by omega, genA_iterate,
      show k + 1 + d + 1 = k + 2 + d by omega, ih, show k + 3 + d = k + 2 + d + 1 by omega,
      genA_symm_iterate]
    congr 1; omega

/-- Some element of the group carries the cones `s` and `t` to `10` and `1110`, respecting their
identifications with `ℕ`. -/
private def Movable (s t : ℕ → ℕ) : Prop :=
  ∃ g : ThompsonGroupF, (∀ n, coneAction g (s n) = oneCone^[1] (zeroCone n)) ∧
    ∀ n, coneAction g (t n) = oneCone^[3] (zeroCone n)

private theorem Movable.of_map {s t s' t' : ℕ → ℕ} {g : Equiv.Perm ℕ} (hg : g ∈ coneAction.range)
    (h : Movable s' t') (hs : ∀ n, g (s n) = s' n) (ht : ∀ n, g (t n) = t' n) : Movable s t := by
  obtain ⟨g, rfl⟩ := hg
  obtain ⟨f, hf, hf'⟩ := h
  exact ⟨f * g, fun n => by simp [hs, hf], fun n => by simp [ht, hf']⟩

/-- The cone `1^(a+1) 0`. -/
private def unit (a n : ℕ) : ℕ := oneCone^[a + 1] (zeroCone n)

/-- The cone `1^b 0` inside the cone `1^(a+1) 0`. -/
private def nest (a b n : ℕ) : ℕ := oneCone^[a + 1] (zeroCone (oneCone^[b] (zeroCone n)))

private theorem movable_unit {a b : ℕ} (h : a + 2 ≤ b) : Movable (unit a) (unit b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction a with
  | zero =>
    induction d with
    | zero => exact ⟨1, fun n => by simp [unit], fun n => by simp [unit]⟩
    | succ d ih =>
      refine ih.of_map (inv_mem (expander_mem 1)) (fun n => ?_) fun n => ?_
      · rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
        exact (expander_left one_pos n).symm
      · rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, unit, unit,
          show 0 + 2 + d + 1 = 1 + 2 + d by omega, expander_right]
        congr 1; omega
  | succ a ih =>
    refine ih.of_map genA_mem (fun n => genA_iterate _ _) fun n => ?_
    rw [unit, show a + 1 + 2 + d + 1 = a + 2 + d + 2 by omega, genA_iterate]
    rfl

private theorem nest_step (a b n : ℕ) : expander a (nest a (b + 1) n) = nest (a + 1) b n := by
  rw [nest, Function.iterate_succ_apply' (n := b), expander_zero_one, nest]

private theorem movable_unit_nest {c a b : ℕ} (h : c + 1 ≤ a) (h' : c + 2 ≤ a + b) :
    Movable (unit c) (nest a b) := by
  induction b generalizing a with
  | zero =>
    exact (movable_unit h').of_map (expander_mem a) (expander_left (by omega))
      (expander_zero_zero a)
  | succ b ih =>
    exact (ih (a := a + 1) (by omega) (by omega)).of_map (expander_mem a)
      (expander_left (by omega)) (nest_step a b)

private theorem expander_unit {a c : ℕ} (h : a + 1 ≤ c) (n : ℕ) :
    expander a (unit c n) = unit (c + 1) n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [unit, show a + 1 + d + 1 = a + 2 + d by omega, expander_right, unit]
  congr 1; omega

private theorem movable_nest_unit {c a b : ℕ} (h : a + 2 ≤ c) : Movable (nest a b) (unit c) := by
  induction b generalizing a c with
  | zero =>
    exact (movable_unit (b := c + 1) (by omega)).of_map (expander_mem a) (expander_zero_zero a)
      (expander_unit (by omega))
  | succ b ih =>
    exact (ih (a := a + 1) (c := c + 1) (by omega)).of_map (expander_mem a) (nest_step a b)
      (expander_unit (by omega))

private theorem movable_nest_nest {a b b' : ℕ} (h : b + 2 ≤ b') :
    Movable (nest a b) (nest a b') := by
  obtain ⟨b', rfl⟩ : ∃ d, b' = d + 1 := ⟨b' - 1, by omega⟩
  induction b generalizing a b' with
  | zero =>
    exact (movable_unit_nest (c := a) (a := a + 1) (b := b') (by omega) (by omega)).of_map
      (expander_mem a) (expander_zero_zero a) (nest_step a b')
  | succ b ih =>
    obtain ⟨b', rfl⟩ : ∃ d, b' = d + 1 := ⟨b' - 1, by omega⟩
    exact (ih (a := a + 1) b' (by omega)).of_map (expander_mem a) (nest_step a b)
      (nest_step a (b' + 1))

/-- The children of the root: the cones `1^(2 * i + 1) 0`, any two of which are separated. -/
private def child (i n : ℕ) : ℕ := unit (2 * i) n

private theorem child_child (i j n : ℕ) : child i (child j n) = nest (2 * i) (2 * j + 1) n := rfl

private theorem child_injective (i : ℕ) : Function.Injective (child i) := by
  have h₀ : Function.Injective zeroCone := fun a b h => by simp only [zeroCone] at h; omega
  have h₁ : Function.Injective oneCone := fun a b h => by simp only [oneCone] at h; omega
  exact (h₁.iterate _).comp h₀

private theorem movable_child {j k : ℕ} (h : j < k) : Movable (child j) (child k) :=
  movable_unit (by omega)

private theorem movable_grandchild (i : ℕ) {j k : ℕ} (h : j < k) :
    Movable (child i ∘ child j) (child i ∘ child k) :=
  movable_nest_nest (by omega)

private theorem movable_child_grandchild {i j : ℕ} (k : ℕ) (h : j < i) :
    Movable (child j) (child i ∘ child k) :=
  movable_unit_nest (by omega) (by omega)

private theorem movable_grandchild_child {i j : ℕ} (k : ℕ) (h : i < j) :
    Movable (child i ∘ child k) (child j) :=
  movable_nest_unit (by omega)



/-! ### A uniformly continuous map with no almost fixed point -/

/-- The real Hilbert space of square-summable sequences. -/
private abbrev SeqSpace := lp (fun _ : ℕ => ℝ) 2

/-- The sum of the squares of the coordinates of `p` from index `n` on. -/
private noncomputable def sqTail (p : SeqSpace) (n : ℕ) : ℝ :=
  ‖p‖ ^ 2 - ∑ k ∈ Finset.range n, p k ^ 2

private theorem hasSum_sq (p : SeqSpace) : HasSum (fun k => p k ^ 2) (‖p‖ ^ 2) := by
  simpa [pow_two] using lp.hasSum_inner (𝕜 := ℝ) p p

private theorem hasSum_sqTail (p : SeqSpace) (n : ℕ) :
    HasSum (fun k => p (k + n) ^ 2) (sqTail p n) := by
  rw [hasSum_nat_add_iff (f := fun k => p k ^ 2) n]
  simpa [sqTail] using hasSum_sq p

private theorem sqTail_nonneg (p : SeqSpace) (n : ℕ) : 0 ≤ sqTail p n :=
  (hasSum_sqTail p n).nonneg fun _ => sq_nonneg _

private theorem sqTail_succ (p : SeqSpace) (n : ℕ) : sqTail p (n + 1) = sqTail p n - p n ^ 2 := by
  rw [sqTail, Finset.sum_range_succ, sqTail]
  ring

private theorem sqTail_antitone (p : SeqSpace) : Antitone (sqTail p) :=
  antitone_nat_of_succ_le fun n => by linarith [sqTail_succ p n, sq_nonneg (p n)]

private theorem tendsto_sqTail (p : SeqSpace) :
    Filter.Tendsto (sqTail p) Filter.atTop (nhds 0) := by
  rw [← sub_self (‖p‖ ^ 2)]
  exact (hasSum_sq p).tendsto_sum_nat.const_sub (‖p‖ ^ 2)

private theorem abs_sqTail_sub_le {p q : SeqSpace} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (n : ℕ) :
    |sqTail p n - sqTail q n| ≤ 4 * ‖p - q‖ := by
  have hsum : ‖p + q‖ ≤ 2 := (norm_add_le p q).trans (by linarith)
  have hmul : ‖p - q‖ * ‖p + q‖ ≤ 2 * ‖p - q‖ := by
    nlinarith [norm_nonneg (p - q)]
  have h₁ : |‖p‖ ^ 2 - ‖q‖ ^ 2| ≤ 2 * ‖p - q‖ := by
    rw [sq_sub_sq, abs_mul, mul_comm]
    have := abs_norm_sub_norm_le p q
    have h₂ : |‖p‖ + ‖q‖| ≤ 2 := by
      rw [abs_of_nonneg (by positivity)]
      linarith
    nlinarith [abs_nonneg (‖p‖ - ‖q‖), abs_nonneg (‖p‖ + ‖q‖)]
  have hle (x : SeqSpace) : ∑ k ∈ Finset.range n, x k ^ 2 ≤ ‖x‖ ^ 2 :=
    sub_nonneg.mp (sqTail_nonneg x n)
  have h₂ : |∑ k ∈ Finset.range n, (p - q) k * (p + q) k| ≤ 2 * ‖p - q‖ := by
    refine (abs_le_of_sq_le_sq ?_ (by positivity)).trans hmul
    calc
      _ ≤ (∑ k ∈ Finset.range n, (p - q) k ^ 2) * ∑ k ∈ Finset.range n, (p + q) k ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ ‖p - q‖ ^ 2 * ‖p + q‖ ^ 2 :=
        mul_le_mul (hle _) (hle _) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have heq : sqTail p n - sqTail q n =
      (‖p‖ ^ 2 - ‖q‖ ^ 2) - ∑ k ∈ Finset.range n, (p - q) k * (p + q) k := by
    have : ∑ k ∈ Finset.range n, (p - q) k * (p + q) k =
        ∑ k ∈ Finset.range n, p k ^ 2 - ∑ k ∈ Finset.range n, q k ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply]
      ring
    rw [this, sqTail, sqTail]
    ring
  rw [heq]
  exact (abs_sub _ _).trans (by linarith)

/-- The level of `n` adds the squared tails from `n` and from `n + 2`. -/
private noncomputable def level (p : SeqSpace) (n : ℕ) : ℝ := sqTail p n + sqTail p (n + 2)

private theorem level_antitone (p : SeqSpace) : Antitone (level p) := fun _ _ h =>
  add_le_add (sqTail_antitone p h) (sqTail_antitone p (by omega))

private theorem exists_level_lt (p : SeqSpace) {c : ℝ} (hc : 0 < c) : ∃ n, level p n < c := by
  have h : Filter.Tendsto (level p) Filter.atTop (nhds (0 + 0)) :=
    (tendsto_sqTail p).add ((tendsto_sqTail p).comp (Filter.tendsto_add_atTop_nat 2))
  rw [add_zero] at h
  exact (h.eventually_lt_const hc).exists

/-- The survival function of `thresholdLaw p`: the probability that the level of every index below
`n` exceeds a uniform random threshold in `[5 / 64, 1 / 8]`. -/
private noncomputable def survival (p : SeqSpace) : ℕ → ℝ
  | 0 => 1
  | n + 1 => max 0 (min 1 ((64 * level p n - 5) / 3))

private theorem survival_succ_eq_one {p : SeqSpace} {n : ℕ} (h : 1 / 8 ≤ level p n) :
    survival p (n + 1) = 1 := by
  rw [survival, min_eq_left (by linarith), max_eq_right zero_le_one]

private theorem survival_succ_eq_zero {p : SeqSpace} {n : ℕ} (h : level p n ≤ 5 / 64) :
    survival p (n + 1) = 0 := by
  rw [survival, max_eq_left ((min_le_right _ _).trans (by linarith))]

private theorem survival_antitone (p : SeqSpace) : Antitone (survival p) := by
  refine antitone_nat_of_succ_le fun n => ?_
  cases n with
  | zero => exact max_le zero_le_one (min_le_left _ _)
  | succ n =>
    have := level_antitone p (Nat.le_succ n)
    exact max_le_max le_rfl (min_le_min le_rfl (by linarith))

private theorem exists_survival_eq_zero (p : SeqSpace) : ∃ N, ∀ n, N ≤ n → survival p n = 0 := by
  obtain ⟨N, hN⟩ := exists_level_lt p (c := 5 / 64) (by norm_num)
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact survival_succ_eq_zero ((level_antitone p (by omega)).trans hN.le)

private theorem abs_survival_sub_le {p q : SeqSpace} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (n : ℕ) :
    |survival p n - survival q n| ≤ 175 * ‖p - q‖ := by
  cases n with
  | zero => simp [survival]
  | succ n =>
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
    have h₀ := abs_le.mp (abs_sqTail_sub_le hp hq n)
    have h₂ := abs_le.mp (abs_sqTail_sub_le hp hq (n + 2))
    rw [abs_le]
    constructor <;> simp only [level] <;> linarith [norm_nonneg (p - q)]

private theorem mass_mem (p : SeqSpace) :
    Memℓp (fun n => survival p n - survival p (n + 1)) 2 := by
  obtain ⟨N, hN⟩ := exists_survival_eq_zero p
  refine (memℓp_zero ((Finset.range N).finite_toSet.subset fun n hn => ?_)).of_exponent_ge
    zero_le
  by_contra h
  have h' : N ≤ n := by simpa using h
  exact hn (by simp [hN n h', hN (n + 1) (by omega)])

/-- The law of the first index whose level is at most a uniform random threshold in
`[5 / 64, 1 / 8]`. -/
private noncomputable def thresholdLaw (p : SeqSpace) : SeqSpace := ⟨_, mass_mem p⟩

private theorem thresholdLaw_apply (p : SeqSpace) (n : ℕ) :
    thresholdLaw p n = survival p n - survival p (n + 1) := rfl

private theorem thresholdLaw_nonneg (p : SeqSpace) (n : ℕ) : 0 ≤ thresholdLaw p n :=
  sub_nonneg.mpr (survival_antitone p (Nat.le_succ n))

private theorem sum_thresholdLaw {p : SeqSpace} {N : ℕ} (hN : ∀ n, N ≤ n → survival p n = 0) :
    ∑ n ∈ Finset.range N, thresholdLaw p n = 1 := by
  simp only [thresholdLaw_apply]
  rw [Finset.sum_range_sub', hN N le_rfl]
  simp [survival]

private theorem norm_sq_eq_sum {x : SeqSpace} {N : ℕ} (hx : ∀ n, N ≤ n → x n = 0) :
    ‖x‖ ^ 2 = ∑ n ∈ Finset.range N, x n ^ 2 :=
  (hasSum_sq x).unique <| hasSum_sum_of_ne_finset_zero fun n hn => by
    rw [hx n (by simpa using hn)]
    simp

private theorem thresholdLaw_eq_zero {p : SeqSpace} {N : ℕ}
    (hN : ∀ n, N ≤ n → survival p n = 0) (n : ℕ) (hn : N ≤ n) : thresholdLaw p n = 0 := by
  rw [thresholdLaw_apply, hN n hn, hN (n + 1) (by omega), sub_zero]

private theorem norm_thresholdLaw_le (p : SeqSpace) : ‖thresholdLaw p‖ ≤ 1 := by
  obtain ⟨N, hN⟩ := exists_survival_eq_zero p
  have hsum := sum_thresholdLaw hN
  refine (sq_le_one_iff₀ (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_sum (thresholdLaw_eq_zero hN), ← hsum]
  refine Finset.sum_le_sum fun n hn => ?_
  have h₀ := thresholdLaw_nonneg p n
  have h₁ : thresholdLaw p n ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ => thresholdLaw_nonneg p k) hn
  nlinarith

/-- The map `thresholdLaw` is uniformly continuous on the unit ball. -/
private theorem norm_thresholdLaw_sub_sq_le {p q : SeqSpace} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    ‖thresholdLaw p - thresholdLaw q‖ ^ 2 ≤ 700 * ‖p - q‖ := by
  obtain ⟨M, hM⟩ := exists_survival_eq_zero p
  obtain ⟨M', hM'⟩ := exists_survival_eq_zero q
  have hN : ∀ n, max M M' ≤ n → survival p n = 0 := fun n hn => hM n (le_of_max_le_left hn)
  have hN' : ∀ n, max M M' ≤ n → survival q n = 0 := fun n hn => hM' n (le_of_max_le_right hn)
  rw [norm_sq_eq_sum (N := max M M') fun n hn => by
    rw [lp.coeFn_sub, Pi.sub_apply, thresholdLaw_eq_zero hN n hn, thresholdLaw_eq_zero hN' n hn,
      sub_zero]]
  calc
    _ ≤ ∑ n ∈ Finset.range (max M M'),
        350 * ‖p - q‖ * (thresholdLaw p n + thresholdLaw q n) := by
      refine Finset.sum_le_sum fun n _ => ?_
      rw [lp.coeFn_sub, Pi.sub_apply]
      have h₀ := thresholdLaw_nonneg p n
      have h₁ := thresholdLaw_nonneg q n
      have h₂ : |thresholdLaw p n - thresholdLaw q n| ≤ 350 * ‖p - q‖ := by
        have ha := abs_le.mp (abs_survival_sub_le hp hq n)
        have hb := abs_le.mp (abs_survival_sub_le hp hq (n + 1))
        rw [thresholdLaw_apply, thresholdLaw_apply, abs_le]
        constructor <;> linarith
      have h₃ : |thresholdLaw p n - thresholdLaw q n| ≤ thresholdLaw p n + thresholdLaw q n := by
        rw [abs_le]
        constructor <;> linarith
      rw [← sq_abs, pow_two]
      exact mul_le_mul h₂ h₃ (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_thresholdLaw hN, sum_thresholdLaw hN']
      ring

/-- The map `thresholdLaw` moves every point by more than `1 / 8`. Otherwise the law would charge
at most three consecutive indices, so its norm would be too large for the tail of `p`. -/
private theorem lt_norm_thresholdLaw_sub_sq (p : SeqSpace) :
    1 / 64 < ‖thresholdLaw p - p‖ ^ 2 := by
  classical
  by_contra! hle
  have ha := exists_level_lt p (c := 1 / 8) (by norm_num)
  have hb : ∃ n, level p n ≤ 5 / 64 :=
    (exists_level_lt p (c := 5 / 64) (by norm_num)).imp fun _ h => h.le
  obtain ⟨a, haspec, hamin⟩ : ∃ a, level p a < 1 / 8 ∧ ∀ n < a, 1 / 8 ≤ level p n :=
    ⟨Nat.find ha, Nat.find_spec ha, fun n hn => not_lt.mp (Nat.find_min ha hn)⟩
  obtain ⟨b, hbspec, hbmin⟩ : ∃ b, level p b ≤ 5 / 64 ∧ ∀ n < b, 5 / 64 < level p n :=
    ⟨Nat.find hb, Nat.find_spec hb, fun n hn => not_le.mp (Nat.find_min hb hn)⟩
  have hzero (n : ℕ) (hn : b + 1 ≤ n) : survival p n = 0 := by
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact survival_succ_eq_zero ((level_antitone p (by omega)).trans hbspec)
  have hone : survival p a = 1 := by
    cases a with
    | zero => rfl
    | succ a => exact survival_succ_eq_one (hamin a (Nat.lt_succ_self a))
  have htail : sqTail p (b + 1) ≤ 1 / 64 := by
    have h : sqTail p (b + 1) = sqTail (thresholdLaw p - p) (b + 1) := by
      refine (hasSum_sqTail p _).unique ((hasSum_sqTail _ _).congr_fun fun k => ?_)
      rw [lp.coeFn_sub, Pi.sub_apply, thresholdLaw_eq_zero hzero _ (by omega)]
      ring
    rw [h]
    refine le_trans ?_ hle
    exact sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hlevel : sqTail p a + sqTail p (a + 2) < 1 / 8 := haspec
  have hanti := sqTail_antitone p (show a ≤ a + 2 by omega)
  have hba : b ≤ a + 2 := by
    by_contra! h
    have h₁ := hbmin (b - 1) (by omega)
    have h₂ := sqTail_antitone p (show a + 2 ≤ b - 1 by omega)
    rw [level, show b - 1 + 2 = b + 1 by omega] at h₁
    linarith
  have hupper : sqTail (thresholdLaw p) a ≤
      2 * sqTail p a + 2 * sqTail (thresholdLaw p - p) a := by
    refine hasSum_le (fun k => ?_) (hasSum_sqTail _ a)
      (((hasSum_sqTail p a).mul_left 2).add ((hasSum_sqTail (thresholdLaw p - p) a).mul_left 2))
    rw [lp.coeFn_sub, Pi.sub_apply]
    nlinarith [sq_nonneg (thresholdLaw p (k + a) - 2 * p (k + a))]
  have hdiff : sqTail (thresholdLaw p - p) a ≤ 1 / 64 :=
    (sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hle
  have hlower : 1 / 3 ≤ sqTail (thresholdLaw p) a := by
    have h₀ := sqTail_succ (thresholdLaw p) a
    have h₁ := sqTail_succ (thresholdLaw p) (a + 1)
    have h₂ := sqTail_succ (thresholdLaw p) (a + 2)
    have h₃ := sqTail_nonneg (thresholdLaw p) (a + 3)
    have hs : thresholdLaw p a + thresholdLaw p (a + 1) + thresholdLaw p (a + 2) = 1 := by
      rw [thresholdLaw_apply, thresholdLaw_apply, thresholdLaw_apply, hone,
        hzero (a + 2 + 1) (by omega)]
      ring
    generalize thresholdLaw p a = x at *
    generalize thresholdLaw p (a + 1) = y at *
    generalize thresholdLaw p (a + 2) = z at *
    have hz : z = 1 - x - y := by linarith
    subst hz
    nlinarith [sq_nonneg (x - y), sq_nonneg (x - (1 - x - y)), sq_nonneg (y - (1 - x - y))]
  linarith [sqTail_nonneg p (a + 2)]


/-! ### The recursive vector of a finite set -/

private theorem child_disjoint {i j : ℕ} (h : i ≠ j) (n k : ℕ) : child i n ≠ child j k := by
  wlog hij : i < j generalizing i j n k
  · exact (this h.symm k n (by omega)).symm
  obtain ⟨g, hg, hg'⟩ := movable_child hij
  intro heq
  have := (hg n).symm.trans ((congrArg (coneAction g) heq).trans (hg' k))
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, zeroCone, oneCone] at this
  omega

/-- The vector of a finite set `Q`: it is zero unless every child cone meets `Q` with strictly
smaller preimage cardinality (which holds whenever `m ≥ 2` and every child meets finite `Q`, see
`recVec_eq`), and otherwise it is the threshold law of the average of the child vectors. -/
private noncomputable def recVec (m : ℕ) (Q : Set ℕ) : SeqSpace :=
  open scoped Classical in
  if _h : ∀ i : Fin m, (child i ⁻¹' Q).Nonempty ∧ (child i ⁻¹' Q).ncard < Q.ncard then
    thresholdLaw ((m : ℝ)⁻¹ • ∑ i : Fin m, recVec m (child i ⁻¹' Q))
  else 0
termination_by Q.ncard
decreasing_by exact (_h i).2

private theorem norm_recVec_le (m : ℕ) (Q : Set ℕ) : ‖recVec m Q‖ ≤ 1 := by
  rw [recVec]
  split_ifs
  · exact norm_thresholdLaw_le _
  · simp

private theorem recVec_eq {m : ℕ} (hm : 2 ≤ m) {Q : Set ℕ} (hQ : Q.Finite)
    (h : ∀ i : Fin m, (child i ⁻¹' Q).Nonempty) :
    recVec m Q = thresholdLaw ((m : ℝ)⁻¹ • ∑ i : Fin m, recVec m (child i ⁻¹' Q)) := by
  rw [recVec, dite_eq_left]
  refine fun i => ⟨h i, ?_⟩
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨n, hn⟩ := h j
  rw [← Set.ncard_image_of_injective _ (child_injective i)]
  refine Set.ncard_lt_ncard ⟨Set.image_preimage_subset _ _, fun hsub => ?_⟩ hQ
  obtain ⟨k, _, hk⟩ := hsub hn
  exact child_disjoint (Fin.val_injective.ne hj.symm) k n hk

/-! ### Averages over Følner sets -/

/-- Averages over a Følner set of functions bounded by one are almost invariant. -/
private theorem exists_almost_invariant {G : Type*} [Group G] (hG : IsAmenable G) (K : Finset G)
    {ε : ℝ} (hε : 0 < ε) : ∃ S : Finset G, S.Nonempty ∧ ∀ h ∈ K, ∀ ψ : G → ℝ, (∀ g, |ψ g| ≤ 1) →
      |∑ g ∈ S, ψ (h * g) - ∑ g ∈ S, ψ g| ≤ ε * S.card := by
  classical
  obtain ⟨S, hS, hF⟩ := hG K ε hε
  refine ⟨S, hS, fun h hh ψ hψ => ?_⟩
  have hlt := hF h hh
  rw [div_lt_iff₀ (by exact_mod_cast hS.card_pos)] at hlt
  have hsum : ∑ g ∈ S, ψ (h * g) = ∑ g ∈ h • S, ψ g :=
    (Finset.sum_image fun _ _ _ _ he => mul_left_cancel he).symm
  have hbound (T : Finset G) : |∑ g ∈ T, ψ g| ≤ T.card :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun g _ => hψ g).trans_eq (by simp))
  rw [hsum, ← Finset.sum_sdiff_sub_sum_sdiff]
  refine (abs_sub _ _).trans ((add_le_add (hbound _) (hbound _)).trans (le_trans ?_ hlt.le))
  rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  push_cast
  rfl

/-- The translate of `Q` by `g` in the action `coneAction`. -/
private def translate (Q : Set ℕ) (g : ThompsonGroupF) : Set ℕ := {n | (coneAction g)⁻¹ n ∈ Q}

private theorem Movable.exists_translate {s t : ℕ → ℕ} (h : Movable s t) :
    ∃ h : ThompsonGroupF, ∀ Q g,
      unit 0 ⁻¹' translate Q (h * g) = s ⁻¹' translate Q g ∧
      unit 2 ⁻¹' translate Q (h * g) = t ⁻¹' translate Q g := by
  obtain ⟨f, hf, hf'⟩ := h
  refine ⟨f, fun Q g => ⟨?_, ?_⟩⟩ <;> ext n
  · have : (coneAction f).symm (unit 0 n) = s n := (Equiv.symm_apply_eq _).mpr (hf n).symm
    simp [translate, this]
  · have : (coneAction f).symm (unit 2 n) = t n := (Equiv.symm_apply_eq _).mpr (hf' n).symm
    simp [translate, this]

private theorem abs_inner_le_one {x y : SeqSpace} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : |⟪x, y⟫| ≤ 1 :=
  (abs_real_inner_le_norm x y).trans <|
    (mul_le_mul hx hy (norm_nonneg y) zero_le_one).trans_eq (one_mul 1)

/-- If Thompson's group is amenable, then there are finite sets `X g`, containing `A` for every
`g ∈ S`, such that the average over `g ∈ S` of the inner product of two cone vectors is nearly the
same
for all pairs of cones that some group element carries, in one order, to `10` and `1110`. -/
private theorem exists_uniform_correlation {ι : Type*} [Finite ι] (hF : IsAmenable ThompsonGroupF)
    (word : ι → ℕ → ℕ) {A : Set ℕ} (hA : A.Finite) (c : Set ℕ → SeqSpace) (hc : ∀ Q, ‖c Q‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset ThompsonGroupF) (X : ThompsonGroupF → Set ℕ) (α : ℝ), S.Nonempty ∧
      (∀ g, (X g).Finite) ∧ (∀ g ∈ S, A ⊆ X g) ∧
      ∀ i j, Movable (word i) (word j) ∨ Movable (word j) (word i) →
        |∑ g ∈ S, ⟪c (word i ⁻¹' X g), c (word j ⁻¹' X g)⟫ - α| ≤ ε * S.card := by
  classical
  have := Fintype.ofFinite ι
  have hmove (p : ι × ι) : ∃ h : ThompsonGroupF, Movable (word p.1) (word p.2) → ∀ Q g,
      unit 0 ⁻¹' translate Q (h * g) = word p.1 ⁻¹' translate Q g ∧
      unit 2 ⁻¹' translate Q (h * g) = word p.2 ⁻¹' translate Q g := by
    by_cases h : Movable (word p.1) (word p.2)
    · exact h.exists_translate.imp fun _ h _ => h
    · exact ⟨1, fun h' => absurd h' h⟩
  choose mover hmover using hmove
  obtain ⟨S, hS, hinv⟩ := exists_almost_invariant hF (Finset.univ.image mover) hε
  let Q : Set ℕ := ⋃ g ∈ S, (coneAction g).symm '' A
  have hQ : Q.Finite := S.finite_toSet.biUnion fun g _ => hA.image _
  let ψ (g : ThompsonGroupF) : ℝ :=
    ⟪c (unit 0 ⁻¹' translate Q g), c (unit 2 ⁻¹' translate Q g)⟫
  have hψ (g : ThompsonGroupF) : |ψ g| ≤ 1 :=
    abs_inner_le_one (hc _) (hc _)
  have key (i j : ι) (h : Movable (word i) (word j)) :
      |∑ g ∈ S, ⟪c (word i ⁻¹' translate Q g), c (word j ⁻¹' translate Q g)⟫ - ∑ g ∈ S, ψ g| ≤
        ε * S.card := by
    have := hinv (mover (i, j)) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) ψ hψ
    simpa only [ψ, (hmover (i, j) h Q _).1, (hmover (i, j) h Q _).2] using this
  refine ⟨S, translate Q, ∑ g ∈ S, ψ g, hS, fun g => ?_, fun g hg a ha => ?_, fun i j h => ?_⟩
  · exact hQ.preimage (Equiv.injective _).injOn
  · exact Set.mem_biUnion hg (Set.mem_image_of_mem _ ha)
  · rcases h with h | h
    · exact key i j h
    · simpa only [real_inner_comm] using key j i h

/-! ### Comparing two generations -/

private theorem norm_average_sub_sq {m : ℕ} (a b : Fin m → SeqSpace) :
    ‖(m : ℝ)⁻¹ • ∑ j, a j - (m : ℝ)⁻¹ • ∑ j, b j‖ ^ 2 =
      (m : ℝ)⁻¹ ^ 2 * ∑ j, ∑ k, (⟪a j, a k⟫ + ⟪b j, b k⟫ - 2 * ⟪a j, b k⟫) := by
  rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_sq_real,
    ← real_inner_self_eq_norm_sq (∑ j, a j), ← real_inner_self_eq_norm_sq (∑ j, b j), sum_inner,
    sum_inner, sum_inner]
  simp only [inner_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private theorem norm_average_le {m : ℕ} (a : Fin m → SeqSpace) (ha : ∀ j, ‖a j‖ ≤ 1) :
    ‖(m : ℝ)⁻¹ • ∑ j, a j‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [norm_smul, norm_inv, Real.norm_natCast, inv_mul_le_iff₀ hm', mul_one]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ha j).trans_eq (by simp))

/-- Let `a` and `b` be two families of `m` vectors of norm at most one, depending on `g ∈ S`. If
the mean inner products of distinct members of `a`, of distinct members of `b`, and of `a j` with
`b k` for `j ≠ i`, are all within `ε` of one number, then the mean square distance between the
averages of `a` and `b` is at most `4 * ε + 8 / m`. -/
private theorem generation_gap {m : ℕ} (hm : 0 < m) {G : Type*} (S : Finset G) {ε α : ℝ}
    (hε : 0 < ε) (i : Fin m) (a b : G → Fin m → SeqSpace)
    (ha : ∀ g j, ‖a g j‖ ≤ 1) (hb : ∀ g j, ‖b g j‖ ≤ 1)
    (haa : ∀ j k, j ≠ k → |∑ g ∈ S, ⟪a g j, a g k⟫ - α| ≤ ε * S.card)
    (hbb : ∀ j k, j ≠ k → |∑ g ∈ S, ⟪b g j, b g k⟫ - α| ≤ ε * S.card)
    (hab : ∀ j k, j ≠ i → |∑ g ∈ S, ⟪a g j, b g k⟫ - α| ≤ ε * S.card) :
    ∑ g ∈ S, ‖(m : ℝ)⁻¹ • ∑ j, a g j - (m : ℝ)⁻¹ • ∑ j, b g j‖ ^ 2 ≤
      (4 * ε + 8 / m) * S.card := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hterm (j k : Fin m) :
      ∑ g ∈ S, (⟪a g j, a g k⟫ + ⟪b g j, b g k⟫ - 2 * ⟪a g j, b g k⟫) ≤
        (4 * ε + (if j = k then 4 else 0) + if j = i then 4 else 0) * S.card := by
    have hcard : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    by_cases h : j = k ∨ j = i
    · have h4 : (4 : ℝ) ≤ 4 * ε + (if j = k then 4 else 0) + if j = i then 4 else 0 := by
        rcases h with h | h <;> simp only [h, ite_true] <;> split_ifs <;> linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h4 hcard)
      calc
        _ ≤ ∑ _g ∈ S, (4 : ℝ) := by
          refine Finset.sum_le_sum fun g _ => ?_
          have h₁ := abs_le.mp (abs_inner_le_one (ha g j) (ha g k))
          have h₂ := abs_le.mp (abs_inner_le_one (hb g j) (hb g k))
          have h₃ := abs_le.mp (abs_inner_le_one (ha g j) (hb g k))
          linarith
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    · obtain ⟨h₁, h₂⟩ := not_or.mp h
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h₃ := abs_le.mp (haa j k h₁)
      have h₄ := abs_le.mp (hbb j k h₁)
      have h₅ := abs_le.mp (hab j k h₂)
      simp only [h₁, h₂, ite_false]
      linarith
  calc
    _ = (m : ℝ)⁻¹ ^ 2 * ∑ j, ∑ k, ∑ g ∈ S,
        (⟪a g j, a g k⟫ + ⟪b g j, b g k⟫ - 2 * ⟪a g j, b g k⟫) := by
      simp only [norm_average_sub_sq]
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
    _ ≤ (m : ℝ)⁻¹ ^ 2 * ∑ j : Fin m, ∑ k : Fin m,
        (4 * ε + (if j = k then 4 else 0) + if j = i then 4 else 0) * S.card := by
      gcongr with j _ k _
      exact hterm j k
    _ = _ := by
      simp only [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.mem_univ, ite_true,
        nsmul_eq_mul, ← Finset.mul_sum]
      field_simp
      ring

/-- If `u` is the average of the vectors `thresholdLaw (z i)`, then the points `z i` cannot all be
close to `u`. -/
private theorem displacement_le {m : ℕ} (hm : 0 < m) (u : SeqSpace) (z : Fin m → SeqSpace)
    (hu : u = (m : ℝ)⁻¹ • ∑ i, thresholdLaw (z i)) (hz : ∀ i, ‖z i‖ ≤ 1) :
    1 / 128 ≤ 15680000 * ((m : ℝ)⁻¹ * ∑ i, ‖u - z i‖ ^ 2) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hu₁ : ‖u‖ ≤ 1 := by
    rw [hu]
    exact norm_average_le _ fun i => norm_thresholdLaw_le _
  have hsplit : thresholdLaw u - u =
      (m : ℝ)⁻¹ • ∑ i, (thresholdLaw u - thresholdLaw (z i)) := by
    rw [Finset.sum_sub_distrib, smul_sub, ← hu, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm'.ne', one_smul]
  have hsq : ‖thresholdLaw u - u‖ ^ 2 ≤
      (m : ℝ)⁻¹ * ∑ i, ‖thresholdLaw u - thresholdLaw (z i)‖ ^ 2 := by
    rw [hsplit, norm_smul, mul_pow, norm_inv, Real.norm_natCast, pow_two (m : ℝ)⁻¹, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [inv_mul_le_iff₀ hm']
    calc
      _ ≤ (∑ i, ‖thresholdLaw u - thresholdLaw (z i)‖) ^ 2 := by
        gcongr
        exact norm_sum_le _ _
      _ ≤ _ := sq_sum_le_card_mul_sum_sq.trans_eq (by simp)
  have hbound : (m : ℝ)⁻¹ * ∑ i, ‖thresholdLaw u - thresholdLaw (z i)‖ ^ 2 ≤
      (m : ℝ)⁻¹ * ∑ i, (1 / 128 + 15680000 * ‖u - z i‖ ^ 2) := by
    gcongr with i _
    refine (norm_thresholdLaw_sub_sq_le hu₁ (hz i)).trans ?_
    nlinarith [sq_nonneg (44800 * ‖u - z i‖ - 1)]
  have hconst : (m : ℝ)⁻¹ * ∑ i, (1 / 128 + 15680000 * ‖u - z i‖ ^ 2) =
      1 / 128 + 15680000 * ((m : ℝ)⁻¹ * ∑ i, ‖u - z i‖ ^ 2) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  linarith [lt_norm_thresholdLaw_sub_sq u]

/-- Amenability would give this inequality for every `m ≥ 2` and `ε > 0`. -/
private theorem amenable_bound (hF : IsAmenable ThompsonGroupF) {m : ℕ} (hm : 2 ≤ m) {ε : ℝ}
    (hε : 0 < ε) : 1 / 128 ≤ 15680000 * (4 * ε + 8 / m) := by
  have hm₀ : 0 < m := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm₀
  let word : Fin m ⊕ Fin m × Fin m → ℕ → ℕ :=
    Sum.elim (fun j => child j) fun p => child p.1 ∘ child p.2
  let A : Set ℕ := Set.range fun p : Fin m × Fin m => child p.1 (child p.2 0)
  obtain ⟨S, X, α, hS, hX, hAX, hcor⟩ := exists_uniform_correlation hF word (A := A)
    (Set.finite_range _) (recVec m) (norm_recVec_le m) hε
  let a (g : ThompsonGroupF) (j : Fin m) := recVec m (child j ⁻¹' X g)
  let b (i : Fin m) (g : ThompsonGroupF) (j : Fin m) := recVec m (child j ⁻¹' (child i ⁻¹' X g))
  let u (g : ThompsonGroupF) := (m : ℝ)⁻¹ • ∑ j, a g j
  let z (g : ThompsonGroupF) (i : Fin m) := (m : ℝ)⁻¹ • ∑ j, b i g j
  have hgap (i : Fin m) : ∑ g ∈ S, ‖u g - z g i‖ ^ 2 ≤ (4 * ε + 8 / m) * S.card := by
    refine generation_gap hm₀ S (α := α) hε i a (b i) (fun _ _ => norm_recVec_le _ _)
      (fun _ _ => norm_recVec_le _ _) (fun j k h => ?_) (fun j k h => ?_) fun j k h => ?_
    · refine hcor (.inl j) (.inl k) ?_
      rcases lt_or_gt_of_ne (Fin.val_injective.ne h) with h | h
      exacts [Or.inl (movable_child h), Or.inr (movable_child h)]
    · refine hcor (.inr (i, j)) (.inr (i, k)) ?_
      rcases lt_or_gt_of_ne (Fin.val_injective.ne h) with h | h
      exacts [Or.inl (movable_grandchild _ h), Or.inr (movable_grandchild _ h)]
    · refine hcor (.inl j) (.inr (i, k)) ?_
      rcases lt_or_gt_of_ne (Fin.val_injective.ne h) with h | h
      exacts [Or.inl (movable_child_grandchild _ h), Or.inr (movable_grandchild_child _ h)]
  have hdisp (g : ThompsonGroupF) (hg : g ∈ S) :
      1 / 128 ≤ 15680000 * ((m : ℝ)⁻¹ * ∑ i, ‖u g - z g i‖ ^ 2) := by
    refine displacement_le hm₀ (u g) (z g) ?_ fun i =>
      norm_average_le _ fun _ => norm_recVec_le _ _
    refine congrArg ((m : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun i _ => ?_)
    exact recVec_eq hm ((hX g).preimage (child_injective i).injOn) fun j =>
      ⟨0, hAX g hg ⟨(i, j), rfl⟩⟩
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have htotal := Finset.sum_le_sum hdisp
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    at htotal
  have hsum : (m : ℝ)⁻¹ * ∑ i, ∑ g ∈ S, ‖u g - z g i‖ ^ 2 ≤ (4 * ε + 8 / m) * S.card := by
    rw [inv_mul_le_iff₀ hm']
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hgap i
  refine le_of_mul_le_mul_left ?_ hcard
  linarith

end Proof

@[expose] public section

/-- The statement that Thompson's group `F` is amenable (canonical Følner
predicate `IsAmenable`).

Source: J. W. Cannon, W. J. Floyd and W. R. Parry, *Introductory notes on Richard Thompson's
groups*, Enseign. Math. (2) 42 (1996), 215–256, §4, p. 227, <https://doi.org/10.5169/seals-87877>;
M. G. Brin and C. C. Squier, *Groups of piecewise linear homeomorphisms of the real line*, Invent.
Math. 79 (1985), 485–498, <https://doi.org/10.1007/BF01388519>.
-/
def conjecture : Prop := _root_.IsAmenable ThompsonGroupF

/-- **Thompson's group F is not amenable (claim).** Thompson's group $F$ is not amenable, in the
sense of the Følner predicate `IsAmenable`. This is the negation of `conjecture`.

Sources:
- J. W. Cannon, W. J. Floyd and W. R. Parry, *Introductory notes on Richard Thompson's groups*,
  Enseign. Math. (2) 42 (1996), 215–256, <https://doi.org/10.5169/seals-87877> (§4, p. 227:
  they report that Geoghegan conjectured in 1979 that `F` is not amenable, and write that "it is
  still unknown whether or not F is amenable").
- S.-h. Kim and Y. Lodha, *A note on the proof of nonamenability of F*, arXiv:2610.18360 (2026),
  <https://arxiv.org/abs/2610.18360> (Theorem 0.1, unrefereed: they state that $F$ is nonamenable,
  citing a preprint by OpenAI, 23 September 2026, unrefereed).
-/
public theorem conjecture_refuted : ¬ conjecture := by
  intro h
  have := amenable_bound h (m := 10 ^ 11) (by norm_num) (ε := 1 / 10 ^ 11) (by norm_num)
  norm_num at this

end

end MathlibExt.GroupTheory.ThompsonGroupFAmenableWanted
