/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Data.Fintype.Sigma

/-!
# Weighted composition sums

These lemmas unify the first-part decompositions from `HoradamCompositionSumRecurrence`,
`GibonacciCompositionSum` and `PellPellLucasCompositionSumsSqrtTwo`. Keeping the first weight
on the left lets the recurrence work over any semiring.
-/

namespace MetaMathlibExt.WeightedComposition

/- Prepend the part `i + 1` to a composition of `n - i`, where `i ≤ n`. -/
@[expose] public def prepend (n : ℕ) (p : Σ i : Fin (n + 1), Composition (n - i.val)) :
    Composition (n + 1) :=
  ((Composition.single (p.1.val + 1) (Nat.succ_pos _)).append p.2).cast (by
    have := p.1.isLt
    omega)

/- Every composition of `n + 1` has a unique first part `i + 1` and remaining composition. -/
public lemma prepend_bijective (n : ℕ) : Function.Bijective (prepend n) := by
  constructor
  · rintro ⟨i, c⟩ ⟨j, d⟩ h
    have hblocks := congrArg Composition.blocks h
    change (i.val + 1) :: c.blocks = (j.val + 1) :: d.blocks at hblocks
    obtain ⟨hij, hcd⟩ := List.cons.inj hblocks
    have : i = j := Fin.ext (by omega)
    subst j
    rw [Composition.ext hcd]
  · rintro ⟨l, hpos, hsum⟩
    obtain _ | ⟨b, l⟩ := l
    · simp at hsum
    cases b with
    | zero => simp at hpos
    | succ i =>
      simp only [List.sum_cons] at hsum
      let c : Composition (n - i) :=
        ⟨l, fun h => hpos (List.mem_cons_of_mem _ h), by omega⟩
      exact ⟨⟨⟨i, by omega⟩, c⟩, rfl⟩

/- For a composition `c` of `n` and weights in a commutative monoid, replacing each `w j`
by `w j * x ^ (j - 1)` multiplies the product by `x ^ (n - c.length)`. -/
public lemma prod_map_mul_pow {M : Type*} [inst : CommMonoid M] (w : ℕ → M) (x : M)
    {n : ℕ} (c : Composition n) :
    (c.blocks.map fun j => w j * x ^ (j - 1)).prod =
      x ^ (n - c.length) * ∏ i : Fin c.length, w (c.blocksFun i) := by
  have hsum : ∑ i : Fin c.length, (c.blocksFun i - 1) = n - c.length := by
    rw [Finset.sum_tsub_distrib _ (fun i _ => c.one_le_blocksFun i), c.sum_blocksFun]
    simp
  rw [← c.ofFn_blocksFun, List.map_ofFn, List.prod_ofFn]
  simp only [Function.comp_apply, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, hsum, mul_comm]

variable {R : Type*} [inst : Semiring R] (w : ℕ → R)

/- For semiring weights `w`, sum the ordered products of part weights over all compositions
of `n`. The empty product is `1`. -/
@[expose] public noncomputable def compositionSum (n : ℕ) : R :=
  ∑ c : Composition n, (c.blocks.map w).prod

/- The unique composition of zero has empty product `1`. -/
public lemma compositionSum_zero : compositionSum w 0 = 1 := by
  simp [compositionSum, (Composition.blocks_eq_nil _).mpr rfl, composition_card]

/- For semiring weights `w`, the sum for `n + 1` is the sum over `0 ≤ i ≤ n` of the
first weight `w (i + 1)` times the sum for `n - i`. -/
public lemma compositionSum_succ (n : ℕ) :
    compositionSum w (n + 1) =
      ∑ i ∈ Finset.range (n + 1), w (i + 1) * compositionSum w (n - i) := by
  let e := Equiv.ofBijective (prepend n) (prepend_bijective n)
  unfold compositionSum
  rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  change (((i.val + 1) :: c.blocks).map w).prod = _
  rw [List.map_cons, List.prod_cons]

end MetaMathlibExt.WeightedComposition
