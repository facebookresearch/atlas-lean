/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.SupIndep

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.DFinsupp

/-!
# The Lefschetz decomposition for graded `sl₂`-pairs

Let `K` be a division ring of characteristic zero and `A` a `K`-module with submodules
`grade k`, `k ∈ ℤ`, vanishing outside `[0, 2n]`. Let `L` and `Λ` be endomorphisms of `A` of
degrees `+2` and `-2` such that the commutator `⁅L, Λ⁆ = L Λ - Λ L` acts on `grade k` as
multiplication by `k - n` (`Module.End.IsLefschetzPair`). This is the situation of an
`sl₂`-triple `(H, L, Λ)` (`IsSl2Triple H L Λ` in `Module.End K A`) in which `H` acts on `grade k`
as `k - n` (`Module.End.IsLefschetzPair.of_lie_eq`), as for the Lefschetz operator of a Kähler
form and its adjoint on the exterior algebra of a hermitian vector space of complex dimension `n`.
The definitions and the formulas for strings of primitive vectors only need `K` to be a ring; the
usual setting of a field of characteristic zero (`ℝ` or `ℂ` in Huybrechts) is a special case.

The *primitive* part of degree `j` is `P j = grade j ⊓ ker Λ` (`Module.End.lefschetzPrimitive`).
We prove:

* the **Lefschetz decomposition**: `grade k = ⨁_{r ≥ 0} L ^ r (P (k - 2 r))`, as an equality of
  submodules (`Module.End.IsLefschetzPair.iSup_map_pow_lefschetzPrimitive`) together with the
  independence of the summands (`Module.End.IsLefschetzPair.iSupIndep_map_pow_lefschetzPrimitive`);
* nonzero primitive vectors live in degrees `j ≤ n`
  (`Module.End.IsLefschetzPair.eq_zero_of_mem_lefschetzPrimitive_of_lt`), are killed by `L ^ m`
  for `m > n - j` (`Module.End.IsLefschetzPair.pow_apply_eq_zero_of_mem_lefschetzPrimitive`), and
  `L ^ m` is injective on `P j` for `m ≤ n - j`
  (`Module.End.IsLefschetzPair.pow_apply_eq_zero_iff_of_mem_lefschetzPrimitive`);
* **hard Lefschetz**: `L ^ m` maps `grade k` bijectively onto `grade (k + 2 m)` when `k + m = n`
  (`Module.End.IsLefschetzPair.bijOn_pow`), so `grade k` and `grade (2 n - k)` have the same
  `finrank` (`Module.End.IsLefschetzPair.finrank_grade_eq`);
* the **primitive criterion**: in every degree `k`, with `m = max(0, n - k + 1)` (the subtraction
  taken in `ℤ`), a vector `x ∈ grade k` is primitive if and only if `L ^ m x = 0`
  (`Module.End.IsLefschetzPair.mem_lefschetzPrimitive_iff_pow_apply_eq_zero`).

No finiteness assumption on `A` is needed, and neither the equality of the dimensions in degrees
`k` and `2 n - k` nor the vanishing of a power of `L` on each primitive vector is assumed: both are
consequences. The proofs are elementary: for a primitive `p` of degree `j`,
`Λ (L ^ (r + 1) p) = (r + 1) (n - j - r) • L ^ r p`; this gives the bounds on primitive vectors, and
the decomposition of `grade k` follows by induction on `k` (for `k ≤ n + 1`) or, applying the same
argument to the pair `(Λ, L)` with the reversed grading, on `2 n - k` (for `k ≥ n - 1`).

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer (2005), Section 1.2,
  Proposition 1.2.30 (the Lefschetz decomposition, stated there over `ℝ` and `ℂ`; it is the
  special case of the results here for an abstract graded pair over a division ring of
  characteristic zero).
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public section

open Finset

namespace Module.End

section RingPart

variable {K A : Type*} [Ring K] [AddCommGroup A] [Module K A]

/-- A *Lefschetz pair* of endomorphisms `L`, `Λ` of `A` for a grading `grade : ℤ → Submodule K A` of
length `2 n`: `L` raises degrees by `2`, `Λ` lowers them by `2`, the commutator `L Λ - Λ L` acts on
`grade k` as multiplication by `k - n`, and `grade k = ⊥` unless `0 ≤ k ≤ 2 n`. The grades are not
required to span `A`, nor to be independent. -/
structure IsLefschetzPair (L Λ : Module.End K A) (grade : ℤ → Submodule K A) (n : ℕ) : Prop where
  /-- `L` maps `grade k` into `grade (k + 2)`. -/
  apply_mem_of_mem : ∀ ⦃k : ℤ⦄ ⦃x : A⦄, x ∈ grade k → L x ∈ grade (k + 2)
  /-- `Λ` maps `grade k` into `grade (k - 2)`. -/
  apply_mem_of_mem' : ∀ ⦃k : ℤ⦄ ⦃x : A⦄, x ∈ grade k → Λ x ∈ grade (k - 2)
  /-- `L Λ - Λ L` acts on `grade k` as multiplication by `k - n`. -/
  sub_apply_eq : ∀ ⦃k : ℤ⦄ ⦃x : A⦄, x ∈ grade k → L (Λ x) - Λ (L x) = ((k - n : ℤ) : K) • x
  /-- The grades of negative degree vanish. -/
  grade_eq_bot_of_lt : ∀ ⦃k : ℤ⦄, k < 0 → grade k = ⊥
  /-- The grades of degree above `2 n` vanish. -/
  grade_eq_bot_of_gt : ∀ ⦃k : ℤ⦄, 2 * (n : ℤ) < k → grade k = ⊥

/-- The *primitive part* of degree `j` for an endomorphism `Λ` and a grading `grade`: the vectors
of `grade j` killed by `Λ`. -/
def lefschetzPrimitive (Λ : Module.End K A) (grade : ℤ → Submodule K A) (j : ℤ) :
    Submodule K A :=
  grade j ⊓ LinearMap.ker Λ

/-- A vector is primitive of degree `j` if and only if it lies in `grade j` and is killed by
`Λ`. -/
theorem mem_lefschetzPrimitive {Λ : Module.End K A} {grade : ℤ → Submodule K A} {j : ℤ} {x : A} :
    x ∈ lefschetzPrimitive Λ grade j ↔ x ∈ grade j ∧ Λ x = 0 :=
  Iff.rfl

namespace IsLefschetzPair

/-- An `sl₂`-triple compatible with a grading gives a Lefschetz pair. Let `H`, `L`, `Λ` be
endomorphisms of `A` with `⁅L, Λ⁆ = H` (for instance `t.lie_e_f` for `t : IsSl2Triple H L Λ`), where
`H` acts on `grade k` as multiplication by `k - n`, `L` raises and `Λ` lowers degrees by `2`, and
`grade k = ⊥` unless `0 ≤ k ≤ 2 n`. Then `L`, `Λ` form a Lefschetz pair for `grade`. -/
theorem of_lie_eq {L Λ H : Module.End K A} {grade : ℤ → Submodule K A} {n : ℕ}
    (hLΛ : ⁅L, Λ⁆ = H) (hH : ∀ ⦃k : ℤ⦄ ⦃x : A⦄, x ∈ grade k → H x = ((k - n : ℤ) : K) • x)
    (hL : ∀ ⦃k : ℤ⦄ ⦃x : A⦄, x ∈ grade k → L x ∈ grade (k + 2))
    (hΛ : ∀ ⦃k : ℤ⦄ ⦃x : A⦄, x ∈ grade k → Λ x ∈ grade (k - 2))
    (hlt : ∀ ⦃k : ℤ⦄, k < 0 → grade k = ⊥) (hgt : ∀ ⦃k : ℤ⦄, 2 * (n : ℤ) < k → grade k = ⊥) :
    IsLefschetzPair L Λ grade n where
  apply_mem_of_mem := hL
  apply_mem_of_mem' := hΛ
  sub_apply_eq k x hx := by
    rw [← hH hx, ← hLΛ, Ring.lie_def]
    rfl
  grade_eq_bot_of_lt := hlt
  grade_eq_bot_of_gt := hgt

variable {L Λ : Module.End K A} {grade : ℤ → Submodule K A} {n : ℕ}

/-- Exchanging the roles of `L` and `Λ` and reversing the grading (`k ↦ 2 n - k`) gives again a
Lefschetz pair. -/
theorem symm (h : IsLefschetzPair L Λ grade n) :
    IsLefschetzPair Λ L (fun k => grade (2 * n - k)) n where
  apply_mem_of_mem k x hx := by
    have := h.apply_mem_of_mem' hx
    rwa [show 2 * (n : ℤ) - (k + 2) = 2 * n - k - 2 by ring]
  apply_mem_of_mem' k x hx := by
    have := h.apply_mem_of_mem hx
    rwa [show 2 * (n : ℤ) - (k - 2) = 2 * n - k + 2 by ring]
  sub_apply_eq k x hx := by
    have := h.sub_apply_eq hx
    rw [← neg_sub, this, ← neg_smul, ← Int.cast_neg]
    congr 2
    ring
  grade_eq_bot_of_lt k hk := h.grade_eq_bot_of_gt (by omega)
  grade_eq_bot_of_gt k hk := h.grade_eq_bot_of_lt (by omega)

/-- For a Lefschetz pair `L`, `Λ` for `grade`, `L ^ r` maps `grade k` into `grade (k + 2 r)`. -/
theorem pow_apply_mem (h : IsLefschetzPair L Λ grade n) {k : ℤ} {x : A} (hx : x ∈ grade k)
    (r : ℕ) : (L ^ r) x ∈ grade (k + 2 * r) := by
  induction r with
  | zero => simpa using hx
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have := h.apply_mem_of_mem ih
    rwa [show k + 2 * ((r + 1 : ℕ) : ℤ) = k + 2 * r + 2 by push_cast; ring]

/-- For a Lefschetz pair `L`, `Λ` for `grade`, `Λ ^ r` maps `grade k` into `grade (k - 2 r)`. -/
theorem pow_apply_mem' (h : IsLefschetzPair L Λ grade n) {k : ℤ} {x : A} (hx : x ∈ grade k)
    (r : ℕ) : (Λ ^ r) x ∈ grade (k - 2 * r) := by
  have := h.symm.pow_apply_mem (k := 2 * n - k) (by simpa using hx) r
  simpa [show 2 * (n : ℤ) - (2 * n - k + 2 * r) = k - 2 * r by ring] using this

/-- For a Lefschetz pair `L`, `Λ` for `grade`, `L ^ r` maps the primitive part of degree `k - 2 r`
into `grade k`. -/
theorem map_pow_lefschetzPrimitive_le (h : IsLefschetzPair L Λ grade n) (k : ℤ) (r : ℕ) :
    (lefschetzPrimitive Λ grade (k - 2 * r)).map (L ^ r) ≤ grade k := by
  rintro _ ⟨p, hp, rfl⟩
  simpa using h.pow_apply_mem hp.1 r

/-! ### Strings of primitive vectors -/

/-- For a Lefschetz pair `L`, `Λ` for `grade` and `x ∈ grade k`,
`Λ (L ^ (j + 1) x) = L ^ (j + 1) (Λ x) + ((j + 1) (n - k - j)) • L ^ j x`. -/
private theorem apply_pow_succ_apply_of_mem (h : IsLefschetzPair L Λ grade n) {k : ℤ} {x : A}
    (hx : x ∈ grade k) (j : ℕ) :
    Λ ((L ^ (j + 1)) x) =
      (L ^ (j + 1)) (Λ x) + ((((j : ℤ) + 1) * (n - k - j) : ℤ) : K) • (L ^ j) x := by
  induction j with
  | zero =>
    have key := h.sub_apply_eq hx
    rw [zero_add, pow_one, pow_zero, one_apply_eq_self]
    calc Λ (L x) = L (Λ x) - ((k - n : ℤ) : K) • x := by rw [← key]; abel
      _ = _ := by
          rw [sub_eq_add_neg, ← neg_smul, ← Int.cast_neg]
          congr 3
          push_cast
          ring
  | succ j ih =>
    have key := h.sub_apply_eq (h.pow_apply_mem hx (j + 1))
    rw [show (L ^ (j + 1 + 1)) x = L ((L ^ (j + 1)) x) by
      rw [pow_succ' L (j + 1), mul_apply_eq_comp]]
    have e1 : L ((L ^ (j + 1)) (Λ x)) = (L ^ (j + 1 + 1)) (Λ x) := by
      rw [pow_succ' L (j + 1), mul_apply_eq_comp]
    have e2 : L ((L ^ j) x) = (L ^ (j + 1)) x := by rw [pow_succ' L j, mul_apply_eq_comp]
    calc Λ (L ((L ^ (j + 1)) x))
        = L (Λ ((L ^ (j + 1)) x)) -
            ((k + 2 * ((j + 1 : ℕ) : ℤ) - n : ℤ) : K) • (L ^ (j + 1)) x := by
          rw [← key]; abel
      _ = (L ^ (j + 1 + 1)) (Λ x) + ((((j : ℤ) + 1) * (n - k - j) : ℤ) : K) • (L ^ (j + 1)) x -
            ((k + 2 * ((j + 1 : ℕ) : ℤ) - n : ℤ) : K) • (L ^ (j + 1)) x := by
          rw [ih, map_add, map_smul, e1, e2]
      _ = _ := by
          rw [add_sub_assoc, ← sub_smul, ← Int.cast_sub]
          congr 3
          push_cast
          ring

/-- For a Lefschetz pair `L`, `Λ` for `grade` and a primitive vector `p` of degree `j`,
`Λ (L ^ (r + 1) p) = ((r + 1) (n - j - r)) • L ^ r p`. -/
theorem apply_pow_succ_apply (h : IsLefschetzPair L Λ grade n) {j : ℤ} {p : A}
    (hp : p ∈ lefschetzPrimitive Λ grade j) (r : ℕ) :
    Λ ((L ^ (r + 1)) p) = ((((r : ℤ) + 1) * (n - j - r) : ℤ) : K) • (L ^ r) p := by
  rw [h.apply_pow_succ_apply_of_mem hp.1 r, show Λ p = 0 from hp.2, map_zero, zero_add]

/-- For a Lefschetz pair `L`, `Λ` for `grade` and a primitive vector `p` of degree `j`,
`Λ ^ s (L ^ (r + s) p)` is `∏_{r ≤ i < r + s} (i + 1) (n - j - i)` times `L ^ r p`. -/
theorem pow_apply_pow_add_apply (h : IsLefschetzPair L Λ grade n) {j : ℤ} {p : A}
    (hp : p ∈ lefschetzPrimitive Λ grade j) (r s : ℕ) :
    (Λ ^ s) ((L ^ (r + s)) p) =
      ((∏ i ∈ Ico r (r + s), (((i : ℤ) + 1) * (n - j - i)) : ℤ) : K) • (L ^ r) p := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, mul_apply_eq_comp, ← add_assoc, h.apply_pow_succ_apply hp, map_smul, ih,
      smul_smul, ← Int.cast_mul, prod_Ico_succ_top (by omega)]
    congr 2
    push_cast
    ring

end IsLefschetzPair

end RingPart

section DivisionRingPart

variable {K A : Type*} [DivisionRing K] [AddCommGroup A] [Module K A]

namespace IsLefschetzPair

variable {L Λ : Module.End K A} {grade : ℤ → Submodule K A} {n : ℕ}
variable [CharZero K]

/-- If a nonzero primitive vector `p` has degree `j`, then `j = n - m` for some `m : ℕ` with
`L ^ (m + 1) p = 0`. -/
private theorem exists_eq_sub (h : IsLefschetzPair L Λ grade n) {j : ℤ} {p : A}
    (hp : p ∈ lefschetzPrimitive Λ grade j) (hp0 : p ≠ 0) :
    ∃ m : ℕ, j = n - m ∧ (L ^ (m + 1)) p = 0 := by
  classical
  have hex : ∃ m : ℕ, (L ^ (m + 1)) p = 0 := by
    refine ⟨(2 * n - j).toNat, ?_⟩
    have := h.pow_apply_mem hp.1 ((2 * n - j).toNat + 1)
    rwa [h.grade_eq_bot_of_gt (by omega), Submodule.mem_bot] at this
  set m := Nat.find hex
  have hm : (L ^ (m + 1)) p = 0 := Nat.find_spec hex
  have hm' : (L ^ m) p ≠ 0 := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rwa [h0, pow_zero]
    · have := Nat.find_min hex (show m - 1 < m by omega)
      rwa [Nat.sub_add_cancel h0] at this
  refine ⟨m, ?_, hm⟩
  have key := h.apply_pow_succ_apply hp m
  rw [hm, map_zero, eq_comm, smul_eq_zero] at key
  rcases key with key | key
  · rw [Int.cast_eq_zero, mul_eq_zero] at key
    omega
  · exact absurd key hm'

/-- For a Lefschetz pair `L`, `Λ` for `grade` over a division ring `K` of characteristic zero,
primitive vectors vanish in degrees `j > n`. -/
theorem eq_zero_of_mem_lefschetzPrimitive_of_lt (h : IsLefschetzPair L Λ grade n) {j : ℤ}
    {p : A} (hp : p ∈ lefschetzPrimitive Λ grade j) (hj : (n : ℤ) < j) : p = 0 := by
  by_contra hp0
  obtain ⟨m, hm, -⟩ := h.exists_eq_sub hp hp0
  omega

/-- For a Lefschetz pair `L`, `Λ` for `grade` over a division ring `K` of characteristic zero, a
primitive vector `p` of degree `j` is killed by `L ^ m` whenever `n < j + m`. -/
theorem pow_apply_eq_zero_of_mem_lefschetzPrimitive (h : IsLefschetzPair L Λ grade n) {j : ℤ}
    {p : A} (hp : p ∈ lefschetzPrimitive Λ grade j) {m : ℕ} (hm : (n : ℤ) < j + m) :
    (L ^ m) p = 0 := by
  by_cases hp0 : p = 0
  · rw [hp0, map_zero]
  obtain ⟨m₀, hj, hm₀⟩ := h.exists_eq_sub hp hp0
  rw [show m = (m - (m₀ + 1)) + (m₀ + 1) by omega, pow_add, mul_apply_eq_comp, hm₀, map_zero]

/-- For a Lefschetz pair `L`, `Λ` for `grade` over a division ring `K` of characteristic zero, if
`p` is primitive of degree `j`, `j + m ≤ n` and `Λ ^ m (L ^ m p) = 0`, then `p = 0`. -/
private theorem eq_zero_of_pow_apply_pow_apply_eq_zero (h : IsLefschetzPair L Λ grade n) {j : ℤ}
    {p : A} (hp : p ∈ lefschetzPrimitive Λ grade j) {m : ℕ} (hm : j + m ≤ n)
    (h0 : (Λ ^ m) ((L ^ m) p) = 0) : p = 0 := by
  have key := h.pow_apply_pow_add_apply hp 0 m
  rw [zero_add, h0, pow_zero, one_apply_eq_self, eq_comm, smul_eq_zero] at key
  refine key.resolve_left (Int.cast_ne_zero.mpr (prod_ne_zero_iff.mpr fun i hi => ?_))
  rw [mem_Ico] at hi
  exact mul_ne_zero (by omega) (by omega)

/-- For a Lefschetz pair `L`, `Λ` for `grade` over a division ring `K` of characteristic zero, on
primitive vectors of degree `j`, `L ^ m` is injective for `j + m ≤ n`: if `p` is primitive of degree
`j` and `j + m ≤ n`, then `L ^ m p = 0` if and only if `p = 0`. -/
theorem pow_apply_eq_zero_iff_of_mem_lefschetzPrimitive
    (h : IsLefschetzPair L Λ grade n) {j : ℤ} {p : A} (hp : p ∈ lefschetzPrimitive Λ grade j)
    {m : ℕ} (hm : j + m ≤ n) : (L ^ m) p = 0 ↔ p = 0 := by
  refine ⟨fun h0 => h.eq_zero_of_pow_apply_pow_apply_eq_zero hp hm (by rw [h0, map_zero]),
    fun h0 => by rw [h0, map_zero]⟩

/-! ### The decomposition -/

/-- The summands of the Lefschetz decomposition span `grade k` in degrees `k ≤ n + 1`. -/
private theorem grade_le_iSup_of_le (h : IsLefschetzPair L Λ grade n) {k : ℤ}
    (hk : k ≤ n + 1) :
    grade k ≤ ⨆ r : ℕ, (lefschetzPrimitive Λ grade (k - 2 * r)).map (L ^ r) := by
  suffices ∀ N : ℕ, ∀ k : ℤ, k < N → k ≤ n + 1 →
      grade k ≤ ⨆ r : ℕ, (lefschetzPrimitive Λ grade (k - 2 * r)).map (L ^ r) from
    this (k.toNat + 1) k (by omega) hk
  intro N
  induction N with
  | zero =>
    intro k hk _
    rw [h.grade_eq_bot_of_lt (by omega)]
    exact bot_le
  | succ N ih =>
    intro k hkN hk v hv
    have hS := ih (k - 2) (by omega) (by omega) (h.apply_mem_of_mem' hv)
    -- Every element of the decomposition in degree `k - 2` is `Λ` of one in degree `k`.
    obtain ⟨w, hw, hΛw⟩ : ∃ w ∈ ⨆ r : ℕ, (lefschetzPrimitive Λ grade (k - 2 * r)).map (L ^ r),
        Λ w = Λ v := by
      refine Submodule.iSup_induction _ (motive := fun y =>
        ∃ w ∈ ⨆ r : ℕ, (lefschetzPrimitive Λ grade (k - 2 * r)).map (L ^ r), Λ w = y) hS
        ?_ ⟨0, Submodule.zero_mem _, map_zero _⟩ ?_
      · rintro r _ ⟨q, hq, rfl⟩
        set c : K := ((((r : ℤ) + 1) * (n - (k - 2 - 2 * r) - r) : ℤ) : K)
        have hc : c ≠ 0 := by
          rw [Int.cast_ne_zero]
          exact mul_ne_zero (by omega) (by omega)
        have hq' : q ∈ lefschetzPrimitive Λ grade (k - 2 * ((r + 1 : ℕ) : ℤ)) := by
          rwa [show k - 2 * ((r + 1 : ℕ) : ℤ) = k - 2 - 2 * r by push_cast; ring]
        refine ⟨c⁻¹ • (L ^ (r + 1)) q, Submodule.mem_iSup_of_mem (r + 1)
          (Submodule.smul_mem _ _ (Submodule.mem_map_of_mem hq')), ?_⟩
        rw [map_smul, h.apply_pow_succ_apply hq r, inv_smul_smul₀ hc]
      · rintro _ _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, rfl⟩
        exact ⟨w₁ + w₂, Submodule.add_mem _ hw₁ hw₂, map_add _ _ _⟩
    have hwk : w ∈ grade k := iSup_le (h.map_pow_lefschetzPrimitive_le k) hw
    have hp : v - w ∈ lefschetzPrimitive Λ grade (k - 2 * ((0 : ℕ) : ℤ)) := by
      refine ⟨by simpa using Submodule.sub_mem _ hv hwk, ?_⟩
      change Λ (v - w) = 0
      rw [map_sub, hΛw, sub_self]
    have h0 := Submodule.mem_iSup_of_mem (p := fun r : ℕ =>
      (lefschetzPrimitive Λ grade (k - 2 * r)).map (L ^ r)) 0 (Submodule.mem_map_of_mem hp)
    rw [pow_zero, one_apply_eq_self] at h0
    simpa using Submodule.add_mem _ h0 hw

/-- The summands of the Lefschetz decomposition span `grade k` in degrees `k ≥ n - 1`. -/
private theorem grade_le_iSup_of_ge (h : IsLefschetzPair L Λ grade n) {k : ℤ}
    (hk : (n : ℤ) - 1 ≤ k) :
    grade k ≤ ⨆ r : ℕ, (lefschetzPrimitive Λ grade (k - 2 * r)).map (L ^ r) := by
  have h' := h.symm.grade_le_iSup_of_le (k := 2 * n - k) (by omega)
  simp only [sub_sub_cancel] at h'
  refine h'.trans (iSup_le fun r => ?_)
  rintro _ ⟨u, ⟨hu, hLu⟩, rfl⟩
  replace hLu : L u = 0 := hLu
  replace hu : u ∈ grade (k + 2 * r) := by
    simpa [show 2 * (n : ℤ) - (2 * n - k - 2 * r) = k + 2 * r by ring] using hu
  by_cases hu0 : u = 0
  · rw [hu0, map_zero]
    exact Submodule.zero_mem _
  obtain ⟨m, hm, hΛm⟩ := h.symm.exists_eq_sub (j := 2 * n - k - 2 * r) (p := u)
    ⟨by simpa [show 2 * (n : ℤ) - (2 * n - k - 2 * r) = k + 2 * r by ring] using hu, hLu⟩ hu0
  rcases lt_or_ge m r with hmr | hmr
  · rw [show r = (r - (m + 1)) + (m + 1) by omega, pow_add, mul_apply_eq_comp, hΛm, map_zero]
    exact Submodule.zero_mem _
  -- The string through `u` ends at the primitive vector `Λ ^ m u`.
  have hp : (Λ ^ m) u ∈ lefschetzPrimitive Λ grade (k - 2 * ((m - r : ℕ) : ℤ)) := by
    refine ⟨?_, ?_⟩
    · have := h.pow_apply_mem' hu m
      rwa [show k + 2 * (r : ℤ) - 2 * m = k - 2 * ((m - r : ℕ) : ℤ) by push_cast [hmr]; ring]
        at this
    · change Λ ((Λ ^ m) u) = 0
      rw [← mul_apply_eq_comp, ← pow_succ', hΛm]
  have key := h.symm.pow_apply_pow_add_apply (j := 2 * n - k - 2 * r) (p := u)
    ⟨by simpa [show 2 * (n : ℤ) - (2 * n - k - 2 * r) = k + 2 * r by ring] using hu, hLu⟩ r (m - r)
  rw [Nat.add_sub_cancel' hmr] at key
  set c : K := ((∏ i ∈ Ico r m, (((i : ℤ) + 1) * (n - (2 * n - k - 2 * r) - i)) : ℤ) : K)
  have hc : c ≠ 0 := by
    rw [Int.cast_ne_zero, prod_ne_zero_iff]
    intro i hi
    rw [mem_Ico] at hi
    exact mul_ne_zero (by omega) (by omega)
  rw [show (Λ ^ r) u = c⁻¹ • (L ^ (m - r)) ((Λ ^ m) u) by rw [key, inv_smul_smul₀ hc]]
  exact Submodule.mem_iSup_of_mem (m - r)
    (Submodule.smul_mem _ _ (Submodule.mem_map_of_mem hp))

/-- **The Lefschetz decomposition.** For a Lefschetz pair `L`, `Λ` for `grade` over a division ring
`K` of characteristic zero and every degree `k`, `grade k` is the sum over `r : ℕ` of the images
under `L ^ r` of the primitive parts of degree `k - 2 r`. Together with
`iSupIndep_map_pow_lefschetzPrimitive`, the sum is direct. -/
theorem iSup_map_pow_lefschetzPrimitive (h : IsLefschetzPair L Λ grade n) (k : ℤ) :
    ⨆ r : ℕ, (lefschetzPrimitive Λ grade (k - 2 * r)).map (L ^ r) = grade k := by
  refine le_antisymm (iSup_le (h.map_pow_lefschetzPrimitive_le k)) ?_
  rcases le_or_gt k (n + 1) with hk | hk
  · exact h.grade_le_iSup_of_le hk
  · exact h.grade_le_iSup_of_ge (by omega)

/-- A vanishing finite sum of elements of the summands of the Lefschetz decomposition in degree
`k` has all its terms zero. -/
private theorem eq_zero_of_sum_eq_zero (h : IsLefschetzPair L Λ grade n) (k : ℤ)
    (s : Finset ℕ) (x : ℕ → A)
    (hx : ∀ r ∈ s, x r ∈ (lefschetzPrimitive Λ grade (k - 2 * r)).map (L ^ r))
    (hs : ∑ r ∈ s, x r = 0) : ∀ r ∈ s, x r = 0 := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have has : a ∉ s := fun ha => lt_irrefl a (hlt a ha)
    rw [sum_insert has] at hs
    obtain ⟨pa, hpa, hxa⟩ := hx a (mem_insert_self a s)
    have hxa0 : x a = 0 := by
      rw [← hxa]
      by_cases hle : k - 2 * a + a ≤ n
      · suffices hpa0 : pa = 0 by rw [hpa0, map_zero]
        -- Apply `Λ ^ a`: the terms of index `r < a` die, and the term of index `a` survives.
        have hΛ := congrArg (Λ ^ a) hs
        rw [map_add, map_sum, map_zero] at hΛ
        have hrest : ∑ r ∈ s, (Λ ^ a) (x r) = 0 := by
          refine sum_eq_zero fun r hr => ?_
          obtain ⟨pr, hpr, hxr⟩ := hx r (mem_insert_of_mem hr)
          have hra := hlt r hr
          rw [← hxr, show a = (a - r - 1 + 1) + r by omega, pow_add, mul_apply_eq_comp]
          have := h.pow_apply_pow_add_apply hpr 0 r
          rw [zero_add, pow_zero, one_apply_eq_self] at this
          rw [this, map_smul, pow_succ, mul_apply_eq_comp, show Λ pr = 0 from hpr.2, map_zero,
            smul_zero]
        rw [hrest, add_zero, ← hxa] at hΛ
        exact h.eq_zero_of_pow_apply_pow_apply_eq_zero hpa hle hΛ
      · exact h.pow_apply_eq_zero_of_mem_lefschetzPrimitive hpa (by omega)
    rw [hxa0, zero_add] at hs
    intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · exact hxa0
    · exact ih (fun r hr => hx r (mem_insert_of_mem hr)) hs r hr

/-- **The Lefschetz decomposition is direct.** For a Lefschetz pair `L`, `Λ` for `grade` over a
division ring `K` of characteristic zero and every degree `k`, the submodules `L ^ r (P (k - 2 r))`,
`r : ℕ`, of `grade k` are independent, where `P j` is the primitive part of degree `j`. -/
theorem iSupIndep_map_pow_lefschetzPrimitive (h : IsLefschetzPair L Λ grade n)
    (k : ℤ) : iSupIndep fun r : ℕ => (lefschetzPrimitive Λ grade (k - 2 * r)).map (L ^ r) := by
  classical
  refine iSupIndep_of_dfinsupp_lsum_injective _ ?_
  rw [injective_iff_map_eq_zero]
  intro v hv
  simp only [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, LinearMap.toAddMonoidHom_coe,
    Submodule.coe_subtype, DFinsupp.sum] at hv
  have := h.eq_zero_of_sum_eq_zero k v.support (fun r => (v r : A)) (fun r _ => (v r).2) hv
  ext r
  by_cases hr : r ∈ v.support
  · simpa using this r hr
  · simpa using DFinsupp.notMem_support_iff.mp hr

/-! ### Hard Lefschetz -/

/-- **Hard Lefschetz.** For a Lefschetz pair `L`, `Λ` for `grade` over a division ring `K` of
characteristic zero, and `k : ℤ`, `m : ℕ` with `k + m = n`, the map `L ^ m` is a bijection from
`grade k` onto `grade (k + 2 m)`. -/
theorem bijOn_pow (h : IsLefschetzPair L Λ grade n) {k : ℤ} {m : ℕ}
    (hkm : k + m = n) : Set.BijOn (L ^ m) (grade k) (grade (k + 2 * m)) := by
  classical
  refine ⟨fun x hx => h.pow_apply_mem hx m, ?_, ?_⟩
  · -- Injectivity: write the kernel element in the decomposition and use independence.
    suffices hz : ∀ z ∈ grade k, (L ^ m) z = 0 → z = 0 by
      intro x hx y hy hxy
      exact sub_eq_zero.mp (hz _ (Submodule.sub_mem _ hx hy) (by rw [map_sub, hxy, sub_self]))
    intro z hz hLz
    rw [← h.iSup_map_pow_lefschetzPrimitive k, Submodule.mem_iSup_iff_exists_finsupp] at hz
    obtain ⟨f, hf, rfl⟩ := hz
    rw [Finsupp.sum, map_sum] at hLz
    have hsum : ∑ i ∈ f.support.map (addRightEmbedding m), (L ^ m) (f (i - m)) = 0 := by
      rw [sum_map]
      simpa using hLz
    have hmem : ∀ i ∈ f.support.map (addRightEmbedding m), (L ^ m) (f (i - m)) ∈
        (lefschetzPrimitive Λ grade (k + 2 * m - 2 * i)).map (L ^ i) := by
      intro i hi
      obtain ⟨r, -, rfl⟩ := mem_map.mp hi
      obtain ⟨p, hp, hpr⟩ := hf r
      simp only [addRightEmbedding_apply, Nat.add_sub_cancel, ← hpr]
      rw [← mul_apply_eq_comp, ← pow_add, add_comm m r]
      refine Submodule.mem_map_of_mem ?_
      rwa [show k + 2 * (m : ℤ) - 2 * ((r + m : ℕ) : ℤ) = k - 2 * r by push_cast; ring]
    have h0 := h.eq_zero_of_sum_eq_zero (k + 2 * m) _ _ hmem hsum
    refine sum_eq_zero fun r hr => ?_
    have := h0 (r + m) (mem_map_of_mem _ hr)
    simp only [Nat.add_sub_cancel] at this
    obtain ⟨p, hp, hpr⟩ := hf r
    rw [← hpr, ← mul_apply_eq_comp, ← pow_add,
      h.pow_apply_eq_zero_iff_of_mem_lefschetzPrimitive hp (by push_cast; omega)] at this
    rw [← hpr, this, map_zero]
  · -- Surjectivity: every summand of the decomposition in degree `k + 2 m` lies in the image.
    intro y hy
    rw [← h.iSup_map_pow_lefschetzPrimitive (k + 2 * m)] at hy
    change y ∈ (grade k).map (L ^ m)
    refine Submodule.iSup_induction _ (motive := fun y => y ∈ (grade k).map (L ^ m)) hy ?_
      (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
    rintro r _ ⟨p, hp, rfl⟩
    rcases lt_or_ge r m with hrm | hrm
    · rw [h.pow_apply_eq_zero_of_mem_lefschetzPrimitive hp (by omega)]
      exact Submodule.zero_mem _
    · refine ⟨(L ^ (r - m)) p, ?_, ?_⟩
      · have := h.pow_apply_mem hp.1 (r - m)
        rwa [show k + 2 * (m : ℤ) - 2 * r + 2 * ((r - m : ℕ) : ℤ) = k by push_cast [hrm]; ring]
          at this
      · rw [← mul_apply_eq_comp, ← pow_add, Nat.add_sub_cancel' hrm]

/-- **Primitive vectors are those killed by `L ^ m`, `m = max(0, n - k + 1)`.** For a Lefschetz pair
`L`, `Λ` of length `2 n` for `grade` over a division ring `K` of characteristic zero and
`x ∈ grade k` (`k : ℤ`), `x` is primitive (`Λ x = 0`) if and only if `L ^ m x = 0`, where
`m = (n - k + 1).toNat = max(0, n - k + 1)`, the subtraction taken in `ℤ`. For `k ≤ n` this is
`L ^ (n - k + 1) x = 0`; for `k > n` the exponent is `0`, so `L ^ m` is the identity and both
sides say `x = 0`. -/
theorem mem_lefschetzPrimitive_iff_pow_apply_eq_zero (h : IsLefschetzPair L Λ grade n)
    {k : ℤ} {x : A} (hx : x ∈ grade k) :
    x ∈ lefschetzPrimitive Λ grade k ↔ (L ^ (n - k + 1).toNat) x = 0 := by
  rcases lt_or_ge (n : ℤ) k with hk | hk
  · rw [show (n - k + 1).toNat = 0 by omega, pow_zero, one_apply_eq_self]
    exact ⟨fun hp => h.eq_zero_of_mem_lefschetzPrimitive_of_lt hp hk,
      fun h0 => h0 ▸ Submodule.zero_mem _⟩
  refine ⟨fun hp => h.pow_apply_eq_zero_of_mem_lefschetzPrimitive hp (by omega),
    fun h0 => ⟨hx, ?_⟩⟩
  -- With `m = n - k`, `Λ` commutes with `L ^ (m + 1)` on `grade k`, so `L ^ (m + 2)` kills
  -- `Λ x ∈ grade (k - 2)`; by hard Lefschetz it is injective there.
  set m := (n - k).toNat with hm
  rw [show (n - k + 1).toNat = m + 1 by omega] at h0
  have hcomm := h.apply_pow_succ_apply_of_mem hx m
  rw [h0, map_zero, show ((n : ℤ) - k - m) = 0 by omega, mul_zero, Int.cast_zero, zero_smul,
    add_zero] at hcomm
  have hb := h.bijOn_pow (k := k - 2) (m := m + 2) (by omega)
  refine hb.injOn (h.apply_mem_of_mem' hx) (Submodule.zero_mem _) ?_
  rw [map_zero, show m + 2 = (m + 1) + 1 by ring, pow_succ', mul_apply_eq_comp, ← hcomm,
    map_zero]

/-- For a Lefschetz pair `L`, `Λ` for `grade` over a division ring `K` of characteristic zero and
every degree `k : ℤ`, the submodules `grade k` and `grade (2 n - k)` have the same `finrank`. The
case `k ≤ n`, where hard Lefschetz gives the isomorphism `L ^ (n - k)`, is the special case; the
case `k > n` follows from it by applying it to `2 n - k`. -/
theorem finrank_grade_eq (h : IsLefschetzPair L Λ grade n) {k : ℤ} :
    Module.finrank K (grade k) = Module.finrank K (grade (2 * n - k)) := by
  have key : ∀ k : ℤ, k ≤ n →
      Module.finrank K (grade k) = Module.finrank K (grade (2 * n - k)) := by
    intro k hk
    have hb := h.bijOn_pow (k := k) (m := (n - k).toNat) (by omega)
    rw [show k + 2 * ((n - k).toNat : ℤ) = 2 * n - k by omega] at hb
    let f : grade k →ₗ[K] grade (2 * n - k) := (L ^ (n - k).toNat).restrict hb.mapsTo
    have hf : Function.Bijective f := by
      refine ⟨fun x y hxy => Subtype.ext (hb.injOn x.2 y.2 (congrArg Subtype.val hxy)), ?_⟩
      rintro ⟨y, hy⟩
      obtain ⟨x, hx, rfl⟩ := hb.surjOn hy
      exact ⟨⟨x, hx⟩, rfl⟩
    exact (LinearEquiv.ofBijective f hf).finrank_eq
  rcases le_or_gt k n with hk | hk
  · exact key k hk
  · have := key (2 * n - k) (by omega)
    rw [sub_sub_cancel] at this
    exact this.symm

end IsLefschetzPair

end DivisionRingPart

end Module.End
