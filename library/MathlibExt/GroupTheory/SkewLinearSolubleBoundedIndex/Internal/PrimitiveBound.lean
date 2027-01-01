/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Central.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.LinearPGroups
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.PrimitiveAction
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.PrimitiveExponent

/-!
# The index of a division algebra with a primitive group

Let `k` and `J` be numbers. There is a number `c` such that `p ^ j ≤ c` in the following situation
(`primitive_index_bound`). Let `E` be a finite-dimensional central division algebra over a field `Z`
of characteristic zero with `[E : Z] = i ^ 2`, and `G` a finite group of invertible `n × n` matrices
over `E` that spans `M_n(E)` over `Z`, `1 ≤ n ≤ k`. Let `A` be a normal subgroup of `G` that
contains its centralizer and spans a field over `Z`, with `G ⧸ A` a `p`-group for a prime `p`. Let
`p ^ j ∣ i`, and let the orders `p ^ b` of elements of `Z` with `b ≤ j` be at most `J`.

The group acts on the field with kernel `A` (`exists_primitive_action`). If `J < p ^ j`, the
automorphisms have order at most `8 * k * J` by `primitive_exponent_bound`, so the image of `G` has
bounded order by `exists_bound_quotient_exponent`, and `i` is at most this order by
`finrank_le_primitive_action`.
-/

noncomputable section
namespace MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal

open Module

-- A bound on the orders of the automorphisms gives a bound on the index.
private theorem primitive_index_bound_of_order (k B : ℕ) :
    ∃ c : ℕ, ∀ {Z E G L : Type} [Field Z] [CharZero Z] [DivisionRing E]
      [Algebra Z E] [Module.Finite Z E] [Group G] [Finite G] [Field L] [Algebra Z L]
      {n i : ℕ} [NeZero n], ∀ ρ : G →* (Matrix (Fin n) (Fin n) E)ˣ, Function.Injective ρ →
      (∀ W : Submodule Z (Matrix (Fin n) (Fin n) E), (∀ g, (ρ g).val ∈ W) → ∀ x, x ∈ W) →
      ∀ (ι : L →ₐ[Z] Matrix (Fin n) (Fin n) E) (φ : G →* Gal(L/Z)),
      (∀ a ∈ φ.ker, (ρ a).val ∈ ι.range) →
      (∀ x : L, (∀ g, φ g x = x) → ∃ a : Z, algebraMap Z L a = x) →
      finrank Z E = i ^ 2 → n ≤ k → (∀ g : G, orderOf (φ g) ≤ B) → i ≤ c := by
  classical
  choose b hb using fun n => exists_bound_quotient_exponent n B.factorial (Nat.factorial_pos _)
  refine ⟨(Finset.range (k + 1)).sup b, ?_⟩
  intro Z E G L _ _ _ _ _ _ _ _ _ n i _ ρ hρ hs ι φ hk hf hi hn hB
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap Z E).injective
  have ht : ∀ w : φ.range, w ^ B.factorial = 1 := by
    intro w
    obtain ⟨g, rfl⟩ := φ.rangeRestrict_surjective w
    apply Subtype.ext
    change (φ g) ^ B.factorial = 1
    have ho : 0 < orderOf (φ g) := (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨orderOf g, orderOf_pos g, by rw [← map_pow, pow_orderOf_eq_one, map_one]⟩).orderOf_pos
    exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_factorial ho (hB g))
  have hcard := hb n E G ρ hρ φ.range φ.rangeRestrict φ.rangeRestrict_surjective ht
  have hle := finrank_le_primitive_action ρ hs ι φ hk hf
  rw [finrank_matrix, Fintype.card_fin, hi] at hle
  have h' : i ^ 2 ≤ Nat.card φ.range ^ 2 :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (NeZero.pos n) (NeZero.pos n))).trans hle
  exact ((Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h').trans
    (hcard.trans (Finset.le_sup (f := b) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))))

-- Prime powers that divide the index are bounded in terms of `k` and `J`, if roots of unity of that
-- `p`-power order in the centre have order at most `J`.
public theorem primitive_index_bound (k J : ℕ) :
    ∃ c : ℕ, ∀ {Z E G L : Type} [Field Z] [CharZero Z] [DivisionRing E]
      [Algebra Z E] [Algebra.IsCentral Z E] [Module.Finite Z E] [Group G] [Finite G]
      [Field L] [Algebra Z L] {n i p : ℕ} [NeZero n], p.Prime →
      ∀ ρ : G →* (Matrix (Fin n) (Fin n) E)ˣ, Function.Injective ρ →
      (∀ W : Submodule Z (Matrix (Fin n) (Fin n) E), (∀ g, (ρ g).val ∈ W) → ∀ x, x ∈ W) →
      ∀ (A : Subgroup G) [A.Normal], Subgroup.centralizer (A : Set G) ≤ A →
      IsPGroup p (G ⧸ A) → ∀ ι : L →ₐ[Z] Matrix (Fin n) (Fin n) E,
      (∀ a ∈ A, (ρ a).val ∈ ι.range) →
      (∀ W : Submodule Z (Matrix (Fin n) (Fin n) E), (∀ a ∈ A, (ρ a).val ∈ W) →
        ∀ x : L, ι x ∈ W) → finrank Z E = i ^ 2 → n ≤ k →
      ∀ j, p ^ j ∣ i → (∀ b ≤ j, (∃ ζ : Z, orderOf ζ = p ^ b) → p ^ b ≤ J) → p ^ j ≤ c := by
  obtain ⟨c, hc⟩ := primitive_index_bound_of_order k (8 * k * J)
  refine ⟨max J c, ?_⟩
  intro Z E G L _ _ _ _ _ _ _ _ _ _ n i p _ hp ρ hρ hs A _ hcent hQ ι ha hgen hi hn j hj hJ
  rcases le_or_gt (p ^ j) J with h | h
  · exact h.trans (le_max_left _ _)
  obtain ⟨φ, hu, hker, ht, hf⟩ := exists_primitive_action ρ hρ hs A hcent ι ha hgen
  have hk : ∀ a ∈ φ.ker, (ρ a).val ∈ ι.range := by rw [hker]; exact ha
  have hP : IsPGroup p φ.range := by
    subst A
    exact hQ.of_equiv (QuotientGroup.quotientKerEquivRange φ)
  have hb := primitive_exponent_bound hp ρ ι.toRingHom φ hP hk hu ht hf hJ h
  have hi' : 0 < i := Nat.pos_of_ne_zero (by
    intro he
    have hpos := Module.finrank_pos (R := Z) (M := E)
    rw [hi, he] at hpos
    simp at hpos)
  refine (Nat.le_of_dvd hi' hj).trans ((hc ρ hρ hs ι φ hk hf hi hn ?_).trans (le_max_right _ _))
  exact fun g => (hb g).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn))

end MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal
