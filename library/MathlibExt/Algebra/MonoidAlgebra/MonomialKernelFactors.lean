/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import MathlibExt.RingTheory.Derivation.IteratedLeibniz

/-! # Monomial factors in the kernel of a locally nilpotent derivation -/

open Algebra

namespace AddMonoidAlgebra

private theorem factors_of_derivation_mul_eq_zero
    {k A : Type*} [Field k] [CharZero k] [CommRing A] [IsDomain A] [Algebra k A]
    (D : Derivation k A A) (hnil : ∀ a : A, ∃ n : ℕ, 0 < n ∧ D^[n] a = 0)
    {f g : A} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : D (f * g) = 0) :
    D f = 0 ∧ D g = 0 := by
  have last (a : A) (ha : a ≠ 0) : ∃ i : ℕ, D^[i] a ≠ 0 ∧ ∀ p > i, D^[p] a = 0 := by
    obtain ⟨n, -, hn⟩ := hnil a
    induction n with
    | zero => exact (ha hn).elim
    | succ n ih =>
      by_cases h : D^[n] a = 0
      · exact ih h
      refine ⟨n, h, fun p hp ↦ ?_⟩
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show n.succ ≤ p from hp)
      rw [add_comm, Function.iterate_add_apply, hn, Function.iterate_fixed (map_zero D)]
  obtain ⟨i, hi, hi'⟩ := last f hf
  obtain ⟨j, hj, hj'⟩ := last g hg
  -- Only the pair of last nonzero iterates survives in the Leibniz sum.
  have htop : D^[i + j] (f * g) ≠ 0 := by
    rw [D.iterate_mul, Finset.sum_eq_single_of_mem (i, j) (Finset.mem_antidiagonal.mpr rfl)]
    · rw [← Nat.cast_smul_eq_nsmul k]
      exact smul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right i j)).ne')
        (mul_ne_zero hi hj)
    · rintro ⟨p, q⟩ hpq hne
      have heq : p + q = i + j := Finset.mem_antidiagonal.mp hpq
      simp only [ne_eq, Prod.mk.injEq] at hne
      rcases show i < p ∨ j < q by omega with hp | hq
      · simp [hi' p hp]
      · simp [hj' q hq]
  have hij : i + j = 0 := by
    by_contra hne
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hne
    apply htop
    rw [hr, Function.iterate_succ_apply, hfg, Function.iterate_fixed (map_zero D)]
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hij
  exact ⟨hi' 1 Nat.zero_lt_one, hj' 1 Nat.zero_lt_one⟩

/-- Let $S$ be a finitely generated additive submonoid of a finite-rank free abelian group
and $k$ an algebraically closed field of characteristic zero. Grade $k[S]$ by the group
completion $S-S$, with the monomial $\chi^a$ of degree $a$ and zero components outside $S$.
Suppose a $k$-linear derivation $D$ shifts degrees by a fixed element of $S-S$ and kills
each element of $k[S]$ after some positive number of iterations. For $0 \ne f \in k[S]$ and
$m \in S$, if $D(f\chi^m)=0$, then $D(f)=0$ and $D(\chi^m)=0$.

Finite generation, finite rank, algebraic closedness and homogeneity specify the toric setting.
They are not needed for the factor argument, which uses the iterated Leibniz rule in the
characteristic-zero domain $k[S]$.

Source: [R. Díaz and A. Liendo, *On the automorphism group of non-necessarily normal affine
toric varieties* (arXiv:2208.11755v2, Remark 2.10, p. 8, and Lemma 3.8,
p. 12)][diazliendo2024automorphism] (not read; unverified). -/
public theorem derivation_mul_single_eq_zero_imp
    {k : Type*} [Field k] [_hclosed : IsAlgClosed k] [CharZero k]
    {G : Type*} [AddCommGroup G] [Module.Free ℤ G] [_hfin : Module.Finite ℤ G]
    (S : AddSubmonoid G) (_hS : S.FG)
    (D : Derivation k (AddMonoidAlgebra k S) (AddMonoidAlgebra k S))
    (_hdeg : ∃ e : GrothendieckAddGroup S, ∀ (a b : S) (c : k),
      GrothendieckAddGroup.of b ≠ GrothendieckAddGroup.of a + e → (D (single a c)).coeff b = 0)
    (hnil : ∀ g : AddMonoidAlgebra k S, ∃ n : ℕ, 0 < n ∧ D^[n] g = 0)
    (f : AddMonoidAlgebra k S) (hf : f ≠ 0) (m : S) :
    D (f * single m 1) = 0 → D f = 0 ∧ D (single m 1) = 0 := by
  have : UniqueSums G :=
    UniqueSums.of_injective_addHom _ (Module.Free.chooseBasis ℤ G).repr.injective inferInstance
  have : UniqueSums S :=
    UniqueSums.of_injective_addHom S.subtype.toAddHom S.subtype_injective inferInstance
  exact factors_of_derivation_mul_eq_zero D hnil hf (single_ne_zero.mpr one_ne_zero)

end AddMonoidAlgebra
