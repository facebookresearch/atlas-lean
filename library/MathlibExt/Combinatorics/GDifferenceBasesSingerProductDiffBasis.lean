/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
public import MathlibExt.Combinatorics.Additive.BoseChowlaSubgroup
public import MathlibExt.Combinatorics.Additive.FiniteFieldDifferenceBases
public import MathlibExt.Combinatorics.Additive.GDifferenceBasisScaling
public import MathlibExt.Combinatorics.Additive.ZModDifferenceBasis
public import MathlibExt.Combinatorics.GDifferenceBases
public import MathlibExt.Combinatorics.GDifferenceBasesGroupDiffBasisNumberLeHundredSqrt
public import MathlibExt.Combinatorics.GDifferenceBasesTendstoGroupDiffBasisNumberEvenOdd
public import MathlibExt.Combinatorics.GDifferenceBasesExistsBoundedDiffSetCardDivSqrtTendsto
public import MathlibExt.Combinatorics.GDifferenceBasesTendstoGroupDiffBasisNumberGaloisFieldProd

/-!
# Singer product construction of difference bases

This module proves `MetaMathlibExt.singer_product_diffBasis`: if $a_0, \dots, a_q$ form a
Singer difference set modulo $m = q^2 + q + 1$ and every $x \in \{1, \dots, v\}$ is a difference
of at least $g$ ordered pairs from $B$, then every $s \in \{1, \dots, mv\}$ is a difference of at
least $g$ ordered pairs from $F = \{a_i + mb\}$.

Writing $s = mk + r$ with $0 \le r < m$, either $r = 0$ and $s = (a_0 - a_0) + mk$, or the
Singer property gives $i \ne j$ with $a_i - a_j \equiv r \pmod m$, so that
$s = (a_i - a_j) + m(k + t)$ with $t \in \{0, 1\}$ and $0 \le k + t \le v$. Each pair
$(b, b')$ with $b - b' = x$ then yields the pair $(a_i + mb, a_j + mb')$, injectively; the case
$x = 0$ uses that $B$ has at least as many elements as there are pairs with difference $1$.
-/

namespace MetaMathlibExt

open Filter Topology

@[expose] public section

section Helpers

/-- A difference representation `s = a i - a j + m * x` transfers representations of `x` by
`B` to representations of `s` by the product set. -/
private lemma subRepCount_le_of_eq {n : ℕ} (a : Fin n → ℤ) (B : Finset ℤ) (m : ℤ) (hm : 0 < m)
    (i j : Fin n) (x s : ℤ) (g : ℕ) (hs : s = a i - a j + m * x)
    (hx : g ≤ subRepCount B x) :
    g ≤ subRepCount ((Finset.univ ×ˢ B).image fun ib : Fin n × ℤ => a ib.1 + m * ib.2) s := by
  unfold subRepCount at hx ⊢
  refine hx.trans (Finset.card_le_card_of_injOn (fun p => (a i + m * p.1, a j + m * p.2))
    ?_ ?_)
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at hp
    obtain ⟨⟨hp1, hp2⟩, hp⟩ := hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, Finset.mem_image,
      Finset.mem_univ, true_and, Prod.exists]
    refine ⟨⟨⟨i, p.1, hp1, rfl⟩, ⟨j, p.2, hp2, rfl⟩⟩, ?_⟩
    linear_combination (-1 : ℤ) * hs + m * hp
  · intro p _ p' _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    exact Prod.ext (mul_left_cancel₀ hm.ne' (by linarith))
      (mul_left_cancel₀ hm.ne' (by linarith))

/-- The number of pairs with difference `0` (namely `B.card`) is at least the number of pairs
with difference `1`. -/
private lemma subRepCount_one_le_zero (B : Finset ℤ) :
    subRepCount B 1 ≤ subRepCount B 0 := by
  unfold subRepCount
  refine Finset.card_le_card_of_injOn (fun p => (p.1, p.1)) ?_ ?_
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.1⟩, sub_self _⟩
  · intro p hp p' hp' h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at hp hp'
    simp only [Prod.mk.injEq, and_self] at h
    exact Prod.ext h (by linarith [hp.2, hp'.2])

/-- The general form of the Singer product construction, with an arbitrary modulus `m`. -/
private lemma singer_product_aux {n : ℕ} (g : ℕ) (m v : ℤ) (hm : 0 < m) (a : Fin n → ℤ)
    (ha : ∀ i, a i ∈ Finset.Icc 1 m) (i₀ : Fin n)
    (hsinger : ∀ r ∈ Finset.Icc 1 (m - 1), ∃ ij : Fin n × Fin n,
      a ij.1 - a ij.2 ≡ r [ZMOD m])
    (B : Finset ℤ) (hB : ∀ x ∈ Finset.Icc 1 v, g ≤ subRepCount B x) :
    ∀ s ∈ Finset.Icc 1 (m * v),
      g ≤ subRepCount ((Finset.univ ×ˢ B).image fun ib : Fin n × ℤ => a ib.1 + m * ib.2) s := by
  intro s hs
  obtain ⟨hs1, hs2⟩ := Finset.mem_Icc.mp hs
  have hv : 1 ≤ v := by
    by_contra h
    nlinarith [not_le.mp h]
  have hBx : ∀ x : ℤ, 0 ≤ x → x ≤ v → g ≤ subRepCount B x := by
    intro x h0 h1
    rcases h0.eq_or_lt with h | h
    · subst h
      exact (hB 1 (Finset.mem_Icc.mpr ⟨le_rfl, hv⟩)).trans (subRepCount_one_le_zero B)
    · exact hB x (Finset.mem_Icc.mpr ⟨h, h1⟩)
  have hdec := Int.emod_add_mul_ediv s m
  have hr0 : 0 ≤ s % m := Int.emod_nonneg s hm.ne'
  have hrm : s % m < m := Int.emod_lt_of_pos s hm
  have hk0 : -1 < s / m := lt_of_mul_lt_mul_left (by linarith : m * (-1) < m * (s / m)) hm.le
  by_cases hr : s % m = 0
  · have hkv : s / m ≤ v := le_of_mul_le_mul_left (by linarith : m * (s / m) ≤ m * v) hm
    refine subRepCount_le_of_eq a B m hm i₀ i₀ (s / m) s g (by linarith) (hBx _ (by omega) hkv)
  · have hr1 : 1 ≤ s % m := by omega
    have hkv : s / m < v := lt_of_mul_lt_mul_left (by linarith : m * (s / m) < m * v) hm.le
    obtain ⟨⟨i, j⟩, hmod⟩ := hsinger (s % m) (Finset.mem_Icc.mpr ⟨hr1, by linarith⟩)
    obtain ⟨t, ht⟩ := hmod.dvd
    have hai := Finset.mem_Icc.mp (ha i)
    have haj := Finset.mem_Icc.mp (ha j)
    have ht0 : -1 < t :=
      lt_of_mul_lt_mul_left (by linarith : m * (-1) < m * t) hm.le
    have ht2 : t < 2 :=
      lt_of_mul_lt_mul_left (by linarith : m * t < m * 2) hm.le
    exact subRepCount_le_of_eq a B m hm i j (s / m + t) s g (by linear_combination ht - hdec)
      (hBx _ (by omega) (by omega))

end Helpers

/-- **Singer product construction of difference bases.** Let $g, q, v \in \mathbb{N}$ and
$m = q^2 + q + 1$. Let $a_0, \dots, a_q$ be integers in $\{1, \dots, m\}$ such that every
$r \in \{1, \dots, m - 1\}$ is congruent modulo $m$ to $a_i - a_j$ for exactly one ordered pair
$(i, j)$ with $i \ne j$ (a Singer difference set modulo $m$). Let $B$ be a finite set of
integers such that every $x \in \{1, \dots, v\}$ equals $b - b'$ for at least $g$ ordered pairs
$(b, b') \in B \times B$. Then, with $F = \{a_i + mb : 0 \le i \le q,\ b \in B\}$, every
$s \in \{1, \dots, mv\}$ equals $f - f'$ for at least $g$ ordered pairs $(f, f') \in F \times F$.

All $q + 1$ Singer elements are used; the paper prints $1 \le i \le q$, for which the statement
fails.

Source: Eric Schmutz and Michael Tait, *Cardinalities of g-Difference Sets*, INTEGERS 25
(2025), Article A77, Lemma 4 (`integers-2025-A77-lem-4`). -/
public theorem singer_product_diffBasis (g q v : ℕ) (a : Fin (q + 1) → ℤ)
    (ha : ∀ i, a i ∈ Finset.Icc (1 : ℤ) (q ^ 2 + q + 1))
    (hsinger : ∀ r ∈ Finset.Icc (1 : ℤ) (q ^ 2 + q),
      ∃! ij : Fin (q + 1) × Fin (q + 1),
        ij.1 ≠ ij.2 ∧ a ij.1 - a ij.2 ≡ r [ZMOD (q ^ 2 + q + 1 : ℤ)])
    (B : Finset ℤ) (hB : ∀ x ∈ Finset.Icc (1 : ℤ) v, g ≤ subRepCount B x) :
    ∀ s ∈ Finset.Icc (1 : ℤ) ((q ^ 2 + q + 1) * v),
      g ≤ subRepCount
        ((Finset.univ ×ˢ B).image fun ib : Fin (q + 1) × ℤ => a ib.1 + (q ^ 2 + q + 1) * ib.2) s
    := by
  refine singer_product_aux g _ v (by positivity) a ha 0 (fun r hr => ?_) B hB
  have hr' : r ∈ Finset.Icc (1 : ℤ) (q ^ 2 + q) := by
    rw [Finset.mem_Icc] at hr ⊢
    exact ⟨hr.1, by linarith [hr.2]⟩
  obtain ⟨ij, ⟨-, h⟩, -⟩ := hsinger r hr'
  exact ⟨ij, h⟩

end

end MetaMathlibExt
