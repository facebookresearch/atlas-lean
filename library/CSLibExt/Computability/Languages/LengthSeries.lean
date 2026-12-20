/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.Slender
public import Mathlib.Computability.RegularExpressions
public import Mathlib.InformationTheory.Coding.UniquelyDecodable
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Ring

/-!
# Length series of languages

A disjoint union counts alternatives, and an unambiguous product counts pairs by total
length. Splitting off the first factor of a nonempty word reduces the Kleene star rule
to these two rules. For regular expressions we keep a polynomial denominator with constant
term one throughout the induction.

## References

* [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§V.3.1, (11)–(12), p. 301;
  Appendix A.7, pp. 733–735) (not read; unverified)][flajolet2009analytic].
-/

@[expose] public section

namespace Cslib.Language

open scoped Computability
open InformationTheory PowerSeries

variable {α : Type*} {L M : Language α}

/-- Concatenation is unambiguous if the resulting word determines the pair of factors. -/
def UnambiguousProduct (L M : Language α) : Prop :=
  Set.InjOn (fun p : List α × List α => p.1 ++ p.2) (Set.prod L M)

/-- Unambiguity of a regular expression, recursively: alternatives are disjoint, products
have unique splits, and stars have unique ordered factorizations, including the empty one.
The subexpressions must also be unambiguous, except in a product with an empty language
as a factor, where no word has a parse. -/
def IsUnambiguousRegex : RegularExpression α → Prop
  | .zero | .epsilon | .char _ => True
  | .plus p q => IsUnambiguousRegex p ∧ IsUnambiguousRegex q ∧ Disjoint p.matches' q.matches'
  | .comp p q => p.matches' = 0 ∨ q.matches' = 0 ∨
      (IsUnambiguousRegex p ∧ IsUnambiguousRegex q ∧ UnambiguousProduct p.matches' q.matches')
  | .star p => IsUnambiguousRegex p ∧ IsUniquelyDecodable p.matches'

variable [Finite α]

/-- For a finite alphabet, a language contains only finitely many words of any fixed length. -/
theorem finite_lengthFiber (L : Language α) (n : ℕ) : (lengthFiber L n).Finite :=
  (List.finite_length_eq α n).subset fun _ hw => hw.2

/-- The ordinary generating series of the numbers of words of each length in `L`.
Finiteness of the alphabet lets us lift `countAtLength` from the extended naturals. -/
noncomputable def lengthSeries (L : Language α) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((countAtLength L n).lift (finite_lengthFiber L n).encard_lt_top : ℚ)

/-- The coefficient of degree `n` counts the distinct words of length `n`. -/
theorem coeff_lengthSeries (L : Language α) (n : ℕ) :
    coeff n (lengthSeries L) = (lengthFiber L n).ncard := by
  rw [lengthSeries, coeff_mk, Nat.cast_inj, ← Nat.cast_inj (R := ENat)]
  exact (ENat.natCast_lift _ _).trans (finite_lengthFiber L n).cast_ncard_eq.symm

/-- The empty language has zero length series. -/
@[simp] theorem lengthSeries_zero : lengthSeries (0 : Language α) = 0 := by
  ext n
  simp [coeff_lengthSeries, lengthFiber]

/-- A singleton language contributes one monomial, of degree the length of its word. -/
theorem lengthSeries_singleton (w : List α) : lengthSeries ({w} : Language α) = X ^ w.length := by
  ext n
  rw [coeff_lengthSeries, coeff_X_pow]
  have he : lengthFiber ({w} : Language α) n = if n = w.length then {w} else ∅ := by
    ext v
    change (v = w ∧ v.length = n) ↔ _
    split <;> grind
  rw [he]
  split <;> simp

/-- The language containing only the empty word has constant length series one. -/
@[simp] theorem lengthSeries_one : lengthSeries (1 : Language α) = 1 := by
  change lengthSeries ({[]} : Language α) = 1
  rw [lengthSeries_singleton, List.length_nil, pow_zero]

/-- The length series of a disjoint union over a finite alphabet is the sum of the series.

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§V.3.1, (11)–(12), p. 301)
(not read; unverified)][flajolet2009analytic]. -/
theorem lengthSeries_add (h : Disjoint L M) :
    lengthSeries (L + M) = lengthSeries L + lengthSeries M := by
  ext n
  have he : lengthFiber (L + M) n = lengthFiber L n ∪ lengthFiber M n := by
    ext w
    exact or_and_right
  have hd : Disjoint (lengthFiber L n) (lengthFiber M n) :=
    Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp h hx.1 hy.1
  rw [map_add, coeff_lengthSeries, coeff_lengthSeries, coeff_lengthSeries, he,
    Set.ncard_union_eq hd (finite_lengthFiber _ _) (finite_lengthFiber _ _), Nat.cast_add]

/-- If every concatenation of a word of `L` with one of `M` has a unique such split, then
over a finite alphabet the length series of the product is the product of the length series.

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§V.3.1, (11)–(12), p. 301)
(not read; unverified)][flajolet2009analytic]. -/
theorem lengthSeries_mul (h : UnambiguousProduct L M) :
    lengthSeries (L * M) = lengthSeries L * lengthSeries M := by
  ext n
  -- Group the pairs before concatenation: their two lengths determine the group.
  let pairs (p : ℕ × ℕ) := lengthFiber L p.1 ×ˢ lengthFiber M p.2
  let indices : Set (ℕ × ℕ) := ↑(Finset.antidiagonal n)
  have hdis : indices.PairwiseDisjoint pairs := by
    intro p _ q _ hpq
    apply Set.disjoint_left.mpr
    intro w hp hq
    exact hpq (Prod.ext (hp.1.2.symm.trans hq.1.2) (hp.2.2.symm.trans hq.2.2))
  have hsub : (⋃ p ∈ indices, pairs p) ⊆ Set.prod L M := by
    intro w hw
    obtain ⟨p, _, hp⟩ := Set.mem_iUnion₂.mp hw
    exact ⟨hp.1.1, hp.2.1⟩
  have he : lengthFiber (L * M) n = (fun w : List α × List α => w.1 ++ w.2) ''
      (⋃ p ∈ indices, pairs p) := by
    ext w
    constructor
    · rintro ⟨hw, hn⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Language.mem_mul.mp hw
      rw [List.length_append] at hn
      exact ⟨(a, b), Set.mem_iUnion₂.mpr ⟨(a.length, b.length), Finset.mem_antidiagonal.mpr hn,
        ⟨ha, rfl⟩, ⟨hb, rfl⟩⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, hw, rfl⟩
      obtain ⟨p, hp, hab⟩ := Set.mem_iUnion₂.mp hw
      refine ⟨Language.append_mem_mul hab.1.1 hab.2.1, ?_⟩
      exact List.length_append.trans ((congrArg₂ (· + ·) hab.1.2 hab.2.2).trans
        (Finset.mem_antidiagonal.mp hp))
  have hf (p : ℕ × ℕ) (_ : p ∈ indices) : (pairs p).Finite :=
    (finite_lengthFiber _ _).prod (finite_lengthFiber _ _)
  rw [coeff_lengthSeries, he, (Set.InjOn.mono hsub h).ncard_image,
    (Finset.antidiagonal n).finite_toSet.ncard_biUnion hf hdis, finsum_mem_coe_finset, coeff_mul]
  simp only [pairs, Set.ncard_prod, Nat.cast_sum, Nat.cast_mul, coeff_lengthSeries]

private theorem constantCoeff_one_sub_lengthSeries (h : [] ∉ L) :
    constantCoeff (1 - lengthSeries L) = 1 := by
  have he : lengthFiber L 0 = ∅ := by
    ext w
    simp only [mem_lengthFiber, List.length_eq_zero_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hw, rfl⟩
    exact h hw
  rw [map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply, coeff_lengthSeries, he]
  simp

/-- For a language over a finite alphabet with unique ordered factorizations in its Kleene
star, the star has length series `(1 - lengthSeries L)⁻¹`. Uniqueness includes the zero-factor
case, so it already excludes the empty word from `L`.

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§V.3.1, (11)–(12), p. 301;
Appendix A.7, pp. 733–735) (not read; unverified)][flajolet2009analytic]. -/
theorem lengthSeries_kstar (h : IsUniquelyDecodable L) :
    lengthSeries L∗ = (1 - lengthSeries L)⁻¹ := by
  have hd : Disjoint (1 : Language α) (L * L∗) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u, hu, v, _, rfl⟩ := Language.mem_mul.mp hy
    exact h.epsilon_notMem ((List.append_eq_nil_iff.mp ((Language.mem_one _).mp hx)).1 ▸ hu)
  have hu : UnambiguousProduct L L∗ := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩ ⟨u', v'⟩ ⟨hu', hv'⟩ he
    obtain ⟨ws, rfl, hw⟩ := Language.mem_kstar.mp hv
    obtain ⟨ws', rfl, hw'⟩ := Language.mem_kstar.mp hv'
    have hlist := h (u :: ws) (u' :: ws') (List.forall_mem_cons.mpr ⟨hu, hw⟩)
      (List.forall_mem_cons.mpr ⟨hu', hw'⟩) he
    obtain ⟨rfl, rfl⟩ := List.cons.inj hlist
    rfl
  have hs := lengthSeries_add hd
  rw [Language.one_add_self_mul_kstar_eq_kstar, lengthSeries_one, lengthSeries_mul hu] at hs
  have h0 := constantCoeff_one_sub_lengthSeries h.epsilon_notMem
  apply (eq_inv_iff_mul_eq_one (h0 ▸ one_ne_zero)).2
  rw [mul_sub, mul_one, mul_comm, sub_eq_iff_eq_add]
  exact hs

/-- An unambiguous regular expression over a finite alphabet has rational length series:
there are polynomials `P, Q` over the rationals with `Q(0) = 1` and `L(z) Q(z) = P(z)`,
where `L` is the language denoted by the expression.

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§V.3.1, (11)–(12), p. 301;
Appendix A.7, pp. 733–735) (not read; unverified)][flajolet2009analytic]. -/
theorem IsUnambiguousRegex.rational_lengthSeries {r : RegularExpression α}
    (h : IsUnambiguousRegex r) :
    ∃ P Q : Polynomial ℚ, constantCoeff (Q : PowerSeries ℚ) = 1 ∧
      lengthSeries r.matches' * (Q : PowerSeries ℚ) = P := by
  induction r with
  | zero => exact ⟨0, 1, by simp, by simp⟩
  | epsilon => exact ⟨1, 1, by simp, by simp⟩
  | char a => exact ⟨Polynomial.X, 1, by simp, by simp [lengthSeries_singleton]⟩
  | plus p q ihp ihq =>
    obtain ⟨hp, hq, hd⟩ := h
    obtain ⟨A, B, hB, hAB⟩ := ihp hp
    obtain ⟨C, D, hD, hCD⟩ := ihq hq
    refine ⟨A * D + C * B, B * D, by rw [Polynomial.coe_mul, map_mul, hB, hD, one_mul], ?_⟩
    rw [RegularExpression.plus_def, RegularExpression.matches'_add, lengthSeries_add hd,
      Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul, ← hAB, ← hCD]
    ring
  | comp p q ihp ihq =>
    rw [RegularExpression.comp_def, RegularExpression.matches'_mul]
    rcases h with hp | hq | ⟨hp, hq, hu⟩
    · exact ⟨0, 1, by simp, by simp [hp]⟩
    · exact ⟨0, 1, by simp, by simp [hq]⟩
    obtain ⟨A, B, hB, hAB⟩ := ihp hp
    obtain ⟨C, D, hD, hCD⟩ := ihq hq
    refine ⟨A * C, B * D, by rw [Polynomial.coe_mul, map_mul, hB, hD, one_mul], ?_⟩
    rw [lengthSeries_mul hu, Polynomial.coe_mul, Polynomial.coe_mul, ← hAB, ← hCD]
    ring
  | star p ih =>
    obtain ⟨hp, hu⟩ := h
    obtain ⟨A, B, hB, hAB⟩ := ih hp
    have hd : ((B - A : Polynomial ℚ) : PowerSeries ℚ) = (1 - lengthSeries p.matches') * B := by
      rw [Polynomial.coe_sub, ← hAB, sub_mul, one_mul]
    have h0 := constantCoeff_one_sub_lengthSeries hu.epsilon_notMem
    refine ⟨B, B - A, ?_, ?_⟩
    · rw [hd, map_mul, h0, hB, one_mul]
    · rw [RegularExpression.matches'_star, lengthSeries_kstar hu, hd, ← mul_assoc,
        PowerSeries.inv_mul_cancel _ (by rw [h0]; simp), one_mul]

end Cslib.Language
