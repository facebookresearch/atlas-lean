/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Order.Preorder.Chain
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Dimension formulas for rings with a common length of maximal prime chains

## Main statements

* `WantedExt.RingTheory.UniformPrimeChainsWanted.quotientAndLocalDimensions`.
-/

namespace WantedExt.RingTheory.UniformPrimeChainsWanted

open Order

section Chains

variable {α : Type*} [PartialOrder α]

-- An element comparable with every term and missing from a series can be inserted into it,
-- keeping the last term when the element lies below it and the first term when it lies above.
private theorem exists_insert (p : LTSeries α) {x : α} (hx : x ∉ Set.range p)
    (hcomp : ∀ i, x ≤ p i ∨ p i ≤ x) :
    ∃ q : LTSeries α, q.length = p.length + 1 ∧ (x < p.last → q.last = p.last) ∧
      (p.head < x → q.head = p.head) := by
  classical
  have hne (i : Fin (p.length + 1)) : p i ≠ x := fun h ↦ hx ⟨i, h⟩
  by_cases hS : ∃ i, p i < x
  · let S := Finset.univ.filter fun i ↦ p i < x
    have hSne : S.Nonempty := hS.elim fun i hi ↦ ⟨i, by simp [S, hi]⟩
    have hi : p (S.max' hSne) < x := (Finset.mem_filter.mp (S.max'_mem hSne)).2
    have hmax (j : Fin (p.length + 1)) (hj : p j < x) : j ≤ S.max' hSne :=
      S.le_max' j (by simp [S, hj])
    by_cases hlast : S.max' hSne = Fin.last p.length
    · rw [hlast] at hi
      exact ⟨p.snoc x hi, rfl, fun h ↦ absurd (h.trans hi) (lt_irrefl _),
        fun _ ↦ RelSeries.head_snoc _ _ _⟩
    · obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr hlast
      rw [← hk] at hi hmax
      have hnext : x < p k.succ := by
        rcases hcomp k.succ with h | h
        · exact lt_of_le_of_ne h (hne _).symm
        · exact absurd (hmax _ (lt_of_le_of_ne h (hne _))) (by simp)
      refine ⟨p.insertNth k x hi hnext, rfl, fun _ ↦ ?_, fun _ ↦ ?_⟩
      · change @Fin.insertNth _ (fun _ ↦ α) (Fin.castSucc k.succ) x p.toFun
          (Fin.last (p.length + 1)) = p.toFun (Fin.last p.length)
        rw [Fin.insertNth_apply_above (by simp [Fin.lt_def]), eq_rec_constant]
        rfl
      · change @Fin.insertNth _ (fun _ ↦ α) (Fin.castSucc k.succ) x p.toFun 0 = p.toFun 0
        rw [Fin.insertNth_apply_below (by simp [Fin.lt_def])]
        rfl
  · simp only [not_exists] at hS
    have hlt : x < p.head := lt_of_le_of_ne ((hcomp 0).resolve_right fun h ↦
      hS 0 (lt_of_le_of_ne h (hne 0))) (hne 0).symm
    exact ⟨p.cons x hlt, by change 0 + p.length + 1 = p.length + 1; omega,
      fun _ ↦ RelSeries.last_cons _ _ _,
      fun h ↦ absurd (h.trans hlt) (lt_irrefl _)⟩

-- The terms of a longest series form a maximal chain.
private theorem isMaxChain_of_longest (p : LTSeries α)
    (hp : ∀ q : LTSeries α, q.length ≤ p.length) : IsMaxChain (· ≤ ·) (Set.range p) := by
  refine ⟨p.monotone.isChain_range, fun t ht hpt ↦ hpt.antisymm fun x hx ↦ ?_⟩
  by_contra hxp
  obtain ⟨q, hq, -, -⟩ := exists_insert p hxp fun i ↦ by
    rcases eq_or_ne x (p i) with h | h
    · exact Or.inl h.le
    · exact ht hx (hpt ⟨i, rfl⟩) h
  have := hp q
  omega

-- Below the last term of a series of maximal length among those ending there, every element
-- comparable with all terms is a term.
private theorem mem_range_of_length_eq_height (p : LTSeries α)
    (hp : (p.length : ℕ∞) = height p.last) {x : α} (hxa : x ≤ p.last)
    (hcomp : ∀ i, x ≤ p i ∨ p i ≤ x) : x ∈ Set.range p := by
  by_contra hx
  obtain ⟨q, hq, hlast, -⟩ := exists_insert p hx hcomp
  have hle := length_le_height_last (p := q)
  rw [hlast (lt_of_le_of_ne hxa fun h ↦ hx ⟨Fin.last _, h.symm⟩), ← hp, hq] at hle
  norm_cast at hle
  omega

-- Joining a longest series ending at `a` to a series starting at `a` that is maximal above
-- `a` gives a maximal chain.
private theorem isMaxChain_smash (p q : LTSeries α) (h : p.last = q.head)
    (hp : (p.length : ℕ∞) = height p.last)
    (hq : ∀ x, q.head ≤ x → (∀ i, x ≤ q i ∨ q i ≤ x) → x ∈ Set.range q) :
    IsMaxChain (· ≤ ·) (Set.range (p.smash q h)) := by
  have hpS : Set.range p ⊆ Set.range (p.smash q h) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨_, RelSeries.smash_castLE h i⟩
  have hqS : Set.range q ⊆ Set.range (p.smash q h) := by
    rintro _ ⟨j, rfl⟩
    cases j using Fin.cases with
    | zero => exact hpS ⟨Fin.last _, h⟩
    | succ j => exact ⟨_, RelSeries.smash_succ_natAdd h j⟩
  refine ⟨(LTSeries.monotone (p.smash q h)).isChain_range,
    fun t ht hst ↦ hst.antisymm fun x hx ↦ ?_⟩
  have hcomp {y : α} (hy : y ∈ Set.range (p.smash q h)) : x ≤ y ∨ y ≤ x := by
    rcases eq_or_ne x y with rfl | hne
    · exact Or.inl le_rfl
    · exact ht hx (hst hy) hne
  rcases hcomp (hpS ⟨Fin.last _, rfl⟩) with hxa | hax
  · exact hpS (mem_range_of_length_eq_height p hp hxa fun i ↦ hcomp (hpS ⟨i, rfl⟩))
  · exact hqS (hq x (h ▸ hax) fun i ↦ hcomp (hqS ⟨i, rfl⟩))

end Chains

/-- If a finite-dimensional commutative ring `R` has a common length for its maximal prime
chains, then for every prime ideal `P`, the quotient `R ⧸ P` has finite Krull dimension and a
common length for its maximal prime chains, and `height P + dim (R ⧸ P) = dim R`. If `P` is
maximal, then `dim (Localization.AtPrime P) = dim R`.

Maximal chains are inclusion-maximal as sets, including at both endpoints; their lengths count
strict inclusions. `FiniteRingKrullDim` uses the nonempty-spectrum convention, and the fixed prime
ideal already ensures nonemptiness.

Source: Andreas Gathmann, *Commutative Algebra*, TU Kaiserslautern, 2013/14, Chapter 11,
Lemma 11.6, with Remarks 11.4 and 11.5 (a) and (b).
https://agag-gathmann.math.rptu.de/class/commalg-2013/commalg-2013.pdf -/
public theorem quotientAndLocalDimensions
    (R : Type*) [CommRing R] [FiniteRingKrullDim R]
    (hChains : ∃ n : ℕ, ∀ c : LTSeries (PrimeSpectrum R),
      IsMaxChain (· ≤ ·) (Set.range c.toFun) → c.length = n)
    (P : Ideal R) [P.IsPrime] :
    (FiniteRingKrullDim (R ⧸ P) ∧
      ∃ n : ℕ, ∀ c : LTSeries (PrimeSpectrum (R ⧸ P)),
        IsMaxChain (· ≤ ·) (Set.range c.toFun) → c.length = n) ∧
    (P.height : WithBot ℕ∞) + ringKrullDim (R ⧸ P) = ringKrullDim R ∧
    (P.IsMaximal → ringKrullDim (Localization.AtPrime P) = ringKrullDim R) := by
  obtain ⟨n, hn⟩ := hChains
  let a : PrimeSpectrum R := ⟨P, inferInstance⟩
  -- The height of `P` is finite; fix a longest series ending at `P`.
  have hfin : height a ≠ ⊤ := by
    have h1 : (height a : WithBot ℕ∞) ≤ krullDim (PrimeSpectrum R) := height_le_krullDim a
    have h2 : krullDim (PrimeSpectrum R) ≠ ⊤ := ringKrullDim_ne_top
    intro htop
    rw [htop] at h1
    exact h2 (top_le_iff.mp h1)
  obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp hfin
  obtain ⟨p, hplast, hplen⟩ := exists_series_of_le_height a (n := h) hh.le
  have hp : (p.length : ℕ∞) = height p.last := by rw [hplast, hplen, hh]
  -- Through `Spec (R ⧸ P) ≃o Z(P)`, every maximal chain of `Spec (R ⧸ P)` has length `n - h`.
  let e := P.primeSpectrumQuotientOrderIsoZeroLocus
  let f : PrimeSpectrum (R ⧸ P) → PrimeSpectrum R := fun y ↦ (e y).1
  have hf : StrictMono f := fun y z hyz ↦ e.strictMono hyz
  have haZ : a ∈ PrimeSpectrum.zeroLocus (R := R) P :=
    (PrimeSpectrum.mem_zeroLocus _ _).mpr subset_rfl
  have key (c : LTSeries (PrimeSpectrum (R ⧸ P))) (hc : IsMaxChain (· ≤ ·) (Set.range c)) :
      h + c.length = n := by
    have mem {y : PrimeSpectrum (R ⧸ P)} (hy : ∀ i, y ≤ c i ∨ c i ≤ y) : y ∈ Set.range c := by
      rw [hc.2 (hc.1.insert fun z ⟨i, hi⟩ _ ↦ hi ▸ hy i) (Set.subset_insert _ _)]
      exact Set.mem_insert _ _
    let b := e.symm ⟨a, haZ⟩
    have hb (y : PrimeSpectrum (R ⧸ P)) : b ≤ y := by
      rw [OrderIso.symm_apply_le]
      exact (PrimeSpectrum.mem_zeroLocus _ _).mp (e y).2
    obtain ⟨j, hj⟩ := mem fun i ↦ Or.inl (hb (c i))
    have hhead : c.head = b := le_antisymm (hj ▸ c.head_le j) (hb _)
    let q := c.map f hf
    have hqhead : q.head = a := by
      change f c.head = a
      rw [hhead]
      exact congrArg Subtype.val (e.apply_symm_apply _)
    have hq (x : PrimeSpectrum R) (hx : q.head ≤ x) (hcomp : ∀ i, x ≤ q i ∨ q i ≤ x) :
        x ∈ Set.range q := by
      have hax : a ≤ x := hqhead ▸ hx
      have hxZ : x ∈ PrimeSpectrum.zeroLocus (R := R) P :=
        (PrimeSpectrum.mem_zeroLocus _ _).mpr (SetLike.coe_subset_coe.mpr hax)
      obtain ⟨i, hi⟩ := mem (y := e.symm ⟨x, hxZ⟩) fun i ↦ by
        rcases hcomp i with h' | h'
        · exact Or.inl ((OrderIso.symm_apply_le e).mpr h')
        · exact Or.inr ((OrderIso.le_symm_apply e).mpr h')
      refine ⟨i, ?_⟩
      change (e (c i)).1 = x
      rw [hi, e.apply_symm_apply]
    have := hn _ (isMaxChain_smash p q (hplast.trans hqhead.symm) hp hq)
    simpa [q, hplen] using this
  -- `R ⧸ P` is finite-dimensional.
  have hfinQ : FiniteRingKrullDim (R ⧸ P) := by
    exact finiteRingKrullDim_iff_ne_bot_and_top.mpr
      ⟨ne_bot_of_le_ne_bot WithBot.zero_ne_bot ringKrullDim_nonneg_of_nontrivial,
        ne_top_of_le_ne_top ringKrullDim_ne_top (ringKrullDim_quotient_le P)⟩
  -- Longest series are maximal chains, so `dim R = n` and `dim (R ⧸ P) = n - h`.
  have hdimR : ringKrullDim R = n := by
    rw [ringKrullDim, krullDim_eq_length_of_finiteDimensionalOrder,
      hn _ (isMaxChain_of_longest _ LTSeries.longestOf_is_longest)]
  have hdimQ : h + (LTSeries.longestOf (PrimeSpectrum (R ⧸ P))).length = n :=
    key _ (isMaxChain_of_longest _ LTSeries.longestOf_is_longest)
  have hsum : (P.height : WithBot ℕ∞) + ringKrullDim (R ⧸ P) = ringKrullDim R := by
    rw [hdimR, ringKrullDim, krullDim_eq_length_of_finiteDimensionalOrder,
      show P.height = height a from PrimeSpectrum.height_eq_orderHeight a, ← hh, ← hdimQ]
    norm_cast
  refine ⟨⟨hfinQ, n - h, fun c hc ↦ by have := key c hc; omega⟩, hsum, fun hmax ↦ ?_⟩
  -- For maximal `P`, the quotient is a field and the localization has dimension `height P`.
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P), ← hsum,
    ringKrullDim_eq_zero_of_isField ((Ideal.Quotient.maximal_ideal_iff_isField_quotient P).mp hmax),
    add_zero]

end WantedExt.RingTheory.UniformPrimeChainsWanted
