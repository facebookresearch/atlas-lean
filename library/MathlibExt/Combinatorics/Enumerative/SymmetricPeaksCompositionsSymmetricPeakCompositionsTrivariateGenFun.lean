/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import MathlibExt.Combinatorics.Enumerative.SymmetricPeaksCompositions
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Trivariate generating function for symmetric peaks in compositions

This file proves `MetaMathlibExt.symmetricPeak_compositions_trivariate_genFun`: for
`F(x) = ∑ₙ ∑_{c ⊨ n} xⁿ y^ℓ⁽ᶜ⁾ q^sp⁽ᶜ⁾ h^hsp⁽ᶜ⁾` in `ℤ[y, q, h]⟦x⟧`, every coefficient agrees
with that of `1 / (1 - ∑_{1 ≤ a ≤ n} xᵃy / (1 - y²x^{2a+1}E))` where
`E = ∑_{j ≥ 0} (qh^{j+1} - 1)xʲ`.

The proof works over an arbitrary commutative ring. Writing `G_a` for the generating
function of words weighted by the peak statistics of `a :: w`, splitting off the first part
gives `F - 1 = ∑ₐ xᵃyG_a`, and splitting the futures according to whether they start with
`b a` for `b > a` (a word `b a w` has the same peaks as `a w`, since `b > a` forbids a peak
at the start) gives `G_a = F + y²x^{2a+1}EG_a`. Hence `F(1 - S) = 1` coefficientwise and
`F = 1 / (1 - S)`.

Source: Walaa Asakly and Noor Kezil, *The Heights of Symmetric Peaks and the Depths of
Symmetric Valleys over Compositions of an Integer*, INTEGERS 26 (2026), Article A65,
Theorem 1.
-/

open Finset PowerSeries

namespace MetaMathlibExt

namespace symmetricPeak_compositions_trivariate_genFun

/-- Prepend a positive part to a composition. -/
private def consPos {m k : ℕ} (B : ℕ) (d : Composition m) (hB : 1 ≤ B) (h : B + m = k) :
    Composition k where
  blocks := B :: d.blocks
  blocks_pos hi := by
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · exact d.blocks_pos hi
  blocks_sum := by simp [List.sum_cons, d.blocks_sum, h]

/-- Remove the first two parts of a composition. -/
private def tailTailComp {m : ℕ} (d : Composition m) (b c : ℕ) (t : List ℕ)
    (hb : d.blocks = b :: c :: t) : Composition t.sum where
  blocks := t
  blocks_pos hi :=
    d.blocks_pos (by rw [hb]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr hi))))
  blocks_sum := rfl

/-- Trivariate weight of a word. -/
private def wt {R : Type*} [CommRing R] (y q h : R) (w : List ℕ) : R :=
  y ^ w.length * q ^ symmetricPeakCount w * h ^ symmetricPeakHeightSum w

/-- Trivariate weight of a word `v`, with peak statistics read on `a :: v`. -/
private def wtA {R : Type*} [CommRing R] (y q h : R) (a : ℕ) (v : List ℕ) : R :=
  y ^ v.length * q ^ symmetricPeakCount (a :: v) * h ^ symmetricPeakHeightSum (a :: v)

/-- The trivariate generating function over all compositions. -/
private def F {R : Type*} [CommRing R] (y q h : R) : R⟦X⟧ :=
  mk fun m => ∑ c : Composition m, wt y q h c.blocks

/-- The trivariate generating function of futures, with statistics read after `a`. -/
private def G {R : Type*} [CommRing R] (y q h : R) (a : ℕ) : R⟦X⟧ :=
  mk fun m => ∑ c : Composition m, wtA y q h a c.blocks

/-- The peak-correction series `∑_{j ≥ 0} (qh^{j+1} - 1)xʲ`. -/
private def E {R : Type*} [CommRing R] (q h : R) : R⟦X⟧ :=
  mk fun j => q * h ^ (j + 1) - 1

/-- The denominator correction for first part `a`. -/
private noncomputable def Z {R : Type*} [CommRing R] (y q h : R) (a : ℕ) : R⟦X⟧ :=
  C (y ^ 2) * X ^ (2 * a + 1) * E q h

/-- The inverted denominator for first part `a`. -/
private noncomputable def U {R : Type*} [CommRing R] (y q h : R) (a : ℕ) : R⟦X⟧ :=
  invOfUnit (1 - Z y q h a) 1

/-- The summand for first part `a`. -/
private noncomputable def T {R : Type*} [CommRing R] (y q h : R) (a : ℕ) : R⟦X⟧ :=
  X ^ a * C y * U y q h a

/-- The inner sum, truncated to `1 ≤ a ≤ n`. -/
private noncomputable def S {R : Type*} [CommRing R] (y q h : R) (n : ℕ) : R⟦X⟧ :=
  ∑ a ∈ Finset.Icc 1 n, T y q h a

/-- The right-hand side: `1 / (1 - S)`. -/
private noncomputable def Rhs {R : Type*} [CommRing R] (y q h : R) (n : ℕ) : R⟦X⟧ :=
  invOfUnit (1 - S y q h n) 1

private theorem sp_cons3 (a b c : ℕ) (t : List ℕ) :
    symmetricPeakCount (a :: b :: c :: t) =
      symmetricPeakCount (b :: c :: t) + (if a = c ∧ a < b then 1 else 0) := by
  simp only [symmetricPeakCount]
  exact add_comm _ _

private theorem hsp_cons3 (a b c : ℕ) (t : List ℕ) :
    symmetricPeakHeightSum (a :: b :: c :: t) =
      symmetricPeakHeightSum (b :: c :: t) + (if a = c ∧ a < b then b - a else 0) := by
  simp only [symmetricPeakHeightSum]
  exact add_comm _ _

private theorem sp_nil : symmetricPeakCount [] = 0 := by simp [symmetricPeakCount]

private theorem sp_single (a : ℕ) : symmetricPeakCount [a] = 0 := by simp [symmetricPeakCount]

private theorem sp_pair (a b : ℕ) : symmetricPeakCount [a, b] = 0 := by
  simp [symmetricPeakCount]

private theorem hsp_nil : symmetricPeakHeightSum [] = 0 := by simp [symmetricPeakHeightSum]

private theorem hsp_single (a : ℕ) : symmetricPeakHeightSum [a] = 0 := by
  simp [symmetricPeakHeightSum]

private theorem hsp_pair (a b : ℕ) : symmetricPeakHeightSum [a, b] = 0 := by
  simp [symmetricPeakHeightSum]

/-- Prepending `b > a` before `a :: t` creates no new symmetric peak at the start. -/
private theorem sp_cons_cons_of_lt {a b : ℕ} (h : a < b) (t : List ℕ) :
    symmetricPeakCount (b :: a :: t) = symmetricPeakCount (a :: t) := by
  cases t <;> simp [symmetricPeakCount]
  omega

/-- Prepending `b > a` before `a :: t` adds no symmetric peak height at the start. -/
private theorem hsp_cons_cons_of_lt {a b : ℕ} (h : a < b) (t : List ℕ) :
    symmetricPeakHeightSum (b :: a :: t) = symmetricPeakHeightSum (a :: t) := by
  cases t <;> simp [symmetricPeakHeightSum]
  omega

private theorem wtA_cons_cons {R : Type*} [CommRing R] (y q h : R) (a b c : ℕ)
    (t : List ℕ) :
    wtA y q h a (b :: c :: t) = wt y q h (b :: c :: t) +
      (if a = c ∧ a < b then wt y q h (b :: c :: t) * (q * h ^ (b - a) - 1) else 0) := by
  simp only [wtA, wt, sp_cons3, hsp_cons3]
  split_ifs with hp
  · obtain ⟨rfl, _⟩ := hp
    rw [pow_succ, pow_add]
    ring
  · simp only [add_zero]

private theorem wt_cons {R : Type*} [CommRing R] (y q h : R) (a : ℕ) (v : List ℕ) :
    wt y q h (a :: v) = y * wtA y q h a v := by
  simp only [wt, wtA, List.length_cons, pow_succ']
  ring

/-- For `a < b`, the word `b :: a :: t` weighs `y²` times the weight of `t` with its
statistics read on `a :: t`. -/
private theorem wtA_key {R : Type*} [CommRing R] (y q h : R) {a b : ℕ} (hlt : a < b)
    (t : List ℕ) : wt y q h (b :: a :: t) = y ^ 2 * wtA y q h a t := by
  simp only [wt, wtA, sp_cons_cons_of_lt hlt, hsp_cons_cons_of_lt hlt]
  have hlen : (b :: a :: t).length = t.length + 2 := by
    simp only [List.length_cons]
  rw [hlen, pow_add]
  ring

private theorem wtA_nil_eq {R : Type*} [CommRing R] (y q h : R) (a : ℕ) :
    wtA y q h a [] = 1 := by
  simp [wtA, sp_single, hsp_single]

private theorem wt_nil_eq {R : Type*} [CommRing R] (y q h : R) : wt y q h [] = 1 := by
  simp [wt, sp_nil, hsp_nil]

private theorem wtA_single_eq {R : Type*} [CommRing R] (y q h : R) (a b : ℕ) :
    wtA y q h a [b] = wt y q h [b] := by
  simp [wtA, wt, sp_single, sp_pair, hsp_single, hsp_pair]

/-- The difference `wtA - wt` on a word starting with two parts. -/
private theorem wtA_sub_wt_cons_cons {R : Type*} [CommRing R] (y q h : R) (a b c : ℕ)
    (t : List ℕ) :
    wtA y q h a (b :: c :: t) - wt y q h (b :: c :: t) =
      if a = c ∧ a < b then y ^ 2 * (q * h ^ (b - a) - 1) * wtA y q h a t else 0 := by
  rw [wtA_cons_cons]
  split_ifs with hp
  · obtain ⟨rfl, hlt⟩ := hp
    rw [add_sub_cancel_left, wtA_key _ _ _ hlt]
    ring
  · rw [add_zero, sub_self]

private theorem wtA_sub_wt_nil {R : Type*} [CommRing R] (y q h : R) (a : ℕ) :
    wtA y q h a [] - wt y q h [] = 0 := by
  rw [wtA_nil_eq, wt_nil_eq, sub_self]

private theorem wtA_sub_wt_single {R : Type*} [CommRing R] (y q h : R) (a b : ℕ) :
    wtA y q h a [b] - wt y q h [b] = 0 := by
  rw [wtA_single_eq, sub_self]

/-- If `wtA a - wt` is nonzero on `d`, then `d` starts with `b, a` for some `b > a`,
so `a :: d.blocks` starts with a symmetric peak. -/
private theorem exists_peak_of_sub_ne_zero {R : Type*} [CommRing R] (y q h : R) (a : ℕ)
    {m : ℕ} (d : Composition m)
    (hne : wtA y q h a d.blocks - wt y q h d.blocks ≠ 0) :
    ∃ b t, d.blocks = b :: a :: t ∧ a < b := by
  match hb : d.blocks with
  | [] => simp [hb, wtA_sub_wt_nil] at hne
  | [b] => simp [hb, wtA_sub_wt_single] at hne
  | b :: c :: t =>
    rw [hb, wtA_sub_wt_cons_cons] at hne
    split_ifs at hne with hp
    · obtain ⟨rfl, hlt⟩ := hp
      exact ⟨b, t, rfl, hlt⟩
    · simp at hne

private theorem coeff_F {R : Type*} [CommRing R] (y q h : R) (m : ℕ) :
    coeff m (F y q h) = ∑ c : Composition m, wt y q h c.blocks := by
  simp only [F, coeff_mk]

private theorem coeff_G {R : Type*} [CommRing R] (y q h : R) (a m : ℕ) :
    coeff m (G y q h a) = ∑ c : Composition m, wtA y q h a c.blocks := by
  simp only [G, coeff_mk]

private theorem coeff_E {R : Type*} [CommRing R] (q h : R) (j : ℕ) :
    coeff j (E q h) = q * h ^ (j + 1) - 1 := by
  simp only [E, coeff_mk]

private theorem coeff_F_zero {R : Type*} [CommRing R] (y q h : R) :
    coeff 0 (F y q h) = 1 := by
  rw [coeff_F]
  have hb : ∀ c : Composition 0, c.blocks = [] :=
    fun c => (Composition.blocks_eq_nil c).mpr rfl
  simp [hb, wt_nil_eq, composition_card]

/-- Reindex a sum over `Finset.Icc 1 (n + 1)` by `a = k + 1`. -/
private theorem sum_Icc_succ_eq_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ)
    (g : ℕ → M) :
    ∑ a ∈ Finset.Icc 1 (n + 1), g a = ∑ k ∈ Finset.range (n + 1), g (k + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  have hlen : n + 1 + 1 - 1 = n + 1 := by omega
  rw [hlen]
  refine Finset.sum_congr rfl fun k _ => congrArg g (add_comm 1 k)

/-- Splitting off the first part of a composition. -/
private theorem coeff_F_succ {R : Type*} [CommRing R] (y q h : R) (n : ℕ) :
    coeff (n + 1) (F y q h) =
      ∑ a ∈ Finset.Icc 1 (n + 1), y * coeff (n + 1 - a) (G y q h a) := by
  have hex : ∀ c : Composition (n + 1),
      ∃ a t, c.blocks = (a + 1) :: t ∧ a + 1 + t.sum = n + 1 := by
    intro c
    have hs := c.blocks_sum
    rcases hc : c.blocks with _ | ⟨b, t⟩
    · rw [hc] at hs; simp at hs
    · have hb : 0 < b := c.blocks_pos (by rw [hc]; exact List.mem_cons_self)
      refine ⟨b - 1, t, by rw [Nat.sub_add_cancel hb], ?_⟩
      rw [hc, List.sum_cons] at hs
      omega
  have hsplit : (∑ c : Composition (n + 1), wt y q h c.blocks)
      = ∑ p ∈ antidiagonal n, ∑ c : Composition p.2, wt y q h ((p.1 + 1) :: c.blocks) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun c : Composition (n + 1) => (c.blocks.headI - 1, n + 1 - c.blocks.headI))
      (t := antidiagonal n) (fun c _ => by
        obtain ⟨a, t, hc, hs⟩ := hex c
        simp only [mem_antidiagonal, hc, List.headI_cons]
        omega)]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p.1 + p.2 = n := mem_antidiagonal.mp hp
    refine Finset.sum_bij'
      (fun c hc => (⟨c.blocks.tail, (fun hi => c.blocks_pos (List.mem_of_mem_tail hi)), by
        obtain ⟨a, t, hct, hs⟩ := hex c
        simp only [mem_filter, mem_univ, true_and, hct, List.headI_cons, Prod.ext_iff] at hc
        rw [hct]
        simp only [List.tail_cons]
        omega⟩ : Composition p.2))
      (fun c _ => (⟨(p.1 + 1) :: c.blocks, (by
        intro _ hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact Nat.succ_pos _
        · exact c.blocks_pos hi), (by
        rw [List.sum_cons, c.blocks_sum]
        omega)⟩ : Composition (n + 1))) ?_ ?_ ?_ ?_ ?_
    · intro c _
      exact mem_univ _
    · intro c _
      simp only [mem_filter, mem_univ, true_and, List.headI_cons, Prod.ext_iff]
      omega
    · intro c hc
      obtain ⟨a, t, hct, hs⟩ := hex c
      simp only [mem_filter, mem_univ, true_and, hct, List.headI_cons, Prod.ext_iff] at hc
      ext1
      change (p.1 + 1) :: c.blocks.tail = c.blocks
      rw [hct]
      simp only [List.tail_cons]
      congr 1
      omega
    · intro c _
      ext1
      change ((p.1 + 1) :: c.blocks).tail = c.blocks
      simp only [List.tail_cons]
    · intro c hc
      obtain ⟨a, t, hct, hs⟩ := hex c
      simp only [mem_filter, mem_univ, true_and, hct, List.headI_cons, Prod.ext_iff] at hc
      change wt y q h c.blocks = wt y q h ((p.1 + 1) :: c.blocks.tail)
      rw [hct]
      simp only [List.tail_cons]
      congr 2
      omega
  have hrange : (∑ p ∈ antidiagonal n, ∑ c : Composition p.2, wt y q h ((p.1 + 1) :: c.blocks))
      = ∑ k ∈ Finset.range (n + 1),
        ∑ c : Composition (n - k), wt y q h ((k + 1) :: c.blocks) :=
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ n
  rw [coeff_F, hsplit, hrange, sum_Icc_succ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hkk : n - k = n + 1 - (k + 1) := by omega
  simp only [wt_cons, ← Finset.mul_sum, coeff_G]
  rw [hkk]

/-- Splitting off a symmetric peak at the start: `G = F + y²x^{2a+3}·E·G`. -/
private theorem G_eq {R : Type*} [CommRing R] (y q h : R) (a : ℕ) :
    G y q h (a + 1) = F y q h + Z y q h (a + 1) * G y q h (a + 1) := by
  ext m
  rw [map_add, coeff_G, coeff_F]
  suffices hdiff : (∑ c : Composition m, wtA y q h (a + 1) c.blocks) -
      (∑ c : Composition m, wt y q h c.blocks) =
      coeff m (Z y q h (a + 1) * G y q h (a + 1)) by
    rw [← hdiff]
    ring
  rw [← Finset.sum_sub_distrib]
  by_cases hm : 2 * (a + 1) + 1 ≤ m
  · have hZE : Z y q h (a + 1) * G y q h (a + 1)
        = C (y ^ 2) * (X ^ (2 * (a + 1) + 1) * (E q h * G y q h (a + 1))) := by
      simp only [Z]
      ring
    have hexpand : coeff m (Z y q h (a + 1) * G y q h (a + 1))
        = ∑ x ∈ Finset.sigma (Finset.antidiagonal (m - (2 * (a + 1) + 1)))
            (fun js => (Finset.univ : Finset (Composition js.2))),
          y ^ 2 * (q * h ^ (x.1.1 + 1) - 1) * wtA y q h (a + 1) x.2.blocks := by
      rw [hZE, coeff_C_mul, coeff_X_pow_mul', ite_eq_left hm, coeff_mul, Finset.mul_sum,
        Finset.sum_sigma]
      refine Finset.sum_congr rfl fun js _ => ?_
      rw [coeff_E, coeff_G, ← mul_assoc, Finset.mul_sum]
    rw [hexpand]
    symm
    refine Finset.sum_bij_ne_zero
      (fun x hx _ => consPos (a + 1 + x.1.1 + 1) (consPos (a + 1) x.2 (by omega) rfl)
        (by omega)
        (by have hmem := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hx).1; omega))
      (fun x _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro x₁ _ _ x₂ _ _ heq
      obtain ⟨⟨j₁, s₁⟩, t₁⟩ := x₁
      obtain ⟨⟨j₂, s₂⟩, t₂⟩ := x₂
      have hblocks := congrArg Composition.blocks heq
      simp only [consPos, List.cons.injEq] at hblocks
      have hj : j₁ = j₂ := by omega
      have ht : t₁.blocks = t₂.blocks := hblocks.2.2
      have hs : s₁ = s₂ := by
        have e1 := t₁.blocks_sum
        rw [ht] at e1
        have e2 := t₂.blocks_sum
        omega
      subst hs
      have ht' : t₁ = t₂ := Composition.ext ht
      subst hj
      subst ht'
      rfl
    · intro c _ hne
      obtain ⟨b, t, hb, hlt⟩ := exists_peak_of_sub_ne_zero y q h (a + 1) c hne
      have hs := c.blocks_sum
      rw [hb] at hs
      simp only [List.sum_cons] at hs
      refine ⟨⟨⟨b - (a + 1) - 1, t.sum⟩, tailTailComp c b (a + 1) t hb⟩, ?_, ?_, ?_⟩
      · rw [Finset.mem_sigma]
        refine ⟨?_, Finset.mem_univ _⟩
        change (b - (a + 1) - 1, t.sum) ∈ Finset.antidiagonal (m - (2 * (a + 1) + 1))
        rw [Finset.mem_antidiagonal]
        omega
      · have hexp : b - (a + 1) - 1 + 1 = b - (a + 1) := by omega
        have hΔ : wtA y q h (a + 1) c.blocks - wt y q h c.blocks
            = y ^ 2 * (q * h ^ (b - (a + 1) - 1 + 1) - 1) * wtA y q h (a + 1) t := by
          rw [hb, wtA_sub_wt_cons_cons, ite_eq_left ⟨rfl, hlt⟩, hexp]
        change y ^ 2 * (q * h ^ (b - (a + 1) - 1 + 1) - 1) * wtA y q h (a + 1) t ≠ 0
        rw [← hΔ]
        exact hne
      · refine Composition.ext ?_
        rw [hb]
        change (a + 1 + (b - (a + 1) - 1) + 1) :: (a + 1) :: t = b :: (a + 1) :: t
        have hB : a + 1 + (b - (a + 1) - 1) + 1 = b := by omega
        rw [hB]
    · intro x _ _
      have hBexp : (a + 1 + x.1.1 + 1) - (a + 1) = x.1.1 + 1 := by omega
      have hlt : a + 1 < a + 1 + x.1.1 + 1 := by omega
      change y ^ 2 * (q * h ^ (x.1.1 + 1) - 1) * wtA y q h (a + 1) x.2.blocks
        = wtA y q h (a + 1) ((a + 1 + x.1.1 + 1) :: (a + 1) :: x.2.blocks) -
          wt y q h ((a + 1 + x.1.1 + 1) :: (a + 1) :: x.2.blocks)
      rw [wtA_sub_wt_cons_cons, ite_eq_left ⟨rfl, hlt⟩, hBexp]
  · have hZ : Z y q h (a + 1) * G y q h (a + 1)
        = X ^ (2 * (a + 1) + 1) * (C (y ^ 2) * E q h * G y q h (a + 1)) := by
      simp only [Z]
      ring
    rw [hZ, coeff_X_pow_mul', ite_eq_right hm]
    refine Finset.sum_eq_zero fun d _ => ?_
    match hb : d.blocks with
    | [] => simp [wtA_sub_wt_nil]
    | [b] => simp [wtA_sub_wt_single]
    | b :: c :: t =>
      rw [wtA_sub_wt_cons_cons]
      split_ifs with hp
      · obtain ⟨rfl, hlt⟩ := hp
        exfalso
        have hs := d.blocks_sum
        rw [hb] at hs
        simp only [List.sum_cons] at hs
        omega
      · rfl

private theorem G_mul {R : Type*} [CommRing R] (y q h : R) (a : ℕ) :
    G y q h (a + 1) * (1 - Z y q h (a + 1)) = F y q h := by
  have e := G_eq y q h a
  linear_combination e

private theorem coeff_zero_Z {R : Type*} [CommRing R] (y q h : R) (a : ℕ) :
    coeff 0 (Z y q h a) = 0 := by
  have hZ : Z y q h a = X ^ (2 * a + 1) * (C (y ^ 2) * E q h) := by
    simp only [Z]
    ring
  rw [hZ, coeff_X_pow_mul', ite_eq_right (by omega)]

/-- `1 - Z a` has constant coefficient `1`. -/
private theorem one_sub_Z_split {R : Type*} [CommRing R] (y q h : R) (a : ℕ) :
    constantCoeff (1 - Z y q h a) = ((1 : Rˣ) : R) := by
  have h0 : constantCoeff (Z y q h a) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_Z]
  simp [map_sub, h0]

private theorem G_eq_mul_U {R : Type*} [CommRing R] (y q h : R) (a : ℕ) :
    G y q h (a + 1) = F y q h * U y q h (a + 1) := by
  have e1 : G y q h (a + 1) * (1 - Z y q h (a + 1)) = F y q h := G_mul y q h a
  have e2 : (1 - Z y q h (a + 1)) * U y q h (a + 1) = 1 :=
    PowerSeries.mul_invOfUnit _ _ (one_sub_Z_split y q h (a + 1))
  calc G y q h (a + 1)
      = G y q h (a + 1) * ((1 - Z y q h (a + 1)) * U y q h (a + 1)) := by
        rw [e2, mul_one]
    _ = (G y q h (a + 1) * (1 - Z y q h (a + 1))) * U y q h (a + 1) := by ring
    _ = F y q h * U y q h (a + 1) := by rw [e1]

private theorem F_mul_T {R : Type*} [CommRing R] (y q h : R) (a : ℕ) (ha : 1 ≤ a) :
    F y q h * T y q h a = X ^ a * (C y * G y q h a) := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : a ≠ 0)
  have e := G_eq_mul_U y q h a'
  simp only [T]
  rw [e]
  ring

/-- Terms with `a > k` do not contribute to coefficient `k`. -/
private theorem coeff_X_pow_mul_eq_zero {R : Type*} [CommRing R] (k a : ℕ) (Zp : R⟦X⟧)
    (h : k < a) : coeff k (X ^ a * Zp) = 0 := by
  rw [coeff_X_pow_mul', ite_eq_right (by omega)]

private theorem coeff_X_pow_mul_eq {R : Type*} [CommRing R] (k a : ℕ) (Zp : R⟦X⟧)
    (h : a ≤ k) : coeff k (X ^ a * Zp) = coeff (k - a) Zp := by
  rw [coeff_X_pow_mul', ite_eq_left h]

/-- Coefficientwise form of `F = 1 + S·F`. -/
private theorem coeff_F_eq {R : Type*} [CommRing R] (y q h : R) (k : ℕ) :
    coeff k (F y q h) = (if k = 0 then 1 else 0) +
      ∑ a ∈ Finset.Icc 1 k, coeff k (X ^ a * (C y * G y q h a)) := by
  match k with
  | 0 =>
    have hempty : Finset.Icc 1 0 = (∅ : Finset ℕ) := by decide
    rw [coeff_F_zero, hempty, Finset.sum_empty]
    simp
  | m + 1 =>
    rw [coeff_F_succ]
    have hne : m + 1 ≠ 0 := by omega
    rw [ite_eq_right hne, zero_add]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hak : a ≤ m + 1 := (Finset.mem_Icc.mp ha).2
    rw [coeff_X_pow_mul_eq _ _ _ hak, coeff_C_mul]

private theorem coeff_F_mul_S {R : Type*} [CommRing R] (y q h : R) (n k : ℕ)
    (hk : k ≤ n) :
    coeff k (F y q h * S y q h n) =
      ∑ a ∈ Finset.Icc 1 k, coeff k (X ^ a * (C y * G y q h a)) := by
  have hsum : F y q h * S y q h n = ∑ a ∈ Finset.Icc 1 n, F y q h * T y q h a := by
    simp only [S, Finset.mul_sum]
  have hsub : Finset.Icc 1 k ⊆ Finset.Icc 1 n := by
    intro a ha
    simp only [Finset.mem_Icc] at ha ⊢
    omega
  have hvanish : ∀ a ∈ Finset.Icc 1 n, a ∉ Finset.Icc 1 k →
      coeff k (F y q h * T y q h a) = 0 := by
    intro a ha hna
    simp only [Finset.mem_Icc] at ha hna
    have hak : k < a := by omega
    rw [F_mul_T y q h a ha.1]
    exact coeff_X_pow_mul_eq_zero k a _ hak
  rw [hsum, map_sum, ← Finset.sum_subset hsub hvanish]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [F_mul_T y q h a (Finset.mem_Icc.mp ha).1]

private theorem coeff_zero_T {R : Type*} [CommRing R] (y q h : R) (a : ℕ) (ha : 1 ≤ a) :
    coeff 0 (T y q h a) = 0 := by
  have hT : T y q h a = X ^ a * (C y * U y q h a) := by
    simp only [T]
    ring
  rw [hT, coeff_X_pow_mul', ite_eq_right (by omega)]

/-- `1 - S` has constant coefficient `1`. -/
private theorem one_sub_S_split {R : Type*} [CommRing R] (y q h : R) (n : ℕ) :
    constantCoeff (1 - S y q h n) = ((1 : Rˣ) : R) := by
  have h0 : constantCoeff (S y q h n) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp only [S, map_sum]
    refine Finset.sum_eq_zero fun a ha => ?_
    exact coeff_zero_T y q h a (Finset.mem_Icc.mp ha).1
  simp [map_sub, h0]

/-- Coefficientwise, `F * (1 - S) = 1` up to `n`. -/
private theorem coeff_F_mul_one_sub_S {R : Type*} [CommRing R] (y q h : R) (n k : ℕ)
    (hk : k ≤ n) :
    coeff k (F y q h * (1 - S y q h n)) = (if k = 0 then 1 else 0) := by
  have hsub : F y q h * (1 - S y q h n) = F y q h - F y q h * S y q h n := by ring
  rw [hsub, map_sub, coeff_F_eq, coeff_F_mul_S y q h n k hk, add_sub_cancel_right]

private theorem assembly {R : Type*} [CommRing R] (y q h : R) (n : ℕ) :
    coeff n (F y q h) = coeff n (Rhs y q h n) := by
  have e : F y q h = (F y q h * (1 - S y q h n)) * Rhs y q h n := by
    have hR : (1 - S y q h n) * Rhs y q h n = 1 :=
      PowerSeries.mul_invOfUnit _ _ (one_sub_S_split y q h n)
    calc F y q h = F y q h * ((1 - S y q h n) * Rhs y q h n) := by rw [hR, mul_one]
      _ = (F y q h * (1 - S y q h n)) * Rhs y q h n := by ring
  rw [e, coeff_mul]
  have hvan : (∑ p ∈ antidiagonal n,
        coeff p.1 (F y q h * (1 - S y q h n)) * coeff p.2 (Rhs y q h n))
      = ∑ p ∈ antidiagonal n, (if p.1 = 0 then 1 else 0) * coeff p.2 (Rhs y q h n) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hle : p.1 ≤ n := by
      have hpm := Finset.mem_antidiagonal.mp hp
      omega
    rw [coeff_F_mul_one_sub_S y q h n p.1 hle]
  rw [hvan]
  have hrange : (∑ p ∈ antidiagonal n, (if p.1 = 0 then 1 else 0) * coeff p.2 (Rhs y q h n))
      = ∑ k ∈ Finset.range (n + 1),
        (if k = 0 then 1 else 0) * coeff (n - k) (Rhs y q h n) :=
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ n
  rw [hrange]
  simp_rw [boole_mul]
  rw [Finset.sum_ite_eq']
  simp

private theorem main {R : Type*} [CommRing R] (y q h : R) (n : ℕ) :
    coeff n (mk fun m => ∑ c : Composition m,
        y ^ c.length * q ^ symmetricPeakCount c.blocks * h ^ symmetricPeakHeightSum c.blocks :
      PowerSeries R) =
      coeff n (invOfUnit (1 - ∑ a ∈ Finset.Icc 1 n,
        X ^ a * C y * invOfUnit (1 - C (y ^ 2) * X ^ (2 * a + 1) * mk fun j =>
          q * h ^ (j + 1) - 1) 1) 1) :=
  assembly y q h n

end symmetricPeak_compositions_trivariate_genFun

open symmetricPeak_compositions_trivariate_genFun in
/-- **Trivariate generating function for symmetric peaks in compositions.** For a composition
$c$ write $\ell(c)$ for its number of parts, $\mathrm{sp}(c)$ for the number of symmetric peaks
and $\mathrm{hsp}(c)$ for the symmetric peak height sum of its sequence of parts. In the ring
$\mathbb{Z}[y, q, h][[x]]$ of formal power series in $x$ whose coefficients are polynomials in
$y, q, h$ with integer coefficients,
$$
\sum_{n \ge 0} \sum_{c \models n} x^n y^{\ell(c)} q^{\mathrm{sp}(c)} h^{\mathrm{hsp}(c)} =
\frac{1}{1 - \sum_{a \ge 1} \frac{x^a y}{1 - y^2 x^{2a+1} \left(\frac{qh}{1 - hx} -
\frac{1}{1 - x}\right)}},
$$
where $c \models n$ ranges over the compositions of $n$ and
$\frac{qh}{1 - hx} - \frac{1}{1 - x}$ stands for the series $\sum_{j \ge 0} (q h^{j+1} - 1) x^j$.
Precisely: for every $n \ge 0$ the coefficients of $x^n$ on the two sides agree when the sum
over $a$ is restricted to $1 \le a \le n$ (the terms with $a > n$ do not contribute to them).

Source: Walaa Asakly and Noor Kezil, *The Heights of Symmetric Peaks and the Depths of
Symmetric Valleys over Compositions of an Integer*, INTEGERS 26 (2026), Article A65,
Theorem 1 (`integers-2026-A65-thm-1`). -/
public theorem symmetricPeak_compositions_trivariate_genFun (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk fun m => ∑ c : Composition m,
        MvPolynomial.X (0 : Fin 3) ^ c.length * MvPolynomial.X 1 ^ symmetricPeakCount c.blocks *
          MvPolynomial.X 2 ^ symmetricPeakHeightSum c.blocks
            : PowerSeries (MvPolynomial (Fin 3) ℤ)) =
      PowerSeries.coeff n (PowerSeries.invOfUnit (1 - ∑ a ∈ Finset.Icc 1 n,
        X ^ a * PowerSeries.C (MvPolynomial.X 0) *
          PowerSeries.invOfUnit (1 - PowerSeries.C (MvPolynomial.X 0 ^ 2) * X ^ (2 * a + 1) *
            PowerSeries.mk fun j =>
              MvPolynomial.X 1 * MvPolynomial.X 2 ^ (j + 1) - 1) 1) 1)
    := by
  exact main _ _ _ _

end MetaMathlibExt
