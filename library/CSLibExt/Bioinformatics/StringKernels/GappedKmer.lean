/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.DeBruijn
public import Cslib.Algorithms.Lean.TimeM
public import MathlibExt.Analysis.InnerProductSpace.PositiveDefiniteKernel
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.OfFn

/-!
# Gapped `k`-mer kernel and its mismatch-profile formula

Ghandi, Lee, Mohammad-Noori and Beer (2014) compare sequences through *gapped `k`-mers*: words of
length `l` in which `k` positions are informative and the other `l - k` are gaps. The feature
vector `f(S)` of a sequence `S` counts, for each gapped `k`-mer, the windows of `l` consecutive
letters of `S` that match it, and the *gkm-kernel* `K` (`gkmKernel`) is the normalized inner
product of feature vectors. Two `l`-mers with `m` mismatches match `C(l - m, k)` gapped `k`-mers
in common, so the inner product is a double sum over pairs of windows, which groups by the number
of mismatches (the *mismatch profile*) and never enumerates the `C(l, k) b^k` features.

## Main definitions

* `GappedKmer α l k`: the gapped `k`-mers `(P, w)` of word length `l` over the alphabet `α`.
* `lmer l S i`: the `i`-th window of `S` (`DeBruijn.kmers l S`), as a word `Fin l → α`.
* `gkmFeature l k S`: the feature vector `f(S)`.
* `gkmKernel l k`: the gkm-kernel.

## Main results

* `gkmKernel_mismatch_profile`: the number of gapped `k`-mers, `K ∈ [0, 1]`, `K(S, S) = 1`
  exactly when `|S| ≥ l` (for `k ≤ l`), the coefficients `h_m = C(l - m, k)`, the mismatch-profile
  formula, positive definiteness, the cost of the double sum (one mismatch count per pair of
  windows, in Cslib's cost monad `TimeM`), the decrease of the coefficients, and the reduction to
  the `l`-spectrum kernel for `k = l`.

## Conventions

Positions are `0, …, l - 1` (`Fin l`) rather than `1, …, l`; the windows of `S` are
`DeBruijn.kmers l S`, of which there are `|S| + 1 - l` (none when `|S| < l`); the number of
mismatches of two `l`-mers is their Hamming distance (`hammingDist`); the kernel is real-valued,
with `x / 0 = 0`.

## Cost model

The double sum of `gkmKernel_mismatch_profile`, item 7, charges one unit for the mismatch count of
each pair of windows; reading the windows, comparing the count with `l - k`, additions and the
values `C(l - m, k)` are free. This is the unit in which the source counts the cost of the double
sum.

## References

* M. Ghandi, D. Lee, M. Mohammad-Noori and M. A. Beer, *Enhanced regulatory sequence prediction
  using gapped k-mer features*, PLoS Comput. Biol. 10 (2014), e1003711, Results, Eqs. (1)–(4).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.StringKernels

open Finset Cslib.Algorithms.Lean MathlibExt.Analysis.InnerProductSpace.PositiveDefiniteKernel
open Cslib.Bioinformatics.Assembly.DeBruijn (kmers)

variable {α : Type*}

-- A gapped `k`-mer of word length `l` over `α`: a set `P` of `k` informative positions among
-- `0, …, l - 1` and a letter `w p` for each `p ∈ P`; the other `l - k` positions are gaps.
structure GappedKmer (α : Type*) (l k : ℕ) where
  /-- The informative positions `P`. -/
  positions : Finset (Fin l)
  /-- There are `k` informative positions. -/
  card_positions : positions.card = k
  /-- The letter `w p` at each informative position `p`. -/
  letters : positions → α

namespace GappedKmer

variable {l k : ℕ}

-- A gapped `k`-mer is determined by its positions and its letters.
private theorem ext' {g g' : GappedKmer α l k} (h : g.positions = g'.positions)
    (hw : ∀ p (hp : p ∈ g.positions), g.letters ⟨p, hp⟩ = g'.letters ⟨p, h ▸ hp⟩) : g = g' := by
  obtain ⟨P, hP, w⟩ := g
  obtain ⟨P', hP', w'⟩ := g'
  dsimp only at h hw
  subst h
  congr
  funext p
  exact hw p.1 p.2

-- Gapped `k`-mers as a sigma type: a `k`-subset of the positions, then a letter for each.
def equivSigma (α : Type*) (l k : ℕ) :
    GappedKmer α l k ≃ Σ P : {P : Finset (Fin l) // P.card = k}, (P.1 → α) where
  toFun g := ⟨⟨g.positions, g.card_positions⟩, g.letters⟩
  invFun x := ⟨x.1.1, x.1.2, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype α] : Fintype (GappedKmer α l k) :=
  Fintype.ofEquiv _ (equivSigma α l k).symm

-- There are `C(l, k) b^k` gapped `k`-mers, `b = |α|`.
theorem card_eq [Fintype α] (l k : ℕ) :
    Fintype.card (GappedKmer α l k) = l.choose k * Fintype.card α ^ k := by
  classical
  rw [Fintype.card_congr (equivSigma α l k), Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_coe]
  rw [sum_congr rfl fun P _ => by rw [P.2], sum_const, card_univ, Fintype.card_finset_len,
    Fintype.card_fin, smul_eq_mul]

end GappedKmer

-- Each window of `kmers l S` has `l` letters.
theorem length_getElem_kmers (l : ℕ) (S : List α) (i : ℕ) (hi : i < (kmers l S).length) :
    (kmers l S)[i].length = l := by
  have hi' := hi
  simp only [kmers, List.length_map, List.length_range] at hi'
  simp only [kmers, List.getElem_map, List.getElem_range, List.length_take, List.length_drop]
  omega

-- The `i`-th window `uᵢ` of `S`, the `l`-mer `(kmers l S)[i]`, as a word `Fin l → α`.
def lmer (l : ℕ) (S : List α) (i : Fin (kmers l S).length) : Fin l → α :=
  fun j => (kmers l S)[i.1][j.1]'(by rw [length_getElem_kmers]; exact j.2)

theorem ofFn_lmer (l : ℕ) (S : List α) (i : Fin (kmers l S).length) :
    List.ofFn (lmer l S i) = (kmers l S)[i.1] := by
  apply List.ext_getElem
  · rw [List.length_ofFn, length_getElem_kmers]
  · intro j _ _
    simp [lmer]

theorem lmer_apply (l : ℕ) (S : List α) (i : Fin (kmers l S).length) (j : Fin l) :
    lmer l S i j = S[i.1 + j.1]'(by
      have hi := i.2
      have hj := j.2
      simp only [kmers, List.length_map, List.length_range] at hi
      omega) := by
  simp [lmer, kmers]

-- The feature `f_{(P, w)}(S)`: the number of windows of `S` whose restriction to `P` is `w`.
def gkmFeature [DecidableEq α] (l k : ℕ) (S : List α) (g : GappedKmer α l k) : ℕ :=
  #{i | ∀ p : g.positions, lmer l S i p = g.letters p}

/-- **Gapped k-mer kernel.** Fix a finite alphabet `α`, a word length `l` and a number `k` of
informative positions. A gapped `k`-mer `(P, w)` (`GappedKmer α l k`) is a set
`P ⊆ {0, …, l - 1}` of `k` informative positions with a letter `w p ∈ α` for each `p ∈ P`; the
other `l - k` positions are gaps. The windows `u₁, …, uₙ` of a sequence `S : List α` are its
`l`-mers in order of position (`DeBruijn.kmers l S`, `n = |S| + 1 - l` of them, none when
`|S| < l`), read as words `Fin l → α` (`lmer`). The feature vector `f(S)` (`gkmFeature l k S`)
gives each gapped `k`-mer `(P, w)` the number `f_{(P,w)}(S)` of windows `uᵢ` whose restriction
to `P` is `w`. With `⟨f(S₁), f(S₂)⟩ = ∑_{(P,w)} f_{(P,w)}(S₁) f_{(P,w)}(S₂)`, the sum over all
gapped `k`-mers, the gkm-kernel is the real number

`K(S₁, S₂) = ⟨f(S₁), f(S₂)⟩ / √(⟨f(S₁), f(S₁)⟩ ⟨f(S₂), f(S₂)⟩)`,

with the convention `x / 0 = 0`.

Source: M. Ghandi, D. Lee, M. Mohammad-Noori and M. A. Beer, *Enhanced regulatory sequence
prediction using gapped k-mer features*, PLoS Comput. Biol. 10 (2014), e1003711, Results: gapped
`k`-mers and the feature vector before Eq. (1), the windows after Eq. (2), and Eq. (1). -/
noncomputable def gkmKernel [Fintype α] [DecidableEq α] (l k : ℕ) (S₁ S₂ : List α) : ℝ :=
  (∑ g, gkmFeature l k S₁ g * gkmFeature l k S₂ g : ℕ) /
    √((∑ g, gkmFeature l k S₁ g * gkmFeature l k S₁ g : ℕ) *
      (∑ g, gkmFeature l k S₂ g * gkmFeature l k S₂ g : ℕ))

section Proofs

variable [DecidableEq α] {l k : ℕ}

-- Two words agree at `l - hammingDist u v` positions.
private theorem card_agree (u v : Fin l → α) : #{j | u j = v j} = l - hammingDist u v := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin l))) fun j => u j = v j
  simp only [card_univ, Fintype.card_fin] at h
  have hd : hammingDist u v = #{j | ¬u j = v j} := rfl
  omega

-- Two `l`-mers `u, v` match `C(l - m, k)` gapped `k`-mers in common, `m = hammingDist u v`.
private theorem card_matched_both [Fintype α] (u v : Fin l → α) :
    #{g : GappedKmer α l k |
        (∀ p : g.positions, u p = g.letters p) ∧ ∀ p : g.positions, v p = g.letters p} =
      (l - hammingDist u v).choose k := by
  rw [← card_agree, ← card_powersetCard]
  refine card_bij (fun g _ => g.positions) ?_ ?_ ?_
  · intro g hg
    simp only [mem_filter, mem_univ, true_and] at hg
    simp only [mem_powersetCard]
    refine ⟨fun p hp => ?_, g.card_positions⟩
    simp only [mem_filter, mem_univ, true_and]
    exact (hg.1 ⟨p, hp⟩).trans (hg.2 ⟨p, hp⟩).symm
  · intro g hg g' hg' h
    simp only [mem_filter, mem_univ, true_and] at hg hg'
    exact GappedKmer.ext' h fun p hp => (hg.1 ⟨p, hp⟩).symm.trans (hg'.1 ⟨p, h ▸ hp⟩)
  · intro P hP
    simp only [mem_powersetCard] at hP
    refine ⟨⟨P, hP.2, fun p => u p⟩, ?_, rfl⟩
    rw [mem_filter]
    refine ⟨mem_univ _, fun p => rfl, fun p => ?_⟩
    have := hP.1 p.2
    simp only [mem_filter, mem_univ, true_and] at this
    exact this.symm

-- The inner product of feature vectors is a double sum over pairs of windows.
private theorem inner_eq_sum_card [Fintype α] (l k : ℕ) (S₁ S₂ : List α) :
    ∑ g, gkmFeature l k S₁ g * gkmFeature l k S₂ g =
      ∑ i, ∑ j, #{g : GappedKmer α l k |
        (∀ p : g.positions, lmer l S₁ i p = g.letters p) ∧
          ∀ p : g.positions, lmer l S₂ j p = g.letters p} := by
  simp only [gkmFeature, card_filter, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  refine sum_congr rfl fun g _ => ?_
  rw [ite_zero_mul_ite_zero, mul_one]

-- The double sum of the coefficients `C(l - m, k)` over pairs of windows.
private theorem inner_eq_sum_choose [Fintype α] (l k : ℕ) (S₁ S₂ : List α) :
    ∑ g, gkmFeature l k S₁ g * gkmFeature l k S₂ g =
      ∑ i, ∑ j, (l - hammingDist (lmer l S₁ i) (lmer l S₂ j)).choose k := by
  rw [inner_eq_sum_card]
  simp_rw [card_matched_both]

-- The mismatch-profile formula.
private theorem inner_eq_mismatchProfile [Fintype α] (l k : ℕ) (S₁ S₂ : List α) :
    ∑ g, gkmFeature l k S₁ g * gkmFeature l k S₂ g =
      ∑ m ∈ range (l - k + 1), #{x : Fin (kmers l S₁).length × Fin (kmers l S₂).length |
        hammingDist (lmer l S₁ x.1) (lmer l S₂ x.2) = m} * (l - m).choose k := by
  rw [inner_eq_sum_choose, ← Fintype.sum_prod_type']
  have hmaps : ∀ x ∈ (univ : Finset (Fin (kmers l S₁).length × Fin (kmers l S₂).length)),
      hammingDist (lmer l S₁ x.1) (lmer l S₂ x.2) ∈ range (l + 1) := by
    intro x _
    have := hammingDist_le_card_fintype (x := lmer l S₁ x.1) (y := lmer l S₂ x.2)
    rw [Fintype.card_fin] at this
    exact mem_range.2 (Nat.lt_succ_of_le this)
  rw [← sum_fiberwise_of_maps_to hmaps]
  rw [sum_congr rfl fun m _ => sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]]
  simp only [sum_const, smul_eq_mul]
  symm
  apply sum_subset
  · intro m hm
    simp only [mem_range] at hm ⊢
    omega
  · intro m hm hm'
    simp only [mem_range] at hm hm'
    rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]

-- A fold that charges `t` and adds `c x` for each element.
private theorem foldlM_eq {β : Type*} (F : ℕ → β → TimeM ℕ ℕ) (c : β → ℕ) (t : ℕ)
    (hF : ∀ a x, F a x = ⟨a + c x, t⟩) (L : List β) (a : ℕ) :
    L.foldlM F a = ⟨a + (L.map c).sum, t * L.length⟩ := by
  induction L generalizing a with
  | nil => rfl
  | cons x L ih =>
    rw [List.foldlM_cons]
    ext
    · simp [hF, ih, add_assoc]
    · simp only [TimeM.time_bind, hF, ih, List.length_cons]
      ring

-- The double sum costs one operation per pair of windows.
private theorem timed_eq [Fintype α] (l k : ℕ) (S₁ S₂ : List α) :
    ((List.finRange (kmers l S₁).length).foldlM (fun acc i =>
        (List.finRange (kmers l S₂).length).foldlM (fun acc j => do
          TimeM.tick 1
          let m := hammingDist (lmer l S₁ i) (lmer l S₂ j)
          pure (if l - k < m then acc else acc + (l - m).choose k)) acc) 0 : TimeM ℕ ℕ) =
      ⟨∑ g, gkmFeature l k S₁ g * gkmFeature l k S₂ g,
        (kmers l S₁).length * (kmers l S₂).length⟩ := by
  have hinner : ∀ (i : Fin (kmers l S₁).length) (a : ℕ),
      ((List.finRange (kmers l S₂).length).foldlM (fun acc j => do
          TimeM.tick 1
          let m := hammingDist (lmer l S₁ i) (lmer l S₂ j)
          pure (if l - k < m then acc else acc + (l - m).choose k)) a : TimeM ℕ ℕ) =
        ⟨a + ∑ j, (l - hammingDist (lmer l S₁ i) (lmer l S₂ j)).choose k,
          (kmers l S₂).length⟩ := by
    intro i a
    rw [foldlM_eq _ (fun j => (l - hammingDist (lmer l S₁ i) (lmer l S₂ j)).choose k) 1,
      Fin.sum_univ_def, List.length_finRange, one_mul]
    intro a j
    have hm := hammingDist_le_card_fintype (x := lmer l S₁ i) (y := lmer l S₂ j)
    rw [Fintype.card_fin] at hm
    ext
    · simp only [TimeM.ret_bind, TimeM.ret_pure]
      split_ifs with h
      · rw [Nat.choose_eq_zero_of_lt (by omega), add_zero]
      · rfl
    · simp
  rw [foldlM_eq _ (fun i => ∑ j, (l - hammingDist (lmer l S₁ i) (lmer l S₂ j)).choose k)
    (kmers l S₂).length fun a i => hinner i a, ← Fin.sum_univ_def, List.length_finRange, zero_add,
    inner_eq_sum_choose, mul_comm]

-- `K ∈ [0, 1]`, by the Cauchy–Schwarz inequality.
private theorem gkmKernel_mem_Icc [Fintype α] (l k : ℕ) (S₁ S₂ : List α) :
    gkmKernel l k S₁ S₂ ∈ Set.Icc (0 : ℝ) 1 := by
  unfold gkmKernel
  set f₁ := gkmFeature l k S₁
  set f₂ := gkmFeature l k S₂
  have hcs : (∑ g, f₁ g * f₂ g) ^ 2 ≤ (∑ g, f₁ g * f₁ g) * ∑ g, f₂ g * f₂ g := by
    simpa only [sq] using sum_mul_sq_le_sq_mul_sq univ f₁ f₂
  have hcs' : ((∑ g, f₁ g * f₂ g : ℕ) : ℝ) ^ 2 ≤
      ((∑ g, f₁ g * f₁ g : ℕ) : ℝ) * ((∑ g, f₂ g * f₂ g : ℕ) : ℝ) := by
    exact_mod_cast hcs
  have hle := (Real.le_sqrt (by positivity) (by positivity)).2 hcs'
  exact ⟨div_nonneg (by positivity) (Real.sqrt_nonneg _),
    div_le_one_of_le₀ hle (Real.sqrt_nonneg _)⟩

-- The feature vector is nonzero exactly when `S` has a window (for `k ≤ l`).
private theorem inner_self_pos_iff [Fintype α] (hkl : k ≤ l) (S : List α) :
    0 < ∑ g, gkmFeature l k S g * gkmFeature l k S g ↔ l ≤ S.length := by
  constructor
  · intro h
    by_contra hlt
    have h0 : ∀ g, gkmFeature l k S g = 0 := by
      intro g
      refine card_eq_zero.2 (eq_empty_of_forall_notMem fun i _ => ?_)
      have hi := i.2
      simp only [kmers, List.length_map, List.length_range] at hi
      omega
    simp [h0] at h
  · intro h
    rw [inner_eq_sum_choose]
    have hn : 0 < (kmers l S).length := by
      simp only [kmers, List.length_map, List.length_range]
      omega
    let i₀ : Fin (kmers l S).length := ⟨0, hn⟩
    calc 0 < (l - hammingDist (lmer l S i₀) (lmer l S i₀)).choose k := by
          rw [hammingDist_self, Nat.sub_zero]
          exact Nat.choose_pos hkl
      _ ≤ ∑ j, (l - hammingDist (lmer l S i₀) (lmer l S j)).choose k :=
          single_le_sum (f := fun j => (l - hammingDist (lmer l S i₀) (lmer l S j)).choose k)
            (fun _ _ => Nat.zero_le _) (mem_univ i₀)
      _ ≤ ∑ i, ∑ j, (l - hammingDist (lmer l S i) (lmer l S j)).choose k :=
          single_le_sum (f := fun i => ∑ j, (l - hammingDist (lmer l S i) (lmer l S j)).choose k)
            (fun _ _ => Nat.zero_le _) (mem_univ i₀)

-- `K(S, S) = 1` exactly when `S` has a window (for `k ≤ l`).
private theorem gkmKernel_self_eq_one_iff [Fintype α] (hkl : k ≤ l) (S : List α) :
    gkmKernel l k S S = 1 ↔ l ≤ S.length := by
  rw [← inner_self_pos_iff hkl]
  unfold gkmKernel
  rw [Real.sqrt_mul_self (Nat.cast_nonneg _)]
  constructor
  · intro h
    by_contra ha
    rw [Nat.pos_iff_ne_zero, not_not] at ha
    rw [ha] at h
    simp at h
  · intro ha
    exact div_self (Nat.cast_ne_zero.2 ha.ne')

-- The kernel is the inner product of the normalized feature vectors.
private noncomputable def normalizedFeature [Fintype α] (l k : ℕ) (S : List α) :
    EuclideanSpace ℝ (GappedKmer α l k) :=
  (√((∑ g, gkmFeature l k S g * gkmFeature l k S g : ℕ) : ℝ))⁻¹ •
    WithLp.toLp 2 fun g => (gkmFeature l k S g : ℝ)

private theorem gkmKernel_eq_inner [Fintype α] (l k : ℕ) (S₁ S₂ : List α) :
    gkmKernel l k S₁ S₂ = inner ℝ (normalizedFeature l k S₁) (normalizedFeature l k S₂) := by
  simp only [normalizedFeature, real_inner_smul_left, real_inner_smul_right,
    EuclideanSpace.inner_toLp_toLp, gkmKernel]
  rw [Real.sqrt_mul (Nat.cast_nonneg _), div_eq_mul_inv, mul_inv]
  simp only [dotProduct, star_trivial, Nat.cast_sum, Nat.cast_mul]
  rw [sum_congr rfl fun g _ => mul_comm (gkmFeature l k S₂ g : ℝ) (gkmFeature l k S₁ g : ℝ)]
  ring

-- For `k = l` a gapped `l`-mer is a word: its positions are all of `Fin l`.
omit [DecidableEq α] in
private theorem positions_eq_univ (g : GappedKmer α l l) : g.positions = univ :=
  eq_univ_of_card _ (by rw [g.card_positions, Fintype.card_fin])

omit [DecidableEq α] in
private def equivWord (l : ℕ) : GappedKmer α l l ≃ (Fin l → α) where
  toFun g j := g.letters ⟨j, by rw [positions_eq_univ g]; exact mem_univ j⟩
  invFun s := ⟨univ, by rw [card_univ, Fintype.card_fin], fun p => s p⟩
  left_inv g := GappedKmer.ext' (positions_eq_univ g).symm fun _ _ => rfl
  right_inv _ := rfl

private theorem gkmFeature_equivWord_symm (l : ℕ) (S : List α) (s : Fin l → α) :
    gkmFeature l l S ((equivWord l).symm s) = (kmers l S).count (List.ofFn s) := by
  rw [List.count_eq_countP]
  conv_rhs => rw [← List.ofFn_getElem (xs := kmers l S)]
  rw [List.countP_ofFn]
  refine congrArg card (filter_congr fun i _ => ?_)
  rw [beq_iff_eq, ← ofFn_lmer, List.ofFn_inj, funext_iff]
  exact ⟨fun h j => h ⟨j, mem_univ j⟩, fun h p => h p⟩

-- For `k = l` the kernel is the normalized `l`-spectrum kernel.
private theorem gkmKernel_eq_spectrum [Fintype α] (l : ℕ) (S₁ S₂ : List α) :
    gkmKernel l l S₁ S₂ =
      ((∑ s : Fin l → α, (kmers l S₁).count (List.ofFn s) *
          (kmers l S₂).count (List.ofFn s) : ℕ) : ℝ) /
        √(((∑ s : Fin l → α, (kmers l S₁).count (List.ofFn s) *
            (kmers l S₁).count (List.ofFn s) : ℕ) : ℝ) *
          ((∑ s : Fin l → α, (kmers l S₂).count (List.ofFn s) *
            (kmers l S₂).count (List.ofFn s) : ℕ) : ℝ)) := by
  unfold gkmKernel
  simp only [← Equiv.sum_comp (equivWord (α := α) l).symm, gkmFeature_equivWord_symm]

-- The coefficients `C(l - m, k)` decrease strictly while `l - m ≥ k - 1`.
omit [DecidableEq α] in
private theorem choose_strictAntiOn (hk : 1 ≤ k) (hkl : k ≤ l) :
    StrictAntiOn (fun m => (l - m).choose k) (Set.Iic (l - k + 1)) := by
  intro m hm m' hm' hlt
  simp only [Set.mem_Iic] at hm hm'
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h1 : (l - m').choose (k' + 1) < (l - m' + 1).choose (k' + 1) := by
    rw [Nat.choose_succ_succ']
    have : 0 < (l - m').choose k' := Nat.choose_pos (by omega)
    omega
  exact lt_of_lt_of_le h1 (Nat.choose_le_choose _ (by omega))

end Proofs

/-- **Mismatch-profile formula and properties of the gapped k-mer kernel.** Let `α` be a finite
alphabet with `b` letters, `l` a word length and `k` a number of informative positions; let
`K = gkmKernel l k` be the gkm-kernel and `f(S) = gkmFeature l k S` the feature vector of a
sequence `S`; and for sequences `S₁, S₂` let `uᵢ = lmer l S₁ i` (`i < n₁ = |S₁| + 1 - l`) and
`vⱼ = lmer l S₂ j` (`j < n₂ = |S₂| + 1 - l`) be their windows. The number of mismatches of two
`l`-mers is their Hamming distance, and division follows the convention `x / 0 = 0`. Then:

1. there are `C(l, k) b^k` gapped `k`-mers;
2. `0 ≤ K(S₁, S₂) ≤ 1` for all sequences `S₁, S₂`;
3. if `k ≤ l`, then `K(S, S) = 1` if and only if `S` has at least `l` letters;
4. two `l`-mers `u, v : Fin l → α` with exactly `m` mismatches match exactly `C(l - m, k)`
   gapped `k`-mers in common (the `(P, w)` with `u` and `v` both restricting to `w` on `P`), and
   `C(l - m, k) = 0` when `l - m < k`;
5. the mismatch-profile formula: for all sequences `S₁, S₂`,
   `⟨f(S₁), f(S₂)⟩ = ∑ᵢ ∑ⱼ h(uᵢ, vⱼ) = ∑_{m=0}^{l-k} N_m(S₁, S₂) C(l - m, k)`, where
   `h(uᵢ, vⱼ)` is the number of gapped `k`-mers matched by both `uᵢ` and `vⱼ`, and the mismatch
   profile `N_m(S₁, S₂)` is the number of pairs `(i, j)` whose windows have exactly `m`
   mismatches;
6. `K` is a positive-definite kernel (`IsPosDefKernel`): each of its kernel matrices is positive
   semidefinite;
7. evaluation needs only the pairs of windows: charging one operation for the mismatch count of
   each pair `(i, j)` and nothing for the rest (reading windows, comparing the count `m` with
   `l - k`, additions, the values `C(l - m, k)`), the computation in Cslib's cost monad `TimeM`
   that runs over all pairs, skips those with more than `l - k` mismatches and adds
   `C(l - m, k)` for the others returns `⟨f(S₁), f(S₂)⟩` with exactly `n₁ n₂` operations; and a
   pair with `m` mismatches, `l - k < m ≤ l`, contributes `C(l - m, k) = 0`;
8. the coefficients decrease in `m`: `m ↦ C(l - m, k)` is antitone, and strictly decreasing on
   `0 ≤ m ≤ l - k + 1` when `1 ≤ k ≤ l`; and `C(l - m, k) > 0` for `m ≤ l - k` when `k ≤ l`;
9. for `k = l`, the coefficients are `C(l, l) = 1` and `C(l - m, l) = 0` for `1 ≤ m ≤ l`, and
   the kernel `gkmKernel l l` is the normalized contiguous `l`-spectrum kernel:
   `gkmKernel l l S₁ S₂ = ⟨Φ(S₁), Φ(S₂)⟩ / √(⟨Φ(S₁), Φ(S₁)⟩ ⟨Φ(S₂), Φ(S₂)⟩)` for all sequences
   `S₁, S₂`, where `Φ(S)` gives each word `s ∈ α^l` its number of occurrences among the windows
   of `S` and the inner products sum over all `s ∈ α^l`; both sides divide with `x / 0 = 0`, so
   both are `0` when `S₁` or `S₂` has fewer than `l` letters.

Source: M. Ghandi, D. Lee, M. Mohammad-Noori and M. A. Beer, *Enhanced regulatory sequence
prediction using gapped k-mer features*, PLoS Comput. Biol. 10 (2014), e1003711, Results: the
number of gapped `k`-mers before Eq. (1) (item 1, for DNA), Eq. (1) and the sentence after it
(item 2, and `K(S, S) = 1`), Eqs. (2)–(4) (items 4 and 5), and the `O(N² L²)` operations of
mismatch counting for `N` sequences of average length `L` in the second paragraph after Eq. (4)
(the unit of item 7). The equivalence in item 3, the cost model of item 7 and items 6, 8 and 9 are
not in the source. -/
theorem gkmKernel_mismatch_profile [Fintype α] [DecidableEq α] (l k : ℕ) :
    Fintype.card (GappedKmer α l k) = l.choose k * Fintype.card α ^ k ∧
    (∀ S₁ S₂ : List α, gkmKernel l k S₁ S₂ ∈ Set.Icc (0 : ℝ) 1) ∧
    (k ≤ l → ∀ S : List α, gkmKernel l k S S = 1 ↔ l ≤ S.length) ∧
    ((∀ (m : ℕ) (u v : Fin l → α), hammingDist u v = m →
        #{g : GappedKmer α l k |
          (∀ p : g.positions, u p = g.letters p) ∧ ∀ p : g.positions, v p = g.letters p} =
          (l - m).choose k) ∧
      ∀ m, l - m < k → (l - m).choose k = 0) ∧
    (∀ S₁ S₂ : List α,
      ∑ g, gkmFeature l k S₁ g * gkmFeature l k S₂ g =
          ∑ i, ∑ j, #{g : GappedKmer α l k |
            (∀ p : g.positions, lmer l S₁ i p = g.letters p) ∧
              ∀ p : g.positions, lmer l S₂ j p = g.letters p} ∧
        ∑ g, gkmFeature l k S₁ g * gkmFeature l k S₂ g =
          ∑ m ∈ range (l - k + 1), #{x : Fin (kmers l S₁).length × Fin (kmers l S₂).length |
            hammingDist (lmer l S₁ x.1) (lmer l S₂ x.2) = m} * (l - m).choose k) ∧
    IsPosDefKernel (gkmKernel (α := α) l k) ∧
    ((∀ S₁ S₂ : List α,
        ((List.finRange (kmers l S₁).length).foldlM (fun acc i =>
            (List.finRange (kmers l S₂).length).foldlM (fun acc j => do
              TimeM.tick 1
              let m := hammingDist (lmer l S₁ i) (lmer l S₂ j)
              pure (if l - k < m then acc else acc + (l - m).choose k)) acc) 0 : TimeM ℕ ℕ) =
          ⟨∑ g, gkmFeature l k S₁ g * gkmFeature l k S₂ g,
            (kmers l S₁).length * (kmers l S₂).length⟩) ∧
      ∀ m, l - k < m → m ≤ l → (l - m).choose k = 0) ∧
    (Antitone (fun m => (l - m).choose k) ∧
      (1 ≤ k → k ≤ l → StrictAntiOn (fun m => (l - m).choose k) (Set.Iic (l - k + 1))) ∧
      (k ≤ l → ∀ m ≤ l - k, 0 < (l - m).choose k)) ∧
    l.choose l = 1 ∧ (∀ m, 1 ≤ m → m ≤ l → (l - m).choose l = 0) ∧
    ∀ S₁ S₂ : List α, gkmKernel l l S₁ S₂ =
      ((∑ s : Fin l → α, (kmers l S₁).count (List.ofFn s) *
          (kmers l S₂).count (List.ofFn s) : ℕ) : ℝ) /
        √(((∑ s : Fin l → α, (kmers l S₁).count (List.ofFn s) *
            (kmers l S₁).count (List.ofFn s) : ℕ) : ℝ) *
          ((∑ s : Fin l → α, (kmers l S₂).count (List.ofFn s) *
            (kmers l S₂).count (List.ofFn s) : ℕ) : ℝ)) :=
  ⟨GappedKmer.card_eq l k, gkmKernel_mem_Icc l k, fun hkl S => gkmKernel_self_eq_one_iff hkl S,
    ⟨fun m u v hm => hm ▸ card_matched_both u v, fun _ h => Nat.choose_eq_zero_of_lt h⟩,
    fun S₁ S₂ => ⟨inner_eq_sum_card l k S₁ S₂, inner_eq_mismatchProfile l k S₁ S₂⟩,
    isPosDefKernel_of_eq_inner (normalizedFeature l k) (gkmKernel_eq_inner l k),
    ⟨timed_eq l k, fun m h1 h2 => Nat.choose_eq_zero_of_lt (by omega)⟩,
    ⟨fun _ _ h => Nat.choose_le_choose _ (Nat.sub_le_sub_left h l), choose_strictAntiOn,
      fun hkl m hm => Nat.choose_pos (by omega)⟩,
    Nat.choose_self l, fun m h1 h2 => Nat.choose_eq_zero_of_lt (by omega),
    gkmKernel_eq_spectrum l⟩

end Cslib.Bioinformatics.StringKernels
