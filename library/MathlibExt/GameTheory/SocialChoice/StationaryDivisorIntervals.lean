/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SocialChoice.StationaryDivisorMethods
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi

/-!
# Outputs of stationary divisor methods form intervals in δ

For an apportionment instance and `0 ≤ δ₁ < δ₂ ≤ 1`, a seat vector in the outputs of the
`δ₁`- and `δ₂`-divisor methods is in the output of the `δ`-divisor method for every
`δ ∈ [δ₁, δ₂]`. Consequently the breaking points of the instance are finitely many, and each
maximum in their recursive definition is attained
(`divisorMethod_intervals_and_breakingPoints_finite`).

## Implementation notes

The proof takes, for each of the finitely many seat vectors `x` with `H` seats, the set of
`δ ∈ [0, 1]` at which `x` is an output. By the first part it is an interval, so the output is the
same between consecutive ends of these intervals, and the next breaking point after `τ < 1` is
the least such end above `τ`, or `1`.

## References

* For `divisorMethod_intervals_and_breakingPoints_finite`, as credited on the repository page
  `graph/roadmap/GameTheory/cooperative-games/fair-division-of-indivisible-goods/`
  `stationary-divisor-methods/stationary-divisor-outputs-are-intervals-in-delta.md`:
  [J. Cembrano, J. Correa, U. Schmidt-Kraepelin, A. Tsigonias-Dimitriadis and V. Verdugo, *New
  Combinatorial Insights for Monotone Apportionment*][cembrano2025monotone] (Observation 1 and its
  proof) (not read; unverified).
-/

public section

namespace MathlibExt.GameTheory.SocialChoice.StationaryDivisorMethods

open Finset

variable {ι : Type*} [Fintype ι]

-- The first part: an output at `δ₁` and at `δ₂` is an output at every `δ ∈ [δ₁, δ₂]`.
private theorem mem_divisorMethod_of_mem_Icc (I : Instance ι) {δ₁ δ₂ δ : ℝ} (h0 : 0 ≤ δ₁)
    (h12 : δ₁ < δ₂) (h1 : δ₂ ≤ 1) {x : ι → ℕ} (hx₁ : x ∈ divisorMethod I δ₁)
    (hx₂ : x ∈ divisorMethod I δ₂) (hδ : δ ∈ Set.Icc δ₁ δ₂) : x ∈ divisorMethod I δ := by
  -- Membership in the `δ`-rounding of a positive number, for `δ ∈ [0, 1]`.
  have hround : ∀ {d r : ℝ}, 0 ≤ d → d ≤ 1 → 0 < r → ∀ t : ℕ,
      t ∈ rounding d r ↔ (t : ℝ) - 1 + d ≤ r ∧ r ≤ t + d := fun hd0 hd1 hr t =>
    (((divisorMethod_eq_apportionmentSet I hd0 hd1).2.2.2.1 _ hr).1 t).1
  obtain ⟨hsum, μ₁, hμ₁, h₁⟩ := hx₁
  obtain ⟨-, μ₂, hμ₂, h₂⟩ := hx₂
  have hd : 0 < δ₂ - δ₁ := sub_pos.mpr h12
  set s := (δ - δ₁) / (δ₂ - δ₁) with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith [hδ.1]) hd.le
  have hs1 : s ≤ 1 := (div_le_one hd).mpr (by linarith [hδ.2])
  have hδs : δ = (1 - s) * δ₁ + s * δ₂ := by
    rw [hs]
    field_simp
    ring
  have hμ : 0 < (1 - s) * μ₁ + s * μ₂ := by
    rcases eq_or_lt_of_le hs1 with h | h
    · rw [h]; linarith
    · nlinarith
  refine ⟨hsum, (1 - s) * μ₁ + s * μ₂, hμ, fun i => ?_⟩
  have hp : (0 : ℝ) < I.p i := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos (I.one_le_p i)
  have r₁ := (hround h0 (h12.le.trans h1) (mul_pos hμ₁ hp) (x i)).mp (h₁ i)
  have r₂ := (hround (h0.trans h12.le) h1 (mul_pos hμ₂ hp) (x i)).mp (h₂ i)
  have a₁ := mul_le_mul_of_nonneg_left r₁.1 (sub_nonneg.mpr hs1)
  have a₂ := mul_le_mul_of_nonneg_left r₂.1 hs0
  have b₁ := mul_le_mul_of_nonneg_left r₁.2 (sub_nonneg.mpr hs1)
  have b₂ := mul_le_mul_of_nonneg_left r₂.2 hs0
  refine (hround (h0.trans hδ.1) (hδ.2.trans h1) (mul_pos hμ hp)
    (x i)).mpr ⟨?_, ?_⟩
  · rw [hδs]; nlinarith
  · rw [hδs]; nlinarith

open Classical in
-- The seat vectors with `H` seats in all.
private noncomputable def seatVectors (I : Instance ι) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (I.H + 1)).filter fun x => ∑ i, x i = I.H

-- The `δ ∈ [0, 1]` at which `x` is an output.
private def window (I : Instance ι) (x : ι → ℕ) : Set ℝ :=
  {δ | δ ∈ Set.Icc 0 1 ∧ x ∈ divisorMethod I δ}

open Classical in
-- The ends of the windows of the seat vectors with `H` seats.
private noncomputable def ends (I : Instance ι) : Finset ℝ :=
  (seatVectors I).image (fun x => sInf (window I x)) ∪
    (seatVectors I).image (fun x => sSup (window I x))

open Classical in
-- The least end above `τ`, or `1`.
private noncomputable def nextPoint (I : Instance ι) (τ : ℝ) : ℝ :=
  ((ends I).filter (fun e => τ < e) ∪ {1}).min' ⟨1, by simp⟩

private theorem mem_seatVectors {I : Instance ι} {δ : ℝ} {x : ι → ℕ}
    (hx : x ∈ divisorMethod I δ) : x ∈ seatVectors I := by
  classical
  unfold seatVectors
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun i => ?_, hx.1⟩
  rw [Finset.mem_range, Nat.lt_succ_iff, ← hx.1]
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (x j)) (Finset.mem_univ i)

private theorem window_bddAbove (I : Instance ι) (x : ι → ℕ) : BddAbove (window I x) :=
  ⟨1, fun _ hd => hd.1.2⟩

private theorem window_bddBelow (I : Instance ι) (x : ι → ℕ) : BddBelow (window I x) :=
  ⟨0, fun _ hd => hd.1.1⟩

-- Windows are intervals.
private theorem mem_window_of_mem_Icc {I : Instance ι} {x : ι → ℕ} {d₁ d₂ d : ℝ}
    (h₁ : d₁ ∈ window I x) (h₂ : d₂ ∈ window I x) (h12 : d₁ < d₂) (hd : d ∈ Set.Icc d₁ d₂) :
    x ∈ divisorMethod I d :=
  mem_divisorMethod_of_mem_Icc I h₁.1.1 h12 h₂.1.2 h₁.2 h₂.2 hd

private theorem nextPoint_le_one (I : Instance ι) (τ : ℝ) : nextPoint I τ ≤ 1 := by
  classical
  unfold nextPoint
  exact Finset.min'_le _ _ (by simp)

private theorem nextPoint_cases (I : Instance ι) (τ : ℝ) :
    nextPoint I τ = 1 ∨ (nextPoint I τ ∈ ends I ∧ τ < nextPoint I τ) := by
  classical
  have h := Finset.min'_mem ((ends I).filter (fun e => τ < e) ∪ {1}) ⟨1, by simp⟩
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at h
  unfold nextPoint
  convert h.symm using 2

private theorem lt_nextPoint (I : Instance ι) {τ : ℝ} (hτ : τ < 1) : τ < nextPoint I τ := by
  rcases nextPoint_cases I τ with h | h
  · rw [h]; exact hτ
  · exact h.2

private theorem nextPoint_le (I : Instance ι) {τ e : ℝ} (he : e ∈ ends I) (hτe : τ < e) :
    nextPoint I τ ≤ e := by
  classical
  unfold nextPoint
  exact Finset.min'_le _ _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hτe⟩))

-- Between `τ ≥ 0` and the next end, the output does not change.
private theorem divisorMethod_eq_of_mem_Ioo (I : Instance ι) {τ : ℝ} (hτ : 0 ≤ τ) {δa δb : ℝ}
    (ha : δa ∈ Set.Ioo τ (nextPoint I τ)) (hb : δb ∈ Set.Ioo τ (nextPoint I τ)) :
    divisorMethod I δa = divisorMethod I δb := by
  have key : ∀ δa δb, δa ∈ Set.Ioo τ (nextPoint I τ) → δb ∈ Set.Ioo τ (nextPoint I τ) →
      ∀ x, x ∈ divisorMethod I δa → x ∈ divisorMethod I δb := by
    intro δa δb ha hb x hxa
    by_contra hxb
    have hle := nextPoint_le_one I τ
    have haW : δa ∈ window I x := ⟨⟨by linarith [ha.1], by linarith [ha.2]⟩, hxa⟩
    have hS := mem_seatVectors hxa
    rcases lt_trichotomy δa δb with hab | rfl | hba
    · have h1 : δa ≤ sSup (window I x) := le_csSup (window_bddAbove I x) haW
      have h2 : sSup (window I x) ≤ δb := csSup_le ⟨δa, haW⟩ fun d hd => le_of_not_gt fun hlt =>
        hxb (mem_window_of_mem_Icc haW hd (hab.trans hlt) ⟨hab.le, hlt.le⟩)
      have hmem : sSup (window I x) ∈ ends I :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hS, rfl⟩)
      have := nextPoint_le I (τ := τ) hmem (by linarith [ha.1])
      linarith [hb.2]
    · exact hxb hxa
    · have h1 : sInf (window I x) ≤ δa := csInf_le (window_bddBelow I x) haW
      have h2 : δb ≤ sInf (window I x) := le_csInf ⟨δa, haW⟩ fun d hd => le_of_not_gt fun hlt =>
        hxb (mem_window_of_mem_Icc hd haW (hlt.trans hba) ⟨hlt.le, hba.le⟩)
      have hmem : sInf (window I x) ∈ ends I :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hS, rfl⟩)
      have := nextPoint_le I (τ := τ) hmem (by linarith [hb.1])
      linarith [ha.2]
  ext x
  exact ⟨key δa δb ha hb x, key δb δa hb ha x⟩

-- The next end is the greatest `δ ∈ (τ, 1]` such that the output is the same on `(τ, δ)`.
private theorem isGreatest_nextPoint (I : Instance ι) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    IsGreatest {δ | δ ∈ Set.Ioc τ 1 ∧ ∀ δ₁ ∈ Set.Ioo τ δ, ∀ δ₂ ∈ Set.Ioo τ δ,
      divisorMethod I δ₁ = divisorMethod I δ₂} (nextPoint I τ) := by
  refine ⟨⟨⟨lt_nextPoint I hτ1, nextPoint_le_one I τ⟩, fun δ₁ h₁ δ₂ h₂ =>
    divisorMethod_eq_of_mem_Ioo I hτ0 h₁ h₂⟩, ?_⟩
  rintro δ ⟨⟨hτδ, hδ1⟩, hconst⟩
  by_contra hlt
  push Not at hlt
  set e := nextPoint I τ with he
  -- An output at one point of `(τ, δ)` and not at another contradicts `hconst`.
  have clash : ∀ x : ι → ℕ, ∀ d₁ ∈ Set.Ioo τ δ, ∀ d₂ ∈ Set.Ioo τ δ, d₂ ∈ Set.Icc (0 : ℝ) 1 →
      d₁ ∈ window I x → d₂ ∉ window I x → False := by
    intro x d₁ h₁ d₂ h₂ hd₂ hw₁ hw₂
    have := hconst d₁ h₁ d₂ h₂
    exact hw₂ ⟨hd₂, this ▸ hw₁.2⟩
  have hτe : τ < e := lt_nextPoint I hτ1
  have he1 : e ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, nextPoint_le_one I τ⟩
  have hemem : e ∈ ends I := by
    rcases nextPoint_cases I τ with h | h
    · rw [← he] at h; linarith
    · exact h.1
  unfold ends at hemem
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hemem
  rcases hemem with ⟨x, -, hx⟩ | ⟨x, -, hx⟩
  · -- `e` is the lower end of the window of `x`.
    have hne : (window I x).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h, Real.sInf_empty] at hx
      linarith
    by_cases hew : e ∈ window I x
    · refine clash x e ⟨hτe, hlt⟩ ((τ + e) / 2) ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith [he1.2]⟩ hew fun hw => ?_
      have := csInf_le (window_bddBelow I x) hw
      linarith
    · obtain ⟨d, hd, hdδ⟩ := exists_lt_of_csInf_lt hne (hx.symm ▸ hlt : sInf (window I x) < δ)
      have hed : e < d := lt_of_le_of_ne (hx ▸ csInf_le (window_bddBelow I x) hd)
        fun h => hew (h ▸ hd)
      exact clash x d ⟨by linarith, hdδ⟩ e ⟨hτe, hlt⟩ he1 hd hew
  · -- `e` is the upper end of the window of `x`.
    have hne : (window I x).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h, Real.sSup_empty] at hx
      linarith
    by_cases hew : e ∈ window I x
    · refine clash x e ⟨hτe, hlt⟩ ((e + δ) / 2) ⟨by linarith, by linarith⟩
        ⟨by linarith [he1.1], by linarith⟩ hew fun hw => ?_
      have := le_csSup (window_bddAbove I x) hw
      linarith
    · obtain ⟨d, hd, hτd⟩ := exists_lt_of_lt_csSup hne (hx.symm ▸ hτe : τ < sSup (window I x))
      have hde : d < e := lt_of_le_of_ne (hx ▸ le_csSup (window_bddAbove I x) hd)
        fun h => hew (h ▸ hd)
      exact clash x d ⟨hτd, by linarith⟩ e ⟨hτe, hlt⟩ he1 hd hew

-- The candidate sequence of breaking points: `0`, then the next end while below `1`.
private noncomputable def candidateSeq (I : Instance ι) : ℕ → ℝ
  | 0 => 0
  | k + 1 => if candidateSeq I k < 1 then nextPoint I (candidateSeq I k) else 1

private theorem candidateSeq_mem_Icc (I : Instance ι) (k : ℕ) :
    candidateSeq I k ∈ Set.Icc (0 : ℝ) 1 := by
  induction k with
  | zero => simp [candidateSeq]
  | succ k ih =>
    rw [candidateSeq]
    split_ifs with h
    · exact ⟨ih.1.trans (lt_nextPoint I h).le, nextPoint_le_one I _⟩
    · simp

private theorem exists_candidateSeq_eq_one (I : Instance ι) : ∃ k, candidateSeq I k = 1 := by
  by_contra h
  push Not at h
  have hlt : ∀ k, candidateSeq I k < 1 := fun k =>
    lt_of_le_of_ne (candidateSeq_mem_Icc I k).2 (h k)
  have hsucc : ∀ k, candidateSeq I (k + 1) = nextPoint I (candidateSeq I k) := fun k => by
    simp only [candidateSeq, hlt k, ↓reduceIte]
  have hmono : StrictMono fun k => candidateSeq I (k + 1) := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    rw [hsucc (k + 1)]
    exact lt_nextPoint I (hlt (k + 1))
  have hmem : Set.range (fun k => candidateSeq I (k + 1)) ⊆ (ends I : Set ℝ) := by
    rintro _ ⟨k, rfl⟩
    rcases nextPoint_cases I (candidateSeq I k) with h1 | h1
    · exact absurd (hsucc k ▸ h1) (h (k + 1))
    · simp only [hsucc k]
      exact h1.1
  exact Set.infinite_range_of_injective hmono.injective ((ends I).finite_toSet.subset hmem)

/-- **Outputs of stationary divisor methods form intervals in δ.** Let $(p, H)$ be an
apportionment instance and $0 \le \delta_1 < \delta_2 \le 1$. If
$x \in f(p, H; \delta_1) \cap f(p, H; \delta_2)$, then $x \in f(p, H; \delta)$ for every
$\delta \in [\delta_1, \delta_2]$. Consequently the breaking points of $(p, H)$ are finitely many,
and each maximum in their definition is attained.

Here $f(p, H; \delta)$ is the output of the $\delta$-divisor method, and that each maximum in the
definition of the breaking points is attained means that a finite sequence following their
recursion exists and reaches $1$.

Source: as stated on the repository page
`graph/roadmap/GameTheory/cooperative-games/fair-division-of-indivisible-goods/`
`stationary-divisor-methods/stationary-divisor-outputs-are-intervals-in-delta.md`, which credits
[J. Cembrano, J. Correa, U. Schmidt-Kraepelin, A. Tsigonias-Dimitriadis and V. Verdugo, *New
Combinatorial Insights for Monotone Apportionment*][cembrano2025monotone] (Observation 1 and its
proof) (not read; unverified). -/
theorem divisorMethod_intervals_and_breakingPoints_finite (I : Instance ι) {δ₁ δ₂ : ℝ}
    (h0 : 0 ≤ δ₁) (h12 : δ₁ < δ₂) (h1 : δ₂ ≤ 1) :
    (∀ x ∈ divisorMethod I δ₁ ∩ divisorMethod I δ₂, ∀ δ ∈ Set.Icc δ₁ δ₂,
      x ∈ divisorMethod I δ) ∧
    (breakingPoints I).Finite ∧ ∃ (r : ℕ) (σ : ℕ → ℝ), IsBreakingSeq I r σ := by
  classical
  have hex := exists_candidateSeq_eq_one I
  have hseq : IsBreakingSeq I (Nat.find hex) (candidateSeq I) := by
    refine ⟨by simp [candidateSeq], Nat.find_spec hex, fun i hi => ?_⟩
    have hlt : candidateSeq I i < 1 :=
      lt_of_le_of_ne (candidateSeq_mem_Icc I i).2 (Nat.find_min hex hi)
    refine ⟨hlt, ?_⟩
    rw [show candidateSeq I (i + 1) = nextPoint I (candidateSeq I i) by
      simp only [candidateSeq, hlt, ↓reduceIte]]
    exact isGreatest_nextPoint I (candidateSeq_mem_Icc I i).1 hlt
  refine ⟨fun x hx δ hδ => mem_divisorMethod_of_mem_Icc I h0 h12 h1 hx.1 hx.2 hδ, ?_,
    ⟨_, _, hseq⟩⟩
  refine ((Finset.range (Nat.find hex + 1)).image (candidateSeq I)).finite_toSet.subset ?_
  rintro τ ⟨r, σ, hσ, i, hi, rfl⟩
  obtain ⟨hr, heq⟩ := hseq.unique hσ
  rw [Finset.coe_image, Set.mem_image]
  exact ⟨i, by rw [Finset.coe_range, Set.mem_Iio]; omega, heq i (hr ▸ hi)⟩

end MathlibExt.GameTheory.SocialChoice.StationaryDivisorMethods
