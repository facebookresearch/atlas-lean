/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Random interpolation with a checked answer

Choose a subset, without replacement, of one more evaluation node than the degree bound.
Interpolate its received values and check agreement on the whole received word. A sample touching
an error cannot give back the transmitted polynomial. Below half the minimum distance it cannot
pass the check with a different polynomial either.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 8 January 2007
draft, §17.5.5, printed p. 336, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The random interpolation procedure precedes the different key-equation decoder on the same page.
-/

public section

namespace CodingTheory.SampledInterpolation

open Polynomial Finset

variable {F ι : Type*} [Field F] [DecidableEq F] [DecidableEq ι]

private def agrees (S : Finset ι) (v r : ι → F) (p : F[X]) := S.filter (fun i ↦ p.eval (v i) = r i)

/-- **Interpolate a sample and verify its agreement with the received word.**
On a specified sample, compute the Lagrange interpolant of the received values. Return it if it
has at most $e$ disagreements on the entire index set, and otherwise return no answer. Sampling
and the promise of distinct nodes are separate from this deterministic check.

Source: Arora and Barak, 8 January 2007 draft, §17.5.5, p. 336,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source proposes sampling, interpolating
and checking agreement. The natural-number error budget spells out the check. -/
noncomputable def trial (S T : Finset ι) (v r : ι → F) (e : ℕ) : Option F[X] :=
  let q := Lagrange.interpolate T v r
  if S.card ≤ (agrees S v r q).card + e then some q else none

omit [DecidableEq ι] in
private theorem common {S : Finset ι} {v r : ι → F} {p q : F[X]} {d e : ℕ}
    (hv : Set.InjOn v S) (hp : p.degree ≤ d) (hq : q.degree ≤ d)
    (cp : S.card ≤ (agrees S v r p).card + e) (cq : S.card ≤ (agrees S v r q).card + e)
    (gap : d + 2 * e < S.card) : p = q := by
  classical
  let A := agrees S v r p
  let B := agrees S v r q
  have ha : A ⊆ S := filter_subset _ _
  have hb : B ⊆ S := filter_subset _ _
  have hu := card_le_card (union_subset ha hb)
  have hid := card_union_add_card_inter A B
  have hcard : d < (A ∩ B).card := by
    change S.card ≤ A.card + e at cp
    change S.card ≤ B.card + e at cq
    omega
  have hl : (d : WithBot ℕ) < ((A ∩ B).card : ℕ) := by exact_mod_cast hcard
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (A ∩ B) (hv.mono ?_) (hp.trans_lt hl)
    (hq.trans_lt hl)
  · intro i hi
    exact (mem_filter.mp (mem_inter.mp hi).1).2.trans (mem_filter.mp (mem_inter.mp hi).2).2.symm
  · exact_mod_cast (inter_subset_left.trans ha : A ∩ B ⊆ S)

/-- **The checked sample succeeds exactly when every sampled symbol is correct.**
Suppose distinct nodes carry evaluations of a degree-at-most-$d$ polynomial with at most $e$
corruptions, and there are more than $d+2e$ nodes. On every sample of $d+1$ distinct indices,
the check returns the true polynomial if all those symbols are correct and otherwise returns no
answer. This includes constant and zero polynomials.

Source: Arora and Barak, 8 January 2007 draft, §17.5.5, p. 336,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This verifies the source's sample-and-check
step; the strict uniqueness condition comes from intersecting two full-word agreement sets. -/
theorem trial_eq {S T : Finset ι} {v r : ι → F} {p : F[X]} {d e : ℕ}
    (hv : Set.InjOn v S) (hp : p.degree ≤ d) (close : S.card ≤ (S.filter (fun i ↦
      p.eval (v i) = r i)).card + e) (gap : d + 2 * e < S.card)
    (sub : T ⊆ S) (size : T.card = d + 1) : trial S T v r e =
      if ∀ i ∈ T, p.eval (v i) = r i then some p else none := by
  let q := Lagrange.interpolate T v r
  have ht := hv.mono (show (T : Set ι) ⊆ S from sub)
  have deg : q.degree ≤ (d : ℕ) := by
    simpa [q, size] using Lagrange.degree_interpolate_le r ht
  have clean : q = p ↔ ∀ i ∈ T, p.eval (v i) = r i := by
    constructor
    · rintro rfl i hi; exact Lagrange.eval_interpolate_at_node r ht hi
    · intro h
      apply (Lagrange.eq_interpolate_of_eval_eq r ht _ h).symm
      rw [size]; exact hp.trans_lt (by exact_mod_cast Nat.lt_succ_self d)
  change (if S.card ≤ (agrees S v r q).card + e then some q else none) = _
  by_cases h : ∀ i ∈ T, p.eval (v i) = r i
  · rw [ite_eq_left h, clean.mpr h, agrees, ite_eq_left close]
  · rw [ite_eq_right h, ite_eq_right]; intro accepted
    exact h (clean.mp (common hv hp deg close accepted gap).symm)

/-- **Exact number of successful interpolation samples.**
With $m>d+2e$ distinct nodes and at most $e$ errors in evaluations of a polynomial of degree at
most $d$, precisely $\binom{g}{d+1}$ of the $\binom{m}{d+1}$ equally likely samples return it,
where $g$ is the number of uncorrupted symbols. At most $(m-g)\binom{m-1}{d}$ samples fail.
The latter is the union bound, counting the samples containing each corrupt position.

Source: Arora and Barak, 8 January 2007 draft, §17.5.5, p. 336,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source bounds failure by the error
fraction times the number sampled. The binomial counts here are for sampling without replacement. -/
theorem count_trials {S : Finset ι} {v r : ι → F} {p : F[X]} {d e : ℕ}
    (hv : Set.InjOn v S) (hp : p.degree ≤ d) (close : S.card ≤ (S.filter (fun i ↦
      p.eval (v i) = r i)).card + e) (gap : d + 2 * e < S.card) :
    let good := S.filter (fun i ↦ p.eval (v i) = r i)
    let samples := S.powersetCard (d + 1)
    (samples.filter (fun T ↦ trial S T v r e = some p)).card = good.card.choose (d + 1) ∧
    (samples.filter (fun T ↦ trial S T v r e = none)).card ≤
      (S.card - good.card) * (S.card - 1).choose d := by
  classical
  intro G U
  have hg : G ⊆ S := filter_subset _ _
  have run {T} (ht : T ∈ U) := trial_eq hv hp close gap (mem_powersetCard.mp ht).1
    (mem_powersetCard.mp ht).2
  have goodSamples : U.filter (fun T ↦ trial S T v r e = some p) = G.powersetCard (d + 1) := by
    ext T
    by_cases ht : T ∈ U
    · obtain ⟨hs, hc⟩ := mem_powersetCard.mp ht
      simp only [mem_filter, ht, true_and, run ht, mem_powersetCard, hc, and_true]
      by_cases clean : ∀ i ∈ T, p.eval (v i) = r i
      · rw [ite_eq_left clean]; simp only [true_iff]
        intro i hi; exact mem_filter.mpr ⟨hs hi, clean i hi⟩
      · rw [ite_eq_right clean]; simp only [reduceCtorEq, false_iff]
        exact fun h ↦ clean (fun i hi ↦ (mem_filter.mp (h hi)).2)
    · simp only [mem_filter, ht, false_and, false_iff]; intro hm
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hm
      exact ht (mem_powersetCard.mpr ⟨hsub.trans hg, hcard⟩)
  refine ⟨by rw [goodSamples, card_powersetCard], ?_⟩
  let bad := S \ G
  let hit (i : ι) := U.filter (fun T ↦ {i} ⊆ T)
  have cover : U.filter (fun T ↦ trial S T v r e = none) ⊆ bad.biUnion hit := by
    intro T ht
    obtain ⟨hs, hn⟩ := mem_filter.mp ht
    rw [run hs] at hn
    split at hn
    · contradiction
    · rename_i h; push Not at h; obtain ⟨i, hi, hbad⟩ := h
      exact mem_biUnion.mpr ⟨i, mem_sdiff.mpr ⟨(mem_powersetCard.mp hs).1 hi,
        fun hg ↦ hbad (mem_filter.mp hg).2⟩, mem_filter.mpr ⟨hs, singleton_subset_iff.mpr hi⟩⟩
  calc
    _ ≤ _ := card_le_card cover
    _ ≤ ∑ i ∈ bad, (hit i).card := card_biUnion_le
    _ = _ := by
      have hhit (i) (hi : i ∈ bad) : (hit i).card = (S.card - 1).choose d := by
        have hm : {i} ⊆ S := singleton_subset_iff.mpr (mem_sdiff.mp hi).1
        simpa [hit, U] using card_filter_powersetCard_subset {i} S (d + 1) hm (by simp)
      simp [sum_congr rfl hhit, bad, card_sdiff_of_subset hg]

/-- **Failure bound for independent checked interpolation trials.**
With distinct nodes, a degree bound $d$, an error budget $e$ and $m>d+2e$ received symbols,
the probability of obtaining no answer in $t$ independent trials is at most
$((d+1)e/m)^t$. The inequality is written without division: the numerator counts sequences
of failed samples and the denominator counts all sample sequences. Zero trials are allowed.

Source: Arora and Barak, 8 January 2007 draft, §17.5.5, p. 336,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives the single-sample union
bound and suggests retrying after verification. Here retries have independent uniform samples. -/
theorem retry_bound {S : Finset ι} {v r : ι → F} {p : F[X]} {d e : ℕ}
    (hv : Set.InjOn v S) (hp : p.degree ≤ d) (close : S.card ≤ (S.filter (fun i ↦
      p.eval (v i) = r i)).card + e) (gap : d + 2 * e < S.card) (t : ℕ) :
    let U := S.powersetCard (d + 1)
    let fail := U.filter (fun T ↦ trial S T v r e = none)
    S.card ^ t * Fintype.card (Fin t → ↥fail) ≤ ((d + 1) * e) ^ t * U.card ^ t := by
  intro U fail
  let g := (S.filter (fun i ↦ p.eval (v i) = r i)).card
  have hfail : fail.card ≤ (S.card - g) * (S.card - 1).choose d :=
    (count_trials hv hp close gap).2
  have he : S.card - g ≤ e := by change S.card ≤ g + e at close; omega
  have hm : S.card - 1 + 1 = S.card := by omega
  have hb := Nat.add_one_mul_choose_eq (S.card - 1) d
  rw [hm] at hb
  have hs : S.card * fail.card ≤ (d + 1) * e * U.card := calc
    _ ≤ S.card * (e * (S.card - 1).choose d) := by gcongr; exact hfail.trans (by gcongr)
    _ = _ := by dsimp [U]; rw [card_powersetCard]; rw [mul_left_comm, hb]; ring
  simpa [Fintype.card_pi_const, mul_pow] using Nat.pow_le_pow_left hs t

end CodingTheory.SampledInterpolation
