/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.RotationTest
public import MathlibExt.GraphTheory.HamiltonCyclePacking.LogReserve

import MathlibExt.GraphTheory.HamiltonCyclePacking.BalancedSubset
import Mathlib.Tactic

/-!
# Sparsifying the available rotation pairs after choosing pivots
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

variable {n : ℕ} {E Q : Finset (Sym2 (Fin n))} {U X : Finset (Fin n)}

/-- The star restricted to a given set of neighbours. -/
private def pivotStar (E : Finset (Sym2 (Fin n))) (U : Finset (Fin n)) (v : Fin n) :=
  (U.filter fun p => s(v, p) ∈ E).image fun p => s(v, p)

private theorem pivotStar_card (h : Q ⊆ E) (U : Finset (Fin n)) (v : Fin n) :
    #(Q ∩ pivotStar E U v) = #{p ∈ U | s(v, p) ∈ Q} := by
  symm
  refine card_bij (fun p _ => s(v, p)) (fun p hp => ?_) (fun x _ y _ he => ?_) fun e he => ?_
  · obtain ⟨hp, hp'⟩ := mem_filter.mp hp
    exact mem_inter.mpr ⟨hp', mem_image_of_mem _ (mem_filter.mpr ⟨hp, h hp'⟩)⟩
  · rcases Sym2.eq_iff.mp he with ⟨-, he⟩ | ⟨h1, h2⟩
    · exact he
    · exact h2.trans h1
  · obtain ⟨he, he'⟩ := mem_inter.mp he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he'
    exact ⟨p, mem_filter.mpr ⟨(mem_filter.mp hp).1, he⟩, rfl⟩

/-- Under the stated local and global deviation hypotheses, a subset of `E` simultaneously
approximates the target pivot degrees and all target ordered pair counts. -/
theorem exists_pivot_thinning {ρ R a b : ℝ} {r : ℕ} (hn : 0 < n) (hr : 0 < R)
    (h0 : 0 < ρ) (h1 : ρ ≤ 1) (hE : ∀ e ∈ E, ¬ e.IsDiag) (U : Finset (Fin n))
    (hdeg : ∀ v, #{p | s(v, p) ∈ E} ≤ r) (hrR : (r : ℝ) ≤ R)
    (ha : 0 < a) (ha' : a ≤ 2 * (ρ * R)) (hb : 0 < b) (hb' : b ≤ 2 * (ρ * (n * R)))
    (hlocal : 16 * ((r : ℝ) * 2 + 1) * Real.exp (-(a ^ 2 / (4 * (ρ * R)))) ≤ 1)
    (hglobal : 4 * (n : ℝ) + 4 ≤ b ^ 2 / (4 * (ρ * (n * R)))) :
    ∃ Q ⊆ E, (∀ v, |(#{p ∈ U | s(v, p) ∈ Q} : ℝ) - ρ * #{p ∈ U | s(v, p) ∈ E}| < a) ∧
      ∀ A C : Finset (Fin n), |(pairCount (fun x y => s(x, y) ∈ Q) A C : ℝ) -
        ρ * pairCount (fun x y => s(x, y) ∈ E) A C| ≤ 2 * b := by
  classical
  have he : ∀ v, pivotStar E U v ⊆ pairsAt E v := by
    intro v e he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨(mem_filter.mp hp).2, Sym2.mem_mk_left _ _⟩
  have hte : ∀ v, pivotStar E U v ⊆ E := fun v => (he v).trans (filter_subset _ _)
  have hsize : ρ * #E ≤ ρ * (n * R) := by
    have h' := two_card_le_degrees hE (fun v => (Nat.cast_le.mpr (hdeg v)).trans hrR)
    exact mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg (α := ℝ) #E)]) h0.le
  obtain ⟨Q, hq, hq1, hq2⟩ := exists_balanced_subset (r := r) (m := 2) (M := ρ * R)
    h0.le h1 (by positivity) ha ha' (pivotStar E U) hte (fun v => by
      refine (card_le_card (he v)).trans ?_
      rw [card_pairsAt]; exact hdeg v) (by gcongr) (fun p => by
      refine (card_le_card ?_).trans (card_mem_pairsAt E p)
      exact fun v hv => mem_filter.mpr ⟨mem_univ _, he v (mem_filter.mp hv).2⟩)
    (by push_cast; exact hlocal)
    (fun S => ∀ A C : Finset (Fin n), |(#(S ∩ incPairs A C) : ℝ) - ρ * #(E ∩ incPairs A C)| < b)
    (by simpa using hn) (by
      have h' := pr_inc_pairs_le 1 h0.le h1 (by positivity) hsize hb hb' (by push_cast; linarith)
      simpa using h')
  refine ⟨Q, hq, fun v => ?_, fun A C => ?_⟩
  · have h' := hq1 v
    have h'' := pivotStar_card (E := E) Subset.rfl U v
    rw [inter_eq_right.mpr (hte v)] at h''
    rwa [pivotStar_card hq, h''] at h'
  · rw [pairCount_eq_inc (fun e he => hE e (hq he)), pairCount_eq_inc hE]
    have h4 := abs_lt.mp (hq2 A C)
    have h5 := abs_lt.mp (hq2 C A)
    push_cast
    rw [abs_le]
    constructor <;> linarith

/-- The original upper pair bound and the stated thinning and error bounds imply `UpperPairs` for
the thinned graph with parameters `ρ β` and `τ'`. -/
theorem thin_upper {ρ β τ b L : ℝ} (h0 : 0 < ρ) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (h : Q ⊆ E) (hu : UpperPairs (fun x y => s(x, y) ∈ E) β τ)
    (hcut : ∀ A C : Finset (Fin n), |(pairCount (fun x y => s(x, y) ∈ Q) A C : ℝ) -
      ρ * pairCount (fun x y => s(x, y) ∈ E) A C| ≤ 2 * b)
    {τ' : ℝ} (ha : β * L + τ ≤ τ') (hb : ρ * τ + β * L ≤ τ') (hc : 2 * b ≤ β * L * L) :
    UpperPairs (fun x y => s(x, y) ∈ Q) (ρ * β) τ' := by
  intro A C
  have hp : 0 ≤ ρ * β * #A * #C := by positivity
  have hsum : 0 ≤ (#A : ℝ) + #C := by positivity
  by_cases hlarge : L ≤ (#A : ℝ) + #C
  · have hc' := hc.trans (mul_le_mul_of_nonneg_left hlarge (by positivity))
    have h1 := mul_le_mul_of_nonneg_left (hu A C) h0.le
    have h2 := mul_le_mul_of_nonneg_right hb hsum
    linarith [(abs_le.mp (hcut A C)).2]
  · have hm : (pairCount (fun x y => s(x, y) ∈ Q) A C : ℝ) ≤
        pairCount (fun x y => s(x, y) ∈ E) A C := by
      exact_mod_cast pairCount_mono (fun x y h' => h h') A C
    have hsmall : β * #A * #C ≤ β * L * ((#A : ℝ) + #C) := by
      gcongr <;> linarith [Nat.cast_nonneg (α := ℝ) #C, Nat.cast_nonneg (α := ℝ) #A]
    linarith [hu A C, mul_le_mul_of_nonneg_right ha hsum]

/-- Under the stated scale, degree and cut estimates, `Q` is a rotator for `X` and `U` with
threshold `N² / 10 ^ 5`. -/
theorem rotator_of_bounds {N d : ℝ} (hN : 10000 ≤ N) (hd : 10000 ≤ d)
    (hs : N / 10 ≤ #U) (hdeg : ∀ v ∉ X, d / 5 ≤ #{p ∈ U | s(v, p) ∈ Q})
    (hu : UpperPairs (fun x y => s(x, y) ∈ Q) (4 * d / N) (d / 1000))
    (hbig : ∀ H C : Finset (Fin n), (∀ v ∈ H, v ∉ X) → C ⊆ U → N / 1000 ≤ #H →
      N / 100 ≤ #C → 0 < pairCount (fun x y => s(x, y) ∈ Q) H C) :
    Rotator X U Q (N ^ 2 / 10 ^ 5) := by
  classical
  have hn : 0 < N := by linarith
  have hd' : 0 < d := by linarith
  let M := ⌈N / 1000⌉₊
  let μ := ⌈N / 100⌉₊
  let m := ⌈d / 10⌉₊
  have cM : N / 1000 ≤ M := Nat.le_ceil _
  have cμ : N / 100 ≤ μ := Nat.le_ceil _
  have cm : d / 10 ≤ m := Nat.le_ceil _
  have cM' : (M : ℝ) ≤ N / 1000 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have cμ' : (μ : ℝ) ≤ N / 100 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have cm' : (m : ℝ) ≤ d / 10 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  refine ⟨_, _, M, μ, m, μ, by positivity, by positivity, hu, fun v hv => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : (m : ℝ) + 2 ≤ #{p ∈ U | s(v, p) ∈ Q} := by linarith [hdeg v hv]
    exact_mod_cast h
  · have h1 := mul_le_mul_of_nonneg_left (show (M : ℝ) ≤ N / 500 by linarith)
      (show 0 ≤ 4 * d / N by positivity)
    have h2 : 4 * d / N * (N / 500) = d / 125 := by field_simp; ring
    linarith
  · intro H hH hx
    let C := {p ∈ U | ¬ ∃ a ∈ H, s(a, p) ∈ Q}
    have hc : #C ≤ μ := by
      by_contra! hno
      have h1 := hbig H C hx (filter_subset _ _) (cM.trans (Nat.cast_le.mpr hH.le))
        (cμ.trans (Nat.cast_le.mpr hno.le))
      have hp : 0 < #{a ∈ H ×ˢ C | s(a.1, a.2) ∈ Q} := by unfold pairCount at h1; convert h1
      obtain ⟨⟨x, y⟩, he⟩ := card_pos.mp hp
      obtain ⟨hxy, h2⟩ := mem_filter.mp he
      obtain ⟨hx, hy⟩ := mem_product.mp hxy
      exact (mem_filter.mp hy).2 ⟨x, hx, h2⟩
    have h1 := card_filter_add_card_filter_not (s := U) (fun p => ∃ a ∈ H, s(a, p) ∈ Q)
    have h2 : #U ≤ #{p ∈ U | ∃ a ∈ H, s(a, p) ∈ Q} + μ := by unfold C at hc; omega
    convert h2
  · have h1 := mul_le_mul_of_nonneg_left (show (μ : ℝ) ≤ N / 50 by linarith)
      (show 0 ≤ 4 * d / N by positivity)
    have h2 : 4 * d / N * (N / 50) = 2 * d / 25 := by field_simp; ring
    linarith
  · have h1 : 3 * (μ : ℝ) + 2 * μ + 2 ≤ #U := by linarith
    exact_mod_cast h1
  · nlinarith [mul_self_le_mul_self (by positivity) cμ, sq_nonneg N]

end MathlibExt.GraphTheory.HamiltonCyclePacking
