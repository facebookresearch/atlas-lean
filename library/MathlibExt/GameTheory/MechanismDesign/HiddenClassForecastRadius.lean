/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! # Worst squared forecast distance with known class masses -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.HiddenClassForecastRadius

open Finset

/-- **Largest squared distance within a class.** A known mass $p≥0$ is split
among finitely many nonempty labels. A report $q$ assigns nonnegative masses summing to
$p$. The class contributes $\sum_j(r_j-q_j)^2$ to the squared distance between the truth $r$ and
the forecast; for a normalized global truth and forecast that distance equals the multiclass
quadratic scoring regret. The largest possible contribution is
$\sum_j q_j^2+p^2-2p\min_j q_j$, attained
by putting all class mass on any label assigned the smallest forecast mass. This includes
$p=0$ and a class with a single label.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Corollary 16.3.7, p. 295, gives the multiclass
quadratic score. The worst refinement of a class mass is proved here. -/
theorem worst {J : Type*} [Fintype J] (p : ℝ) (np : 0 ≤ p) (q : J → ℝ)
    (j : J) (low : ∀ k, q j ≤ q k) : let loss := fun r : J → ℝ => ∑ k, (r k - q k) ^ 2
    IsGreatest {z : ℝ | ∃ r, (∀ k, 0 ≤ r k) ∧ (∑ k, r k)=p ∧ loss r=z}
      ((∑ k, (q k) ^ 2) + p ^ 2 - 2 * p * q j) := by
  classical
  intro loss; let r := fun k => if k=j then p else 0
  have eq (s : J → ℝ) : loss s = (∑ k, (q k) ^ 2) + (∑ k, (s k) ^ 2) - 2*∑ k, s k * q k := by
    dsimp [loss]; rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]; apply sum_congr rfl
    intro k _; ring
  constructor
  · refine ⟨r, fun k => by dsimp [r]; split_ifs <;> positivity, by simp [r], ?_⟩
    rw [eq]; simp [r, ite_pow, ite_mul]; ring
  · rintro _ ⟨s, nn, mass, rfl⟩; rw [eq]
    have bound (k) : s k ≤ p := by rw [← mass]; exact single_le_sum (fun i _ => nn i) (mem_univ k)
    have squares : (∑ k, (s k) ^ 2) ≤ p ^ 2 := by
      calc _ ≤ ∑ k, s k * p := sum_le_sum fun k _ => by
             simpa [sq] using mul_le_mul_of_nonneg_left (bound k) (nn k)
           _ = _ := by rw [← sum_mul, mass]; ring
    have cross : p * q j ≤ ∑ k, s k * q k := by
      rw [← mass, sum_mul]; exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (low k) (nn k)
    linarith

/-- **Minimax forecast in squared distance when only class masses are known.** Partition a finite
label space into nonempty classes of sizes $n_i$ and fix their nonnegative masses $p_i$. Each
feasible forecast and truth must have these same class totals. The report assigning each
label in class $i$ mass $p_i/n_i$ uniquely minimizes the worst-case squared distance to the truth.
That worst-case squared distance is $\sum_i p_i^2(1-1/n_i)$. No positivity is needed for individual
class masses. When the masses sum to one, truth and forecast are normalized and the squared distance
equals the quadratic scoring regret. Worst cases can be attained
in every class simultaneously, independently of the class sizes.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Corollary 16.3.7, p. 295, states the quadratic
rule on the simplex. The minimax prediction from partial masses is proved here. -/
theorem minimax {I : Type*} [Fintype I] (J : I → Type*) [∀ i, Fintype (J i)]
    [∀ i, Nonempty (J i)] (p : I → ℝ) (np : ∀ i, 0 ≤ p i) :
    let fit := fun q : (i : I) → J i → ℝ => ∀ i, (∀ k, 0 ≤ q i k) ∧ (∑ k, q i k)=p i
    let cost := fun (r q : (i : I) → J i → ℝ) => ∑ i,∑ k, (r i k - q i k) ^ 2
    let u := fun i (_ : J i) => p i / (Fintype.card (J i) : ℝ)
    let R := ∑ i, (p i) ^ 2 * (1 - 1 / (Fintype.card (J i) : ℝ))
    fit u ∧ IsGreatest {v : ℝ | ∃ r, fit r ∧ cost r u=v} R ∧
      ∀ q, fit q → ((∀ r, fit r → cost r q ≤ R) ↔ q=u) := by
  classical
  intro fit cost u R
  let a := fun i => p i / (Fintype.card (J i) : ℝ)
  have pos i : (0 : ℝ) < Fintype.card (J i) := by exact_mod_cast Fintype.card_pos
  have norm i : (Fintype.card (J i) : ℝ) * a i=p i := by
    dsimp [a]; field_simp
  have fu : fit u :=
    fun i => ⟨fun _ => div_nonneg (np i) (pos i).le, by simpa [u, nsmul_eq_mul] using norm i⟩
  let B := fun i => (p i) ^ 2 * (1 - 1 / (Fintype.card (J i) : ℝ))
  have ident i : (∑ k : J i, (u i k) ^ 2) + (p i) ^ 2 - 2 * p i * a i=B i := by
    dsimp [u, a, B]; simp only [sum_const, card_univ, nsmul_eq_mul]; field_simp; ring
  have attain (q : (i : I) → J i → ℝ) : ∃ j : (i : I) → J i,
      (∀ i k, q i (j i) ≤ q i k) ∧ ∃ r, fit r ∧ cost r q =
        ∑ i, ((∑ k, (q i k) ^ 2) + (p i) ^ 2 - 2 * p i * q i (j i)) := by
    have pick i : ∃ j, ∀ k, q i j ≤ q i k := by
      obtain ⟨j, _, m⟩ := exists_min_image univ (q i) univ_nonempty
      exact ⟨j, fun k => m k (mem_univ _)⟩
    choose j m using pick
    have w i := (worst (p i) (np i) (q i) (j i) (m i)).1
    choose r nr mass hit using w
    exact ⟨j, m, r, fun i => ⟨nr i, mass i⟩, sum_congr rfl fun i _ => hit i⟩
  have great : IsGreatest {v : ℝ | ∃ r, fit r ∧ cost r u=v} R := by
    constructor
    · obtain ⟨j, _, r, fr, hit⟩ := attain u
      exact ⟨r, fr, hit.trans (sum_congr rfl fun i _ => ident i)⟩
    · rintro _ ⟨r, fr, rfl⟩; apply sum_le_sum; intro i _
      change _ ≤ B i; rw [← ident i]
      apply (worst (p i) (np i) (u i) (Classical.arbitrary _) (fun _ => le_rfl)).2
      exact ⟨r i, (fr i).1, (fr i).2, rfl⟩
  refine ⟨fu, great, ?_⟩; intro q fq; constructor
  · intro all; obtain ⟨j, m, r, fr, hit⟩ := attain q; have cap := all r fr; rw [hit] at cap
    have small i : q i (j i) ≤ a i := by
      have h := sum_le_sum (s := univ) fun k _ => m i k
      rw [(fq i).2, sum_const, card_univ, nsmul_eq_mul] at h
      exact (le_div_iff₀ (pos i)).2 (by linarith)
    have decomp i : (∑ k, (q i k - a i) ^ 2) = (∑ k, (q i k) ^ 2) - (∑ k : J i, (u i k) ^ 2) := by
      have e k : (q i k - a i) ^ 2=(q i k) ^ 2 + (a i) ^ 2 - 2 * a i * q i k := by ring
      simp_rw [e]; rw [sum_sub_distrib, sum_add_distrib,← mul_sum, (fq i).2]; dsimp [u, a]
      simp only [sum_const, card_univ, nsmul_eq_mul]; field_simp; ring
    let D := fun i => ∑ k, (q i k - a i) ^ 2
    have loss i : D i + B i ≤ (∑ k, (q i k) ^ 2) + (p i) ^ 2 - 2 * p i * q i (j i) := by
      dsimp [D]; rw [decomp,← ident i]; nlinarith [mul_nonneg (np i) (sub_nonneg.mpr (small i))]
    have tot := sum_le_sum (s := univ) fun i _ => loss i; rw [sum_add_distrib] at tot
    have nn i : 0 ≤ D i := sum_nonneg fun k _ => sq_nonneg _
    change _ ≤ ∑ i, B i at cap
    have z : (∑ i, D i)=0 := by linarith [sum_nonneg (s := univ) fun i _ => nn i]
    have each := (sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).1 z
    funext i k
    have e := (sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (q i k - a i))).1
      (each i (mem_univ _))
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (e k (mem_univ _)))
  · rintro rfl r fr; exact great.2 ⟨r, fr, rfl⟩

end MathlibExt.GameTheory.HiddenClassForecastRadius
