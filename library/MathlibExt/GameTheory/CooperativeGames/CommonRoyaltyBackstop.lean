/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # One royalty across branches with separately negotiated signing transfers -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CommonRoyaltyBackstop
open Finset

/-- **Both partners' participation at one branch for every realized output.**
Output in excess of baseline ranges from zero to $d$. The first partner's outside
claim rises at rate $k$; the branch agreement pays a signing transfer $f$ net of
that baseline and a common slope $r$. Local gains $g$ plus a backstop $b$ are the
whole margin available for satisfying both partners. Thus the first partner's
excess over its outside claim must lie between zero and that margin at every output.
Signing transfers may be chosen separately at each branch, but not after output.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, concerns joint
and separate payoffs. The branch contracts and common royalty are specified here. -/
def joins (d k g b r f : ℝ) := ∀ s ∈ Set.Icc (0 : ℝ) d, f + (r - k) * s ∈ Set.Icc 0 (g + b)

/-- **A pair of branches can set the entire backstop for a common royalty.**
For a finite nonempty collection of sites, let every output span be positive,
every local joint gain nonnegative, and every outside-claim slope lie in $[0,1]$.
For an ordered pair $i,j$, subtract $g_i/d_i+g_j/d_j$ from $k_i-k_j$ and divide
by $1/d_i+1/d_j$. The least nonnegative uniform backstop is the largest of zero
and all these pair quotes. Every larger backstop works with one royalty in $[0,1]$
and site-specific signing transfers. At a positive binding pair the common royalty
is unique: it equals both the first site's lower admissible rate and the second
site's upper admissible rate. Only the site actually operated needs its backstop.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares common
resources with outside claims. The price of a shared royalty is derived here. -/
theorem pooled {I : Type*} [Fintype I] [Nonempty I] (d k g : I → ℝ)
    (spans : ∀ i, 0 < d i) (rates : ∀ i, k i ∈ Set.Icc 0 1) (gains : ∀ i, 0 ≤ g i) :
    let quote := fun i j => (k i - k j - g i / d i - g j / d j) / (1 / d i + 1 / d j)
    let K := max 0 (univ.sup' univ_nonempty fun i => univ.sup' univ_nonempty (quote i))
    let ok := fun (b r : ℝ) (f : I → ℝ) => 0≤b ∧ r ∈ Set.Icc 0 1 ∧
      ∀ i, joins (d i) (k i) (g i) b r (f i)
    (∀ b, (∃ r f, ok b r f) ↔ K≤b) ∧ ∀ i j, 0<K → quote i j=K → ∀ r f, ok K r f →
      r=k i - (g i + K) / d i ∧ r=k j + (g j + K) / d j := by
  classical
  intro quote K ok
  let lo := fun b i => k i - (g i + b) / d i; let hi := fun b i => k i + (g i + b) / d i
  have necessary b r f i (atSite : joins (d i) (k i) (g i) b r f) : lo b i≤r ∧ r≤hi b i := by
    have l := atSite 0 ⟨le_rfl, (spans i).le⟩; have h := atSite (d i) ⟨(spans i).le, le_rfl⟩
    dsimp only [lo, hi]; constructor
    · rw [sub_le_comm, le_div_iff₀ (spans i)]; nlinarith only [l.2, h.1]
    · rw [← sub_le_iff_le_add', le_div_iff₀ (spans i)]; nlinarith only [l.1, h.2]
  have enough b r i (lim : lo b i≤r ∧ r≤hi b i) :
      joins (d i) (k i) (g i) b r (max 0 ((k i - r) * d i)) := by
    intro s hs; rcases le_total (k i) r with l|h
    · rw [max_eq_left (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr l) (spans i).le)]
      have u := (le_div_iff₀ (spans i)).1
        (show r - k i≤(g i + b) / d i by dsimp [hi] at lim; linarith only [lim.2])
      exact ⟨by nlinarith only [mul_nonneg (sub_nonneg.mpr l) hs.1], by
        nlinarith only [u, mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr hs.2)]⟩
    · rw [max_eq_right (mul_nonneg (sub_nonneg.mpr h) (spans i).le)]
      have u := (le_div_iff₀ (spans i)).1
        (show k i - r≤(g i + b) / d i by dsimp [lo] at lim; linarith only [lim.1])
      exact ⟨by nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hs.2)], by
        nlinarith only [u, mul_nonneg (sub_nonneg.mpr h) hs.1]⟩
  have den i j : 0<1 / d i + 1 / d j :=
    add_pos (one_div_pos.mpr (spans i)) (one_div_pos.mpr (spans j))
  have pair b i j : quote i j≤b ↔ lo b i≤hi b j := by
    dsimp [quote, lo, hi]; rw [div_le_iff₀ (den i j), add_div, add_div]
    simp only [div_eq_mul_inv, one_mul, mul_add]
    constructor <;> intro h <;> linarith only [h]
  have cost b : K≤b ↔ 0≤b ∧ ∀ i j, quote i j≤b := by
    dsimp only [K]; simp only [max_le_iff, sup'_le_iff, mem_univ, true_implies]
  constructor
  · intro b; rw [cost]; constructor
    · rintro ⟨r, f, nb, _, h⟩; exact ⟨nb, fun i j => (pair ..).2
        (((necessary _ _ _ _ (h i)).1).trans ((necessary _ _ _ _ (h j)).2))⟩
    · rintro ⟨nb, all⟩
      let r := max 0 (univ.sup' univ_nonempty (lo b)); have nn i := add_nonneg (gains i) nb
      have bounds i : lo b i≤r ∧ r≤hi b i := by
        refine ⟨(le_sup' (lo b) (mem_univ i)).trans (le_max_right ..), ?_⟩
        exact max_le (add_nonneg (rates i).1 (div_nonneg (nn i) (spans i).le))
          (by rw [sup'_le_iff]; exact fun j _ => (pair ..).1 (all j i))
      have small : r≤1 := max_le zero_le_one (by
        rw [sup'_le_iff]; exact fun i _ =>
           (sub_le_self _ (div_nonneg (nn i) (spans i).le)).trans (rates i).2)
      exact ⟨r, fun i => max 0 ((k i - r) * d i), nb,⟨le_max_left .., small⟩,
        fun i => enough _ _ _ (bounds i)⟩
  · intro i j _ tight r f H; obtain ⟨_, _, h⟩ := H
    have l := (necessary _ _ _ _ (h i)).1; have u := (necessary _ _ _ _ (h j)).2
    have ex := (eq_div_iff (den i j).ne').1 tight.symm
    dsimp [lo, hi] at l u; rw [add_div] at l u; rw [add_div, add_div]
    simp only [div_eq_mul_inv, one_mul, mul_add] at ex l u ⊢
    constructor <;> linarith only [ex, l, u]

end MathlibExt.GameTheory.CommonRoyaltyBackstop
