/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.ReservoirFirstExposure
public import MathlibExt.GraphTheory.RamseyInducedSizes.GraphHalfYield
import MathlibExt.GraphTheory.RamseyInducedSizes.NestedSamples
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Balanced random augmentation of a fixed background

Fix the number of petals to add. For at least a quarter of the `m`-subsets deleted from the
reservoir, augmentations with that many petals realize many distinct total induced edge counts.
Only augmentations for which the number of edges from the added petals to the remaining reservoir
lies in the prescribed balance window are counted. The successful deletions may depend on the
number of petals.

Unlike the asymptotic statement, `random_augmentation` needs only sufficiently large `m`,
allows petals of unequal sizes bounded by `k`, and specifies the required matching size as
`2⌈√m⌉(k²+1)`. A fixed tolerance `ξ√m` replaces the little-oh condition on background degrees.

## References

* [M. Kwan and B. Sudakov, *Proof of a conjecture on induced subgraphs of Ramsey graphs*,
  Trans. Amer. Math. Soc. 372 (2019), 5571–5594
  (arXiv:1712.05656v4, §4, Lemma 4.3)][kwanSudakov2019Induced].
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset Filter

private theorem half_typical {m N d : ℕ} {k : ℕ} {y A : ℝ}
    (h : |y - 2 * m / N * d| ≤ 64 * k * Real.sqrt (2 * m)) (hA : 64 * (k : ℝ) ≤ A) :
    |y / 2 - m / N * d| ≤ A * Real.sqrt m := by
  have h₂ := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 4 by norm_num)
  rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)] at h₂
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
  have hh := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 64*(k : ℝ)*Real.sqrt m by positivity)
  have ha := mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg (m : ℝ))
  have ht : 2 * m / (N : ℝ) * d = 2 * ((m : ℝ) / N * d) := by ring
  rw [ht] at h
  obtain ⟨hl,hr⟩ := abs_le.mp h
  apply abs_le.mpr
  constructor <;> linarith only [hl,hr,ha,hh]

open Classical in
/-- Fix `k ≥ 1` and `δ > 0`. There are positive constants `ξ,λ,B`, independent of the ambient
graph and reservoir size, so that the following holds for every sufficiently large deletion
size `m`. Let `W,U` be disjoint, `3m ≤ |U|`. Suppose `M` has at least `2⌈√m⌉(k²+1)` pairwise
disjoint petals outside `W ∪ U`, of size at most `k`, of common degree `d` into `U`, and
of degrees within `ξ√m` of `w` into `W`. Suppose also every two petals have different
multiplicities on at least `δ |U|` reservoir vertices. For each `s ≤ ξ√m`, at least a quarter of
the `m`-subsets `D` of `U` yield at least `λ (s+1) √m` different edge totals by augmenting
`W ∪ (U \ D)` by `s+1` petals. All counted augmentations have reservoir-edge error at most `Bm`
from `(s+1)(d-md/|U|)`. -/
public theorem random_augmentation (k : ℕ) (hk : 0 < k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ξ > (0 : ℝ), ∃ γ > (0 : ℝ), ∃ B > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ n : ℕ,
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (W U : Finset (Fin n))
      (M : Finset (Finset (Fin n))) (d s : ℕ) (w : ℝ), Disjoint W U → 3 * m ≤ U.card →
      2 * ⌈Real.sqrt m⌉₊ * (k ^ 2 + 1) ≤ M.card → (M : Set (Finset (Fin n))).Pairwise Disjoint →
      (∀ x ∈ M, Disjoint x (W ∪ U) ∧ x.card ≤ k ∧ entries G.Adj x U = d ∧
        |(entries G.Adj x W : ℝ) - w| ≤ ξ * Real.sqrt m) →
      (M : Set (Finset (Fin n))).Pairwise (fun x y => δ * U.card ≤ (disagreements G U x y).card) →
      (s : ℝ) ≤ ξ * Real.sqrt m →
      (U.powersetCard m).card ≤ 4 * ((U.powersetCard m).filter fun D =>
        γ * (s + 1 : ℕ) * Real.sqrt m ≤ (augmentationValues G W (U \ D) M (s + 1)
          ((s + 1 : ℕ) * (d - (m : ℝ) / U.card * d)) (B * m)).card).card := by
  obtain ⟨g,hg,hfirst⟩ := reservoir_first_exposure k hk δ hδ
  obtain ⟨c⟩ := innerConstants_nonempty hk hδ hg
  obtain ⟨hu,_,_,_,_,hv,hB₁,hB₂,_⟩ := c.positive
  let ξ := c.u / ((k : ℝ)^2 + 1)
  have hξ : 0 < ξ := by dsimp only [ξ]; positivity
  have hξu : ξ ≤ c.u := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_nonneg hu.le (sq_nonneg (k : ℝ))]
  have hξg : ξ ≤ g := by linarith only [hξu,c.drift.2,hu]
  have hξ1 := hξu.trans c.drift.1
  have hz := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨ξ,hξ,c.yieldRate,inner_yield_pos c,c.B₁+c.B₂,add_pos hB₁ hB₂,?_⟩
  filter_upwards [hfirst, eventually_ge_atTop 1, hz.eventually_ge_atTop (8*c.u/c.v)] with
    m hfirst hm hroot n G inst W U M d s w hWU hU hM hpair hpet hsep hs
  let z := Real.sqrt m
  let μ := (m : ℝ) / U.card * d
  have hzpos : 0 < z := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hlarge : 8*c.u*z ≤ c.v*m := by
    have ht := (div_le_iff₀ hv).mp (show 8*c.u/c.v ≤ z from hroot)
    have ht' := mul_le_mul_of_nonneg_right ht hzpos.le
    have hsq : z^2 = m := Real.sq_sqrt (Nat.cast_nonneg _)
    nlinarith only [ht',congrArg (c.v * ·) hsq]
  have hsz : (s : ℝ) ≤ z := by linarith only [hs,mul_le_mul_of_nonneg_right hξ1 hzpos.le]
  obtain ⟨P,hP,X,hX,e,hd,hPc,hXc,hint,hcnt⟩ := hfirst n G U M d hU hM
    (fun x hx => ⟨(hpet x hx).2.1,(hpet x hx).2.2.1⟩) hsep
  apply quarter_of_two_stage U (k := 2*m) (by omega) (by omega) _ (filter_subset ..) _ hcnt
  intro R hR
  obtain ⟨hRU,hgroups⟩ := mem_filter.mp hR
  obtain ⟨hRU',hRc⟩ := mem_powersetCard.mp hRU
  obtain ⟨L,hL,H,hH,Y,hY,hLc,hHc,hLH,hYc,htyp,hgap,hsep'⟩ := hgroups s
    (hs.trans (mul_le_mul_of_nonneg_right hξg hzpos.le))
  obtain ⟨path⟩ := petalWalk_nonempty hLc hHc hLH
  have hact : L ∪ H ∪ Y ⊆ P ∪ X := union_subset_union (union_subset hL hH) hY
  let F : InnerFrame n := ⟨W,U,R,M,L,H,Y,s,path,hRU',hWU,hpair,fun x hx => (hpet x hx).1,
    hact.trans (union_subset hP hX),hd.symm.mono hY (union_subset hL hH)⟩
  have hprof : WalkProfile F G k d e μ w z c.u c.A := by
    refine ⟨hzpos,hu,?_,?_,?_⟩
    · change (k : ℝ)^2 * s ≤ c.u*z
      have hscale : ((k : ℝ)^2 + 1) * ξ = c.u := by dsimp only [ξ]; field_simp
      have hle := mul_le_mul_of_nonneg_left hs (show 0 ≤ (k : ℝ)^2+1 by positivity)
      rw [← mul_assoc,hscale] at hle
      linarith only [hle,Nat.cast_nonneg (α := ℝ) s]
    · intro x hx
      have hm' := hpet x (F.active_sub hx)
      exact ⟨hm'.2.1,hint x (hact hx),hm'.2.2.1,hm'.2.2.2.trans
        (mul_le_mul_of_nonneg_right hξu hzpos.le),half_typical (htyp x hx) c.radius⟩
    · intro x hx y hy
      linarith only [hgap x hx y hy,mul_le_mul_of_nonneg_right c.drift.2 hzpos.le]
  have hY₁ : z ≤ 2*(Y.card : ℝ) := by
    have h := Nat.le_ceil z
    rw [hXc] at hYc
    exact h.trans (by exact_mod_cast hYc)
  have hY₂ : (Y.card : ℝ) ≤ 2*z := by
    have hle := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hY)
    rw [hXc] at hle
    have hroot1 : 1 ≤ z := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hm : (1 : ℝ) ≤ m)
    change (Y.card : ℝ) ≤ ⌈z⌉₊ at hle
    linarith only [hle, Nat.ceil_lt_add_one hzpos.le,hroot1]
  have hhalf := graph_half_good_count F G c hk hm hRc hprof hsz hlarge hsep'
  rw [← hRc, ← card_powersetCard]
  apply hhalf.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro D hD
  obtain ⟨hmD,hgood⟩ := mem_filter.mp hD
  exact mem_filter.mpr ⟨hmD,graph_half_yield F G c hk hm hprof D
    ((mem_powersetCard.mp hmD).1.trans hRU') hgood hY₁ hY₂⟩

end MathlibExt.GraphTheory.RamseyInducedSizes
