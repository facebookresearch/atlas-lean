/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.PetalFirstBounds
public import MathlibExt.GraphTheory.RamseyInducedSizes.PetalTail
import Mathlib.Tactic.Linarith

/-!
# The first reservoir exposure for random augmentation

The failure probabilities are bounded separately, then combined on the same uniform sample.
The two families of petals are fixed before any reservoir vertices are exposed.

Source: [M. Kwan and B. Sudakov, *Proof of a conjecture on induced subgraphs of Ramsey graphs*
(§4.2, Claim 4.8)][kwanSudakov2019Induced].
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

private theorem four_events {Ω : Type*} (S : Finset Ω) (a b c d : Ω → Prop)
    [DecidablePred a] [DecidablePred b] [DecidablePred c] [DecidablePred d]
    (ha : 16 * (S.filter a).card ≤ S.card) (hb : 16 * (S.filter b).card ≤ S.card)
    (hc : 16 * (S.filter c).card ≤ S.card) (hd : 16 * (S.filter d).card ≤ S.card) :
    3 * S.card ≤ 4 * (S.filter fun x => ¬a x ∧ ¬b x ∧ ¬c x ∧ ¬d x).card := by
  classical
  let B := ((S.filter a ∪ S.filter b) ∪ S.filter c) ∪ S.filter d
  have hcard : B.card ≤ (S.filter a).card + (S.filter b).card + (S.filter c).card +
      (S.filter d).card := by
    dsimp only [B]
    calc
      _ ≤ _ := card_union_le ..
      _ ≤ _ := by have h := card_union_le (S.filter a ∪ S.filter b) (S.filter c)
                  have h' := card_union_le (S.filter a) (S.filter b)
                  omega
  have he : (S.filter fun x => ¬a x ∧ ¬b x ∧ ¬c x ∧ ¬d x) = S \ B := by
    ext v
    simp [B]
    tauto
  rw [he]
  have hrem := le_card_sdiff B S
  omega

/-- A first exposure retains `δ m` disagreement coordinates for every distinct pair of `X`, at
least half of each of `X` and `P` has degree in the first-exposure window of radius `64 k √(2m)`
about `(2m/U.card)d`, and `P` has at most `160 |P|² / √(δ m/(2k))` ordered off-diagonal
collisions. The sampled reservoir is `R`; both petal families are held fixed. -/
@[expose] public def FirstStageGood {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (P X : Finset (Finset V)) (k d m : ℕ) (δ : ℝ)
    (R : Finset V) : Prop :=
  let a (x : Finset V) := 64 * k * Real.sqrt (2 * (m : ℝ)) <
    |(entries G.Adj x R : ℝ) - 2 * m / U.card * d|
  (∀ p ∈ X.offDiag, δ * m ≤ ((disagreements G R p.1 p.2).card : ℝ)) ∧
    ((X.filter a).card : ℝ) ≤ X.card / 2 ∧ ((P.filter a).card : ℝ) ≤ P.card / 2 ∧
    ((P.offDiag.filter fun p => entries G.Adj p.1 R = entries G.Adj p.2 R).card : ℝ) ≤
      160 * (P.card : ℝ) ^ 2 / Real.sqrt (δ * m / (2 * k))

open Classical in
/-- At least `3/4` of the `2m`-subsets of `U` satisfy `FirstStageGood` for the fixed families
`P,X` if `m,k,δ > 0`, `3m ≤ U.card`, each family has pairwise multiplicity separation `δ U.card`
in `U`, every petal has size at most `k` and degree `d` into `U`, and the indicated union-bound
loss on pairs of `X` is at most `1/16`. -/
public theorem first_stage_good_count {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (P X : Finset (Finset V)) {k d m : ℕ} {δ : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hδ : 0 < δ) (hn : 3 * m ≤ U.card)
    (hp : ∀ x ∈ P, x.card ≤ k ∧ entries G.Adj x U = d)
    (hx : ∀ x ∈ X, x.card ≤ k ∧ entries G.Adj x U = d)
    (hPsep : (P : Set (Finset V)).Pairwise fun x y => δ * U.card ≤ (disagreements G U x y).card)
    (hXsep : (X : Set (Finset V)).Pairwise fun x y => δ * U.card ≤ (disagreements G U x y).card)
    (hdecay : (X.card : ℝ) ^ 2 * Real.exp (-(δ ^ 2 * (2 * m)) / 16) ≤ 1 / 16) :
    3 * (U.powersetCard (2 * m)).card ≤ 4 * ((U.powersetCard (2 * m)).filter
      (FirstStageGood G U P X k d m δ)).card := by
  classical
  let S := U.powersetCard (2 * m)
  let sep (R : Finset V) := ∃ p ∈ X.offDiag, ((disagreements G R p.1 p.2).card : ℝ) < δ * m
  let far (D x : Finset V) := 64 * k * Real.sqrt (2 * (m : ℝ)) <
    |(entries G.Adj x D : ℝ) - 2 * m / U.card * d|
  let atyp (Y : Finset (Finset V)) (R : Finset V) := Y.card / (2 : ℝ) < (Y.filter (far R)).card
  let many (D : Finset V) := 160 * (P.card : ℝ) ^ 2 / Real.sqrt (δ * m / (2 * k)) <
    ((P.offDiag.filter fun p => entries G.Adj p.1 D = entries G.Adj p.2 D).card : ℝ)
  have hs := first_separation_loss G U X hm (by omega) hδ.le hXsep
  have hs' : 16 * (S.filter sep).card ≤ S.card := by
    change ((S.filter sep).card : ℝ) ≤ (S.card : ℝ) * _ at hs
    have ht := hs.trans (mul_le_mul_of_nonneg_left hdecay (Nat.cast_nonneg (α := ℝ) S.card))
    exact_mod_cast (by linarith only [ht] : 16 * ((S.filter sep).card : ℝ) ≤ S.card)
  have ht (Y : Finset (Finset V)) (hY : ∀ x ∈ Y, x.card ≤ k ∧ entries G.Adj x U = d) :
      16 * (S.filter (atyp Y)).card ≤ S.card := by
    have h := many_typical_petals G U Y (by omega : 0 < 2*m) (by omega : 2*m < U.card) hk hY
    simp only [Nat.cast_mul, Nat.cast_ofNat] at h
    change 32 * ((S.filter (atyp Y)).card : ℝ) ≤ S.card at h
    exact_mod_cast (by linarith only [h, Nat.cast_nonneg (α := ℝ) (S.filter (atyp Y)).card] :
      16 * ((S.filter (atyp Y)).card : ℝ) ≤ S.card)
  have hcoll := first_collision_loss G U P hm hn hk hδ hp hPsep
  have hc : 16 * (S.filter many).card ≤ S.card := by
    change 16 * ((S.filter many).card : ℝ) ≤ S.card at hcoll
    exact_mod_cast hcoll
  have hgood := four_events S sep (atyp X) (atyp P) many hs' (ht X hx) (ht P hp) hc
  apply hgood.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro R hR
  obtain ⟨hRS, hsR, hxR, hpR, hcR⟩ := mem_filter.mp hR
  exact mem_filter.mpr ⟨hRS, fun p hp' => le_of_not_gt fun h => hsR ⟨p,hp',h⟩,
    le_of_not_gt hxR, le_of_not_gt hpR, le_of_not_gt hcR⟩

end MathlibExt.GraphTheory.RamseyInducedSizes
