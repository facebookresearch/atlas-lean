/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ExpectedUtility.MixtureContinuity
public import Mathlib.Topology.UnitInterval

/-!
# A preference cutoff without continuity

Only three sure prizes and the segment joining the two extreme prizes enter the comparison.
Lotteries here are already reduced to distributions, so two descriptions with identical
outcome probabilities denote the same alternative.

Source: Yoav Shoham and Kevin Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html), Revision 1.1 (2010), §3.1.2, “Preferences and utility,” Lemma 3.1.6, pp. 51–52 (strict comparisons away from a separating probability). Uniqueness and the extremal formulas are proved here.
-/

@[expose] public section

namespace MathlibExt.Economics.ExpectedUtility

open Convexity Set
open scoped unitInterval

variable {X : Type*}

/-- **A standard lottery mixes two sure prizes.** For prizes $b,w$ and a probability $p\in[0,1]$,
the point mass at $b$ has mixing weight $p$, and the point mass at $w$ has mixing weight $1-p$. If
the prizes coincide, the lottery is the point mass at that prize.

Source: Shoham and Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html), Revision 1.1 (2010), §3.1.2, Lemma 3.1.6, p. 51 (two-prize lottery). -/
noncomputable def standardLottery (best worst : X) (p : I) : StdSimplex ℝ X :=
  mix p.val p.property.1 p.property.2 (.single best) (.single worst)

/-- **A cutoff separates the two strict rankings.** Below $p$ the middle prize beats the
standard lottery; above $p$ the standard lottery beats the middle prize. Neither condition
prescribes the comparison at $p$ itself.

Source: Shoham and Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html), Revision 1.1 (2010), §3.1.2, Lemma 3.1.6 and following discussion, pp. 51–52 (separation without indifference). -/
def IsStandardLotteryCutoff (R : StdSimplex ℝ X → StdSimplex ℝ X → Prop) (best middle worst : X)
    (p : I) : Prop :=
  (∀ q < p, StrictPref R (.single middle) (standardLottery best worst q)) ∧
  ∀ q > p, StrictPref R (standardLottery best worst q) (.single middle)

/-- **Strictly increasing standard lotteries have a unique probability cutoff.** Suppose a
complete transitive preference ranks the sure prizes $b\succ m\succ w$. Suppose raising the
probability of $b$ in a lottery on $b,w$ strictly improves it. There is a unique $p\in[0,1]$
separating the probabilities where the middle prize wins from those where the standard lottery
wins, with no requirement at $p$. This $p$ is both the supremum of the strictly worse lottery
weights and the infimum of the strictly better ones.

Source: Yoav Shoham and Kevin Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html), Revision 1.1 (2010), §3.1.2, Lemma 3.1.6, pp. 51–52 (existence and strict rankings off the cutoff). The supremum and infimum identities and uniqueness using only monotonicity on the specified segment are proved here. -/
theorem exists_unique_standard_lottery_cutoff {R : StdSimplex ℝ X → StdSimplex ℝ X → Prop}
    (hR : IsPreferenceRelation R) (b m w : X)
    (hbm : StrictPref R (.single b) (.single m)) (hmw : StrictPref R (.single m) (.single w))
    (hmono : ∀ p q : I, p < q → StrictPref R (standardLottery b w q) (standardLottery b w p)) :
    ∃ p : I,
      (p : ℝ) = sSup (lowerMixtureContour (StrictPref R) (.single b) (.single w) (.single m)) ∧
      (p : ℝ) = sInf (upperMixtureContour (StrictPref R) (.single b) (.single w) (.single m)) ∧
      ∀ q, IsStandardLotteryCutoff R b m w q ↔ q = p := by
  let M : StdSimplex ℝ X := .single m
  let L := lowerMixtureContour (StrictPref R) (.single b) (.single w) M
  let H := upperMixtureContour (StrictPref R) (.single b) (.single w) M
  have hzero : (0 : ℝ) ∈ L :=
    ⟨le_rfl, zero_le_one, by rw [mix_zero]; exact hmw⟩
  have hone : (1 : ℝ) ∈ H :=
    ⟨zero_le_one, le_rfl, by rw [mix_one]; exact hbm⟩
  have hL := lowerMixtureContour_subset_Icc (StrictPref R) (.single b) (.single w) M
  have hH := upperMixtureContour_subset_Icc (StrictPref R) (.single b) (.single w) M
  have hbound : BddAbove L := ⟨1, fun _ ha => (hL ha).2⟩
  let p : I := ⟨sSup L, le_csSup hbound hzero, csSup_le ⟨0, hzero⟩ (fun _ ha => (hL ha).2)⟩
  have hcut : IsStandardLotteryCutoff R b m w p := by
    constructor
    · intro q hq
      obtain ⟨r, hr, hqr⟩ := exists_lt_of_lt_csSup ⟨0, hzero⟩ (show q.val < sSup L from hq)
      obtain ⟨hr0, hr1, hMr⟩ := hr
      have hrq := hmono q ⟨r, hr0, hr1⟩ hqr
      exact ⟨hR.2 _ _ _ hMr.1 hrq.1, fun h => hrq.2 (hR.2 _ _ _ h hMr.1)⟩
    · intro q hq
      obtain ⟨r, hpr, hrq⟩ := exists_between hq
      have hnot : ¬ StrictPref R M (standardLottery b w r) := fun h =>
        (not_le.mpr hpr) (le_csSup hbound ⟨r.property.1, r.property.2, h⟩)
      have hrM : R (standardLottery b w r) M := by
        by_contra h
        exact hnot ⟨(hR.1 _ _).resolve_right h, h⟩
      have hqr := hmono r q hrq
      exact ⟨hR.2 _ _ _ hqr.1 hrM, fun h => hqr.2 (hR.2 _ _ _ hrM h)⟩
  refine ⟨p, rfl, le_antisymm ?_ ?_, ?_⟩
  · apply le_csInf ⟨1, hone⟩
    rintro r ⟨hr0, hr1, hrM⟩
    by_contra! hr
    exact hrM.2 (hcut.1 ⟨r, hr0, hr1⟩ hr).1
  · by_contra! h
    obtain ⟨r, hpr, hr⟩ := exists_between h
    have hb : BddBelow H := ⟨0, fun _ ha => (hH ha).1⟩
    let q : I := ⟨r, p.property.1.trans hpr.le, hr.le.trans (csInf_le hb hone)⟩
    exact hr.not_ge (csInf_le hb ⟨q.property.1, q.property.2, hcut.2 q hpr⟩)
  · intro q
    refine ⟨fun hq => ?_, fun e => e ▸ hcut⟩
    rcases lt_trichotomy q p with h | e | h
    · obtain ⟨r, hqr, hrp⟩ := exists_between h
      exact ((hcut.1 r hrp).2 (hq.2 r hqr).1).elim
    · exact e
    · obtain ⟨r, hpr, hrq⟩ := exists_between h
      exact ((hq.1 r hrq).2 (hcut.2 r hpr).1).elim

end MathlibExt.Economics.ExpectedUtility
