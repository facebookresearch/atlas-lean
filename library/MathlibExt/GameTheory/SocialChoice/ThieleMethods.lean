/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.ApprovalCommittee
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Rat.Cast.Order

/-!
# Thiele methods for approval committee elections

We use the increment convention of Aziz et al., §2.1. Summing these increments gives the
satisfaction function in Lackner and Skowron, §2.2, Rule 3.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.ApprovalCommittee

/-- **Thiele satisfaction.** With real marginal weights $w_0,w_1,\ldots$, a voter with $r$
approved representatives receives $\sum_{j=0}^{r-1} w_j$, including zero when $r=0$.
This is the cumulative score of Aziz et al., §2.1, extended to arbitrary real weights. -/
noncomputable def thieleSatisfaction (w : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.range r, w j

/-- **Thiele score.** For a finite electorate with approval ballots $A_i$, the score of a
committee $W$ is the sum over voters of the first $|A_i\cap W|$ marginal weights. The sum
is zero for an empty electorate. See Lackner and Skowron, §2.2, Rule 3. -/
noncomputable def thieleScore {V C : Type*} [Fintype V] [DecidableEq C]
    (w : ℕ → ℝ) (A : V → Finset C) (W : Finset C) : ℝ :=
  ∑ i, thieleSatisfaction w (A i ∩ W).card

/-- **Thiele methods for approval committee elections.** Given finite sets of voters and
candidates $C$, approval ballots $A_i$, and $1\le k\le |C|$, the winning committees are all
size-$k$ maximizers of the Thiele score. For nonnegative real marginal weights normalized by
$w_0=1$, this set is nonempty, satisfaction is nondecreasing, its increment from $j$ to $j+1$
is $w_j$, and its increments are nonincreasing if the weights are. The weights
$(1,1,\ldots)$ give approval voting; $(1,0,0,\ldots)$ maximizes the number of voters with an
approved representative (Chamberlin–Courant); and $w_j=1/(j+1)$ gives proportional approval
voting. Positive committee size and first-weight normalization are kept as election conventions;
the existence argument uses only $k\le |C|$.

Sources: Aziz et al., *Justified Representation in Approval-Based Committee Voting*, §2–2.1;
Lackner and Skowron, *Multi-Winner Voting with Approval Preferences*, §2.2, Rules 3–4. -/
noncomputable def thieleApprovalCommittee {V C : Type*} [Fintype V] [Fintype C]
    [DecidableEq C] (A : V → Finset C) (k : ℕ) (_hk₁ : 1 ≤ k)
    (hkC : k ≤ Fintype.card C) :
    {method : (ℕ → ℝ) → Set (Finset C) //
      (∀ w : ℕ → ℝ, (∀ j, 0 ≤ w j) → w 0 = 1 →
        (∀ W : Finset C, W ∈ method w ↔
          W.card = k ∧ ∀ W' : Finset C, W'.card = k →
            thieleScore w A W' ≤ thieleScore w A W) ∧
        (method w).Nonempty ∧
        Monotone (thieleSatisfaction w) ∧
        (∀ j : ℕ, thieleSatisfaction w (j + 1) - thieleSatisfaction w j = w j) ∧
        (Antitone w → Antitone (fun j : ℕ =>
          thieleSatisfaction w (j + 1) - thieleSatisfaction w j))) ∧
      method (fun _ => 1) = {W | IsAVCommittee A k W} ∧
      method (fun j => if j = 0 then 1 else 0) =
        {W | W.card = k ∧ ∀ W' : Finset C, W'.card = k →
          (Finset.univ.filter fun i => (A i ∩ W').Nonempty).card ≤
            (Finset.univ.filter fun i => (A i ∩ W).Nonempty).card} ∧
      method (fun j => 1 / ((j + 1 : ℕ) : ℝ)) = {W | IsPAVCommittee A k W}} := by
  refine ⟨fun w => {W | W.card = k ∧ ∀ W' : Finset C, W'.card = k →
    thieleScore w A W' ≤ thieleScore w A W}, ?_, ?_, ?_, ?_⟩
  · intro w hw _
    have step (j : ℕ) : thieleSatisfaction w (j + 1) = thieleSatisfaction w j + w j :=
      Finset.sum_range_succ ..
    have inc (j : ℕ) : thieleSatisfaction w (j + 1) - thieleSatisfaction w j = w j := by
      rw [step, add_sub_cancel_left]
    refine ⟨fun _ => Iff.rfl, ?_, monotone_nat_of_le_succ (fun j => ?_), inc, ?_⟩
    · have hne : ((Finset.univ : Finset C).powersetCard k).Nonempty :=
        Finset.powersetCard_nonempty.mpr (by simpa using hkC)
      obtain ⟨W, hW, hmax⟩ := Finset.exists_max_image _ (thieleScore w A) hne
      exact ⟨W, (Finset.mem_powersetCard.mp hW).2, fun W' hW' =>
        hmax W' (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hW'⟩)⟩
    · rw [step]; exact le_add_of_nonneg_right (hw j)
    · simpa only [inc] using (id : Antitone w → Antitone w)
  · have av (W : Finset C) : thieleScore (fun _ => 1) A W = avScore A W := by
      simp [thieleScore, thieleSatisfaction, avScore_eq_sum_card_inter]
    ext W
    simp only [Set.mem_ofPred_eq, IsAVCommittee, av, Nat.cast_le]
  · have cc (W : Finset C) : thieleScore (fun j => if j = 0 then 1 else 0) A W =
        ((Finset.univ.filter fun i => (A i ∩ W).Nonempty).card : ℝ) := by
      simp only [thieleScore, thieleSatisfaction, Finset.sum_ite_eq', Finset.mem_range,
        Finset.card_pos, Finset.sum_boole]
    ext W
    simp only [Set.mem_ofPred_eq, cc, Nat.cast_le]
  · have pav (W : Finset C) : thieleScore (fun j => 1 / ((j + 1 : ℕ) : ℝ)) A W =
        pavScore A W := by
      simp [thieleScore, thieleSatisfaction, pavScore, harmonic, Finset.inter_comm W, one_div]
    ext W
    simp only [Set.mem_ofPred_eq, IsPAVCommittee, pav, Rat.cast_le]

end MathlibExt.GameTheory.SocialChoice.ApprovalCommittee
