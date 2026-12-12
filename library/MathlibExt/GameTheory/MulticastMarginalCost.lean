/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MulticastCostSharing
public import MathlibExt.GameTheory.MechanismDesign.VCG
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The marginal-cost multicast mechanism

On a fixed multicast tree with nonnegative link costs, the marginal-cost mechanism serves the
largest set of receivers that maximizes the net welfare at the reported values, and charges each
served receiver its reported value minus the drop of the maximum net welfare when that value is
replaced by `0`. Net welfare is supermodular, so the welfare-maximizing sets are closed under
union and the largest one exists; the charges are the receivers' payments in a
Vickrey–Clarke–Groves mechanism whose agents are the receivers and the network, whose value for a
set of served receivers is minus its cost. The mechanism maximizes net welfare, is strategyproof,
makes no positive transfers, satisfies voluntary participation, and need not be budget-balanced.

## Main definitions

* `MulticastInstance.marginalCostMechanism`: the marginal-cost mechanism of a multicast
  cost-sharing problem.

## Main results

* `MulticastInstance.marginalCostMechanism_efficient_strategyproof`: supermodularity of net
  welfare, the union of welfare-maximizing sets, the largest one, and the properties of the
  marginal-cost mechanism, with an instance at which it is not budget-balanced.

## Implementation notes

* The Vickrey–Clarke–Groves mechanism is `MechanismDesign.VCG` with the agents `Option Receiver`:
  `none` is the network, whose valuation `-c(R)` is fixed, and `some j` the receiver `j`, whose
  valuation of a set is its reported value if it belongs to the set and `0` otherwise. Its welfare
  is the net welfare, and its outcome rule is the largest welfare maximizer (`vcgRule`).

## References

* J. Feigenbaum, C. Papadimitriou and S. Shenker, *Sharing the Cost of Multicast Transmissions*,
  Journal of Computer and System Sciences 63(1) (2001), 21–41 (not read); the STOC 2000 version,
  as posted by J. Feigenbaum (the version read): §2.1 (p. 219) and §2.2 with Equation (1)
  (p. 220).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators NNReal

namespace MathlibExt.GameTheory.Multicast

open MechanismDesign

variable {V Receiver : Type*} [Fintype Receiver] [DecidableEq Receiver]

-- The utility of receiver `j`, with true value `t`, under the reports `b`: its value minus its
-- charge if it is served, and `0` otherwise.
@[nolint docBlame]
noncomputable def Mechanism.utility (M : Mechanism Receiver) (t : ℝ≥0) (b : Receiver → ℝ≥0)
    (j : Receiver) : ℝ :=
  if h : j ∈ M.served b then (t : ℝ) - (M.charge b ⟨j, h⟩ : ℝ) else 0

open Classical in
-- The union of the welfare-maximizing sets of served receivers, for a valuation profile of the
-- network (`none`) and the receivers.
@[nolint docBlame]
noncomputable def vcgRule (v : Option Receiver → Finset Receiver → ℝ) : Finset Receiver :=
  (Finset.univ.filter fun R => ∀ S, VCG.welfare v S ≤ VCG.welfare v R).sup id

namespace MulticastInstance

-- The cost is submodular.
theorem cost_union_add_cost_inter_le {W Rcv : Type*} [Finite Rcv] [DecidableEq Rcv]
    (I : MulticastInstance W Rcv) (R S : Finset Rcv) :
    I.cost (R ∪ S) + I.cost (R ∩ S) ≤ I.cost R + I.cost S := by
  classical
  have hu : I.deliveryEdges (R ∪ S) = I.deliveryEdges R ∪ I.deliveryEdges S := by
    simp only [deliveryEdges]
    exact Finset.union_biUnion
  have hi : I.deliveryEdges (R ∩ S) ⊆ I.deliveryEdges R ∩ I.deliveryEdges S := by
    simp only [deliveryEdges]
    exact Finset.subset_inter
      (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.inter_subset_left)
      (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.inter_subset_right)
  simp only [cost]
  rw [hu]
  exact (add_le_add le_rfl (Finset.sum_le_sum_of_subset (f := fun e => I.linkCost e) hi)).trans
    (Finset.sum_union_inter (s₁ := I.deliveryEdges R) (s₂ := I.deliveryEdges S)
      (f := fun e => I.linkCost e)).le

variable (I : MulticastInstance V Receiver)

omit [Fintype Receiver] [DecidableEq Receiver] in
-- The same problem with the receivers' values replaced by `b`.
@[nolint docBlame]
def withValue [Finite Receiver] (b : Receiver → ℝ≥0) : MulticastInstance V Receiver :=
  { I with value := b }

omit [DecidableEq Receiver] in
-- The net welfare at the values `b`.
theorem netWelfare_withValue (b : Receiver → ℝ≥0) (R : Finset Receiver) :
    (I.withValue b).netWelfare R = ∑ j ∈ R, (b j : ℝ) - (I.cost R : ℝ) := rfl

-- The maximum net welfare at the values `b`.
@[nolint docBlame]
noncomputable def maxNetWelfare (b : Receiver → ℝ≥0) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun R => (I.withValue b).netWelfare R

open Classical in
-- The union of the sets of receivers that maximize the net welfare at the values `b`.
@[nolint docBlame]
noncomputable def efficientSet (b : Receiver → ℝ≥0) : Finset Receiver :=
  (Finset.univ.filter fun R =>
    ∀ S, (I.withValue b).netWelfare S ≤ (I.withValue b).netWelfare R).sup id

-- The net welfare is supermodular.
theorem netWelfare_add_netWelfare_le (b : Receiver → ℝ≥0) (R S : Finset Receiver) :
    (I.withValue b).netWelfare R + (I.withValue b).netWelfare S ≤
      (I.withValue b).netWelfare (R ∪ S) + (I.withValue b).netWelfare (R ∩ S) := by
  simp only [netWelfare_withValue]
  have h1 := Finset.sum_union_inter (s₁ := R) (s₂ := S) (f := fun j => (b j : ℝ))
  have h2 : ((I.cost (R ∪ S) : ℝ) + I.cost (R ∩ S)) ≤ I.cost R + I.cost S := by
    exact_mod_cast I.cost_union_add_cost_inter_le R S
  linarith

-- The union of two welfare-maximizing sets maximizes the welfare.
theorem isMax_union {b : Receiver → ℝ≥0} {R S : Finset Receiver}
    (hR : ∀ T, (I.withValue b).netWelfare T ≤ (I.withValue b).netWelfare R)
    (hS : ∀ T, (I.withValue b).netWelfare T ≤ (I.withValue b).netWelfare S) :
    ∀ T, (I.withValue b).netWelfare T ≤ (I.withValue b).netWelfare (R ∪ S) := by
  intro T
  have := I.netWelfare_add_netWelfare_le b R S
  have h1 := hR (R ∩ S)
  have h2 := hS R
  have h3 := hR T
  linarith

omit [DecidableEq Receiver] in
-- Some set maximizes the net welfare.
theorem exists_isMax (b : Receiver → ℝ≥0) :
    ∃ R, ∀ T, (I.withValue b).netWelfare T ≤ (I.withValue b).netWelfare R := by
  obtain ⟨R, -, hR⟩ := Finset.exists_max_image Finset.univ
    (fun R => (I.withValue b).netWelfare R) Finset.univ_nonempty
  exact ⟨R, fun T => hR T (Finset.mem_univ T)⟩

-- The union of the welfare-maximizing sets maximizes the welfare.
theorem efficientSet_isMax (b : Receiver → ℝ≥0) :
    ∀ T, (I.withValue b).netWelfare T ≤ (I.withValue b).netWelfare (I.efficientSet b) := by
  classical
  obtain ⟨R₀, hR₀⟩ := I.exists_isMax b
  have hne : (Finset.univ.filter fun R =>
      ∀ S, (I.withValue b).netWelfare S ≤ (I.withValue b).netWelfare R).Nonempty :=
    ⟨R₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hR₀⟩⟩
  unfold efficientSet
  convert Finset.sup'_induction hne id
    (p := fun R => ∀ T, (I.withValue b).netWelfare T ≤ (I.withValue b).netWelfare R)
    (fun R₁ h₁ R₂ h₂ => I.isMax_union h₁ h₂) (fun R hR => (Finset.mem_filter.1 hR).2) using 3
  exact (Finset.sup'_eq_sup hne id).symm

-- Every welfare-maximizing set is contained in their union.
theorem subset_efficientSet {b : Receiver → ℝ≥0} {S : Finset Receiver}
    (hS : ∀ T, (I.withValue b).netWelfare T ≤ (I.withValue b).netWelfare S) :
    S ⊆ I.efficientSet b := by
  classical
  unfold efficientSet
  exact Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS⟩)

omit [DecidableEq Receiver] in
-- The net welfare of any set is at most the maximum net welfare.
theorem netWelfare_le_maxNetWelfare (b : Receiver → ℝ≥0) (R : Finset Receiver) :
    (I.withValue b).netWelfare R ≤ I.maxNetWelfare b :=
  Finset.le_sup' (fun R => (I.withValue b).netWelfare R) (Finset.mem_univ R)

-- The maximum net welfare is the net welfare of the union of the welfare-maximizing sets.
theorem maxNetWelfare_eq (b : Receiver → ℝ≥0) :
    I.maxNetWelfare b = (I.withValue b).netWelfare (I.efficientSet b) :=
  le_antisymm (Finset.sup'_le _ _ fun R _ => I.efficientSet_isMax b R)
    (I.netWelfare_le_maxNetWelfare b _)

-- Replacing the value of `j` by `0` lowers the net welfare of `R` by that value if `j ∈ R`.
theorem netWelfare_update_zero (b : Receiver → ℝ≥0) (j : Receiver) (R : Finset Receiver) :
    (I.withValue (Function.update b j 0)).netWelfare R =
      (I.withValue b).netWelfare R - if j ∈ R then (b j : ℝ) else 0 := by
  simp only [netWelfare_withValue]
  have h : ∀ k, ((Function.update b j 0 k : ℝ≥0) : ℝ) =
      (b k : ℝ) - if k = j then (b j : ℝ) else 0 := by
    intro k
    by_cases hk : k = j
    · subst hk
      simp
    · simp [hk]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  ring

-- Replacing the value of `j` by `0` does not raise the maximum net welfare.
theorem maxNetWelfare_update_zero_le (b : Receiver → ℝ≥0) (j : Receiver) :
    I.maxNetWelfare (Function.update b j 0) ≤ I.maxNetWelfare b := by
  refine Finset.sup'_le _ _ fun R _ => ?_
  rw [netWelfare_update_zero]
  have h0 : 0 ≤ if j ∈ R then (b j : ℝ) else 0 := by split_ifs <;> simp
  linarith [I.netWelfare_le_maxNetWelfare b R]

-- For a receiver outside the largest welfare-maximizing set, replacing its value by `0` does not
-- change the maximum net welfare.
theorem maxNetWelfare_update_zero_of_notMem {b : Receiver → ℝ≥0} {j : Receiver}
    (hj : j ∉ I.efficientSet b) :
    I.maxNetWelfare (Function.update b j 0) = I.maxNetWelfare b := by
  refine le_antisymm (I.maxNetWelfare_update_zero_le b j) ?_
  have := I.netWelfare_le_maxNetWelfare (Function.update b j 0) (I.efficientSet b)
  rw [netWelfare_update_zero, ← maxNetWelfare_eq] at this
  simpa [hj] using this

-- For a receiver in the largest welfare-maximizing set, its value is at least the drop of the
-- maximum net welfare when its value is replaced by `0`.
theorem charge_nonneg (b : Receiver → ℝ≥0) {j : Receiver} (hj : j ∈ I.efficientSet b) :
    0 ≤ (b j : ℝ) - (I.maxNetWelfare b - I.maxNetWelfare (Function.update b j 0)) := by
  have := I.netWelfare_le_maxNetWelfare (Function.update b j 0) (I.efficientSet b)
  rw [netWelfare_update_zero, ← maxNetWelfare_eq] at this
  simp only [hj, ite_true] at this
  linarith

/-- **Marginal-cost multicast mechanism.** For a multicast cost-sharing problem on a fixed tree with
nonnegative link costs and finitely many receivers, write, at nonnegative reported values $u$,
$\mathrm{NW}_u(R) = \sum_{j \in R} u_j - c(R)$ for the net welfare of serving the set of receivers
$R$, where $c(R)$ is the cost of the links used to serve it, $W(u) = \max_R \mathrm{NW}_u(R)$ for
the maximum net welfare, and $u^{j \to 0}$ for $u$ with $u_j$ replaced by $0$. The marginal-cost
mechanism serves the union $R^*(u)$ of the sets of receivers that maximize $\mathrm{NW}_u$, and
charges each served receiver $j$

$$
x_j(u) = u_j - \bigl(W(u) - W(u^{j \to 0})\bigr).
$$

Source: introduced here, for the marginal-cost mechanism of J. Feigenbaum, C. Papadimitriou and
S. Shenker, *Sharing the Cost of Multicast Transmissions*, Proceedings of the 32nd Annual ACM
Symposium on Theory of Computing (STOC 2000), as posted by J. Feigenbaum: §2.2 and Equation (1)
(p. 220), which states it with the largest efficient set and with the charge formula for every
receiver.
-/
noncomputable def marginalCostMechanism : Mechanism Receiver where
  served b := I.efficientSet b
  charge b j := ⟨(b j : ℝ) - (I.maxNetWelfare b - I.maxNetWelfare (Function.update b j 0)),
    I.charge_nonneg b j.2⟩

-- The utility of a receiver under the marginal-cost mechanism.
theorem utility_marginalCostMechanism (t : ℝ≥0) (b : Receiver → ℝ≥0) (j : Receiver) :
    I.marginalCostMechanism.utility t b j =
      if j ∈ I.efficientSet b then
        (t : ℝ) - ((b j : ℝ) - (I.maxNetWelfare b - I.maxNetWelfare (Function.update b j 0)))
      else 0 := by
  by_cases h : j ∈ I.efficientSet b
  · simp [Mechanism.utility, marginalCostMechanism, h]
    rfl
  · simp [Mechanism.utility, marginalCostMechanism, h]

-- The valuations of the network (`none`), minus the cost, and of the receivers at the values `b`.
@[nolint docBlame]
noncomputable def vcgProfile (b : Receiver → ℝ≥0) : Option Receiver → Finset Receiver → ℝ
  | none, R => -(I.cost R : ℝ)
  | some j, R => if j ∈ R then (b j : ℝ) else 0

-- The welfare of the valuation profile is the net welfare.
theorem welfare_vcgProfile (b : Receiver → ℝ≥0) (R : Finset Receiver) :
    VCG.welfare (I.vcgProfile b) R = (I.withValue b).netWelfare R := by
  rw [VCG.welfare, Fintype.sum_option, netWelfare_withValue]
  simp only [vcgProfile]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  ring

-- The VCG outcome at the valuation profile is the largest welfare-maximizing set.
theorem vcgRule_vcgProfile (b : Receiver → ℝ≥0) :
    vcgRule (I.vcgProfile b) = I.efficientSet b := by
  simp only [vcgRule, efficientSet, welfare_vcgProfile]

-- The welfare of the others than receiver `j` is the net welfare with its value replaced by `0`.
theorem othersWelfare_vcgProfile (b : Receiver → ℝ≥0) (j : Receiver) (R : Finset Receiver) :
    VCG.othersWelfare (I.vcgProfile b) (some j) R =
      (I.withValue (Function.update b j 0)).netWelfare R := by
  have h := VCG.welfare_eq (I.vcgProfile b) (some j) R
  rw [welfare_vcgProfile] at h
  rw [netWelfare_update_zero, h]
  simp only [vcgProfile]
  ring

-- The Clarke pivot term of receiver `j` is the maximum net welfare with its value replaced by `0`.
theorem clarkePivot_vcgProfile (b : Receiver → ℝ≥0) (j : Receiver) :
    VCG.clarkePivot (some j) (I.vcgProfile b) = I.maxNetWelfare (Function.update b j 0) := by
  simp only [VCG.clarkePivot, othersWelfare_vcgProfile, maxNetWelfare]

-- The VCG payment of receiver `j` with Clarke pivot terms.
theorem grovesPayment_vcgProfile (b : Receiver → ℝ≥0) (j : Receiver) :
    VCG.grovesPayment vcgRule VCG.clarkePivot (I.vcgProfile b) (some j) =
      if j ∈ I.efficientSet b then
        (b j : ℝ) - (I.maxNetWelfare b - I.maxNetWelfare (Function.update b j 0))
      else 0 := by
  rw [VCG.grovesPayment, clarkePivot_vcgProfile, vcgRule_vcgProfile, othersWelfare_vcgProfile,
    netWelfare_update_zero, ← maxNetWelfare_eq]
  split_ifs with h
  · ring
  · rw [I.maxNetWelfare_update_zero_of_notMem h]
    ring

-- A report `r` of receiver `j` changes its valuation in the profile, and nothing else.
theorem update_vcgProfile (b : Receiver → ℝ≥0) (j : Receiver) (r : ℝ≥0) :
    Function.update (I.vcgProfile b) (some j) (fun R => if j ∈ R then (r : ℝ) else 0) =
      I.vcgProfile (Function.update b j r) := by
  funext k R
  cases k with
  | none => simp [vcgProfile]
  | some k =>
    by_cases hk : k = j
    · subst hk
      simp [vcgProfile]
    · simp [vcgProfile, hk]

end MulticastInstance

/-! ### A link shared by two receivers -/

open SimpleGraph

-- One link of cost `1` from the source `0` to the vertex `1`, where both receivers, of value `1`,
-- are located.
private noncomputable abbrev sharedLink : MulticastInstance (Fin 2) (Fin 2) where
  tree := starGraph 0
  isTree := isTree_starGraph 0
  root := 0
  linkCost _ := 1
  receiverAt _ := 1
  value _ := 1

private theorem sharedLink_adj : (starGraph (0 : Fin 2)).Adj 0 1 := by decide

private def sharedLinkPath : (starGraph (0 : Fin 2)).Walk 0 1 := .cons sharedLink_adj .nil

private theorem sharedLinkPath_isPath : sharedLinkPath.IsPath := by
  rw [Walk.isPath_def]
  change ([0, 1] : List (Fin 2)).Nodup
  decide

private theorem sharedLink_chosenPath (j : Fin 2) :
    (sharedLink.isTree.existsUnique_path sharedLink.root (sharedLink.receiverAt j)).exists.choose =
      sharedLinkPath :=
  let h := sharedLink.isTree.existsUnique_path sharedLink.root (sharedLink.receiverAt j)
  h.unique h.exists.choose_spec sharedLinkPath_isPath

private theorem sharedLink_cost (R : Finset (Fin 2)) :
    (sharedLink.cost R : ℝ) = if R = ∅ then 0 else 1 := by
  classical
  have hd : ∀ e, e ∈ sharedLink.deliveryEdges R ↔ R.Nonempty ∧ e = ⟨s(0, 1), sharedLink_adj⟩ := by
    intro e
    simp only [MulticastInstance.deliveryEdges, Finset.mem_biUnion]
    constructor
    · rintro ⟨j, hj, he⟩
      rw [sharedLink_chosenPath j] at he
      refine ⟨⟨j, hj⟩, ?_⟩
      simpa [sharedLinkPath, ← Subtype.val_inj] using he
    · rintro ⟨⟨j, hj⟩, rfl⟩
      refine ⟨j, hj, ?_⟩
      rw [sharedLink_chosenPath j]
      simp [sharedLinkPath]
  have hd' : sharedLink.deliveryEdges R = if R = ∅ then ∅ else {⟨s(0, 1), sharedLink_adj⟩} := by
    ext e
    rw [hd e]
    split_ifs with hR
    · simp [hR]
    · simp [Finset.nonempty_iff_ne_empty.2 hR]
  rw [MulticastInstance.cost, hd']
  split_ifs <;> simp

private theorem sharedLink_netWelfare (R : Finset (Fin 2)) :
    (sharedLink.withValue fun _ => 1).netWelfare R = R.card - if R = ∅ then 0 else 1 := by
  rw [MulticastInstance.netWelfare_withValue, sharedLink_cost]
  simp

private theorem sharedLink_maxNetWelfare : sharedLink.maxNetWelfare (fun _ => 1) = 1 := by
  refine le_antisymm (Finset.sup'_le _ _ fun R _ => ?_) ?_
  · rw [sharedLink_netWelfare]
    split_ifs with hR
    · simp [hR]
    · have : (R.card : ℝ) ≤ 2 := by exact_mod_cast (Finset.card_le_univ R).trans (by simp)
      linarith
  · have := sharedLink.netWelfare_le_maxNetWelfare (fun _ => 1) Finset.univ
    rw [sharedLink_netWelfare] at this
    have hne : (Finset.univ : Finset (Fin 2)) ≠ ∅ := Finset.univ_nonempty.ne_empty
    simp only [hne, ite_false, Finset.card_univ, Fintype.card_fin] at this
    norm_num at this
    exact this

private theorem sharedLink_maxNetWelfare_update (j : Fin 2) :
    sharedLink.maxNetWelfare (Function.update (fun _ => 1) j 0) = 0 := by
  refine le_antisymm (Finset.sup'_le _ _ fun R _ => ?_) ?_
  · rw [MulticastInstance.netWelfare_withValue, sharedLink_cost]
    split_ifs with hR
    · simp [hR]
    · have hsum : ∑ k ∈ R, ((Function.update (fun _ => (1 : ℝ≥0)) j 0 k : ℝ≥0) : ℝ) ≤ 1 := by
        calc ∑ k ∈ R, ((Function.update (fun _ => (1 : ℝ≥0)) j 0 k : ℝ≥0) : ℝ)
            ≤ ∑ k, ((Function.update (fun _ => (1 : ℝ≥0)) j 0 k : ℝ≥0) : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R) fun _ _ _ => by simp
          _ = 1 := by
              fin_cases j <;> simp [Fin.sum_univ_two, Function.update_apply]
      linarith
  · have := sharedLink.netWelfare_le_maxNetWelfare (Function.update (fun _ => 1) j 0) ∅
    simpa [MulticastInstance.netWelfare_withValue, sharedLink_cost] using this

private theorem sharedLink_not_budgetBalanced :
    ∑ j, (sharedLink.marginalCostMechanism.charge (fun _ => 1) j : ℝ) ≠
      (sharedLink.cost (sharedLink.marginalCostMechanism.served fun _ => 1) : ℝ) := by
  have hcharge : ∀ j, (sharedLink.marginalCostMechanism.charge (fun _ => 1) j : ℝ) = 0 := by
    intro j
    change (1 : ℝ) - (sharedLink.maxNetWelfare (fun _ => 1) -
      sharedLink.maxNetWelfare (Function.update (fun _ => 1) (j : Fin 2) 0)) = 0
    rw [sharedLink_maxNetWelfare, sharedLink_maxNetWelfare_update]
    norm_num
  have hserved : sharedLink.marginalCostMechanism.served (fun _ => 1) = Finset.univ := by
    refine Finset.eq_univ_of_forall fun j => ?_
    refine sharedLink.subset_efficientSet (S := Finset.univ) (fun T => ?_) (Finset.mem_univ j)
    have hne : (Finset.univ : Finset (Fin 2)) ≠ ∅ := Finset.univ_nonempty.ne_empty
    have := sharedLink.netWelfare_le_maxNetWelfare (fun _ => 1) T
    rw [sharedLink_maxNetWelfare] at this
    rw [sharedLink_netWelfare Finset.univ]
    simp only [hne, ite_false, Finset.card_univ, Fintype.card_fin]
    norm_num
    exact this
  have hne : (Finset.univ : Finset (Fin 2)) ≠ ∅ := Finset.univ_nonempty.ne_empty
  rw [Finset.sum_eq_zero fun j _ => hcharge j, hserved, sharedLink_cost]
  simp [hne]

namespace MulticastInstance

variable (I : MulticastInstance V Receiver)

/-- **The marginal-cost multicast mechanism maximizes net welfare and is strategyproof.** Consider a
multicast cost-sharing problem on a fixed tree with nonnegative link costs and finitely many
receivers. At nonnegative reported values $u$, write
$\mathrm{NW}_u(R) = \sum_{j \in R} u_j - c(R)$ for the net welfare of serving the set of receivers
$R$, where $c(R)$ is the cost of the links used to serve it, $W(u)$ for its maximum over all sets,
and $u^{j \to 0}$ for $u$ with $u_j$ replaced by $0$. A receiver's utility, at its true value, is
that value minus its charge if it is served, and $0$ otherwise.
1. The net welfare is supermodular: for all sets of receivers $R$ and $S$,
   $\mathrm{NW}_u(R) + \mathrm{NW}_u(S) \le \mathrm{NW}_u(R \cup S) + \mathrm{NW}_u(R \cap S)$.
2. The union of two sets that maximize the net welfare maximizes it.
3. Exactly one set maximizes the net welfare and contains every set that maximizes it.
4. The marginal-cost mechanism serves that set, and its set of served receivers maximizes the net
   welfare at the reported values.
5. The charge of a served receiver $j$ is $u_j - (W(u) - W(u^{j \to 0}))$, and this amount is
   nonnegative (no positive transfers).
6. For every receiver, its charge if it is served, and $0$ otherwise, is its payment in the
   Vickrey–Clarke–Groves mechanism with Clarke pivot terms, with the largest welfare-maximizing set
   as outcome, whose agents are the receivers, each valuing a set at its reported value if it
   belongs to the set and at $0$ otherwise, and the network, valuing a set at minus its cost.
7. The mechanism is strategyproof: whatever the reports of the others, no receiver gets a higher
   utility, at its true value, by reporting another value.
8. It satisfies voluntary participation: a receiver reporting its true value gets a nonnegative
   utility.
9. It is not budget-balanced in general: for some problem and some reported values, the charges do
   not add up to the cost of serving the served receivers.

Source: derived here, for the submodularity of the cost and the properties of the marginal-cost
mechanism of J. Feigenbaum, C. Papadimitriou and S. Shenker, *Sharing the Cost of Multicast
Transmissions*, Journal of Computer and System Sciences 63(1) (2001), 21–41 (not read); numbering
of the STOC 2000 version, as posted by J. Feigenbaum (the version read): §2.1 (p. 219) and §2.2
with Equation (1) (pp. 219–220), which state the submodularity of the cost, the closure of the
efficient sets under union, the largest efficient set, the mechanism as a special case of the
Vickrey–Clarke–Groves mechanisms, its properties and its budget deficit, the last with no
instance.
-/
theorem marginalCostMechanism_efficient_strategyproof :
    (∀ (b : Receiver → ℝ≥0) (R S : Finset Receiver),
      (I.withValue b).netWelfare R + (I.withValue b).netWelfare S ≤
        (I.withValue b).netWelfare (R ∪ S) + (I.withValue b).netWelfare (R ∩ S)) ∧
    (∀ (b : Receiver → ℝ≥0) (R S : Finset Receiver),
      (∀ T, (I.withValue b).netWelfare T ≤ (I.withValue b).netWelfare R) →
      (∀ T, (I.withValue b).netWelfare T ≤ (I.withValue b).netWelfare S) →
      ∀ T, (I.withValue b).netWelfare T ≤ (I.withValue b).netWelfare (R ∪ S)) ∧
    (∀ b : Receiver → ℝ≥0, ∃! R : Finset Receiver,
      (∀ T, (I.withValue b).netWelfare T ≤ (I.withValue b).netWelfare R) ∧
      ∀ S, (∀ T, (I.withValue b).netWelfare T ≤ (I.withValue b).netWelfare S) → S ⊆ R) ∧
    (∀ b : Receiver → ℝ≥0,
      (∀ T, (I.withValue b).netWelfare T ≤
        (I.withValue b).netWelfare (I.marginalCostMechanism.served b)) ∧
      ∀ S, (∀ T, (I.withValue b).netWelfare T ≤ (I.withValue b).netWelfare S) →
        S ⊆ I.marginalCostMechanism.served b) ∧
    (∀ (b : Receiver → ℝ≥0) (j : Receiver) (h : j ∈ I.marginalCostMechanism.served b),
      (I.marginalCostMechanism.charge b ⟨j, h⟩ : ℝ) =
        (b j : ℝ) - (I.maxNetWelfare b - I.maxNetWelfare (Function.update b j 0)) ∧
      0 ≤ (b j : ℝ) - (I.maxNetWelfare b - I.maxNetWelfare (Function.update b j 0))) ∧
    (∀ (b : Receiver → ℝ≥0) (j : Receiver),
      (if h : j ∈ I.marginalCostMechanism.served b then
          (I.marginalCostMechanism.charge b ⟨j, h⟩ : ℝ) else 0) =
        VCG.grovesPayment vcgRule VCG.clarkePivot (I.vcgProfile b) (some j)) ∧
    (∀ (b : Receiver → ℝ≥0) (j : Receiver) (r : ℝ≥0),
      I.marginalCostMechanism.utility (b j) (Function.update b j r) j ≤
        I.marginalCostMechanism.utility (b j) b j) ∧
    (∀ (b : Receiver → ℝ≥0) (j : Receiver), 0 ≤ I.marginalCostMechanism.utility (b j) b j) ∧
    ∃ (I' : MulticastInstance (Fin 2) (Fin 2)) (b : Fin 2 → ℝ≥0),
      ∑ j, (I'.marginalCostMechanism.charge b j : ℝ) ≠
        (I'.cost (I'.marginalCostMechanism.served b) : ℝ) := by
  have hcharge : ∀ (b : Receiver → ℝ≥0) (j : Receiver) (h : j ∈ I.marginalCostMechanism.served b),
      (I.marginalCostMechanism.charge b ⟨j, h⟩ : ℝ) =
        (b j : ℝ) - (I.maxNetWelfare b - I.maxNetWelfare (Function.update b j 0)) :=
    fun _ _ _ => rfl
  refine ⟨fun b R S => I.netWelfare_add_netWelfare_le b R S, fun b R S hR hS => I.isMax_union hR hS,
    fun b => ⟨I.efficientSet b, ⟨I.efficientSet_isMax b, fun S hS => I.subset_efficientSet hS⟩,
      fun R hR => Finset.Subset.antisymm (I.subset_efficientSet hR.1)
        (hR.2 _ (I.efficientSet_isMax b))⟩,
    fun b => ⟨I.efficientSet_isMax b, fun S hS => I.subset_efficientSet hS⟩,
    fun b j h => ⟨hcharge b j h, I.charge_nonneg b h⟩, ?_, ?_, ?_, ?_⟩
  · -- The charge, or `0` for an unserved receiver, is the VCG payment.
    intro b j
    rw [grovesPayment_vcgProfile]
    by_cases h : j ∈ I.efficientSet b
    · have h' : j ∈ I.marginalCostMechanism.served b := h
      simp only [h', h, dite_true, ite_true, hcharge]
    · have h' : j ∉ I.marginalCostMechanism.served b := h
      simp only [h', h, dite_false, ite_false]
  · -- Strategyproofness.
    intro b j r
    have key := VCG.grovesPayment_truthful (f := vcgRule) (h := VCG.clarkePivot)
      VCG.clarkePivot_independent (some j) (I.vcgProfile b)
      (fun R => if j ∈ R then (r : ℝ) else 0) (by
        rw [I.update_vcgProfile, I.vcgRule_vcgProfile, I.vcgRule_vcgProfile, I.welfare_vcgProfile,
          I.welfare_vcgProfile]
        exact I.efficientSet_isMax b _)
    rw [I.update_vcgProfile, I.grovesPayment_vcgProfile, I.grovesPayment_vcgProfile,
      I.vcgRule_vcgProfile, I.vcgRule_vcgProfile, Function.update_idem, Function.update_self] at key
    simp only [vcgProfile] at key
    rw [utility_marginalCostMechanism, utility_marginalCostMechanism]
    simp only [Function.update_idem, Function.update_self] at key ⊢
    split_ifs at key ⊢ <;> linarith
  · -- Voluntary participation.
    intro b j
    rw [utility_marginalCostMechanism]
    split_ifs
    · linarith [I.maxNetWelfare_update_zero_le b j]
    · exact le_rfl
  · -- An instance that is not budget-balanced.
    exact ⟨sharedLink, fun _ => 1, sharedLink_not_budgetBalanced⟩

end MulticastInstance

end MathlibExt.GameTheory.Multicast
