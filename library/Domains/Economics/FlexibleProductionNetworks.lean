/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ProductionNetworkWithEntry

/-!
# GDP when the production network can adjust

An operating vector specifies which firms incur fixed labor costs to operate.
At each positive productivity vector, compare two responses to a change in productivity.
One lets the planner choose the operating vector again. The other keeps the original
operating vector and allows the planner to reallocate inputs and consumption.

Both responses start from the same efficient allocation. The change in GDP under the
first policy is at least the change under the second. If GDP for each fixed operating
vector is continuous in productivity, optimal GDP is continuous even when the planner
switches operating vectors.

## References

* [M. Taschereau-Dumouchel, *Cascades and Fluctuations in an Economy with an Endogenous
  Production Network* (§3, (3)–(5), p. 1360 and §5.3.3, Propositions 9 and 11,
  pp. 1380–1381)][taschereaudumouchel2026cascades].
-/

open WantedExt.Economics.ProductionNetworkWithEntryWanted

namespace Domains.Economics.ProductionNetwork

/-- **GDP with flexible operating decisions.** In the production network with entry, let
$S$ range over all subsets of $n$ firms. Its indicator is the binary operating vector.
Household taste weights and fixed labor costs are nonnegative. The consumption and input
elasticities $σ, ε_j$ exceed one, the input weights are nonnegative with positive column
sums, and $0 < 1 - α_j < 1$. Aggregate productivity is positive and fixed. Firm
productivities $z$ vary over the positive orthant.

For each $S$ and $z$, take $C(S,z)$ to be the supremum of feasible aggregate consumption
with that operating set, adjoining $-1$ to the set of values. This convention assigns
$-1$ to an infeasible choice, strictly below any feasible consumption. Only feasible sets
have economic meaning. Real suprema of unbounded sets default to zero in Lean. An efficient
allocation, whenever given, supplies an upper bound for every operating set.

Suppose $S^*(z)$ maximizes $C(·,z)$ and write $V(z) = C(S^*(z),z)$. For any $z,z'$, the
change in $V$ is at least the change in $C$ with $S^*(z)$ held fixed. If every $C(S,·)$
is continuous, then so is $V$. Ties and discontinuous selectors are allowed.
We also derive here that a selected set stays feasible at every new productivity vector.
When an allocation is efficient, $V$ equals its consumption. When an allocation maximizes
consumption subject to a given operating set, $C$ for that set equals its consumption.
The existence of these allocations is not asserted.

Source: [M. Taschereau-Dumouchel, *Cascades and Fluctuations in an Economy with an
Endogenous Production Network* (§2, (1)–(2) and footnote 5, p. 1358, §3, (3)–(5),
p. 1360, §5.3.3, Propositions 9 and 11, pp. 1380–1381)][taschereaudumouchel2026cascades]. -/
public theorem flexible_gdp_change_and_continuity
    {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ j, 0 ≤ β j) (σ : ℝ) (hσ : 1 < σ)
    (f : Fin n → ℝ) (hf : ∀ j, 0 ≤ f j)
    (Ω : Fin n → Fin n → ℝ) (hΩ : ∀ i j, 0 ≤ Ω i j) (hΩpos : ∀ j, 0 < ∑ i, Ω i j)
    (ε : Fin n → ℝ) (hε : ∀ j, 1 < ε j)
    (α : Fin n → ℝ) (hα : ∀ j, 0 < 1 - α j ∧ 1 - α j < 1)
    (A : ℝ) (hA : 0 < A)
    (choose : {z : Fin n → ℝ // ∀ j, 0 < z j} → Finset (Fin n)) :
    let E := fun z : {z : Fin n → ℝ // ∀ j, 0 < z j} =>
      productionNetworkWithEntry n β hβ σ hσ f hf Ω hΩ hΩpos ε hε α hα A hA z.val z.property
    let active := fun (s : Finset (Fin n)) (j : Fin n) => if j ∈ s then (1 : ℝ) else 0
    let values := fun s z => insert (-1 : ℝ) {r : ℝ | ∃ c x l,
      (E z).1.Feasible c x l (active s) ∧ (E z).1.consumption c = r}
    let C := fun s z => sSup (values s z)
    let V := fun z => C (choose z) z
    (∀ z s, C s z ≤ V z) →
      (∀ z z', C (choose z) z' - C (choose z) z ≤ V z' - V z) ∧
      ((∀ s, Continuous (C s)) → Continuous V) ∧
      (∀ z w, ∃ c x l, (E w).1.Feasible c x l (active (choose z))) ∧
      (∀ z s c x l, (E z).1.IsEfficient c x l (active s) → V z = (E z).1.consumption c) ∧
      (∀ z s c x l, (E z).1.Feasible c x l (active s) →
        (∀ d y k, (E z).1.Feasible d y k (active s) →
          (E z).1.consumption d ≤ (E z).1.consumption c) →
        C s z = (E z).1.consumption c) := by
  intro E active values C V hmax
  refine ⟨fun z z' => sub_le_sub_right (hmax z' (choose z)) (V z), ?_⟩
  have hcont : (∀ s, Continuous (C s)) → Continuous V := by
    intro hC
    have hV : V = fun z => Finset.univ.sup' Finset.univ_nonempty (fun s => C s z) := by
      funext z
      exact le_antisymm (Finset.le_sup' (fun s => C s z) (Finset.mem_univ (choose z)))
        (Finset.sup'_le _ _ fun s _ => hmax z s)
    rw [hV]
    exact Continuous.finset_sup'_apply (f := C) Finset.univ_nonempty fun s _ => hC s
  have hnonneg (z) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) : 0 ≤ (E z).1.consumption c := by
    rw [(E z).2.1 c]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (Real.rpow_nonneg (hβ i) _) (Real.rpow_nonneg (hc i) _)) _
  have upper (z) (s) {b : ℝ} (hb : 0 ≤ b)
      (h : ∀ d y k, (E z).1.Feasible d y k (active s) → (E z).1.consumption d ≤ b) :
      ∀ r ∈ values s z, r ≤ b := by
    intro r hr
    rcases Set.mem_insert_iff.mp hr with rfl | ⟨d, y, k, hd, rfl⟩
    · exact (neg_nonpos.mpr zero_le_one).trans hb
    · exact h d y k hd
  have fixed (z) (s) (c) (x) (l) (hfeas : (E z).1.Feasible c x l (active s))
      (hbest : ∀ d y k, (E z).1.Feasible d y k (active s) →
        (E z).1.consumption d ≤ (E z).1.consumption c) : C s z = (E z).1.consumption c := by
    have hc := hnonneg z c (((E z).2.2.2.2.1 c x l (active s)).mp hfeas).1
    have bound := upper z s hc hbest
    refine le_antisymm (csSup_le (Set.insert_nonempty _ _) bound) ?_
    exact le_csSup (s := values s z) ⟨_, fun _ hr => bound _ hr⟩
      (Set.mem_insert_of_mem _ ⟨c, x, l, hfeas, rfl⟩)
  refine ⟨hcont, ?_, ?_, fixed⟩
  · intro z w
    -- A set can operate with zero inputs exactly when the fixed costs fit the budget.
    have hz (u) (s : Finset (Fin n)) (hs : ∑ j, active s j * f j ≤ 1) :
        (E u).1.Feasible 0 0 0 (active s) := by
      rw [(E u).2.2.2.2.1]
      refine ⟨fun _ => le_rfl, fun _ _ => le_rfl, fun _ => le_rfl, ?_, ?_, ?_⟩
      · intro j
        by_cases hj : j ∈ s <;> simp [active, hj]
      · intro j
        rw [(E u).2.2.1]
        simp [Real.zero_rpow (hα j).1.ne']
      · simpa using hs
    have hbase : 0 ≤ C ∅ z := by
      have h := hz z ∅ (by simp [active])
      apply Real.sSup_nonneg'
      exact ⟨(E z).1.consumption 0, Set.mem_insert_of_mem _ ⟨0, 0, 0, h, rfl⟩,
        hnonneg z 0 fun _ => le_rfl⟩
    refine ⟨0, 0, 0, hz w (choose z) ?_⟩
    by_contra hover
    have hbad : V z ≤ -1 := by
      apply csSup_le (Set.insert_nonempty _ _)
      intro r hr
      rcases Set.mem_insert_iff.mp hr with rfl | ⟨c, x, l, h, _⟩
      · exact le_rfl
      · rw [(E z).2.2.2.2.1] at h
        have hl : 0 ≤ ∑ j, l j := Finset.sum_nonneg fun j _ => h.2.2.1 j
        exact (hover ((le_add_of_nonneg_left hl).trans h.2.2.2.2.2)).elim
    exact (not_le.mpr (neg_one_lt_zero : (-1 : ℝ) < 0)) ((hbase.trans (hmax z ∅)).trans hbad)
  · intro z s c x l he
    rw [(E z).2.2.2.2.2] at he
    have hc := hnonneg z c (((E z).2.2.2.2.1 c x l (active s)).mp he.1).1
    have hbest (t) := fun d y k => he.2 d y k (active t)
    have bound := upper z (choose z) hc (hbest (choose z))
    exact le_antisymm (csSup_le (Set.insert_nonempty _ _) bound)
      ((fixed z s c x l he.1 (hbest s)).ge.trans (hmax z s))

end Domains.Economics.ProductionNetwork
