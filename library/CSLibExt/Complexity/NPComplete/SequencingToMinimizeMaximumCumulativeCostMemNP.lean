/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# Sequencing to minimize maximum cumulative cost belongs to NP

The certificate is a list that gives each task a rank; a missing entry is read as rank `0`. The
verifier checks that the ranks are distinct and strictly increase along every listed edge, that the
edges join tasks and are transitive, and that for every task the costs of the tasks ranked no later
sum to at most the bound. Strict increase along edges rules out loops. Costs and the bound are pairs
standing for differences, so the two components are summed separately and compared as natural
numbers.

`check_iff` shows that a rank table passes exactly when the instance is well formed and the ranks
are a schedule as in the problem. `compress` replaces a schedule with gaps by ranks below the number
of tasks, so a yes-instance whose encoding has length `n` has an accepted certificate whose encoding
has length at most `n (2 n + 1)`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCost

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Input := SequencingToMinimizeMaximumCumulativeCostInstance

/-- The conditions on a schedule `σ` in `SequencingToMinimizeMaximumCumulativeCostFeasible`. -/
private def Valid (i : Input) (σ : Task i → ℕ) : Prop :=
  Function.Injective σ ∧ (∀ t t', Prec i t t' → σ t < σ t') ∧
    ∀ t, ((Finset.univ.filter fun t' => σ t' ≤ σ t).sum fun t' => cost i t') ≤ bound i

/-- If a schedule `σ` satisfies `Valid`, then so does some `ρ` with all values below the number of
tasks. -/
private theorem compress {i : Input} {σ : Task i → ℕ} (h : Valid i σ) :
    ∃ ρ : Task i → ℕ, (∀ t, ρ t < i.1.length) ∧ Valid i ρ := by
  let ρ (t : Task i) := (Finset.univ.filter fun u => σ u < σ t).card
  have hlt (a b : Task i) : ρ a < ρ b ↔ σ a < σ b := by
    refine ⟨fun h => not_le.mp fun hab => h.not_ge (Finset.card_le_card fun u => ?_),
      fun hab => Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun u => ?_) |>.mpr ⟨a, ?_⟩)⟩
    · simpa using fun hu => hu.trans_le hab
    · simpa using fun hu => hu.trans hab
    · simpa using hab
  have hle (a b : Task i) : ρ a ≤ ρ b ↔ σ a ≤ σ b := by rw [← not_lt, hlt, not_lt]
  refine ⟨ρ, fun t => ?_, fun a b hab => h.1 (le_antisymm ((hle a b).mp hab.le)
    ((hle b a).mp hab.ge)), fun a b hab => (hlt a b).mpr (h.2.1 a b hab), fun t => ?_⟩
  · simpa using Finset.card_lt_univ_of_notMem (x := t) (s := Finset.univ.filter fun u => σ u < σ t)
      (by simp)
  · simpa only [hle] using h.2.2 t

/-! ### The check on a decoded instance and rank table -/

/-- The sum of `f` over the listed costs `c` of the tasks that `g` ranks no later than `t`; a
missing entry of `g` is read as `0`. -/
private def upTo (f : ℕ × ℕ → ℕ) (c : List (ℕ × ℕ)) (g : List ℕ) (t : ℕ) : ℕ :=
  ((List.range c.length).map fun u =>
    if g.getD t 0 < g.getD u 0 then 0 else f (c.getD u (0, 0))).sum

/-- The check of a rank table `g` for the instance with costs `c`, edges `e` and bound `k`; a
missing entry of `g` is read as `0`. -/
private def check : Input × List ℕ → Bool
  | ((c, e, k), g) =>
    (e.all fun a => decide (a.1 < c.length) && decide (a.2 < c.length) &&
      decide (g.getD a.1 0 < g.getD a.2 0) &&
      e.all fun b => !decide (a.2 = b.1) || decide ((a.1, b.2) ∈ e)) &&
    (List.range c.length).all fun t =>
      ((List.range c.length).all fun u => !decide (g.getD t 0 = g.getD u 0) || decide (t = u)) &&
      !decide (k.1 + upTo Prod.snd c g t < k.2 + upTo Prod.fst c g t)

attribute [local fun_prop] PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  unfold check upTo
  fun_prop

/-- The costs of the tasks that `g` ranks no later than task `t` sum to at most the bound exactly
when the second component of the bound plus the first components of these costs is at most the first
component of the bound plus their second components. -/
private theorem sum_cost_le_iff (i : Input) (g : List ℕ) (t : Task i) :
    ((Finset.univ.filter fun u : Task i => g.getD u 0 ≤ g.getD t 0).sum fun u => cost i u) ≤
      bound i ↔ i.2.2.2 + upTo Prod.fst i.1 g t ≤ i.2.2.1 + upTo Prod.snd i.1 g t := by
  have h (f : ℕ × ℕ → ℕ) : upTo f i.1 g t =
      ∑ u : Task i, if g.getD t 0 < g.getD u 0 then 0 else f (i.1.get u) :=
    (Finset.sum_range _).trans (Finset.sum_congr rfl fun u _ => by
      rw [List.getD_eq_getElem i.1 _ u.isLt, List.get_eq_getElem])
  have hs : ((Finset.univ.filter fun u : Task i => g.getD u 0 ≤ g.getD t 0).sum
      fun u => cost i u) = (upTo Prod.fst i.1 g t : ℤ) - upTo Prod.snd i.1 g t := by
    rw [Finset.sum_filter, h, h, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [← not_lt, cost]
    split_ifs <;> simp
  rw [hs, bound]
  omega

/-- A rank table passes the check exactly when the instance is well formed and the ranks satisfy
`Valid`. -/
private theorem check_iff (i : Input) (g : List ℕ) :
    check (i, g) = true ↔ WellFormed i ∧ Valid i fun t => g.getD t 0 := by
  obtain ⟨c, e, k⟩ := i
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, ← imp_iff_not_or,
    and_assoc]
  constructor
  · rintro ⟨he, ht⟩
    exact ⟨⟨fun a ha => ⟨(he a ha).1, (he a ha).2.1⟩,
      { irrefl := fun a h => lt_irrefl _ (he _ h).2.2.1
        trans := fun a b d h h' => (he _ h).2.2.2 _ h' rfl }⟩,
      fun a b hab => Fin.ext ((ht a a.isLt).1 b b.isLt hab), fun a b h => (he _ h).2.2.1,
      fun t => (sum_cost_le_iff _ g t).mpr (ht t t.isLt).2⟩
  · rintro ⟨⟨hw, ho⟩, hi, hp, hs⟩
    refine ⟨fun a ha => ⟨(hw a ha).1, (hw a ha).2, hp ⟨a.1, (hw a ha).1⟩ ⟨a.2, (hw a ha).2⟩ ha,
      fun b hb hab => ?_⟩, fun t ht => ⟨fun u hu h => congrArg Fin.val (@hi ⟨t, ht⟩ ⟨u, hu⟩ h),
        (sum_cost_le_iff _ g ⟨t, ht⟩).mp (hs ⟨t, ht⟩)⟩⟩
    refine ho.trans ⟨a.1, (hw a ha).1⟩ ⟨a.2, (hw a ha).2⟩ ⟨b.2, (hw b hb).2⟩ ha ?_
    change (a.2, b.2) ∈ e
    rwa [hab]

/-- **SEQUENCING TO MINIMIZE MAXIMUM CUMULATIVE COST belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem sequencingToMinimizeMaximumCumulativeCost_mem_NP :
    sequencingToMinimizeMaximumCumulativeCostDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ SequencingToMinimizeMaximumCumulativeCostFeasible i)
    ?_ ?_ (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    (fun x => ?_) polyRaw_check (fun i g h => ((check_iff i g).mp h).imp_right fun h => ⟨_, h⟩)
    (Polynomial.X * (2 * Polynomial.X + 1)) ?_
  · repeat first | exact polyCanonical_nat | apply polyCanonical_prod | apply polyCanonical_list
  · repeat first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  · cases h : bitDecode (α := Input) x <;>
      simp [sequencingToMinimizeMaximumCumulativeCostDec, h]
  · rintro i ⟨hw, σ, hσ⟩
    obtain ⟨ρ, hρ, hv⟩ := compress hσ
    have hn := decoded_fst_list_length_le (bitDecode_bitEncode i)
    refine ⟨List.ofFn ρ, (check_iff i _).mpr ⟨hw, ?_⟩, ?_⟩
    · convert hv with t
      simp
    · simpa using bounded_nat_list_encode_length_le (List.ofFn ρ) _ (by simpa using hn)
        (by simpa [List.forall_mem_ofFn_iff] using fun t => (hρ t).trans_le hn)

end MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCost
