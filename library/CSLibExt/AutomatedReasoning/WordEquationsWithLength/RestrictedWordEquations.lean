/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.StringConstraints.WordEquations

/-!
# Restricted classes of word equations

These predicates classify the syntax of an ordinary `WordEq`, independently of
whether it has a solution. Constants do not contribute to the occurrence counts
or separate occurrences in the non-cross class. Empty sides are permitted.

See [Day, Manea, and Nowotka, MFCS 2017, §2](https://doi.org/10.4230/LIPIcs.MFCS.2017.18)
for the occurrence and order restrictions, and
[Day and Manea, Theory of Computing Systems, §2](https://doi.org/10.1007/s00224-021-10058-5)
for the shared-variable projection over words that may be empty.
-/

@[expose] public section

set_option autoImplicit false

open scoped List

namespace Cslib.AutomatedReasoning.StringConstraints.WordEq

variable {α V : Type*}

/-- Delete the constants from one side, keeping every variable occurrence in order. -/
def sideVariables (w : List (α ⊕ V)) : List V :=
  w.filterMap (Sum.elim (fun _ => none) some)

/-- The projection contains a variable exactly when it occurs on the original side. -/
@[simp] theorem mem_sideVariables {w : List (α ⊕ V)} {x : V} :
    x ∈ sideVariables w ↔ Sum.inr x ∈ w := by
  induction w with
  | nil => simp [sideVariables]
  | cons a w ih =>
    cases a with
    | inl a =>
      have h : sideVariables (Sum.inl a :: w) = sideVariables w := rfl
      rw [h, ih]
      simp
    | inr a =>
      have h : sideVariables (Sum.inr a :: w) = a :: sideVariables w := rfl
      rw [h]
      simp only [List.mem_cons, ih, Sum.inr.injEq]

/-- A word equation is quadratic if each variable occurs at most twice in its two
sides combined. Quantifying only over variables that occur makes this decidable. -/
def IsQuadratic [DecidableEq V] (e : WordEq α V) : Prop :=
  let xs := sideVariables e.lhs ++ sideVariables e.rhs
  ∀ x ∈ xs, xs.count x ≤ 2

/-- A word equation is regular if each variable occurs at most once on each side. -/
def IsRegular (e : WordEq α V) : Prop :=
  (sideVariables e.lhs).Nodup ∧ (sideVariables e.rhs).Nodup

/-- Project the left side onto variables also on the right, preserving order. -/
def sharedVariableProjection [DecidableEq V] (e : WordEq α V) : List V :=
  (sideVariables e.lhs).filter (fun x => decide (x ∈ sideVariables e.rhs))

/-- A word equation is regular-ordered if both sides are regular and their lists
of shared variables agree in order. Variables present on only one side are ignored. -/
def IsRegularOrdered [DecidableEq V] (e : WordEq α V) : Prop :=
  e.IsRegular ∧ e.sharedVariableProjection =
    (⟨e.rhs, e.lhs⟩ : WordEq α V).sharedVariableProjection

/-- A word equation is strictly regular-ordered if its variable lists on the two
sides are identical, without repetition. Constants may differ. -/
def IsStrictlyRegularOrdered (e : WordEq α V) : Prop :=
  e.IsRegular ∧ sideVariables e.lhs = sideVariables e.rhs

/-- In a non-cross side, any variable between two occurrences of a variable must
be that same variable. Constants are omitted before the subsequence check. -/
def IsNonCrossSide (w : List (α ⊕ V)) : Prop :=
  let xs := sideVariables w
  ∀ x ∈ xs, ∀ y ∈ xs, [x, y, x] <+ xs → x = y

/-- A word equation is non-cross if neither side has an interrupted variable block. -/
def IsNonCross (e : WordEq α V) : Prop :=
  IsNonCrossSide e.lhs ∧ IsNonCrossSide e.rhs

/-- A word equation uses at most one variable across both sides. That variable
may occur any number of times, and ground equations are included. -/
def IsOneVariable (e : WordEq α V) : Prop :=
  let xs := sideVariables e.lhs ++ sideVariables e.rhs
  ∀ x ∈ xs, ∀ y ∈ xs, x = y

instance [DecidableEq V] (e : WordEq α V) : Decidable e.IsQuadratic := by
  unfold IsQuadratic
  infer_instance

instance [DecidableEq V] (e : WordEq α V) : Decidable e.IsRegular := by
  unfold IsRegular
  infer_instance

instance [DecidableEq V] (e : WordEq α V) : Decidable e.IsRegularOrdered := by
  unfold IsRegularOrdered
  infer_instance

instance [DecidableEq V] (e : WordEq α V) : Decidable e.IsStrictlyRegularOrdered := by
  unfold IsStrictlyRegularOrdered
  infer_instance

instance [DecidableEq V] (w : List (α ⊕ V)) : Decidable (IsNonCrossSide w) := by
  unfold IsNonCrossSide
  infer_instance

instance [DecidableEq V] (e : WordEq α V) : Decidable e.IsNonCross := by
  unfold IsNonCross
  infer_instance

instance [DecidableEq V] (e : WordEq α V) : Decidable e.IsOneVariable := by
  unfold IsOneVariable
  infer_instance

/-- In a quadratic word equation, even a variable absent from both sides has
combined count at most two; this is equivalent to the bounded definition. -/
theorem isQuadratic_iff_count [DecidableEq V] (e : WordEq α V) :
    e.IsQuadratic ↔ ∀ x, (sideVariables e.lhs).count x + (sideVariables e.rhs).count x ≤ 2 := by
  simp only [IsQuadratic, ← List.count_append]
  refine ⟨fun h x => ?_, fun h x _ => h x⟩
  by_cases hx : x ∈ sideVariables e.lhs ++ sideVariables e.rhs
  · exact h x hx
  · simp [List.count_eq_zero_of_not_mem hx]

/-- A regular word equation is quadratic: each side contributes at most one
occurrence of any variable. -/
theorem IsRegular.isQuadratic [DecidableEq V] {e : WordEq α V} (h : e.IsRegular) :
    e.IsQuadratic := by
  apply (isQuadratic_iff_count e).mpr
  intro x
  have hl := List.nodup_iff_count.mp h.1 x
  have hr := List.nodup_iff_count.mp h.2 x
  omega

/-- A word equation is regular-ordered exactly when it is regular and no pair
of variables occurs in opposite orders on the two sides. Each order is expressed
by a two-element subsequence of the variable occurrences of that side. -/
theorem isRegularOrdered_iff_no_inversion [DecidableEq V] (e : WordEq α V) :
    e.IsRegularOrdered ↔ e.IsRegular ∧ ∀ x y,
      [x, y] <+ sideVariables e.lhs → ¬ [y, x] <+ sideVariables e.rhs := by
  let l := sideVariables e.lhs
  let r := sideVariables e.rhs
  let l' := l.filter (fun x => decide (x ∈ r))
  let r' := r.filter (fun x => decide (x ∈ l))
  change (e.IsRegular ∧ l' = r') ↔ e.IsRegular ∧ ∀ x y, [x, y] <+ l → ¬ [y, x] <+ r
  refine and_congr_right fun h => ?_
  have dl : l'.Nodup := List.filter_sublist.nodup h.1
  have dr : r'.Nodup := List.filter_sublist.nodup h.2
  have idx_lt {xs : List V} (nd : xs.Nodup) {a b : V} (hab : [a, b] <+ xs) :
      xs.idxOf a < xs.idxOf b := by
    have hp : xs.Pairwise (fun x y => xs.idxOf x < xs.idxOf y) :=
      List.pairwise_iff_getElem.mpr fun i j _ _ hij => by
        simpa only [nd.idxOf_getElem] using hij
    exact hp.forall_sublist hab
  constructor
  · intro he x y hxy hyx
    have hl : [x, y] <+ l' := by
      obtain ⟨hy, hx⟩ : y ∈ r ∧ x ∈ r := by simpa using hyx.subset
      exact List.sublist_filter_iff.mpr ⟨_, hxy, by simp [hx, hy]⟩
    have hr : [y, x] <+ r' := by
      obtain ⟨hx, hy⟩ : x ∈ l ∧ y ∈ l := by simpa using hxy.subset
      exact List.sublist_filter_iff.mpr ⟨_, hyx, by simp [hx, hy]⟩
    rw [← he] at hr
    exact Nat.lt_asymm (idx_lt dl hl) (idx_lt dl hr)
  · intro hi
    -- Both projections follow the union of their two orders, which has no reversed pair.
    refine List.Perm.eq_of_pairwise (le := fun a b => [a, b] <+ l' ∨ [a, b] <+ r') ?_
      (List.pairwise_of_forall_sublist fun hab => Or.inl hab)
      (List.pairwise_of_forall_sublist fun hab => Or.inr hab)
      ((List.perm_ext_iff_of_nodup dl dr).mpr (by simp [l', r', and_comm]))
    rintro a b _ _ (hab | hab) (hba | hba)
    · exact (Nat.lt_asymm (idx_lt dl hab) (idx_lt dl hba)).elim
    · exact (hi a b (hab.trans List.filter_sublist) (hba.trans List.filter_sublist)).elim
    · exact (hi b a (hba.trans List.filter_sublist) (hab.trans List.filter_sublist)).elim
    · exact (Nat.lt_asymm (idx_lt dr hab) (idx_lt dr hba)).elim

/-- A strictly regular-ordered equation is regular-ordered with the same variables
present on both sides, and every such regular-ordered equation is strict. -/
theorem isStrictlyRegularOrdered_iff [DecidableEq V] (e : WordEq α V) :
    e.IsStrictlyRegularOrdered ↔ e.IsRegularOrdered ∧ ∀ x,
      x ∈ sideVariables e.lhs ↔ x ∈ sideVariables e.rhs := by
  let l := sideVariables e.lhs
  let r := sideVariables e.rhs
  change (e.IsRegular ∧ l = r) ↔
    (e.IsRegular ∧ l.filter (fun x => decide (x ∈ r)) = r.filter (fun x => decide (x ∈ l))) ∧
      ∀ x, x ∈ l ↔ x ∈ r
  constructor
  · rintro ⟨h, he⟩
    exact ⟨⟨h, by rw [he]⟩, fun _ => he ▸ Iff.rfl⟩
  · rintro ⟨⟨h, he⟩, hm⟩
    have hl : l.filter (fun x => decide (x ∈ r)) = l :=
      List.filter_eq_self.mpr (fun x hx => decide_eq_true ((hm x).mp hx))
    have hr : r.filter (fun x => decide (x ∈ l)) = r :=
      List.filter_eq_self.mpr (fun x hx => decide_eq_true ((hm x).mpr hx))
    exact ⟨h, hl.symm.trans (he.trans hr)⟩

end Cslib.AutomatedReasoning.StringConstraints.WordEq
