/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.LcAt
import Mathlib.Logic.Relation

/-!
# Howe's key lemma for call by value

A context of size `k` supplies the indices below `k` in `Term Empty`. There are no free names.
A value is a closed abstraction, represented by its body `v` with `LcAt 1 v`. In particular,
`Eval` returns a body, and convergence means that such a body exists.

`key_and_similarity` relates the bodies returned by evaluation and identifies the Howe closure
of open applicative similarity with similarity itself. The substitution step opens the oldest
slot first: smaller indices stay in place, and there are no larger indices to renumber.
-/

namespace Cslib.LambdaCalculus.LocallyNameless.Untyped.CallByValue

open Term

@[expose] public section

/-- `Eval x a` means that the closed term `x` evaluates by value to the abstraction `abs a`. -/
inductive Eval : Term Empty → Term Empty → Prop where
  /-- A closed abstraction evaluates to itself. -/
  | abs {a} : LcAt 1 a → Eval (.abs a) a
  /-- Evaluate the function and argument, then the body opened with the argument value. -/
  | app {x y f u a} : Eval x f → Eval y u → Eval (openRec 0 (.abs u) f) a → Eval (.app x y) a

/-- An applicative simulation relates only closed terms. Whenever `R x y` and `x` evaluates
to `abs a`, `y` must evaluate to some `abs b` such that `R` relates the instance of `a` to
that of `b` for every common closed value. -/
def IsAppSimulation (R : Term Empty → Term Empty → Prop) : Prop :=
  ∀ x y, R x y → LcAt 0 x ∧ LcAt 0 y ∧
    ∀ a, Eval x a → ∃ b, Eval y b ∧
      ∀ v, LcAt 1 v → R (openRec 0 (.abs v) a) (openRec 0 (.abs v) b)

/-- Applicative similarity is the union of all call-by-value applicative simulations. -/
def AppSimilar (x y : Term Empty) : Prop := ∃ R, IsAppSimulation R ∧ R x y

/-- `OpenSimilar k x y` holds for terms in a context of size `k` if every assignment of
closed values to the `k` slots makes `x` applicatively similar to `y`. Each step fills the
oldest remaining slot on both sides with the same value. -/
def OpenSimilar : ℕ → Term Empty → Term Empty → Prop
  | 0, x, y => AppSimilar x y
  | k + 1, x, y => LcAt (k + 1) x ∧ LcAt (k + 1) y ∧
      ∀ v, LcAt 1 v → OpenSimilar k (openRec k (.abs v) x) (openRec k (.abs v) y)

/-- The Howe closure of a relation `R` on terms in context. Each constructor relates the
immediate subterms by the closure and follows the rebuilt term by a single `R` step. -/
inductive Howe (R : ℕ → Term Empty → Term Empty → Prop) : ℕ → Term Empty → Term Empty → Prop where
  /-- Start from an in-scope variable. -/
  | bvar {k i z} : i < k → R k (.bvar i) z → Howe R k (.bvar i) z
  /-- Compare bodies in the extended context. -/
  | abs {k a b z} : Howe R (k + 1) a b → R k (.abs b) z → Howe R k (.abs a) z
  /-- Compare both the functions and the arguments. -/
  | app {k x y u v z} : Howe R k x y → Howe R k u v → R k (.app y v) z → Howe R k (.app x u) z

end

variable {k : ℕ} {x y z a b : Term Empty}

private theorem Eval.scope (h : Eval x a) : LcAt 1 a := by
  induction h with
  | abs ha => exact ha
  | app _ _ _ _ _ ih => exact ih

/-- `lcAt_openRec_iff_lcAt` specialized to opening the oldest slot with a closed value. -/
private theorem scope_open (hx : LcAt (k + 1) x) (ha : LcAt 1 a) :
    LcAt k (openRec k (.abs a) x) := by
  rw [lcAt_openRec_iff_lcAt _ _ _ (lcAt_le (.abs a) 0 k (Nat.zero_le _) ha)]
  exact hx

private theorem simulation_appSimilar : IsAppSimulation AppSimilar := by
  rintro x y ⟨R, hR, h⟩
  obtain ⟨hx, hy, hs⟩ := hR x y h
  refine ⟨hx, hy, ?_⟩
  intro a ea
  obtain ⟨b, eb, hab⟩ := hs a ea
  exact ⟨b, eb, fun v hv => ⟨R, hR, hab v hv⟩⟩

private theorem AppSimilar.refl (hx : LcAt 0 x) : AppSimilar x x := by
  refine ⟨fun m n => LcAt 0 m ∧ m = n, ?_, hx, rfl⟩
  rintro m _ ⟨hm, rfl⟩
  exact ⟨hm, hm, fun a ea => ⟨a, ea, fun _ hv => ⟨scope_open ea.scope hv, rfl⟩⟩⟩

private theorem AppSimilar.trans (h : AppSimilar x y) (g : AppSimilar y z) : AppSimilar x z := by
  refine ⟨Relation.Comp AppSimilar AppSimilar, ?_, y, h, g⟩
  rintro m n ⟨p, hmp, hpn⟩
  obtain ⟨hm, -, h₁⟩ := simulation_appSimilar _ _ hmp
  obtain ⟨-, hn, h₂⟩ := simulation_appSimilar _ _ hpn
  refine ⟨hm, hn, ?_⟩
  intro a ea
  obtain ⟨c, ec, hac⟩ := h₁ a ea
  obtain ⟨b, eb, hcb⟩ := h₂ c ec
  exact ⟨b, eb, fun v hv => ⟨_, hac v hv, hcb v hv⟩⟩

private theorem OpenSimilar.scope (h : OpenSimilar k x y) : LcAt k x ∧ LcAt k y := by
  cases k with
  | zero =>
    obtain ⟨hx, hy, -⟩ := simulation_appSimilar x y h
    exact ⟨hx, hy⟩
  | succ k =>
    rw [OpenSimilar] at h
    exact ⟨h.1, h.2.1⟩

private theorem OpenSimilar.refl (hx : LcAt k x) : OpenSimilar k x x := by
  induction k generalizing x with
  | zero => exact AppSimilar.refl hx
  | succ k ih =>
    rw [OpenSimilar]
    exact ⟨hx, hx, fun _ hv => ih (scope_open hx hv)⟩

private theorem OpenSimilar.trans (h : OpenSimilar k x y) (g : OpenSimilar k y z) :
    OpenSimilar k x z := by
  induction k generalizing x y z with
  | zero => exact AppSimilar.trans h g
  | succ k ih =>
    rw [OpenSimilar] at h g ⊢
    exact ⟨h.1, g.2.1, fun v hv => ih (h.2.2 v hv) (g.2.2 v hv)⟩

private theorem OpenSimilar.weaken (h : OpenSimilar k x y) : OpenSimilar (k + 1) x y := by
  obtain ⟨hx, hy⟩ := h.scope
  rw [OpenSimilar]
  refine ⟨lcAt_le _ _ _ (Nat.le_succ k) hx, lcAt_le _ _ _ (Nat.le_succ k) hy, ?_⟩
  intro v _
  rw [lcAt_openRec_above_lcAt _ _ k k le_rfl hx, lcAt_openRec_above_lcAt _ _ k k le_rfl hy]
  exact h

local notation "H" => Howe OpenSimilar

private theorem Howe.weaken (h : H k x y) : H (k + 1) x y := by
  induction h with
  | bvar hi g => exact .bvar (Nat.lt_succ_of_lt hi) g.weaken
  | abs _ g ih => exact .abs ih g.weaken
  | app _ _ g ih₁ ih₂ => exact .app ih₁ ih₂ g.weaken

private theorem Howe.scope (h : H k x y) : LcAt k x ∧ LcAt k y := by
  induction h with
  | bvar _ g => exact g.scope
  | abs _ g ih => exact ⟨ih.1, g.scope.2⟩
  | app _ _ g ih₁ ih₂ =>
    exact ⟨by simpa only [LcAt, Bool.and_eq_true] using And.intro ih₁.1 ih₂.1, g.scope.2⟩

private theorem Howe.refl (hx : LcAt k x) : H k x x := by
  induction x generalizing k with
  | fvar v => exact Empty.elim v
  | bvar i => exact .bvar (by simpa [LcAt] using hx) (.refl hx)
  | abs a ih => exact .abs (ih (k := k + 1) hx) (.refl hx)
  | app m n ih₁ ih₂ =>
    have hm : LcAt k m ∧ LcAt k n := by simpa only [LcAt, Bool.and_eq_true] using hx
    exact .app (ih₁ hm.1) (ih₂ hm.2) (.refl hx)

private theorem Howe.trans_right (h : H k x y) (g : OpenSimilar k y z) : H k x z := by
  cases h with
  | bvar hi t => exact .bvar hi (t.trans g)
  | abs hab t => exact .abs hab (t.trans g)
  | app hf hu t => exact .app hf hu (t.trans g)

private theorem OpenSimilar.howe (h : OpenSimilar k x y) : H k x y :=
  (Howe.refl h.scope.1).trans_right h

-- The two replacements can differ. Only the right one is used in the final similarity step.
private theorem Howe.subst (h : H k x y) (hab : H 1 a b) :
    ∀ j, k = j + 1 → H j (openRec j (.abs a) x) (openRec j (.abs b) y) := by
  have values (j : ℕ) : H j (.abs a) (.abs b) := by
    induction j with
    | zero => exact .abs hab (.refl (show LcAt 0 (.abs b) from hab.scope.2))
    | succ _ ih => exact ih.weaken
  have closeRight {j : ℕ} {s t : Term Empty} (g : OpenSimilar (j + 1) s t) :
      OpenSimilar j (openRec j (.abs b) s) (openRec j (.abs b) t) := by
    rw [OpenSimilar] at g
    exact g.2.2 b hab.scope.2
  induction h with
  | @bvar n i z hi g =>
    rintro j rfl
    have hg := closeRight g
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · simp only [openRec_bvar, ite_eq_right hlt.ne'] at hg ⊢
      exact .bvar hlt hg
    · simp only [openRec_bvar] at hg ⊢
      exact (values _).trans_right hg
  | abs _ g ih =>
    rintro j rfl
    exact .abs (ih (j + 1) rfl) (closeRight g)
  | app _ _ g ih₁ ih₂ =>
    rintro j rfl
    exact .app (ih₁ j rfl) (ih₂ j rfl) (closeRight g)

private theorem OpenSimilar.match_eval (h : OpenSimilar 0 x y) (hx : Eval x a) :
    ∃ b, Eval y b ∧ OpenSimilar 1 a b := by
  obtain ⟨b, hy, hb⟩ := (simulation_appSimilar x y h).2.2 a hx
  refine ⟨b, hy, ?_⟩
  rw [OpenSimilar]
  exact ⟨hx.scope, hy.scope, hb⟩

private theorem match_eval (hx : Eval x a) (h : H 0 x y) : ∃ b, Eval y b ∧ H 1 a b := by
  induction hx generalizing y with
  | abs =>
    cases h with
    | abs hab g =>
      obtain ⟨b, hy, hb⟩ := g.match_eval (.abs g.scope.1)
      exact ⟨b, hy, hab.trans_right hb⟩
  | app _ _ _ ih₁ ih₂ ih₃ =>
    cases h with
    | app hf hu g =>
      obtain ⟨f', ef, hff'⟩ := ih₁ hf
      obtain ⟨u', eu, huu'⟩ := ih₂ hu
      obtain ⟨c, ec, hac⟩ := ih₃ (hff'.subst huu' 0 rfl)
      obtain ⟨b, hy, hcb⟩ := g.match_eval (.app ef eu ec)
      exact ⟨b, hy, hac.trans_right hcb⟩

private theorem closed_iff (x y : Term Empty) : H 0 x y ↔ AppSimilar x y := by
  refine ⟨fun h => ⟨H 0, ?_, h⟩, fun h => OpenSimilar.howe (k := 0) h⟩
  intro m n h
  refine ⟨h.scope.1, h.scope.2, ?_⟩
  intro a ea
  obtain ⟨b, eb, hab⟩ := match_eval ea h
  exact ⟨b, eb, fun v hv => hab.subst (.refl hv) 0 rfl⟩

private theorem open_iff (k : ℕ) (x y : Term Empty) : H k x y ↔ OpenSimilar k x y := by
  refine ⟨?_, OpenSimilar.howe⟩
  induction k generalizing x y with
  | zero => exact (closed_iff x y).mp
  | succ k ih =>
    intro h
    rw [OpenSimilar]
    exact ⟨h.scope.1, h.scope.2, fun v hv => ih _ _ (h.subst (.refl hv) k rfl)⟩

/-- **Howe's key lemma.** If `x` evaluates to `abs a` and the Howe closure of open similarity
relates `x` to `y` in the empty context, then `y` evaluates to some `abs b` with the bodies
`a` and `b` related by that closure in a one-variable context. The closure coincides with
applicative similarity in the empty context and with open similarity in every context. -/
public theorem key_and_similarity :
    (∀ x a y : Term Empty, Eval x a → Howe OpenSimilar 0 x y →
      ∃ b, Eval y b ∧ Howe OpenSimilar 1 a b) ∧
    (∀ x y, Howe OpenSimilar 0 x y ↔ AppSimilar x y) ∧
    (∀ k x y, Howe OpenSimilar k x y ↔ OpenSimilar k x y) :=
  ⟨fun _ _ _ hx h => match_eval hx h, closed_iff, open_iff⟩

end Cslib.LambdaCalculus.LocallyNameless.Untyped.CallByValue
