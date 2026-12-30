/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.CCS.Parallel
public import CSLibExt.Foundations.Semantics.LTS.OmegaRun
public import Mathlib.Order.Antisymmetrization
import CSLibExt.Logics.CTL.ModelChecking

/-!
# May and must testing for CCS

The observer and process retain separate states during internal computation. Success is
an enabled action of the observer, not a transition that the computation has to take.
Unlike a silent loop, a deadlock ends the computation.

Source: R. De Nicola and M. C. B. Hennessy, *Testing equivalences for processes*,
Theoretical Computer Science 34 (1984), 83–133,
§§1.2, 2.1–2.2, pp. 86–92 (not read; unverified).
-/

@[expose] public section

namespace Cslib.CCS.Testing

/-- A partial injection on CCS labels fixing the silent label. The domain contains the
complement of each visible label it contains, and their images are complementary. -/
structure Renaming (N : Type*) where
  apply : Label N → Option (Label N)
  silent : apply .tau = some .tau
  injective : ∀ a b c, apply a = some c → apply b = some c → a = b
  complementary : ∀ a b c, a.Complementary b → apply a = some c →
    ∃ d, apply b = some d ∧ c.Complementary d

/-- CCS syntax with channel names in `N`. Variables count enclosing recursion binders from
zero, `undef` is the undefined process, and a prefix with label `none` announces success. -/
inductive Term (N : Type*) where
  | nil
  | undef
  | var (i : ℕ)
  | prefix (a : Option (Label N)) (p : Term N)
  | choice (p q : Term N)
  | parallel (p q : Term N)
  | relabel (f : Renaming N) (p : Term N)
  | fix (body : Term N)

variable {N : Type*}

/-- Every variable refers to one of the `k` surrounding binders or a binder within the term.
Success prefixes are allowed only when `observer` is true. -/
def Term.WellFormed (observer : Bool) (k : ℕ) : Term N → Prop
  | .nil | .undef => True
  | .var i => i < k
  | .prefix a p => (observer = true ∨ a ≠ none) ∧ p.WellFormed observer k
  | .choice p q | .parallel p q => p.WellFormed observer k ∧ q.WellFormed observer k
  | .relabel _ p => p.WellFormed observer k
  | .fix p => p.WellFormed observer (k + 1)

/-- Closed CCS terms over `N` without success prefixes. -/
abbrev Proc (N : Type*) := {p : Term N // p.WellFormed false 0}

/-- Closed terms over `N` that may also use success prefixes. -/
abbrev Observer (N : Type*) := {o : Term N // o.WellFormed true 0}

/-- No occurrence of a variable or of `undef` is exposed outside a prefix. In a closed
term an exposed variable witnesses unguarded recursion. -/
def Term.Converges : Term N → Prop
  | .nil | .prefix _ _ => True
  | .var _ | .undef => False
  | .parallel p q | .choice p q => p.Converges ∧ q.Converges
  | .relabel _ p | .fix p => p.Converges

/-- Replace variable `k` by `v`, counting one more binder on entering a recursion.
When unfolding a closed recursion, `v` is closed and no higher index is free. -/
def Term.plug (v : Term N) (k : ℕ) : Term N → Term N
  | .nil => .nil
  | .undef => .undef
  | .var j => if j = k then v else .var j
  | .prefix a p => .prefix a (plug v k p)
  | .choice p q => .choice (plug v k p) (plug v k q)
  | .parallel p q => .parallel (plug v k p) (plug v k q)
  | .relabel f p => .relabel f (plug v k p)
  | .fix p => .fix (plug v (k + 1) p)

/-- One transition. Choice commits to a branch, parallel components interleave or synchronize
on complementary labels, and recursion acts through its unfolding. Relabelling admits only
CCS labels on which the renaming is defined, so it blocks success. Neither `nil` nor `undef`
has a transition. -/
inductive Step : Term N → Option (Label N) → Term N → Prop where
  | prefix {a p} : Step (.prefix a p) a p
  | choiceLeft {p q a r} : Step p a r → Step (.choice p q) a r
  | choiceRight {p q a r} : Step q a r → Step (.choice p q) a r
  | parallelLeft {p q a r} : Step p a r → Step (.parallel p q) a (.parallel r q)
  | parallelRight {p q a r} : Step q a r → Step (.parallel p q) a (.parallel p r)
  | sync {p q a b r s} : Step p (some a) r → Step q (some b) s → a.Complementary b →
      Step (.parallel p q) (some .tau) (.parallel r s)
  | relabel {p q a b} {f : Renaming N} : Step p (some a) q → f.apply a = some b →
      Step (.relabel f p) (some b) (.relabel f q)
  | unfold {p q a} : Step (Term.plug (.fix p) 0 p) a q → Step (.fix p) a q

variable {obs : Bool} {k : ℕ} {p q v : Term N}

private theorem Term.WellFormed.mono (hp : p.WellFormed obs k) {l : ℕ} (h : k ≤ l) :
    p.WellFormed obs l := by
  induction p generalizing k l with
  | nil | undef => trivial
  | var i => exact Nat.lt_of_lt_of_le hp h
  | «prefix» _ _ ih => exact ⟨hp.1, ih hp.2 h⟩
  | choice _ _ ih₁ ih₂ | parallel _ _ ih₁ ih₂ => exact ⟨ih₁ hp.1 h, ih₂ hp.2 h⟩
  | relabel _ _ ih => exact ih hp h
  | fix _ ih => exact ih hp (Nat.succ_le_succ h)

private theorem Term.WellFormed.plug (hp : p.WellFormed obs (k + 1))
    (hv : v.WellFormed obs 0) : (Term.plug v k p).WellFormed obs k := by
  induction p generalizing k with
  | nil | undef => trivial
  | var i =>
    rw [Term.plug]
    split
    · exact hv.mono (Nat.zero_le k)
    · exact lt_of_le_of_ne (Nat.le_of_lt_succ hp) ‹i ≠ k›
  | «prefix» _ _ ih => exact ⟨hp.1, ih hp.2⟩
  | choice _ _ ih₁ ih₂ | parallel _ _ ih₁ ih₂ => exact ⟨ih₁ hp.1, ih₂ hp.2⟩
  | relabel _ _ ih => exact ih hp
  | fix _ ih => exact ih (k := k + 1) hp

/-- A step of a closed term preserves closure and the restriction on success. Only an
observer can take a success step. -/
theorem Step.wellFormed {a} (hs : Step p a q) (hp : p.WellFormed obs 0) :
    (obs = true ∨ a ≠ none) ∧ q.WellFormed obs 0 := by
  induction hs with
  | «prefix» => exact hp
  | choiceLeft _ ih => exact ih hp.1
  | choiceRight _ ih => exact ih hp.2
  | parallelLeft _ ih => exact ⟨(ih hp.1).1, (ih hp.1).2, hp.2⟩
  | parallelRight _ ih => exact ⟨(ih hp.2).1, hp.1, (ih hp.2).2⟩
  | sync _ _ _ ih₁ ih₂ => exact ⟨.inr (by simp), (ih₁ hp.1).2, (ih₂ hp.2).2⟩
  | relabel _ _ ih => exact ⟨.inr (by simp), (ih hp).2⟩
  | «unfold» _ ih => exact ih (Term.WellFormed.plug hp hp)

/-- An observer enables success if it has an outgoing success transition. -/
def Success (o : Observer N) : Prop := ∃ t, Step o.val none t

/-- A closed observer in parallel with a closed process enables success precisely when
its observer component does. -/
theorem parallel_success_iff (o : Observer N) (p : Proc N) :
    (∃ t, Step (.parallel o.val p.val) none t) ↔ Success o := by
  constructor
  · rintro ⟨t, ht⟩
    cases ht with
    | parallelLeft h => exact ⟨_, h⟩
    | parallelRight h =>
      have impossible := (h.wellFormed p.property).1
      simp at impossible
  · rintro ⟨t, ht⟩
    exact ⟨_, .parallelLeft ht⟩

/-- The transition system of observer–process pairs over `N` retains only silent steps
of their parallel composition, including synchronizations. -/
def internal (N : Type*) : LTS (Observer N × Proc N) Unit where
  Tr x _ y := Step (.parallel x.1.val x.2.val) (some .tau) (.parallel y.1.val y.2.val)

/-- A maximal internal computation starting at `x`. An infinite run takes an actual step
at each index. A finite run must end at an internal deadlock and repeats only its last
state as padding. -/
def Computation (x : Observer N × Proc N) (s : ℕ → Observer N × Proc N) : Prop :=
  s 0 = x ∧ ((internal N).OmegaRun s ∨
    ∃ n, (internal N).FiniteRun s n ∧ (internal N).IsTerminal (s n) ∧ ∀ i ≥ n, s i = s n)

/-- Every observer–process pair starts a computation. Apply `CTL.exists_maximalPath`
to the silent transitions and extend a finite path by its deadlocked state. -/
theorem exists_computation (x : Observer N × Proc N) : ∃ s, Computation x s := by
  rcases CTL.exists_maximalPath (lts := internal N) x with ⟨s, hs, h⟩ | ⟨s, n, hs, h, ht⟩
  · exact ⟨s, hs, .inl h⟩
  · refine ⟨fun i => s (min i n), ?_, .inr ⟨n, ?_, ?_, ?_⟩⟩
    · simpa using hs
    · intro i hi
      simpa only [min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)] using h i hi
    · simpa only [min_self, LTS.IsTerminal] using ht
    · intro i hi
      simp only [min_eq_right hi, min_self]

/-- Every position of a computation is internally reachable from its initial pair,
including the repeated endpoint of a finite run. Use `LTS.canReach_omegaRun_apply`
for infinite runs and `LTS.finiteRun_canReach` on finite prefixes. -/
theorem Computation.canReach {x : Observer N × Proc N} {s} (h : Computation x s) (i : ℕ) :
    (internal N).CanReach x (s i) := by
  rcases h with ⟨rfl, h | ⟨n, h, _, htail⟩⟩
  · exact LTS.canReach_omegaRun_apply h i
  · rcases le_total i n with hi | hi
    · exact LTS.finiteRun_canReach (LTS.finiteRun_mono h hi)
    · rw [htail i hi]
      exact LTS.finiteRun_canReach h

/-- Some finite sequence of silent steps, possibly empty, enables observer success. -/
def maySatisfy (p : Proc N) (o : Observer N) : Prop :=
  ∃ y, (internal N).CanReach (o, p) y ∧ Success y.1

/-- Every maximal internal computation enables observer success at some index, and by
index `k` whenever the parallel term at `k` fails to converge. Success at `k` counts. -/
def mustSatisfy (p : Proc N) (o : Observer N) : Prop :=
  ∀ s, Computation (o, p) s → (∃ n, Success (s n).1) ∧
    ∀ k, ¬(Term.parallel (s k).1.val (s k).2.val).Converges → ∃ j ≤ k, Success (s j).1

/-- A process that must satisfy a given observer may satisfy it. -/
theorem mustSatisfy.maySatisfy {p : Proc N} {o : Observer N} (h : mustSatisfy p o) :
    maySatisfy p o := by
  obtain ⟨s, hs⟩ := exists_computation (o, p)
  obtain ⟨i, hi⟩ := (h s hs).1
  exact ⟨s i, hs.canReach i, hi⟩

/-- Every observer that `p` may satisfy is one that `q` may satisfy. -/
def mayLE (p q : Proc N) : Prop := ∀ o, maySatisfy p o → maySatisfy q o

/-- Every observer that `p` must satisfy is one that `q` must satisfy. -/
def mustLE (p q : Proc N) : Prop := ∀ o, mustSatisfy p o → mustSatisfy q o

/-- The testing preorder on closed processes requires both may and must inclusion. -/
def testingLE (p q : Proc N) : Prop := mayLE p q ∧ mustLE p q

/-- May testing is a preorder by `InvImage.isPreorder` for the may predicate. -/
instance instIsPreorderMayLE : IsPreorder (Proc N) mayLE :=
  InvImage.isPreorder (r := (· ≤ ·)) maySatisfy

/-- Must testing is a preorder by `InvImage.isPreorder` for the must predicate. -/
instance instIsPreorderMustLE : IsPreorder (Proc N) mustLE :=
  InvImage.isPreorder (r := (· ≤ ·)) mustSatisfy

/-- The joint testing preorder pulls back the product order by `InvImage.isPreorder`. -/
instance instIsPreorderTestingLE : IsPreorder (Proc N) testingLE :=
  InvImage.isPreorder (r := (· ≤ ·)) (fun p => (maySatisfy p, mustSatisfy p))

/-- Two closed processes are may equivalent if they may satisfy the same observers. -/
def mayEquivalent (p q : Proc N) : Prop := AntisymmRel mayLE p q

/-- Two closed processes are must equivalent if they must satisfy the same observers. -/
def mustEquivalent (p q : Proc N) : Prop := AntisymmRel mustLE p q

/-- Testing equivalence on closed CCS processes is mutual comparison in the testing
preorder. Thus every observer gives both processes the same may and the same must result. -/
def testingEquivalent (p q : Proc N) : Prop := testingLE p q ∧ testingLE q p

/-- May equivalence is an equivalence relation by `AntisymmRel.setoid`. -/
theorem mayEquivalent_equivalence : Equivalence (@mayEquivalent N) :=
  (AntisymmRel.setoid (Proc N) mayLE).iseqv

/-- Must equivalence is an equivalence relation by `AntisymmRel.setoid`. -/
theorem mustEquivalent_equivalence : Equivalence (@mustEquivalent N) :=
  (AntisymmRel.setoid (Proc N) mustLE).iseqv

/-- Testing equivalence is an equivalence relation by `AntisymmRel.setoid`. -/
theorem testingEquivalent_equivalence : Equivalence (@testingEquivalent N) :=
  (AntisymmRel.setoid (Proc N) testingLE).iseqv

/-- Two closed processes are testing equivalent exactly when they agree on both
satisfaction predicates for each observer. -/
theorem testingEquivalent_iff {p q : Proc N} : testingEquivalent p q ↔
    ∀ o, (maySatisfy p o ↔ maySatisfy q o) ∧ (mustSatisfy p o ↔ mustSatisfy q o) := by
  constructor
  · rintro ⟨⟨may, must⟩, ⟨may', must'⟩⟩ o
    exact ⟨⟨may o, may' o⟩, ⟨must o, must' o⟩⟩
  · intro h
    exact ⟨⟨fun o => (h o).1.mp, fun o => (h o).2.mp⟩,
      ⟨fun o => (h o).1.mpr, fun o => (h o).2.mpr⟩⟩

end Cslib.CCS.Testing
