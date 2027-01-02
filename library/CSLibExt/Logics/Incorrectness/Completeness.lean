/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Incorrectness.Soundness
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Logic.Function.DependsOn
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Piecewise

/-!
# Relative completeness of incorrectness logic

Over infinitely many variables, every true triple whose precondition is finitely supported is
derivable: for each command and outcome, the rules derive the triple whose postcondition is the set
of all states reachable from that precondition with that outcome. Assertions are arbitrary sets of
states, and the rule of consequence uses their inclusions.

## References

* [P. W. O'Hearn, *Incorrectness Logic* (Theorems 5 and 6)][ohearn2020incorrectness]
  (not read; unverified)
-/

namespace IncorrectnessLogic

variable {Var Val : Type*}

/-- An assertion is **finitely supported** if there is a finite set `S` of variables such that
changing the values of any variables outside `S`, possibly infinitely many at once, does not change
whether a state satisfies the assertion. -/
@[expose] public def FinitelySupported (p : Assertion Var Val) : Prop :=
  ∃ S : Set Var, S.Finite ∧ DependsOn (· ∈ p) S

private theorem fresh_of_dependsOn {p : Assertion Var Val} {S : Set Var}
    (h : DependsOn (· ∈ p) S) {y : Var} (hy : y ∉ S) : Fresh p y := by
  classical
  intro σ v
  refine iff_of_eq (h fun x hx => ?_)
  have hxy : x ≠ y := fun he => hy (he ▸ hx)
  simp [update, hxy]

private theorem finite_freeVars_expr (e : Expr Var Val) : e.freeVars.Finite := by
  induction e with
  | var x => exact Set.finite_singleton x
  | app n f args ih =>
    refine (Set.finite_iUnion ih).subset ?_
    rintro x ⟨i, hx⟩
    exact Set.mem_iUnion.mpr ⟨i, hx⟩

private theorem finite_freeVars (C : Command Var Val) : C.freeVars.Finite := by
  induction C with
  | skip | error => exact Set.finite_empty
  | assume B =>
    refine (Set.finite_iUnion fun i => finite_freeVars_expr (B.args i)).subset ?_
    rintro x ⟨i, hx⟩
    exact Set.mem_iUnion.mpr ⟨i, hx⟩
  | assign x e => exact (Set.finite_singleton x).union (finite_freeVars_expr e)
  | nondet x => exact Set.finite_singleton x
  | localVar x C ih => exact ih.subset Set.sdiff_subset
  | seq C D ihC ihD | choice C D ihC ihD => exact ihC.union ihD
  | star C ih => exact ih

-- The strongest postcondition: every state reachable from `p` with outcome `ε`.
private abbrev post (C : Command Var Val) (ε : Outcome) (p : Assertion Var Val) :
    Assertion Var Val :=
  {τ | ∃ σ ∈ p, C.denote ε σ τ}

private theorem dependsOn_post {C : Command Var Val} {p : Assertion Var Val} {T : Set Var}
    (hC : C.freeVars ⊆ T) (hp : DependsOn (· ∈ p) T) (ε : Outcome) :
    DependsOn (· ∈ post C ε p) T := by
  classical
  suffices h : ∀ ⦃τ τ' : State Var Val⦄, (∀ x ∈ T, τ x = τ' x) → τ ∈ post C ε p →
      τ' ∈ post C ε p from
    fun τ τ' he => propext ⟨h he, h fun x hx => (he x hx).symm⟩
  rintro τ τ' he ⟨σ, hσ, hr⟩
  have hτ' : T.piecewise τ τ' = τ' := by
    funext x
    by_cases hx : x ∈ T <;> simp [hx, he]
  have hσ' : (T.piecewise σ τ' ∈ p) = (σ ∈ p) := hp fun x hx => by simp [hx]
  have hr' := denote_piecewise C hC τ' hr
  rw [hτ'] at hr'
  exact ⟨T.piecewise σ τ', hσ'.mpr hσ, hr'⟩

private theorem finitelySupported_post (C : Command Var Val) (ε : Outcome)
    {p : Assertion Var Val} (hp : FinitelySupported p) : FinitelySupported (post C ε p) := by
  obtain ⟨S, hS, hp⟩ := hp
  exact ⟨S ∪ C.freeVars, hS.union (finite_freeVars C),
    dependsOn_post Set.subset_union_right (hp.mono Set.subset_union_left) ε⟩

-- The states reachable from `p` after exactly `n` normal executions of `C`.
private abbrev iter (C : Command Var Val) (p : Assertion Var Val) (n : ℕ) : Assertion Var Val :=
  (post C .ok)^[n] p

private theorem iter_succ (C : Command Var Val) (p : Assertion Var Val) (n : ℕ) :
    iter C p (n + 1) = post C .ok (iter C p n) :=
  Function.iterate_succ_apply' ..

private theorem finitelySupported_iter (C : Command Var Val) {p : Assertion Var Val}
    (hp : FinitelySupported p) :
    (∀ n, FinitelySupported (iter C p n)) ∧ FinitelySupported {σ | ∃ n, σ ∈ iter C p n} := by
  obtain ⟨S, hS, hp⟩ := hp
  have hT : (S ∪ C.freeVars).Finite := hS.union (finite_freeVars C)
  have h (n : ℕ) : DependsOn (· ∈ iter C p n) (S ∪ C.freeVars) := by
    induction n with
    | zero => exact hp.mono Set.subset_union_left
    | succ n ih =>
      rw [iter_succ]
      exact dependsOn_post Set.subset_union_right ih .ok
  exact ⟨fun n => ⟨_, hT, h n⟩, _, hT, fun σ τ he => propext (exists_congr fun n =>
    iff_of_eq (h n he))⟩

-- An assertion closed under normal executions of `C` contains the normal results of its powers,
-- and an error of a power is an error of a single execution of `C`.
private theorem of_power {C : Command Var Val} {u : Assertion Var Val} (hu : post C .ok u ⊆ u)
    (n : ℕ) {σ τ : State Var Val} (hσ : σ ∈ u) :
    (power C.denote n .ok σ τ → τ ∈ u) ∧ (power C.denote n .er σ τ → τ ∈ post C .er u) := by
  induction n generalizing σ with
  | zero => exact ⟨fun h => h.2 ▸ hσ, fun h => nomatch h.1⟩
  | succ n ih =>
    constructor
    · rintro (⟨μ, hμ, h⟩ | ⟨he, _⟩)
      · exact (ih (hu ⟨σ, hσ, hμ⟩)).1 h
      · contradiction
    · rintro (⟨μ, hμ, h⟩ | ⟨_, h⟩)
      · exact (ih (hu ⟨σ, hσ, hμ⟩)).2 h
      · exact ⟨σ, hσ, h⟩

private theorem update_eq_piecewise (σ : State Var Val) (y : Var) (v : Val)
    [∀ x, Decidable (x ∈ ({y}ᶜ : Set Var))] :
    update σ y v = Set.piecewise {y}ᶜ σ fun _ => v := by
  classical
  funext z
  by_cases hz : z = y <;> simp [update, hz]

-- Store the old value of `x` in a fresh variable `y` before the assignment.
private theorem post_assign_subset {p : Assertion Var Val} {x y : Var} {e : Expr Var Val}
    (hyx : y ≠ x) (hp : Fresh p y) (hy : y ∉ (Command.assign x e).freeVars) :
    post (.assign x e) .ok p ⊆ assignmentPost p x y e := by
  classical
  rintro τ ⟨σ, hσ, hr⟩
  have hr' := denote_piecewise _ (Set.subset_compl_singleton_iff.mpr hy) (fun _ => σ x) hr
  rw [← update_eq_piecewise, ← update_eq_piecewise] at hr'
  have hτ : update τ y (σ x) = update (update σ y (σ x)) x (e.eval (update σ y (σ x))) := hr'.2
  have hback : update (update τ y (σ x)) x (update τ y (σ x) y) = update σ y (σ x) := by
    funext z
    rw [hτ]
    by_cases hz : z = x
    · simp [update, hz, hyx, hyx.symm]
    · simp [update, hz]
  refine ⟨σ x, ?_, ?_⟩
  · change update (update τ y (σ x)) x (update τ y (σ x) y) ∈ p
    exact hback ▸ (hp _ _).mpr hσ
  · change update τ y (σ x) x = e.eval (update (update τ y (σ x)) x (update τ y (σ x) y))
    rw [hback, hτ]
    simp [update]

-- Rename the local variable `x` to a fresh `y`, which then holds the values local to the block.
private theorem post_localVar_subset {p : Assertion Var Val} {C : Command Var Val} {x y : Var}
    (hyx : y ≠ x) (hp : Fresh p y) (hy : y ∉ C.freeVars) (ε : Outcome) :
    post (.localVar x C) ε p ⊆ existsVar y (post (C.rename (swap x y)) ε p) := by
  classical
  rintro τ ⟨σ, hσ, σ₀, τ₀, v, hr, rfl, rfl⟩
  have hswap (s : State Var Val) :
      update (update s x v) y (s x) ∘ Equiv.swap x y = update s y v := by
    funext z
    by_cases hzx : z = x
    · simp [update, hzx, hyx.symm]
    · by_cases hzy : z = y
      · simp [update, hzy, hyx.symm]
      · simp [update, Equiv.swap_apply_of_ne_of_ne hzx hzy, hzx, hzy]
  refine ⟨τ₀ x, _, (hp _ (σ₀ x)).mpr hσ, (denote_rename C (Equiv.swap x y) ..).mpr ?_⟩
  rw [hswap, hswap, update_eq_piecewise, update_eq_piecewise]
  exact denote_piecewise C (Set.subset_compl_singleton_iff.mpr hy) _ hr

-- The recursion measure of the completeness proof, which renaming preserves.
private def size : Command Var Val → ℕ
  | .localVar _ C | .star C => size C + 1
  | .seq C D | .choice C D => size C + size D + 1
  | _ => 0

private theorem size_rename (C : Command Var Val) (ρ : Var → Var) :
    size (C.rename ρ) = size C := by
  induction C <;> simp_all [Command.rename, size]

private theorem exists_fresh [Infinite Var] {p : Assertion Var Val} (hp : FinitelySupported p)
    (C : Command Var Val) (x : Var) : ∃ y, y ≠ x ∧ Fresh p y ∧ y ∉ C.freeVars := by
  obtain ⟨S, hS, hp⟩ := hp
  obtain ⟨y, hy⟩ := (((Set.finite_singleton x).union hS).union (finite_freeVars C)).exists_notMem
  simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hy
  exact ⟨y, hy.1.1, fresh_of_dependsOn hp hy.1.2, hy.2⟩

-- Every command derives its strongest postcondition.
private theorem derivable_post [Infinite Var] (C : Command Var Val) (ε : Outcome)
    {p : Assertion Var Val} (hp : FinitelySupported p) : Derivable p C ε (post C ε p) := by
  match C, ε with
  | .skip, .ok =>
    exact .consequence (.skipOk p) subset_rfl (by rintro τ ⟨σ, hσ, _, rfl⟩; exact hσ)
  | .error, .er =>
    exact .consequence (.errorEr p) subset_rfl (by rintro τ ⟨σ, hσ, _, rfl⟩; exact hσ)
  | .assume B, .ok =>
    exact .consequence (.assumeOk p B) subset_rfl
      (by rintro τ ⟨σ, hσ, _, rfl, hB⟩; exact ⟨hσ, hB⟩)
  | .skip, .er | .error, .ok | .assume B, .er | .assign x e, .er | .nondet x, .er =>
    exact .consequence (.empty p _ _) subset_rfl (by rintro τ ⟨σ, _, h, _⟩; exact nomatch h)
  | .assign x e, .ok =>
    obtain ⟨y, hyx, hpy, hy⟩ := exists_fresh hp (.assign x e) x
    exact .consequence (.assignOk p x y e hyx hpy fun h => hy (Or.inr h)) subset_rfl
      (post_assign_subset hyx hpy hy)
  | .nondet x, .ok =>
    refine .consequence (.nondetOk p x) subset_rfl ?_
    rintro τ ⟨σ, hσ, _, v, rfl⟩
    exact ⟨σ x, by simpa [update] using hσ⟩
  | .localVar x C, ε =>
    obtain ⟨y, hyx, hpy, hy⟩ := exists_fresh hp C x
    exact .consequence (.localVar x y hpy hy (derivable_post (C.rename (swap x y)) ε hp))
      subset_rfl (post_localVar_subset hyx hpy hy ε)
  | .seq C D, .ok =>
    refine .consequence (.seq (derivable_post C .ok hp)
      (derivable_post D .ok (finitelySupported_post C .ok hp))) subset_rfl ?_
    rintro τ ⟨σ, hσ, ⟨μ, hμ, hr⟩ | ⟨h, _⟩⟩
    · exact ⟨μ, ⟨σ, hσ, hμ⟩, hr⟩
    · exact nomatch h
  | .seq C D, .er =>
    refine .consequence (.disjunction (.seqEr (derivable_post C .er hp))
      (.seq (derivable_post C .ok hp)
        (derivable_post D .er (finitelySupported_post C .ok hp)))) (Set.union_self p).subset ?_
    rintro τ ⟨σ, hσ, ⟨μ, hμ, hr⟩ | ⟨_, hr⟩⟩
    · exact Or.inr ⟨μ, ⟨σ, hσ, hμ⟩, hr⟩
    · exact Or.inl ⟨σ, hσ, hr⟩
  | .choice C D, ε =>
    refine .consequence (.disjunction (.choiceLeft (derivable_post C ε hp))
      (.choiceRight (derivable_post D ε hp))) (Set.union_self p).subset ?_
    rintro τ ⟨σ, hσ, hr | hr⟩
    · exact Or.inl ⟨σ, hσ, hr⟩
    · exact Or.inr ⟨σ, hσ, hr⟩
  | .star C, ε =>
    obtain ⟨hn, hu⟩ := finitelySupported_iter C hp
    have hstar : Derivable p (.star C) .ok {σ | ∃ n, σ ∈ iter C p n} :=
      .starFamily (iter C p) C fun n => iter_succ C p n ▸ derivable_post C .ok (hn n)
    have hclosed : post C .ok {σ | ∃ n, σ ∈ iter C p n} ⊆ {σ | ∃ n, σ ∈ iter C p n} := by
      rintro τ ⟨σ, ⟨n, hσ⟩, hr⟩
      exact ⟨n + 1, iter_succ C p n ▸ ⟨σ, hσ, hr⟩⟩
    match ε with
    | .ok =>
      refine .consequence hstar subset_rfl ?_
      rintro τ ⟨σ, hσ, n, hr⟩
      exact (of_power hclosed n ⟨0, hσ⟩).1 hr
    | .er =>
      refine .consequence (.starStep (.seq hstar (derivable_post C .er hu))) subset_rfl ?_
      rintro τ ⟨σ, hσ, n, hr⟩
      exact (of_power hclosed n ⟨0, hσ⟩).2 hr
termination_by size C
decreasing_by all_goals simp only [size, size_rename]; omega

/-- **Relative completeness from a finitely supported precondition.** Let there be infinitely many
variables, and let the precondition `p` be finitely supported. Then every true triple
`[p] C [ε: q]` is derivable, for either outcome `ε` and for an arbitrary set of states `q`. The
assertions in the derivation are arbitrary sets of states, and the rule of consequence uses their
inclusions.

Compare P. W. O'Hearn, "Incorrectness logic", *Proceedings of the ACM on Programming Languages*
4(POPL), Article 10 (2020), Theorem 6, for finitely supported predicates (not read; unverified).
DOI: 10.1145/3371078. -/
public theorem derivable_of_valid [Infinite Var] {p q : Assertion Var Val} {C : Command Var Val}
    {ε : Outcome} (hp : FinitelySupported p) (h : Valid p C ε q) : Derivable p C ε q :=
  .consequence (derivable_post C ε hp) subset_rfl h

/-- **Incorrectness logic is sound and relatively complete.** Let the set of variables be
countably infinite, and let the set of values contain a copy of the natural numbers. Assertions are
arbitrary sets of states, and the rule of consequence uses their inclusions. Then:

* every derivable triple `[p] C [ε: q]` is true;
* every true triple `[p] C [ε: q]` whose assertions `p` and `q` are both finitely supported is
  derivable.

Completeness is relative to semantic assertions and their true inclusions: the assertions in a
derivation need not be expressible in any syntax. Three hypotheses are stated but not used: that
the variables are countable, that the values contain the natural numbers, and that `q` is finitely
supported.

P. W. O'Hearn, "Incorrectness logic", *Proceedings of the ACM on Programming Languages*
4(POPL), Article 10 (2020), Theorem 5, Section 5.1 and Theorem 6 (not read; unverified).
DOI: 10.1145/3371078. -/
public theorem derivable_sound_and_relatively_complete {Var Val : Type*} [Infinite Var]
    [_hVar : Countable Var] (_hVal : Nonempty (ℕ ↪ Val)) :
    (∀ (p : Assertion Var Val) (C : Command Var Val) (ε : Outcome) (q : Assertion Var Val),
      Derivable p C ε q → Valid p C ε q) ∧
    ∀ (p : Assertion Var Val) (C : Command Var Val) (ε : Outcome) (q : Assertion Var Val),
      FinitelySupported p → FinitelySupported q → Valid p C ε q → Derivable p C ε q :=
  ⟨derivable_sound, fun _ _ _ _ hp _ h => derivable_of_valid hp h⟩

end IncorrectnessLogic
