/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.Framework.Basic
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Memoized dynamic programming evaluation

Memoized top-down evaluation: a cache hit is free, while a miss
computes the dependencies first, charges the transition cost, and
stores the value (the CLRS chapter 14 memoized method).

This module proves cache-validity correctness: from a valid cache,
memoized evaluation returns the solution and keeps the cache valid. The evaluator
itself works for any well-founded, list-valued dependencies. On a finite subproblem
type (`[Fintype S]`, used to form the reachable set as a filter of `Finset.univ`), it
also characterizes the set filled from the empty cache as the subproblems reachable
from the query, and proves the exact reachable-set cost: from the empty cache, the
cost is the sum of transition costs over the reachable subproblems, each occurring
once in the sum. This is a total-cost equality, not a per-subproblem execution count.
-/

namespace Cslib.Algorithms.Lean.DynamicProgramming

universe u v

variable {S : Type u} {V : Type v}

namespace Problem

variable (P : Problem S V)

/-- Fold a list through a cache-threading computation. -/
def scanDeps {ι : Type*} [DecidableEq S] :
    (ι → (S → Option V) → TimeM ℕ (V × (S → Option V))) →
      List ι → (S → Option V) → TimeM ℕ (S → Option V)
  | _, [], C => pure C
  | go, y :: ys, C => do
      let (_, C') ← go y C
      scanDeps go ys C'

/-- Memoized evaluation: a cache hit is free; a miss computes the
dependencies first, charges this subproblem's transition cost, and
stores the value. -/
def memo [DecidableEq S] [Inhabited V] (x : S) (C : S → Option V) :
    TimeM ℕ (V × (S → Option V)) :=
  P.wf.fix
    (fun x
      (rec : ∀ y, DependsOn P.deps y x →
        (S → Option V) → TimeM ℕ (V × (S → Option V)))
      (C : S → Option V) =>
      match C x with
      | some v => pure (v, C)
      | none => do
          let C' ← scanDeps (fun y C₀ => rec y.1 y.2 C₀) (P.deps x).attach C
          TimeM.tick (P.cost x)
          let v := P.step x fun y _ => (C' y).getD default
          pure (v, Function.update C' x (some v)))
    x C

/-- A cache is valid when every stored value is the solution. -/
def CacheValid (C : S → Option V) : Prop :=
  ∀ x v, C x = some v → v = P.solution x

/-- Scanning a mapped list is scanning the list with the map composed into the step. -/
private theorem scanDeps_map {ι κ : Type*} [DecidableEq S]
    (go : κ → (S → Option V) → TimeM ℕ (V × (S → Option V))) (f : ι → κ)
    (l : List ι) (C : S → Option V) :
    scanDeps go (l.map f) C = scanDeps (fun y => go (f y)) l C := by
  induction l generalizing C with
  | nil => simp only [List.map_nil, scanDeps]
  | cons y ys ih => simp only [List.map_cons, scanDeps, ih]

/-- Unfolding equation for `memo`. -/
private theorem memo_eq [DecidableEq S] [Inhabited V] (x : S)
    (C : S → Option V) :
    P.memo x C = (match C x with
      | some v => pure (v, C)
      | none => do
          let C' ← scanDeps (fun y C => P.memo y C) (P.deps x) C
          TimeM.tick (P.cost x)
          let v := P.step x fun y _ => (C' y).getD default
          pure (v, Function.update C' x (some v))) := by
  unfold Problem.memo
  rw [WellFounded.fix_eq]
  dsimp only
  cases hCx : C x
  · dsimp only
    congr 1
    conv_rhs => rw [← List.attach_map_subtype_val (P.deps x)]
    rw [scanDeps_map]
  · rfl

/-- Scan invariant: validity, filling, and preservation. -/
private theorem scanDeps_all [DecidableEq S]
    {go : (y : S) → (S → Option V) → TimeM ℕ (V × (S → Option V))}
    {l : List S} {C : S → Option V}
    (hgo : ∀ z ∈ l, ∀ C₀, P.CacheValid C₀ →
      P.CacheValid ((go z C₀).ret.2) ∧
        (go z C₀).ret.2 z = some (P.solution z) ∧
        (∀ w v, C₀ w = some v → (go z C₀).ret.2 w = some v))
    (hC : P.CacheValid C) :
    P.CacheValid ((scanDeps go l C).ret) ∧
      (∀ y ∈ l, (scanDeps go l C).ret y = some (P.solution y)) ∧
      (∀ w v, C w = some v → (scanDeps go l C).ret w = some v) := by
  induction l generalizing C with
  | nil => exact ⟨hC, by simp, fun _ _ h => h⟩
  | cons y ys ih =>
      obtain ⟨hgoy, hgo⟩ := List.forall_mem_cons.mp hgo
      obtain ⟨hC₁, hfill₁, hpres₁⟩ := hgoy C hC
      obtain ⟨hC₂, hfill₂, hpres₂⟩ := ih hgo hC₁
      exact ⟨hC₂, List.forall_mem_cons.mpr ⟨hpres₂ y _ hfill₁, hfill₂⟩,
        fun w v h => hpres₂ w v (hpres₁ w v h)⟩

/-- With decidable equality on subproblems and an inhabited value type, evaluating a
well-founded problem from a valid cache returns and stores the solution at the query,
keeps the cache valid and preserves every previously stored value. -/
private theorem memo_all [DecidableEq S] [Inhabited V] (x : S)
    {C : S → Option V} (hC : P.CacheValid C) :
    (P.memo x C).ret.1 = P.solution x ∧ P.CacheValid (P.memo x C).ret.2 ∧
      (P.memo x C).ret.2 x = some (P.solution x) ∧
      (∀ w v, C w = some v → (P.memo x C).ret.2 w = some v) := by
  induction x using P.wf.induction generalizing C with
  | _ x ih =>
      rw [memo_eq]
      cases hCx : C x with
      | some v =>
          obtain rfl := hC x v hCx
          exact ⟨rfl, hC, hCx, fun _ _ h => h⟩
      | none =>
          obtain ⟨hC₁, hfill, hpres⟩ := scanDeps_all P (fun z hz _ hC₀ => (ih z hz hC₀).2) hC
          have hv : P.step x (fun y _ => ((scanDeps (fun y C => P.memo y C)
              (P.deps x) C).ret y).getD default) = P.solution x := by
            rw [P.solution_eq x]
            congr 1
            funext y hy
            simp [hfill y hy]
          simp only [TimeM.ret_bind, TimeM.ret_pure, hv, Function.update_self]
          refine ⟨trivial, fun w u hw => ?_, trivial, fun w u hw => ?_⟩
          · by_cases hwx : w = x
            · subst hwx
              simpa [eq_comm] using hw
            · exact hC₁ w u (by simpa [hwx] using hw)
          · rw [Function.update_of_ne (by rintro rfl; simp [hCx] at hw)]
            exact hpres w u hw

/-- From a valid cache, memoized evaluation ends with a valid cache
that holds the solution at `x`. -/
theorem memo_valid [DecidableEq S] [Inhabited V] (x : S) {C : S → Option V}
    (hC : P.CacheValid C) :
    CacheValid P (P.memo x C).ret.2 ∧ (P.memo x C).ret.2 x = some (P.solution x) :=
  ⟨(P.memo_all x hC).2.1, (P.memo_all x hC).2.2.1⟩

/-- Memoized evaluation from a valid cache returns the solution. -/
theorem memo_ret [DecidableEq S] [Inhabited V] (x : S) {C : S → Option V}
    (hC : P.CacheValid C) :
    (P.memo x C).ret.1 = P.solution x :=
  (P.memo_all x hC).1

open Classical in
/-- **Reachable subproblems.** On a finite subproblem type, the subproblems reachable
from `q` by following dependency lists: `q` itself and its transitive dependencies. -/
noncomputable def reach [Fintype S] (q : S) : Finset S :=
  Finset.univ.filter fun y => Relation.ReflTransGen (DependsOn P.deps) y q

/-- `y` is in `P.reach q` exactly when `y` reaches `q` by zero or more dependency steps. -/
@[simp] theorem mem_reach [Fintype S] (q y : S) :
    y ∈ P.reach q ↔ Relation.ReflTransGen (DependsOn P.deps) y q := by
  simp [Problem.reach, Finset.mem_filter]

/-- A cache is dependency-closed when every stored entry's
dependencies are also stored. -/
private def CacheClosed (C : S → Option V) : Prop :=
  ∀ x v, C x = some v → ∀ y ∈ P.deps x, (C y).isSome

/-- Closed caches fill every transitive dependency of a filled entry. -/
private theorem closed_isSome_of_reflTransGen {C : S → Option V}
    (hCl : P.CacheClosed C) {a b : S} (h : Relation.ReflTransGen (DependsOn P.deps) b a) :
    (C a).isSome → (C b).isSome := by
  induction h with
  | refl => exact id
  | tail _ step ih =>
      intro ha
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ha
      exact ih (hCl _ v hv _ step)

/-- For a well-founded problem with decidable equality on subproblems, suppose each step
on a list member preserves dependency closure and takes the union of a closed cache's
domain with the subproblems reachable from that member. Scanning from a closed cache
then preserves closure and takes the union of its domain with all such reachable sets. -/
private theorem scanDeps_computed [DecidableEq S]
    {go : (y : S) → (S → Option V) → TimeM ℕ (V × (S → Option V))}
    {l : List S} {C : S → Option V}
    (hgo : ∀ z ∈ l, ∀ C₀, P.CacheClosed C₀ →
      P.CacheClosed ((go z C₀).ret.2) ∧
        (∀ w, ((go z C₀).ret.2 w).isSome ↔
          (C₀ w).isSome ∨ Relation.ReflTransGen (DependsOn P.deps) w z))
    (hCl : P.CacheClosed C) :
    P.CacheClosed ((scanDeps go l C).ret) ∧
      (∀ w, ((scanDeps go l C).ret w).isSome ↔
        (C w).isSome ∨ ∃ z ∈ l, Relation.ReflTransGen (DependsOn P.deps) w z) := by
  induction l generalizing C with
  | nil => exact ⟨hCl, by simp [scanDeps]⟩
  | cons y ys ih =>
      obtain ⟨hgoy, hgo⟩ := List.forall_mem_cons.mp hgo
      obtain ⟨hCl₁, hiff₁⟩ := hgoy C hCl
      obtain ⟨hCl₂, hiff₂⟩ := ih hgo hCl₁
      refine ⟨hCl₂, fun w => (hiff₂ w).trans ?_⟩
      rw [hiff₁ w, List.exists_mem_cons_iff, or_assoc]

/-- With decidable equality on subproblems and an inhabited value type, evaluating a
well-founded problem from a dependency-closed cache preserves closure. The resulting
domain is the union of the old domain and the subproblems reachable from the query. -/
private theorem memo_computed_aux [DecidableEq S] [Inhabited V] (x : S)
    {C : S → Option V} (hCl : P.CacheClosed C) :
    P.CacheClosed ((P.memo x C).ret.2) ∧
      (∀ w, ((P.memo x C).ret.2 w).isSome ↔
        (C w).isSome ∨ Relation.ReflTransGen (DependsOn P.deps) w x) := by
  induction x using P.wf.induction generalizing C with
  | _ x ih =>
      rw [memo_eq]
      cases hCx : C x with
      | some v =>
          exact ⟨hCl, fun w => ⟨Or.inl, fun h => h.elim id fun h =>
            P.closed_isSome_of_reflTransGen hCl h (by simp [hCx])⟩⟩
      | none =>
          obtain ⟨hCl₁, hiff₁⟩ := scanDeps_computed P (l := P.deps x)
            (fun z hz _ hCl₀ => ih z hz hCl₀) hCl
          simp only [TimeM.ret_bind, TimeM.ret_pure]
          refine ⟨fun w u hw y hy => ?_, fun w => ?_⟩ <;> rw [Function.update_apply]
          · split
            · rfl
            · by_cases hwx : w = x
              · subst hwx
                exact (hiff₁ y).mpr (Or.inr ⟨y, hy, .refl⟩)
              · exact hCl₁ w u (by simpa [hwx] using hw) y hy
          · split
            · rename_i hwx
              simp [hwx, Relation.ReflTransGen.refl]
            · rename_i hwx
              rw [hiff₁, Relation.ReflTransGen.cases_tail_iff _ w x]
              simp only [Ne.symm hwx, false_or, DependsOn, and_comm]

/-- On a finite subproblem type, memoized evaluation from the empty cache fills exactly the
subproblems reachable from the query. -/
theorem memo_computed [DecidableEq S] [Inhabited V] [Fintype S] (q y : S) :
    ((P.memo q fun _ => none).ret.2 y).isSome ↔ y ∈ P.reach q := by
  have hclosed : P.CacheClosed (fun _ => none) := fun x v hx => by simp at hx
  simpa using (P.memo_computed_aux q hclosed).2 y

/-- On a finite subproblem type, if `y` is a dependency of `x`, then `x` is neither `y` nor
a transitive dependency of `y`. -/
theorem notMem_reach_of_mem_deps [Fintype S] {x y : S} (hy : y ∈ P.deps x) :
    x ∉ P.reach y := by
  intro hx
  rw [P.mem_reach] at hx
  have cycle := Relation.TransGen.tail' hx hy
  exact WellFounded.asymmetric (h := P.wf.transGen) x x cycle cycle

/-- For a well-founded problem on a finite subproblem type, the sum of the transition
costs of the subproblems stored in the cache. -/
private def storedCost [Fintype S] (C : S → Option V) : ℕ :=
  ∑ y with (C y).isSome, P.cost y

/-- For a well-founded problem with finite subproblem type, decidable equality on it and
an inhabited value type, evaluation from a dependency-closed cache increases the stored
cost by exactly the time charged. -/
private theorem memo_time_aux [DecidableEq S] [Inhabited V] [Fintype S]
    (x : S) {C : S → Option V} (hCl : P.CacheClosed C) :
    P.storedCost C + (P.memo x C).time = P.storedCost (P.memo x C).ret.2 := by
  induction x using P.wf.induction generalizing C with
  | _ x ih =>
      rw [memo_eq]
      cases hCx : C x with
      | some v => simp
      | none =>
          have scan : ∀ l : List S, (∀ y ∈ l, y ∈ P.deps x) → ∀ C, P.CacheClosed C →
              P.storedCost C + (scanDeps (fun y C => P.memo y C) l C).time =
                P.storedCost (scanDeps (fun y C => P.memo y C) l C).ret := by
            intro l
            induction l with
            | nil => simp [scanDeps]
            | cons y ys ihl =>
                intro hl C hCl
                obtain ⟨hy, hys⟩ := List.forall_mem_cons.mp hl
                simp only [scanDeps, TimeM.time_bind, TimeM.ret_bind, ← Nat.add_assoc, ih y hy hCl]
                exact ihl hys _ (P.memo_computed_aux y hCl).1
          -- A dependency cannot reach the query, so the scan leaves its slot empty.
          have hfresh : (scanDeps (fun y C => P.memo y C) (P.deps x) C).ret x = none := by
            rw [← Option.not_isSome_iff_eq_none,
              (scanDeps_computed P (fun z _ _ => P.memo_computed_aux z) hCl).2 x]
            rintro (h | ⟨z, hz, h⟩)
            · simp [hCx] at h
            · exact P.notMem_reach_of_mem_deps hz ((P.mem_reach z x).mpr h)
          have hupdate (C : S → Option V) (v : V) (h : C x = none) :
              P.storedCost (Function.update C x (some v)) = P.storedCost C + P.cost x := by
            have heq : ({y | (Function.update C x (some v) y).isSome} : Finset S) =
                insert x ({y | (C y).isSome} : Finset S) := by
              ext y
              by_cases hy : y = x <;> simp [hy]
            rw [storedCost, storedCost, heq, Finset.sum_insert (by simp [h]), Nat.add_comm]
          simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, TimeM.time_pure,
            TimeM.ret_pure, Nat.add_zero, ← Nat.add_assoc, scan _ (fun _ h => h) C hCl,
            hupdate _ _ hfresh]

/-- On a finite subproblem type, memoized evaluation from the empty cache costs exactly the
sum of transition costs over the subproblems reachable from the query, each reachable
subproblem's cost occurring once in the sum. This is a total-cost equality, not a count of
executions per subproblem. -/
theorem memo_time [DecidableEq S] [Inhabited V] [Fintype S] (q : S) :
    (P.memo q fun _ => none).time = ∑ y ∈ P.reach q, P.cost y := by
  have hclosed : P.CacheClosed (fun _ => none) := fun x v hx => by simp at hx
  have hdomain : ({y | ((P.memo q fun _ => none).ret.2 y).isSome} : Finset S) = P.reach q := by
    ext y
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using P.memo_computed q y
  simpa [storedCost, hdomain] using P.memo_time_aux q hclosed

end Problem

end Cslib.Algorithms.Lean.DynamicProgramming
