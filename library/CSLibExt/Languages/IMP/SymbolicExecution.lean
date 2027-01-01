/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Bounded symbolic execution for IMP
-/
module

public import CSLibExt.Languages.IMP.ConstantFolding

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Bounded symbolic execution for IMP

Dynamically bounded path enumeration with checked pruning.
-/

@[expose] public section

namespace Cslib.IMP

namespace AExp

/-- Substitute a symbolic store into an arithmetic expr. -/
def subst (σ : Nat → AExp) : AExp → AExp
  | .const v => .const v
  | .var x => σ x
  | .add l r => .add (subst σ l) (subst σ r)
  | .sub l r => .sub (subst σ l) (subst σ r)
  | .mul l r => .mul (subst σ l) (subst σ r)

theorem eval_subst (σ : Nat → AExp) (a : AExp)
    (s : State) :
    (subst σ a).eval s = a.eval (fun x => (σ x).eval s) := by
  induction a with
  | const => rfl
  | var => rfl
  | add l r ihl ihr => simp [subst, eval, ihl, ihr]
  | sub l r ihl ihr => simp [subst, eval, ihl, ihr]
  | mul l r ihl ihr => simp [subst, eval, ihl, ihr]

end AExp

namespace BExp

/-- Substitute a symbolic store into a boolean expr. -/
def subst (σ : Nat → AExp) : BExp → BExp
  | .truth v => .truth v
  | .eq l r => .eq (AExp.subst σ l) (AExp.subst σ r)
  | .le l r => .le (AExp.subst σ l) (AExp.subst σ r)
  | .not b => .not (subst σ b)
  | .and l r => .and (subst σ l) (subst σ r)

theorem eval_subst (σ : Nat → AExp) (b : BExp)
    (s : State) :
    (subst σ b).eval s = b.eval (fun x => (σ x).eval s) := by
  induction b with
  | truth => rfl
  | eq l r => simp [subst, eval, AExp.eval_subst]
  | le l r => simp [subst, eval, AExp.eval_subst]
  | not b ih => simp [subst, eval, ih]
  | and l r ihl ihr => simp [subst, eval, ihl, ihr]

end BExp

/-- Counted big-step executions with while-body entries. -/
inductive BigStepCost : Cmd → State → State → Nat → Prop
  | skip (s : State) : BigStepCost .skip s s 0
  | assign (s : State) (x : Nat) (a : AExp) :
      BigStepCost (.assign x a) s
        (Function.update s x (a.eval s)) 0
  | seq {c1 c2 : Cmd} {s m f : State} {n1 n2 : Nat}
      (h1 : BigStepCost c1 s m n1)
      (h2 : BigStepCost c2 m f n2) :
      BigStepCost (.seq c1 c2) s f (n1 + n2)
  | iteTrue {g : BExp} {c1 c2 : Cmd} {s f : State}
      {n : Nat} (hg : g.eval s = true)
      (h : BigStepCost c1 s f n) :
      BigStepCost (.ite g c1 c2) s f n
  | iteFalse {g : BExp} {c1 c2 : Cmd} {s f : State}
      {n : Nat} (hg : g.eval s = false)
      (h : BigStepCost c2 s f n) :
      BigStepCost (.ite g c1 c2) s f n
  | whileFalse {g : BExp} {b : Cmd} {s : State}
      (hg : g.eval s = false) :
      BigStepCost (.while g b) s s 0
  | whileTrue {g : BExp} {b : Cmd} {s m f : State}
      {n1 n2 : Nat} (hg : g.eval s = true)
      (hb : BigStepCost b s m n1)
      (hr : BigStepCost (.while g b) m f n2) :
      BigStepCost (.while g b) s f (1 + n1 + n2)

theorem bigStepCost_erase (c : Cmd) (s f : State) :
    (∃ n, BigStepCost c s f n) ↔ BigStep c s f := by
  constructor
  · rintro ⟨n, h⟩
    induction h with
    | skip => exact .skip _
    | assign => exact .assign _ _ _
    | seq h1 h2 ih1 ih2 => exact .seq ih1 ih2
    | iteTrue hg h ih => exact .iteTrue hg ih
    | iteFalse hg h ih => exact .iteFalse hg ih
    | whileFalse hg => exact .whileFalse hg
    | whileTrue hg hb hr ihb ihr =>
        exact .whileTrue hg ihb ihr
  · intro h
    induction h with
    | skip => exact ⟨0, .skip _⟩
    | assign => exact ⟨0, .assign _ _ _⟩
    | seq h1 h2 ih1 ih2 =>
        obtain ⟨n1, h1⟩ := ih1
        obtain ⟨n2, h2⟩ := ih2
        exact ⟨n1 + n2, .seq h1 h2⟩
    | iteTrue hg h ih =>
        obtain ⟨n, h⟩ := ih
        exact ⟨n, .iteTrue hg h⟩
    | iteFalse hg h ih =>
        obtain ⟨n, h⟩ := ih
        exact ⟨n, .iteFalse hg h⟩
    | whileFalse hg => exact ⟨0, .whileFalse hg⟩
    | whileTrue hg hb hr ihb ihr =>
        obtain ⟨n1, hb⟩ := ihb
        obtain ⟨n2, hr⟩ := ihr
        exact ⟨1 + n1 + n2, .whileTrue hg hb hr⟩

/-- Two counted executions of a command from the same state end in the same state with the same
number of loop body entries. -/
private theorem bigStepCost_unique {c : Cmd} {s f f' : State} {n n' : Nat}
    (h : BigStepCost c s f n) (h' : BigStepCost c s f' n') : f = f' ∧ n = n' := by
  induction h generalizing f' n' with
  | skip => cases h'; exact ⟨rfl, rfl⟩
  | assign => cases h'; exact ⟨rfl, rfl⟩
  | seq _ _ ih1 ih2 =>
      cases h' with
      | seq h1 h2 =>
          obtain ⟨rfl, rfl⟩ := ih1 h1
          obtain ⟨rfl, rfl⟩ := ih2 h2
          exact ⟨rfl, rfl⟩
  | iteTrue hg _ ih => cases h' with
    | iteTrue _ h => exact ih h
    | iteFalse hg' => simp_all
  | iteFalse hg _ ih => cases h' with
    | iteTrue hg' => simp_all
    | iteFalse _ h => exact ih h
  | whileFalse hg => cases h' <;> simp_all
  | whileTrue hg _ _ ihb ihr =>
      cases h' with
      | whileFalse hg' => simp_all
      | whileTrue _ h1 h2 =>
          obtain ⟨rfl, rfl⟩ := ihb h1
          obtain ⟨rfl, rfl⟩ := ihr h2
          exact ⟨rfl, rfl⟩

namespace Symbolic

/-- Symbolic store mapping vars to terms over init state. -/
abbrev Store := Nat → AExp

namespace Store

/-- Initial store mapping each var to itself. -/
def init : Store := fun x => .var x

/-- Evaluate a store at an initial state to get a state. -/
def eval (σ : Store) (s : State) : State :=
  fun x => (σ x).eval s

theorem eval_init (s : State) : eval init s = s := rfl

theorem eval_update (σ : Store) (x : Nat) (e : AExp)
    (s : State) :
    eval (Function.update σ x e) s =
      Function.update (eval σ s) x (e.eval s) := by
  funext y
  by_cases hy : y = x
  · subst hy
    simp [eval, Function.update]
  · simp [eval, Function.update, hy]

end Store

/-- Embed a constant table as a symbolic store. -/
def tableStore (t : ConstTable) : Store :=
  fun x => match t x with
    | some n => .const n
    | none => .var x

theorem afold_eq_subst (t : ConstTable) (a : AExp) :
    afold t a =
      afold emptyTable (AExp.subst (tableStore t) a) := by
  induction a with
  | const => rfl
  | var x =>
      simp only [AExp.subst, tableStore]
      cases ht : t x
      · simp [ht, afold, emptyTable]
      · simp [ht, afold]
  | add l r ihl ihr =>
      simp [AExp.subst, afold, ihl, ihr]
  | sub l r ihl ihr =>
      simp [AExp.subst, afold, ihl, ihr]
  | mul l r ihl ihr =>
      simp [AExp.subst, afold, ihl, ihr]

theorem bfold_eq_subst (t : ConstTable) (b : BExp) :
    bfold t b =
      bfold emptyTable (BExp.subst (tableStore t) b) := by
  induction b with
  | truth => rfl
  | eq l r =>
      have h1 := afold_eq_subst t l
      have h2 := afold_eq_subst t r
      simp [BExp.subst, bfold, h1, h2]
  | le l r =>
      have h1 := afold_eq_subst t l
      have h2 := afold_eq_subst t r
      simp [BExp.subst, bfold, h1, h2]
  | not b ih =>
      simp [BExp.subst, bfold, ih]
  | and l r ihl ihr =>
      simp [BExp.subst, bfold, ihl, ihr]

theorem constApprox_iff (t : ConstTable) (s : State) :
    ConstApprox t s ↔
      Store.eval (tableStore t) s = s := by
  constructor
  · intro h
    funext x
    simp only [Store.eval, tableStore]
    cases ht : t x
    · simp
    · have hs := h x _ ht
      simp [hs]
  · intro h x n ht
    have hx := congrFun h x
    simp [Store.eval, tableStore, ht] at hx
    exact hx.symm

/-- Symbolic path with guard, store and cost. -/
structure Path where
  guard : BExp
  store : Store
  cost : Nat

namespace Path

/-- Initial path with true guard and zero cost. -/
def init : Path :=
  { guard := .truth true, store := Store.init, cost := 0 }

/-- Symbolic assignment updating the store with folding. -/
def assign (x : Nat) (a : AExp) (p : Path) : Path :=
  { p with store := (Function.update p.store x
      (afold emptyTable (AExp.subst p.store a))) }

/-- Assume a condition, pruning only on literal false. -/
def assume (b : BExp) (p : Path) : Option Path :=
  let b' := bfold emptyTable (BExp.subst p.store b)
  if b' = .truth false then none
  else some { p with guard := .and p.guard b' }

/-- Increment the path cost by one. -/
def tick (p : Path) : Path :=
  { p with cost := p.cost + 1 }

/-- Assuming `b` on `p` either gives no path, and then `b` is false in the state of `p` at every
initial state, or gives a path with the store and cost of `p` whose guard holds at an initial state
exactly when the guard of `p` holds there and `b` holds in the state of `p`. -/
private theorem assume_cases (b : BExp) (p : Path) :
    (Path.assume b p = none ∧ ∀ s, b.eval (Store.eval p.store s) = false) ∨
      ∃ q, Path.assume b p = some q ∧ q.store = p.store ∧ q.cost = p.cost ∧
        ∀ s, q.guard.eval s = (p.guard.eval s && b.eval (Store.eval p.store s)) := by
  have he : ∀ s, (bfold emptyTable (BExp.subst p.store b)).eval s =
      b.eval (Store.eval p.store s) := fun s =>
    (bfold_eval emptyTable _ s (emptyTable_approx s)).trans (BExp.eval_subst _ _ _)
  by_cases hb : bfold emptyTable (BExp.subst p.store b) = .truth false
  · exact .inl ⟨by simp [Path.assume, hb], fun s => by rw [← he, hb]; rfl⟩
  · exact .inr ⟨{ p with guard := .and p.guard (bfold emptyTable (BExp.subst p.store b)) },
      by simp only [Path.assume, hb, ite_false], rfl, rfl, fun s => congrArg _ (he s)⟩

theorem assume_eq_none {b : BExp} {p : Path}
    (h : Path.assume b p = none) (s : State) :
    BExp.eval b (Store.eval p.store s) = false := by
  obtain ⟨-, h'⟩ | ⟨q, hq, -⟩ := assume_cases b p
  · exact h' s
  · cases h.symm.trans hq

end Path

/-- Execution leaf, terminal or budget-exhausted cutoff. -/
inductive Leaf where
  | done (path : Path)
  | cut (path : Path)

namespace Leaf

/-- Bind a continuation over terminal leaves only. -/
def bind (h : Path → List Leaf) : Leaf → List Leaf
  | .done q => h q
  | .cut q => [.cut q]

/-- Project terminal leaves to paths. -/
def done? : Leaf → Option Path
  | .done p => some p
  | .cut _ => none

/-- Project cutoff leaves to paths. -/
def cut? : Leaf → Option Path
  | .cut p => some p
  | .done _ => none

end Leaf

/-- Bounded loop unrolling with fuel as termination cert. -/
def loop (k : Nat) (g : BExp) (body : Path → List Leaf) :
    Nat → Path → List Leaf
  | 0, p =>
      (match Path.assume (.not g) p with
        | none => []
        | some q => [Leaf.done q]) ++
      (match Path.assume g p with
        | none => []
        | some q => [Leaf.cut q])
  | Nat.succ f, p =>
      (match Path.assume (.not g) p with
        | none => []
        | some q => [Leaf.done q]) ++
      (match Path.assume g p with
        | none => []
        | some q =>
            if p.cost < k then
              (body (Path.tick q)).flatMap
                (Leaf.bind (fun r => loop k g body f r))
            else [Leaf.cut q])

/-- Symbolically execute a command with bound k. -/
def run (k : Nat) : Cmd → Path → List Leaf
  | .skip, p => [Leaf.done p]
  | .assign x a, p => [Leaf.done (Path.assign x a p)]
  | .seq c1 c2, p =>
      (run k c1 p).flatMap
        (Leaf.bind (fun q => run k c2 q))
  | .ite g c1 c2, p =>
      (match Path.assume g p with
        | none => []
        | some q => run k c1 q) ++
      (match Path.assume (.not g) p with
        | none => []
        | some q => run k c2 q)
  | Cmd.«while» g b, p =>
      loop k g (fun q => run k b q) (k - p.cost) p

/-- All leaves from the initial path. -/
def leaves (k : Nat) (c : Cmd) : List Leaf :=
  run k c Path.init

/-- Terminal paths in order. -/
def paths (k : Nat) (c : Cmd) : List Path :=
  (leaves k c).filterMap Leaf.done?

/-- Cutoff paths in order. -/
def cutoffs (k : Nat) (c : Cmd) : List Path :=
  (leaves k c).filterMap Leaf.cut?

private theorem assign_store (x : Nat) (a : AExp) (p : Path) (s : State) :
    Store.eval (Path.assign x a p).store s =
      Function.update (Store.eval p.store s) x (a.eval (Store.eval p.store s)) := by
  rw [Path.assign, Store.eval_update, afold_eval _ _ _ (emptyTable_approx s), AExp.eval_subst]
  rfl

private theorem assume_some {b : BExp} {p q : Path} (h : Path.assume b p = some q) :
    q.store = p.store ∧ q.cost = p.cost ∧
      ∀ s, q.guard.eval s = (p.guard.eval s && b.eval (Store.eval p.store s)) := by
  obtain ⟨h', -⟩ | ⟨q', h', hq⟩ := Path.assume_cases b p <;> cases h.symm.trans h'
  exact hq

/-- What a run of `c` from the path `p` under the bound `k` guarantees for a leaf. The state of a
path at an initial state `s` is its store evaluated at `s`. A terminal leaf `q` satisfies
`p.cost ≤ q.cost ≤ k`, and at every `s` where its guard holds, the guard of `p` holds and `c` runs
from the state of `p` to the state of `q` with `q.cost - p.cost` loop body entries. A cutoff leaf
`q` has cost `k`, and at every `s` where its guard holds, the guard of `p` holds and
`k < p.cost + n` for every execution of `c` from the state of `p`, where `n` is its number of loop
body entries. -/
private def LeafSpec (k : Nat) (c : Cmd) (p : Path) : Leaf → Prop
  | .done q => p.cost ≤ q.cost ∧ q.cost ≤ k ∧ ∀ s, q.guard.eval s = true → p.guard.eval s = true ∧
      BigStepCost c (Store.eval p.store s) (Store.eval q.store s) (q.cost - p.cost)
  | .cut q => q.cost = k ∧ ∀ s, q.guard.eval s = true → p.guard.eval s = true ∧
      ∀ f n, BigStepCost c (Store.eval p.store s) f n → k < p.cost + n

/-- Changing the command and the starting path: suppose `p.cost = p'.cost + d`, and at every initial
state where the guard of `p` holds, the guard of `p'` holds and the executions of `c'` from the
state of `p'` are those of `c` from the state of `p` with `d` more loop body entries. Then a leaf
with the guarantees for `c` from `p` has those for `c'` from `p'`. -/
private theorem LeafSpec.transfer {k d : Nat} {c c' : Cmd} {p p' : Path} {l : Leaf}
    (h : LeafSpec k c p l) (hc : p.cost = p'.cost + d)
    (hs : ∀ s, p.guard.eval s = true → p'.guard.eval s = true ∧
      ∀ f n, BigStepCost c' (Store.eval p'.store s) f n ↔
        ∃ m, n = m + d ∧ BigStepCost c (Store.eval p.store s) f m) :
    LeafSpec k c' p' l := by
  cases l with
  | done q =>
      refine ⟨by have := h.1; omega, h.2.1, fun s hq => ?_⟩
      obtain ⟨hp, hb⟩ := h.2.2 s hq
      exact ⟨(hs s hp).1, ((hs s hp).2 _ _).2 ⟨_, by have := h.1; omega, hb⟩⟩
  | cut q =>
      refine ⟨h.1, fun s hq => ?_⟩
      obtain ⟨hp, hb⟩ := h.2 s hq
      refine ⟨(hs s hp).1, fun f n hn => ?_⟩
      obtain ⟨m, rfl, hm⟩ := ((hs s hp).2 _ _).1 hn
      have := hb f m hm
      omega

/-- Sequencing: if the leaf `m` has the guarantees for `c₁` from `p` and, when `m` is terminal with
path `r`, every leaf in `h r` has those for `c₂` from `r`, then every leaf in `m.bind h` has the
guarantees for `.seq c₁ c₂` from `p`. -/
private theorem LeafSpec.bind {k : Nat} {c₁ c₂ : Cmd} {p : Path} {m l : Leaf} {h : Path → List Leaf}
    (hm : LeafSpec k c₁ p m) (hh : ∀ r, m = .done r → ∀ l ∈ h r, LeafSpec k c₂ r l)
    (hl : l ∈ m.bind h) : LeafSpec k (.seq c₁ c₂) p l := by
  cases m with
  | cut q =>
      obtain rfl := List.mem_singleton.1 hl
      refine ⟨hm.1, fun s hq => ⟨(hm.2 s hq).1, fun f n hn => ?_⟩⟩
      cases hn with
      | seq h1 h2 => have := (hm.2 s hq).2 _ _ h1; omega
  | done r =>
      have hl := hh r rfl l hl
      have hr := hm.1
      cases l with
      | done q =>
          refine ⟨hr.trans hl.1, hl.2.1, fun s hq => ?_⟩
          obtain ⟨hrs, h2⟩ := hl.2.2 s hq
          obtain ⟨hps, h1⟩ := hm.2.2 s hrs
          refine ⟨hps, ?_⟩
          rw [show q.cost - p.cost = r.cost - p.cost + (q.cost - r.cost) by have := hl.1; omega]
          exact .seq h1 h2
      | cut q =>
          refine ⟨hl.1, fun s hq => ?_⟩
          obtain ⟨hrs, h2⟩ := hl.2 s hq
          obtain ⟨hps, h1⟩ := hm.2.2 s hrs
          refine ⟨hps, fun f n hn => ?_⟩
          cases hn with
          | seq h1' h2' =>
              obtain ⟨rfl, rfl⟩ := bigStepCost_unique h1 h1'
              have := h2 _ _ h2'
              omega

/-- A leaf lies in the list that is empty for `none` and `h q` for `some q` exactly when the option
is `some q` for a path `q` with the leaf in `h q`. -/
private theorem mem_assume {o : Option Path} {h : Path → List Leaf} {l : Leaf} :
    l ∈ (match o with
      | none => []
      | some q => h q) ↔ ∃ q, o = some q ∧ l ∈ h q := by
  cases o <;> simp

/-- If every leaf of `body p` has the guarantees for `b` from `p` whenever `p.cost ≤ k`, then every
leaf of the unrolling of `.while g b` from a path `p` with `p.cost ≤ k` and `k ≤ p.cost + fuel` has
the guarantees for `.while g b` from `p`. -/
private theorem loop_spec {k : Nat} {g : BExp} {b : Cmd} {body : Path → List Leaf}
    (hb : ∀ p, p.cost ≤ k → ∀ l ∈ body p, LeafSpec k b p l) (fuel : Nat) (p : Path)
    (hle : p.cost ≤ k) (hf : k ≤ p.cost + fuel) :
    ∀ l ∈ loop k g body fuel p, LeafSpec k (.while g b) p l := by
  have hexit : ∀ p l, p.cost ≤ k → (∃ q, Path.assume (.not g) p = some q ∧ l ∈ [Leaf.done q]) →
      LeafSpec k (.while g b) p l := by
    rintro p l hle ⟨q, hq, hl⟩
    obtain rfl := List.mem_singleton.1 hl
    obtain ⟨hs, hc, hg⟩ := assume_some hq
    refine ⟨hc.ge, hc ▸ hle, fun s h => ?_⟩
    simp only [hg, BExp.eval, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [hs, hc, Nat.sub_self]
    exact ⟨h.1, .whileFalse h.2⟩
  have hcut : ∀ p q l, p.cost = k → Path.assume g p = some q → l ∈ [Leaf.cut q] →
      LeafSpec k (.while g b) p l := by
    intro p q l hk hq hl
    obtain rfl := List.mem_singleton.1 hl
    obtain ⟨-, hc, hg⟩ := assume_some hq
    refine ⟨hc.trans hk, fun s h => ?_⟩
    rw [hg, Bool.and_eq_true] at h
    refine ⟨h.1, fun f n hn => ?_⟩
    cases hn with
    | whileFalse h' => simp [h'] at h
    | whileTrue => omega
  induction fuel generalizing p with
  | zero =>
      intro l hl
      simp only [loop, List.mem_append, mem_assume] at hl
      exact hl.elim (hexit p l hle) fun ⟨q, hq, hl⟩ => hcut p q l (by omega) hq hl
  | succ fuel ih =>
      intro l hl
      simp only [loop, List.mem_append, mem_assume] at hl
      refine hl.elim (hexit p l hle) fun ⟨q, hq, hl⟩ => ?_
      split_ifs at hl with hk
      · obtain ⟨hs, hc, hg⟩ := assume_some hq
        obtain ⟨m, hm, hl⟩ := List.mem_flatMap.1 hl
        have hqk : (Path.tick q).cost ≤ k := by simp only [Path.tick]; omega
        have hspec := hb _ hqk m hm
        refine (hspec.bind (fun r hr l hl => ih r ?_ ?_ l hl) hl).transfer (d := 1)
          (by simp only [Path.tick, hc]) fun s h => ?_
        · subst hr; exact hspec.2.1
        · subst hr; have := hspec.1; simp only [Path.tick] at this; omega
        · have e (a b : Nat) : 1 + a + b = a + b + 1 := by omega
          simp only [Path.tick, hg, Bool.and_eq_true] at h
          refine ⟨h.1, fun f n => ⟨fun hn => ?_, ?_⟩⟩
          · cases hn with
            | whileFalse h' => simp [h'] at h
            | whileTrue _ h1 h2 =>
                exact e _ _ ▸ ⟨_, rfl, .seq (by simpa only [Path.tick, hs] using h1) h2⟩
          · rintro ⟨_, rfl, hn⟩
            cases hn with
            | seq h1 h2 =>
                exact e _ _ ▸ .whileTrue h.2 (by simpa only [Path.tick, hs] using h1) h2
      · exact hcut p q l (by omega) hq hl

/-- Every leaf of a run of `c` from a path `p` with `p.cost ≤ k` has the guarantees for `c` from
`p`. -/
private theorem run_spec {k : Nat} (c : Cmd) (p : Path) (hle : p.cost ≤ k) :
    ∀ l ∈ run k c p, LeafSpec k c p l := by
  induction c generalizing p with
  | skip =>
      intro l hl
      obtain rfl := List.mem_singleton.1 hl
      exact ⟨le_rfl, hle, fun s h => ⟨h, by simpa using .skip _⟩⟩
  | assign x a =>
      intro l hl
      obtain rfl := List.mem_singleton.1 hl
      refine ⟨le_rfl, hle, fun s h => ⟨h, ?_⟩⟩
      rw [assign_store, show (Path.assign x a p).cost = p.cost from rfl, Nat.sub_self]
      exact .assign _ _ _
  | seq c1 c2 ih1 ih2 =>
      intro l hl
      obtain ⟨m, hm, hl⟩ := List.mem_flatMap.1 hl
      have h := ih1 p hle m hm
      exact h.bind (fun r hr l hl => ih2 r (by subst hr; exact h.2.1) l hl) hl
  | ite g c1 c2 ih1 ih2 =>
      intro l hl
      simp only [run, List.mem_append, mem_assume] at hl
      obtain ⟨q, hq, hl⟩ | ⟨q, hq, hl⟩ := hl <;> obtain ⟨hs, hc, hg⟩ := assume_some hq
      · refine (ih1 q (hc ▸ hle) l hl).transfer (d := 0) hc fun s h => ?_
        rw [hg, Bool.and_eq_true] at h
        refine ⟨h.1, fun f n => ⟨fun hn => ?_, ?_⟩⟩
        · cases hn with
          | iteTrue _ hn => exact ⟨n, rfl, hs ▸ hn⟩
          | iteFalse h' => simp [h'] at h
        · rintro ⟨_, rfl, hn⟩
          exact .iteTrue h.2 (hs ▸ hn)
      · refine (ih2 q (hc ▸ hle) l hl).transfer (d := 0) hc fun s h => ?_
        simp only [hg, BExp.eval, Bool.and_eq_true, Bool.not_eq_true'] at h
        refine ⟨h.1, fun f n => ⟨fun hn => ?_, ?_⟩⟩
        · cases hn with
          | iteTrue h' => simp [h'] at h
          | iteFalse _ hn => exact ⟨n, rfl, hs ▸ hn⟩
        · rintro ⟨_, rfl, hn⟩
          exact .iteFalse h.2 (hs ▸ hn)
  | «while» g b ih => exact loop_spec ih _ p hle (by omega)

/-- The list `L` covers the initial state `s`: some leaf in `L`, terminal or cutoff, has a guard
that holds at `s`. -/
private def Covers (s : State) (L : List Leaf) : Prop :=
  ∃ l ∈ L, (match l with
    | .done q => q.guard
    | .cut q => q.guard).eval s = true

/-- If the guard of `p` holds at `s`, then assuming `g` or assuming `.not g` on `p` gives a path
whose guard holds at `s`. -/
private theorem assume_or_assume_not (g : BExp) {p : Path} {s : State}
    (hp : p.guard.eval s = true) :
    (∃ q, Path.assume g p = some q ∧ q.guard.eval s = true) ∨
      ∃ q, Path.assume (.not g) p = some q ∧ q.guard.eval s = true := by
  cases he : g.eval (Store.eval p.store s) with
  | true =>
      obtain ⟨-, h⟩ | ⟨q, hq, -, -, hg⟩ := Path.assume_cases g p
      · simp [h s] at he
      · exact .inl ⟨q, hq, by simp [hg, hp, he]⟩
  | false =>
      obtain ⟨-, h⟩ | ⟨q, hq, -, -, hg⟩ := Path.assume_cases (.not g) p
      · simpa [BExp.eval, he] using h s
      · exact .inr ⟨q, hq, by simp [hg, hp, BExp.eval, he]⟩

/-- If `L` covers `s`, and `h q` covers `s` for every path `q` whose guard holds at `s`, then the
list that replaces each terminal leaf in `L`, with path `q`, by the leaves in `h q` covers `s`. -/
private theorem Covers.flatMap {s : State} {L : List Leaf} {h : Path → List Leaf} (hL : Covers s L)
    (hh : ∀ q, q.guard.eval s = true → Covers s (h q)) : Covers s (L.flatMap (Leaf.bind h)) := by
  obtain ⟨q | q, hl, hq⟩ := hL
  · obtain ⟨l, hl', hq⟩ := hh q hq
    exact ⟨l, List.mem_flatMap.2 ⟨_, hl, hl'⟩, hq⟩
  · exact ⟨_, List.mem_flatMap.2 ⟨_, hl, List.mem_singleton_self _⟩, hq⟩

/-- If `body p` covers `s` for every path `p` whose guard holds at `s`, then the unrolling with any
fuel from a path whose guard holds at `s` covers `s`. -/
private theorem loop_covers {k : Nat} {g : BExp} {body : Path → List Leaf} {s : State}
    (hb : ∀ p, p.guard.eval s = true → Covers s (body p)) (fuel : Nat) (p : Path)
    (hp : p.guard.eval s = true) : Covers s (loop k g body fuel p) := by
  induction fuel generalizing p with
  | zero =>
      obtain ⟨q, hq, h⟩ | ⟨q, hq, h⟩ := assume_or_assume_not g hp
      · exact ⟨.cut q, by simp [loop, hq], h⟩
      · exact ⟨.done q, by simp [loop, hq], h⟩
  | succ fuel ih =>
      obtain ⟨q, hq, h⟩ | ⟨q, hq, h⟩ := assume_or_assume_not g hp
      · by_cases hk : p.cost < k
        · obtain ⟨l, hl, h⟩ := (hb (Path.tick q) h).flatMap ih
          exact ⟨l, by simp only [loop, hq, hk, ite_true]; exact List.mem_append_right _ hl, h⟩
        · exact ⟨.cut q, by simp [loop, hq, hk], h⟩
      · exact ⟨.done q, by simp [loop, hq], h⟩

/-- A run from a path whose guard holds at `s` has a leaf whose guard holds at `s`. -/
private theorem run_covers {k : Nat} {s : State} (c : Cmd) (p : Path)
    (hp : p.guard.eval s = true) : Covers s (run k c p) := by
  induction c generalizing p with
  | skip => exact ⟨_, List.mem_singleton_self _, hp⟩
  | assign x a => exact ⟨_, List.mem_singleton_self _, hp⟩
  | seq c1 c2 ih1 ih2 => exact (ih1 p hp).flatMap ih2
  | ite g c1 c2 ih1 ih2 =>
      obtain ⟨q, hq, h⟩ | ⟨q, hq, h⟩ := assume_or_assume_not g hp
      · obtain ⟨l, hl, h⟩ := ih1 q h
        exact ⟨l, by simp [run, hq, hl], h⟩
      · obtain ⟨l, hl, h⟩ := ih2 q h
        exact ⟨l, by simp [run, hq, hl], h⟩
  | «while» g b ih => exact loop_covers ih _ p hp

theorem paths_sound (k : Nat) (c : Cmd) (q : Path)
    (s : State) (hm : q ∈ paths k c)
    (hg : q.guard.eval s = true) :
    BigStepCost c s (Store.eval q.store s) q.cost ∧
      q.cost ≤ k := by
  obtain ⟨l, hl, h⟩ := List.mem_filterMap.1 hm
  cases l <;> cases h
  have h := run_spec c Path.init (Nat.zero_le k) _ hl
  exact ⟨(h.2.2 s hg).2, h.2.1⟩

theorem paths_complete (k : Nat) (c : Cmd) (s f : State)
    (n : Nat) (h : BigStepCost c s f n) (hle : n ≤ k) :
    ∃ q ∈ paths k c, q.guard.eval s = true ∧
      Store.eval q.store s = f ∧ q.cost = n := by
  obtain ⟨q | q, hl, hq⟩ := run_covers (k := k) (s := s) c Path.init rfl
  · have hm : q ∈ paths k c := List.mem_filterMap.2 ⟨_, hl, rfl⟩
    exact ⟨q, hm, hq, bigStepCost_unique (paths_sound k c q s hm hq).1 h⟩
  · have := ((run_spec c Path.init (Nat.zero_le k) _ hl).2 s hq).2 f n h
    simp only [Path.init] at this
    omega

theorem leaves_cover (k : Nat) (c : Cmd) (s : State) :
    ∃ l ∈ leaves k c,
      (match l with
        | .done p => p.guard
        | .cut p => p.guard).eval s = true :=
  run_covers c Path.init rfl

theorem cutoffs_cost (k : Nat) (c : Cmd) (q : Path)
    (hm : q ∈ cutoffs k c) : q.cost = k := by
  obtain ⟨l, hl, h⟩ := List.mem_filterMap.1 hm
  cases l <;> cases h
  exact (run_spec c Path.init (Nat.zero_le k) _ hl).1

theorem exhausted_of_no_path (k : Nat) (c : Cmd)
    (s : State)
    (hno : ∀ q ∈ paths k c, q.guard.eval s ≠ true) :
    (∃ q ∈ cutoffs k c, q.guard.eval s = true) ∧
      (∀ f n, BigStepCost c s f n → k < n) := by
  obtain ⟨l, hmem, hcov⟩ := leaves_cover k c s
  refine ⟨?_, ?_⟩
  · cases l with
    | done p =>
        have hmem_paths : p ∈ paths k c :=
          List.mem_filterMap.mpr ⟨.done p, hmem, rfl⟩
        exact absurd hcov (hno p hmem_paths)
    | cut p =>
        have hmem_cut : p ∈ cutoffs k c :=
          List.mem_filterMap.mpr ⟨.cut p, hmem, rfl⟩
        exact ⟨p, hmem_cut, hcov⟩
  · intro f n hbig
    by_cases hle : n ≤ k
    · obtain ⟨q, hmemq, hguard, -, -⟩ :=
        paths_complete _ _ _ _ _ hbig hle
      exact absurd hguard (hno q hmemq)
    · omega

end Symbolic

end Cslib.IMP
