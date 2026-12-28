/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderProfile

/-!
# Tables of the numbers of weak ascent sequences

The function `counts` computes the numbers of weak ascent sequences that avoid a set of patterns of
length three. Its recursions are given by recursors and evaluate every state once, so that the
kernel can compute the numbers for a few hundred sets.
-/

namespace MetaMathlibExt.WeakAscentProfile

open List
open AscentProfile (Flags Sym anyUsed killAbove killBelow sweep)

@[expose] public noncomputable section

-- The function `k` at the evaluated argument.
def evalBool {α : Type} : Bool → (Bool → α) → α
  | true, k => k true
  | false, k => k false

def evalFlags {α : Type} (F : Flags) (k : Flags → α) : α :=
  evalBool F.p000 fun p000 => evalBool F.p001 fun p001 => evalBool F.p010 fun p010 =>
  evalBool F.p011 fun p011 => evalBool F.p012 fun p012 => evalBool F.p021 fun p021 =>
  evalBool F.p100 fun p100 => evalBool F.p101 fun p101 => evalBool F.p102 fun p102 =>
  evalBool F.p110 fun p110 => evalBool F.p120 fun p120 => evalBool F.p201 fun p201 =>
  evalBool F.p210 fun p210 =>
    k ⟨p000, p001, p010, p011, p012, p021, p100, p101, p102, p110, p120, p201, p210⟩

def evalList {α : Type} (l : List Sym) : (List Sym → α) → α :=
  l.rec (motive := fun _ => (List Sym → α) → α) (fun k => k []) fun x _ ih k =>
    x.rec (ih fun l => k (.dead :: l)) fun u a =>
      evalBool u fun u => evalBool a fun a => ih fun l => k (.site u a :: l)

-- The functions `anyUsed`, `++`, `sweep` and `upd`, and the sum over `kids`.
def used (l : List Sym) : Bool :=
  l.rec false fun x _ ih => x.rec true fun u _ => u || ih

def append (l r : List Sym) : List Sym :=
  l.rec r fun x _ ih => x :: ih

def sweeps (kill : Bool → Bool → Bool → Bool) (a : Bool) (l : List Sym) : Bool → List Sym :=
  l.rec (fun _ => []) fun x l ih b => x.rec (.dead :: ih true) fun u _ =>
    bif kill u b (used l) then bif u then .dead :: ih true else ih b else .site u a :: ih (b || u)

def child (F : Flags) (op : Bool) (l : List Sym) (u a : Bool) (r : List Sym)
    (k : Bool → List Sym → ℕ) : ℕ :=
  evalBool (used l) fun bl => evalBool (used r) fun ab =>
  evalBool (op && !killAbove F u bl false ab false) fun top =>
    k top (append (sweeps (killBelow F u ab) false l false)
      (letter (!(F.p000 && u || F.p011 && bl || F.p100 && ab)) true ::
        append (sweeps (killAbove F u bl) true r false)
          (bif a && top then [.site false true] else [])))

def children (F : Flags) (op : Bool) (k : Bool → List Sym → ℕ) (r : List Sym) : List Sym → ℕ :=
  r.rec (fun _ => 0) fun x r ih l => x.rec (ih (append l [.dead])) fun u a =>
    child F op l u a r k + ih (append l [.site u a])

def count (F : Flags) (n : ℕ) : Bool → List Sym → ℕ :=
  n.rec (fun _ _ => 1) fun _ ih op l => evalList l fun l => children F op ih l []

-- The numbers of weak ascent sequences of the lengths `1`, …, `n`.
def counts (F : Flags) (n : ℕ) : List ℕ :=
  evalFlags F fun F => (range n).map fun m => count F m true [.site true true, .site false true]

end

private theorem evalBool_eq {α : Type} (b : Bool) (k : Bool → α) : evalBool b k = k b := by
  cases b <;> rfl

public theorem evalFlags_eq {α : Type} (F : Flags) (k : Flags → α) : evalFlags F k = k F := by
  simp only [evalFlags, evalBool_eq]

private theorem evalList_eq {α : Type} : ∀ (l : List Sym) (k : List Sym → α), evalList l k = k l
  | [], _ => rfl
  | .dead :: l, _ => evalList_eq l _
  | .site u a :: l, k => by
    change evalBool u _ = _
    rw [evalBool_eq, evalBool_eq]
    exact evalList_eq l _

private theorem used_eq : ∀ l : List Sym, used l = anyUsed l
  | [] => rfl
  | .dead :: _ => rfl
  | .site u _ :: l => congrArg (u || ·) (used_eq l)

private theorem append_eq : ∀ l r : List Sym, append l r = l ++ r
  | [], _ => rfl
  | x :: l, r => congrArg (x :: ·) (append_eq l r)

private theorem sweeps_eq (kill : Bool → Bool → Bool → Bool) (a : Bool) (l : List Sym) :
    ∀ b : Bool, sweeps kill a l b = sweep kill a b l := by
  induction l with
  | nil => intro b; rfl
  | cons x l ih =>
    intro b
    cases x with
    | dead => exact congrArg (Sym.dead :: ·) (ih true)
    | site u a' =>
      change (bif kill u b (used l) then bif u then _ :: sweeps kill a l true
        else sweeps kill a l b else _ :: sweeps kill a l (b || u)) = _
      rw [used_eq, ih, ih, ih, sweep]
      cases kill u b (anyUsed l) <;> cases u <;> rfl

private theorem child_eq (F : Flags) (op : Bool) (l : List Sym) (u a : Bool) (r : List Sym)
    (k : Bool → List Sym → ℕ) :
    child F op l u a r k = k (upd F op l u a r).1 (upd F op l u a r).2 := by
  simp only [child, evalBool_eq, used_eq, append_eq, sweeps_eq, Bool.cond_eq_ite]
  rfl

private theorem children_eq (F : Flags) (op : Bool) (k : Bool → List Sym → ℕ) (r : List Sym) :
    ∀ l, children F op k r l = ((kids F op l r).map fun s => k s.1 s.2).sum := by
  induction r with
  | nil => intro l; rfl
  | cons x r ih =>
    intro l
    cases x with
    | dead => exact (ih _).trans (by rw [append_eq, kids_dead])
    | site u a =>
      change child F op l u a r k + children F op k r (append l [.site u a]) = _
      rw [child_eq, ih, append_eq, kids_site, map_cons, sum_cons]

private theorem count_eq (F : Flags) (n : ℕ) : ∀ (op : Bool) (l : List Sym),
    count F n op l = paths F n (op, l) := by
  induction n with
  | zero => intro op l; rfl
  | succ n ih =>
    intro op l
    change evalList l (fun l => children F op (count F n) l []) = _
    rw [evalList_eq, children_eq, paths_succ]
    exact congrArg sum (map_congr_left fun s _ => ih s.1 s.2)

public theorem counts_eq (F : Flags) (n : ℕ) :
    counts F n = (range n).map fun m => paths F m start := by
  simp only [counts, evalFlags_eq, count_eq, start]

end MetaMathlibExt.WeakAscentProfile
