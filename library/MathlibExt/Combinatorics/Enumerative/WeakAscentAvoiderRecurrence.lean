/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.AscentSequenceAvoiderProfileRecurrence
public import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderRun
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# Linear recurrences for the numbers of weak ascent sequences that avoid patterns

For some sets of patterns of length three, only finitely many states occur in which every usable
value is used later on. The Boolean check `checkFin` then certifies that the numbers of avoiding
weak ascent sequences have the values and the recurrence of a listed entry (`sat_of_checkFin`).
-/

namespace MetaMathlibExt.WeakAscentProfile

open List
open AscentProfile (Flags Sym Entry Sat anyUsed comb killBelow killAbove squash sweep)

@[expose] public section

/-! ### Letters that must be used again -/

-- Whether no site of the list becomes unusable; the first two arguments are those of
-- `AscentProfile.sweep`.
def safe (kill : Bool → Bool → Bool → Bool) : Bool → List Sym → Bool
  | _, [] => true
  | _, .dead :: l => safe kill true l
  | b, .site u _ :: l => !kill u b (anyUsed l) && safe kill (b || u) l

-- In the following system every site must be used later on, and a letter that will not be used
-- again is dead. These are the states after the letter `site u a`, which has the symbols `l` below
-- it and `r` above it.
def upd' (F : Flags) (op : Bool) (l : List Sym) (u a : Bool) (r : List Sym) :
    List (Bool × List Sym) :=
  if safe (killBelow F u (anyUsed r)) false l && safe (killAbove F u (anyUsed l)) false r then
    (.dead :: if reusable F u l r then [.site true true] else []).flatMap fun y =>
    ([] :: if a && topUsable F op u l r then [[.site false true]] else []).map fun z =>
      (topUsable F op u l r, l.map (mark false) ++ y :: (r.map (mark true) ++ z))
  else []

def kids' (F : Flags) (op : Bool) (l r : List Sym) : List (Bool × List Sym) :=
  (splits r).flatMap fun s => upd' F op (l ++ s.1) s.2.1.1 s.2.1.2 s.2.2

-- The number of ways to append `n` letters so that every site is used.
def paths' (F : Flags) : ℕ → Bool × List Sym → ℕ :=
  walks (fun s => kids' F s.1 [] s.2) fun s => if s.2.all (· == .dead) then 1 else 0

end

private theorem paths'_zero (F : Flags) (s : Bool × List Sym) :
    paths' F 0 s = if s.2.all (· == .dead) then 1 else 0 := rfl

private theorem paths'_succ (F : Flags) (n : ℕ) (s : Bool × List Sym) :
    paths' F (n + 1) s = ((kids' F s.1 [] s.2).map (paths' F n)).sum := rfl

private theorem kids'_nil (F : Flags) (op : Bool) (l : List Sym) : kids' F op l [] = [] := rfl

private theorem kids'_dead (F : Flags) (op : Bool) (l r : List Sym) :
    kids' F op l (.dead :: r) = kids' F op (l ++ [.dead]) r := by
  simp [kids', splits, flatMap_map]

private theorem kids'_site (F : Flags) (op : Bool) (l : List Sym) (u a : Bool) (r : List Sym) :
    kids' F op l (.site u a :: r) = upd' F op l u a r ++ kids' F op (l ++ [.site u a]) r := by
  simp [kids', splits, flatMap_map]

-- The sum of `h` over the ways to choose the sites of a profile that are used later on.
private def csum : List Sym → (List Sym → ℕ) → ℕ
  | [], h => h []
  | .dead :: l, h => csum l fun t => h (.dead :: t)
  | .site u a :: l, h => csum l (fun t => h (if u then .dead :: t else t)) +
      csum l fun t => h (.site u a :: t)

private theorem csum_congr : ∀ (l : List Sym) {h h' : List Sym → ℕ},
    (∀ t, anyUsed t = anyUsed l → h t = h' t) → csum l h = csum l h'
  | [], _, _, H => H _ rfl
  | .dead :: l, _, _, H => csum_congr l fun t _ => H _ rfl
  | .site u a :: l, _, _, H => by
    refine congrArg₂ (· + ·) (csum_congr l fun t ht => H _ ?_) (csum_congr l fun t ht => H _ ?_)
    · cases u <;> simp [anyUsed, ht]
    · simp [anyUsed, ht]

private theorem csum_add : ∀ (l : List Sym) (h h' : List Sym → ℕ),
    csum l (fun t => h t + h' t) = csum l h + csum l h'
  | [], _, _ => rfl
  | .dead :: l, _, _ => csum_add l _ _
  | .site u a :: l, _, _ => by simp only [csum, csum_add l]; omega

private theorem csum_append : ∀ (l r : List Sym) (h : List Sym → ℕ),
    csum (l ++ r) h = csum l fun s => csum r fun t => h (s ++ t)
  | [], _, _ => rfl
  | .dead :: l, r, h => csum_append l r _
  | .site u a :: l, r, h => by
    simp only [cons_append, csum, csum_append l r]
    cases u <;> rfl

private theorem csum_zero : ∀ l : List Sym, csum l (fun _ => 0) = 0
  | [] => rfl
  | .dead :: l => csum_zero l
  | .site u a :: l => by simp [csum, csum_zero l]

private theorem csum_sweep (kill : Bool → Bool → Bool → Bool) (a : Bool) : ∀ (l : List Sym)
    (b : Bool) (h : List Sym → ℕ), csum (sweep kill a b l) h =
      csum l fun t => if safe kill b t then h (t.map (mark a)) else 0
  | [], _, _ => rfl
  | .dead :: l, b, h => csum_sweep kill a l true _
  | .site u a' :: l, b, h => by
    have h1 (h : List Sym → ℕ) :
        csum l (fun t => if safe kill b (.site u a' :: t) then h t else 0) =
          csum l fun t => if !kill u b (anyUsed l) && safe kill (b || u) t then h t else 0 :=
      csum_congr l fun t ht => by simp only [safe, ht]
    have h2 := h1 fun t => h (.site u a :: t.map (mark a))
    simp only [csum, sweep, map_cons, mark, h2]
    cases kill u b (anyUsed l) <;> cases u <;>
      simp [csum, csum_sweep kill a l, csum_zero, safe, mark]

private theorem csum_upd (F : Flags) (op : Bool) (l : List Sym) (u a : Bool) (r : List Sym)
    (g : Bool × List Sym → ℕ) :
    csum (upd F op l u a r).2 (fun t => g ((upd F op l u a r).1, t)) =
      csum l fun l' => csum r fun r' => ((upd' F op l' u a r').map g).sum := by
  have h1 : csum (upd F op l u a r).2 (fun t => g ((upd F op l u a r).1, t)) =
      csum l fun l' => csum r fun r' => if safe (killBelow F u (anyUsed r)) false l' &&
        safe (killAbove F u (anyUsed l)) false r' then
        (((.dead :: if reusable F u l r then [.site true true] else []).flatMap fun y =>
        ([] :: if a && topUsable F op u l r then [[.site false true]] else []).map fun z =>
          (topUsable F op u l r, l'.map (mark false) ++ y :: (r'.map (mark true) ++ z))).map g).sum
        else 0 := by
    simp only [upd]
    generalize topUsable F op u l r = top
    generalize reusable F u l r = again
    rw [csum_append, csum_sweep]
    refine congrArg (csum l) (funext fun l' => ?_)
    cases safe (killBelow F u (anyUsed r)) false l'
    · simp [csum_zero]
    · cases again <;> cases a && top <;>
        simp only [letter, csum, csum_append, csum_sweep, ← csum_add, Bool.false_eq_true, ite_true,
          ite_false, append_nil, Bool.true_and] <;>
        refine congrArg (csum r) (funext fun r' => ?_) <;>
        cases safe (killAbove F u (anyUsed l)) false r' <;> simp [Nat.add_assoc]
  rw [h1]
  refine csum_congr l fun l' hl => csum_congr r fun r' hr => ?_
  have h1 : topUsable F op u l' r' = topUsable F op u l r := by rw [topUsable, hl, hr, topUsable]
  have h2 : reusable F u l' r' = reusable F u l r := by rw [reusable, hl, hr, reusable]
  rw [upd', hl, hr, h1, h2]
  split_ifs <;> rfl

private theorem csum_kids (F : Flags) (op : Bool) (g : Bool × List Sym → ℕ) :
    ∀ r l : List Sym, csum l (fun l' => csum r fun r' => ((kids' F op l' r').map g).sum) =
      ((kids F op l r).map fun s => csum s.2 fun t => g (s.1, t)).sum
  | [], l => by simp [kids'_nil, csum, csum_zero]
  | .dead :: r, l => by
    have ih := csum_kids F op g r (l ++ [.dead])
    simpa only [kids_dead, csum_append, csum, kids'_dead] using ih
  | .site u a :: r, l => by
    have ih := csum_kids F op g r (l ++ [.site u a])
    simp only [csum_append, csum] at ih
    rw [kids_site, map_cons, sum_cons, ← ih, csum_upd, ← csum_add]
    refine csum_congr l fun l' _ => ?_
    simp only [csum, kids'_site, map_append, sum_append, csum_add]
    cases u <;> simp [kids'_dead] <;> omega

-- Every continuation uses a definite set of the sites of the profile.
private theorem paths_eq_csum (F : Flags) : ∀ (n : ℕ) (op : Bool) (l : List Sym),
    paths F n (op, l) = csum l fun t => paths' F n (op, t)
  | 0, op, l => by
    induction l with
    | nil => rfl
    | cons x l ih =>
      have h (y z : Bool) (t : List Sym) : (Sym.site y z :: t).all (· == .dead) = false := by simp
      cases x with
      | dead => simpa [csum, paths'_zero, paths_zero] using ih
      | site u a =>
        simp only [csum, paths'_zero, paths_zero, h] at ih ⊢
        cases u <;> simpa [csum_zero] using ih
  | n + 1, op, l => by
    have h := csum_kids F op (paths' F n) l []
    simp only [csum] at h
    simp only [paths_succ, paths'_succ, h]
    exact congrArg sum (map_congr_left fun s _ => paths_eq_csum F n s.1 s.2)

/-! ### Merging neighbouring dead symbols -/

private theorem anyUsed_dead (l : List Sym) : anyUsed (.dead :: l) = true := rfl

private theorem safe_dup (kill : Bool → Bool → Bool → Bool) (r : List Sym) : ∀ (l : List Sym)
    (b : Bool), safe kill b (l ++ .dead :: .dead :: r) = safe kill b (l ++ .dead :: r)
  | [], _ => rfl
  | .dead :: l, _ => safe_dup kill r l true
  | .site u a :: l, b => by
    simp only [cons_append, safe, safe_dup kill r l, anyUsed_append]
    rfl

section Dup

variable {F : Flags} {op : Bool} {g : Bool × List Sym → ℕ}
  (hg : ∀ op l r, g (op, l ++ .dead :: .dead :: r) = g (op, l ++ .dead :: r))
include hg

private theorem kids'_dup_left (r : List Sym) : ∀ l₁ l₂ : List Sym,
    ((kids' F op (l₁ ++ .dead :: .dead :: l₂) r).map g).sum =
      ((kids' F op (l₁ ++ .dead :: l₂) r).map g).sum := by
  induction r with
  | nil => intros; rfl
  | cons x r ih =>
    intro l₁ l₂
    have h (y : Sym) := ih l₁ (l₂ ++ [y])
    simp only [← cons_append, ← append_assoc] at h
    cases x with
    | dead => simpa only [kids'_dead, cons_append, append_assoc] using h .dead
    | site u a =>
      simp only [kids'_site, map_append, sum_append, append_assoc, cons_append] at h ⊢
      rw [h]
      congr 1
      simp only [upd', topUsable, reusable, safe_dup, anyUsed_append, anyUsed_dead, Bool.or_true,
        map_append, map_cons, mark, append_assoc, cons_append]
      split_ifs <;> simp [hg]

private theorem kids'_dup_right (r₂ : List Sym) : ∀ r₁ l : List Sym,
    ((kids' F op l (r₁ ++ .dead :: .dead :: r₂)).map g).sum =
      ((kids' F op l (r₁ ++ .dead :: r₂)).map g).sum := by
  intro r₁
  induction r₁ with
  | nil =>
    intro l
    have h := kids'_dup_left (F := F) (op := op) hg r₂ l []
    simpa only [kids'_dead, nil_append, append_assoc, cons_append] using h
  | cons x r ih =>
    intro l
    cases x with
    | dead => simpa only [cons_append, kids'_dead] using ih _
    | site u a =>
      simp only [cons_append, kids'_site, map_append, sum_append, ih]
      congr 1
      simp only [upd', topUsable, reusable, safe_dup, anyUsed_append, anyUsed_dead, Bool.or_true,
        map_append, map_cons, mark, append_assoc, cons_append]
      have h (l' : List Sym) (y : Sym) (r' s : List Sym) (op : Bool) :
          g (op, l' ++ y :: (r' ++ .dead :: .dead :: s)) =
            g (op, l' ++ y :: (r' ++ .dead :: s)) := by
        simpa using hg op (l' ++ y :: r') s
      split_ifs <;> simp [h]

end Dup

private theorem paths'_dup {F : Flags} : ∀ (n : ℕ) (op : Bool) (l r : List Sym),
    paths' F n (op, l ++ .dead :: .dead :: r) = paths' F n (op, l ++ .dead :: r)
  | 0, op, l, r => by simp [paths'_zero]
  | n + 1, op, l, r => kids'_dup_right (paths'_dup n) r l []

private theorem paths'_squash {F : Flags} (n : ℕ) (op : Bool) : ∀ l r : List Sym,
    paths' F n (op, l ++ squash false r) = paths' F n (op, l ++ r) ∧
      paths' F n (op, l ++ .dead :: squash true r) = paths' F n (op, l ++ .dead :: r)
  | _, [] => ⟨rfl, rfl⟩
  | l, .dead :: r => ⟨(paths'_squash n op l r).2,
      (paths'_squash n op l r).2.trans (paths'_dup n op l r).symm⟩
  | l, .site u a :: r => by
    have h1 := (paths'_squash (F := F) n op (l ++ [.site u a]) r).1
    have h2 := (paths'_squash (F := F) n op (l ++ [.dead, .site u a]) r).1
    simp only [append_assoc, cons_append, nil_append] at h1 h2
    exact ⟨h1, h2⟩

/-! ### Finite systems -/

@[expose] public section

def next' (F : Flags) (s : Bool × List Sym) : List (Bool × List Sym) :=
  (kids' F s.1 [] s.2).map fun c => (c.1, squash false c.2)

-- The states of the word `0`, according to which of the values `0` and `1` are used later on.
def starts' : List (Bool × List Sym) :=
  [(true, [.dead]), (true, [.dead, .site false true]), (true, [.site true true]),
    (true, [.site true true, .site false true])]

-- The states reached from those of the list by at most the given number of letters.
def reach (F : Flags) : ℕ → List (Bool × List Sym) → List (Bool × List Sym)
  | 0, L => L
  | k + 1, L => reach F k (L ++ L.flatMap (next' F)).dedup

-- Finitely many states are reached, and the recurrence of some entry holds at the start for each.
def checkFin (T : List Entry) (F : Flags) : Bool :=
  let L := reach F 4 starts'
  starts'.all (· ∈ L) && L.all (fun s => (next' F s).all (· ∈ L)) && T.any fun e =>
    (range 9).reverse.map (fun n => paths F n start) == e.key && L.all fun s =>
      comb (e.p ++ [1]) (fun j => paths' F j s) == comb e.q fun j => paths' F j s

end

private theorem comb_sum {α : Type} (l : List α) : ∀ (p : List ℕ) (g : α → ℕ → ℕ),
    comb p (fun j => (l.map fun t => g t j).sum) = (l.map fun t => comb p (g t)).sum
  | [], _ => by simp [comb]
  | a :: p, g => by simp [comb, comb_sum l p, List.sum_map_add, List.sum_map_mul_left]

-- A recurrence that holds at the start for every coordinate of a linear system holds forever.
public theorem comb_eq_of_system {α : Type} {f : ℕ → α → ℕ} {row : α → List α} {L : List α}
    (hf : ∀ n s, f (n + 1) s = ((row s).map (f n)).sum) (hL : ∀ s ∈ L, ∀ t ∈ row s, t ∈ L)
    {p q : List ℕ} (h : ∀ s ∈ L, comb p (fun j => f j s) = comb q fun j => f j s) (n : ℕ) :
    ∀ s ∈ L, comb p (fun j => f (n + j) s) = comb q fun j => f (n + j) s := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro s hs
    simp only [Nat.add_right_comm n 1, hf, comb_sum _ _ fun t j => f (n + j) t]
    exact congrArg sum (map_congr_left fun t ht => ih t (hL s hs t ht))

public theorem sat_of_checkFin {T : List Entry} {F : Flags} (h : checkFin T F = true) :
    ∃ e ∈ T, Sat e fun n => paths F n start := by
  simp only [checkFin, Bool.and_eq_true, all_eq_true, any_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  generalize reach F 4 starts' = L at h
  obtain ⟨⟨h1, h2⟩, e, he, hkey, h3⟩ := h
  have hnext (n : ℕ) (s : Bool × List Sym) :
      paths' F (n + 1) s = ((next' F s).map (paths' F n)).sum := by
    rw [paths'_succ, next', map_map]
    exact congrArg sum (map_congr_left fun c _ => (paths'_squash n c.1 [] c.2).1.symm)
  have hrec := comb_eq_of_system (f := paths' F) hnext h2 h3
  have hsum (n : ℕ) : paths F n start = (starts'.map (paths' F n)).sum := by
    rw [start, paths_eq_csum]
    simp [csum, starts']; omega
  refine ⟨e, he, hkey, fun n => ?_⟩
  simp only [hsum, comb_sum _ _ fun t j => paths' F (n + j) t]
  exact congrArg sum (map_congr_left fun s hs => hrec n s (h1 s hs))

end MetaMathlibExt.WeakAscentProfile
