/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.AscentSequenceAvoiderProfile
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Recurrences for the numbers of ascent sequences that avoid patterns

An `Entry` consists of nine initial values and a linear recurrence, and determines a sequence
(`Sat.eq`). For a set of forbidden patterns of length three, two Boolean checks certify that the
numbers of avoiding ascent sequences satisfy an entry of a given list:

* `checkFin` applies if finitely many states of the profile system are reached
  (`sat_of_checkFin`);
* `checkFill` applies if `001` or `101` is forbidden and `010`, `011`, `012`, `021` and `120` are
  not (`sat_of_checkFill`).
-/

namespace MetaMathlibExt.AscentProfile

open List

@[expose] public section

/-! ### Linear systems and recurrences -/

-- The sum of the listed coordinates of `v`.
def rowSum (v : List ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: is => v.getD i 0 + rowSum v is

-- The linear system whose rows are the lists `K[i]` of summed coordinates, and its iterates.
def stepV (K : List (List ℕ)) (v : List ℕ) : List ℕ := K.map (rowSum v)

def iterV (K : List (List ℕ)) : ℕ → List ℕ → List ℕ
  | 0, v => v
  | n + 1, v => iterV K n (stepV K v)

-- The combination `∑ⱼ pⱼ vⱼ` of the first iterates of `v`.
def combV (K : List (List ℕ)) : List ℕ → List ℕ → List ℕ
  | [], v => v.map fun _ => 0
  | a :: p, v => zipWith (fun x y => a * x + y) v (combV K p (stepV K v))

-- The combination `∑ⱼ pⱼ f(j)`.
def comb : List ℕ → (ℕ → ℕ) → ℕ
  | [], _ => 0
  | a :: p, f => a * f 0 + comb p fun j => f (j + 1)

-- A recurrence `f(n+r) + ∑ⱼ pⱼ f(n+j) = ∑ⱼ qⱼ f(n+j)`, where `r` is the common length of `p` and
-- `q`, with the values of a solution at `8, 7, …, 0`.
structure Entry where
  (key p q : List ℕ)
deriving DecidableEq

def Sat (e : Entry) (f : ℕ → ℕ) : Prop :=
  (range 9).reverse.map f = e.key ∧
    ∀ n, comb (e.p ++ [1]) (fun j => f (n + j)) = comb e.q fun j => f (n + j)

-- Whether coordinate `i` of the system has the values and the recurrence of some entry.
def checkV (T : List Entry) (K : List (List ℕ)) (v : List ℕ) (i : ℕ) : Bool :=
  T.any fun e => (range 9).reverse.map (fun n => (iterV K n v).getD i 0) == e.key &&
    combV K (e.p ++ [1]) v == combV K e.q v

end

private theorem iterV_succ (K : List (List ℕ)) (n : ℕ) (v : List ℕ) :
    iterV K (n + 1) v = stepV K (iterV K n v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => exact ih (stepV K v)

private theorem getD_stepV (K : List (List ℕ)) (v : List ℕ) (i : ℕ) :
    (stepV K v).getD i 0 = ((K.getD i []).map fun k => v.getD k 0).sum := by
  have h (is : List ℕ) : rowSum v is = (is.map fun k => v.getD k 0).sum := by
    induction is with
    | nil => rfl
    | cons i is ih => rw [rowSum, ih, map_cons, sum_cons]
  rw [← h]
  exact getD_map _ [] (rowSum v)

private theorem comb_sum (p : List ℕ) (is : List ℕ) (g : ℕ → ℕ → ℕ) :
    comb p (fun j => (is.map (g j)).sum) = (is.map fun i => comb p fun j => g j i).sum := by
  induction p generalizing g with
  | nil => simp [comb]
  | cons a p ih =>
    simp only [comb, ih fun j => g (j + 1), List.sum_map_add, List.sum_map_mul_left]

private theorem getD_combV {K : List (List ℕ)} (p : List ℕ) :
    ∀ {v : List ℕ}, v.length = K.length → (combV K p v).length = K.length ∧
      ∀ i, (combV K p v).getD i 0 = comb p fun j => (iterV K j v).getD i 0 := by
  induction p with
  | nil => exact fun {v} hv => ⟨by simp [combV, hv], fun i => getD_map v 0 fun _ => 0⟩
  | cons a p ih =>
    intro v hv
    obtain ⟨h1, h2⟩ := ih (v := stepV K v) (by simp [stepV])
    refine ⟨by simp [combV, hv, h1], fun i => ?_⟩
    have h : (combV K (a :: p) v).getD i 0 =
        a * v.getD i 0 + (combV K p (stepV K v)).getD i 0 := by
      rcases Nat.lt_or_ge i K.length with hi | hi <;> simp [combV, hi, hv, h1]
    rw [h, h2]
    rfl

private theorem comb_iterV {K : List (List ℕ)} {v p q : List ℕ} (hv : v.length = K.length)
    (h : combV K p v = combV K q v) (n i : ℕ) :
    comb p (fun j => (iterV K (n + j) v).getD i 0) =
      comb q fun j => (iterV K (n + j) v).getD i 0 := by
  induction n generalizing i with
  | zero => simp only [Nat.zero_add]; rw [← (getD_combV p hv).2, ← (getD_combV q hv).2, h]
  | succ n ih =>
    have hs (j : ℕ) : (iterV K (n + 1 + j) v).getD i 0 =
        ((K.getD i []).map fun k => (iterV K (n + j) v).getD k 0).sum := by
      rw [show n + 1 + j = n + j + 1 by omega, iterV_succ, getD_stepV]
    simp only [hs]
    rw [comb_sum p _ fun j k => (iterV K (n + j) v).getD k 0,
      comb_sum q _ fun j k => (iterV K (n + j) v).getD k 0]
    exact congrArg List.sum (map_congr_left fun k _ => ih k)

private theorem sat_of_checkV {T : List Entry} {K : List (List ℕ)} {v : List ℕ} {i : ℕ}
    (hv : v.length = K.length) (h : checkV T K v i = true) :
    ∃ e ∈ T, Sat e fun n => (iterV K n v).getD i 0 := by
  obtain ⟨e, he, h⟩ := any_eq_true.mp h
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
  exact ⟨e, he, h.1, fun n => comb_iterV hv h.2 n i⟩

private theorem comb_concat (p : List ℕ) (f : ℕ → ℕ) :
    comb (p ++ [1]) f = comb p f + f p.length := by
  induction p generalizing f with
  | nil => simp [comb]
  | cons a p ih => simp only [cons_append, comb, ih, length_cons, Nat.add_assoc]

private theorem comb_congr {p : List ℕ} {f g : ℕ → ℕ} (h : ∀ j < p.length, f j = g j) :
    comb p f = comb p g := by
  induction p generalizing f g with
  | nil => rfl
  | cons a p ih =>
    rw [comb, comb, h 0 (by simp), ih fun j hj => h (j + 1) (by simpa using hj)]

-- An entry determines the sequence.
public theorem Sat.eq {e : Entry} (he : e.p.length = e.q.length ∧ e.q.length ≤ 9) {f g : ℕ → ℕ}
    (hf : Sat e f) (hg : Sat e g) : f = g := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n e.q.length with hn | hn
    · have h := hf.1.trans hg.1.symm
      exact map_inj_left.mp h n (by simp; omega)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have h1 := hf.2 m
      have h2 := hg.2 m
      rw [comb_concat, he.1] at h1 h2
      rw [comb_congr (p := e.p) (g := fun j => g (m + j)) fun j hj => ih _ (by omega),
        comb_congr (p := e.q) (g := fun j => g (m + j)) fun j hj => ih _ (by omega)] at h1
      omega

/-! ### Finite systems of states -/

@[expose] public section

-- The states reached by one letter, with neighbouring dead symbols merged.
def next (F : Flags) (s : Bool × List Sym) : List (Bool × List Sym) :=
  (kids F s.1 [] s.2).map fun c => (c.1, squash false c.2)

-- The states found from the first list by at most the given number of steps of a depth-first
-- search, added to the second list.
def explore (F : Flags) : ℕ → List (Bool × List Sym) → List (Bool × List Sym) →
    List (Bool × List Sym)
  | 0, _, done => done
  | _ + 1, [], done => done
  | k + 1, s :: todo, done =>
    if s ∈ done then explore F k todo done else explore F k (next F s ++ todo) (s :: done)

-- The linear system of the states in `L`; it is closed if no state outside `L` is reached.
def system (F : Flags) (L : List (Bool × List Sym)) : List (List ℕ) :=
  L.map fun s => (next F s).map fun c => L.idxOf c

def closed (K : List (List ℕ)) : Bool := K.all fun is => is.all fun i => decide (i < K.length)

def checkFin (T : List Entry) (F : Flags) : Bool :=
  let L := explore F 24 [start] []
  let K := system F L
  decide (start ∈ L) && closed K && checkV T K (L.map fun _ => 1) (L.idxOf start)

end

private theorem paths_succ (F : Flags) (n : ℕ) (s : Bool × List Sym) :
    paths F (n + 1) s = ((next F s).map (paths F n)).sum := by
  rw [paths, next, map_map]
  exact congrArg List.sum (map_congr_left fun c _ => (paths_squash F n c.1 c.2).symm)

private theorem paths_eq_iterV {F : Flags} {L : List (Bool × List Sym)}
    (h : closed (system F L) = true) (n : ℕ) : ∀ s ∈ L,
      paths F n s = (iterV (system F L) n (L.map fun _ => 1)).getD (L.idxOf s) 0 := by
  induction n with
  | zero => exact fun s hs => by simp [paths, iterV, idxOf_lt_length_iff.mpr hs]
  | succ n ih =>
    intro s hs
    have hrow : (system F L).getD (L.idxOf s) [] = (next F s).map fun c => L.idxOf c := by
      simp [system, idxOf_lt_length_iff.mpr hs]
    rw [paths_succ, iterV_succ, getD_stepV, hrow, map_map]
    refine congrArg List.sum (map_congr_left fun c hc => ih c ?_)
    have h1 := (all_eq_true.mp ((all_eq_true.mp h) _ (mem_map_of_mem hs))) (L.idxOf c)
      (mem_map_of_mem hc)
    rw [decide_eq_true_eq, system, length_map] at h1
    exact idxOf_lt_length_iff.mp h1

public theorem sat_of_checkFin {T : List Entry} {F : Flags} (h : checkFin T F = true) :
    ∃ e ∈ T, Sat e fun n => paths F n start := by
  simp only [checkFin, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [funext fun n => paths_eq_iterV h2 n start h1]
  exact sat_of_checkV (by simp [system]) h3

/-! ### Ascent sequences whose letters fill an initial interval -/

-- None of `010`, `011`, `012`, `021`, `120` is forbidden, and `001` or `101` is.
private structure Fills (F : Flags) : Prop where
  h010 : F.p010 = false
  h011 : F.p011 = false
  h012 : F.p012 = false
  h021 : F.p021 = false
  h120 : F.p120 = false
  h001_or_h101 : F.p001 = true ∨ F.p101 = true

-- The states of such a family: every value below the largest one is a letter, and `l` says which
-- letters can be used again.
private def tok (b : Bool) : Sym := if b then .site true false else .dead

private def top (op : Bool) : List Sym := if op then [.site false true] else []

private def fillState (op : Bool) (l : List Bool) : Bool × List Sym := (op, l.map tok ++ top op)

-- The number of paths depends only on `op`, on the number `m` of usable letters below the largest
-- letter, and on whether the largest letter `t` is usable: the next letter is the largest one, or
-- one of the `m` letters, or a new one.
private def fill (F : Flags) : ℕ → Bool → ℕ → Bool → ℕ
  | 0, _, _, _ => 1
  | n + 1, op, m, t =>
    (if t then fill F n (op && !F.p001) (if F.p110 then 0 else m) (!F.p000) else 0) +
      (∑ i ∈ Finset.range m, fill F n (op && !(F.p001 || F.p102))
        ((if F.p110 || F.p210 then 0 else i) + if F.p000 || F.p100 then 0 else 1) false) +
      if op then fill F n true (m + t.toNat) true else 0

private theorem anyUsed_tok (B : List Bool) (op : Bool) :
    anyUsed (B.map tok ++ top op) = decide (B ≠ []) := by
  cases B with
  | nil => cases op <;> rfl
  | cons b B => cases b <;> simp [tok, anyUsed]

private theorem sweep_below_tok {F : Flags} (hF : Fills F) (xu ab : Bool) (A : List Bool) : ∀ b,
    sweep (killBelow F xu ab) false b (A.map tok) =
      (if (F.p110 && xu) || (F.p210 && ab) then replicate A.length false else A).map tok := by
  induction A with
  | nil => intro b; split_ifs <;> rfl
  | cons c A ih =>
    intro b
    cases c <;> simp only [map_cons, tok, sweep, killBelow, hF.h010, hF.h021, hF.h120, ih,
      Bool.false_and, Bool.or_false, Bool.false_eq_true, ite_false, ite_true] <;>
      split_ifs <;> simp [tok, replicate_succ]

private theorem sweep_above_tok {F : Flags} (hF : Fills F) (bl op : Bool) (B : List Bool) : ∀ b,
    sweep (killAbove F true bl) true b (B.map tok ++ top op) =
      (replicate B.length false).map tok ++
        top (op && !(F.p001 || (F.p102 && (b || decide (B ≠ []))))) := by
  induction B with
  | nil =>
    intro b
    cases op
    · rfl
    · cases h1 : F.p001 <;> cases h2 : F.p102 <;> cases b <;>
        simp [top, sweep, killAbove, hF.h012, h1, h2, anyUsed]
  | cons c B ih =>
    intro b
    cases c
    · simp [tok, sweep, ih, replicate_succ]
    · have h (c : Bool) : killAbove F true bl true b c = true := by
        rcases hF.h001_or_h101 with h | h <;> simp [killAbove, h]
      simp [tok, sweep, h, ih, replicate_succ]

private theorem upd_top {F : Flags} (hF : Fills F) (op : Bool) (A : List Bool) :
    upd F op (A.map tok) true false (top op) =
      fillState (op && !F.p001) ((if F.p110 then replicate A.length false else A) ++
        [!F.p000]) := by
  have h : anyUsed (top op) = false := by cases op <;> rfl
  have h' := sweep_above_tok hF (anyUsed (A.map tok)) op [] false
  simp only [map_nil, nil_append, length_nil, replicate_zero, ne_eq, not_true_eq_false,
    decide_false, Bool.and_false, Bool.or_false] at h'
  unfold upd fillState
  rw [h, sweep_below_tok hF, h']
  refine Prod.ext (by simp [hF.h012]) ?_
  cases F.p000 <;> simp [tok, hF.h011]

private theorem upd_dip {F : Flags} (hF : Fills F) (op : Bool) (A B : List Bool) (hB : B ≠ []) :
    upd F op (A.map tok) true false (B.map tok ++ top op) =
      fillState (op && !(F.p001 || F.p102))
        ((if F.p110 || F.p210 then replicate A.length false else A) ++
          (!(F.p000 || F.p100)) :: replicate B.length false) := by
  unfold upd fillState
  rw [anyUsed_tok, sweep_below_tok hF, sweep_above_tok hF]
  refine Prod.ext (by simp [hF.h012, hB]) ?_
  cases F.p000 <;> cases F.p100 <;> simp [tok, hF.h011, hB]

private theorem upd_new {F : Flags} (hF : Fills F) (A : List Bool) :
    upd F true (A.map tok) false true [] = fillState true (A ++ [true]) := by
  unfold upd fillState
  rw [sweep_below_tok hF]
  simp [hF.h011, hF.h012, anyUsed, sweep, tok, top]

private theorem paths_fillState {F : Flags} (hF : Fills F) : ∀ (n : ℕ) (op : Bool) (A : List Bool)
    (t : Bool), paths F n (fillState op (A ++ [t])) = fill F n op (A.count true) t := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro op A t
    have hcount (k : ℕ) : (replicate k false).count true = 0 := by simp [count_replicate]
    have hnew (A : List Bool) : ((kids F op (A.map tok) (top op)).map (paths F n)).sum =
        if op then fill F n true (A.count true) true else 0 := by
      cases op
      · rfl
      · simp only [top, ite_true, kids, map_cons, map_nil, sum_cons, sum_nil, Nat.add_zero]
        rw [upd_new hF, ih]
    have hstep : ∀ B A : List Bool,
        ((kids F op (A.map tok) ((B ++ [t]).map tok ++ top op)).map (paths F n)).sum =
        (if t then fill F n (op && !F.p001) (if F.p110 then 0 else (A ++ B).count true) (!F.p000)
          else 0) +
        (∑ i ∈ Finset.range (B.count true), fill F n (op && !(F.p001 || F.p102))
          ((if F.p110 || F.p210 then 0 else A.count true + i) +
            if F.p000 || F.p100 then 0 else 1) false) +
        if op then fill F n true ((A ++ B).count true + t.toNat) true else 0 := by
      intro B
      induction B with
      | nil =>
        intro A
        have h := hnew (A ++ [t])
        rw [map_append] at h
        cases t
        · simpa [kids, tok] using h
        · have h1 : (if F.p110 then replicate A.length false else A).count true =
              if F.p110 then 0 else A.count true := by split_ifs <;> simp [hcount]
          simp only [nil_append, map_cons, map_nil, cons_append, tok, ite_true, kids, sum_cons]
            at h ⊢
          rw [h, upd_top hF, ih, h1]
          simp
      | cons b B ihB =>
        intro A
        have h := ihB (A ++ [b])
        rw [map_append] at h
        cases b
        · simpa [kids, tok] using h
        · have h1 : ((if F.p110 || F.p210 then replicate A.length false else A) ++
              (!(F.p000 || F.p100)) :: replicate B.length false).count true =
              (if F.p110 || F.p210 then 0 else A.count true + 0) +
                if F.p000 || F.p100 then 0 else 1 := by
            cases F.p110 <;> cases F.p210 <;> cases F.p000 <;> cases F.p100 <;>
              simp [count_append, hcount]
          have h2 : ∀ i, (A ++ [true]).count true + i = A.count true + (i + 1) := by
            intro i; simp; omega
          simp only [cons_append, map_cons, map_nil, tok, ite_true, kids, sum_cons, h2] at h ⊢
          rw [h, upd_dip hF op A (B ++ [t]) (by simp),
            show (replicate (B ++ [t]).length false) = replicate B.length false ++ [false] by
              simp [replicate_succ'], ← cons_append, ← append_assoc, ih, h1, count_cons_self,
            Finset.sum_range_succ', append_assoc, singleton_append]
          omega
    have h := hstep A []
    simp only [map_nil, nil_append, count_nil, Nat.zero_add] at h
    rw [paths, fill]
    exact h

/-! ### Eliminating the counter -/

@[expose] public section

-- The linear systems of the families. If `110` or `210` is forbidden, then the number of paths is
-- `a + m * b`, and the coordinates are the values of `a` and `b` for the four values of `op` and
-- `t`. Otherwise they are the numbers of paths from the states `(true, 0, true)`,
-- `(true, 1, true)` and the state that is reached from the first one by repeating the letter.
def coord (k op t : Bool) : ℕ := 4 * k.toNat + 2 * op.toNat + t.toNat

def affineRow (F : Flags) (k op t : Bool) : List ℕ :=
  if k then
    (if t && !F.p110 then [coord true (op && !F.p001) (!F.p000)] else []) ++
    [coord false (op && !(F.p001 || F.p102)) false] ++
    (if F.p000 || F.p100 then [] else [coord true (op && !(F.p001 || F.p102)) false]) ++
    (if op then [coord true true true] else [])
  else
    (if t then [coord false (op && !F.p001) (!F.p000)] else []) ++
    (if op then [coord false true true] else []) ++
    (if op && t then [coord true true true] else [])

def affineSystem (F : Flags) : List (List ℕ) :=
  [affineRow F false false false, affineRow F false false true, affineRow F false true false,
    affineRow F false true true, affineRow F true false false, affineRow F true false true,
    affineRow F true true false, affineRow F true true true]

def binomialSystem (F : Flags) : List (List ℕ) :=
  [[1, 2], [1, 2, if F.p000 || F.p100 then 0 else 1],
    (if F.p000 then [] else [2]) ++ (if F.p001 then [] else [if F.p000 then 0 else 1])]

def fills (F : Flags) : Bool :=
  !F.p010 && !F.p011 && !F.p012 && !F.p021 && !F.p120 && (F.p001 || F.p101)

def checkFill (T : List Entry) (F : Flags) : Bool :=
  if F.p110 || F.p210 then checkV T (affineSystem F) [1, 1, 1, 1, 0, 0, 0, 0] 3
  else (F.p001 || F.p102) && checkV T (binomialSystem F) [1, 1, 1] 0

end

private theorem fill_eq_affine {F : Flags} (hF : (F.p110 || F.p210) = true) : ∀ (n : ℕ) (op : Bool)
    (m : ℕ) (t : Bool), fill F n op m t =
      (iterV (affineSystem F) n [1, 1, 1, 1, 0, 0, 0, 0]).getD (coord false op t) 0 +
        m * (iterV (affineSystem F) n [1, 1, 1, 1, 0, 0, 0, 0]).getD (coord true op t) 0 := by
  intro n
  induction n with
  | zero => intro op m t; cases op <;> cases t <;> simp [fill, iterV, coord]
  | succ n ih =>
    intro op m t
    have hrow (k : Bool) : (affineSystem F).getD (coord k op t) [] = affineRow F k op t := by
      cases k <;> cases op <;> cases t <;> rfl
    rw [iterV_succ, getD_stepV, getD_stepV, hrow, hrow, fill]
    simp only [hF, ite_true, ih, Finset.sum_const, Finset.card_range, smul_eq_mul]
    generalize iterV (affineSystem F) n [1, 1, 1, 1, 0, 0, 0, 0] = v
    unfold affineRow
    cases op <;> cases t <;> cases F.p000 <;> cases F.p001 <;> cases F.p100 <;> cases F.p102 <;>
      cases F.p110 <;> simp <;> ring

-- One more usable letter below all others: either it is not used, or it is the last new choice.
private theorem fill_add_site {F : Flags} (h1 : (F.p110 || F.p210) = false)
    (h2 : (F.p001 || F.p102) = true) (n : ℕ) : ∀ (op : Bool) (m : ℕ) (t : Bool),
      fill F (n + 1) op (m + 1) t = fill F (n + 1) op m t +
        fill F n op (m + if F.p000 || F.p100 then 0 else 1) t := by
  have h3 : F.p110 = false := by revert h1; cases F.p110 <;> simp
  have h4 : F.p210 = false := by revert h1; cases F.p210 <;> simp
  have hstep (n : ℕ) (op : Bool) (m : ℕ) (t : Bool) : fill F (n + 1) op m t =
      (if t then fill F n (op && !F.p001) m (!F.p000) else 0) +
        (∑ i ∈ Finset.range m, fill F n false (i + if F.p000 || F.p100 then 0 else 1) false) +
        if op then fill F n true (m + t.toNat) true else 0 := by
    rw [fill]
    simp only [h2, h3, h4, Bool.or_false, Bool.false_eq_true, ite_false, Bool.not_true,
      Bool.and_false]
  generalize (if F.p000 || F.p100 then 0 else 1) = e at *
  induction n with
  | zero =>
    intro op m t
    rw [hstep, hstep]
    simp only [fill, Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega
  | succ n ih =>
    intro op m t
    rw [hstep (n + 1) op (m + 1), hstep (n + 1) op m, hstep n op (m + e), Finset.sum_range_succ,
      hstep n false (m + e) false, ih, show m + 1 + t.toNat = m + t.toNat + 1 by omega, ih,
      show m + e + t.toNat = m + t.toNat + e by omega]
    cases op <;> cases t <;> simp <;> omega

private theorem fill_eq_binomial {F : Flags} (h1 : (F.p110 || F.p210) = false)
    (h2 : (F.p001 || F.p102) = true) (n : ℕ) :
    fill F n true 0 true = (iterV (binomialSystem F) n [1, 1, 1]).getD 0 0 ∧
      fill F n true 1 true = (iterV (binomialSystem F) n [1, 1, 1]).getD 1 0 ∧
      fill F n (!F.p001) 0 (!F.p000) = (iterV (binomialSystem F) n [1, 1, 1]).getD 2 0 := by
  induction n with
  | zero => simp [fill, iterV]
  | succ n ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    have h3 := fill_add_site h1 h2 n true 0 true
    have h4 : fill F (n + 1) true 0 true = fill F n (!F.p001) 0 (!F.p000) +
        fill F n true 1 true := by
      rw [fill]; simp
    rw [iterV_succ, getD_stepV, getD_stepV, getD_stepV, h3, h4]
    generalize iterV (binomialSystem F) n [1, 1, 1] = v at *
    simp only [getD_eq_getElem?_getD] at ih1 ih2 ih3
    simp only [binomialSystem]
    refine ⟨by simp [ih2, ih3, Nat.add_comm], ?_, ?_⟩
    · rw [ih3, ih2]
      cases F.p000 || F.p100 <;> simp [ih1, ih2] <;> omega
    · rw [fill]
      cases h5 : F.p000 <;> cases h6 : F.p001 <;> simp [h5, h6] at ih3 ⊢ <;> omega

public theorem sat_of_checkFill {T : List Entry} {F : Flags} (hF : fills F = true)
    (h : checkFill T F = true) : ∃ e ∈ T, Sat e fun n => paths F n start := by
  simp only [fills, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hF
  have hfill : (fun n => paths F n start) = fun n => fill F n true 0 true :=
    funext fun n => paths_fillState ⟨hF.1.1.1.1.1, hF.1.1.1.1.2, hF.1.1.1.2, hF.1.1.2, hF.1.2, hF.2⟩
      n true [] true
  rw [hfill]
  unfold checkFill at h
  split_ifs at h with h1
  · obtain ⟨e, he, h2⟩ := sat_of_checkV rfl h
    refine ⟨e, he, ?_⟩
    rw [funext fun n => fill_eq_affine h1 n true 0 true]
    simpa [coord] using h2
  · rw [Bool.and_eq_true] at h
    obtain ⟨e, he, h2⟩ := sat_of_checkV rfl h.2
    refine ⟨e, he, ?_⟩
    rw [funext fun n => (fill_eq_binomial (Bool.eq_false_iff.mpr h1) h.1 n).1]
    exact h2

end MetaMathlibExt.AscentProfile
