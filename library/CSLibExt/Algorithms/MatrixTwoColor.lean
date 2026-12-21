/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# A row-scanning decider for two-colourability

Keep the unprocessed vertices in two lists: queued vertices with a forced bit, and untouched
vertices without one. Removing a vertex discharges its row constraints. Symmetry makes it
unnecessary to probe columns already discharged. When the queue is empty, reversing both colours
in a solution to the residual instance justifies fixing a new root's bit to false.
-/

@[expose] public section

namespace Cslib.Algorithms.MatrixTwoColor

variable {V : Type} (E : V → V → Bool)
private abbrev Queue (V : Type) := List (V × Bool)
private def pool (q : Queue V) (f : List V) := q.map Prod.fst ++ f
private def good (q : Queue V) (f : List V) := ∃ c : V → Bool,
  (∀ u b, (u,b) ∈ q → c u = b) ∧
  ∀ u ∈ pool q f, ∀ v ∈ pool q f, E u v = true → c u ≠ c v

-- Both traversals return their matrix-read counters along with their ordinary outputs.
private def inspect (v : V) (b : Bool) : Queue V → Bool × ℕ
  | [] => (true, 0)
  | (u,c)::q => let r := inspect v b q; (!(E v u && (b == c)) && r.1, r.2+1)
private theorem inspect_ok (v : V) (b : Bool) (q : Queue V) :
    (inspect E v b q).1 = true ↔ ∀ u c, (u,c) ∈ q → E v u = true → b ≠ c := by
  induction q with
  | nil => simp [inspect]
  | cons p q ih =>
    obtain ⟨u,c⟩ := p
    simp only [inspect, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hc,h⟩ j d hm edge
      rcases List.mem_cons.mp hm with e | old
      · cases e; intro bad; subst c; simp [edge] at hc
      · exact h j d old edge
    · intro h; refine ⟨?_, fun j d mem => h j d (List.mem_cons_of_mem _ mem)⟩
      cases e : E v u with
      | false => simp
      | true => simpa using h u c (by simp) e
private theorem inspect_count (v : V) (b : Bool) (q : Queue V) :
    (inspect E v b q).2 = q.length := by
  induction q with | nil => rfl | cons p q ih => cases p; simp [inspect, ih]

private def gather (v : V) (b : Bool) (q : Queue V) : List V → Queue V × List V × ℕ
  | [] => (q, [], 0)
  | u::f => let (q',f',r) := gather v b q f
            if E v u then ((u,!b)::q', f', r+1) else (q', u::f', r+1)
private theorem gather_spec (v : V) (b : Bool) (q : Queue V) (f : List V) :
    let r := gather E v b q f
    (∀ x c, (x,c) ∈ r.1 ↔ (x,c) ∈ q ∨ x ∈ f ∧ E v x = true ∧ c = !b) ∧
    (pool r.1 r.2.1).Perm (pool q f) ∧ r.2.2 = f.length := by
  induction f with
  | nil => simp [gather, pool]
  | cons u f ih =>
    obtain ⟨mem,perm,cnt⟩ := ih
    obtain h : (pool q (u::f)).Perm (u::pool q f) := List.perm_middle
    cases edge : E v u <;> simp only [gather, edge, Bool.false_eq_true, ↓reduceIte]
    · refine ⟨?_, (List.perm_middle.trans (perm.cons u)).trans h.symm, by simp [cnt]⟩
      intro x c; rw [mem]; simp [List.mem_cons]; grind
    · refine ⟨?_, (perm.cons u).trans h.symm, by simp [cnt]⟩
      intro x c; simp [List.mem_cons,mem]; grind

private theorem seed_iff (v : V) (f : List V) : good E [] (v::f) ↔ good E [(v,false)] f := by
  constructor
  · rintro ⟨c,_,hc⟩
    refine ⟨fun j => xor (c j) (c v), ?_, ?_⟩
    · simp
    · intro i hi j hj edge e
      have ne := hc i hi j hj edge; cases c i <;> cases c j <;> cases c v <;> simp_all
  · rintro ⟨c,_,hc⟩; exact ⟨c, by simp, hc⟩

private theorem residual (sym : ∀ u v, E u v = E v u)
    (v : V) (b : Bool) (q : Queue V) (f : List V) (fresh : v ∉ pool q f) :
    good E ((v,b)::q) f ↔ E v v = false ∧ (inspect E v b q).1 = true ∧
      good E (gather E v b q f).1 (gather E v b q f).2.1 := by
  classical
  obtain ⟨gm,gp,_⟩ := gather_spec E v b q f
  have dom (x) : x ∈ pool ((v,b)::q) f ↔ x = v ∨ x ∈ pool q f := List.mem_cons
  constructor
  · rintro ⟨c,hfix,hprop⟩
    have cv := hfix v b (by simp)
    have nv (x) (hx : x ∈ pool q f) := hprop v (by simp [pool]) x ((dom x).mpr (Or.inr hx))
    refine ⟨?_, (inspect_ok E ..).mpr ?_, c, ?_, ?_⟩
    · cases e : E v v with
      | false => rfl
      | true => exact (hprop v (by simp [pool]) v (by simp [pool]) e rfl).elim
    · intro u d hu edge eq; have cu := hfix u d (by simp [hu]); exact nv u
        (List.mem_append_left _ (List.mem_map.mpr ⟨_,hu,rfl⟩)) edge (by rw [cv,cu,eq])
    · intro u d hu; rcases (gm u d).mp hu with old | ⟨inside,edge,rfl⟩
      · exact hfix u d (by simp [old])
      · have ne := nv u (by simp [pool,inside]) edge
        rw [cv] at ne; cases b <;> cases cu : c u <;> simp_all
    · intro i hi j hj; exact hprop i ((dom i).mpr (.inr (gp.mem_iff.mp hi))) j
        ((dom j).mpr (.inr (gp.mem_iff.mp hj)))
  · rintro ⟨loop,ok,c,hfix,hprop⟩
    let C := Function.update c v b
    have same {u} (hu : u ∈ pool q f) : C u = c u :=
      Function.update_of_ne (show u ≠ v by rintro rfl; exact fresh hu) ..
    have queued {u d} (h : (u,d) ∈ q) : u ∈ pool q f := List.mem_append_left _
      (List.mem_map.mpr ⟨_, h, rfl⟩)
    have neq (u) (hu : u ∈ pool q f) (edge : E v u = true) : b ≠ C u := by
      rw [same hu]; rcases List.mem_append.mp hu with hq | hf
      · obtain ⟨⟨_,d⟩,hd,rfl⟩ := List.mem_map.mp hq
        rw [hfix _ _ ((gm _ _).mpr (.inl hd))]; exact (inspect_ok E ..).mp ok _ _ hd edge
      · rw [hfix u (!b) ((gm _ _).mpr (.inr ⟨hf,edge,rfl⟩))]; cases b <;> decide
    refine ⟨C, ?_, ?_⟩
    · intro u d h; rcases List.mem_cons.mp h with eq | old
      · cases eq; exact Function.update_self ..
      · rw [same (queued old)]; exact hfix u d ((gm u d).mpr (.inl old))
    · intro i hi j hj edge
      rcases (dom i).mp hi with rfl | hI
      · rcases (dom j).mp hj with rfl | hJ
        · simp_all
        · simpa only [C, Function.update_self] using neq _ hJ edge
      · rcases (dom j).mp hj with rfl | hJ
        · have z := neq _ hI ((sym _ _).trans edge)
          simpa only [C, Function.update_self] using z.symm
        · rw [same hI,same hJ]; exact hprop _ (gp.mem_iff.mpr hI) _ (gp.mem_iff.mpr hJ) edge

private def visit (k : Queue V → List V → Bool × ℕ) (v : V) (b : Bool) (q : Queue V) (f : List V) :
    Bool × ℕ :=
  if E v v then (false,1) else
    let seen := inspect E v b q
    if seen.1 then
      let r := gather E v b q f
      let next := k r.1 r.2.1
      (next.1, 1+seen.2+r.2.2+next.2)
    else (false, 1+seen.2)
private def loop : ℕ → Queue V → List V → Bool × ℕ
  | 0, q, f => (q.isEmpty && f.isEmpty, 0)
  | t+1, (v,b)::q, f => visit E (loop t) v b q f
  | t+1, [], v::f => visit E (loop t) v false [] f
  | _+1, [], [] => (true,0)

private theorem run_spec (sym : ∀ u v, E u v = E v u) (n : ℕ)
    (q : Queue V) (f : List V) (nd : (pool q f).Nodup) (len : (pool q f).length = n) :
    ((loop E n q f).1 = true ↔ good E q f) ∧
    (loop E n q f).2 * 2 ≤ n*(n+1) ∧
      ((loop E n q f).1 = true → (loop E n q f).2 * 2 = n*(n+1)) := by
  induction n generalizing q f with
  | zero =>
    obtain ⟨rfl,rfl⟩ := (show q = [] ∧ f = [] by simpa [pool] using List.length_eq_zero_iff.mp len)
    simp [loop, good, pool]
  | succ n ih =>
    have step (v b q f) (nd : (v::pool q f).Nodup) (len : (pool q f).length = n) :
        let r := visit E (loop E n) v b q f
        (r.1 = true ↔ good E ((v,b)::q) f) ∧ r.2 * 2 ≤ (n+1)*(n+2) ∧
          (r.1 = true → r.2 * 2 = (n+1)*(n+2)) := by
      rw [residual E sym v b q f (List.nodup_cons.mp nd).1]
      obtain ⟨_,perm,cnt⟩ := gather_spec E v b q f
      obtain ⟨eq,ub,exactCost⟩ := ih _ _ (perm.nodup_iff.mpr (List.nodup_cons.mp nd).2)
        (perm.length_eq.trans len)
      simp [pool] at len
      cases self : E v v with
      | true => simp [visit,self]; nlinarith
      | false =>
        cases ok : (inspect E v b q).1 with
        | false => simp [visit,self,ok,inspect_count]; nlinarith
        | true =>
          simp only [visit,self,ok,Bool.false_eq_true,↓reduceIte,eq,true_and,iff_self,
            inspect_count,cnt]
          exact ⟨by nlinarith, fun hg => by have := exactCost (eq.mpr hg); nlinarith⟩
    cases q with
    | nil => cases f with
      | nil => simp [pool] at len
      | cons v f => simpa only [loop, ← seed_iff] using step v false [] f nd (Nat.succ.inj len)
    | cons p q => cases p with | mk v b => exact step v b q f nd (Nat.succ.inj len)

/-- **Two-colourability by an adjacency-matrix scan.**
Given a Boolean $m$-by-$m$ adjacency matrix, this algorithm returns a verdict and the number of
entry probes. It scans only the still-unprocessed vertices of each row. A queued vertex has a
forced colour; if none is queued the next unseen vertex starts a component with colour false.
Input addresses are indexed, so a single matrix lookup costs one probe.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §6.2, pp. 201–203, Figure 6.2,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The book gives linear
time in the adjacency-matrix length $n=m^2$. The reduced scan omitting discharged columns and its
probe counter are defined here. -/
@[no_expose] def scan {m : ℕ} (E : Fin m → Fin m → Bool) : Bool × ℕ := loop E m [] (List.finRange m)

/-- **Correctness and triangular probe budget of the two-colour scan.**
On any symmetric Boolean matrix of order $m$, acceptance is equivalent to a bit assignment with
opposite bits at the ends of every marked entry. Loops therefore reject, and the empty matrix
accepts. With $R$ the number of matrix entries read, $2R\le m(m+1)$, with equality on acceptance.
The counter charges actual entry probes, not physical machine time for an arbitrary matrix oracle.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §6.2, pp. 201–203, Figure 6.2,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source gives
$O(m^2)$ time for a graph given by its adjacency matrix. The
triangular probe bound, equality on acceptance and loop handling are proved here for this scan. -/
theorem scan_spec {m : ℕ} (E : Fin m → Fin m → Bool) (sym : ∀ u v, E u v = E v u) :
    ((scan E).1 = true ↔ ∃ c : Fin m → Bool, ∀ i j, E i j = true → c i ≠ c j) ∧
    (scan E).2 * 2 ≤ m * (m + 1) ∧ ((scan E).1 = true → (scan E).2 * 2 = m * (m + 1)) := by
  simpa [good,pool,scan] using run_spec E sym m [] (List.finRange m)
    (by simpa [pool] using List.nodup_finRange m) (by simp [pool])

end Cslib.Algorithms.MatrixTwoColor
