/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Realizable traffic at successive edges of a half-line tape -/

@[expose] public section
namespace EdgeTrips

/-- **A nested excursion has a first outward step, an inner excursion, a return and a suffix.**
The empty schedule stays at its starting address. An outward step increases the natural
address by one. Every inward step in such a schedule has a matching outward step.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape and head motion, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
unit tape-head motions. Defined here. -/
inductive Exc where
  | done | trip (inner rest : Exc)
  deriving Repr

/-- **The motion word records each outward step as true and each return as false.**
There are no idle moves in the word. The root and inner excursions use the same encoding.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape and head motion, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
unit tape-head motions. Defined here. -/
def moves : Exc → List Bool
  | .done => [] | .trip t r => true::(moves t++false::moves r)

/-- **Measure the endpoint and the two directed crossing counts at a specified edge.**
Edge $e$ joins addresses $e$ and $e+1$. An inward command at address zero would stay
put without a crossing.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape and head motion, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
unit tape-head motions. Defined here. -/
def scan (e h : Nat) : List Bool → Nat × Nat × Nat
  | [] => (h,0,0)
  | b::w => let (s,u,d) := scan e (if b then h+1 else h-1) w
            (s,u+(decide (b=true ∧ h=e)).toNat,d+(decide (b=false ∧ h=e+1)).toNat)

/-- **The inventory gives the outward multiplicity at an edge relative to the starting address.**
This is `scan_moves` below. A complete outward trip contributes one visit at level zero; its
interior contributes at the strictly higher levels and the remaining trips at their original
levels.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape and head motion, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
unit tape-head motions. Defined here. -/
def traffic : Exc → Nat → Nat
  | .done,_ => 0 | .trip _ r,0 => 1+traffic r 0
  | .trip t r,i+1 => traffic t i+traffic r (i+1)

private theorem scan_append (u v : List Bool) (e h : Nat) : scan e h (u++v)=
    let (s,x,y) := scan e h u; let (q,c,d) := scan e s v; (q,x+c,y+d) := by
  induction u generalizing h with
  | nil => simp [scan]
  | cons b u ih => simp [scan,ih]; grind

/-- **Running an excursion from any address measures its traffic at every edge.**
Started at address $h$, the motion word of an excursion ends at $h$. At an edge $e\ge h$ both
directed crossing counts equal the traffic at level $e-h$, and at an edge $e<h$ both are zero.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape and head motion, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
unit tape-head motions. Proved here. -/
theorem scan_moves (r : Exc) (e h : Nat) : scan e h (moves r)=
    (h,if h≤e then traffic r (e-h) else 0,if h≤e then traffic r (e-h) else 0) := by
  induction r generalizing h with
  | done => simp [scan,moves,traffic]
  | trip l r il ir =>
    rw [moves,scan,scan_append]
    simp only [scan, Bool.false_eq_true, ↓reduceIte, il, Order.add_one_le_iff,
      add_tsub_cancel_right, ir, false_and, decide_false, Bool.toNat_false, add_zero,
      Nat.add_right_cancel_iff, true_and, Bool.true_eq_false, Prod.mk.injEq]
    rcases lt_trichotomy e h with low|eq|high
    · simp [show ¬h≤e by omega,show ¬h<e by omega,show h≠e by omega]
    · subst e; simp [traffic,Nat.add_comm]
    · obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_lt high; subst e; simp [traffic,Nat.add_assoc]
      congr 1; omega

private def flat : Nat → Exc
  | 0 => .done | n+1 => .trip .done (flat n)

/-- **Every positive finite inventory on an initial interval has an excursion realizing it.**
Starting at zero, outward and inward counts coincide at each edge. Positivity anywhere
above edge zero implies positivity just below it. Conversely any list of positive target
counts is attained, with zero at every edge beyond the list, in exactly twice the sum of
the target counts in head moves. The empty inventory is allowed.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape and head motion, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
unit tape-head motions. Proved here. -/
theorem inventory (t : Exc) (p : List Nat) (pos : ∀ x ∈ p, 0 < x) :
    (∀ i, scan i 0 (moves t)=(0,traffic t i,traffic t i)) ∧
    (∀ i, 0<traffic t (i+1) → 0<traffic t i) ∧
    ∃ r : Exc, (∀ i, traffic r i=p[i]?.getD 0) ∧ (moves r).length=2*p.sum := by
  have support (r : Exc) (i : Nat) : 0<traffic r (i+1) → 0<traffic r i := by
    induction r generalizing i with
    | done => simp [traffic]
    | trip l r il ir => cases i <;> simp [traffic]; grind
  have zeroes (n i : Nat) : traffic (flat n) i=(if i=0 then n else 0) ∧
      (moves (flat n)).length=2*n := by
    induction n with
    | zero => simp [flat,traffic,moves]
    | succ n ih => cases i <;> simp_all [flat,traffic,moves] <;> omega
  refine ⟨fun i => by simpa using scan_moves t i 0,support t,?_⟩; induction p with
  | nil => exact ⟨.done,by simp [traffic],rfl⟩
  | cons a p ih => obtain ⟨r,e,len⟩ := ih (fun x h => pos x (by simp [h]))
                   have ap := pos a (by simp); refine ⟨.trip r (flat (a-1)),?_,?_⟩
                   · intro i; cases i <;> simp [traffic,(zeroes ..).1,e]; omega
                   · simp [moves,(zeroes (a-1) 0).2,len]; omega

end EdgeTrips
