/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic

/-! # Parallel tape motion with a prescribed lifted destination -/

@[expose] public section
namespace RingDeadline

/-- **Lifted addresses keep cyclic particle ranks and separate successive particles.**
A roster of $k$ ranks is repeated along the integer lift; adding $k$ to the rank adds exactly
$n$ cells to the address. Neighboring lifted addresses strictly increase. This keeps an explicit
winding, rather than forgetting how many times a particle passed its starting cell.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies integer tape cells. The lifted circular fleet is local. Defined here. -/
def roster (k n : ℕ) (x : ℤ → ℤ) :=
  (∀ i, x (i + k) = x i + n) ∧ ∀ i, x i < x (i + 1)

/-- **A parallel tick can enter only a cell vacant before that tick.**
Every particle stays put or advances one cell. Its final address is strictly behind the next
particle's initial address, even if that particle also advances in the same tick. A tick cannot
exchange two particles or use a cell that is being vacated.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies unit head motion. The simultaneous exclusion rule is local. Defined here. -/
def tick (x y : ℤ → ℤ) := ∀ i, x i ≤ y i ∧ y i ≤ x i + 1 ∧ y i < x (i + 1)

/-- **A deadline fixes both lifted endpoints and requires a legal fleet at each tick.**
The initial and target address functions name every particle rank on the lift of a ring with
$n$ cells and $k$ particles. A witness is a common sequence of fleets over the stated number
of ticks. All intermediate configurations must have the same two periods and strictly ordered
addresses. Waiting is allowed; missing the target by a whole lap is not allowed.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies successive configurations. The lifted deadline test is local. Defined here. -/
def fits (k n T : ℕ) (s a : ℤ → ℤ) :=
  ∃ x : ℕ → ℤ → ℤ, x 0 = s ∧ x T = a ∧ (∀ t ≤ T, roster k n (x t)) ∧
    ∀ t < T, tick (x t) (x (t + 1))

private def front (s : ℤ → ℤ) : ℕ → ℤ → ℤ
  | 0 => s
  | t + 1 => fun i => min (front s t i + 1) (front s t (i + 1) - 1)

private theorem valid (k n : ℕ) (s : ℤ → ℤ) (h : roster k n s) (t : ℕ) :
    roster k n (front s t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    constructor
    · intro i; simp only [front]; rw [ih.1,show i + (k : ℤ) + 1 = i + 1 + k by ring,ih.1]
      omega
    · intro i; have a:=ih.2 i; have b:=ih.2 (i + 1); simp only [front]; omega

private theorem step (k n : ℕ) (s : ℤ → ℤ) (h : roster k n s) (t : ℕ) :
    tick (front s t) (front s (t + 1)) := by
  intro i; have a:=(valid k n s h t).2 i; simp only [front]; omega

private theorem clamp (k n T : ℕ) (s a : ℤ → ℤ) (hs : roster k n s) (ha : roster k n a)
    (sa : ∀ i, s i ≤ a i) : fits k n T s a ↔ ∀ i, a i ≤ front s T i := by
  constructor
  · rintro ⟨x,start,finish,_,moves⟩ i
    have dom t (h : t ≤ T) : ∀ j, x t j ≤ front s t j := by
      induction t with
      | zero => simp [front,start]
      | succ t ih =>
        intro j; have u:=moves t (by omega) j; have l:=ih (by omega) j
        have r:=ih (by omega) (j + 1); simp only [front]; omega
    simpa only [finish] using dom T le_rfl i
  · intro reach; let x:=fun t i => min (a i) (front s t i)
    refine ⟨x,funext (fun i => min_eq_right (sa i)),funext (fun i => min_eq_left (reach i)),?_,?_⟩
    · intro t _; have ok:=valid k n s hs t; constructor
      · intro i; dsimp only [x]; rw [ha.1,ok.1]; omega
      · intro i; have l:=ha.2 i; have r:=ok.2 i; dsimp only [x]; omega
    · intro t _ i; have q:=step k n s hs t i; have p:=ha.2 i; dsimp only [x]; omega

private def cone (s : ℤ → ℤ) (t j : ℕ) (i : ℤ) := s (i + j) + t - 2 * j

private theorem envelope (s : ℤ → ℤ) (t : ℕ) (i : ℤ) :
    (∀ j ≤ t, front s t i ≤ cone s t j i) ∧ ∃ j ≤ t, front s t i = cone s t j i := by
  induction t generalizing i with
  | zero => simp [front,cone]
  | succ t ih =>
    have here:=ih i; have there:=ih (i + 1)
    have zero : cone s (t + 1) 0 i = cone s t 0 i + 1 := by simp [cone]; ring
    have along j : cone s (t + 1) (j + 1) i = cone s t j (i + 1) - 1 := by
      simp only [cone,Nat.cast_add,Nat.cast_one]; rw [show i + (j + 1) = i + 1 + j by ring]; ring
    have later j : cone s (t + 1) j i = cone s t j i + 1 := by simp [cone]; ring
    constructor
    · intro j h; cases j with
      | zero => have z:=here.1 0 (Nat.zero_le _); rw [zero]; simp only [front]; omega
      | succ j => have z:=there.1 j (by omega); rw [along]; simp only [front]; omega
    · obtain ⟨p,hp,ep⟩:=here.2; obtain ⟨q,hq,eq⟩:=there.2
      by_cases z : front s t i + 1 ≤ front s t (i + 1) - 1
      · exact ⟨p,by omega,by simp only [front,later]; omega⟩
      · exact ⟨q + 1,by omega,by simp only [front,along]; omega⟩

/-- **A finite ancestor window decides whether every prescribed winding can finish on time.**
A nonempty fleet on a finite ring leaves at least one hole. Source and target have the same
lift periods, strictly increasing addresses and a target weakly ahead at every rank. For a
deadline $T$, at every rank and every offset $j$ from zero through $T$, the target address may
exceed the initial address of the particle $j$ ranks ahead by at most $T-2j$. These inequalities
are necessary and sufficient for one actual schedule under pre-tick exclusion. Checking ranks
modulo the fleet period suffices because both sides gain one circumference per period.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape-head motion. The finite deadline criterion is local. Proved here. -/
theorem deadline {k n : ℕ} (positive : 0 < k) (hole : k < n) (T : ℕ) (s a : ℤ → ℤ)
    (hs : roster k n s) (ha : roster k n a) (sa : ∀ i, s i ≤ a i) :
    fits k n T s a ↔ ∀ i, ∀ j ≤ T, a i ≤ s (i + j) + T - 2 * j := by
  have _total:=positive.trans hole
  rw [clamp k n T s a hs ha sa]; constructor
  · exact fun q i j hj => (q i).trans ((envelope s T i).1 j hj)
  · intro obs i; obtain ⟨j,hj,eq⟩:=(envelope s T i).2; rw [eq]; exact obs i j hj

private theorem stride {k n : ℕ} (s : ℤ → ℤ) (h : roster k n s) (T : ℕ) (large : k ≤ T + 1)
    (i : ℤ) : front s (T + k) i = front s T i + min (k : ℤ) (n - k : ℤ) := by
  have inc j : cone s (T + k) j i = cone s T j i + k := by dsimp [cone]; ring
  have dec j : cone s (T + k) (j + k) i = cone s T j i + (n - k : ℤ) := by
    simp only [cone,Nat.cast_add]; rw [←add_assoc i (j:ℤ) (k:ℤ),h.1]; ring
  obtain ⟨j,hj,e⟩:=(envelope s (T + k) i).2
  obtain ⟨l,hl,f⟩:=(envelope s T i).2
  have u:=(envelope s (T + k) i).1 l (by omega); rw [inc,←f] at u
  have v:=(envelope s (T + k) i).1 (l + k) (by omega); rw [dec,←f] at v
  by_cases small : j ≤ T
  · have z:=(envelope s T i).1 j small; rw [e,inc] at u v ⊢; omega
  · have size : j - k ≤ T := by omega
    have id : j = (j - k) + k := by omega
    have z:=(envelope s T i).1 (j - k) size
    have q:=dec (j-k); rw [←id] at q; rw [e,q] at u v ⊢; omega

/-- **Adding a full period of ticks increases the attainable front by the smaller population.**
Take strictly ordered lifts for a positive number $k$ of heads on $n>k$ ring cells, leaving
at least one hole. The prescribed target is nowhere behind the initial fleet. After a deadline
of at least $k-1$ ticks, a schedule for that target exists exactly when one exists $k$ ticks
later for the target translated by the smaller of the head and hole populations. The same law
holds at every winding and for every initial configuration, not just for a stationary pattern.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies discrete head clocks. The exact deadline stabilization is local. Proved here. -/
theorem period {k n T : ℕ} (pos : 0 < k) (hole : k < n) (large : k ≤ T + 1)
    (s a : ℤ → ℤ) (hs : roster k n s) (ha : roster k n a) (sa : ∀ i, s i ≤ a i) :
    fits k n T s a ↔ fits k n (T + k) s (fun i => a i + min (k : ℤ) (n - k : ℤ)) := by
  let b : ℤ := min (k : ℤ) (n - k : ℤ)
  have bp : 0 < b := by dsimp [b]; omega
  have rt : roster k n (fun i => a i + b) := by
    constructor
    · intro i; change a (i + k) + b = a i + b + n; rw [ha.1]; ring
    · intro i; change a i + b < a (i + 1) + b; have z:=ha.2 i; omega
  change _ ↔ fits k n (T+k) s (fun i => a i+b)
  rw [clamp k n T s a hs ha sa,clamp k n (T+k) s _ hs rt (fun i => (sa i).trans (by omega))]
  simp only [stride s hs T large, b,add_le_add_iff_right]


/-- **A first feasible deadline repeats exactly for targets separated by whole laps.**
A positive fleet of $k$ strictly ordered particles on $n>k$ ring cells has a target nowhere
behind its source. Suppose the target fits after $T+1$ ticks but not after $T$, with $T$ at
least $k-1$. Translate the target by as many whole laps as the smaller of the head and hole
populations. It then fits after $T+1+nk$ ticks but not after $T+nk$. Since a finished fleet can
wait, this is an exact increment of the first feasible deadline, not just an asymptotic speed.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape clocks. The whole-lap minimum-time recurrence is local. Proved here. -/
theorem laps {k n T : ℕ} (pos : 0 < k) (hole : k < n) (large : k ≤ T + 1)
    (s a : ℤ → ℤ) (hs : roster k n s) (ha : roster k n a) (sa : ∀ i, s i ≤ a i)
    (first : fits k n (T + 1) s a) (late : ¬fits k n T s a) :
    let stop := fun i => a i + (n : ℤ) * min (k : ℤ) (n - k : ℤ)
    fits k n (T + 1 + n * k) s stop ∧ ¬fits k n (T + n * k) s stop := by
  let b:=min (k : ℤ) (n - k : ℤ)
  have bp : 0 ≤ b := by dsimp [b]; omega
  have repeats (u m : ℕ) (enough : k ≤ u + 1) :
      fits k n u s a ↔ fits k n (u + m * k) s (fun i => a i + (m : ℤ) * b) := by
    induction m with
    | zero => simp
    | succ m ih =>
      let tar:=fun i => a i + m * b
      have good : roster k n tar := by
        constructor
        · intro i; dsimp only [tar]; rw [ha.1]; ring
        · intro i; dsimp only [tar]; have z:=ha.2 i; omega
      have ahead i : s i ≤ tar i := (sa i).trans (le_add_of_nonneg_right
        (mul_nonneg (Int.natCast_nonneg m) bp))
      have next:=period pos hole (T:=u + m * k) (by omega) s tar hs good ahead
      have e : (fun i => tar i + b) = fun i => a i + (m.succ : ℤ) * b := by
        funext i; dsimp [tar]; ring
      change _ ↔ fits k n (u + m * k + k) s (fun i => tar i + b) at next
      rw [e] at next; simpa only [Nat.succ_mul,Nat.add_assoc] using ih.trans next
  exact ⟨(repeats (T + 1) n (by omega)).mp first,fun later => late ((repeats T n large).mpr later)⟩

end RingDeadline
