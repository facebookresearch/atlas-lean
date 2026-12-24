/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic

/-! # Observed stride products of a periodic reversible clock -/

@[expose] public section
namespace StrideReturn
variable {G : Type*} [Group G]

/-- **A block multiplies the successive actions of a reversible machine in chronological order.**
At nonnegative phase $i$, compose the next $k$ group actions; the last
action multiplies on the left, and an empty block has identity action.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic transitions. The timed group register is local. Defined here. -/
def walk (a : ℕ → G) (i : ℕ) : ℕ → G
  | 0 => 1
  | k + 1 => a (i + k) * walk a i k

private theorem append (a : ℕ → G) (i r s : ℕ) :
    walk a i (r + s) = walk a (i + r) s * walk a i r := by
  induction s with
  | zero => simp [walk]
  | succ s ih =>
    change a (i + (r + s)) * walk a i (r + s) = (a ((i + r) + s) * walk a (i + r) s) * walk a i r
    rw [ih,Nat.add_assoc,mul_assoc]

private theorem repeats (a : ℕ → G) (n : ℕ) (period : ∀ i, a (i + n) = a i) (i k : ℕ) :
    walk a (i + n) k = walk a i k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [walk,ih]; rw [show i + n + k = i + k + n by omega,period]

private theorem laps (a : ℕ → G) (n : ℕ) (period : ∀ i, a (i + n) = a i) (i k : ℕ) :
    walk a i (n * k) = (walk a i n)^k := by
  induction k generalizing i with
  | zero => simp [walk]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm (n * k),append,ih,repeats a n period,pow_succ]

private theorem phaseLap (a : ℕ → G) (n i : ℕ) (period : ∀ i, a (i + n) = a i) :
    walk a i n = walk a 0 i * walk a 0 n * (walk a 0 i)⁻¹ := by
  have left:=append a 0 i n; have right:=append a 0 n i
  rw [Nat.zero_add] at left right
  have shift:=repeats a n period 0 i
  rw [Nat.zero_add] at shift; rw [shift,Nat.add_comm n i,left] at right
  rw [←right]; group

/-- **A stride-cycle read multiplies transition reports at equally spaced phases.**
For observations in a group, start at phase $i$ and advance by $k$ between
reads. The latest factor is on the left. Zero reports give the identity.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies letter actions. The sampled product is local. Defined here. -/
def sweep (B : ℕ → G) (k i : ℕ) : ℕ → G
  | 0 => 1
  | j + 1 => B (i + j * k) * sweep B k i j

private theorem concat (a : ℕ → G) (k i j : ℕ) :
    sweep (fun t => walk a t k) k i j = walk a i (j * k) := by
  induction j with
  | zero => simp [sweep,walk]
  | succ j ih => rw [sweep,ih,Nat.succ_mul,append]

/-- **Returns across equally many physical laps are conjugate even on different stride cycles.**
A group-valued clock has period $n$. From phase $i$, take $l$ blocks of
width $k$, with $lk = nq$. Their product is the $q$-th power of the phase-zero
lap, conjugated by the ordered prefix to $i$. No commutativity is assumed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic transitions. The sampled-lap obstruction is local. Proved here. -/
theorem obstruction (a : ℕ → G) (n : ℕ) (period : ∀ i, a (i + n) = a i)
    (k l q : ℕ) (wind : l * k = n * q) (i : ℕ) :
    sweep (fun t => walk a t k) k i l =
      walk a 0 i * (walk a 0 n)^q * (walk a 0 i)⁻¹ := by
  rw [concat,wind,laps a n period,phaseLap a n i period]
  clear wind
  induction q with
  | zero => simp
  | succ q ih => rw [pow_succ,ih,pow_succ]; group

private def frame (obs : ℕ → G) (cost : ℕ → ℕ) (root seed : G) : ℕ → G
  | 0 => seed
  | j + 1 => obs j * frame obs cost root seed j * (root^(cost j))⁻¹

/-- **The winding register adds the seam counts along the observed steps.**
Each of the first $j$ positions has a prescribed natural crossing count; the
register returns their sum, starting at zero before the first step.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies transition streams. The crossing register is local. Defined here. -/
def winding (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => winding c j + c j

private theorem frameLaw (obs : ℕ → G) (c : ℕ → ℕ) (R seed : G) (j : ℕ) :
    frame obs c R seed j * R^(winding c j) = walk obs 0 j * seed := by
  induction j with
  | zero => simp [frame,winding,walk]
  | succ j ih =>
    simp only [frame,winding,walk,Nat.zero_add]; rw [Nat.add_comm (winding c j),pow_add]
    calc
      _ = obs j * (frame obs c R seed j * R ^ winding c j) := by group
      _ = _ := by rw [ih,mul_assoc]

private theorem cycleClosure (obs : ℕ → G) (c : ℕ → ℕ) (R seed : G) (l : ℕ) :
    frame obs c R seed l = seed ↔ walk obs 0 l = seed * R ^ winding c l * seed⁻¹ := by
  have law:=frameLaw obs c R seed l
  constructor
  · intro closed; rw [closed] at law; rw [law]; group
  · intro conj; rw [conj] at law; apply mul_right_cancel (b := R ^ winding c l)
    calc
      _ = _ := law
      _ = _ := by group

private def chart (n : ℕ) (P : ℕ → G) (R : G) (t : ℕ) := P (t % n) * R^(t / n)

private theorem advance {n : ℕ} (hn : 0 < n) (P : ℕ → G) (R : G) (t : ℕ) :
    chart n P R (t + n) = chart n P R t * R := by
  simp [chart, Nat.add_div_right _ hn, pow_succ, mul_assoc]

private theorem periodicPrefix (a : ℕ → G) (n : ℕ)
    (per : ∀ i, a (i + n) = a i) (t : ℕ) :
    walk a 0 t = chart n (walk a 0) (walk a 0 n) t := by
  unfold chart
  have e : t % n + n * (t / n) = t := Nat.mod_add_div ..
  calc
    walk a 0 t = walk a 0 (n * (t / n) + t % n) := by congr 1; omega
    _ = walk a (n * (t / n)) (t % n) * walk a 0 (n * (t / n)) := by simp only [append,Nat.zero_add]
    _ = _ := by
      have atLap (j m : ℕ) : walk a (n * j) m = walk a 0 m := by
        induction j with
        | zero => simp
        | succ j ih => rw [Nat.mul_succ,repeats a n per,ih]
      rw [atLap,laps a n per]

private theorem telescope (F : ℕ → G) (i d : ℕ) :
    walk (fun t => F (t + 1) * (F t)⁻¹) i d = F (i + d) * (F i)⁻¹ := by
  induction d with
  | zero => simp [walk]
  | succ d ih => simp only [walk,ih,Nat.add_succ]; group

/-- **Periodic one-tick fits are exactly the seam-frame fits of the stride observations.**
The period $n$ is positive and the stride $k$ can span several laps. The
observations give a group element at each phase below $n$, with later actions
multiplying on the left. There is a periodic transition table yielding every
observed product exactly when some group element serves as a common lap
action and the frames at the two ends of each observed block transport its
corresponding lap power. No relation between $k$ and $n$ is assumed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic transitions. The reversible stride experiment is local. Proved here. -/
theorem charts (n k : ℕ) (hn : 0 < n) (B : ℕ → G) :
    (∃ a : ℕ → G, (∀ i, a (i + n) = a i) ∧ ∀ i < n, walk a i k = B i) ↔
    ∃ R : G, ∃ P : ℕ → G, ∀ i < n, B i = P ((i + k) % n) * R^((i + k) / n) * (P i)⁻¹ := by
  constructor
  · rintro ⟨a,per,data⟩; refine ⟨walk a 0 n,walk a 0,?_⟩; intro i hi
    rw [←data i hi]; have h:=append a 0 i k; rw [Nat.zero_add] at h
    have eq:=periodicPrefix a n per (i + k); unfold chart at eq; rw [←eq,h]; group
  · rintro ⟨R,P,eq⟩; let F:=chart n P R
    refine ⟨fun t => F (t + 1) * (F t)⁻¹,?_,?_⟩
    · intro i; change chart n P R (i + n + 1) * (chart n P R (i + n))⁻¹ = _
      rw [show i + n + 1 = i + 1 + n by omega,advance hn,advance hn]; dsimp only [F]; group
    · intro i hi; rw [telescope,eq i hi]; simp [F,chart,Nat.mod_eq_of_lt hi,Nat.div_eq_of_lt hi]

/-- **The stride cycles must all close around powers of one common physical return.**
The phase ring has positive size $n$. Its known step of $k$ phases is listed
as disjoint, nonempty cyclic rows covering each phase once, with the stated
successor check. At a step starting at phase $i$ its seam count is the integer
quotient of $i + k$ by $n$. An observed group table is the stride product of a
single periodic reversible clock exactly when one lap element works for all
rows: each row's ordered product is conjugate to its power with exponent
the total seam count of that row. Conjugating frames may differ between
rows; frames and the lap element need not commute.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic letter actions. The common-root test is local. Proved here. -/
theorem cycles {C : Type*} (n k : ℕ) (hn : 0 < n) (L : C → ℕ) (hl : ∀ c, 0 < L c)
    (phase : ((c : C) × Fin (L c)) ≃ Fin n) (B : ℕ → G) :
    let i := fun c j => (phase ⟨c,⟨j % L c,Nat.mod_lt _ (hl _)⟩⟩).val
    (∀ c j, j < L c → (i c j + k) % n = i c (j + 1)) →
    ((∃ a : ℕ → G, (∀ j, a (j + n) = a j) ∧ ∀ j < n, walk a j k = B j) ↔
      ∃ R : G, ∀ c, ∃ seed : G, walk (fun j => B (i c j)) 0 (L c) =
        seed * R^(winding (fun j => (i c j + k) / n) (L c)) * seed⁻¹) := by
  classical
  intro i next; rw [charts n k hn]; let obs:=fun c j => B (i c j)
  let cost:=fun c j => (i c j + k) / n
  have wrap (c : C) : i c (L c) = i c 0 := by simp [i]
  constructor
  · rintro ⟨R,P,eq⟩; refine ⟨R,fun c => ⟨P (i c 0),?_⟩⟩
    have calcFrame (j : ℕ) (le : j ≤ L c) :
        frame (obs c) (cost c) R (P (i c 0)) j = P (i c j) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [frame,ih (by omega)]; dsimp only [obs,cost]; have bound : i c j < n := (phase _).isLt
        rw [eq _ bound,next c j (by omega)]
        group
    apply (cycleClosure (obs c) (cost c) R _ _).mp
    rw [calcFrame _ le_rfl,wrap]
  · rintro ⟨R,roots⟩; choose seed close using roots
    let F:=fun c => frame (obs c) (cost c) R (seed c)
    let P:=fun j : ℕ => let d:=phase.symm ⟨j % n,Nat.mod_lt _ hn⟩; F d.1 d.2.val
    have localRead (c j) : P (i c j) = F c (j % L c) := by
      let a : Fin n := phase ⟨c,⟨j % L c,Nat.mod_lt _ (hl _)⟩⟩
      have e : (⟨i c j % n,Nat.mod_lt _ hn⟩ : Fin n)=a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      let d : (c : C) × Fin (L c) := ⟨c,⟨j % L c,Nat.mod_lt _ (hl _)⟩⟩
      have q : phase.symm ⟨i c j % n,Nat.mod_lt _ hn⟩ = d :=
        (congrArg phase.symm e).trans (phase.symm_apply_apply d)
      exact congrArg (fun u : (c : C) × Fin (L c) => F u.1 u.2.val) q
    have closed (c) : F c (L c) = F c 0 := (cycleClosure (obs c) (cost c) R _ _).mpr (close c)
    refine ⟨R,P,?_⟩; intro j hj
    let d:=phase.symm ⟨j,hj⟩; let c:=d.1; let v:=d.2.val
    have hv : v < L c := d.2.isLt
    have entry : i c v = j := by
      have e : (⟨v % L c,Nat.mod_lt _ (hl _)⟩ : Fin (L c))=d.2 := Fin.ext (Nat.mod_eq_of_lt hv)
      change (phase ⟨c,⟨v % L c,Nat.mod_lt _ (hl _)⟩⟩).val=j
      rw [e]; exact congrArg Fin.val (phase.apply_symm_apply ⟨j,hj⟩)
    rw [←entry,next _ _ hv,localRead,localRead,Nat.mod_eq_of_lt hv]
    have closeStep : F c ((v + 1) % L c) = F c (v + 1) := by
      by_cases e : v + 1 = L c
      · rw [e,Nat.mod_self,closed]
      · rw [Nat.mod_eq_of_lt (by omega)]
    rw [closeStep]
    change B (i c v) = (obs c v * F c v * (R^(cost c v))⁻¹) * R^(cost c v) * (F c v)⁻¹
    dsimp only [obs]; group

end StrideReturn
