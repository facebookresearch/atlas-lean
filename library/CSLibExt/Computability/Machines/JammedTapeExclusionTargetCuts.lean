/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-! # Suppressed one-way opportunities on an exclusion tape -/

@[expose] public section
namespace TapeJam

/-- **A cumulative tape has a zero origin and a zero-or-one increment at every site.**
The value at cut $i$ counts marks strictly before site $i$. Every increment
is an actual empty or occupied cell. A finite tape can be extended by empty
cells; all operations below affect only the two named neighboring sites.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies a line of tape cells. The mark register is local. Defined here. -/
def tape (h : ℕ → ℤ) := h 0=0 ∧ ∀ i,h i ≤ h (i+1) ∧ h (i+1) ≤ h i+1

private def move (s : ℕ) (h : ℕ → ℤ) (i : ℕ) :=
  if i=s+1 then max (h s) (h (s+1+1)-1) else h i

/-- **One eager opportunity moves a mark only into an empty right neighbor.**
Given a cumulative binary tape and an opportunity at site $s$, the middle
cut drops by one exactly when $s$ is occupied and $s+1$ is empty. All
other cuts stay fixed, and the resulting profile again describes a binary
tape. No mark moves through another mark.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies nearest-neighbor moves. The exclusion update is local. Proved here. -/
theorem legal (s : ℕ) (h : ℕ → ℤ) (ok : tape h) :
    let g:=fun i => if i=s+1 then max (h s) (h (s+1+1)-1) else h i
    tape g ∧ g (s+1)=(if h (s+1)=h s+1 ∧ h (s+1+1)=h (s+1) then h (s+1)-1 else h (s+1)) ∧
      ∀ i,i≠s+1 → g i=h i := by
  intro g; have a:=ok.2 s; have b:=ok.2 (s+1)
  have mid : g (s+1)=(if h (s+1)=h s+1 ∧ h (s+1+1)=h (s+1) then h (s+1)-1 else h (s+1)) := by
    simp only [g, ite_eq_left rfl]; split_ifs <;> omega
  refine ⟨⟨by simpa [g] using ok.1,?_⟩,mid,fun i e => by simp [g,e]⟩
  intro i; have z:=ok.2 i; by_cases eq : i=s+1
  · subst i; rw [mid]; simp only [g]; split_ifs <;> omega
  · by_cases k : i=s
    · subst i; rw [mid]; dsimp [g]; split_ifs <;> omega
    · simpa [g,eq,k] using z

private def clamp (t h : ℕ → ℤ) (i : ℕ) := max (t i) (h i)
private theorem commute (s : ℕ) (t h : ℕ → ℤ) (ok : tape t) :
    clamp t (move s (clamp t h))=clamp t (move s h) := by
  funext i; have l:=ok.2 s; have r:=ok.2 (s+1)
  by_cases e : i=s+1
  · subst i
    simp only [clamp, move, ↓reduceIte]
    omega
  · simp [clamp, move, e]

private theorem below (s : ℕ) (h : ℕ → ℤ) (t : tape h) i : move s h i ≤ h i := by
  unfold move; split_ifs with e; · subst i; have a:=t.2 s; have b:=t.2 (s+1); omega
  rfl

/-- **A recorded opportunity says which boundary was offered and whether its reply was jammed.**
Read the list with the most recent tick first. On an available opportunity,
a policy may elect to make the exclusion move or stay put. On a jammed tick
it must stay put. The empty record starts on the given initial tape.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies timed tape updates. The available-motion relation is local. Defined here. -/
inductive Play (initial : ℕ → ℤ) : List (ℕ × Bool) → (ℕ → ℤ) → Prop where
  | start : Play initial [] initial
  | skip {rest h} (s : ℕ) (jam : Bool) : Play initial rest h → Play initial ((s,jam)::rest) h
  | slide {rest h} (s : ℕ) : Play initial rest h →
      Play initial ((s,false)::rest) (fun i => if i=s+1 then max (h s) (h (s+1+1)-1) else h i)

private def run (h : ℕ → ℤ) : List (ℕ × Bool) → ℕ → ℤ
  | [] => h
  | (s,j)::r => if j then run h r else move s (run h r)

private theorem least {h g} (ok : tape h) {r} (p : Play h r g) : tape g ∧ ∀ i,run h r i ≤ g i := by
  induction p with
  | start => exact ⟨ok,fun _ => le_rfl⟩
  | @skip r H s j _ ih =>
    refine ⟨ih.1,fun i => ?_⟩; cases j with
    | true => exact ih.2 i
    | false =>
      change move s (run h r) i ≤ H i
      have le : move s (run h r) i ≤ move s H i := by
        dsimp [move]; split_ifs; · exact max_le_max (ih.2 _) (sub_le_sub_right (ih.2 _) 1)
        exact ih.2 _
      exact le.trans (below s H ih.1 i)
  | @slide r H s _ ih =>
    refine ⟨(legal s H ih.1).1,fun i => ?_⟩; change move s (run h r) i ≤ move s H i
    dsimp [move]; split_ifs; · exact max_le_max (ih.2 _) (sub_le_sub_right (ih.2 _) 1)
    exact ih.2 _

private theorem policy (h t : ℕ → ℤ) (start : ∀ i, t i ≤ h i) (ht : tape h) (tt : tape t) (r) :
    Play h r (clamp t (run h r)) := by
  induction r with
  | nil =>
    have e : clamp t h=h := funext (fun i => max_eq_right (start i))
    rw [show run h []=h by rfl,e]; exact .start
  | cons pair r ih =>
    obtain ⟨s,j⟩:=pair; cases j with
    | true => exact .skip s true ih
    | false =>
      let old:=clamp t (run h r); have good:= (least ht ih).1
      have eq : clamp t (run h ((s,false)::r))=clamp t (move s old) := (commute s t _ tt).symm
      rw [eq]; have prior i : t i ≤ old i := le_max_left ..
      by_cases e : t (s+1) ≤ move s old (s+1)
      · have x : clamp t (move s old)=move s old := by
          funext i; apply max_eq_right; by_cases k : i=s+1; · exact k ▸ e
          simpa [move,k] using prior i
        rw [x]; exact .slide s ih
      · have x : clamp t (move s old)=old := by
          funext i; by_cases k : i=s+1
          · subst i; have z:=(legal s old good).2.1; change move s old (s+1)=_ at z
            have low:=prior (s+1); dsimp only [clamp]; split_ifs at z <;> omega
          · exact (show max (t i) (move s old i)=old i by simp [move,k,max_eq_right (prior i)])
        rw [x]; exact .skip s false ih

/-- **A jam ledger charges the price of each suppressed opportunity once.**
The input list gives a boundary and a natural suppression price per tick,
most recent first. A jam pattern either leaves the opportunity available or
suppresses it at its price. The output is the actual record and its exact
total price, including possible zero-price suppressions.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape steps. This priced opportunity model is local. Defined here. -/
inductive Ledger : List (ℕ × ℕ) → List (ℕ × Bool) → ℕ → Prop where
  | start : Ledger [] [] 0
  | clear {r m p} (s c : ℕ) : Ledger r m p → Ledger ((s,c)::r) ((s,false)::m) p
  | jam {r m p} (s c : ℕ) : Ledger r m p → Ledger ((s,c)::r) ((s,true)::m) (p+c)

/-- **A blocking path follows one cut backward in space and time.**
At the middle cut of a tick offered at site $s$, the two ordinary predecessor
cuts are $s$ and $s+1+1$; the latter permits one extra unit of prefix mass.
Staying at that middle cut costs the price of jamming that tick. Other cuts
stay fixed at zero cost. At the initial time a path succeeds as an
obstruction if the initial mass exceeds its final bound. The natural budget
is exclusive: a path's jam price must be strictly smaller.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies neighboring tape positions. The priced cut-path register is local. Defined here. -/
def blocked (h : ℕ → ℤ) : List (ℕ × ℕ) → ℕ → ℤ → ℕ → Prop
  | [],i,z,B => 0 < B ∧ z < h i
  | (s,c)::r,i,z,B => if i=s+1 then blocked h r s z B ∨ blocked h r (s+1+1) (z+1) B ∨
      (c < B ∧ blocked h r i z (B-c)) else blocked h r i z B

private theorem path (h : ℕ → ℤ) (r) (i : ℕ) (z : ℤ) (B : ℕ) :
    blocked h r i z B ↔ ∃ m p,Ledger r m p ∧ p < B ∧ z < run h m i := by
  induction r generalizing i z B with
  | nil => constructor
           · rintro ⟨p,x⟩; exact ⟨[],0,.start,p,x⟩
           · rintro ⟨m,p,l,c,x⟩; cases l; exact ⟨c,x⟩
  | cons pair r ih =>
    obtain ⟨s,c⟩:=pair; by_cases eq : i=s+1
    · subst i; rw [blocked,ite_eq_left rfl,ih,ih,ih]; constructor
      · rintro (⟨m,p,l,ch,x⟩|⟨m,p,l,ch,x⟩|⟨cb,m,p,l,ch,x⟩)
        · exact ⟨_,p,.clear s c l,ch,by simp [run,move]; omega⟩
        · exact ⟨_,p,.clear s c l,ch,by simp [run,move]; omega⟩
        · exact ⟨_,p+c,.jam s c l,by omega,x⟩
      · rintro ⟨m,p,l,ch,x⟩; cases l with
        | clear _ _ l => rcases (show _ ∨ _ by simpa [run,move] using x) with a|a
                         · exact Or.inl ⟨_,_,l,ch,a⟩
                         · exact Or.inr (.inl ⟨_,_,l,ch,by omega⟩)
        | jam _ _ l => exact Or.inr (.inr ⟨by omega,_,_,l,by omega,x⟩)
    · rw [blocked,ite_eq_right eq,ih]; constructor
      · rintro ⟨m,p,l,ch,x⟩; exact ⟨_,p,.clear s c l,ch,by simpa [run,move,eq] using x⟩
      · rintro ⟨m,p,l,ch,x⟩; cases l with
        | clear _ _ l => exact ⟨_,_,l,ch,by simpa [run,move,eq] using x⟩
        | jam _ _ l => exact ⟨_,_,l,by omega,x⟩

/-- **An exact tape target survives all affordable jams iff no cut has a blocking path.**
The initial and target profiles are cumulative binary tapes, and the target
prefix mass is no larger than the initial mass at any cut. Each tick names
one possible rightward swap with a natural cost for suppressing it. For an
exclusive jam budget $B$, every admitted record permits reaching the exact
target if and only if no final cut has a priced blocking path. Prices may
be zero; with budget zero no complete record is affordable.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape motion. The robust target criterion is local. Proved here. -/
theorem steering (h t : ℕ → ℤ) (ht : tape h) (tt : tape t) (start : ∀ i, t i ≤ h i) (r) (B : ℕ) :
    (∀ m p,Ledger r m p → p < B → Play h m t) ↔ ∀ i,¬blocked h r i (t i) B := by
  constructor
  · intro all i b; obtain ⟨m,p,l,ch,x⟩:=(path ..).mp b
    exact (x.not_ge ((least ht (all m p l ch)).2 i))
  · intro no m p l ch; have e : clamp t (run h m)=t := by
      funext i; apply max_eq_left; by_contra! lt; exact no i ((path ..).mpr ⟨m,p,l,ch,lt⟩)
    rw [←e]; exact policy h t start ht tt m


/-- **The causal tape policy stops a rightward move at the target prefix count.**
Start at the given profile. Read the record in chronological order, with
the newest tick at the front of the list. A suppressed opportunity leaves
the tape still. At any other tick the policy updates its middle cut but
never below the target amount there. It does not inspect later ticks or
the prices of the jams.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies local tape steps. The target-constrained policy is local. Defined here. -/
def guarded (h t : ℕ → ℤ) : List (ℕ × Bool) → ℕ → ℤ
  | [],i => h i
  | (s,j)::m,i => if !j && i=s+1 then
      max (t i) (max (guarded h t m s) (guarded h t m (s+1+1)-1)) else guarded h t m i

private theorem guarded_eq (h t : ℕ → ℤ) (tt : tape t) (start : ∀ i, t i ≤ h i) (l) :
    guarded h t l = clamp t (run h l) := by
  induction l with
  | nil => exact funext (fun i => (max_eq_right (start i)).symm)
  | cons pair m ih =>
    obtain ⟨s,j⟩:=pair; cases j with
    | true => simpa [guarded,run] using ih
    | false =>
      change guarded h t ((s,false)::m)=clamp t (move s (run h m))
      rw [←commute s t (run h m) tt]; funext i; by_cases e : i=s+1
      · subst i; simp [guarded,ih,move,clamp]
      · simp [guarded,e,ih,move,clamp]

/-- **One causal policy reaches the target on every affordable record or a priced path defeats it.**
The initial and target profiles are cumulative binary tapes with target
counts below the initial counts at all cuts. Under the posted natural
suppression prices and exclusive budget, the guarded policy is a legal
play after every availability history. It attains the exact target for all
affordable complete records exactly when every terminal cut lacks a blocking
path. The policy is the same for all records, including ones sharing only
a prefix; no choice of a future-dependent play is required.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape motion. The single-policy attainment criterion is local. Proved here. -/
theorem causal (h t : ℕ → ℤ) (ht : tape h) (tt : tape t) (start : ∀ i, t i ≤ h i) (r) (B : ℕ) :
    (∀ m, Play h m (guarded h t m)) ∧ ((∀ m p, Ledger r m p → p < B → guarded h t m=t) ↔
      ∀ i, ¬blocked h r i (t i) B) := by
  have play m : Play h m (guarded h t m) := by
    rw [guarded_eq h t tt start]; exact policy h t start ht tt m
  refine ⟨play,?_,?_⟩
  · intro win; apply (steering h t ht tt start r B).mp
    intro m p l ch; rw [←win m p l ch]; exact play m
  · intro no m p l ch; rw [guarded_eq h t tt start]; funext i; apply max_eq_left
    by_contra! x; exact no i ((path ..).mpr ⟨m,p,l,ch,x⟩)

end TapeJam
