/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Relation.RelatesInSteps
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Log
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Converting between binary branching and a one-way certificate tape

The read head may stay for several steps. Guessing a new bit at each such step would implement
an inconsistent certificate. Instead, the reverse machine latches one bit until an advance and
counts the remaining cells so that the endmarker is neither early nor optional.
-/

@[expose] public section
namespace Cslib.Complexity.CertificateTape
open Relation

/-- **Binary-branching configuration interface.**
For a fixed ordinary input, each configuration returns a halting verdict or two possible next
configurations indexed by a choice bit; a missing successor rejects that choice. Finite spaces
of configurations include all work storage and ordinary input-head positions, not a history.

Source: Arora and Barak, 8 January 2007 web draft, §4.4.1, Definition 4.17 and Figure 4.4,
p. 86, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source characterizes NL using a one-way certificate. The binary configuration interface
is defined here. -/
abbrev Branching (C : Type) := C → Bool ⊕ (Bool → Option C)

/-- **Local reader of a certificate with a one-way head.**
Inspect the state and the current bit or endmarker. Return a verdict, or a new state and a flag
that advances the head if true and leaves it stationary otherwise. Moving right from the end
continues to read blank. A verdict does not require consuming the whole certificate.

Source: Arora and Barak, 8 January 2007 web draft, §4.4.1, Definition 4.17 and Figure 4.4,
p. 86, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source characterizes NL using a one-way certificate. The stay-or-advance reader is
defined here. -/
abbrev Reader (C : Type) := C → Option Bool → Bool ⊕ (C × Bool)
private def yes {C} (M : Branching C) (s : C) := match M s with | .inl v => v | .inr _ => false
private def arc {C} (M : Branching C) (s t : C) := match M s with
  | .inl _ => False | .inr f => ∃ b, f b = some t

/-- **Acceptance by some finite computation.**
A binary machine accepts from a given start if a finite sequence of legal branch choices ends at
a true halt. No all-paths halting hypothesis is imposed, and a loop alone is not an accepting run.

Source: Arora and Barak, 8 January 2007 web draft, §4.4.1, Definition 4.17 and Figure 4.4,
p. 86, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source characterizes NL using a one-way certificate. The finite accepting-path semantics
are defined here. -/
@[no_expose] def accepts {C} (M : Branching C) (s : C) :=
  ∃ t, ReflTransGen (arc M) s t ∧ yes M t = true

/-- **Execute a certificate reader with a transition budget.**
Only the unread suffix of the externally supplied certificate is visible. One transition costs
one tick whether it moves or stays. At the deadline an existing halt is honored; a live state
is rejected. The physical certificate is not counted among internal configurations.

Source: Arora and Barak, 8 January 2007 web draft, §4.4.1, Definition 4.17 and Figure 4.4,
p. 86, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source characterizes NL using a one-way certificate. The transition budget and endmarker
semantics for the finite tape are defined here. -/
def check {C} (V : Reader C) : ℕ → C → List Bool → Bool
  | 0,s,u => match V s u.head? with | .inl b => b | .inr _ => false
  | k+1,s,u => match V s u.head? with
    | .inl b => b
    | .inr (t,advance) => check V k t (if advance then u.tail else u)
private def win {C} (M : Branching C) : ℕ → C → Prop
  | 0,s => yes M s = true
  | k+1,s => match M s with
    | .inl v => v = true
    | .inr f => ∃ b t, f b = some t ∧ win M k t
private theorem win_path {C} (M : Branching C) (k : ℕ) (s : C) : win M k s ↔
    ∃ t j, j ≤ k ∧ RelatesInSteps (arc M) s t j ∧ yes M t = true := by
  induction k generalizing s with
  | zero => simp [win,RelatesInSteps.zero_iff]
  | succ k ih =>
    cases e : M s with
    | inl b =>
      simp only [win,e]; constructor
      · intro h; exact ⟨s,0,by omega,.refl _,by simpa [yes,e] using h⟩
      · rintro ⟨t,j,_,p,ok⟩; cases j with
        | zero => obtain rfl := p.zero; simpa [yes,e] using ok
        | succ j => obtain ⟨t,h,_⟩ := p.succ'; simp [arc,e] at h
    | inr f =>
      simp only [win,e]; constructor
      · rintro ⟨b,t,hb,h⟩; obtain ⟨u,j,le,p,ok⟩ := (ih t).mp h
        have first : arc M s t := by simpa [arc,e] using (show ∃ a, f a = some t from ⟨b,hb⟩)
        exact ⟨u,j+1,by omega,p.head s t u j first,ok⟩
      · rintro ⟨t,j,le,p,ok⟩; cases j with
        | zero => obtain rfl := p.zero; simp [yes,e] at ok
        | succ j =>
          obtain ⟨u,h,p⟩ := p.succ'
          obtain ⟨b,hb⟩ := (show ∃ b, f b = some u by simpa [arc,e] using h)
          exact ⟨b,u,hb,(ih u).mpr ⟨t,j,by omega,p,ok⟩⟩
private theorem finitely {C} [Fintype C] (M : Branching C) (s : C) :
    accepts M s ↔ win M (Fintype.card C) s := by
  rw [win_path]; constructor
  · rintro ⟨t,p,h⟩; obtain ⟨j,path,hj⟩ := p.relatesInSteps_lt_encard
    have ub := Set.encard_le_encard (Set.subset_univ {y | ReflTransGen (arc M) s y})
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card] at ub
    exact ⟨t,j,by exact_mod_cast (hj.trans_le ub).le,path,h⟩
  · rintro ⟨t,_,_,p,h⟩; exact ⟨t,p.reflTransGen,h⟩

/-- **Replace each nondeterministic branch by a certificate read.**
Keep the original configurations. At a fork read the current bit and move right to the selected
successor; a missing successor or a premature endmarker rejects. At a halt ignore unused bits.
Thus the verifier need not store the sequence of choices it has already consumed.

Source: Arora–Barak, joint 8 January 2007 web draft, §4.4.1, Definition 4.17, p. 86,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text identifies choices with a
read-once certificate; the bounded configuration interpreter is constructed here. -/
def asReader {C} (M : Branching C) : Reader C := fun s bit => match M s, bit with
  | .inl b,_ => .inl b
  | .inr f,some b => match f b with | none => .inl false | some t => .inr (t,true)
  | .inr _,none => .inl false
private theorem tape_win {C} (M : Branching C) (k p : ℕ) (s : C) (le : k ≤ p) :
    win M k s ↔ ∃ u : List Bool, u.length = p ∧ check (asReader M) k s u = true := by
  induction k generalizing p s with
  | zero => cases e : M s with
    | inl b =>
      have ex : ∃ u : List Bool, u.length = p := ⟨List.replicate p false,by simp⟩
      cases b <;> simp [win,yes,e,check,asReader,ex]
    | inr f =>
      simp only [win,yes,e,Bool.false_eq_true,false_iff]; rintro ⟨u,_,h⟩
      cases u with
      | nil => simp [check,asReader,e] at h
      | cons b u => cases eq : f b <;> simp [check,asReader,e,eq] at h
  | succ k ih =>
    cases e : M s with
    | inl b =>
      have ex : ∃ u : List Bool, u.length = p := ⟨List.replicate p false,by simp⟩
      cases b <;> simp [win,check,asReader,e,ex]
    | inr f => cases p with
      | zero => omega
      | succ p =>
        simp only [win,e]; constructor
        · rintro ⟨b,t,hb,ok⟩; obtain ⟨u,hu,h⟩ := (ih p t (by omega)).mp ok
          exact ⟨b::u,by simp [hu],by simpa [check,asReader,e,hb] using h⟩
        · rintro ⟨u,hu,h⟩; cases u with
          | nil => simp at hu
          | cons b u => cases hb : f b with
            | none => simp [check,asReader,e,hb] at h
            | some t =>
              exact ⟨b,t,hb,(ih p t (by omega)).mpr ⟨u,by simpa using hu,
                by simpa [check,asReader,e,hb] using h⟩⟩

/-- **A fixed-length read-once certificate suffices for every finite accepting computation.**
For $N$ possible configurations, acceptance with no a priori path bound is equivalent to a
certificate of exactly $N$ bits accepted within $N$ transitions. This permits unreachable
states and repeated configurations in an arbitrary original path. Completeness first removes
cycles and then pads the unused part of the certificate; no clock is assumed of every path.

Source: finite-configuration forward direction of Arora–Barak, 8 January 2007 joint draft,
§4.4.1, Definition 4.17, p. 86, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
source states the logarithmic-space class characterization, not this exact configuration count. -/
theorem certificate_iff {C} [Fintype C] (M : Branching C) (s : C) : accepts M s ↔
    ∃ u : List Bool, u.length = Fintype.card C ∧ check (asReader M) (Fintype.card C) s u = true :=
  (finitely M s).trans (tape_win M _ _ s le_rfl)

private def peek (left : ℕ) (b : Bool) : Option Bool := if left = 0 then none else some b
private def predF {p} (r : Fin (p + 1)) : Fin (p + 1) := ⟨r.val-1,by omega⟩
private def loaded {C p} (V : Reader C) (s : C) (r : Fin (p + 1)) (b : Bool) :
    Bool ⊕ (Bool → Option (Option (C × Fin (p + 1) × Bool))) :=
  match V s (peek r b) with
  | .inl v => .inl v
  | .inr (t,advance) => .inr fun choice => if advance then some (some (t,predF r,choice))
                        else some (some (t,r,b))

/-- **Simulate a read-once verifier by latching nondeterministic bits.**
For certificate length $p$, use a new start control, plus triples of verifier state, remaining
length in $0,\ldots,p$, and one bit. A stationary step must reuse that bit. A right step decrements
the remaining length (saturating at zero) and guesses the next bit; when zero remains, ignore
the latch and always supply the endmarker. An initial branch loads the first bit.

Source: reverse configuration construction for Arora–Barak, joint 8 January 2007 web draft,
§4.4.1, Definition 4.17, p. 86, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The endmarker counter explicitly enforces the exact witness length in the display. -/
@[no_expose] def guess {C} (V : Reader C) (p : ℕ) (start : C) :
    Branching (Option (C × Fin (p + 1) × Bool))
  | none => .inr (fun b => some (some (start,⟨p,by omega⟩,b)))
  | some (s,r,b) => loaded V s r b
private theorem match_word (m : ℕ) (b : Bool) :
    ∃ u : List Bool, u.length = m ∧ u.head? = peek m b := by
  cases m with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ m => exact ⟨b :: List.replicate m false,by simp,rfl⟩
private theorem latched {C} (V : Reader C) (p : ℕ) (s₀ s : C) (r : Fin (p + 1)) (b : Bool) (k : ℕ) :
    win (guess V p s₀) k (some (s,r,b)) ↔ ∃ u : List Bool, u.length = r.val ∧ u.head? = peek r b ∧
      check V k s u = true := by
  induction k generalizing s r b with
  | zero =>
    cases e : V s (peek r b) with
    | inl v =>
      simp only [win,yes,guess,loaded,e]; constructor
      · intro ok; obtain ⟨u,hu,head⟩ := match_word r b
        exact ⟨u,hu,head,by simpa [check,head,e] using ok⟩
      · rintro ⟨u,_,head,h⟩; simpa [check,head,e] using h
    | inr a =>
      rcases a with ⟨t,move⟩; simp only [win,yes,guess,loaded,e,Bool.false_eq_true,false_iff]
      rintro ⟨u,_,head,h⟩; simp [check,head,e] at h
  | succ k ih =>
    cases e : V s (peek r b) with
    | inl v =>
      simp only [win,guess,loaded,e]; constructor
      · intro ok; obtain ⟨u,hu,head⟩ := match_word r b
        exact ⟨u,hu,head,by simpa [check,head,e] using ok⟩
      · rintro ⟨u,_,head,h⟩; simpa [check,head,e] using h
    | inr a =>
      rcases a with ⟨t,move⟩; cases move
      · simp only [win,guess,loaded,e,Bool.false_eq_true,↓reduceIte,Option.some.injEq,
          exists_eq_left',exists_const]
        rw [ih]; apply exists_congr; intro u; apply and_congr_right; intro _
        apply and_congr_right; intro h
        simp [check,h,e]
      · simp only [win,guess,loaded,e,ite_true,Option.some.injEq,exists_eq_left']; constructor
        · rintro ⟨c,hc⟩; obtain ⟨tail,sz,hd,ok⟩ := (ih t (predF r) c).mp hc
          by_cases empty : r.val = 0
          · have et : tail = [] := List.length_eq_zero_iff.mp (by simpa [predF,empty] using sz)
            subst tail; have ee : V s none = .inr (t,true) := by simpa [peek,empty] using e
            exact ⟨[],by simp [empty],by simp [peek,empty],by simpa [check,ee] using ok⟩
          · simp [peek,empty] at e
            refine ⟨b::tail,by simp [predF] at sz; simp; omega,by simp [peek,empty],?_⟩
            simpa [check,e] using ok
        · rintro ⟨u,sz,hd,ok⟩; cases u with
          | nil =>
            have er : r.val = 0 := sz.symm; simp [peek,er] at e
            refine ⟨false,(ih t _ false).mpr ⟨[],by simp [predF,er],by simp [peek,predF,er],?_⟩⟩
            simpa [check,e] using ok
          | cons a u =>
            have er : r.val ≠ 0 := by simp at sz; omega
            have ab : a = b := by simpa [peek,er] using hd
            subst a; simp [peek,er] at e
            refine ⟨u.headD false,(ih t _ _).mpr ⟨u,by simp [predF]; simp at sz; omega,?_,?_⟩⟩
            · cases u <;> simp [peek,predF] at * <;> omega
            · simpa [check,e] using ok

/-- **Exact-length tape existence is equivalent to online nondeterministic guessing.**
From the new start, an accepting finite computation exists precisely when a reader accepts
some externally fixed certificate of exactly $p$ bits in finitely many transitions. Arbitrary
runs may stay on the same cell, stop before exhausting the tape, or visit blank repeatedly.
The new start takes one extra transition; guessing does not duplicate or store the prefix.

Source: finite-configuration reverse direction of Arora–Barak, joint 8 January 2007 draft,
§4.4.1, Definition 4.17, p. 86, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The proof enforces a single consistent tape even across stationary verifier steps. -/
theorem guess_iff {C} (V : Reader C) (p : ℕ) (s : C) : accepts (guess V p s) none ↔
    ∃ u : List Bool, u.length = p ∧ ∃ k, check V k s u = true := by
  have bounded (k) : win (guess V p s) (k+1) none ↔
      ∃ u : List Bool, u.length = p ∧ check V k s u = true := by
    simp only [win,guess,Option.some.injEq,exists_eq_left']; constructor
    · rintro ⟨b,h⟩; obtain ⟨u,sz,_,ok⟩ := (latched V p s s _ b k).mp h; exact ⟨u,sz,ok⟩
    · rintro ⟨u,sz,ok⟩; refine ⟨u.headD false,(latched V p s s _ _ k).mpr ⟨u,sz,?_,ok⟩⟩
      subst p; cases u <;> simp [peek]
  constructor
  · rintro ⟨t,reach,ok⟩; obtain ⟨j,path⟩ := reach.relatesInSteps
    have h := (win_path _ (j+1) _).mpr ⟨t,j,by omega,path,ok⟩
    obtain ⟨u,sz,pass⟩ := (bounded j).mp h; exact ⟨u,sz,j,pass⟩
  · rintro ⟨u,sz,k,pass⟩; obtain ⟨t,j,_,path,ok⟩ :=
      (win_path ..).mp ((bounded k).mpr ⟨u,sz,pass⟩)
    exact ⟨t,path.reflTransGen,ok⟩

/-- **Configuration-space accounting for the one-way certificate simulation.**
For $N$ reader configurations and $p$ certificate bits the guessing machine has exactly
$1+2N(p+1)$ possible control, latch and counter combinations. If $N\le(n+2)^a$ and
$p+1\le(n+2)^b$ for ordinary input length $n$, that many configurations fit in
$2+(a+b)\lceil\log_2(n+2)\rceil$ address bits. This charges the tape position even when
the certificate is polynomially longer than logarithmic work storage.

Source: explicit configuration bound for Arora–Barak, joint 8 January 2007 web draft, §4.4.1,
Definition 4.17, p. 86, <https://theory.cs.princeton.edu/complexity/book.pdf>. This is a
configuration-interface simulation, not an identification with a canonical multi-tape TM class. -/
theorem state_budget (C : Type) [Fintype C] (p n a b : ℕ) (hc : Fintype.card C ≤ (n + 2) ^ a)
    (hp : p + 1 ≤ (n + 2) ^ b) :
    Fintype.card (Option (C × Fin (p + 1) × Bool)) = 1 + 2*Fintype.card C*(p+1) ∧
    Fintype.card (Option (C × Fin (p + 1) × Bool)) ≤ 2^(2+(a+b)*Nat.clog 2 (n+2)) := by
  have eq : Fintype.card (Option (C × Fin (p + 1) × Bool)) = 1+2*Fintype.card C*(p+1) := by
    simp [Fintype.card_prod]; ring
  refine ⟨eq,?_⟩; rw [eq]; let L := Nat.clog 2 (n+2)
  have power := Nat.mul_le_mul hc hp; rw [←pow_add] at power
  have h := power.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1<2) (n+2)) (a+b))
  change _ ≤ 2^(2+(a+b)*L)
  rw [pow_add,Nat.mul_comm (a+b) L,pow_mul]; change _ ≤ 4*(2^L)^(a+b)
  have pos : 1 ≤ (2^L)^(a+b) := Nat.one_le_pow _ _ Nat.one_le_two_pow
  change _ ≤ (2^L)^(a+b) at h; nlinarith

end Cslib.Complexity.CertificateTape
