/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Unary stages of delayed nondeterministic diagonalization

In the interior of each stage, run a branch at the next unary length for at most $(n+1)^2$
transitions, accepting on timeout. At its final length there is room to inspect *both*
subtrees of every branch at the first length $a+1$ for at most $(a+1)^2$ transitions, counting
a timeout as rejection, and negate their disjunction. These bounded verdicts are guaranteed to
copy and complement ordinary acceptance when every branch halts within the bound (the
`settled` hypotheses of `stage_equations`). No pointwise nondeterministic complementation is
assumed. A
bounded search selects the stage without constructing enormous future endpoints on short
inputs.
-/

@[expose] public section
namespace Cslib.Complexity.DelayedDiagonal

/-- **A binary-branching configuration directory on unary inputs.**
For input $1^n$ give an initial configuration. Inspection of a configuration halts with a
Boolean or supplies its two successors. The state type need not be finite; a lookup is one
charged inspection, not a claim about the bit-time of an interpreter for arbitrary directories.

Source: Arora and Barak, 8 January 2007 web draft, §3.3, proof of Theorem 3.3, pp. 67–68,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source simulates nondeterministic machines at unary lengths in successive stages. The
binary directory on unary inputs is defined here. -/
structure Machine (C : Type) where
  initial : ℕ → C
  inspect : C → Bool ⊕ (C × C)

/-- **Ordinary nondeterministic acceptance without an external clock.**
A configuration accepts if a finite path ends in a true halt. For a branching configuration,
either successor can supply that path. A live loop alone never certifies acceptance.

Source: Arora and Barak, 8 January 2007 web draft, §3.3, proof of Theorem 3.3, pp. 67–68,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source simulates nondeterministic machines at unary lengths in successive stages. Finite
accepting-path semantics in the directory model are defined here. -/
inductive Accepts {C} (M : Machine C) : C → Prop
  | halt {s} (h : M.inspect s = .inl true) : Accepts M s
  | left {s l r} (h : M.inspect s = .inr (l,r)) (p : Accepts M l) : Accepts M s
  | right {s l r} (h : M.inspect s = .inr (l,r)) (p : Accepts M r) : Accepts M s

/-- **All branches terminate within a transition budget.**
At zero fuel a halt is allowed but a further transition is not. With positive fuel, a halt
still suffices; at a fork both continuations must satisfy the smaller budget. In particular
this is not a bound only on a single favorable witness path.

Source: Arora and Barak, 8 January 2007 web draft, §3.3, proof of Theorem 3.3, pp. 67–68,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source simulates nondeterministic machines at unary lengths in successive stages. The
condition on all branches and its transition budget are defined here. -/
def settled {C} (M : Machine C) : ℕ → C → Prop
  | 0,s => (M.inspect s).isLeft
  | k+1,s => match M.inspect s with
    | .inl _ => True | .inr (l,r) => settled M k l ∧ settled M k r
private def path {C} (M : Machine C) (timeout : Bool) : ℕ → C → List Bool → Bool × ℕ
  | 0,s,_ => (match M.inspect s with | .inl b => b | .inr _ => timeout,1)
  | k+1,s,w => match M.inspect s with
    | .inl b => (b,1)
    | .inr (l,r) => let a := path M timeout k (if w.headD false then r else l) w.tail; (a.1,a.2+1)
private def sweep {C} (M : Machine C) (timeout : Bool) : ℕ → C → Bool × ℕ
  | 0,s => (match M.inspect s with | .inl b => b | .inr _ => timeout,1)
  | k+1,s => match M.inspect s with
    | .inl b => (b,1)
    | .inr (l,r) => let a := sweep M timeout k l; let b := sweep M timeout k r
                    (a.1 || b.1,1+a.2+b.2)
private theorem path_cost {C} (M : Machine C) (b k s w) : (path M b k s w).2 ≤ k+1 := by
  induction k generalizing s w with
  | zero => rfl
  | succ k ih => cases e : M.inspect s with
    | inl => simp [path,e]
    | inr p => rcases p with ⟨l,r⟩; simp [path,e,ih]
private theorem tree_cost {C} (M : Machine C) (b k s) : (sweep M b k s).2 + 1 ≤ 2^(k+1) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => cases e : M.inspect s with
    | inl => simp only [sweep,e,pow_succ 2 (k+1)]; have := Nat.one_le_two_pow (n := k+1); omega
    | inr p => rcases p with ⟨l,r⟩; simp only [sweep,e,pow_succ 2 (k+1)]
               have := ih l; have := ih r; omega
private theorem any_path {C} (M : Machine C) (timeout k s) : (sweep M timeout k s).1 = true ↔
    ∃ w : List Bool, w.length ≤ k ∧ (path M timeout k s w).1 = true := by
  induction k generalizing s with
  | zero => simp [path,sweep]
  | succ k ih => cases e : M.inspect s with
    | inl b =>
      simp only [path,sweep,e]; exact ⟨fun h => ⟨[],by simp,h⟩,fun ⟨_,_,h⟩ => h⟩
    | inr p =>
      obtain ⟨l,r⟩ := p; simp only [sweep,e,Bool.or_eq_true,ih,path]; constructor
      · rintro (⟨w,sz,h⟩ | ⟨w,sz,h⟩)
        · exact ⟨false::w,by simpa using sz,h⟩
        · exact ⟨true::w,by simpa using sz,h⟩
      · rintro ⟨w,sz,h⟩; cases v : w.headD false
        · exact Or.inl ⟨w.tail,by simp at *; omega,
            by simpa only [v,Bool.false_eq_true,↓reduceIte] using h⟩
        · exact Or.inr ⟨w.tail,by simp at *; omega,
            by simpa only [v,Bool.false_eq_true,↓reduceIte] using h⟩
private theorem accept_halt {C} {M : Machine C} {s b} (e : M.inspect s = .inl b) :
    Accepts M s ↔ b = true := by
  constructor
  · intro p; cases p <;> grind
  · rintro rfl; exact .halt e
private theorem accept_fork {C} {M : Machine C} {s l r} (e : M.inspect s = .inr (l, r)) :
    Accepts M s ↔ Accepts M l ∨ Accepts M r := by
  constructor
  · intro p; cases p <;> grind
  · rintro (h | h); exacts [.left e h,.right e h]
private theorem faithful {C} (M : Machine C) (b k s) (h : settled M k s) :
    (sweep M b k s).1 = true ↔ Accepts M s := by
  induction k generalizing s with
  | zero => cases e : M.inspect s with
    | inl => simpa [sweep,e] using (accept_halt e).symm
    | inr => simp [settled,e] at h
  | succ k ih => cases e : M.inspect s with
    | inl => simpa [sweep,e] using (accept_halt e).symm
    | inr p =>
      obtain ⟨l,r⟩ := p
      have both : settled M k l ∧ settled M k r := by simpa [settled,e] using h
      simp [sweep,e,ih l both.1,ih r both.2,accept_fork e]
private theorem mono {C} (M : Machine C) {k m} (le : k ≤ m) (s : C) (h : settled M k s) :
    settled M m s := by
  induction k generalizing m s with
  | zero => cases m <;> cases e : M.inspect s <;> simp_all [settled]
  | succ k ih => cases m with
    | zero => omega
    | succ m => cases e : M.inspect s with
      | inl => simp [settled,e]
      | inr p => obtain ⟨l,r⟩ := p; simp only [settled,e] at *
                 exact ⟨ih (by omega) l h.1,ih (by omega) r h.2⟩

/-- **Boundaries for an integral delayed-diagonal schedule.**
Start at two. The next boundary after $a$ is $2^{(a+1)^2}$; stage $i$ covers the lengths
strictly above its boundary through the next boundary inclusive. The last length pays for a
simulation of every branch at the first length $a+1$, cut off after $(a+1)^2$ transitions.
Short input lengths zero through two are outside the schedule.

Source: integer schedule defined here for Arora–Barak, joint 8 January 2007 draft, §3.3,
Theorem 3.3 proof, pp. 67–68, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The draft uses fractional powers; this schedule uses a square cutoff and proves its own costs. -/
def boundary : ℕ → ℕ | 0 => 2 | i+1 => 2^((boundary i+1)^2)
private theorem growth (i : ℕ) : boundary i < boundary (i+1) := by
  rw [boundary]; have := Nat.lt_two_pow_self (n := (boundary i+1)^2); nlinarith
private theorem past (i : ℕ) : i+2 ≤ boundary i := by induction i with
  | zero => rfl
  | succ i ih => have := growth i; omega
private def capped (n a : ℕ) := if (a+1)^2 ≤ Nat.log 2 n then 2^((a+1)^2) else n+1
private theorem cap_eq {n} (hn : 0 < n) (i) :
    capped n (boundary i) = min (boundary (i+1)) (n+1) := by
  unfold capped; rw [boundary]; split_ifs with h
  · apply (min_eq_left _).symm; have := Nat.pow_le_of_le_log (Nat.ne_of_gt hn) h; omega
  · apply (min_eq_right _).symm
    have := Nat.lt_pow_of_log_lt (by decide : 1 < 2) (by omega : Nat.log 2 n < (boundary i+1)^2)
    omega
private def locate (n : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ × Bool
  | 0,i,a => (i,a,false)
  | k+1,i,a => let u := capped n a
               if u < n then locate n k (i+1) u else (i,a,u == n)
private theorem loc_correct {n i j fuel : ℕ} (hij : i ≤ j) (lo : boundary j < n)
    (hi : n ≤ boundary (j + 1)) (hf : j - i < fuel) :
    locate n fuel i (boundary i) = (j,boundary j,n == boundary (j+1)) := by
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    simp only [locate,cap_eq (show 0 < n by omega)]
    by_cases eq : i = j
    · subst i; rw [ite_eq_right (by omega)]; congr 2
      by_cases e : n = boundary (j+1) <;> simp_all; omega
    · have up : boundary (i+1) ≤ boundary j :=
        (strictMono_nat_of_lt_succ growth).monotone (by omega)
      rw [min_eq_left (by omega),ite_eq_left (by omega)]; exact ih (by omega) (by omega)
private theorem locate_stage {n i} (lo : boundary i < n) (hi : n ≤ boundary (i + 1)) :
    locate n n 0 2 = (i,boundary i,n == boundary (i+1)) :=
  loc_correct (by omega) lo hi (by have := past i; omega)
private theorem covers {n : ℕ} (h : 2 < n) : ∃ i, boundary i < n ∧ n ≤ boundary (i+1) := by
  have finish : ∃ j, n ≤ boundary (j+1) := ⟨n,by have := past (n+1); omega⟩
  let j := Nat.find finish
  refine ⟨j,?_,Nat.find_spec finish⟩
  cases e : j with
  | zero => simpa [boundary] using h
  | succ k => have hk : k < Nat.find finish := by change k < j; omega
              have := Nat.find_min finish hk; omega

/-- **A single branch of the delayed diagonalizer.**
On unary length $n$ select its stage $i$ and the directory indexed by the first unpairing
coordinate of $i$. At interior lengths use the supplied bits to run it at $n+1$, accepting on
timeout. At the last length exhaust *all* branches from the stage's first length and negate
the bounded verdict (timeout there is false). Report the verdict and the number of simulated
configuration inspections. The count excludes stage arithmetic, initialization and implementing
an arbitrary supplied directory; missing choice bits default to false.

Source: Arora–Barak, joint 8 January 2007 web draft, §3.3, proof of Theorem 3.3, eqs. (4)–(5)
and Fig. 3.1, pp. 67–68, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source's
fractional clock choices are not claimed here. One square cutoff per simulated input is used. -/
@[no_expose] def branch {C} (F : ℕ → Machine C) (n : ℕ) (bits : List Bool) : Bool × ℕ :=
  if n ≤ 2 then (false,0) else
    let (i,a,last) := locate n n 0 2
    let M := F i.unpair.1
    if last then let z := sweep M false ((a+1)^2) (M.initial (a+1)); (!z.1,z.2)
    else path M true ((n+1)^2) (M.initial (n+1)) bits

/-- **The unary delayed-diagonal language.**
At positive stage lengths, a unary word is accepted if a branch of the diagonal computation
accepts using a choice string no longer than $(n+1)^2$. The three shortest lengths reject. This
is a predicate on unary lengths, not on binary encodings of the integers.

Source: Arora and Barak, 8 January 2007 web draft, §3.3, proof of Theorem 3.3, pp. 67–68,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source simulates nondeterministic machines at unary lengths in successive stages. The
unary predicate for the supplied directory family and square cutoffs is defined here. -/
def language {C} (F : ℕ → Machine C) (n : ℕ) :=
  ∃ w : List Bool, w.length ≤ (n+1)^2 ∧ (branch F n w).1 = true

private theorem interior {C} (F : ℕ → Machine C) {i n} (lo : boundary i < n)
    (hi : n < boundary (i + 1)) :
    language F n ↔
      (sweep (F i.unpair.1) true ((n+1)^2) ((F i.unpair.1).initial (n+1))).1 = true := by
  have h := past i; have hn : ¬n ≤ 2 := by omega
  simp only [language,branch,hn,ite_false,locate_stage lo hi.le,beq_eq_false_iff_ne.mpr hi.ne,
    Bool.false_eq_true,ite_false]; exact (any_path ..).symm
private theorem endpoint {C} (F : ℕ → Machine C) (i) :
    language F (boundary (i+1)) ↔
      (sweep (F i.unpair.1) false ((boundary i+1)^2)
        ((F i.unpair.1).initial (boundary i+1))).1 = false := by
  have h := growth i; have := past i
  simp only [language,branch,show ¬boundary (i+1) ≤ 2 by omega,ite_false,locate_stage h le_rfl,
    beq_self_eq_true,ite_true,Bool.not_eq_true']; constructor
  · rintro ⟨_,_,v⟩; exact v
  · intro v; exact ⟨[],by simp,v⟩

/-- **The interior copies the next unary answer; the endpoint flips the first.**
For each stage take its selected machine. If it always halts on a relevant simulated length
within that length squared in transitions, agreement with ordinary acceptance follows there:
the diagonal language at an interior length equals the machine on the next length, and at the
endpoint equals rejection on the first length. No guessed single rejecting branch suffices.

Source: Arora–Barak, 8 January 2007 joint draft, §3.3, eqs. (4)–(5), p. 67 and Fig. 3.1 on
p. 68, <https://theory.cs.princeton.edu/complexity/book.pdf>. These are the stated stage
relations, here with integral cutoffs and explicit acceptance for unfinished interior paths. -/
theorem stage_equations {C} (F : ℕ → Machine C) (i : ℕ) :
    let M := F i.unpair.1
    (∀ n, boundary i < n → n < boundary (i+1) → settled M ((n+1)^2) (M.initial (n+1)) →
      (language F n ↔ Accepts M (M.initial (n+1)))) ∧
    (settled M ((boundary i+1)^2) (M.initial (boundary i+1)) →
      (language F (boundary (i+1)) ↔ ¬Accepts M (M.initial (boundary i+1)))) := by
  refine ⟨fun n lo hi h => (interior F lo hi).trans (faithful _ _ _ _ h),fun h => ?_⟩
  rw [endpoint]; have eq := faithful _ false _ _ h
  simpa only [Bool.not_eq_true] using not_congr eq

/-- **A charged branch of the delayed construction has polynomial inspection cost.**
For any directory family, unary length $n$ and supplied branch bits, simulated state inspections
are at most $(n+1)^2+1$. On a stage endpoint they are strictly below $2n$, since the complete
binary tree at the short length has at most $2n-1$ nodes. Both child inspections are charged
there, including those on rejecting paths.

Source: finite resource accounting for Arora–Barak, joint 8 January 2007 draft, §3.3, proof of
Theorem 3.3, pp. 67–68, <https://theory.cs.princeton.edu/complexity/book.pdf>. This is not a
universal TM running-time theorem; it counts only the simulated directory inspections. -/
theorem inspections {C} (F : ℕ → Machine C) (n : ℕ) (w : List Bool) :
    (branch F n w).2 ≤ (n+1)^2+1 ∧ (∀ i, n = boundary (i+1) → (branch F n w).2 < 2*n) := by
  have endBound (i) (eq : n = boundary (i+1)) : (branch F n w).2 < 2*n := by
    have g := growth i; have := past i
    rw [eq]; simp only [branch,show ¬boundary (i+1) ≤ 2 by omega,ite_false,
      locate_stage g le_rfl,beq_self_eq_true,ite_true]
    have cost := tree_cost (F i.unpair.1) false ((boundary i+1)^2)
      ((F i.unpair.1).initial (boundary i+1))
    rw [pow_succ 2 ((boundary i+1)^2)] at cost; change _ < 2*2^((boundary i+1)^2); omega
  refine ⟨?_,endBound⟩; by_cases sm : n ≤ 2
  · simp [branch,sm]
  · obtain ⟨i,lo,hi⟩ := covers (by omega : 2 < n)
    by_cases eq : n = boundary (i+1)
    · have := endBound i eq; nlinarith
    · simp only [branch,sm,ite_false,locate_stage lo hi,beq_eq_false_iff_ne.mpr eq,
        Bool.false_eq_true]
      exact path_cost ..

/-- **Every linearly clocked directory disagrees at arbitrarily late unary lengths.**
If every branch of directory $e$ on unary length $n$ halts within $c(n+1)$ transitions, then
beyond any threshold there is a length at which that directory and the delayed language give
opposite answers. The directory is selected again using stages indexed by pairs with first
coordinate $e$. A disagreement somewhere in the stage is forced, not necessarily at its endpoint.

Source: Arora–Barak, joint 8 January 2007 web draft, §3.3, proof of Theorem 3.3, eqs. (4)–(5)
and Fig. 3.1, pp. 67–68, <https://theory.cs.princeton.edu/complexity/book.pdf>. This proves
the delayed disagreement for the supplied family; it does not assert the full NTIME hierarchy. -/
theorem arbitrarily_late {C} (F : ℕ → Machine C) (e c : ℕ)
    (clock : ∀ n, settled (F e) (c * (n + 1)) ((F e).initial n)) (threshold : ℕ) :
    ∃ n ≥ threshold, ¬(language F n ↔ Accepts (F e) ((F e).initial n)) := by
  classical
  let i := Nat.pair e (threshold+c+2)
  have idx : i.unpair.1 = e := by simp [i]
  have large := Nat.right_le_pair e (threshold+c+2); change threshold+c+2 ≤ i at large
  have extra := past i; have grows := growth i
  have enough (n : ℕ) (hn : boundary i < n) : settled (F e) (n^2) ((F e).initial n) := by
    apply mono _ _ _ (clock n); nlinarith [Nat.mul_le_mul_right n (show c+1 ≤ n by omega)]
  obtain ⟨copy,flip⟩ := stage_equations F i; rw [idx] at copy flip
  by_contra! agree
  have chain (k : ℕ) (bound : boundary i+1+k ≤ boundary (i+1)) :
      language F (boundary i+1+k) ↔ language F (boundary i+1) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      let n := boundary i+1+k
      have hn : boundary i < n := by dsimp [n]; omega
      have htop : n < boundary (i+1) := by dsimp [n]; omega
      have eq := (copy n hn htop (enough _ (by omega))).trans (agree (n+1) (by omega)).symm
      exact eq.symm.trans (ih (by omega))
  have mid := chain (boundary (i+1)-(boundary i+1)) (by omega)
  rw [show boundary i+1+(boundary (i+1)-(boundary i+1)) = boundary (i+1) by omega] at mid
  have last := flip (enough _ (by omega)); have first := agree (boundary i+1) (by omega)
  tauto

end Cslib.Complexity.DelayedDiagonal
