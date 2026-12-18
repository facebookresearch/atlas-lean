/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Deterministic decision by enumerating a generator's seeds

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1.2, Theorem 7.5 and Claim 7.6, pp. 216–217. Vadhan derives a deterministic time inclusion from
computable generators with error 1/8 and decision error 1/3. This finite proof allows an arbitrary
test family and margin and bounds the supplied per-call costs, not Turing machine time or
generator construction.
-/

@[expose] public section
namespace Complexity.SeededDecisionSimulation
open Finset
variable {X R S : Type*}

/-- **Acceptance under a uniform finite law.** A Boolean test's acceptance is the fraction of
points it accepts, counting each point once. An empty test domain gives fraction zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1.2, Definition 7.3 and Theorem 7.5, pp. 215–217, use uniform bit strings; this fraction is
defined here on any finite type. -/
noncomputable def accept [Fintype R] (f : R → Bool) : ℝ :=
  ((univ.filter (f ·)).card : ℝ) / Fintype.card R

/-- **Fooling every test in a specified family.** A fixed generator maps a finite uniform seed
space into a finite coin space. For each test in the family, the absolute difference between
its acceptance on generated coins and on uniform coins is at most $e$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1.2, Definition 7.3, p. 215, uses size-bounded tests and bit strings with stretch; the
finite-family hypothesis without stretch is defined here. -/
def Fools [Fintype S] [Fintype R] (G : S → R) (C : Set (R → Bool)) (e : ℝ) :=
  ∀ f ∈ C, |accept (f ∘ G) - accept f| ≤ e

/-- **Exhaustive seed evaluation with a charge.** For each occurrence in an ordered seed
list, evaluate the generator and then the decision test. Each returns a value and a natural
cost. Sum the two costs on every occurrence, even if two seeds give the same generated coins;
return the number of accepting trials and the total charge.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1.2, proof of Theorem 7.5, p. 217, enumerates every seed; the charged evaluator and variable
per-call cost model are defined here. -/
def tally (G : S → R × ℕ) (test : R → Bool × ℕ) : List S → ℕ × ℕ
  | [] => (0,0)
  | s :: ss =>
    let g := G s
    let a := test g.1
    let t := tally G test ss
    (a.1.toNat + t.1, g.2 + a.2 + t.2)

private theorem tally_eq (G : S → R × ℕ) (test : R → Bool × ℕ) (ss : List S) :
    tally G test ss = ((ss.filter fun s ↦ (test (G s).1).1).length,
      (ss.map fun s ↦ (G s).2 + (test (G s).1).2).sum) := by
  induction ss with
  | nil => rfl
  | cons s ss ih => cases h : (test (G s).1).1 <;> simp [tally,ih,h,Nat.add_comm]

/-- **Majority and its exact evaluation charge.** Given a finite seed space, an ordered
list containing every seed exactly once, and per-call costs from the generator and decision
test, return one precisely when strictly more than half the seeds accept, together with the
cost of evaluating the list. A tie returns zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1.2, Theorem 7.5, pp. 216–217, uses majority with strict success margin; this ordered
procedure also specifies tie behavior and its returned charge. -/
def simulate (G : S → R × ℕ) (test : R → Bool × ℕ) (seeds : List S) : Bool × ℕ :=
  let v := tally G test seeds
  (decide (seeds.length < 2 * v.1),v.2)

private lemma roster_eq [Fintype S] (l : List S) (hl : l.Nodup)
    (ha : ∀ s, s ∈ l) (ok : S → Bool) :
    l.length = Fintype.card S ∧ (l.filter ok).length = (univ.filter (ok ·)).card := by
  classical
  have U : l.toFinset = univ := eq_univ_of_forall fun s ↦ List.mem_toFinset.mpr (ha s)
  have F : (l.filter ok).toFinset = univ.filter (ok ·) := by ext; simp [ha]
  exact ⟨by simpa only [← U, ← card_univ (α := S)] using (List.toFinset_card_of_nodup hl).symm,
    by rw [← F,List.toFinset_card_of_nodup (hl.filter _)]⟩

/-- **Correct decisions from fooling the tests with each input fixed.**
Let the coin space be finite and the
seed space finite and nonempty. Fix a family containing the acceptance test for
each input. If uniform-coin error is at most $a$ for every input, and the generator fools
the family within $e$ with $a+e<1/2$, exhaustive enumeration on any duplicate-free complete
seed list returns the correct bit on every input. Its cost is the sum over seeds of their
generation cost plus the evaluation cost for that input and generated coin string.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1.2, Theorem 7.5 and Claim 7.6, pp. 216–217, use uniform error $1/3$ and fooling error $1/8$;
this finite margin and cost identity are proved here. -/
theorem correct [Fintype S] [Nonempty S] [Fintype R] (G : S → R × ℕ) (test : X → R → Bool × ℕ)
    (C : Set (R → Bool)) (truth : X → Bool) {a e : ℝ} (hgap : a + e < 1 / 2)
    (hG : Fools (fun s ↦ (G s).1) C e) (hC : ∀ x, (fun r ↦ (test x r).1) ∈ C)
    (hok : ∀ x, if truth x then 1 - a ≤ accept (fun r ↦ (test x r).1)
      else accept (fun r ↦ (test x r).1) ≤ a) (ss : List S) (hd : ss.Nodup) (ha : ∀ s, s ∈ ss)
    (x : X) : (simulate G (test x) ss).1 = truth x ∧
      (simulate G (test x) ss).2 = (ss.map fun s ↦ (G s).2 + (test x (G s).1).2).sum := by
  classical
  let f (r : R) := (test x r).1
  let g (s : S) := (G s).1
  have hh := abs_le.mp (hG f (hC x))
  have hx := hok x
  obtain ⟨hn,hk⟩ := roster_eq ss hd ha (f ∘ g)
  simp only [simulate,tally_eq]; refine ⟨?_,True.intro⟩
  change decide (ss.length < 2 * (ss.filter (f ∘ g)).length) = truth x
  rw [hn,hk]; have hN : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
  cases h : truth x <;> simp only [h,Bool.false_eq_true,ite_false,ite_true] at hx ⊢
  · have lo : accept (f ∘ g) < 1 / 2 := by change accept f ≤ a at hx; linarith [hh.2]
    have hle := (div_lt_iff₀ hN).mp lo
    apply decide_eq_false; apply not_lt.mpr; exact_mod_cast (by linarith :
      2 * ((univ.filter ((f ∘ g) ·)).card : ℝ) ≤ Fintype.card S)
  · have hi : 1 / 2 < accept (f ∘ g) := by change 1 - a ≤ accept f at hx; linarith [hh.1]
    have hlt := (lt_div_iff₀ hN).mp hi
    apply decide_eq_true; exact_mod_cast (by linarith :
      (Fintype.card S : ℝ) < 2 * ((univ.filter ((f ∘ g) ·)).card : ℝ))

/-- **Cost for a dyadic seed space.** Enumerate the $d$-bit strings exactly once. If the
generator costs at most $u$ per seed and the test at most $v$ on its generated outputs,
the total charge of the simulator is at most $2^d(u+v)$. This counts the supplied call
costs only; the cost of constructing the seed list is not included.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1.2, Theorem 7.5, pp. 216–217, gives a deterministic time-class inclusion for a uniform
generator; this finite call-cost inequality is proved here. -/
theorem dyadic_cost (d : ℕ) (G : (Fin d → Bool) → R × ℕ) (test : R → Bool × ℕ)
    (ss : List (Fin d → Bool)) (hd : ss.Nodup) (ha : ∀ s, s ∈ ss) (u v : ℕ)
    (hG : ∀ s, (G s).2 ≤ u) (hT : ∀ s, (test (G s).1).2 ≤ v) :
    (simulate G test ss).2 ≤ 2 ^ d * (u + v) := by
  have H (l : List (Fin d → Bool)) :
      (l.map fun s ↦ (G s).2 + (test (G s).1).2).sum ≤ l.length * (u + v) := by
    induction l with
    | nil => simp
    | cons s l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have := hT s; have := hG s; omega
  have sz := (roster_eq ss hd ha (fun _ ↦ false)).1
  simpa [simulate,tally_eq,sz] using H ss


/-- **Enumerating the binary seed strings.** Start with the empty string and, at each new
bit, enumerate first all strings starting in zero, then all strings starting in one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1.2, proof of Theorem 7.5, p. 217, enumerates all binary seeds; the recursive roster and its
order are defined here. -/
def seeds : (d : ℕ) → List (Fin d → Bool)
  | 0 => [Fin.elim0]
  | d+1 => let l := seeds d; l.map (Fin.cons false) ++ l.map (Fin.cons true)

/-- **The binary roster has no omissions or repetitions.** In every dimension $d$, each
binary word of length $d$ occurs exactly once in the generated seed list, which has length
$2^d$. Distinct seeds may nonetheless produce the same pseudorandom string.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1.2, Theorem 7.5, pp. 216–217, counts $2^d$ trials; completeness and uniqueness for this
implementation are proved here. -/
theorem seeds_spec (d : ℕ) : (seeds d).Nodup ∧ (∀ s, s ∈ seeds d) ∧ (seeds d).length = 2 ^ d := by
  induction d with
  | zero =>
    refine ⟨by simp [seeds], fun s ↦ ?_, by simp [seeds]⟩
    exact List.mem_singleton.mpr (Subsingleton.elim ..)
  | succ d ih =>
    have inj (a : Bool) : Function.Injective (Fin.cons (α := fun _ : Fin (d+1) ↦ Bool) a) := by
      intro f g e; funext i; simpa using congrFun e i.succ
    refine ⟨List.nodup_append'.mpr ⟨ih.1.map (inj false),ih.1.map (inj true),?_⟩, ?_, ?_⟩
    · intro x hx hy; obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,e⟩ := List.mem_map.mp hy; simpa using congrFun e 0
    · intro f
      have e : Fin.cons (f 0) (Fin.tail f) = f := Fin.cons_self_tail f
      cases h : f 0
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih.2.1 (Fin.tail f),h ▸ e⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih.2.1 (Fin.tail f),h ▸ e⟩)
    · simp [seeds,ih.2.2,pow_succ,Nat.mul_two]

end Complexity.SeededDecisionSimulation
