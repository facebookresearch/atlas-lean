/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-!
# Single-deletion separation by a position checksum

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan measures ordinary
substitutions on equal-length words. The binary insertion comparisons and modular deletion
separation are derived here for a different channel.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.BinaryDeletionChecksumSeparation

/-- **One-based position sum.** Sum the positions of all one bits, counting the first
position as one. When another bit is prefixed, every preexisting one moves right by one.
The decoding class uses this integer modulo one more than the length of the parent.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan defines ordinary Hamming
decoding. This checksum for a length-changing binary observation is local. -/
def moment : List Bool → ℕ
  | [] => 0
  | b::w => b.toNat+w.count true+moment w

private lemma cat (x y : List Bool) : moment (x++y)=moment x+moment y+x.length*y.count true := by
  induction x with
  | nil => simp [moment]
  | cons b x ih => simp only [List.cons_append,moment,List.count_append,ih,List.length_cons]; ring

private lemma bounds (x : List Bool) : x.count true ≤ x.length := List.count_le_length ..

private lemma commute (b : Bool) (y : List Bool)
    (h : y.count true = b.toNat * y.length) : b :: y = y ++ [b] := by
  induction y with
  | nil => rfl
  | cons c ys ih =>
    have le := bounds ys
    have e : c=b := by
      cases b <;> cases c <;> simp_all
    subst c; simp only [List.cons_append,List.cons.injEq,true_and]; apply ih
    cases b <;> simp_all

private lemma residue (s u v N : ℕ) (hu : u < N) (hv : v < N)
    (e : (s + u) % N = (s + v) % N) : u = v := by
  have z : (s+u) ≡ (s+v) [MOD N] := e
  have h : u ≡ v [MOD N] := Nat.ModEq.add_left_cancel' s z
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv] using h

/-- **Inserting one bit has a bounded, exact checksum increment.** Inserting a bit
after a given prefix contributes its own new position if it is one, and also the number
of preexisting ones in the suffix. The increment lies strictly below the modulus of the
new parent. For a zero insertion it is at most the trace weight; for a one insertion it
is strictly larger. Thus the deleted bit can be identified before its run is determined.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. The source uses a substitution
radius, not a deletion checksum. These exact insertion increments are derived here. -/
theorem increment (x y : List Bool) (b : Bool) :
    let d := (x.length+1)*b.toNat+y.count true
    moment (x++b::y)=moment (x++y)+d ∧ d<(x++y).length+2 ∧
      (d ≤ (x++y).count true ↔ b=false) := by
  intro d; have X := bounds x; have Y := bounds y
  cases b <;> simp [d,cat,moment,Nat.mul_add] <;> omega

/-- **One modular class separates all distinct single-deletion parents.** Fix one binary
trace, split into a prefix, intervening block and suffix. Insert a bit before the intervening
block or a possibly different bit after it. These are the two ordered candidate gaps, with
coincident gaps permitted. Equal checksums modulo trace length plus two force equal parent
words. They do not force equal gap indices: an inserted bit can slide within a constant run.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Proposition 5.5 concerns unique
decoding under substitutions. The separation proof here uses the binary one-deletion observation
model instead. -/
theorem separate (x y z : List Bool) (b c : Bool) :
    let u := x++b::(y++z); let v := (x++y)++c::z; let N := (x++(y++z)).length+2
    moment u%N=moment v%N → u=v := by
  intro u v N modEq
  have p := increment x (y++z) b; have q := increment (x++y) z c
  dsimp only at p q; simp only [List.append_assoc] at q modEq ⊢
  have eq := residue (moment (x++(y++z))) _ _ N p.2.1 q.2.1 (by
    change moment (x++b::(y++z))%N = moment ((x++y)++c::z)%N at modEq
    rw [p.1,(increment (x++y) z c).1] at modEq; simpa only [List.append_assoc] using modEq)
  have typeEq : b=false ↔ c=false := by rw [← p.2.2,← q.2.2,eq]
  have same : b=c := by cases b <;> cases c <;> simp_all
  subst c; have w := commute b y (by
    simp only [List.length_append,List.count_append] at eq; cases b <;> simp_all; omega)
  change x++b::(y++z)=(x++y)++b::z
  have r := congrArg (fun L : List Bool ↦ x++(L++z)) w
  simpa [List.append_assoc] using r

end MathlibExt.InformationTheory.BinaryDeletionChecksumSeparation
