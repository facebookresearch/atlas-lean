/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
import CSLibExt.Computability.Complexity.Adleman
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Deciding by majority over a polynomial-time list of seeds

A derandomized algorithm runs a polynomial-time test $R$ on an input $x$ together with every
string $y$ of a polynomial-time computable list $\mathrm{gen}(x)$ of seeds, and accepts when at
least half of the runs accept. This module shows that such a decision procedure runs in
deterministic polynomial time: the weak majority of $R(x, \cdot)$ over a list of bit strings is
polynomial-time in the canonical encoding of the pair (`isPolyTime_seedMajority`), and so is its
composition with a polynomial-time seed list (`mem_P_of_seedMajority`).

The vote is the negation of the strict majority vote of the negated test used for Adleman's
theorem, run on the canonical encoding of the seed list.

## References

* [S. Vadhan, *Pseudorandomness* (§7.1.2, proof of Theorem 7.5)][vadhan2012pseudorandomness]
-/

public section

namespace Cslib.Complexity.NisanWigderson

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems

set_option autoImplicit false

/-- **Weak majority over a list of seeds.** For a test $R$ on pairs of bit strings, an input $x$
and a list $Y$ of bit strings, the value is true exactly when $R(x, y)$ is true for at least half
of the entries $y$ of $Y$, counted with multiplicity: $|Y| \le 2\,|\{y \in Y : R(x, y)\}|$. -/
@[expose] def seedMajority (R : List Bool × List Bool → Bool)
    (q : List Bool × List (List Bool)) : Bool :=
  decide (q.2.length ≤ 2 * (q.2.filter fun y => R (q.1, y)).length)

/-- **Encoding the second component of a pair.** For a type $\alpha$ with a canonical bitstring
encoding, the map $(x, a) \mapsto (x, e(a))$ from pairs of a bit string and an element of
$\alpha$ to pairs of bit strings, where $e(a)$ is the canonical encoding of $a$, is
polynomial-time computable. -/
theorem isPolyTime_snd_bitEncode {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun q : List Bool × α => (q.1, bitEncode q.2)) := by
  have hf : IsPolyTime (fun s => (delimit ∘ field true false) s ++
      (bitEncode ∘ field false true) s) :=
    polyAppend ((polyField true false).comp polyDelimit)
      ((polyField false true).comp PHCollapse.polyEncode)
  refine polyEncoded hf fun q => ?_
  rcases q with ⟨x, a⟩
  change delimit (field true false (delimit (bitEncode x) ++ bitEncode a)) ++
      bitEncode (field false true (delimit (bitEncode x) ++ bitEncode a)) =
    delimit (bitEncode x) ++ bitEncode (bitEncode a)
  simp [field_delimit]

-- The negated test, read on the canonical encoding of the seed.
private def negTest (R : List Bool × List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  !R (q.1, unframeBits q.2)

private theorem isPolyTime_not : IsPolyTime Bool.not :=
  isPolyTime_singleton.comp (isPolyTime_dup.comp (isPolyTime_heads fun b _ => !b))

private theorem isPolyTime_negTest {R : List Bool × List Bool → Bool} (hR : IsPolyTime R) :
    IsPolyTime (negTest R) := by
  have hmap : IsPolyTime (fun q : List Bool × List Bool => (q.1, unframeBits q.2)) :=
    (isPolyTime_swap.comp (polyBlocks _ _ _).map_fst).comp isPolyTime_swap
  exact (hmap.comp hR).comp isPolyTime_not

-- Votes of the negated test: the false votes are the accepted seeds, and every seed votes once.
private theorem count_votes (f : List Bool → Bool) (ys : List (List Bool)) :
    (ys.map fun y => !f y).count false = (ys.filter f).length ∧
      (ys.map fun y => !f y).count true + (ys.filter f).length = ys.length := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    cases hy : f y <;> simp [hy] <;> omega

-- The weak majority is the negated strict majority of the negated test on the encoded seeds.
private theorem seedMajority_eq (R : List Bool × List Bool → Bool) (x : List Bool)
    (ys : List (List Bool)) :
    seedMajority R (x, ys) = !Adleman.majorityVerifier (negTest R) (x, bitEncode ys) := by
  have hb : bitEncode ys = ((ys.map bitEncode).map delimit).flatten := rfl
  have hrows : (ys.map bitEncode).map (fun r => negTest R (x, r)) =
      ys.map fun y => !R (x, y) := by
    simp [negTest, unframeBits_encode]
  obtain ⟨h₁, h₂⟩ := count_votes (fun y => R (x, y)) ys
  simp only [Adleman.majorityVerifier, hb, undelimitBlocks_flatten_delimit, Option.map_some,
    Option.getD_some, hrows, h₁, seedMajority]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  omega

/-- **The weak majority over a list of seeds is polynomial-time.** If $R$ is a polynomial-time
test on pairs of bit strings, then the map sending an input $x$ and a list $Y$ of bit strings to
the truth value of $|Y| \le 2\,|\{y \in Y : R(x, y)\}|$ is polynomial-time computable in the
canonical encoding of the pair $(x, Y)$. -/
theorem isPolyTime_seedMajority {R : List Bool × List Bool → Bool} (hR : IsPolyTime R) :
    IsPolyTime (seedMajority R) := by
  have h := ((isPolyTime_snd_bitEncode (α := List (List Bool))).comp
    (Adleman.isPolyTime_majorityVerifier (isPolyTime_negTest hR))).comp isPolyTime_not
  convert h using 1
  funext q
  exact seedMajority_eq R q.1 q.2

/-- **Majority over a polynomial-time seed list decides in polynomial time.** Let $R$ be a
polynomial-time test on pairs of bit strings and $\mathrm{gen}$ a polynomial-time map from bit
strings to lists of bit strings. If a decision problem $L$ accepts $x$ exactly when $R(x, y)$ is
true for at least half of the entries $y$ of $\mathrm{gen}(x)$, that is
$|\mathrm{gen}(x)| \le 2\,|\{y \in \mathrm{gen}(x) : R(x, y)\}|$, then $L$ belongs to P.

This is the final step of the derandomization of BPP from a pseudorandom generator with
logarithmic seed length: the list of all generator outputs has polynomial length.

Source: [S. Vadhan, *Pseudorandomness* (§7.1.2, proof of Theorem 7.5)][vadhan2012pseudorandomness],
which enumerates all seeds of a generator; this statement for an arbitrary polynomial-time
seed list is derived here. -/
theorem mem_P_of_seedMajority {L : DecisionProblem} {R : List Bool × List Bool → Bool}
    (hR : IsPolyTime R) {gen : List Bool → List (List Bool)} (hgen : IsPolyTime gen)
    (hL : ∀ x, L x = decide ((gen x).length ≤ 2 * ((gen x).filter fun y => R (x, y)).length)) :
    L ∈ MetaMathlibExt.ComplexityTheory.P := by
  have hid : IsPolyTime (id : List Bool → List Bool) := ⟨Turing.idComputableInPolyTime _⟩
  have hpair : IsPolyTime (fun x => (id x, (bitEncode ∘ gen) x)) :=
    polyPair hid (hgen.comp PHCollapse.polyEncode)
  have h := (hpair.comp (Adleman.isPolyTime_majorityVerifier (isPolyTime_negTest hR))).comp
    isPolyTime_not
  change IsPolyTime L
  convert h using 1
  funext x
  rw [hL x]
  exact seedMajority_eq R x (gen x)

end Cslib.Complexity.NisanWigderson
