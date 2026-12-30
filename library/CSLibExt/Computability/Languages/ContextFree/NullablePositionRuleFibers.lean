/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # When nullable deletion masks do and do not yield different rules -/

@[expose] public section
namespace NullableSlots

/-- **Write the retained nullable occurrences with one permanent terminal per position.**
A true entry of the mask emits the variable (true) before the separator (false). A false
entry emits just the separator. Without these separators all retained variables form a
single run, so only their number can be read from that right side.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§3.4, Theorem 3.4.2, step 2(b–d), p. 105,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This is a family of
right sides for examining the occurrence-deletion step. -/
def separated : List Bool → List Bool
  | [] => [] | false::w => false::separated w | true::w => true::false::separated w

/-- **Parse the separated right side back into its unique retention mask.**
A final variable with no separator or two adjacent variables is malformed. Rejection
therefore cannot identify two distinct valid masks.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§3.4, Theorem 3.4.2, step 2(b–d), p. 105,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This decoder
witnesses distinctness of the separated candidates. -/
def decode : List Bool → Option (List Bool)
  | [] => some [] | false::w => (decode w).map (false::·)
  | true::false::w => (decode w).map (true::·) | _ => none

/-- **Separators give exponential rule growth while a homogeneous run has binomial fibers.**
For $k$ nullable positions, all $2^k$ subsets produce different separated candidates.
Deleting the separators instead leaves one word of each length from zero through $k$;
the word of length $j$ occurs for exactly $\binom{k}{j}$ masks. Counts include the raw
empty candidate, before any grammar convention suppresses its use as a production.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§3.4, Theorem 3.4.2, step 2(b–d), p. 105,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source describes
deleting occurrences in combinations. The exact distinct counts and multiplicities are
provided here for these two example families. -/
theorem census (k j : Nat) :
    let positions := Finset.range k
    let masked := fun s : Finset Nat => separated ((List.range k).map fun i => decide (i ∈ s))
    (∀ w, decode (separated w)=some w) ∧ (positions.powerset.image masked).card=2^k ∧
    (positions.powerset.image fun s => List.replicate s.card true).card=k+1 ∧
    (positions.powerset.filter fun s => List.replicate s.card true=List.replicate j true).card=
      k.choose j := by
  intro pos masked
  have inv (w : List Bool) : decode (separated w)=some w := by
    induction w with | nil => rfl | cons a w ih => cases a <;> simp [separated,decode,ih]
  have inj : Set.InjOn masked pos.powerset := by
    intro s hs t ht e; have a := congrArg decode e; simp only [masked,inv,Option.some.injEq] at a
    ext i; by_cases less : i<k
    · have z := congrArg (fun l : List Bool => l[i]?) a; simpa [less] using z
    · have absent : i ∉ pos := by simpa [pos] using less
      exact iff_of_false (fun m => absent ((Finset.mem_powerset.mp hs) m))
        (fun m => absent ((Finset.mem_powerset.mp ht) m))
  have values : pos.powerset.image Finset.card = Finset.range (k+1) := by
    ext i; simp only [Finset.mem_image,Finset.mem_powerset,Finset.mem_range]; constructor
    · rintro ⟨s,sub,rfl⟩; have h := Finset.card_le_card sub; simpa [pos] using Nat.lt_succ_of_le h
    · intro h; exact ⟨Finset.range i,Finset.range_mono (by omega),Finset.card_range _⟩
  have injLen : Function.Injective (fun n => List.replicate n true) := by
    intro i l h; simpa using congrArg List.length h
  have fibers : (pos.powerset.filter fun s => List.replicate s.card true=List.replicate j true)=
      pos.powersetCard j := by ext s; simp [Finset.mem_powersetCard,injLen.eq_iff]
  refine ⟨inv,by rw [Finset.card_image_of_injOn inj]; simp [pos],?_,?_⟩
  · rw [show (pos.powerset.image fun s => List.replicate s.card true)=
        (pos.powerset.image Finset.card).image (fun n => List.replicate n true) by
          rw [Finset.image_image]; rfl,Finset.card_image_of_injective _ injLen,values]; simp
  · rw [fibers,Finset.card_powersetCard]; simp [pos]

end NullableSlots
