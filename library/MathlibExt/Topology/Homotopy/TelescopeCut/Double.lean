/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.TelescopeCut.Restriction
import Mathlib.Tactic

/-!
# The integer-indexed telescope and its forward tails
-/

@[expose] public noncomputable section
open ContinuousMap
open scoped unitInterval
namespace Topology.DoubleTelescope
variable {X : ℤ → TopCat} (f : ∀ i, C(X i, X (i + 1)))

abbrev diagram : StripDiagram ℤ where
  space := X
  next i := i + 1
  active _ := True
  bond i _ := f i

def cut (k : ℤ) : (diagram f).Cut where
  depth i := (k - i).toNat
  active _ _ := trivial
  decreases i hi := by dsimp at *; omega
  closed i hi := by dsimp at *; omega

lemma retained_iff (k i : ℤ) : (cut f k).depth i = 0 ↔ k ≤ i := by
  change (k - i).toNat = 0 ↔ _; omega

/-- **Each integer cutoff retains an ordinary one-sided telescope.** Starting at $k$, the
retained vertex indices are $k,k+1,\ldots$, with the original space and bonding map at
each index. Translation by $k$ identifies the natural-number indexing set with these indices.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 1, printed p. 320. The explicit indexing is derived here. -/
def indexEquiv (k : ℤ) : ℕ ≃ {i : ℤ // (cut f k).depth i = 0} where
  toFun n := ⟨k + n, (retained_iff f k _).mpr (by omega)⟩
  invFun i := (i.val - k).toNat
  left_inv n := by dsimp; omega
  right_inv i := by
    have := (retained_iff f k i.val).mp i.property
    apply Subtype.ext; dsimp; omega

lemma successor (k : ℤ) (n : ℕ) : (cut f k).restricted.next (indexEquiv f k n) =
    indexEquiv f k (n + 1) := by apply Subtype.ext; change k + _ + 1 = k + _; push_cast; ring

lemma tail_strip (k i : ℤ) (hi : k ≤ i) (u : I) (x : X i) :
    (cut f k).collapse ((diagram f).strip i trivial (u, x)) =
      (cut f k).restricted.strip ⟨i, (retained_iff f k i).mpr hi⟩ trivial (u, x) :=
  (cut f k).collapse_strip ..

lemma earlier_strip (k i : ℤ) (hi : i < k) (u : I) (x : X i) :
    (cut f k).collapse ((diagram f).strip i trivial (u, x)) =
      (cut f k).collapse ((diagram f).vertex (i + 1) (f i x)) :=
  (cut f k).collapse_step i (fun h => (not_le.mpr hi) ((retained_iff f k i).mp h)) trivial u x

/-- **The double mapping telescope strongly deformation retracts onto any forward tail.**
For a sequence of arbitrary spaces and continuous bonding maps indexed by all integers and
any integer $k$, the telescope starting at $k$ embeds with its own quotient topology. It
has a continuous retraction from the double telescope. A homotopy to inclusion after
retraction starts at the identity and fixes the entire forward tail at every time.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 1, printed p. 320. -/
theorem tail_deformation (k : ℤ) : IsEmbedding (cut f k).inclusion ∧
    Function.LeftInverse (cut f k).collapse (cut f k).inclusion ∧
    (ContinuousMap.id _).HomotopicRel ((cut f k).inclusion.comp (cut f k).collapse)
      (Set.range (cut f k).inclusion) := by
  rw [(cut f k).range_inclusion]; exact (cut f k).strong_retraction

end Topology.DoubleTelescope
