/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.TelescopeCut.Double
import Mathlib.Tactic

/-!
# Height and the subspace fixed by a telescope cut
-/

@[expose] public noncomputable section
open ContinuousMap
open scoped unitInterval
namespace Topology.DoubleTelescope
variable {X : ℤ → TopCat} (f : ∀ i, C(X i, X (i + 1)))

def height : C((diagram f).Telescope, ℝ) :=
  (diagram f).desc (fun i => .const _ i)
    (fun i _ => ⟨fun z => (i : ℝ) + z.1, by fun_prop⟩)
    (fun i _ x => by simp) (fun i _ x => by simp)

lemma height_vertex (i) (x : X i) : height f ((diagram f).vertex i x) = i := rfl
lemma height_strip (i) (u : I) (x : X i) : height f ((diagram f).strip i trivial (u, x)) =
    (i : ℝ) + u := rfl

/-- **The embedded forward tail is precisely the closed height superlevel set.**
A point of the double telescope lies in the tail starting at integer $k$ exactly when its
height is at least $k$. In particular the top endpoint of strip $k-1$ already belongs to
the tail by the gluing relation, even though the open part of that strip does not.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 1, printed p. 320, for the embedded tail retraction. The height description
is derived here. -/
lemma range_height (k : ℤ) : Set.range (cut f k).inclusion = (height f) ⁻¹' Set.Ici (k : ℝ) := by
  rw [(cut f k).range_inclusion]; ext z; constructor
  · rintro (⟨i, hi, x, rfl⟩ | ⟨i, hi, h, u, x, rfl⟩)
    · change (k : ℝ) ≤ i; exact_mod_cast (retained_iff f k i).mp hi
    · have hki : (k : ℝ) ≤ i := by exact_mod_cast (retained_iff f k i).mp hi
      change (k : ℝ) ≤ i + u; linarith [u.property.1]
  · apply (diagram f).induction (P := fun z => z ∈ (height f) ⁻¹' Set.Ici (k : ℝ) →
      z ∈ (cut f k).kept) _ _ z
    · intro i x hi; change (k : ℝ) ≤ i at hi
      exact Or.inl ⟨i, (retained_iff f k i).mpr (by exact_mod_cast hi), x, rfl⟩
    · intro i h u x hi; change (k : ℝ) ≤ i + u at hi
      by_cases hki : k ≤ i
      · exact Or.inr ⟨i, (retained_iff f k i).mpr hki, h, u, x, rfl⟩
      · have h₁ : k ≤ i + 1 := by exact_mod_cast (show (k : ℝ) ≤ i + 1 by linarith [u.property.2])
        have eq : i + 1 = k := by omega
        have ek : (i : ℝ) + 1 = k := by exact_mod_cast eq
        have eu : u = 1 := Subtype.ext (by change (u : ℝ) = 1; linarith [u.property.2])
        subst u; rw [(diagram f).strip_one]
        exact Or.inl ⟨i + 1, (retained_iff f k _).mpr h₁, f i x, rfl⟩

lemma isClosed_tail (k : ℤ) : IsClosed (Set.range (cut f k).inclusion) := by
  rw [range_height]; exact isClosed_Ici.preimage (height f).continuous

private lemma end_height_vertex (k i : ℤ) (x : X i) :
    height f ((cut f k).motion (1, (diagram f).vertex i x)) = max (k : ℝ) i := by
  by_cases he : k ≤ i
  · rw [(cut f k).motion_fixed _ (Or.inl ⟨i, (retained_iff f k i).mpr he, x, rfl⟩), height_vertex,
      max_eq_right (by exact_mod_cast he)]
  · have hd : (cut f k).depth i ≠ 0 := mt (retained_iff f k i).mp he
    rw [(cut f k).final_vertex_step i hd]; change height f ((cut f k).motion
      (1, (diagram f).vertex (i + 1) (f i x))) = _
    rw [end_height_vertex k (i + 1), max_eq_left (by exact_mod_cast (show i + 1 ≤ k by omega)),
      max_eq_left (by exact_mod_cast (show i ≤ k by omega))]
termination_by (k - i).toNat
decreasing_by omega

/-- **The final height of the double-telescope deformation is the maximum with the cutoff.**
The retraction preserves the height of every tail point. Every point below $k$ ends at
height exactly $k$, irrespective of how many bonding maps lie between its strip and $k$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 1, printed p. 320, for the tail retraction. The final-height formula
is derived here. -/
lemma end_height (k : ℤ) (z : (diagram f).Telescope) :
    height f ((cut f k).motion (1, z)) = max (k : ℝ) (height f z) := by
  apply (diagram f).induction (P := fun z => height f ((cut f k).motion (1, z)) =
    max (k : ℝ) (height f z)) (end_height_vertex f k) _ z
  intro i h u x; by_cases he : k ≤ i
  · have hz : (diagram f).strip i h (u, x) ∈ (cut f k).kept :=
      Or.inr ⟨i, (retained_iff f k i).mpr he, h, u, x, rfl⟩
    rw [(cut f k).motion_fixed _ hz, height_strip, max_eq_right]
    have hi : (k : ℝ) ≤ i := by exact_mod_cast he
    linarith [u.property.1]
  · rw [(cut f k).final_strip_step i h (mt (retained_iff f k i).mp he)]
    change height f ((cut f k).motion (1, (diagram f).vertex (i + 1) (f i x))) = _
    have hi : (i : ℝ) + 1 ≤ k := by exact_mod_cast (show i + 1 ≤ k by omega)
    rw [end_height_vertex, Int.cast_add, Int.cast_one, max_eq_left hi, height_strip,
      max_eq_left (by linarith [u.property.2])]

end Topology.DoubleTelescope
