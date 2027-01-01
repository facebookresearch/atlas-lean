/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Algebra.Group.Submonoid.Saturation
public import MathlibExt.Algebra.Category.Grp.GrothendieckAddGroupConcrete

/-!
# The cancellation quotient of the bounded submonoid

The elements bounded by positive multiples of $e$ form the saturation of the submonoid
of multiples of $e$. In its Grothendieck group, use the image of the generator map to
compare elements without choosing representatives.
-/

@[expose] public section

namespace BoundedPart

open Algebra GrothendieckAddGroup

variable {S : Type*} [AddCommMonoid S]

/-- The algebraic preorder on a commutative monoid: $x$ is below $y$ if $x+z=y$ for
some element $z$ of the monoid.

Source: Alfred Tarski, *Algebraische Fassung des Maßproblems*, Fund. Math. 31 (1938),
[DOI 10.4064/fm-31-1-207-223](https://doi.org/10.4064/fm-31-1-207-223), §1, Definitions 1.1
and 1.5 and Corollaries 1.6–1.8 (ICM scan, printed p. 49) (not read; unverified). -/
def below (x y : S) : Prop := ∃ z, x + z = y

/-- In a commutative monoid, the bounded part for $e$ is the saturated submonoid generated
by $e$. Its elements are those below some positive multiple of $e$.

Source: Alfred Tarski, *Algebraische Fassung des Maßproblems*, Fund. Math. 31 (1938),
[DOI 10.4064/fm-31-1-207-223](https://doi.org/10.4064/fm-31-1-207-223), §1, Definitions 1.1
and 1.5 and Corollaries 1.6–1.8 (ICM scan, printed p. 49) (not read; unverified). -/
def part (e : S) : AddSubmonoid S :=
  (AddSubmonoid.multiples e).saturation.toAddSubmonoid

/-- In a commutative monoid, $x$ belongs to the bounded part for $e$ if and only if
$x+z=ne$ for some element $z$ and some positive integer $n$.

Source: Alfred Tarski, *Algebraische Fassung des Maßproblems*, Fund. Math. 31 (1938),
[DOI 10.4064/fm-31-1-207-223](https://doi.org/10.4064/fm-31-1-207-223), §1, Definitions 1.1
and 1.5 and Corollaries 1.6–1.8 (ICM scan, printed p. 49) (not read; unverified). -/
theorem mem_part_iff (e x : S) : x ∈ part e ↔ ∃ n : ℕ, 0 < n ∧ below x (n • e) := by
  change x ∈ (AddSubmonoid.multiples e).saturation ↔ _
  rw [AddSubmonoid.mem_saturation_iff]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨n, hn⟩ := (AddSubmonoid.mem_multiples_iff _ _).mp hz
    exact ⟨n + 1, Nat.succ_pos _, z + e, by rw [← add_assoc, ← hn, succ_nsmul]⟩
  · rintro ⟨n, _, z, hz⟩
    exact ⟨z, (AddSubmonoid.mem_multiples_iff _ _).mpr ⟨n, hz.symm⟩⟩

/-- In the Grothendieck group of the bounded part for $e$ in a commutative monoid,
$x$ precedes $y$ when adding an element of the image submonoid to $x$ gives $y$.
On the image itself this is the preorder of the cancellation quotient.

Source: Alfred Tarski, *Algebraische Fassung des Maßproblems*, Fund. Math. 31 (1938),
[DOI 10.4064/fm-31-1-207-223](https://doi.org/10.4064/fm-31-1-207-223), §1, Definitions 1.1
and 1.5 and Corollaries 1.6–1.8 (ICM scan, printed p. 49) (not read; unverified). -/
def cmp (e : S) (x y : GrothendieckAddGroup (part e)) : Prop :=
  ∃ t ∈ (⊤ : AddSubmonoid (part e)).map of, x + t = y

/-- Let $e$ belong to a commutative monoid $A$. The submonoid $B$ of elements below some
positive multiple of $e$ contains $e$, and a sum belongs to $B$ exactly when both summands do.
Comparison by addition of an image element is reflexive and transitive on the Grothendieck
group of $B$. For $x,y\in B$, their images are equal exactly when $x+ke=y+ke$ for some
positive integer $k$. The image of $x$ precedes that of $y$ exactly when $x+c$ is below
$y+c$ in $A$ for some $c\in B$, equivalently when $x+ke$ is below $y+ke$ in $A$ for some
positive integer $k$.

Source: Alfred Tarski, *Algebraische Fassung des Maßproblems*, Fund. Math. 31 (1938),
[DOI 10.4064/fm-31-1-207-223](https://doi.org/10.4064/fm-31-1-207-223), §1, Definitions 1.1
and 1.5 and Corollaries 1.6–1.8 (ICM scan, printed p. 49) (not read; unverified). -/
theorem tests {A : Type*} [AddCommMonoid A] (e : A) :
    e ∈ part e ∧ (∀ a b, a + b ∈ part e ↔ a ∈ part e ∧ b ∈ part e) ∧
    (∀ x, cmp e x x) ∧ (∀ x y z, cmp e x y → cmp e y z → cmp e x z) ∧
    ∀ x y : part e,
      (of x = of y ↔ ∃ k : ℕ, 0 < k ∧ (x : A) + k • e = (y : A) + k • e) ∧
      (cmp e (of x) (of y) ↔ ∃ c : part e, below ((x : A) + c) ((y : A) + c)) ∧
      (cmp e (of x) (of y) ↔ ∃ k : ℕ, 0 < k ∧ below ((x : A) + k • e) ((y : A) + k • e)) := by
  have he : e ∈ part e :=
    AddSubmonoid.le_toAddSubmonoid_saturation (AddSubmonoid.mem_multiples e)
  have mem (a b : A) : a + b ∈ part e ↔ a ∈ part e ∧ b ∈ part e :=
    (AddSubmonoid.multiples e).saturation.addSaturated.add_mem_iff
  refine ⟨he, mem, fun x => ⟨0, zero_mem _, add_zero x⟩, ?_, ?_⟩
  · rintro x y z ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, add_mem ha hb, (add_assoc _ _ _).symm⟩
  intro x y
  have rep : cmp e (of x) (of y) ↔ ∃ c : part e, below ((x : A) + c) ((y : A) + c) := by
    constructor
    · rintro ⟨_, ⟨z, _, rfl⟩, h⟩
      rw [← map_add, of_eq_of_iff] at h
      obtain ⟨c, hc⟩ := h
      exact ⟨c, z, by rw [add_right_comm]; exact congrArg Subtype.val hc⟩
    · rintro ⟨c, z, hz⟩
      have hmem : z ∈ part e := ((mem _ z).mp (by
        rw [hz]
        exact (part e).add_mem y.property c.property)).2
      let w : part e := ⟨z, hmem⟩
      refine ⟨of w, ⟨w, AddSubmonoid.mem_top _, rfl⟩, ?_⟩
      rw [← map_add, of_eq_of_iff]
      exact ⟨c, Subtype.ext (show (x : A) + z + c = (y : A) + c by rwa [add_right_comm])⟩
  refine ⟨?_, rep, rep.trans ?_⟩
  · rw [of_eq_of_iff]
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨k, hk, w, hw⟩ := (mem_part_iff e c).mp c.property
      refine ⟨k, hk, ?_⟩
      rw [← hw, ← add_assoc, ← add_assoc]
      exact congrArg (fun a : part e => (a : A) + w) hc
    · rintro ⟨k, _, h⟩
      exact ⟨⟨_, (part e).nsmul_mem he k⟩, Subtype.ext h⟩
  · constructor
    · rintro ⟨c, z, h⟩
      obtain ⟨k, hk, w, hw⟩ := (mem_part_iff e c).mp c.property
      refine ⟨k, hk, z, ?_⟩
      rw [← hw, ← add_assoc, ← add_assoc, add_right_comm _ w z, h]
    · rintro ⟨k, _, h⟩
      exact ⟨⟨_, (part e).nsmul_mem he k⟩, h⟩

end BoundedPart
