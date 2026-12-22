/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import MathlibExt.GroupTheory.GroupGeneralizedPostCorrespondence
public import MathlibExt.GroupTheory.WordProblemSolvableShared

import Mathlib.Tactic.Group

/-!
# Generalized Post correspondence for a finitely generated group

This module proves `gpcp_linearTimeEquivalent_restricted`: generalized Post correspondence is
equivalent to its restriction `b₁ = a₂ = b₂ = 1` by fixed group-word templates. The forward
templates send `gᵢ` to `(b₂ b₁⁻¹) gᵢ (b₂ b₁⁻¹)⁻¹`, keep `hᵢ`, send `a₁` to `a₂⁻¹ a₁ b₁ b₂⁻¹` and
the other constants to the empty word; the reverse templates are the identity.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.GroupGeneralizedPostCorrespondenceWanted

open MathlibExt.GroupTheory.WordProblemSolvableShared (Word)

/-- A nonempty sequence of pairs and four constants, represented by signed words on `k`
generators. -/
structure Instance (k : ℕ) where
  first : Word k × Word k
  rest : List (Word k × Word k)
  leftPrefix : Word k
  leftSuffix : Word k
  rightPrefix : Word k
  rightSuffix : Word k

/-- The positive number of pairs in an instance. -/
def pairCount {k : ℕ} (i : Instance k) : ℕ := i.rest.length + 1

/-- The yes-predicate of GPCP for a map `A` from the `k` generators to a group: after evaluating
the input words under `A`, there is a free-group word `w` on `n` letters, `n` the number of pairs,
with `a₁ w(g₁, …, gₙ) b₁ = a₂ w(h₁, …, hₙ) b₂`. The word `w` may contain inverse letters and may
be the empty word. Any map `A` is accepted. This defines a decision problem without asserting that
an algorithm deciding it exists. -/
def gpcp {G : Type*} [Group G] {k : ℕ} (A : Fin k → G) (i : Instance k) : Prop :=
  GroupGeneralizedPostCorrespondence.Solvable (n := i.rest.length)
    (fun j => FreeGroup.lift A (FreeGroup.mk ((i.first :: i.rest)[j].1)))
    (fun j => FreeGroup.lift A (FreeGroup.mk ((i.first :: i.rest)[j].2)))
    (FreeGroup.lift A (FreeGroup.mk i.leftPrefix))
    (FreeGroup.lift A (FreeGroup.mk i.leftSuffix))
    (FreeGroup.lift A (FreeGroup.mk i.rightPrefix))
    (FreeGroup.lift A (FreeGroup.mk i.rightSuffix))

/-- GPCP with at most `n` pairs; positivity is built into `Instance`. -/
def gpcpAtMost {G : Type*} [Group G] {k : ℕ} (A : Fin k → G)
    (n : ℕ) (i : Instance k) : Prop :=
  pairCount i ≤ n ∧ gpcp A i

/-- The restriction `b₁ = a₂ = b₂ = 1`, represented by empty constant words. -/
def IsRestricted {k : ℕ} (i : Instance k) : Prop :=
  i.leftSuffix = [] ∧ i.rightPrefix = [] ∧ i.rightSuffix = []

/-- The inputs to the restricted decision problem: the instances whose left suffix, right prefix
and right suffix are the empty word. Nonempty words that evaluate to the identity do not
qualify. -/
abbrev RestrictedInstance (k : ℕ) := {i : Instance k // IsRestricted i}

/-- Substitute signed words into a group-word template, using reversed inverse words for
negative letters. -/
def substitute {m k : ℕ} (t : Word m) (s : Fin m → Word k) : Word k :=
  t.flatMap (fun p => if p.2 then s p.1 else FreeGroup.invRev (s p.1))

/-- Fixed templates for each output pair and each output constant. The pair templates use
`(gᵢ, hᵢ, a₁, b₁, a₂, b₂)`; the constant templates use `(a₁, b₁, a₂, b₂)`. -/
structure Templates where
  left : Word 6
  right : Word 6
  leftPrefix : Word 4
  leftSuffix : Word 4
  rightPrefix : Word 4
  rightSuffix : Word 4

/-- Apply templates to an instance: each output pair substitutes its two input entries and the
four input constants `(a₁, b₁, a₂, b₂)` into the two pair templates, in the same position and
without adding pairs, and each output constant substitutes the four input constants into its own
template. -/
def applyTemplates {k : ℕ} (t : Templates) (i : Instance k) : Instance k :=
  let constants := ![i.leftPrefix, i.leftSuffix, i.rightPrefix, i.rightSuffix]
  let pair := fun p : Word k × Word k =>
    let inputs := ![p.1, p.2, i.leftPrefix, i.leftSuffix, i.rightPrefix, i.rightSuffix]
    (substitute t.left inputs, substitute t.right inputs)
  { first := pair i.first
    rest := i.rest.map pair
    leftPrefix := substitute t.leftPrefix constants
    leftSuffix := substitute t.leftSuffix constants
    rightPrefix := substitute t.rightPrefix constants
    rightSuffix := substitute t.rightSuffix constants }

/-- A unit-cost group-operation bound for applying templates to `n` pairs: each template letter
costs at most one inversion and one multiplication. Also charge one step per pair and one for
initialization. Input elements are atoms in this model; expanding or copying their signed-word
representatives is not charged by this bound. -/
def templateWork (t : Templates) (n : ℕ) : ℕ :=
  (2 * (t.left.length + t.right.length) + 1) * n +
    2 * (t.leftPrefix.length + t.leftSuffix.length +
      t.rightPrefix.length + t.rightSuffix.length) + 1

section Helpers

/-- The forward normalization templates. -/
private def fwd : Templates where
  left := [(5, true), (3, false), (0, true), (3, true), (5, false)]
  right := [(1, true)]
  leftPrefix := [(2, false), (0, true), (1, true), (3, false)]
  leftSuffix := []
  rightPrefix := []
  rightSuffix := []

/-- The reverse templates: the identity on restricted instances. -/
private def bwd : Templates where
  left := [(0, true)]
  right := [(1, true)]
  leftPrefix := [(0, true)]
  leftSuffix := []
  rightPrefix := []
  rightSuffix := []

private lemma lift_mk_substitute {G : Type*} [Group G] {m k : ℕ} (A : Fin k → G)
    (t : Word m) (s : Fin m → Word k) :
    FreeGroup.lift A (FreeGroup.mk (substitute t s)) =
      (t.map fun p => cond p.2 (FreeGroup.lift A (FreeGroup.mk (s p.1)))
        (FreeGroup.lift A (FreeGroup.mk (s p.1)))⁻¹).prod := by
  induction t with
  | nil => simp [substitute]
  | cons p t ih =>
    obtain ⟨j, b⟩ := p
    have hs : substitute ((j, b) :: t) s =
        (if b then s j else FreeGroup.invRev (s j)) ++ substitute t s := by
      simp [substitute]
    rw [hs, ← FreeGroup.mul_mk, map_mul, ih]
    cases b <;> simp [← FreeGroup.inv_mk]

private lemma getElem_cons_map {α β : Type*} (f : α → β) (a : α) (l : List α) (j : ℕ)
    (h : j < (f a :: l.map f).length) :
    (f a :: l.map f)[j] = f ((a :: l)[j]'(by simpa using h)) := by
  cases j with
  | zero => rfl
  | succ j => simp

private lemma solvable_cast {G : Type*} [Group G] {n m : ℕ} (h : m = n)
    (l r : Fin (n + 1) → G) (l' r' : Fin (m + 1) → G)
    (hl : ∀ (j : ℕ) (h₁ : j < m + 1) (h₂ : j < n + 1), l' ⟨j, h₁⟩ = l ⟨j, h₂⟩)
    (hr : ∀ (j : ℕ) (h₁ : j < m + 1) (h₂ : j < n + 1), r' ⟨j, h₁⟩ = r ⟨j, h₂⟩)
    {a b c d a' b' c' d' : G} (ha : a' = a) (hb : b' = b) (hc : c' = c) (hd : d' = d) :
    GroupGeneralizedPostCorrespondence.Solvable l' r' a' b' c' d' ↔
      GroupGeneralizedPostCorrespondence.Solvable l r a b c d := by
  subst h ha hb hc hd
  have h1 : l' = l := funext fun j => hl j.1 j.2 j.2
  have h2 : r' = r := funext fun j => hr j.1 j.2 j.2
  rw [h1, h2]

private lemma solvable_normalize {G : Type*} [Group G] {n : ℕ}
    (g h : Fin (n + 1) → G) (a₁ b₁ a₂ b₂ : G) :
    GroupGeneralizedPostCorrespondence.Solvable g h a₁ b₁ a₂ b₂ ↔
      GroupGeneralizedPostCorrespondence.Solvable
        (fun j => (b₂ * b₁⁻¹) * g j * (b₂ * b₁⁻¹)⁻¹) h (a₂⁻¹ * a₁ * b₁ * b₂⁻¹) 1 1 1 := by
  have hc : ∀ w : FreeGroup (Fin (n + 1)),
      FreeGroup.lift (fun j => (b₂ * b₁⁻¹) * g j * (b₂ * b₁⁻¹)⁻¹) w =
        (b₂ * b₁⁻¹) * FreeGroup.lift g w * (b₂ * b₁⁻¹)⁻¹ := by
    intro w
    induction w using FreeGroup.induction_on with
    | one => simp
    | of j => simp
    | inv_of j _ => simp; group
    | mul x y hx hy => rw [map_mul, map_mul, hx, hy]; group
  unfold GroupGeneralizedPostCorrespondence.Solvable
    GroupGeneralizedPostCorrespondence.IsSolution
  refine exists_congr fun w => ?_
  rw [hc]
  constructor
  · intro hw
    calc a₂⁻¹ * a₁ * b₁ * b₂⁻¹ * (b₂ * b₁⁻¹ * FreeGroup.lift g w * (b₂ * b₁⁻¹)⁻¹) * 1
        = a₂⁻¹ * (a₁ * FreeGroup.lift g w * b₁) * b₂⁻¹ := by group
      _ = 1 * FreeGroup.lift h w * 1 := by rw [hw]; group
  · intro hw
    calc a₁ * FreeGroup.lift g w * b₁
        = a₂ * (a₂⁻¹ * a₁ * b₁ * b₂⁻¹ *
            (b₂ * b₁⁻¹ * FreeGroup.lift g w * (b₂ * b₁⁻¹)⁻¹) * 1) * b₂ := by group
      _ = a₂ * FreeGroup.lift h w * b₂ := by rw [hw]; group

private lemma gpcp_fwd {G : Type*} [Group G] {k : ℕ} (A : Fin k → G) (i : Instance k) :
    gpcp A i ↔ gpcp A (applyTemplates fwd i) := by
  have key : ∀ (j : ℕ)
      (h₁ : j < ((applyTemplates fwd i).first :: (applyTemplates fwd i).rest).length)
      (h₂ : j < (i.first :: i.rest).length),
      ((applyTemplates fwd i).first :: (applyTemplates fwd i).rest)[j] =
        (substitute fwd.left ![((i.first :: i.rest)[j]).1, ((i.first :: i.rest)[j]).2,
            i.leftPrefix, i.leftSuffix, i.rightPrefix, i.rightSuffix],
          substitute fwd.right ![((i.first :: i.rest)[j]).1, ((i.first :: i.rest)[j]).2,
            i.leftPrefix, i.leftSuffix, i.rightPrefix, i.rightSuffix]) := by
    intro j h₁ h₂
    cases j with
    | zero => rfl
    | succ j => simp [applyTemplates]
  unfold gpcp
  refine (solvable_normalize _ _ _ _ _ _).trans ?_
  refine (solvable_cast (m := (applyTemplates fwd i).rest.length) (List.length_map _) _ _ _ _
    (fun j h₁ h₂ => ?_) (fun j h₁ h₂ => ?_) ?_ ?_ ?_ ?_).symm
  · simp only [Fin.getElem_fin]
    rw [key _ _ (by simpa using h₂), lift_mk_substitute]
    simp [fwd]
    group
  · simp only [Fin.getElem_fin]
    rw [key _ _ (by simpa using h₂), lift_mk_substitute]
    simp [fwd]
  · simp only [applyTemplates]
    rw [lift_mk_substitute]
    simp [fwd]
    group
  all_goals simp [applyTemplates, fwd, substitute]

end Helpers

-- The generation hypothesis of the frozen interface is not needed by the proof.
set_option linter.unusedVariables false in
/-- **Normalization of generalized Post correspondence instances by fixed templates.**
Generalized Post correspondence for a group generated by the finite alphabet `A`:
`gpcp A i` asks for `w : FreeGroup (Fin (pairCount i))` satisfying
`a₁ * w(g₁, …, gₙ) * b₁ = a₂ * w(h₁, …, hₙ) * b₂`. Inverse letters and the
empty word are allowed. `gpcpAtMost A n` restricts inputs to at most `n` pairs.

The problem is equivalent to its restriction `b₁ = a₂ = b₂ = 1` by uniform fixed
group-word templates, independent of the group, its generators, and the number of pairs.
One possible forward normalization uses `b = b₁ * b₂⁻¹`, `gᵢ' = b⁻¹ * gᵢ * b`, `hᵢ' = hᵢ`
and `a₁' = a₂⁻¹ * a₁ * b`; the reverse map can be inclusion. Both maps preserve the number of
pairs, so they apply to every bounded restriction.

The source's version is Myasnikov, Nikolaev and Ushakov, Lemma 2.1: "For any group G GPCP(G) is
linear time equivalent to the restriction of GPCP(G) where the constants b₁, b₂, a₂ are all equal
to 1." The formal target here is a bound of `O(pairCount + 1)` atomic group operations, given by
fixed templates and `templateWork`; it is not a running-time bound in the total length of the
signed-word encoding, where writing the expanded conjugates can take quadratic time. All input
elements are represented by signed words over the finite generating alphabet.

Source: A. Myasnikov, A. Nikolaev and A. Ushakov, "The Post correspondence problem in groups",
Journal of Group Theory 17 (2014), no. 6, 991–1008, §2.2 and Lemma 2.1;
https://doi.org/10.1515/jgth-2014-0022, https://arxiv.org/abs/1310.5246v2. -/
public theorem gpcp_linearTimeEquivalent_restricted :
    ∃ t u : Templates, ∃ c : ℕ,
      (∀ (k : ℕ) (i : Instance k),
        IsRestricted (applyTemplates t i) ∧
        pairCount (applyTemplates t i) = pairCount i ∧
        templateWork t (pairCount i) ≤ c * (pairCount i + 1)) ∧
      (∀ (k : ℕ) (j : RestrictedInstance k),
        applyTemplates u j.val = j.val ∧
        templateWork u (pairCount j.val) ≤ c * (pairCount j.val + 1)) ∧
      ∀ (G : Type*) [Group G] (k : ℕ) (A : Fin k → G)
        (hA : Subgroup.closure (Set.range A) = ⊤) (i : Instance k),
        gpcp A i ↔ gpcp A (applyTemplates t i) := by
  refine ⟨fwd, bwd, 13, fun k i => ⟨?_, ?_, ?_⟩, fun k j => ⟨?_, ?_⟩, ?_⟩
  · simp [IsRestricted, applyTemplates, fwd, substitute]
  · simp [pairCount, applyTemplates]
  · simp only [templateWork, fwd, List.length_cons, List.length_nil]
    omega
  · obtain ⟨⟨first, rest, a₁, b₁, a₂, b₂⟩, h₁, h₂, h₃⟩ := j
    simp only at h₁ h₂ h₃
    subst h₁ h₂ h₃
    simp [applyTemplates, bwd, substitute]
  · simp only [templateWork, bwd, List.length_cons, List.length_nil]
    omega
  · intro G _ k A _ i
    exact gpcp_fwd A i

end MathlibExt.GroupTheory.GroupGeneralizedPostCorrespondenceWanted
