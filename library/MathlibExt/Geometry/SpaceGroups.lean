/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# 230 space groups (Fedorov 1891 / Schoenflies 1891)

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Geometry.SpaceGroups` —
space_groups_230 (manifest `manifests/problems/space_groups_230.toml`, rev 1, submitter Kim
Morrison, status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: removed the `@[eval_problem]` marker and
`EvalTools.Markers`, took the definitions shared with other problems from
`MathlibExt.Geometry.CrystallographicShared`, placed the other declarations in
the `MathlibExt.Geometry.SpaceGroupsWanted` namespace, and added a proof. Mathematical statements
are unchanged. Source: E. Fedorov, 'Симметрія правильныхъ системъ фигуръ' (Symmetry of regular
systems of figures), Trans. Min. Soc. St. Petersburg 28 (1891) 1–146; A. Schoenflies,
*Krystallsysteme und Krystallstructur*, Teubner 1891, independently. Listed as §94 in O. Knill,
*Some Fundamental Theorems in Mathematics*
(https://arxiv.org/abs/1807.08416).
-/
module

public import MathlibExt.Geometry.CrystallographicShared
import MathlibExt.Geometry.SpaceGroups.Models

@[expose] public section

open MathlibExt.Geometry.CrystallographicShared

namespace MathlibExt.Geometry.SpaceGroupsWanted
namespace Geometry
namespace SpaceGroupsProblem

/-!
# 230 space groups (Fedorov 1891 / Schoenflies 1891)

In dimension 3, there are exactly 230 space groups, reducing to 219 if
enantiomorphic (chiral) pairs are identified, with 65 of the 230 being
*Sohncke* groups — those whose isometries are all orientation-
preserving. §94 in Knill's *Some Fundamental Theorems in Mathematics*;
main work due to E. Fedorov (1891) and A. Schoenflies (1891),
independently.

The three counts correspond to two equivalences on crystallographic
groups: `AffinelyEquivalent` (Aff(ℝ³)-conjugacy, count = 219) and
`AffOPEquivalent` (orientation-preserving Aff(ℝ³)-conjugacy, count =
230). The "65 Sohncke groups" count restricts the underlying groups to
those whose elements are all orientation-preserving isometries.

The theorem `space_groups` proves the three counts, 230, 219 and 65.
-/

set_option linter.dupNamespace false in
/-- **Euclidean space $\mathbb{R}^d$ for the space-group problem.** For a natural number $d$, this
is the $d$-dimensional real Euclidean space $\mathbb{R}^d$ with its standard inner product. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

set_option linter.dupNamespace false in
/-- **Orientation-preserving isometry.** An affine isometry of the Euclidean space $\mathbb{R}^d$
is orientation-preserving if its linear part has positive determinant. -/
def IsOrientationPreservingIsom {d : ℕ} (g : EuclideanIsom d) : Prop :=
  0 < (g.toAffineEquiv.linear.det : ℝ)

set_option linter.dupNamespace false in
/-- **Orientation-preserving affine equivalence.** Two subgroups $G_1$ and $G_2$ of the group of
affine isometries of the Euclidean space $\mathbb{R}^d$ are orientation-preserving affinely
equivalent if there is an affine bijection $\varphi$ of $\mathbb{R}^d$ whose linear part has
positive determinant such that $\{\varphi g \varphi^{-1} : g \in G_1\} = G_2$ as sets of affine
maps of $\mathbb{R}^d$. -/
def AffOPEquivalent {d : ℕ} (G₁ G₂ : Subgroup (EuclideanIsom d)) : Prop :=
  ∃ φ : AffineGroup d, 0 < (φ.linear.det : ℝ) ∧
    {h : AffineGroup d | ∃ g ∈ G₁, h = φ * g.toAffineEquiv * φ⁻¹} =
    {h : AffineGroup d | ∃ g ∈ G₂, h = g.toAffineEquiv}

set_option linter.dupNamespace false in
/-- **Number of orientation-preserving affine classes of crystallographic groups.** For a natural
number $d$, this is the number, in $\mathbb{N} \cup \{\infty\}$, of classes of $d$-dimensional
crystallographic groups under orientation-preserving affine equivalence. Here a crystallographic
group is a subgroup $G$ of the group of affine isometries of $\mathbb{R}^d$ that is discrete (for
every point $x$ and every $\varepsilon > 0$ only finitely many $g \in G$ satisfy
$\operatorname{dist}(g x, x) \le \varepsilon$) and contains translations by $d$ linearly
independent vectors. -/
noncomputable def crystallographicCountOP (d : ℕ) : ℕ∞ :=
  Set.encard {S : Set (CrystallographicGroup d) |
    ∃ G₀ : CrystallographicGroup d,
      S = {H : CrystallographicGroup d | AffOPEquivalent G₀.1 H.1}}

set_option linter.dupNamespace false in
/-- **Number of orientation-preserving affine classes of orientation-preserving crystallographic
groups.** For a natural number $d$, this is the number, in $\mathbb{N} \cup \{\infty\}$, of classes
under orientation-preserving affine equivalence of those $d$-dimensional crystallographic groups
all of whose elements are orientation-preserving isometries. Here a crystallographic group is a
subgroup $G$ of the group of affine isometries of $\mathbb{R}^d$ that is discrete (for every
point $x$ and every $\varepsilon > 0$ only finitely many $g \in G$ satisfy
$\operatorname{dist}(g x, x) \le \varepsilon$) and contains translations by $d$ linearly
independent vectors. -/
noncomputable def crystallographicCountOPOnly (d : ℕ) : ℕ∞ :=
  Set.encard {S : Set { G : CrystallographicGroup d //
                          ∀ g, g ∈ G.1 → IsOrientationPreservingIsom g } |
    ∃ G₀ : { G : CrystallographicGroup d //
              ∀ g, g ∈ G.1 → IsOrientationPreservingIsom g },
      S = {H | AffOPEquivalent G₀.1.1 H.1.1}}

/-! ### Orientation-preserving affine conjugacy -/

open MathlibExt.Geometry.SpaceGroups
open MathlibExt.Geometry.Wallpaper (conjBy conjBy_mul conjBy_one toAff AffConj)

/-- The groups $\Gamma$ and $\Gamma'$ of invertible affine maps of $\mathbb{R}^3$ satisfy $\varphi
\Gamma \varphi^{-1} = \Gamma'$ for some invertible affine map $\varphi$ of $\mathbb{R}^3$ whose
linear part has positive determinant. -/
private def PosConj (Γ Γ' : Subgroup (AffineGroup 3)) : Prop :=
  ∃ φ : AffineGroup 3, 0 < (φ.linear.det : ℝ) ∧ conjBy φ Γ = Γ'

/-- If the linear parts of two affine maps have positive determinants, so has that of their product.
-/
private theorem det_mul_pos {φ ψ : AffineGroup 3} (hφ : 0 < (φ.linear.det : ℝ))
    (hψ : 0 < (ψ.linear.det : ℝ)) : 0 < ((φ * ψ).linear.det : ℝ) := by
  have h : (φ * ψ).linear = φ.linear * ψ.linear := map_mul AffineEquiv.linearHom φ ψ
  rw [h, map_mul, Units.val_mul]
  exact mul_pos hφ hψ

/-- The determinant of the linear part of $\varphi^{-1}$ is the inverse of that of $\varphi$. -/
private theorem det_inv (φ : AffineGroup 3) :
    (φ⁻¹.linear.det : ℝ) = (φ.linear.det : ℝ)⁻¹ := by
  have h : φ⁻¹.linear = φ.linear⁻¹ := map_inv AffineEquiv.linearHom φ
  rw [h, map_inv, Units.val_inv_eq_inv_val]

/-- The linear parts of $\varphi g \varphi^{-1}$ and of $g$ have the same determinant. -/
private theorem det_conj (φ g : AffineGroup 3) :
    ((φ * g * φ⁻¹).linear.det : ℝ) = (g.linear.det : ℝ) := by
  have h : (φ * g * φ⁻¹).linear = φ.linear * g.linear * φ.linear⁻¹ := by
    refine (map_mul AffineEquiv.linearHom (φ * g) φ⁻¹).trans ?_
    rw [map_mul, map_inv]
    rfl
  rw [h, map_mul, map_mul, map_inv, mul_comm φ.linear.det, mul_inv_cancel_right]

/-- `PosConj` is reflexive. -/
private theorem PosConj.refl (Γ : Subgroup (AffineGroup 3)) : PosConj Γ Γ :=
  ⟨1, by
    change 0 < ((LinearEquiv.det (1 : E 3 ≃ₗ[ℝ] E 3) : ℝˣ) : ℝ)
    simp, conjBy_one Γ⟩

/-- `PosConj` is symmetric. -/
private theorem PosConj.symm {Γ Γ' : Subgroup (AffineGroup 3)} (h : PosConj Γ Γ') :
    PosConj Γ' Γ := by
  obtain ⟨φ, hφ, rfl⟩ := h
  refine ⟨φ⁻¹, ?_, by rw [← conjBy_mul, inv_mul_cancel, conjBy_one]⟩
  rw [det_inv]
  exact inv_pos.mpr hφ

/-- `PosConj` is transitive. -/
private theorem PosConj.trans {Γ₁ Γ₂ Γ₃ : Subgroup (AffineGroup 3)} (h₁ : PosConj Γ₁ Γ₂)
    (h₂ : PosConj Γ₂ Γ₃) : PosConj Γ₁ Γ₃ := by
  obtain ⟨φ, hφ, rfl⟩ := h₁
  obtain ⟨ψ, hψ, rfl⟩ := h₂
  exact ⟨ψ * φ, det_mul_pos hψ hφ, conjBy_mul ψ φ Γ₁⟩

/-- Two groups of isometries are orientation-preserving affinely equivalent if and only if the
groups of their elements, seen as affine maps, satisfy `PosConj`. -/
private theorem affOPEquivalent_iff {G₁ G₂ : Subgroup (EuclideanIsom 3)} :
    AffOPEquivalent G₁ G₂ ↔ PosConj (toAff G₁) (toAff G₂) := by
  refine exists_congr fun φ ↦ and_congr_right fun _ ↦ ?_
  have h₁ : {h : AffineGroup 3 | ∃ g ∈ G₁, h = φ * g.toAffineEquiv * φ⁻¹} =
      (conjBy φ (toAff G₁) : Set (AffineGroup 3)) := by
    ext h
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨g, hg, rfl⟩
  have h₂ : {h : AffineGroup 3 | ∃ g ∈ G₂, h = g.toAffineEquiv} =
      (toAff G₂ : Set (AffineGroup 3)) := by
    ext h
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g, hg, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g, hg, rfl⟩
  rw [h₁, h₂, SetLike.coe_set_eq]

/-! ### Counting classes -/

/-- Let $R$ be an equivalence relation on $X$ and $(M_i)_{i \in I}$ a finite family of elements of
$X$ such that $M_i$ is related to $M_j$ only if $i = j$, and every element of $X$ is related to some
$M_i$. The number of classes of $R$ is the number of elements of $I$. -/
private theorem encard_classes {X ι : Type*} [Fintype ι] {R : X → X → Prop} (hR : Equivalence R)
    (M : ι → X) (hinj : ∀ i j, R (M i) (M j) → i = j) (hsurj : ∀ x, ∃ i, R (M i) x) :
    Set.encard {S : Set X | ∃ x, S = {y | R x y}} = Fintype.card ι := by
  have hset : {S : Set X | ∃ x, S = {y | R x y}} = Set.range fun i ↦ {y | R (M i) y} := by
    ext S
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨i, hi⟩ := hsurj x
      exact ⟨i, Set.ext fun y ↦ ⟨hR.trans (hR.symm hi), hR.trans hi⟩⟩
    · rintro ⟨i, rfl⟩
      exact ⟨M i, rfl⟩
  have hinj' : Function.Injective fun i ↦ {y | R (M i) y} := fun i j h ↦ by
    have hj : M j ∈ {y | R (M j) y} := hR.refl (M j)
    exact hinj i j ((Set.ext_iff.mp h (M j)).mpr hj)
  rw [hset, hinj'.encard_range, ENat.card_eq_coe_fintype_card]

/-- For each row `i` of the catalogue there is a crystallographic group of isometries that satisfies
`PosConj` with the group of the row. -/
private theorem exists_posConj_rowGroup (i : Fin 230) :
    ∃ G : CrystallographicGroup 3, PosConj (toAff G.1) (rowGroup i) := by
  obtain ⟨G, hG, φ, hφ, h⟩ := exists_isCrystallographicGroup i
  exact ⟨⟨G, hG⟩, φ, by rwa [LinearEquiv.coe_det], h⟩

/-- Every crystallographic group of isometries satisfies `PosConj` with the group of a row of the
catalogue. -/
private theorem exists_posConj_of_group (G : CrystallographicGroup 3) :
    ∃ i, PosConj (toAff G.1) (rowGroup i) := by
  obtain ⟨i, φ, hφ, h⟩ := exists_conjBy_eq_rowGroup G.2
  exact ⟨i, φ, by rwa [LinearEquiv.coe_det], h⟩

/-- If the groups of the rows `i` and `j` satisfy `PosConj`, then `i = j`. -/
private theorem eq_of_posConj {i j : Fin 230} (h : PosConj (rowGroup i) (rowGroup j)) : i = j := by
  obtain ⟨φ, hφ, h⟩ := h
  exact eq_of_conjBy_rowGroup (by rwa [← LinearEquiv.coe_det]) h

/-- Let the crystallographic group $G$ satisfy `PosConj` with the group of row `i`. All elements of
$G$ are orientation-preserving if and only if `i < 54` or `219 ≤ i`. -/
private theorem forall_isOrientationPreservingIsom_iff {G : CrystallographicGroup 3} {i : Fin 230}
    (h : PosConj (toAff G.1) (rowGroup i)) :
    (∀ g, g ∈ G.1 → IsOrientationPreservingIsom g) ↔ i.val < 54 ∨ 219 ≤ i.val := by
  rw [← forall_det_pos_iff]
  obtain ⟨φ, -, h⟩ := h
  rw [← h]
  constructor
  · rintro hG _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    rw [← LinearEquiv.coe_det]
    exact (hG g hg).trans_eq (det_conj φ g.toAffineEquiv).symm
  · intro hG g hg
    have h1 := hG _ ⟨g.toAffineEquiv, ⟨g, hg, rfl⟩, rfl⟩
    rw [← LinearEquiv.coe_det] at h1
    exact h1.trans_eq (det_conj φ g.toAffineEquiv)

/-- For every family of groups of isometries, orientation-preserving affine equivalence of the
groups is an equivalence relation on the index set. -/
private theorem equivalence_affOPEquivalent {X : Type*} (f : X → Subgroup (EuclideanIsom 3)) :
    Equivalence fun x y ↦ AffOPEquivalent (f x) (f y) :=
  ⟨fun _ ↦ affOPEquivalent_iff.mpr (.refl _),
    fun h ↦ affOPEquivalent_iff.mpr (affOPEquivalent_iff.mp h).symm,
    fun h h' ↦ affOPEquivalent_iff.mpr ((affOPEquivalent_iff.mp h).trans
      (affOPEquivalent_iff.mp h'))⟩

/-- Some affine map whose linear part has negative determinant conjugates the group of row `i` to
the group of row `mirrorRow i`. -/
private theorem exists_affConj_mirrorRow (i : Fin 230) : ∃ φ : AffineGroup 3,
    (φ.linear.det : ℝ) < 0 ∧ conjBy φ (rowGroup i) = rowGroup ⟨mirrorRow i, mirrorRow_lt i.2⟩ := by
  obtain ⟨φ, hφ, h⟩ := exists_conjBy_rowGroup_mirrorRow i
  exact ⟨φ, by rwa [LinearEquiv.coe_det], h⟩

/-- If some invertible affine map conjugates the group of row `i` to the group of row `j`, then `i =
j` or `mirrorRow i = j`. -/
private theorem eq_or_mirrorRow_eq {i j : Fin 230} (h : AffConj (rowGroup i) (rowGroup j)) :
    i = j ∨ mirrorRow i = j := by
  obtain ⟨φ, h⟩ := h
  rcases lt_or_gt_of_ne (Units.ne_zero φ.linear.det) with hneg | hpos
  · obtain ⟨ψ, hψ, h'⟩ := exists_affConj_mirrorRow i
    refine Or.inr (congrArg Fin.val (eq_of_posConj
      (i := ⟨mirrorRow i, mirrorRow_lt i.2⟩) ⟨φ * ψ⁻¹, ?_, ?_⟩))
    · have h1 : (φ * ψ⁻¹).linear = φ.linear * ψ⁻¹.linear := map_mul AffineEquiv.linearHom _ _
      rw [h1, map_mul, Units.val_mul, det_inv]
      exact mul_pos_of_neg_of_neg hneg (inv_neg''.mpr hψ)
    · rw [← h', ← conjBy_mul, inv_mul_cancel_right, h]
  · exact Or.inl (eq_of_posConj ⟨φ, hpos, h⟩)

set_option linter.dupNamespace false in
/-- **The 230 space groups.** In dimension $3$ there are exactly $230$ classes of crystallographic
groups under orientation-preserving affine equivalence, exactly $219$ classes of crystallographic
groups under affine equivalence (conjugation by an arbitrary affine bijection of $\mathbb{R}^3$),
and exactly $65$ classes under orientation-preserving affine equivalence of crystallographic
groups all of whose elements are orientation-preserving isometries.

Source: E. Fedorov, 'Симметрія правильныхъ системъ фигуръ' (Symmetry of regular systems of figures),
Trans. Min. Soc. St. Petersburg 28 (1891) 1–146; A. Schoenflies, *Krystallsysteme und
Krystallstructur*, Teubner 1891, independently. Listed as §94 in O. Knill, *Some Fundamental
Theorems in Mathematics*
(https://arxiv.org/abs/1807.08416). Via
leanprover/lean-eval@38361be, problem `space_groups_230`. -/
theorem space_groups :
    crystallographicCountOP 3 = 230 ∧
      crystallographicCount 3 = 219 ∧
        crystallographicCountOPOnly 3 = 65 := by
  choose G hG using exists_posConj_rowGroup
  have hinj (i j : Fin 230) (h : AffOPEquivalent (G i).1 (G j).1) : i = j :=
    eq_of_posConj ((hG i).symm.trans ((affOPEquivalent_iff.mp h).trans (hG j)))
  have hsurj (H : CrystallographicGroup 3) :
      ∃ i, PosConj (toAff H.1) (rowGroup i) ∧ AffOPEquivalent (G i).1 H.1 := by
    obtain ⟨i, hi⟩ := exists_posConj_of_group H
    exact ⟨i, hi, affOPEquivalent_iff.mpr ((hG i).trans hi.symm)⟩
  have hconj {G₁ G₂ : Subgroup (EuclideanIsom 3)} (h : PosConj (toAff G₁) (toAff G₂)) :
      AffinelyEquivalent G₁ G₂ :=
    Wallpaper.affinelyEquivalent_iff_affConj.mpr (h.imp fun _ ↦ And.right)
  have haff {i : Fin 230} : AffConj (toAff (G i).1) (rowGroup i) := (hG i).imp fun _ ↦ And.right
  refine ⟨?_, ?_, ?_⟩
  · refine (encard_classes (equivalence_affOPEquivalent Subtype.val) G hinj fun H ↦ ?_).trans
      (by simp)
    obtain ⟨i, -, h⟩ := hsurj H
    exact ⟨i, h⟩
  · refine (crystallographicCount_eq_of_classification
      (fun i : {i : Fin 230 // i.val < 219} ↦ G i) (fun i j h ↦ ?_) fun H ↦ ?_).trans ?_
    · have h1 := haff.symm.trans ((Wallpaper.affinelyEquivalent_iff_affConj.mp h).trans haff)
      obtain ⟨⟨i, hi⟩, hi'⟩ := i
      obtain ⟨⟨j, hj⟩, hj'⟩ := j
      rcases eq_or_mirrorRow_eq h1 with h2 | h2
      · exact Subtype.ext h2
      · refine Subtype.ext (Fin.ext ?_)
        simp only [mirrorRow] at h2 hi' hj' ⊢
        split_ifs at h2 <;> omega
    · obtain ⟨i, hi, h⟩ := hsurj H
      by_cases h' : i.val < 219
      · exact ⟨⟨i, h'⟩, hconj (affOPEquivalent_iff.mp h)⟩
      · refine ⟨⟨⟨mirrorRow i, mirrorRow_lt i.2⟩, ?_⟩, ?_⟩
        · simp only [mirrorRow]
          split_ifs <;> omega
        · obtain ⟨φ, -, hφ⟩ := exists_affConj_mirrorRow i
          refine Wallpaper.affinelyEquivalent_iff_affConj.mpr
            (haff.trans (AffConj.symm ⟨φ, hφ⟩ |>.trans ?_))
          exact AffConj.symm (hi.imp fun _ ↦ And.right)
    · rw [Fintype.card_subtype]
      rfl
  · refine (encard_classes (equivalence_affOPEquivalent fun H :
      {G : CrystallographicGroup 3 // ∀ g, g ∈ G.1 → IsOrientationPreservingIsom g} ↦ H.1.1)
      (fun i : {i : Fin 230 // i.val < 54 ∨ 219 ≤ i.val} ↦
        ⟨G i, (forall_isOrientationPreservingIsom_iff (hG i)).mpr i.2⟩)
      (fun i j h ↦ Subtype.ext (hinj i j h)) fun H ↦ ?_).trans ?_
    · obtain ⟨i, hi, h⟩ := hsurj H.1
      exact ⟨⟨i, (forall_isOrientationPreservingIsom_iff hi).mp H.2⟩, h⟩
    · rw [Fintype.card_subtype]
      rfl

end SpaceGroupsProblem
end Geometry

end MathlibExt.Geometry.SpaceGroupsWanted
