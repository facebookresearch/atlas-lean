/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactification.OnePoint.PartialProperMap
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Tactic

/-! # Compactifying the square with its vertices deleted -/

@[expose] public noncomputable section
open Set Topology Filter OnePoint
namespace FourCorners

def square : Set (ℝ × ℝ) := Icc (-1, -1) (1, 1)
instance instCompactSpaceSquare : CompactSpace square :=
  isCompact_iff_compactSpace.mp isCompact_Icc

def height (p : square) : ℝ := min |p.val.1| |p.val.2|
lemma continuous_height : Continuous height := by unfold height; fun_prop

def domain : Set square := {p | height p < 1}
lemma isOpen_domain : IsOpen domain := isOpen_lt continuous_height continuous_const
instance instLocallyCompactSpaceDomain : LocallyCompactSpace domain :=
  isOpen_domain.locallyCompactSpace

lemma abs_bounds (p : square) : |p.val.1| ≤ 1 ∧ |p.val.2| ≤ 1 :=
  ⟨abs_le.mpr ⟨p.2.1.1, p.2.2.1⟩, abs_le.mpr ⟨p.2.1.2, p.2.2.2⟩⟩

lemma mem_domain (p : square) : p ∈ domain ↔ |p.val.1 * p.val.2| < 1 := by
  obtain ⟨hx, hy⟩ := abs_bounds p
  rw [abs_mul]; change min _ _ < _ ↔ _; rw [min_lt_iff]
  constructor
  · rintro (h | h)
    · exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans_lt h
    · exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans_lt h
  · contrapose!; rintro ⟨h, k⟩; rw [le_antisymm hx h, le_antisymm hy k, one_mul]

lemma not_mem_domain (p : square) : p ∉ domain ↔ |p.val.1| = 1 ∧ |p.val.2| = 1 := by
  obtain ⟨hx, hy⟩ := abs_bounds p
  change ¬ min _ _ < _ ↔ _; rw [not_lt, le_min_iff]; constructor
  · exact fun h => ⟨hx.antisymm h.1, hy.antisymm h.2⟩
  · rintro ⟨h, k⟩; exact ⟨h.ge, k.ge⟩

private def extension := PointedOnePointMap.ofOpenProperMap domain isOpen_domain
  (ContinuousMap.id domain) isProperMap_id

@[no_expose] def collapse : C(square, OnePoint domain) :=
  extension.extension.comp ⟨(↑), OnePoint.continuous_coe⟩

@[simp] lemma collapse_finite (x : domain) : collapse x.val = ↑x :=
  PointedOnePointMap.ofOpenProperMap_extension_coe domain isOpen_domain
    (ContinuousMap.id domain) isProperMap_id x

lemma collapse_vertex {x : square} (hx : x ∉ domain) : collapse x = ∞ :=
  PointedOnePointMap.ofOpenProperMap_extension_of_notMem domain isOpen_domain
    (ContinuousMap.id domain) isProperMap_id x hx

private lemma onto : Function.Surjective collapse := by
  intro x; induction x using OnePoint.rec with
  | infty =>
    let p : square := ⟨(1, 1), by norm_num [square, Prod.le_def]⟩
    exact ⟨p, collapse_vertex ((not_mem_domain p).mpr (by norm_num [p]))⟩
  | coe x => exact ⟨x.val, collapse_finite x⟩

lemma quotientMap : IsQuotientMap collapse :=
  IsQuotientMap.of_surjective_continuous onto collapse.continuous

lemma fibers (p q : square) : collapse p = collapse q ↔ p = q ∨ p ∉ domain ∧ q ∉ domain := by
  by_cases hp : p ∈ domain <;> by_cases hq : q ∈ domain
  · rw [collapse_finite ⟨p, hp⟩, collapse_finite ⟨q, hq⟩, OnePoint.coe_eq_coe]; simp [hp, hq]
  · rw [collapse_finite ⟨p, hp⟩, collapse_vertex hq]; simp [hp, ne_of_mem_of_not_mem hp hq]
  · rw [collapse_vertex hp, collapse_finite ⟨q, hq⟩]; simp [hq, ne_of_mem_of_not_mem hq hp |>.symm]
  · simp [collapse_vertex hp, collapse_vertex hq, hp, hq]

/- A quotient relation on the closed square, defined without using a compactification. -/
def cornerSetoid : Setoid square where
  r p q := p = q ∨ p ∉ domain ∧ q ∉ domain
  iseqv := ⟨fun _ => Or.inl rfl, fun h => h.elim (fun e => Or.inl e.symm)
    (fun h => Or.inr h.symm), by
      rintro x y z (rfl | h) (rfl | k)
      · exact Or.inl rfl
      · exact Or.inr k
      · exact Or.inr h
      · exact Or.inr ⟨h.1, k.2⟩⟩

/-- **The square without its vertices compactifies by identifying the four corners.**
Let $Q=[-1,1]^2$ and $D=\{(x,y)\in Q:|xy|<1\}$. The one-point compactification of $D$
is homeomorphic to the quotient of $Q$ that identifies its four vertices and makes no other
identifications. Each point of $D$ keeps its coordinates; the common corner class is infinity.

Source: Posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, Problem 19.5x(2), p. 102. -/
def compactification : Quotient cornerSetoid ≃ₜ OnePoint domain :=
  (Homeomorph.Quotient.congrRight (r' := Setoid.ker collapse) (fun x y => (fibers x y).symm)).trans
    quotientMap.homeomorph

@[simp] lemma compactification_mk (p : square) : compactification ⟦p⟧ = collapse p := rfl

def level (z : OnePoint domain) : ℝ := z.elim 1 (fun p => height p.val)

private lemma level_comp (p : square) : level (collapse p) = height p := by
  by_cases h : p ∈ domain
  · rw [collapse_finite ⟨p, h⟩]; rfl
  · rw [collapse_vertex h]; obtain ⟨hx, hy⟩ := (not_mem_domain p).mp h
    change 1 = min _ _; rw [hx, hy, min_self]

lemma continuous_level : Continuous level := by
  apply quotientMap.continuous_iff.mpr
  exact continuous_height.congr fun p => (level_comp p).symm

def collar (a : ℝ) : Set (OnePoint domain) := {z | a < level z}
lemma isOpen_collar (a : ℝ) : IsOpen (collar a) := isOpen_lt continuous_const continuous_level

/-- **Corner collars give a neighborhood base at the added point.**
In the one-point compactification of the square $[-1,1]^2$ without its four vertices,
let $0<a<1$. The open set consisting of infinity and the finite points with both
$|x|>a$ and $|y|>a$ is a neighborhood of infinity. These sets form a neighborhood base.

Source: Derived here for the compactification posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, Problem 19.5x(2), p. 102. -/
theorem basis : (𝓝 (∞ : OnePoint domain)).HasBasis (fun a : ℝ => 0 < a ∧ a < 1) collar := by
  constructor; intro U; constructor
  · intro h
    obtain ⟨O, sub, op, hin⟩ := mem_nhds_iff.mp h
    by_cases hne : Oᶜ.Nonempty
    · obtain ⟨p, hp, hmax⟩ :=
        op.isClosed_compl.isCompact.exists_isMaxOn hne continuous_level.continuousOn
      have hlt : level p < 1 := by
        induction p using OnePoint.rec with
        | infty => exact (hp hin).elim
        | coe x => exact x.property
      refine ⟨max (1/2) (level p), ⟨lt_max_of_lt_left (by norm_num), max_lt (by norm_num) hlt⟩, ?_⟩
      intro z hz; apply sub; by_contra hno
      exact (not_lt_of_ge (hmax hno)) ((le_max_right _ _).trans_lt hz)
    · exact ⟨1/2, by norm_num, fun z _ => sub (by by_contra hn; exact hne ⟨z, hn⟩)⟩
  · rintro ⟨a, ha, sub⟩; exact mem_of_superset ((isOpen_collar a).mem_nhds ha.2) sub

end FourCorners
