/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
public import MathlibExt.Combinatorics.SimpleGraph.VertexConnectivity
public import MathlibExt.Geometry.Polytope.Faces

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.GroupTheory.CosetCover
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import MathlibExt.Combinatorics.Graph.MengerVertex
import MathlibExt.Combinatorics.SimpleGraph.WhitneyConnectivity
import MathlibExt.Geometry.Polytope.Balinski

/-!
# Steinitz's theorem

A finite simple graph is the graph of a 3-dimensional convex polytope if and only if it is planar
and 3-connected (`GraphWanted.steinitz`).

## Outline of the proof

From graphs to polytopes, the module works with combinatorial maps (`CombMap`).

* `drawMap`, `drawMap_flow`: a straight-line drawing has a combinatorial map, and the conserved
  flows on its darts are the differences of face functions.
* `euler`, `Polyhedral.dual`: Euler's formula, and the dual map with its 3-connected graph.
* `exists_placement`: if some face is a triangle, positive edge weights place the vertices in the
  plane so that every vertex off this triangle is a weighted mean of its neighbours and no three
  vertices are collinear. Three disjoint paths show that the weights can be chosen.
* `OuterTriangle.count`, `Placement.corner_pos`, `Placement.inside_unique`: by a count of changes of
  direction, the other faces are convex and do not overlap.
* `Placement.exists_lift`, `Placement.lift_le`, `Placement.lift_eq`: heights over the vertices that
  make the faces planar and the surface convex.
* `Placement.polar`, `PolarPair.exists_polytope`: the lifted vertices span the polytope.
* `forward`: if no face is a triangle, some vertex has degree three, and the construction for the
  dual map gives the polar polytope (`PolarPair.of_dual`).

From polytopes to graphs, 3-connectivity is Balinski's theorem (`GraphWanted.balinski`), and a
central projection of the edges from a point outside the polytope is a drawing (`graph_planar`).
-/

namespace MathlibExt.Geometry.Polytope.Steinitz

/-! ### Combinatorial maps -/

section

open Finset

/-- A combinatorial map with vertices `V`, faces `F` and darts `D`. Each dart `d` has a source
`vt d`, a face `fc d` on its left and a reverse `α d`. The permutation `σ` turns a dart around its
source and `φ` moves it along its face. The darts at a vertex form one cycle of `σ`, and the darts
of a face form one cycle of `φ`. -/
private structure CombMap (V F D : Type*) where
  α : D → D
  σ : Equiv.Perm D
  φ : Equiv.Perm D
  vt : D → V
  fc : D → F
  αα : ∀ d, α (α d) = d
  α_ne : ∀ d, α d ≠ d
  σφ : ∀ d, σ (φ d) = α d
  vt_σ : ∀ d, vt (σ d) = vt d
  fc_φ : ∀ d, fc (φ d) = fc d
  vt_trans : ∀ d e, vt d = vt e → σ.SameCycle d e
  fc_trans : ∀ d e, fc d = fc e → φ.SameCycle d e
  vt_surj : Function.Surjective vt
  fc_surj : Function.Surjective fc

/-- A property that passes from `d` to `σ d` holds along the whole cycle. -/
private theorem cyc_ind {D : Type*} [Finite D] {σ : Equiv.Perm D} {P : D → Prop}
    (h : ∀ d, P d → P (σ d)) {d e : D} (hde : σ.SameCycle d e) (hd : P d) : P e := by
  obtain ⟨n, rfl⟩ := hde.exists_nat_pow_eq
  induction n with
  | zero => simpa using hd
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact h _ (ih ⟨n, by simp⟩)

/-- A property that holds somewhere and fails somewhere on a cycle turns off somewhere. -/
private theorem cyc_change {D : Type*} [Finite D] {σ : Equiv.Perm D} {P : D → Prop} {d e : D}
    (hde : σ.SameCycle d e) (hd : P d) (he : ¬ P e) : ∃ x, σ.SameCycle d x ∧ P x ∧ ¬ P (σ x) := by
  by_contra! h
  have := cyc_ind (P := fun x => σ.SameCycle d x ∧ P x) (σ := σ)
    (fun x hx => ⟨Equiv.Perm.sameCycle_apply_right.2 hx.1, h x hx.1 hx.2⟩) hde ⟨.refl _ _, hd⟩
  exact he this.2

namespace CombMap

variable {V F D : Type*} (M : CombMap V F D)

private theorem φ_eq (d : D) : M.φ d = M.σ.symm (M.α d) := by
  rw [← M.σφ d, Equiv.symm_apply_apply]

private theorem vt_φ (d : D) : M.vt (M.φ d) = M.vt (M.α d) := by
  rw [← M.vt_σ, M.σφ]

private theorem vt_αφ' (d : D) : M.vt (M.α (M.φ.symm d)) = M.vt d := by
  rw [← M.vt_φ, Equiv.apply_symm_apply]

private theorem vt_σ' (d : D) : M.vt (M.σ.symm d) = M.vt d := by
  rw [← M.vt_σ, Equiv.apply_symm_apply]

private theorem fc_φ' (d : D) : M.fc (M.φ.symm d) = M.fc d := by
  rw [← M.fc_φ, Equiv.apply_symm_apply]

private theorem vt_cycle [Finite D] {d e : D} (h : M.σ.SameCycle d e) : M.vt e = M.vt d :=
  cyc_ind (P := fun x => M.vt x = M.vt d) (fun x hx => by rw [M.vt_σ, hx]) h rfl

private theorem fc_cycle [Finite D] {d e : D} (h : M.φ.SameCycle d e) : M.fc e = M.fc d :=
  cyc_ind (P := fun x => M.fc x = M.fc d) (fun x hx => by rw [M.fc_φ, hx]) h rfl

/-- Sums along a face can be shifted by one step. -/
private theorem sum_face [Fintype D] [DecidableEq F] {A : Type*} [AddCommMonoid A] (f : F)
    (g : D → A) :
    ∑ d with M.fc d = f, g (M.φ d) = ∑ d with M.fc d = f, g d := by
  refine sum_bij (fun d _ => M.φ d) ?_ (fun _ _ _ _ h => M.φ.injective h) ?_ (fun _ _ => rfl)
  · intro d hd; simp only [mem_filter, mem_univ, true_and] at hd ⊢; rw [M.fc_φ, hd]
  · intro d hd; simp only [mem_filter, mem_univ, true_and] at hd ⊢
    exact ⟨M.φ.symm d, by rw [M.fc_φ', hd], by simp⟩

private theorem φ_α_σ (d : D) : M.φ (M.α (M.σ d)) = d := by
  rw [M.φ_eq, M.αα, Equiv.symm_apply_apply]

private theorem fc_ασ (d : D) : M.fc (M.α (M.σ d)) = M.fc d := by
  rw [← M.fc_φ, M.φ_α_σ]

/-- The dual map: vertices and faces change places. -/
private def dual : CombMap F V D where
  α := M.α
  σ := M.φ
  φ := ⟨fun d => M.α (M.σ (M.α d)), fun d => M.α (M.σ.symm (M.α d)),
    fun d => by simp [M.αα], fun d => by simp [M.αα]⟩
  vt := M.fc
  fc := fun d => M.vt (M.α d)
  αα := M.αα
  α_ne := M.α_ne
  σφ d := by
    change M.φ (M.α (M.σ (M.α d))) = _
    rw [M.φ_α_σ]
  vt_σ := M.fc_φ
  fc_φ d := by
    change M.vt (M.α (M.α (M.σ (M.α d)))) = _
    rw [M.αα, M.vt_σ]
  vt_trans := M.fc_trans
  fc_trans d e h := by
    obtain ⟨n, hn⟩ := M.vt_trans _ _ h
    refine ⟨n, ?_⟩
    have key : ∀ n : ℤ, ∀ d, ((⟨fun d => M.α (M.σ (M.α d)), fun d => M.α (M.σ.symm (M.α d)),
        fun d => by simp [M.αα], fun d => by simp [M.αα]⟩ : Equiv.Perm D) ^ n) d =
        M.α ((M.σ ^ n) (M.α d)) := by
      intro n
      let A : Equiv.Perm D := ⟨M.α, M.α, M.αα, M.αα⟩
      have hA : (⟨fun d => M.α (M.σ (M.α d)), fun d => M.α (M.σ.symm (M.α d)),
        fun d => by simp [M.αα], fun d => by simp [M.αα]⟩ : Equiv.Perm D) = A * M.σ * A⁻¹ := by
        ext d; rfl
      intro d
      rw [hA, conj_zpow]
      rfl
    rw [key, hn, M.αα]
  vt_surj := M.fc_surj
  fc_surj i := by
    obtain ⟨d, hd⟩ := M.vt_surj i
    exact ⟨M.α d, by simp [M.αα, hd]⟩

/-- Let a property pass between consecutive darts at a vertex if neither is exceptional. If at most
one dart at the vertex is exceptional, the property passes between any two of the others. -/
private theorem run [Finite D] {d e : D} (hde : M.vt d = M.vt e) {bad g : D → Prop}
    (hb : ∀ x y, M.vt x = M.vt d → M.vt y = M.vt d → bad x → bad y → x = y)
    (hg : ∀ x, M.vt x = M.vt d → ¬ bad x → ¬ bad (M.σ x) → (g x ↔ g (M.σ x)))
    (hd : ¬ bad d) (he : ¬ bad e) (h : g d) : g e := by
  classical
  by_cases hex : ∃ d0, M.vt d0 = M.vt d ∧ bad d0
  · obtain ⟨d0, h0, h0'⟩ := hex
    have main : ∀ x, M.vt x = M.vt d → x = d0 ∨ (g x ↔ g (M.σ d0)) := by
      intro x hx
      have := cyc_ind (P := fun x => M.vt x = M.vt d ∧ (x = d0 ∨ (g x ↔ g (M.σ d0))))
        (σ := M.σ) ?_ (M.vt_trans d0 x (by rw [h0, hx])) ⟨h0, Or.inl rfl⟩
      · exact this.2
      · rintro x ⟨h1, h2⟩
        refine ⟨by rw [M.vt_σ, h1], ?_⟩
        by_cases hx0 : x = d0
        · exact Or.inr (by rw [hx0])
        by_cases hs0 : M.σ x = d0
        · exact Or.inl hs0
        refine Or.inr ((hg x h1 ?_ ?_).symm.trans (h2.resolve_left hx0))
        · exact fun h => hx0 (hb _ _ h1 h0 h h0')
        · exact fun h => hs0 (hb _ _ (by rw [M.vt_σ, h1]) h0 h h0')
    exact (((main d rfl).resolve_left (fun h => hd (h ▸ h0'))).trans
      ((main e hde.symm).resolve_left (fun h => he (h ▸ h0'))).symm).1 h
  · push Not at hex
    have := cyc_ind (P := fun x => M.vt x = M.vt d ∧ (g d ↔ g x))
        (σ := M.σ) ?_ (M.vt_trans d e hde) ⟨rfl, Iff.rfl⟩
    · exact this.2.1 h
    · rintro x ⟨h1, h2⟩
      exact ⟨by rw [M.vt_σ, h1], h2.trans (hg x h1 (hex x h1) (hex _ (by rw [M.vt_σ, h1])))⟩

section count

variable [Fintype D]

open Classical in
/-- The number of sign changes of `s` around the vertex `i`. -/
private noncomputable def vertexChanges (s : D → Bool) (i : V) : ℕ :=
  #{d | M.vt d = i ∧ s (M.σ d) ≠ s d}

/-- The number of sign changes of `s` along the face `f`. -/
private noncomputable def faceChanges (s : D → Bool) (f : F) : ℕ := M.dual.vertexChanges s f

private theorem faceChanges_eq [DecidableEq F] (s : D → Bool) (f : F) :
    M.faceChanges s f = #{d | M.fc d = f ∧ s (M.φ d) ≠ s d} := by
  unfold faceChanges vertexChanges; congr!

/-- If `s` has opposite signs on the two darts of every edge, the sign changes around the vertices
and along the faces add up to the number of darts. -/
private theorem sum_changes [Fintype V] [Fintype F] {s : D → Bool} (hs : ∀ d, s (M.α d) = !s d) :
    ∑ i, M.vertexChanges s i + ∑ f, M.faceChanges s f = Fintype.card D := by
  classical
  have h1 : ∑ i, M.vertexChanges s i = #{d | s (M.σ d) ≠ s d} := by
    rw [card_eq_sum_card_fiberwise (f := M.vt) (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun i _ => ?_
    rw [vertexChanges, filter_filter]; congr 1; ext d; simp [and_comm]
  have h2 : ∑ f, M.faceChanges s f = #{d | s (M.φ d) ≠ s d} := by
    rw [card_eq_sum_card_fiberwise (f := M.fc) (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun i _ => ?_
    rw [faceChanges_eq, filter_filter]; congr 1; ext d; simp [and_comm]
  have h3 : #{d | s (M.σ d) ≠ s d} = #{d | ¬ s (M.φ d) ≠ s d} := by
    symm
    refine card_bij (fun d _ => M.φ d) ?_ (fun _ _ _ _ h => M.φ.injective h) ?_
    · intro d hd
      simp only [mem_filter, mem_univ, true_and, not_not] at hd ⊢
      rw [M.σφ, hs, hd]; simp
    · intro d hd
      refine ⟨M.φ.symm d, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and, not_not] at hd ⊢
      rw [Equiv.apply_symm_apply]
      have := M.σφ (M.φ.symm d)
      rw [Equiv.apply_symm_apply] at this
      rw [this, hs] at hd
      revert hd
      cases s d <;> cases s (M.φ.symm d) <;> simp
  rw [h1, h2, h3, add_comm, ← card_univ, card_filter_add_card_filter_not]

/-- If both signs occur at a vertex, there are at least two sign changes around it. -/
private theorem two_le_vertexChanges {s : D → Bool} {d e : D} (h : M.vt d = M.vt e)
    (hd : s d = true) (he : s e = false) : 2 ≤ M.vertexChanges s (M.vt d) := by
  classical
  obtain ⟨x, hx, hx1, hx2⟩ := cyc_change (P := fun x => s x = true) (M.vt_trans _ _ h) hd
    (by simp [he])
  obtain ⟨y, hy, hy1, hy2⟩ := cyc_change (P := fun x => s x = false) (M.vt_trans _ _ h.symm) he
    (by simp [hd])
  have hxy : x ≠ y := by rintro rfl; simp [hx1] at hy1
  rw [vertexChanges, ← card_pair hxy]
  refine card_le_card fun z hz => ?_
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl
  · simp [M.vt_cycle hx, hx1]; simpa using hx2
  · simp [M.vt_cycle hy, hy1, h]; simpa using hy2

/-- If both signs occur on a face, there are at least two sign changes along it. -/
private theorem two_le_faceChanges {s : D → Bool} {d e : D} (h : M.fc d = M.fc e) (hd : s d = true)
    (he : s e = false) : 2 ≤ M.faceChanges s (M.fc d) :=
  M.dual.two_le_vertexChanges h hd he

/-- If the values `y` change direction only twice around a vertex, a local maximum is the only
maximum. -/
private theorem local_max {s : D → Bool} {y : D → ℝ} {p e : D} (h2 : M.vertexChanges s (M.vt p) = 2)
    (hup : ∀ d, M.vt d = M.vt p → s d = true → y d < y (M.σ d))
    (hdn : ∀ d, M.vt d = M.vt p → s d = false → y (M.σ d) < y d)
    (hp1 : s (M.σ.symm p) = true) (hp2 : s p = false) (he : M.vt e = M.vt p)
    (hpe : y p ≤ y e) : e = p := by
  classical
  suffices main : ∀ m, M.vt m = M.vt p → (∀ d, M.vt d = M.vt p → y d ≤ y m) → m = p by
    obtain ⟨m, hm, hmax⟩ := exists_max_image {d | M.vt d = M.vt p} y ⟨p, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hm hmax
    have hmp := main m hm hmax
    subst hmp
    exact main e he fun d hd => (hmax d hd).trans hpe
  intro m hm hmax
  have hm2 : s m = false := by
    by_contra h
    have := hup m hm (by simpa using h)
    exact absurd (hmax (M.σ m) (by rw [M.vt_σ, hm])) (not_le.2 this)
  have hm1 : s (M.σ.symm m) = true := by
    by_contra h
    have := hdn (M.σ.symm m) (by rw [M.vt_σ', hm]) (by simpa using h)
    rw [Equiv.apply_symm_apply] at this
    exact absurd (hmax _ (by rw [M.vt_σ', hm])) (not_le.2 this)
  by_contra hmp
  obtain ⟨z, hz, hz1, hz2⟩ := cyc_change (P := fun x => s x = false)
    (M.vt_trans p (M.σ.symm p) (M.vt_σ' p).symm) hp2 (by simp [hp1])
  have : ({M.σ.symm p, M.σ.symm m, z} : Finset D).card = 3 := by
    rw [card_eq_three]
    refine ⟨_, _, _, fun h => hmp (M.σ.symm.injective h).symm, ?_, ?_, rfl⟩
    · rintro rfl; simp [hp1] at hz1
    · rintro rfl; simp [hm1] at hz1
  have hle : 3 ≤ M.vertexChanges s (M.vt p) := by
    rw [vertexChanges, ← this]
    refine card_le_card fun x hx => ?_
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simp [M.vt_σ', hp1, hp2]
    · simp [M.vt_σ', hm1, hm2, hm]
    · simp [M.vt_cycle hz, hz1]; simpa using hz2
  omega

/-- Flipping the sign of a dart between two darts of equal sign changes the number of sign changes.
-/
private theorem vertexChanges_flip {s t : D → Bool} {d : D} (h1 : M.σ d ≠ M.σ.symm d)
    (hσ : M.σ d ≠ d) (hst : ∀ e, M.vt e = M.vt d → e ≠ d → s e = t e) (hd : s d ≠ t d)
    (hn : s (M.σ d) = s (M.σ.symm d)) :
    M.vertexChanges s (M.vt d) ≠ M.vertexChanges t (M.vt d) := by
  classical
  have hσ' : M.σ.symm d ≠ d := fun h => hσ (by rw [Equiv.symm_apply_eq] at h; exact h.symm)
  have t1 := hst (M.σ d) (M.vt_σ d) hσ
  have t2 := hst (M.σ.symm d) (M.vt_σ' d) hσ'
  have key : ∀ r : D → Bool, M.vertexChanges r (M.vt d) =
      #{e | (M.vt e = M.vt d ∧ r (M.σ e) ≠ r e) ∧ (e ≠ d ∧ e ≠ M.σ.symm d)} +
      ((if r (M.σ d) ≠ r d then 1 else 0) + (if r d ≠ r (M.σ.symm d) then 1 else 0)) := by
    intro r
    rw [vertexChanges, ← card_filter_add_card_filter_not
      (s := {e | M.vt e = M.vt d ∧ r (M.σ e) ≠ r e})
      (fun e => e ≠ d ∧ e ≠ M.σ.symm d), filter_filter]
    congr 1
    rw [← card_filter_add_card_filter_not (fun e => e = d)]
    congr 1
    · split_ifs with h
      · rw [card_eq_one]; refine ⟨d, ?_⟩
        ext e; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨⟨⟨rfl, h⟩, by simp⟩, rfl⟩
      · rw [card_eq_zero, filter_eq_empty_iff]
        rintro e he rfl
        simp only [mem_filter, mem_univ, true_and] at he
        exact h he.1
    · split_ifs with h
      · rw [card_eq_one]; refine ⟨M.σ.symm d, ?_⟩
        ext e; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨⟨-, h1⟩, h2⟩; by_contra h3; exact h1 ⟨h2, h3⟩
        · rintro rfl
          exact ⟨⟨⟨M.vt_σ' d, by simpa using h⟩, by simp⟩, hσ'⟩
      · rw [card_eq_zero, filter_eq_empty_iff]
        intro e he hed
        simp only [mem_filter, mem_univ, true_and] at he
        have : e = M.σ.symm d := by by_contra h3; exact he.2 ⟨hed, h3⟩
        subst this
        exact h (by simpa using he.1.2)
  have same : #{e | (M.vt e = M.vt d ∧ s (M.σ e) ≠ s e) ∧ (e ≠ d ∧ e ≠ M.σ.symm d)} =
      #{e | (M.vt e = M.vt d ∧ t (M.σ e) ≠ t e) ∧ (e ≠ d ∧ e ≠ M.σ.symm d)} := by
    congr 1; ext e
    simp only [mem_filter, mem_univ, true_and]
    refine and_congr_left fun ⟨h1, h2⟩ => and_congr_right fun h3 => ?_
    rw [hst e h3 h1, hst (M.σ e) (by rw [M.vt_σ, h3]) (fun h => h2 (by rw [← h]; simp))]
  rw [key s, key t, same]
  rw [← t1, ← t2]
  revert hd hn
  cases s d <;> cases t d <;> cases s (M.σ d) <;> cases s (M.σ.symm d) <;> simp

end count

end CombMap

end

/-! ### Counting changes of direction -/

section

open Finset Filter Topology

/-- Twice the signed area of the triangle `i j k`. -/
private def orient {V : Type*} (x y : V → ℝ) (i j k : V) : ℝ :=
  (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i)

private theorem orient_rot {V : Type*} (x y : V → ℝ) (i j k : V) :
    orient x y i j k = orient x y j k i := by
  unfold orient; ring

private theorem orient_swap {V : Type*} (x y : V → ℝ) (i j k : V) :
    orient x y i j k = -orient x y j i k := by
  unfold orient; ring

/-- The value at the point `i` of the linear functional with coefficients `u` and `v`. -/
private def lin {V : Type*} (x y : V → ℝ) (u v : ℝ) (i : V) : ℝ := u * x i + v * y i

/-- A direction can be turned slightly so that it separates all the points and keeps every strict
inequality, with a prescribed order of two given points on the same level. -/
private theorem exists_tilt {V : Type*} [Finite V] {x y : V → ℝ}
    (hp : ∀ i j, x i = x j → y i = y j → i = j) {u v : ℝ} (huv : u ≠ 0 ∨ v ≠ 0) {j k : V}
    (hjk : j ≠ k) (hle : lin x y u v k ≤ lin x y u v j) :
    ∃ u' v', Function.Injective (lin x y u' v') ∧
      (∀ i j, lin x y u v i < lin x y u v j → lin x y u' v' i < lin x y u' v' j) ∧
      lin x y u' v' k < lin x y u' v' j := by
  have h7 : 0 < u ^ 2 + v ^ 2 := by
    rcases huv with h | h <;> have := sq_pos_of_ne_zero h <;> positivity
  -- the tilted functional
  have tilt : ∀ s i j, lin x y (u - s * v) (v + s * u) j - lin x y (u - s * v) (v + s * u) i =
      lin x y u v j - lin x y u v i + s * (u * (y j - y i) - v * (x j - x i)) := fun s i j => by
    unfold lin; ring
  have key : ∀ i j, lin x y u v i = lin x y u v j → u * (y j - y i) - v * (x j - x i) = 0 →
      i = j := by
    intro i j h3 h4
    unfold lin at h3
    refine hp i j ?_ ?_
    · have h5 : (u ^ 2 + v ^ 2) * (x i - x j) = 0 := by linear_combination u * h3 + v * h4
      exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left h7.ne')
    · have h6 : (u ^ 2 + v ^ 2) * (y i - y j) = 0 := by linear_combination v * h3 - u * h4
      exact sub_eq_zero.1 ((mul_eq_zero.1 h6).resolve_left h7.ne')
  have h1 : ∀ᶠ s : ℝ in 𝓝 0, ∀ i j, lin x y u v i < lin x y u v j →
      lin x y (u - s * v) (v + s * u) i < lin x y (u - s * v) (v + s * u) j := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases h : lin x y u v i < lin x y u v j
    · refine Eventually.mono ?_ fun _ h _ => h
      unfold lin at h ⊢
      exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using h)
    · exact Eventually.of_forall fun _ hh => absurd hh h
  obtain ⟨s, hs, hs0, hsD⟩ : ∃ s : ℝ, (∀ i j, lin x y u v i < lin x y u v j →
      lin x y (u - s * v) (v + s * u) i < lin x y (u - s * v) (v + s * u) j) ∧ s ≠ 0 ∧
      0 ≤ s * (u * (y j - y k) - v * (x j - x k)) := by
    rcases le_total 0 (u * (y j - y k) - v * (x j - x k)) with h | h
    · obtain ⟨s, h2, h3⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
      exact ⟨s, h2, ne_of_gt h3, mul_nonneg (le_of_lt h3) h⟩
    · obtain ⟨s, h2, h3⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Set.Iio 0))).exists
      exact ⟨s, h2, ne_of_lt h3, mul_nonneg_of_nonpos_of_nonpos (le_of_lt h3) h⟩
  have hinj : Function.Injective (lin x y (u - s * v) (v + s * u)) := by
    intro i j hij
    rcases lt_trichotomy (lin x y u v i) (lin x y u v j) with h | h | h
    · exact absurd hij (hs _ _ h).ne
    · refine key i j h ((mul_eq_zero.1 ?_).resolve_left hs0)
      have := tilt s i j
      linarith
    · exact absurd hij (hs _ _ h).ne'
  refine ⟨_, _, hinj, hs, lt_of_le_of_ne ?_ (hinj.ne hjk.symm)⟩
  have := tilt s k j
  linarith

/-- A connected combinatorial map of a simple graph that satisfies Euler's formula and has no vertex
of degree at most two, with a triangular face, taken as the outer face, whose darts are `da`, `db`
and `dc`. -/
private structure OuterTriangle {V F D : Type*} [Fintype V] [Fintype F] [Fintype D]
    (M : CombMap V F D) where
  euler : Fintype.card D + 4 = 2 * Fintype.card V + 2 * Fintype.card F
  loop : ∀ d, M.vt (M.α d) ≠ M.vt d
  simple : ∀ d e, M.vt d = M.vt e → M.vt (M.α d) = M.vt (M.α e) → d = e
  deg : ∀ d, M.σ (M.σ d) ≠ d
  conn : ∀ P : V → Prop, (∀ d, P (M.vt d) → P (M.vt (M.α d))) → ∀ i j, P i → P j
  da : D
  db : D
  dc : D
  hab : M.φ da = db
  hbc : M.φ db = dc
  hca : M.φ dc = da
  ab : M.vt da ≠ M.vt db
  bc : M.vt db ≠ M.vt dc
  ca : M.vt dc ≠ M.vt da

/-- A placement of the vertices in the plane with positive edge weights `ω`. Every vertex off the
outer triangle is in balance, no three vertices are collinear, and the outer triangle is traversed
clockwise. -/
private structure Placement {V F D : Type*} [Fintype V] [Fintype F] [Fintype D] [DecidableEq V]
    {M : CombMap V F D} (S : OuterTriangle M) where
  x : V → ℝ
  y : V → ℝ
  ω : D → ℝ
  ω_pos : ∀ d, 0 < ω d
  ω_α : ∀ d, ω (M.α d) = ω d
  hx : ∀ i, i ≠ M.vt S.da → i ≠ M.vt S.db → i ≠ M.vt S.dc →
    ∑ d with M.vt d = i, ω d * (x (M.vt (M.α d)) - x i) = 0
  hy : ∀ i, i ≠ M.vt S.da → i ≠ M.vt S.db → i ≠ M.vt S.dc →
    ∑ d with M.vt d = i, ω d * (y (M.vt (M.α d)) - y i) = 0
  gen : ∀ i j k, i ≠ j → j ≠ k → k ≠ i → orient x y i j k ≠ 0
  neg : orient x y (M.vt S.da) (M.vt S.db) (M.vt S.dc) < 0

namespace OuterTriangle

variable {V F D : Type*} [Fintype V] [Fintype F] [Fintype D]
  {M : CombMap V F D} (S : OuterTriangle M)

/-- The outer face. -/
private def f0 : F := M.fc S.da

private theorem fc_db : M.fc S.db = S.f0 := by rw [← S.hab, M.fc_φ]; rfl

private theorem fc_dc : M.fc S.dc = S.f0 := by rw [← S.hbc, M.fc_φ, S.fc_db]

private theorem t_da : M.vt (M.α S.da) = M.vt S.db := by rw [← M.vt_φ, S.hab]

private theorem t_db : M.vt (M.α S.db) = M.vt S.dc := by rw [← M.vt_φ, S.hbc]

private theorem t_dc : M.vt (M.α S.dc) = M.vt S.da := by rw [← M.vt_φ, S.hca]

/-- The only darts of the outer face are `da`, `db` and `dc`. -/
private theorem mem_f0 {d : D} (h : M.fc d = S.f0) : d = S.da ∨ d = S.db ∨ d = S.dc := by
  refine cyc_ind (P := fun d => d = S.da ∨ d = S.db ∨ d = S.dc) ?_
    (M.fc_trans S.da d h.symm) (Or.inl rfl)
  rintro d (rfl | rfl | rfl)
  · exact Or.inr (Or.inl S.hab)
  · exact Or.inr (Or.inr S.hbc)
  · exact Or.inl S.hca

include S in
/-- No face has only two darts. -/
private theorem φφ (d : D) : M.φ (M.φ d) ≠ d := by
  intro h
  have h1 : M.φ d = M.α d := by
    refine S.simple _ _ (M.vt_φ d) ?_
    rw [← M.vt_φ, h, M.αα]
  have h2 : M.σ (M.α d) = M.α d := by rw [← h1, M.σφ, h1]
  exact S.deg (M.α d) (by rw [h2, h2])

include S in
private theorem σ_ne (d : D) : M.σ d ≠ d := fun h => S.deg d (by rw [h, h])

/-- A dart between two outer vertices has the outer face on one side. -/
private theorem outer {d : D} (h1 : M.vt d = M.vt S.da ∨ M.vt d = M.vt S.db ∨ M.vt d = M.vt S.dc)
    (h2 : M.vt (M.α d) = M.vt S.da ∨ M.vt (M.α d) = M.vt S.db ∨ M.vt (M.α d) = M.vt S.dc) :
    M.fc d = S.f0 ∨ M.fc (M.α d) = S.f0 := by
  have hl := S.loop d
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  · exact absurd (h2.trans h1.symm) hl
  · rw [S.simple d S.da h1 (h2.trans S.t_da.symm)]; exact Or.inl rfl
  · refine Or.inr ?_
    rw [S.simple (M.α d) S.dc h2 (by rw [M.αα, h1, S.t_dc])]; exact S.fc_dc
  · refine Or.inr ?_
    rw [S.simple (M.α d) S.da h2 (by rw [M.αα, h1, S.t_da])]; rfl
  · exact absurd (h2.trans h1.symm) hl
  · rw [S.simple d S.db h1 (h2.trans S.t_db.symm)]; exact Or.inl S.fc_db
  · rw [S.simple d S.dc h1 (h2.trans S.t_dc.symm)]; exact Or.inl S.fc_dc
  · refine Or.inr ?_
    rw [S.simple (M.α d) S.db h2 (by rw [M.αα, h1, S.t_db])]; exact S.fc_db
  · exact absurd (h2.trans h1.symm) hl

/-- The outer face is not on both sides of a dart. -/
private theorem side_ne (d : D) : M.fc d ≠ S.f0 ∨ M.fc (M.α d) ≠ S.f0 := by
  by_contra! h
  have ab := S.ab; have bc := S.bc; have ca := S.ca
  have key : ∀ e e' g : D, d = e → M.vt (M.α e) = M.vt e' → M.vt (M.α e') = M.vt g →
      M.vt g ≠ M.vt e → M.α d = e' → False := by
    rintro e e' g rfl - h2 h3 rfl
    rw [M.αα] at h2; exact h3 h2.symm
  have key2 : ∀ e e' g : D, d = e → M.vt (M.α e) = M.vt e' → M.vt e' ≠ M.vt g →
      M.α d = g → False := by
    rintro e e' g rfl h1 h2 rfl
    exact h2 h1.symm
  rcases S.mem_f0 h.1 with h1 | h1 | h1 <;> rcases S.mem_f0 h.2 with h2 | h2 | h2
  · exact key2 _ _ _ h1 S.t_da ab.symm h2
  · exact key _ _ _ h1 S.t_da S.t_db ca h2
  · exact key2 _ _ _ h1 S.t_da bc h2
  · exact key2 _ _ _ h1 S.t_db ca h2
  · exact key2 _ _ _ h1 S.t_db bc.symm h2
  · exact key _ _ _ h1 S.t_db S.t_dc ab h2
  · exact key _ _ _ h1 S.t_dc S.t_da bc h2
  · exact key2 _ _ _ h1 S.t_dc ab h2
  · exact key2 _ _ _ h1 S.t_dc ca.symm h2

/-- The outer face passes through a vertex at most once. -/
private theorem f0_unique {d e : D} (h : M.vt d = M.vt e) (h1 : M.fc d = S.f0)
    (h2 : M.fc e = S.f0) : d = e := by
  have ab := S.ab; have bc := S.bc; have ca := S.ca
  rcases S.mem_f0 h1 with rfl | rfl | rfl <;> rcases S.mem_f0 h2 with rfl | rfl | rfl <;>
    first
      | rfl
      | exact absurd h ab
      | exact absurd h bc
      | exact absurd h ca
      | exact absurd h.symm ab
      | exact absurd h.symm bc
      | exact absurd h.symm ca

/-- Every vertex is on an inner face. -/
private theorem exists_inner (i : V) : ∃ d, M.vt d = i ∧ M.fc d ≠ S.f0 := by
  obtain ⟨d, hd⟩ := M.vt_surj i
  by_cases h : M.fc d = S.f0
  · refine ⟨M.σ d, by rw [M.vt_σ, hd], fun h' => ?_⟩
    exact S.σ_ne d (S.f0_unique (M.vt_σ d) h' h)
  · exact ⟨d, hd, h⟩

/-- The three outer vertices are pairwise adjacent. -/
private theorem adj3 {i j : V} (hi : i = M.vt S.da ∨ i = M.vt S.db ∨ i = M.vt S.dc)
    (hj : j = M.vt S.da ∨ j = M.vt S.db ∨ j = M.vt S.dc) (hij : i ≠ j) :
    ∃ d, M.vt d = i ∧ M.vt (M.α d) = j := by
  have back : ∀ {d i j}, M.vt d = i → M.vt (M.α d) = j → ∃ d, M.vt d = j ∧ M.vt (M.α d) = i :=
    fun {d i j} h1 h2 => ⟨M.α d, h2, by rw [M.αα, h1]⟩
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  exacts [absurd rfl hij, ⟨_, rfl, S.t_da⟩, back rfl S.t_dc, back rfl S.t_da, absurd rfl hij,
    ⟨_, rfl, S.t_db⟩, ⟨_, rfl, S.t_dc⟩, back rfl S.t_db, absurd rfl hij]

/-- Let `h` separate the vertices, and let every vertex off the outer triangle have a neighbour
above it and a neighbour below it. Then `h` changes direction exactly twice around every vertex off
the outer triangle and along every face. -/
private theorem count {h : V → ℝ} (hinj : Function.Injective h)
    (up : ∀ i, i ≠ M.vt S.da → i ≠ M.vt S.db → i ≠ M.vt S.dc →
      ∃ d, M.vt d = i ∧ h i < h (M.vt (M.α d)))
    (dn : ∀ i, i ≠ M.vt S.da → i ≠ M.vt S.db → i ≠ M.vt S.dc →
      ∃ d, M.vt d = i ∧ h (M.vt (M.α d)) < h i) :
    (∀ i, i ≠ M.vt S.da → i ≠ M.vt S.db → i ≠ M.vt S.dc →
      M.vertexChanges (fun d => decide (h (M.vt d) < h (M.vt (M.α d)))) i = 2) ∧
    ∀ f, M.faceChanges (fun d => decide (h (M.vt d) < h (M.vt (M.α d)))) f = 2 := by
  classical
  set s : D → Bool := fun d => decide (h (M.vt d) < h (M.vt (M.α d))) with hs
  have hne : ∀ d, h (M.vt d) ≠ h (M.vt (M.α d)) := fun d e => S.loop d (hinj e).symm
  have hanti : ∀ d, s (M.α d) = !s d := by
    intro d
    simp only [hs, M.αα]
    rcases lt_or_gt_of_ne (hne d) with h1 | h1
    · simp [h1, h1.le]
    · simp [h1, h1.le]
  have two : ∀ i, (∃ d, M.vt d = i ∧ h i < h (M.vt (M.α d))) →
      (∃ d, M.vt d = i ∧ h (M.vt (M.α d)) < h i) → 2 ≤ M.vertexChanges s i := by
    rintro i ⟨d, rfl, hd⟩ ⟨e, he, he'⟩
    refine M.two_le_vertexChanges he.symm (by simp [hs, hd]) ?_
    simp only [hs, decide_eq_false_iff_not, not_lt, he]; exact he'.le
  have hf : ∀ f, 2 ≤ M.faceChanges s f := by
    intro f
    obtain ⟨d0, hd0⟩ := M.fc_surj f
    obtain ⟨m, hm, hmax⟩ := exists_max_image {d | M.fc d = f} (fun d => h (M.vt d))
      ⟨d0, by simp [hd0]⟩
    obtain ⟨n, hn, hmin⟩ := exists_min_image {d | M.fc d = f} (fun d => h (M.vt d))
      ⟨d0, by simp [hd0]⟩
    simp only [mem_filter, mem_univ, true_and] at hm hmax hn hmin
    have h1 := hmin (M.φ n) (by rw [M.fc_φ, hn])
    have h2 := hmax (M.φ m) (by rw [M.fc_φ, hm])
    rw [M.vt_φ] at h1 h2
    have := M.two_le_faceChanges (s := s) (hn.trans hm.symm)
      (by simp only [hs, decide_eq_true_eq]; exact lt_of_le_of_ne h1 (hne n))
      (by simp only [hs, decide_eq_false_iff_not, not_lt]; exact h2)
    rwa [hn] at this
  -- the highest and the lowest outer vertex are the only exceptions
  let T : Finset V := {M.vt S.da, M.vt S.db, M.vt S.dc}
  have hT : ∀ i, i ∈ T ↔ i = M.vt S.da ∨ i = M.vt S.db ∨ i = M.vt S.dc := fun i => by simp [T]
  obtain ⟨p, hp, hpm⟩ := exists_max_image T h ⟨_, (hT _).2 (Or.inl rfl)⟩
  obtain ⟨q, hq, hqm⟩ := exists_min_image T h ⟨_, (hT _).2 (Or.inl rfl)⟩
  have hpq : p ≠ q := by
    rintro rfl
    have eq : ∀ i ∈ T, i = p := fun i hi => hinj (le_antisymm (hpm i hi) (hqm i hi))
    exact S.ab ((eq _ ((hT _).2 (Or.inl rfl))).trans (eq _ ((hT _).2 (Or.inr (Or.inl rfl)))).symm)
  have hv : ∀ i, i ≠ p → i ≠ q → 2 ≤ M.vertexChanges s i := by
    intro i h1 h2
    by_cases hi : i ∈ T
    · obtain ⟨d, hd, hd'⟩ := S.adj3 ((hT i).1 hi) ((hT p).1 hp) h1
      obtain ⟨e, he, he'⟩ := S.adj3 ((hT i).1 hi) ((hT q).1 hq) h2
      refine two i ⟨d, hd, ?_⟩ ⟨e, he, ?_⟩
      · rw [hd']; exact lt_of_le_of_ne (hpm i hi) (hinj.ne h1)
      · rw [he']; exact lt_of_le_of_ne (hqm i hi) (hinj.ne h2.symm)
    · rw [hT, not_or, not_or] at hi
      exact two i (up i hi.1 hi.2.1 hi.2.2) (dn i hi.1 hi.2.1 hi.2.2)
  have sum := M.sum_changes hanti
  have low1 : ∑ i : V, (if i = p ∨ i = q then 0 else 2) ≤ ∑ i, M.vertexChanges s i := by
    refine sum_le_sum fun i _ => ?_
    split_ifs with h1
    · exact Nat.zero_le _
    · push Not at h1; exact hv i h1.1 h1.2
  have low2 : ∑ _f : F, 2 ≤ ∑ f, M.faceChanges s f := sum_le_sum fun f _ => hf f
  have e1 : ∑ i : V, (if i = p ∨ i = q then 0 else 2) + 4 = 2 * Fintype.card V := by
    have : ∑ i : V, (if i = p ∨ i = q then 2 else 0) = 4 := by
      rw [← sum_filter, sum_const, smul_eq_mul]
      have : ({i | i = p ∨ i = q} : Finset V) = {p, q} := by ext; simp
      rw [this, card_pair hpq]
    rw [← this, ← sum_add_distrib]
    have : ∀ i : V, ((if i = p ∨ i = q then 0 else 2) + if i = p ∨ i = q then 2 else 0) = 2 := by
      intro i; split_ifs <;> rfl
    simp only [this, sum_const, card_univ, smul_eq_mul, mul_comm]
  have e2 : ∑ _f : F, 2 = 2 * Fintype.card F := by
    rw [sum_const, card_univ, smul_eq_mul, mul_comm]
  have eul := S.euler
  have eq1 : ∑ i : V, (if i = p ∨ i = q then 0 else 2) = ∑ i, M.vertexChanges s i := by omega
  have eq2 : ∑ _f : F, 2 = ∑ f, M.faceChanges s f := by omega
  constructor
  · intro i h1 h2 h3
    have := (sum_eq_sum_iff_of_le (fun i _ => ?_)).1 eq1 i (mem_univ i)
    · rw [← this, ite_eq_right]
      rintro (rfl | rfl)
      · have := (hT i).1 hp; tauto
      · have := (hT i).1 hq; tauto
    · split_ifs with h1
      · exact Nat.zero_le _
      · push Not at h1; exact hv i h1.1 h1.2
  · intro f
    exact ((sum_eq_sum_iff_of_le (fun f _ => hf f)).1 eq2 f (mem_univ f)).symm

end OuterTriangle

end

/-! ### Corners have the same sign -/

section

open Finset Filter Topology

variable {V F D : Type*} [Fintype V] [Fintype F] [Fintype D] [DecidableEq V]
  {M : CombMap V F D} {S : OuterTriangle M}

private theorem decide_lt_congr {a b c d : ℝ} (h : (a < b ∧ c < d) ∨ (b < a ∧ d < c)) :
    decide (a < b) = decide (c < d) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact decide_eq_decide.2 (iff_of_true h1 h2)
  · exact decide_eq_decide.2 (iff_of_false h1.not_gt h2.not_gt)

omit [Fintype V] [DecidableEq V] in
/-- The side of a point relative to a line is a linear functional up to a constant. -/
private theorem orient_lin (x y : V → ℝ) (i j k : V) :
    orient x y i j k = lin x y (-(y j - y i)) (x j - x i) k -
      lin x y (-(y j - y i)) (x j - x i) i := by
  unfold orient lin; ring

omit [Fintype V] [DecidableEq V] in
private theorem orient_lin' (x y : V → ℝ) (i j k : V) :
    orient x y i j k = lin x y (y j - y i) (-(x j - x i)) i -
      lin x y (y j - y i) (-(x j - x i)) k := by
  unfold orient lin; ring

omit [Fintype V] [DecidableEq V] in
private theorem orient_right (x y : V → ℝ) (i j : V) : orient x y i j j = 0 := by
  unfold orient; ring

omit [Fintype V] [DecidableEq V] in
private theorem orient_left (x y : V → ℝ) (i j : V) : orient x y i j i = 0 := by unfold orient; ring

namespace Placement

variable (P : Placement S)

/-- Different vertices are placed at different points. -/
private theorem inj (i j : V) (h1 : P.x i = P.x j) (h2 : P.y i = P.y j) : i = j := by
  by_contra hij
  obtain ⟨k, hk1, hk2⟩ : ∃ k, k ≠ i ∧ k ≠ j := by
    by_contra! h
    have a := h (M.vt S.da); have b := h (M.vt S.db); have c := h (M.vt S.dc)
    have ab := S.ab; have bc := S.bc; have ca := S.ca
    by_cases ha : M.vt S.da = i
    · exact bc ((b fun h => ab (ha.trans h.symm)).trans (c fun h => ca (h.trans ha.symm)).symm)
    · by_cases hb : M.vt S.db = i
      · exact ca ((c fun h => bc (hb.trans h.symm)).trans (a ha).symm)
      · exact ab ((a ha).trans (b hb).symm)
  exact P.gen i j k hij hk2.symm hk1 (by unfold orient; rw [h1, h2]; ring)

private theorem ne_dir {i j : V} (hij : i ≠ j) : -(P.y j - P.y i) ≠ 0 ∨ P.x j - P.x i ≠ 0 := by
  by_contra! h
  exact hij (P.inj i j (by linarith [h.2]) (by linarith [h.1]))

private theorem ne_dir' {i j : V} (hij : i ≠ j) : P.y j - P.y i ≠ 0 ∨ -(P.x j - P.x i) ≠ 0 :=
  (P.ne_dir hij).imp neg_ne_zero.1 neg_ne_zero.2

/-- Every linear functional is in balance off the outer triangle. -/
private theorem bal (u v : ℝ) (i : V) (h1 : i ≠ M.vt S.da) (h2 : i ≠ M.vt S.db)
    (h3 : i ≠ M.vt S.dc) :
    ∑ d with M.vt d = i, P.ω d * (lin P.x P.y u v (M.vt (M.α d)) - lin P.x P.y u v i) = 0 := by
  have e : ∀ d, P.ω d * (lin P.x P.y u v (M.vt (M.α d)) - lin P.x P.y u v i) =
      u * (P.ω d * (P.x (M.vt (M.α d)) - P.x i)) + v * (P.ω d * (P.y (M.vt (M.α d)) - P.y i)) :=
    fun d => by unfold lin; ring
  simp only [e, sum_add_distrib, ← mul_sum, P.hx i h1 h2 h3, P.hy i h1 h2 h3, mul_zero, add_zero]

/-- In a separating direction, a vertex off the outer triangle has neighbours above and below it. -/
private theorem updown {u v : ℝ} (hinj : Function.Injective (lin P.x P.y u v))
    (i : V) (h1 : i ≠ M.vt S.da) (h2 : i ≠ M.vt S.db) (h3 : i ≠ M.vt S.dc) :
    (∃ d, M.vt d = i ∧ lin P.x P.y u v i < lin P.x P.y u v (M.vt (M.α d))) ∧
    (∃ d, M.vt d = i ∧ lin P.x P.y u v (M.vt (M.α d)) < lin P.x P.y u v i) := by
  have hb := P.bal u v i h1 h2 h3
  obtain ⟨d0, hd0⟩ := M.vt_surj i
  have hne : ∀ d, M.vt d = i → lin P.x P.y u v (M.vt (M.α d)) ≠ lin P.x P.y u v i :=
    fun d hd h => S.loop d (by rw [hd]; exact hinj h)
  constructor
  · by_contra! h
    refine hb.not_lt (sum_neg (fun d hd => ?_) ⟨d0, by simp [hd0]⟩)
    have hd := (mem_filter.1 hd).2
    exact mul_neg_of_pos_of_neg (P.ω_pos d) (sub_neg.2 (lt_of_le_of_ne (h d hd) (hne d hd)))
  · by_contra! h
    refine hb.not_gt (sum_pos (fun d hd => ?_) ⟨d0, by simp [hd0]⟩)
    have hd := (mem_filter.1 hd).2
    exact mul_pos (P.ω_pos d) (sub_pos.2 (lt_of_le_of_ne (h d hd) (hne d hd).symm))

/-- A separating direction changes sign exactly twice around every vertex off the outer triangle and
along every face. -/
private theorem counts {u v : ℝ} (hinj : Function.Injective (lin P.x P.y u v)) :
    (∀ i, i ≠ M.vt S.da → i ≠ M.vt S.db → i ≠ M.vt S.dc →
      M.vertexChanges (fun d => decide (lin P.x P.y u v (M.vt d) < lin P.x P.y u v (M.vt (M.α d))))
        i = 2) ∧
    ∀ f, M.faceChanges (fun d => decide (lin P.x P.y u v (M.vt d) < lin P.x P.y u v (M.vt (M.α d))))
      f = 2 :=
  S.count hinj (fun i h1 h2 h3 => (P.updown hinj i h1 h2 h3).1)
    (fun i h1 h2 h3 => (P.updown hinj i h1 h2 h3).2)

/-- A local maximum along a face in a separating direction is the only highest corner. -/
private theorem face_max {u v : ℝ} (hinj : Function.Injective (lin P.x P.y u v)) {d e : D}
    (h1 : lin P.x P.y u v (M.vt (M.φ.symm d)) < lin P.x P.y u v (M.vt d))
    (h2 : lin P.x P.y u v (M.vt (M.α d)) < lin P.x P.y u v (M.vt d))
    (he : M.fc e = M.fc d) (hle : lin P.x P.y u v (M.vt d) ≤ lin P.x P.y u v (M.vt e)) : e = d := by
  refine M.dual.local_max (p := d) (e := e) (y := fun d => lin P.x P.y u v (M.vt d))
    ((P.counts hinj).2 (M.fc d)) (fun e _ he => ?_) (fun e _ he => ?_) ?_ ?_ he hle
  · simp only [decide_eq_true_eq] at he
    change _ < lin P.x P.y u v (M.vt (M.φ e))
    rwa [M.vt_φ]
  · simp only [decide_eq_false_iff_not, not_lt] at he
    change lin P.x P.y u v (M.vt (M.φ e)) < _
    rw [M.vt_φ]
    exact lt_of_le_of_ne he fun h => S.loop e (hinj h)
  · have e1 : M.vt (M.α (M.dual.σ.symm d)) = M.vt d := M.vt_αφ' d
    simp only [e1, decide_eq_true_eq]
    exact h1
  · simp only [decide_eq_false_iff_not, not_lt]
    exact h2.le

/-- All vertices lie in the outer triangle: a half-plane that contains the outer vertices contains
every vertex. -/
private theorem tri {u v r : ℝ} (ha : lin P.x P.y u v (M.vt S.da) ≤ r)
    (hb : lin P.x P.y u v (M.vt S.db) ≤ r) (hc : lin P.x P.y u v (M.vt S.dc) ≤ r) (k : V) :
    lin P.x P.y u v k ≤ r := by
  by_contra! hk
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! h
    simp only [lin, h.1, h.2, zero_mul, add_zero] at ha hk; linarith
  obtain ⟨u', v', hi, hlt, -⟩ := exists_tilt P.inj huv (j := k) (k := M.vt S.da)
    (by rintro rfl; linarith) (ha.trans hk.le)
  obtain ⟨m, -, hm⟩ := exists_max_image univ (lin P.x P.y u' v') ⟨k, mem_univ k⟩
  have hmr : lin P.x P.y u v m ≤ r := by
    by_cases h1 : m = M.vt S.da
    · rwa [h1]
    by_cases h2 : m = M.vt S.db
    · rwa [h2]
    by_cases h3 : m = M.vt S.dc
    · rwa [h3]
    obtain ⟨d, -, hd⟩ := (P.updown hi m h1 h2 h3).1
    exact absurd (hm _ (mem_univ _)) (not_le.2 hd)
  exact absurd (hm k (mem_univ k)) (not_le.2 (hlt m k (hmr.trans_lt hk)))

/-- The orientation of the corner of a face at the head of the dart `d`. -/
private def corner (d : D) : ℝ := orient P.x P.y (M.vt d) (M.vt (M.α d)) (M.vt (M.α (M.φ d)))

private theorem corner_ne (d : D) : P.corner d ≠ 0 := by
  refine P.gen _ _ _ (S.loop d).symm ?_ ?_
  · rw [← M.vt_φ]; exact (S.loop (M.φ d)).symm
  · intro h
    have : M.φ d = M.α d := S.simple _ _ (M.vt_φ d) (by rw [h, M.αα])
    refine S.σ_ne (M.α d) ?_
    rw [← this, M.σφ, this]

/-- A face does not cross the line of one of its sides at that side. -/
private theorem no_cross {d : D} {u v : ℝ} (huv : u ≠ 0 ∨ v ≠ 0)
    (h0 : lin P.x P.y u v (M.vt (M.α (M.φ d))) = lin P.x P.y u v (M.vt (M.φ d)))
    (h1 : lin P.x P.y u v (M.vt d) < lin P.x P.y u v (M.vt (M.φ d)))
    (h2 : lin P.x P.y u v (M.vt (M.φ d)) < lin P.x P.y u v (M.vt (M.φ (M.φ (M.φ d))))) : False := by
  obtain ⟨u', v', hi, hlt, hkj⟩ := exists_tilt P.inj huv (S.loop (M.φ d)).symm h0.le
  have := P.face_max hi (d := M.φ d) (e := M.φ (M.φ (M.φ d)))
    (by rw [Equiv.symm_apply_apply]; exact hlt _ _ h1) hkj (by simp only [M.fc_φ])
    (hlt _ _ h2).le
  rw [this] at h2
  exact lt_irrefl _ h2

/-- Consecutive corners of a face have the same sign. -/
private theorem corner_face (d : D) : 0 < P.corner (M.φ d) ↔ 0 < P.corner d := by
  have hjk : M.vt (M.φ d) ≠ M.vt (M.α (M.φ d)) := (S.loop (M.φ d)).symm
  have e1 : P.corner d = orient P.x P.y (M.vt (M.φ d)) (M.vt (M.α (M.φ d))) (M.vt d) := by
    rw [corner, ← M.vt_φ, orient_rot]
  have e2 : P.corner (M.φ d) =
      orient P.x P.y (M.vt (M.φ d)) (M.vt (M.α (M.φ d))) (M.vt (M.φ (M.φ (M.φ d)))) := by
    rw [M.vt_φ (M.φ (M.φ d))]; rfl
  have e3 := orient_right P.x P.y (M.vt (M.φ d)) (M.vt (M.α (M.φ d)))
  constructor
  · intro h
    by_contra h'
    have h' := lt_of_le_of_ne (not_lt.1 h') (P.corner_ne d)
    rw [e1, orient_lin] at h'
    rw [e2, orient_lin] at h
    rw [orient_lin] at e3
    exact P.no_cross (P.ne_dir hjk) (by linarith) (by linarith) (by linarith)
  · intro h
    by_contra h'
    have h' := lt_of_le_of_ne (not_lt.1 h') (P.corner_ne _)
    rw [e1, orient_lin'] at h
    rw [e2, orient_lin'] at h'
    rw [orient_lin'] at e3
    exact P.no_cross (P.ne_dir' hjk) (by linarith) (by linarith) (by linarith)

/-- All corners of a face have the same sign. -/
private theorem corner_same {d e : D} (h : M.fc d = M.fc e) : 0 < P.corner d ↔ 0 < P.corner e := by
  have := cyc_ind (P := fun x => 0 < P.corner d ↔ 0 < P.corner x) (σ := M.φ)
    (fun x hx => hx.trans (P.corner_face x).symm) (M.fc_trans d e h) Iff.rfl
  exact this

/-- The corners on both sides of a dart at a vertex off the outer triangle have the same sign. -/
private theorem corner_vert (d : D) (h1 : M.vt d ≠ M.vt S.da) (h2 : M.vt d ≠ M.vt S.db)
    (h3 : M.vt d ≠ M.vt S.dc) : 0 < P.corner (M.α d) ↔ 0 < P.corner (M.φ.symm d) := by
  -- the corners are `(previous dart, d)` and `(d, next dart)` at the vertex of `d`
  set i := M.vt d with hi
  set j := M.vt (M.α d) with hj
  set k := M.vt (M.α (M.σ.symm d)) with hk
  set l := M.vt (M.α (M.σ d)) with hl
  have hij : i ≠ j := (S.loop d).symm
  have vsymm : M.vt (M.σ.symm d) = i := M.vt_σ' d
  have e1 : P.corner (M.α d) = -orient P.x P.y i j k := by
    rw [corner, M.αα, M.φ_eq, M.αα, orient_swap]
  have e2 : P.corner (M.φ.symm d) = orient P.x P.y i j l := by
    have e0 : M.φ.symm d = M.α (M.σ d) := by rw [Equiv.symm_apply_eq, M.φ_α_σ]
    rw [corner, Equiv.apply_symm_apply, e0, M.αα, M.vt_σ, orient_rot]
  have hK1 := P.corner_ne (M.α d)
  have hK2 := P.corner_ne (M.φ.symm d)
  rw [e1] at hK1 ⊢
  rw [e2] at hK2 ⊢
  by_contra hcon
  -- turn the direction of the normal of `d` to both sides
  have h0 := orient_right P.x P.y i j
  rw [orient_lin] at h0
  obtain ⟨u, v, hin, hlt, hji⟩ := exists_tilt P.inj (P.ne_dir hij) hij (by linarith)
  obtain ⟨u', v', hin', hlt', hij'⟩ := exists_tilt P.inj (P.ne_dir hij) hij.symm (by linarith)
  have same : ∀ {a}, orient P.x P.y i j a ≠ 0 →
      (lin P.x P.y u v i < lin P.x P.y u v a ∧ lin P.x P.y u' v' i < lin P.x P.y u' v' a) ∨
      (lin P.x P.y u v a < lin P.x P.y u v i ∧ lin P.x P.y u' v' a < lin P.x P.y u' v' i) := by
    intro a ha
    rw [orient_lin] at ha
    rcases lt_or_gt_of_ne (sub_ne_zero.1 ha) with h | h
    · exact Or.inr ⟨hlt _ _ h, hlt' _ _ h⟩
    · exact Or.inl ⟨hlt _ _ h, hlt' _ _ h⟩
  refine M.vertexChanges_flip (d := d)
    (s := fun d => decide (lin P.x P.y u v (M.vt d) < lin P.x P.y u v (M.vt (M.α d))))
    (t := fun d => decide (lin P.x P.y u' v' (M.vt d) < lin P.x P.y u' v' (M.vt (M.α d))))
    (fun h => S.deg (M.σ.symm d) (by rw [Equiv.apply_symm_apply, h])) (S.σ_ne d) ?_ ?_ ?_
    (((P.counts hin).1 i h1 h2 h3).trans ((P.counts hin').1 i h1 h2 h3).symm)
  · intro e he hed
    simp only [he]
    refine decide_lt_congr (same (P.gen _ _ _ hij (fun h => hed (S.simple _ _ he h.symm))
      fun h => S.loop e (h.trans he.symm)))
  · simp only [← hi, ← hj, hji.not_gt, hij', decide_true, decide_false]
    simp
  · simp only [M.vt_σ, vsymm]
    rw [← hi, ← hk, ← hl]
    refine decide_lt_congr ?_
    have hiff : 0 < orient P.x P.y i j l ↔ 0 < orient P.x P.y i j k := by
      rcases lt_or_gt_of_ne (neg_ne_zero.1 hK1) with h | h <;>
        rcases lt_or_gt_of_ne hK2 with h' | h'
      · exact iff_of_false h'.not_gt h.not_gt
      · exact absurd (iff_of_true (neg_pos.2 h) h') hcon
      · exact absurd (iff_of_false (neg_neg_of_pos h).not_gt h'.not_gt) hcon
      · exact iff_of_true h' h
    rw [orient_lin, orient_lin] at hiff
    have k1 := neg_ne_zero.1 hK1
    rw [orient_lin] at k1 hK2
    rcases lt_or_gt_of_ne (sub_ne_zero.1 hK2) with h | h <;>
      rcases lt_or_gt_of_ne (sub_ne_zero.1 k1) with h' | h'
    · exact Or.inr ⟨hlt _ _ h, hlt _ _ h'⟩
    · exact absurd (hiff.2 (sub_pos.2 h')) (sub_neg.2 h).not_gt
    · exact absurd (hiff.1 (sub_pos.2 h)) (sub_neg.2 h').not_gt
    · exact Or.inl ⟨hlt _ _ h, hlt _ _ h'⟩

end Placement

end

/-! ### Convex faces and the lift -/

section

open Finset Filter Topology

variable {V F D : Type*} [Fintype V] [Fintype F] [Fintype D] [DecidableEq V]
  {M : CombMap V F D} {S : OuterTriangle M}

namespace Placement

variable (P : Placement S)

/-- Two inner faces along an edge have corners of the same sign. -/
private theorem corner_side (d : D) (h1 : M.fc d ≠ S.f0) (h2 : M.fc (M.α d) ≠ S.f0) :
    0 < P.corner d ↔ 0 < P.corner (M.α d) := by
  have key : ∀ d, 0 < P.corner (M.φ.symm d) ↔ 0 < P.corner d := fun d => by
    rw [← P.corner_face, Equiv.apply_symm_apply]
  by_cases hi : M.vt d = M.vt S.da ∨ M.vt d = M.vt S.db ∨ M.vt d = M.vt S.dc
  · by_cases hj : M.vt (M.α d) = M.vt S.da ∨ M.vt (M.α d) = M.vt S.db ∨
      M.vt (M.α d) = M.vt S.dc
    · rcases S.outer hi hj with h | h
      · exact absurd h h1
      · exact absurd h h2
    · push Not at hj
      have := P.corner_vert (M.α d) hj.1 hj.2.1 hj.2.2
      rw [M.αα] at this
      exact this.trans (key _)
  · push Not at hi
    exact ((P.corner_vert d hi.1 hi.2.1 hi.2.2).trans (key _)).symm

/-- The inner faces at a vertex have corners of the same sign. -/
private theorem corner_star {d e : D} (h : M.vt d = M.vt e) (hd : M.fc d ≠ S.f0)
    (he : M.fc e ≠ S.f0) (hK : 0 < P.corner d) : 0 < P.corner e := by
  refine M.run h (bad := fun x => M.fc x = S.f0) (g := fun x => 0 < P.corner x)
    (fun x y hx hy => S.f0_unique (hx.trans hy.symm)) (fun x _ h1 h2 => ?_) hd he hK
  exact ((P.corner_side (M.σ x) h2 (by rwa [M.fc_ασ])).trans (P.corner_same (M.fc_ασ x))).symm

/-- The inner face along the side `da` of the outer triangle has a positive corner. -/
private theorem corner_start : 0 < P.corner (M.α S.da) := by
  rw [corner, M.αα, S.t_da]
  set k := M.vt (M.α (M.φ (M.α S.da))) with hk
  have hka : k ≠ M.vt S.da := by
    have := S.loop (M.φ (M.α S.da))
    rwa [M.vt_φ (M.α S.da), M.αα] at this
  have hkb : k ≠ M.vt S.db := by
    intro h
    have h1 : M.φ (M.α S.da) = S.da := S.simple _ _ (by rw [M.vt_φ, M.αα]) (by rw [← hk, h, S.t_da])
    have h2 : M.α S.da = S.dc := M.φ.injective (by rw [h1, S.hca])
    exact S.bc (by rw [← S.t_da, h2])
  have h1 := P.neg
  have h2 : orient P.x P.y (M.vt S.da) (M.vt S.db) k ≠ 0 := P.gen _ _ _ S.ab hkb.symm hka
  rw [orient_swap, neg_pos]
  refine lt_of_le_of_ne ?_ h2
  have h0 := orient_right P.x P.y (M.vt S.da) (M.vt S.db)
  rw [orient_lin] at h0 h1 ⊢
  exact sub_nonpos.2 (P.tri le_rfl (sub_eq_zero.1 h0).le (sub_neg.1 h1).le k)

/-- Every corner of an inner face is positively oriented. -/
private theorem corner_pos (d : D) (hd : M.fc d ≠ S.f0) : 0 < P.corner d := by
  have hs : M.fc (M.α S.da) ≠ S.f0 := (S.side_ne S.da).resolve_left (fun h => h rfl)
  refine S.conn (fun i => ∀ d, M.vt d = i → M.fc d ≠ S.f0 → 0 < P.corner d) ?_
    (M.vt (M.α S.da)) (M.vt d) ?_ d rfl hd
  · intro d h e he hef
    rcases S.side_ne d with h1 | h1
    · refine P.corner_star (d := M.φ d) (by rw [M.vt_φ, he]) (by rwa [M.fc_φ]) hef ?_
      exact (P.corner_face d).2 (h d rfl h1)
    · refine P.corner_star (d := M.α d) he.symm h1 hef ((P.corner_face _).1 (h _ ?_ ?_))
      · rw [M.vt_φ, M.αα]
      · rwa [M.fc_φ]
  · exact fun e he hef => P.corner_star he.symm hs hef P.corner_start

/-- A corner of an inner face is the only highest one in some direction close to the normal of the
next side. -/
private theorem peak {d : D} (hd : M.fc d ≠ S.f0) : ∃ h : V → ℝ,
    (∀ i j, orient P.x P.y (M.vt d) (M.vt (M.α d)) i < orient P.x P.y (M.vt d) (M.vt (M.α d)) j →
      h j < h i) ∧ ∀ e, M.fc e = M.fc d → h (M.vt d) ≤ h (M.vt e) → e = d := by
  have hij : M.vt d ≠ M.vt (M.α d) := (S.loop d).symm
  have hKp : 0 < orient P.x P.y (M.vt d) (M.vt (M.α d)) (M.vt (M.φ.symm d)) := by
    have := P.corner_pos (M.φ.symm d) (by rw [M.fc_φ']; exact hd)
    rwa [corner, M.vt_αφ', Equiv.apply_symm_apply, orient_rot] at this
  have h0 := orient_right P.x P.y (M.vt d) (M.vt (M.α d))
  rw [orient_lin'] at h0 hKp
  obtain ⟨u, v, hin, hlt, hji⟩ := exists_tilt P.inj (P.ne_dir' hij) hij (by linarith)
  refine ⟨lin P.x P.y u v, fun a b hab => ?_, fun e he hle => ?_⟩
  · rw [orient_lin', orient_lin'] at hab
    exact hlt b a (by linarith)
  · exact P.face_max hin (hlt _ _ (by linarith)) hji he hle

include P in
/-- An inner face visits a vertex only once. -/
private theorem face_inj {d e : D} (hd : M.fc d ≠ S.f0) (he : M.fc e = M.fc d)
    (h : M.vt e = M.vt d) : e = d := by
  obtain ⟨f, -, hf⟩ := P.peak hd
  exact hf e he (by rw [h])

/-- Inner faces are convex: a corner is never to the right of a side. -/
private theorem face_convex {d e : D} (hd : M.fc d ≠ S.f0) (he : M.fc e = M.fc d) :
    0 ≤ orient P.x P.y (M.vt d) (M.vt (M.α d)) (M.vt e) := by
  obtain ⟨f, h1, hf⟩ := P.peak hd
  by_contra! hcon
  have h0 : orient P.x P.y (M.vt d) (M.vt (M.α d)) (M.vt d) = 0 := by unfold orient; ring
  have := h1 (M.vt e) (M.vt d) (by rw [h0]; exact hcon)
  have := hf e he this.le
  rw [this, h0] at hcon
  exact lt_irrefl _ hcon

end Placement

/-- Forces at the corners of a triangle with zero sum and zero moment are cancelled by forces along
its sides. -/
private theorem resolve {ax ay bx y_b cx cy rx ry sx sy tx ty : ℝ}
    (hΔ : (bx - ax) * (cy - ay) - (y_b - ay) * (cx - ax) ≠ 0)
    (h1 : rx + sx + tx = 0) (h2 : ry + sy + ty = 0)
    (h3 : (ax * ry - ay * rx) + (bx * sy - y_b * sx) + (cx * ty - cy * tx) = 0) :
    ∃ p q r : ℝ, rx + p * (bx - ax) + r * (cx - ax) = 0 ∧ ry + p * (y_b - ay) + r * (cy - ay) = 0 ∧
      sx + p * (ax - bx) + q * (cx - bx) = 0 ∧ sy + p * (ay - y_b) + q * (cy - y_b) = 0 ∧
      tx + q * (bx - cx) + r * (ax - cx) = 0 ∧ ty + q * (y_b - cy) + r * (ay - cy) = 0 := by
  set Δ := (bx - ax) * (cy - ay) - (y_b - ay) * (cx - ax) with hΔd
  have hΔi : Δ * Δ⁻¹ = 1 := mul_inv_cancel₀ hΔ
  refine ⟨-(rx * (cy - ay) - ry * (cx - ax)) * Δ⁻¹, -((bx - ax) * sy - (y_b - ay) * sx) * Δ⁻¹,
    -((bx - ax) * ry - (y_b - ay) * rx) * Δ⁻¹, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (-rx) * hΔi + rx * Δ⁻¹ * hΔd
  · linear_combination (-ry) * hΔi + ry * Δ⁻¹ * hΔd
  · have ht : tx = - rx - sx := by linarith
    have ht' : ty = - ry - sy := by linarith
    rw [ht, ht'] at h3
    linear_combination (-sx) * hΔi + sx * Δ⁻¹ * hΔd + (bx - ax) * Δ⁻¹ * h3
  · have ht : tx = - rx - sx := by linarith
    have ht' : ty = - ry - sy := by linarith
    rw [ht, ht'] at h3
    linear_combination (-sy) * hΔi + sy * Δ⁻¹ * hΔd + (y_b - ay) * Δ⁻¹ * h3
  · have ht : tx = - rx - sx := by linarith
    have ht' : ty = - ry - sy := by linarith
    rw [ht, ht'] at h3
    rw [ht]
    linear_combination (sx + rx) * hΔi - (sx + rx) * Δ⁻¹ * hΔd - (bx - ax) * Δ⁻¹ * h3
  · have ht : tx = - rx - sx := by linarith
    have ht' : ty = - ry - sy := by linarith
    rw [ht, ht'] at h3
    rw [ht']
    linear_combination (sy + ry) * hΔi - (sy + ry) * Δ⁻¹ * hΔd - (y_b - ay) * Δ⁻¹ * h3

/-- Every conserved flow on the darts is a difference of values on the faces. This property
expresses that the map has genus zero. -/
private def FlowExact (M : CombMap V F D) : Prop :=
  ∀ θ : D → ℝ, (∀ d, θ (M.α d) = -θ d) → (∀ i, ∑ d with M.vt d = i, θ d = 0) →
    ∃ g : F → ℝ, ∀ d, θ d = g (M.fc d) - g (M.fc (M.α d))

omit [DecidableEq V] [Fintype V] [Fintype F] in
/-- An antisymmetric function on the darts has sum zero. -/
private theorem sum_anti {θ : D → ℝ} (h : ∀ d, θ (M.α d) = -θ d) : ∑ d, θ d = 0 := by
  have : ∑ d, θ d = ∑ d, θ (M.α d) :=
    (Equiv.sum_comp (⟨M.α, M.α, M.αα, M.αα⟩ : Equiv.Perm D) θ).symm
  simp only [h, sum_neg_distrib] at this
  linarith

namespace Placement

variable (P : Placement S)

/-- The weights of the sides of the outer triangle can be changed so that all vertices are in
balance. -/
private theorem exists_stress : ∃ ω' : D → ℝ, (∀ d, ω' (M.α d) = ω' d) ∧
    (∀ d, M.fc d ≠ S.f0 → M.fc (M.α d) ≠ S.f0 → ω' d = P.ω d) ∧
    (∀ i, ∑ d with M.vt d = i, ω' d * (P.x (M.vt (M.α d)) - P.x i) = 0) ∧
    (∀ i, ∑ d with M.vt d = i, ω' d * (P.y (M.vt (M.α d)) - P.y i) = 0) := by
  classical
  have ab := S.ab; have bc := S.bc; have ca := S.ca
  set a := M.vt S.da with ha
  set b := M.vt S.db with hb
  set c := M.vt S.dc with hc
  set T : (V → ℝ) → V → ℝ := fun x i => ∑ d with M.vt d = i, P.ω d * (x (M.vt (M.α d)) - x i)
    with hT
  have hT' : ∀ x i, T x i = ∑ d with M.vt d = i, P.ω d * (x (M.vt (M.α d)) - x (M.vt d)) := by
    intro x i
    refine sum_congr rfl fun d hd => ?_
    simp only [mem_filter, mem_univ, true_and] at hd
    rw [hd]
  have h3 : ∀ f : V → ℝ, (∀ i, i ≠ a → i ≠ b → i ≠ c → f i = 0) →
      ∑ i, f i = f a + f b + f c := by
    intro f hf
    rw [← sum_subset (subset_univ {a, b, c}) (fun i _ hi => ?_)]
    · rw [sum_insert, sum_insert, sum_singleton, add_assoc]
      · simpa using bc
      · simpa using ⟨ab, ca.symm⟩
    · simp only [mem_insert, mem_singleton, not_or] at hi
      exact hf i hi.1 hi.2.1 hi.2.2
  have hTx : ∀ i, i ≠ a → i ≠ b → i ≠ c → T P.x i = 0 := P.hx
  have hTy : ∀ i, i ≠ a → i ≠ b → i ≠ c → T P.y i = 0 := P.hy
  have hsum : ∀ x, ∑ i, T x i = 0 := by
    intro x
    simp only [hT']
    rw [sum_fiberwise]
    exact sum_anti fun d => by rw [M.αα, P.ω_α]; ring
  have htor : ∑ i, (P.x i * T P.y i - P.y i * T P.x i) = 0 := by
    have : ∀ i, P.x i * T P.y i - P.y i * T P.x i = ∑ d with M.vt d = i,
        P.ω d * (P.x (M.vt d) * P.y (M.vt (M.α d)) - P.y (M.vt d) * P.x (M.vt (M.α d))) := by
      intro i
      simp only [hT, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun d hd => ?_
      simp only [mem_filter, mem_univ, true_and] at hd
      rw [hd]; ring
    simp only [this]
    rw [sum_fiberwise]
    exact sum_anti fun d => by rw [M.αα, P.ω_α]; ring
  have hsx := hsum P.x
  have hsy := hsum P.y
  rw [h3 _ hTx] at hsx
  rw [h3 _ hTy] at hsy
  rw [h3 _ (fun i h1 h2 h3 => by rw [hTx i h1 h2 h3, hTy i h1 h2 h3]; ring)] at htor
  obtain ⟨p, q, r, e1, e2, e3, e4, e5, e6⟩ := resolve P.neg.ne hsx hsy htor
  let ind : D → D → ℝ := fun e d => if d = e ∨ d = M.α e then 1 else 0
  have ind_α : ∀ e d, ind e (M.α d) = ind e d := by
    intro e d
    have : (M.α d = e ∨ M.α d = M.α e) ↔ (d = e ∨ d = M.α e) := by
      constructor
      · rintro (h | h)
        · exact Or.inr (by rw [← h, M.αα])
        · exact Or.inl (by rw [← M.αα d, h, M.αα])
      · rintro (h | h)
        · exact Or.inr (by rw [h])
        · exact Or.inl (by rw [h, M.αα])
    simp only [ind, this]
  have ind0 : ∀ e d, M.fc e = S.f0 → M.fc d ≠ S.f0 → M.fc (M.α d) ≠ S.f0 → ind e d = 0 := by
    intro e d h h1 h2
    simp only [ind]
    rw [ite_eq_right]
    rintro (rfl | rfl)
    · exact h1 h
    · exact h2 (by rw [M.αα]; exact h)
  have ind_sum : ∀ (e : D) (x : V → ℝ) (i : V),
      ∑ d with M.vt d = i, ind e d * (x (M.vt (M.α d)) - x i) =
      (if M.vt e = i then x (M.vt (M.α e)) - x i else 0) +
      (if M.vt (M.α e) = i then x (M.vt e) - x i else 0) := by
    intro e x i
    have h1 : ∀ d, ind e d = (if d = e then 1 else 0) + (if d = M.α e then 1 else 0) := by
      intro d
      simp only [ind]
      by_cases h1 : d = e
      · subst h1; simp [(M.α_ne d).symm]
      · by_cases h2 : d = M.α e
        · simp [h2, M.α_ne e]
        · simp [h1, h2]
    simp only [h1, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq', sum_ite_eq']
    simp [M.αα]
  refine ⟨fun d => P.ω d + p * ind S.da d + q * ind S.db d + r * ind S.dc d, ?_, ?_, ?_, ?_⟩
  · intro d; simp only [ind_α, P.ω_α]
  · intro d h1 h2
    simp only [ind0 _ d rfl h1 h2, ind0 _ d S.fc_db h1 h2, ind0 _ d S.fc_dc h1 h2]; ring
  all_goals
    intro i
    simp only [add_mul, sum_add_distrib, mul_assoc]
    simp only [← mul_sum, ind_sum, S.t_da, S.t_db, S.t_dc]
    simp only [← ha, ← hb, ← hc]
  · change T P.x i + _ + _ + _ = 0
    by_cases h1 : i = a
    · subst h1; simp only [ab.symm, ca, ite_true, ite_false]
      linarith
    by_cases h2 : i = b
    · subst h2; simp only [ab, bc.symm, ite_true, ite_false]
      linarith
    by_cases h3 : i = c
    · subst h3; simp only [ca.symm, bc, ite_true, ite_false]
      linarith
    rw [hTx i h1 h2 h3]
    simp [Ne.symm h1, Ne.symm h2, Ne.symm h3]
  · change T P.y i + _ + _ + _ = 0
    by_cases h1 : i = a
    · subst h1; simp only [ab.symm, ca, ite_true, ite_false]
      linarith
    by_cases h2 : i = b
    · subst h2; simp only [ab, bc.symm, ite_true, ite_false]
      linarith
    by_cases h3 : i = c
    · subst h3; simp only [ca.symm, bc, ite_true, ite_false]
      linarith
    rw [hTy i h1 h2 h3]
    simp [Ne.symm h1, Ne.symm h2, Ne.symm h3]

/-- The lift: affine functions on the faces that differ across an edge by a multiple of the equation
of its line, and the heights of the vertices. The multiples are positive between inner faces. -/
private theorem exists_lift (hflow : FlowExact M) : ∃ (A B C : F → ℝ) (z : V → ℝ),
    (∀ d, z (M.vt d) = A (M.fc d) * P.x (M.vt d) + B (M.fc d) * P.y (M.vt d) + C (M.fc d)) ∧
    (∀ d, ∃ w : ℝ, (M.fc d ≠ S.f0 → M.fc (M.α d) ≠ S.f0 → 0 < w) ∧ ∀ X Y : ℝ,
      (A (M.fc d) * X + B (M.fc d) * Y + C (M.fc d)) -
        (A (M.fc (M.α d)) * X + B (M.fc (M.α d)) * Y + C (M.fc (M.α d))) =
      w * ((P.x (M.vt (M.α d)) - P.x (M.vt d)) * (Y - P.y (M.vt d)) -
        (P.y (M.vt (M.α d)) - P.y (M.vt d)) * (X - P.x (M.vt d)))) := by
  classical
  obtain ⟨w, h1, h2, h3, h4⟩ := P.exists_stress
  have h3' : ∀ i, ∑ d with M.vt d = i, w d * (P.x (M.vt (M.α d)) - P.x (M.vt d)) = 0 := by
    intro i; rw [← h3 i]
    refine sum_congr rfl fun d hd => ?_
    simp only [mem_filter, mem_univ, true_and] at hd
    rw [hd]
  have h4' : ∀ i, ∑ d with M.vt d = i, w d * (P.y (M.vt (M.α d)) - P.y (M.vt d)) = 0 := by
    intro i; rw [← h4 i]
    refine sum_congr rfl fun d hd => ?_
    simp only [mem_filter, mem_univ, true_and] at hd
    rw [hd]
  obtain ⟨A, hA⟩ := hflow (fun d => - (w d * (P.y (M.vt (M.α d)) - P.y (M.vt d))))
    (fun d => by simp only [M.αα, h1]; ring)
    (fun i => by rw [sum_neg_distrib, h4', neg_zero])
  obtain ⟨B, hB⟩ := hflow (fun d => w d * (P.x (M.vt (M.α d)) - P.x (M.vt d)))
    (fun d => by simp only [M.αα, h1]; ring) h3'
  obtain ⟨C, hC⟩ := hflow (fun d => w d * (P.x (M.vt d) * P.y (M.vt (M.α d)) -
      P.y (M.vt d) * P.x (M.vt (M.α d))))
    (fun d => by simp only [M.αα, h1]; ring) (fun i => by
      have : ∑ d with M.vt d = i, w d * (P.x (M.vt d) * P.y (M.vt (M.α d)) -
        P.y (M.vt d) * P.x (M.vt (M.α d))) =
        P.x i * ∑ d with M.vt d = i, w d * (P.y (M.vt (M.α d)) - P.y (M.vt d)) -
        P.y i * ∑ d with M.vt d = i, w d * (P.x (M.vt (M.α d)) - P.x (M.vt d)) := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun d hd => ?_
        simp only [mem_filter, mem_univ, true_and] at hd
        rw [hd]; ring
      rw [this, h3', h4']; ring)
  have hdiff : ∀ d, ∀ X Y : ℝ,
      (A (M.fc d) * X + B (M.fc d) * Y + C (M.fc d)) -
        (A (M.fc (M.α d)) * X + B (M.fc (M.α d)) * Y + C (M.fc (M.α d))) =
      w d * ((P.x (M.vt (M.α d)) - P.x (M.vt d)) * (Y - P.y (M.vt d)) -
        (P.y (M.vt (M.α d)) - P.y (M.vt d)) * (X - P.x (M.vt d))) := by
    intro d X Y
    linear_combination (-X) * hA d - Y * hB d - hC d
  let zz : D → ℝ := fun d => A (M.fc d) * P.x (M.vt d) + B (M.fc d) * P.y (M.vt d) + C (M.fc d)
  have hz : ∀ d e, M.vt d = M.vt e → zz e = zz d := by
    intro d e h
    refine cyc_ind (P := fun e => zz e = zz d) ?_ (M.vt_trans d e h) rfl
    intro e he
    rw [← he]
    have := hdiff (M.σ e) (P.x (M.vt e)) (P.y (M.vt e))
    rw [M.fc_ασ, M.vt_σ] at this
    simp only [zz, M.vt_σ]
    linarith
  refine ⟨A, B, C, fun i => zz (M.vt_surj i).choose, fun d => hz _ _ (M.vt_surj _).choose_spec.symm,
    fun d => ⟨w d, fun h h' => by rw [h2 d h h']; exact P.ω_pos d, hdiff d⟩⟩

end Placement

end

/-! ### A point is inside at most one inner face -/

section

open Finset Filter Topology

variable {V F D : Type*} [Fintype V] [Fintype F] [Fintype D] [DecidableEq V]
  {M : CombMap V F D} {S : OuterTriangle M}

namespace Placement

variable (P : Placement S)

/-- The position of the point `(X, Y)` relative to the line of the dart `d`; it is positive on the
left. -/
private def q (X Y : ℝ) (d : D) : ℝ :=
  (P.x (M.vt (M.α d)) - P.x (M.vt d)) * (Y - P.y (M.vt d)) -
    (P.y (M.vt (M.α d)) - P.y (M.vt d)) * (X - P.x (M.vt d))

private theorem q_α (X Y : ℝ) (d : D) : P.q X Y (M.α d) = -P.q X Y d := by
  unfold q; rw [M.αα]; ring

private theorem q_vt (d : D) (i : V) :
    P.q (P.x i) (P.y i) d = orient P.x P.y (M.vt d) (M.vt (M.α d)) i := rfl

/-- The signed number of crossings of the dart `d` with the upward vertical ray from `(X, Y)`. -/
private noncomputable def ray (X Y : ℝ) (d : D) : ℤ :=
  (if (P.x (M.vt d) ≤ X ∧ X < P.x (M.vt (M.α d))) ∧ P.q X Y d < 0 then 1 else 0) -
  (if (P.x (M.vt (M.α d)) ≤ X ∧ X < P.x (M.vt d)) ∧ 0 < P.q X Y d then 1 else 0)

private theorem ray_α (X Y : ℝ) (d : D) : P.ray X Y (M.α d) = -P.ray X Y d := by
  unfold ray; simp only [M.αα, P.q_α, neg_neg_iff_pos, neg_pos]; ring

private theorem sum_ray (X Y : ℝ) : ∑ d, P.ray X Y d = 0 := by
  have : ∑ d, P.ray X Y d = ∑ d, P.ray X Y (M.α d) :=
    (Equiv.sum_comp (⟨M.α, M.α, M.αα, M.αα⟩ : Equiv.Perm D) _).symm
  simp only [P.ray_α, sum_neg_distrib] at this
  omega

omit [Fintype V] [Fintype F] [Fintype D] [DecidableEq V] in
private theorem level_step (a b X : ℝ) (p : Prop) [Decidable p] :
    (if a ≤ X ∧ X < b then (1 : ℤ) else 0) ≤
      (if X < b ∧ a < b then 1 else 0) - (if X < a ∧ p then 1 else 0) +
      (if p ∧ ¬ a < b then 1 else 0) := by
  grind

omit [Fintype V] [Fintype F] [DecidableEq V] in
/-- A cyclic sequence with two changes of direction crosses a level upwards at most once. -/
private theorem cross_le [DecidableEq F] {s : D → Bool} {x : V → ℝ} {f : F}
    (h2 : M.faceChanges s f = 2) (X : ℝ) (hs : ∀ d, s d = decide (x (M.vt d) < x (M.vt (M.α d)))) :
    ∑ d with M.fc d = f, (if x (M.vt d) ≤ X ∧ X < x (M.vt (M.α d)) then (1 : ℤ) else 0) ≤ 1 := by
  classical
  let Ψ : D → ℤ := fun d => if X < x (M.vt d) ∧ s (M.φ.symm d) = true then 1 else 0
  have key : ∀ d, (if x (M.vt d) ≤ X ∧ X < x (M.vt (M.α d)) then (1 : ℤ) else 0) ≤
      Ψ (M.φ d) - Ψ d + (if s (M.φ.symm d) = true ∧ s d = false then 1 else 0) := by
    intro d
    simp only [Ψ, Equiv.symm_apply_apply, M.vt_φ, hs d, decide_eq_true_eq, decide_eq_false_iff_not]
    exact level_step _ _ _ _
  refine (sum_le_sum fun d _ => key d).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, M.sum_face, sub_self, zero_add, sum_boole, filter_filter]
  norm_cast
  by_contra! hcon
  -- two changes `true → false` and one change `false → true`
  obtain ⟨p, r, hp, hr, hpr⟩ := one_lt_card_iff.1 hcon
  simp only [mem_filter, mem_univ, true_and] at hp hr
  obtain ⟨m, hm, hm1, hm2⟩ := cyc_change (P := fun x => s x = false)
    (M.fc_trans p (M.φ.symm p) (M.fc_φ' p).symm) hp.2.2
    (by simp [hp.2.1])
  have hmf : M.fc m = f := (M.fc_cycle hm).trans hp.1
  have : 3 ≤ M.faceChanges s f := by
    have h3 : ({M.φ.symm p, M.φ.symm r, m} : Finset D).card = 3 := by
      rw [card_eq_three]
      refine ⟨_, _, _, fun h => hpr (M.φ.symm.injective h), ?_, ?_, rfl⟩
      · rintro rfl; simp [hp.2.1] at hm1
      · rintro rfl; simp [hr.2.1] at hm1
    rw [M.faceChanges_eq, ← h3]
    refine card_le_card fun z hz => ?_
    simp only [mem_insert, mem_singleton] at hz
    simp only [mem_filter, mem_univ, true_and]
    rcases hz with rfl | rfl | rfl
    · rw [M.fc_φ', Equiv.apply_symm_apply, hp.2.1, hp.2.2]; exact ⟨hp.1, by simp⟩
    · rw [M.fc_φ', Equiv.apply_symm_apply, hr.2.1, hr.2.2]; exact ⟨hr.1, by simp⟩
    · refine ⟨hmf, ?_⟩; rw [hm1]; simpa using hm2
  omega

omit [Fintype V] [Fintype F] [DecidableEq V] in
/-- The upward and downward crossings of a level along a face balance. -/
private theorem cross_eq [DecidableEq F] (x : V → ℝ) (f : F) (X : ℝ) :
    ∑ d with M.fc d = f, (if x (M.vt d) ≤ X ∧ X < x (M.vt (M.α d)) then (1 : ℤ) else 0) =
    ∑ d with M.fc d = f, (if x (M.vt (M.α d)) ≤ X ∧ X < x (M.vt d) then (1 : ℤ) else 0) := by
  have h := M.sum_face f (fun d => if x (M.vt d) ≤ X then (1 : ℤ) else 0)
  rw [← sub_eq_zero, ← sum_sub_distrib] at h ⊢
  rw [← neg_eq_zero, ← sum_neg_distrib, ← h]
  refine sum_congr rfl fun d _ => ?_
  rw [M.vt_φ]
  by_cases h1 : x (M.vt d) ≤ X <;> by_cases h2 : x (M.vt (M.α d)) ≤ X <;>
    simp [h1, h2, not_lt.2, lt_of_not_ge] <;> simp_all

variable (hx : Function.Injective P.x)
include hx

/-- A face crosses a vertical line from left to right at most once. -/
private theorem crossP [DecidableEq F] (f : F) (X : ℝ) :
    ∑ d with M.fc d = f, (if P.x (M.vt d) ≤ X ∧ X < P.x (M.vt (M.α d)) then (1 : ℤ) else 0) ≤
      1 := by
  have h1 : ∀ i, lin P.x P.y 1 0 i = P.x i := fun i => by simp [lin]
  have h := (P.counts (u := 1) (v := 0) (by simpa only [h1, Function.Injective] using hx)).2 f
  exact cross_le h X (fun d => by simp only [h1])

/-- The signed number of crossings of the outer face with a vertical ray is at most one. -/
private theorem ray_outer [DecidableEq F] (X Y : ℝ) : ∑ d with M.fc d = S.f0, P.ray X Y d ≤ 1 := by
  refine le_trans (sum_le_sum fun d _ => ?_) (P.crossP hx S.f0 X)
  unfold ray
  split_ifs <;> first | omega | (exfalso; tauto)

/-- The signed number of crossings of an inner face with a vertical ray is not positive. -/
private theorem ray_inner [DecidableEq F] (f : F) (hf : f ≠ S.f0) (X Y : ℝ) :
    ∑ d with M.fc d = f, P.ray X Y d ≤ 0 := by
  classical
  unfold ray
  rw [sum_sub_distrib, sub_nonpos]
  by_cases h : ∃ d, M.fc d = f ∧ (P.x (M.vt d) ≤ X ∧ X < P.x (M.vt (M.α d))) ∧ P.q X Y d < 0
  · obtain ⟨d, hd, h1, h2⟩ := h
    have hle : ∑ d with M.fc d = f, (if (P.x (M.vt d) ≤ X ∧ X < P.x (M.vt (M.α d))) ∧
        P.q X Y d < 0 then (1 : ℤ) else 0) ≤ 1 := by
      refine le_trans (sum_le_sum fun d _ => ?_) (P.crossP hx f X)
      split_ifs <;> first | omega | (exfalso; tauto)
    refine hle.trans ?_
    -- there is a dart crossing back
    have hge : 1 ≤ ∑ d with M.fc d = f,
        (if P.x (M.vt (M.α d)) ≤ X ∧ X < P.x (M.vt d) then (1 : ℤ) else 0) := by
      rw [← cross_eq]
      have := single_le_sum (s := ({d | M.fc d = f} : Finset D))
        (f := fun d => if P.x (M.vt d) ≤ X ∧ X < P.x (M.vt (M.α d)) then (1 : ℤ) else 0)
        (fun d _ => by split_ifs <;> simp) (mem_filter.2 ⟨mem_univ d, hd⟩)
      simpa [h1] using this
    obtain ⟨e, he, he'⟩ : ∃ e, M.fc e = f ∧ (P.x (M.vt (M.α e)) ≤ X ∧ X < P.x (M.vt e)) := by
      by_contra! hcon
      rw [sum_eq_zero] at hge
      · omega
      · intro d hd
        simp only [mem_filter, mem_univ, true_and] at hd
        rw [ite_eq_right]
        exact fun h => absurd h.2 (not_lt.2 (hcon d hd h.1))
    have hq : 0 < P.q X Y e := by
      have c1 := P.face_convex (d := d) (e := e) (by rwa [hd]) (by rw [he, hd])
      have c2 := P.face_convex (d := d) (e := M.φ e) (by rwa [hd]) (by rw [M.fc_φ, he, hd])
      rw [M.vt_φ] at c2
      unfold q at h2 ⊢
      unfold orient at c1 c2
      set x1 := P.x (M.vt d); set y1 := P.y (M.vt d)
      set x2 := P.x (M.vt (M.α d)); set y2 := P.y (M.vt (M.α d))
      set x3 := P.x (M.vt e); set y3 := P.y (M.vt e)
      set x4 := P.x (M.vt (M.α e)); set y4 := P.y (M.vt (M.α e))
      have hx12 : 0 < x2 - x1 := by linarith [h1.1, h1.2]
      have h3 : 0 < x3 - X := by linarith [he'.2]
      have h4 : 0 ≤ X - x4 := by linarith [he'.1]
      have h5 := mul_nonneg h3.le c2
      have h6 := mul_nonneg h4 c1
      have h7 : 0 < (x3 - x4) * -((x2 - x1) * (Y - y1) - (y2 - y1) * (X - x1)) :=
        mul_pos (by linarith) (by linarith)
      refine pos_of_mul_pos_right (a := x2 - x1) ?_ hx12.le
      nlinarith [h5, h6, h7]
    have := single_le_sum (s := ({d | M.fc d = f} : Finset D))
      (f := fun d => if (P.x (M.vt (M.α d)) ≤ X ∧ X < P.x (M.vt d)) ∧ 0 < P.q X Y d
        then (1 : ℤ) else 0)
      (fun d _ => by split_ifs <;> simp) (mem_filter.2 ⟨mem_univ e, he⟩)
    simpa [he', hq] using this
  · push Not at h
    rw [sum_eq_zero]
    · exact sum_nonneg fun d _ => by split_ifs <;> simp
    · intro d hd
      simp only [mem_filter, mem_univ, true_and] at hd
      rw [ite_eq_right]
      exact fun h' => absurd h'.2 (not_lt.2 (h d hd h'.1))

/-- The signed number of crossings of an inner face with the vertical ray from a point inside it is
negative. -/
private theorem ray_inside [DecidableEq F] (f : F) (hf : f ≠ S.f0) (X Y : ℝ)
    (hin : ∀ d, M.fc d = f → 0 < P.q X Y d) : ∑ d with M.fc d = f, P.ray X Y d ≤ -1 := by
  classical
  obtain ⟨d0, hd0⟩ := M.fc_surj f
  -- a point inside is a positive combination at every corner
  have corner : ∀ d, M.fc d = f → ∃ κ a b : ℝ, 0 < κ ∧ 0 < a ∧ 0 < b ∧
      κ * (X - P.x (M.vt d)) = a * (P.x (M.vt (M.α d)) - P.x (M.vt d)) +
        b * (P.x (M.vt (M.φ.symm d)) - P.x (M.vt d)) := by
    intro d hd
    have hf' : M.fc (M.φ.symm d) = f := by rw [M.fc_φ', hd]
    have hK := P.corner_pos (M.φ.symm d) (by rwa [hf'])
    have h1 := hin _ hd
    have h2 := hin _ hf'
    refine ⟨_, _, _, hK, h2, h1, ?_⟩
    unfold corner q orient
    rw [M.vt_αφ', Equiv.apply_symm_apply]; ring
  obtain ⟨m, hm, hmax⟩ := exists_max_image {d | M.fc d = f} (fun d => P.x (M.vt d))
    ⟨d0, by simp [hd0]⟩
  obtain ⟨n, hn, hmin⟩ := exists_min_image {d | M.fc d = f} (fun d => P.x (M.vt d))
    ⟨d0, by simp [hd0]⟩
  simp only [mem_filter, mem_univ, true_and] at hm hmax hn hmin
  have hX1 : X < P.x (M.vt m) := by
    obtain ⟨κ, a, b, hκ, ha, hb, h⟩ := corner m hm
    have h1 := hmax (M.φ m) (by rw [M.fc_φ, hm])
    rw [M.vt_φ] at h1
    have h1 := lt_of_le_of_ne h1 (hx.ne (S.loop m))
    have h2 := hmax (M.φ.symm m) (by rw [M.fc_φ', hm])
    have : κ * (X - P.x (M.vt m)) < 0 := by
      rw [h]
      have := mul_neg_of_pos_of_neg ha (sub_neg.2 h1)
      have := mul_nonpos_of_nonneg_of_nonpos hb.le (sub_nonpos.2 h2)
      linarith
    have := neg_of_mul_neg_right this hκ.le
    linarith
  have hX2 : P.x (M.vt n) < X := by
    obtain ⟨κ, a, b, hκ, ha, hb, h⟩ := corner n hn
    have h1 := hmin (M.φ n) (by rw [M.fc_φ, hn])
    rw [M.vt_φ] at h1
    have h1 := lt_of_le_of_ne h1 (hx.ne (S.loop n).symm)
    have h2 := hmin (M.φ.symm n) (by rw [M.fc_φ', hn])
    have : 0 < κ * (X - P.x (M.vt n)) := by
      rw [h]
      have := mul_pos ha (sub_pos.2 h1)
      have := mul_nonneg hb.le (sub_nonneg.2 h2)
      linarith
    have := pos_of_mul_pos_right this hκ.le
    linarith
  obtain ⟨e, he, he1, he2⟩ := cyc_change (P := fun d => X < P.x (M.vt d))
    (M.fc_trans m n (by rw [hm, hn])) hX1 (not_lt.2 hX2.le)
  rw [M.vt_φ, not_lt] at he2
  have hef : M.fc e = f := (M.fc_cycle he).trans hm
  have hterm : ∀ d ∈ ({d | M.fc d = f} : Finset D), P.ray X Y d ≤ 0 := by
    intro d hd
    simp only [mem_filter, mem_univ, true_and] at hd
    have := hin d hd
    unfold ray
    simp only [not_lt.2 this.le, and_false, ite_false]
    split_ifs <;> simp
  have hee : P.ray X Y e = -1 := by
    have := hin e hef
    unfold ray
    simp [not_lt.2 this.le, this, he1, he2]
  rw [← hee]
  have := sum_le_sum_of_subset_of_nonneg (s := {e}) (t := ({d | M.fc d = f} : Finset D))
    (f := fun d => - P.ray X Y d) (by simpa using hef) (fun d hd _ => by
      have := hterm d hd; linarith)
  simp only [sum_singleton, sum_neg_distrib] at this
  linarith

/-- A point is inside at most one inner face, if no two vertices have the same abscissa. -/
private theorem inside_unique' {f g : F} (hf : f ≠ S.f0) (hg : g ≠ S.f0) {X Y : ℝ}
    (h1 : ∀ d, M.fc d = f → 0 < P.q X Y d) (h2 : ∀ d, M.fc d = g → 0 < P.q X Y d) : f = g := by
  classical
  by_contra hfg
  have hs := P.sum_ray X Y
  rw [← sum_fiberwise (s := univ) (g := M.fc)] at hs
  have h3 : ∑ f' : F, ∑ d with M.fc d = f', P.ray X Y d ≤
      ∑ f' : F, ((if f' = S.f0 then 1 else 0) - (if f' = f then 1 else 0) -
        (if f' = g then 1 else 0)) := by
    refine sum_le_sum fun f' _ => ?_
    by_cases a0 : f' = S.f0
    · simp only [a0, hf.symm, hg.symm, ite_true, ite_false]
      simpa using P.ray_outer hx X Y
    · by_cases a1 : f' = f
      · subst a1
        simp only [a0, hfg, ite_true, ite_false]
        simpa using P.ray_inside hx f' hf X Y h1
      · by_cases a2 : f' = g
        · subst a2
          simp only [a0, a1, ite_true, ite_false]
          simpa using P.ray_inside hx f' hg X Y h2
        · simp only [a0, a1, a2, ite_false]
          simpa using P.ray_inner hx f' a0 X Y
  rw [hs] at h3
  simp [sum_sub_distrib] at h3

end Placement

end

/-! ### The lift is globally convex -/

section

open Finset Filter Topology

variable {V F D : Type*} [Fintype V] [Fintype F] [Fintype D] [DecidableEq V]
  {M : CombMap V F D} {S : OuterTriangle M}

/-- A nonzero polynomial of degree at most two has no small positive roots. -/
private theorem ev_ne {a b c : ℝ} (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, a + δ * b + δ ^ 2 * c ≠ 0 := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hc : c ≠ 0 := fun hc => h ⟨ha, hb, hc⟩
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ : 0 < δ := hδ
      rw [ha, hb]; simp [hc, hδ.ne']
    · have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, b + δ * c ≠ 0 := by
        refine eventually_nhdsWithin_of_eventually_nhds ?_
        exact ContinuousAt.eventually_ne (by fun_prop) (by simpa using hb)
      filter_upwards [self_mem_nhdsWithin, h1] with δ hδ h2
      have hδ : 0 < δ := hδ
      rw [ha]
      have : (0 : ℝ) + δ * b + δ ^ 2 * c = δ * (b + δ * c) := by ring
      rw [this]; exact mul_ne_zero hδ.ne' h2
  · refine eventually_nhdsWithin_of_eventually_nhds ?_
    exact ContinuousAt.eventually_ne (by fun_prop) (by simpa using ha)

namespace Placement

variable (P : Placement S)

private theorem orient_rotated (a b : ℝ) (i j k : V) :
    orient (lin P.x P.y a b) (lin P.x P.y (-b) a) i j k =
      (a ^ 2 + b ^ 2) * orient P.x P.y i j k := by
  unfold orient lin; ring

/-- The same placement in turned coordinates. -/
private def turned {a b : ℝ} (h : 0 < a ^ 2 + b ^ 2) : Placement S where
  x := lin P.x P.y a b
  y := lin P.x P.y (-b) a
  ω := P.ω
  ω_pos := P.ω_pos
  ω_α := P.ω_α
  hx := P.bal a b
  hy := P.bal (-b) a
  gen i j k h1 h2 h3 := by
    rw [P.orient_rotated]; exact mul_ne_zero h.ne' (P.gen i j k h1 h2 h3)
  neg := by rw [P.orient_rotated]; exact mul_neg_of_pos_of_neg h P.neg

/-- A point is inside at most one inner face. -/
private theorem inside_unique {f g : F} (hf : f ≠ S.f0) (hg : g ≠ S.f0) {X Y : ℝ}
    (h1 : ∀ d, M.fc d = f → 0 < P.q X Y d) (h2 : ∀ d, M.fc d = g → 0 < P.q X Y d) : f = g := by
  obtain ⟨a, b, hi, h⟩ : ∃ a b, Function.Injective (lin P.x P.y a b) ∧ 0 < a ^ 2 + b ^ 2 := by
    obtain ⟨a, b, hi, -⟩ : ∃ a b, Function.Injective (lin P.x P.y a b) ∧ True := by
      rcases le_total (lin P.x P.y 1 0 (M.vt S.da)) (lin P.x P.y 1 0 (M.vt S.db)) with h | h
      · obtain ⟨a, b, h, -⟩ := exists_tilt P.inj (Or.inl one_ne_zero) S.ab.symm h
        exact ⟨a, b, h, trivial⟩
      · obtain ⟨a, b, h, -⟩ := exists_tilt P.inj (Or.inl one_ne_zero) S.ab h
        exact ⟨a, b, h, trivial⟩
    refine ⟨a, b, hi, ?_⟩
    by_contra! h0
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact S.ab (hi (by simp [lin, ha, hb]))
  have hq : ∀ d, (P.turned h).q (a * X + b * Y) (-b * X + a * Y) d =
      (a ^ 2 + b ^ 2) * P.q X Y d := by
    intro d; unfold q turned lin; ring
  refine (P.turned h).inside_unique' hi hf hg (X := a * X + b * Y) (Y := -b * X + a * Y)
    (fun d hd => ?_) (fun d hd => ?_)
  · rw [hq]; exact mul_pos h (h1 d hd)
  · rw [hq]; exact mul_pos h (h2 d hd)

/-- The abscissa of a point in the corner at the source of `d`, close to the vertex for small `δ`.
-/
private def Qx (d : D) (δ : ℝ) : ℝ := P.x (M.vt d) + δ * (P.x (M.vt (M.α d)) - P.x (M.vt d)) +
  δ ^ 2 * (P.x (M.vt (M.φ.symm d)) - P.x (M.vt d))

/-- The ordinate of a point in the corner at the source of `d`, close to the vertex for small `δ`.
-/
private def Qy (d : D) (δ : ℝ) : ℝ := P.y (M.vt d) + δ * (P.y (M.vt (M.α d)) - P.y (M.vt d)) +
  δ ^ 2 * (P.y (M.vt (M.φ.symm d)) - P.y (M.vt d))

private theorem q_Q (d e : D) (δ : ℝ) : P.q (P.Qx d δ) (P.Qy d δ) e =
    (1 - δ - δ ^ 2) * orient P.x P.y (M.vt e) (M.vt (M.α e)) (M.vt d) +
    δ * orient P.x P.y (M.vt e) (M.vt (M.α e)) (M.vt (M.α d)) +
    δ ^ 2 * orient P.x P.y (M.vt e) (M.vt (M.α e)) (M.vt (M.φ.symm d)) := by
  unfold q Qx Qy orient; ring

/-- The corner of an inner face at the source of a dart is positively oriented. -/
private theorem left_turn {d : D} (hd : M.fc d ≠ S.f0) :
    0 < orient P.x P.y (M.vt d) (M.vt (M.α d)) (M.vt (M.φ.symm d)) := by
  have := P.corner_pos (M.φ.symm d) (by rw [M.fc_φ']; exact hd)
  rwa [corner, M.vt_αφ', Equiv.apply_symm_apply, orient_rot] at this

/-- Points close to a corner of an inner face are inside the face. -/
private theorem ev_inside {d : D} (hd : M.fc d ≠ S.f0) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ e, M.fc e = M.fc d → 0 < P.q (P.Qx d δ) (P.Qy d δ) e := by
  rw [eventually_all]; intro e
  by_cases he : M.fc e = M.fc d
  swap
  · exact Eventually.of_forall fun _ h => absurd h he
  refine Eventually.mono ?_ fun _ h _ => h
  have hK := P.left_turn hd
  by_cases h1 : e = d
  · subst h1
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ : 0 < δ := hδ
    rw [q_Q, orient_left, orient_right]
    have := mul_pos (pow_pos hδ 2) hK
    linarith
  by_cases h2 : e = M.φ.symm d
  · subst h2
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ : 0 < δ := hδ
    rw [q_Q, M.vt_αφ', orient_left, orient_right, orient_rot]
    have := mul_pos hδ hK
    linarith
  · have h3 : M.vt e ≠ M.vt d := fun h => h1 (P.face_inj hd he h)
    have h4 : M.vt (M.α e) ≠ M.vt d := by
      rw [← M.vt_φ]
      intro h
      refine h2 ?_
      rw [← P.face_inj hd (by rw [M.fc_φ, he]) h, Equiv.symm_apply_apply]
    have h5 : 0 < orient P.x P.y (M.vt e) (M.vt (M.α e)) (M.vt d) :=
      lt_of_le_of_ne (P.face_convex (by rwa [he]) he.symm)
        (P.gen _ _ _ (S.loop e).symm h4 h3.symm).symm
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    simp only [q_Q]
    exact ContinuousAt.eventually_lt continuousAt_const (by fun_prop) (by simpa using h5)

/-- Points close to a corner of an inner face are on no line of an edge. -/
private theorem ev_generic {d : D} (hd : M.fc d ≠ S.f0) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ e, P.q (P.Qx d δ) (P.Qy d δ) e ≠ 0 := by
  rw [eventually_all]; intro e
  have hK := P.left_turn hd
  have hq : ∀ δ, P.q (P.Qx d δ) (P.Qy d δ) e = orient P.x P.y (M.vt e) (M.vt (M.α e)) (M.vt d) +
      δ * ((P.x (M.vt (M.α e)) - P.x (M.vt e)) * (P.y (M.vt (M.α d)) - P.y (M.vt d)) -
        (P.y (M.vt (M.α e)) - P.y (M.vt e)) * (P.x (M.vt (M.α d)) - P.x (M.vt d))) +
      δ ^ 2 * ((P.x (M.vt (M.α e)) - P.x (M.vt e)) * (P.y (M.vt (M.φ.symm d)) - P.y (M.vt d)) -
        (P.y (M.vt (M.α e)) - P.y (M.vt e)) * (P.x (M.vt (M.φ.symm d)) - P.x (M.vt d))) := by
    intro δ; unfold q Qx Qy orient; ring
  simp only [hq]
  refine ev_ne ?_
  rintro ⟨-, h1, h2⟩
  unfold orient at hK
  have h3 := mul_eq_zero.1 (show ((P.x (M.vt (M.α d)) - P.x (M.vt d)) *
    (P.y (M.vt (M.φ.symm d)) - P.y (M.vt d)) - (P.y (M.vt (M.α d)) - P.y (M.vt d)) *
    (P.x (M.vt (M.φ.symm d)) - P.x (M.vt d))) * (P.x (M.vt (M.α e)) - P.x (M.vt e)) = 0 by
      linear_combination (P.x (M.vt (M.α d)) - P.x (M.vt d)) * h2 -
        (P.x (M.vt (M.φ.symm d)) - P.x (M.vt d)) * h1)
  have h4 := mul_eq_zero.1 (show ((P.x (M.vt (M.α d)) - P.x (M.vt d)) *
    (P.y (M.vt (M.φ.symm d)) - P.y (M.vt d)) - (P.y (M.vt (M.α d)) - P.y (M.vt d)) *
    (P.x (M.vt (M.φ.symm d)) - P.x (M.vt d))) * (P.y (M.vt (M.α e)) - P.y (M.vt e)) = 0 by
      linear_combination (P.y (M.vt (M.α d)) - P.y (M.vt d)) * h2 -
        (P.y (M.vt (M.φ.symm d)) - P.y (M.vt d)) * h1)
  exact S.loop e (P.inj _ _ (sub_eq_zero.1 (h3.resolve_left hK.ne'))
    (sub_eq_zero.1 (h4.resolve_left hK.ne')))

/-- Every vertex is on the left of the reverses of the outer darts. -/
private theorem outer_side {e : D} (he : M.fc (M.α e) = S.f0) (k : V) :
    0 ≤ orient P.x P.y (M.vt e) (M.vt (M.α e)) k := by
  have key : ∀ a b c : V, orient P.x P.y a b c < 0 → (∀ z, z = M.vt S.da ∨ z = M.vt S.db ∨
      z = M.vt S.dc → z = a ∨ z = b ∨ z = c) → orient P.x P.y a b k ≤ 0 := by
    intro a b c hneg hz
    have h0 := orient_right P.x P.y a b
    rw [orient_lin] at hneg h0 ⊢
    have : ∀ z, z = M.vt S.da ∨ z = M.vt S.db ∨ z = M.vt S.dc →
        lin P.x P.y (-(P.y b - P.y a)) (P.x b - P.x a) z ≤
        lin P.x P.y (-(P.y b - P.y a)) (P.x b - P.x a) a := by
      intro z h
      rcases hz z h with rfl | rfl | rfl
      · exact le_rfl
      · exact (sub_eq_zero.1 h0).le
      · exact (sub_neg.1 hneg).le
    exact sub_nonpos.2 (P.tri (this _ (Or.inl rfl)) (this _ (Or.inr (Or.inl rfl)))
      (this _ (Or.inr (Or.inr rfl))) k)
  have hn := P.neg
  rw [orient_swap, neg_nonneg]
  rcases S.mem_f0 he with h | h | h
  · have h1 : M.vt e = M.vt S.db := by rw [← M.αα e, h, S.t_da]
    rw [h1, h]
    exact key _ _ _ hn (fun z h => h)
  · have h1 : M.vt e = M.vt S.dc := by rw [← M.αα e, h, S.t_db]
    rw [h1, h]
    exact key _ _ (M.vt S.da) (by rwa [← orient_rot]) (fun z h => by tauto)
  · have h1 : M.vt e = M.vt S.da := by rw [← M.αα e, h, S.t_dc]
    rw [h1, h]
    exact key _ _ (M.vt S.db) (by rwa [orient_rot]) (fun z h => by tauto)

/-- Points close to a corner of an inner face are inside the outer triangle. -/
private theorem ev_outer {d : D} (hd : M.fc d ≠ S.f0) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ e, M.fc (M.α e) = S.f0 → 0 < P.q (P.Qx d δ) (P.Qy d δ) e := by
  have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < 1 - δ - δ ^ 2 := by
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    exact ContinuousAt.eventually_lt continuousAt_const (by fun_prop) (by norm_num)
  filter_upwards [P.ev_generic hd, h1, self_mem_nhdsWithin] with δ h2 h3 h4 e he
  have h4 : 0 < δ := h4
  refine lt_of_le_of_ne ?_ (h2 e).symm
  rw [q_Q]
  have a1 := P.outer_side he (M.vt d)
  have a2 := P.outer_side he (M.vt (M.α d))
  have a3 := P.outer_side he (M.vt (M.φ.symm d))
  positivity

variable {A B C : F → ℝ} {z : V → ℝ}
  (h1 : ∀ d, z (M.vt d) = A (M.fc d) * P.x (M.vt d) + B (M.fc d) * P.y (M.vt d) + C (M.fc d))
  (h2 : ∀ d, ∃ w : ℝ, (M.fc d ≠ S.f0 → M.fc (M.α d) ≠ S.f0 → 0 < w) ∧ ∀ X Y : ℝ,
      (A (M.fc d) * X + B (M.fc d) * Y + C (M.fc d)) -
        (A (M.fc (M.α d)) * X + B (M.fc (M.α d)) * Y + C (M.fc (M.α d))) =
      w * ((P.x (M.vt (M.α d)) - P.x (M.vt d)) * (Y - P.y (M.vt d)) -
        (P.y (M.vt (M.α d)) - P.y (M.vt d)) * (X - P.x (M.vt d))))

include h1 h2

/-- The plane of an inner face is below all lifted vertices. -/
private theorem lift_le {f : F} (hf : f ≠ S.f0) (i : V) :
    A f * P.x i + B f * P.y i + C f ≤ z i := by
  classical
  by_contra! hcon
  obtain ⟨d, rfl, hd⟩ := S.exists_inner i
  rw [h1 d] at hcon
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, A (M.fc d) * P.Qx d δ + B (M.fc d) * P.Qy d δ + C (M.fc d) <
      A f * P.Qx d δ + B f * P.Qy d δ + C f := by
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    unfold Qx Qy
    exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using hcon)
  obtain ⟨δ, e1, e2, e3, e4⟩ :=
    (hev.and ((P.ev_inside hd).and ((P.ev_generic hd).and (P.ev_outer hd)))).exists
  set X := P.Qx d δ
  set Y := P.Qy d δ
  obtain ⟨g, hg, hmax⟩ := exists_max_image {f | f ≠ S.f0} (fun f => A f * X + B f * Y + C f)
    ⟨f, by simp [hf]⟩
  simp only [mem_filter, mem_univ, true_and] at hg hmax
  have hin : ∀ e, M.fc e = g → 0 < P.q X Y e := by
    intro e he
    by_cases h0 : M.fc (M.α e) = S.f0
    · exact e4 e h0
    · obtain ⟨w, hw, hw'⟩ := h2 e
      have := hmax _ h0
      have h3 := hw' X Y
      rw [he] at h3
      refine lt_of_le_of_ne ?_ (e3 e).symm
      refine nonneg_of_mul_nonneg_right (a := w) ?_ (hw (by rwa [he]) h0)
      unfold q
      rw [← h3]; linarith
  have := P.inside_unique hg hd hin e2
  subst this
  exact absurd (hmax f hf) (not_le.2 e1)

/-- The plane of an inner face contains only the lifted vertices of that face. -/
private theorem lift_eq {f : F} (hf : f ≠ S.f0) (i : V)
    (h : A f * P.x i + B f * P.y i + C f = z i) : ∃ d, M.vt d = i ∧ M.fc d = f := by
  by_contra! hcon
  have hin : ∀ e, M.fc e = f → 0 < P.q (P.x i) (P.y i) e := by
    intro e he
    have hne : P.q (P.x i) (P.y i) e ≠ 0 := by
      rw [q_vt]
      refine P.gen _ _ _ (S.loop e).symm ?_ ?_
      · intro h; exact hcon (M.φ e) (by rw [M.vt_φ, h]) (by rw [M.fc_φ, he])
      · intro h; exact hcon e h.symm he
    refine lt_of_le_of_ne ?_ hne.symm
    by_cases h0 : M.fc (M.α e) = S.f0
    · rw [q_vt]; exact P.outer_side h0 i
    · obtain ⟨w, hw, hw'⟩ := h2 e
      have h3 := hw' (P.x i) (P.y i)
      have h4 := P.lift_le h1 h2 h0 i
      rw [he, h] at h3
      refine nonneg_of_mul_nonneg_right (a := w) ?_ (hw (by rwa [he]) h0)
      unfold q
      rw [← h3]; linarith
  obtain ⟨d, rfl, hd⟩ := S.exists_inner i
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ e, M.fc e = f → 0 < P.q (P.Qx d δ) (P.Qy d δ) e := by
    rw [eventually_all]; intro e
    by_cases he : M.fc e = f
    swap
    · exact Eventually.of_forall fun _ h => absurd h he
    refine Eventually.mono ?_ fun _ h _ => h
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    unfold q Qx Qy
    refine ContinuousAt.eventually_lt continuousAt_const (by fun_prop) ?_
    simpa [q] using hin e he
  obtain ⟨δ, e1, e2⟩ := (hev.and (P.ev_inside hd)).exists
  exact hcon d rfl (P.inside_unique hd hf e2 e1)

end Placement

end

/-! ### The polar pair -/

section

open Finset Filter Topology

variable {V F D : Type*}

/-- A polar pair for a map: points `U` for the vertices and vectors `W` for the faces with
`W f ⬝ᵥ U i ≤ 1`, and with equality exactly if the vertex `i` is on the face `f`. No nonzero
functional is nonpositive on all the points. -/
private def PolarPair (M : CombMap V F D) : Prop :=
  ∃ (U : V → Fin 3 → ℝ) (W : F → Fin 3 → ℝ), (∀ i f, W f ⬝ᵥ U i ≤ 1 ∧
    (W f ⬝ᵥ U i = 1 ↔ ∃ d, M.vt d = i ∧ M.fc d = f)) ∧ ∀ l, (∀ i, l ⬝ᵥ U i ≤ 0) → l = 0

variable [Fintype V] [Fintype F] [Fintype D] [DecidableEq V]
  {M : CombMap V F D} {S : OuterTriangle M}

namespace Placement

variable (P : Placement S)

include P in
/-- A map with a placement has a polar pair: lift the vertices and move their centroid to the
origin. -/
private theorem polar (hflow : FlowExact M) (hcard : 4 ≤ Fintype.card V) : PolarPair M := by
  classical
  obtain ⟨A, B, C, z, h1, h2⟩ := P.exists_lift hflow
  have hle : ∀ f, f ≠ S.f0 → ∀ i, A f * P.x i + B f * P.y i + C f ≤ z i :=
    fun f hf i => P.lift_le h1 h2 hf i
  have heq : ∀ f, f ≠ S.f0 → ∀ i, A f * P.x i + B f * P.y i + C f = z i →
      ∃ d, M.vt d = i ∧ M.fc d = f := fun f hf i h => P.lift_eq h1 h2 hf i h
  have hinc : ∀ f i, (∃ d, M.vt d = i ∧ M.fc d = f) → A f * P.x i + B f * P.y i + C f = z i := by
    rintro _ _ ⟨d, rfl, rfl⟩; exact (h1 d).symm
  set a := M.vt S.da with ha
  set b := M.vt S.db with hb
  set c := M.vt S.dc with hc
  have hΔ := P.neg
  rw [← ha, ← hb, ← hc] at hΔ
  have mem0 : ∀ i, (∃ d, M.vt d = i ∧ M.fc d = S.f0) ↔ i = a ∨ i = b ∨ i = c := by
    intro i
    constructor
    · rintro ⟨d, rfl, hd⟩
      rcases S.mem_f0 hd with rfl | rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
    · rintro (rfl | rfl | rfl)
      exacts [⟨_, rfl, rfl⟩, ⟨_, rfl, S.fc_db⟩, ⟨_, rfl, S.fc_dc⟩]
  have bary : ∀ (u v w : ℝ) (k : V), orient P.x P.y a b c * (u * P.x k + v * P.y k + w) =
      orient P.x P.y b c k * (u * P.x a + v * P.y a + w) +
      orient P.x P.y c a k * (u * P.x b + v * P.y b + w) +
      orient P.x P.y a b k * (u * P.x c + v * P.y c + w) := by
    intro u v w k; unfold orient; ring
  have side1 : ∀ k, orient P.x P.y a b k ≤ 0 := fun k => by
    have := P.outer_side (e := M.α S.da) (by rw [M.αα]; rfl) k
    rw [M.αα, S.t_da, orient_swap] at this; linarith
  have side2 : ∀ k, orient P.x P.y b c k ≤ 0 := fun k => by
    have := P.outer_side (e := M.α S.db) (by rw [M.αα]; exact S.fc_db) k
    rw [M.αα, S.t_db, orient_swap] at this; linarith
  have side3 : ∀ k, orient P.x P.y c a k ≤ 0 := fun k => by
    have := P.outer_side (e := M.α S.dc) (by rw [M.αα]; exact S.fc_dc) k
    rw [M.αα, S.t_dc, orient_swap] at this; linarith
  have za := hinc S.f0 a ((mem0 a).2 (Or.inl rfl))
  have zb := hinc S.f0 b ((mem0 b).2 (Or.inr (Or.inl rfl)))
  have zc := hinc S.f0 c ((mem0 c).2 (Or.inr (Or.inr rfl)))
  -- an inner face lies below the plane of the outer triangle
  have low : ∀ f, f ≠ S.f0 → ∀ u v w, u = A f - A S.f0 → v = B f - B S.f0 → w = C f - C S.f0 →
      u * P.x a + v * P.y a + w ≤ 0 ∧ u * P.x b + v * P.y b + w ≤ 0 ∧
      u * P.x c + v * P.y c + w ≤ 0 := by
    rintro f hf u v w rfl rfl rfl
    have ea := hle f hf a; have eb := hle f hf b; have ec := hle f hf c
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have top : ∀ k, z k ≤ A S.f0 * P.x k + B S.f0 * P.y k + C S.f0 := by
    intro k
    obtain ⟨d, rfl, hd⟩ := S.exists_inner k
    obtain ⟨l1, l2, l3⟩ := low _ hd _ _ _ rfl rfl rfl
    have h := bary (A (M.fc d) - A S.f0) (B (M.fc d) - B S.f0) (C (M.fc d) - C S.f0) (M.vt d)
    have h3 := mul_nonneg_of_nonpos_of_nonpos (side2 (M.vt d)) l1
    have h4 := mul_nonneg_of_nonpos_of_nonpos (side3 (M.vt d)) l2
    have h5 := mul_nonneg_of_nonpos_of_nonpos (side1 (M.vt d)) l3
    have h6 := h1 d
    have h7 := nonpos_of_mul_nonneg_right (h ▸ add_nonneg (add_nonneg h3 h4) h5) hΔ
    linarith
  -- two inner faces along an edge are not in the same plane
  have ne_plane : ∀ d, M.fc d ≠ S.f0 → M.fc (M.α d) ≠ S.f0 → ∀ k, k ≠ M.vt d → k ≠ M.vt (M.α d) →
      A (M.fc d) * P.x k + B (M.fc d) * P.y k + C (M.fc d) ≠
      A (M.fc (M.α d)) * P.x k + B (M.fc (M.α d)) * P.y k + C (M.fc (M.α d)) := by
    intro d hd hd' k hk hk' h
    obtain ⟨w, hw, hw'⟩ := h2 d
    have h3 := hw' (P.x k) (P.y k)
    rw [h, sub_self] at h3
    exact mul_ne_zero (hw hd hd').ne' (P.gen _ _ k (S.loop d).symm hk'.symm hk) h3.symm
  have top_eq : ∀ k, z k = A S.f0 * P.x k + B S.f0 * P.y k + C S.f0 → k = a ∨ k = b ∨ k = c := by
    intro k hk
    by_contra! hcon
    have inner : ∀ d, M.vt d = k → M.fc d ≠ S.f0 := fun d hd hd' => by
      have := (mem0 k).1 ⟨d, hd, hd'⟩; tauto
    have flat : ∀ d, M.vt d = k → ∀ i, i = a ∨ i = b ∨ i = c →
        A (M.fc d) * P.x i + B (M.fc d) * P.y i + C (M.fc d) =
        A S.f0 * P.x i + B S.f0 * P.y i + C S.f0 := by
      rintro d rfl i hi
      obtain ⟨l1, l2, l3⟩ := low _ (inner d rfl) _ _ _ rfl rfl rfl
      have h := bary (A (M.fc d) - A S.f0) (B (M.fc d) - B S.f0) (C (M.fc d) - C S.f0) (M.vt d)
      have h0 : (A (M.fc d) - A S.f0) * P.x (M.vt d) + (B (M.fc d) - B S.f0) * P.y (M.vt d) +
        (C (M.fc d) - C S.f0) = 0 := by have := h1 d; linarith
      rw [h0, mul_zero] at h
      have n1 := P.gen b c (M.vt d) S.bc hcon.2.2.symm hcon.2.1
      have n2 := P.gen c a (M.vt d) S.ca hcon.1.symm hcon.2.2
      have n3 := P.gen a b (M.vt d) S.ab hcon.2.1.symm hcon.1
      have p1 := lt_of_le_of_ne (side2 (M.vt d)) n1
      have p2 := lt_of_le_of_ne (side3 (M.vt d)) n2
      have p3 := lt_of_le_of_ne (side1 (M.vt d)) n3
      have h3 := mul_nonneg_of_nonpos_of_nonpos p1.le l1
      have h4 := mul_nonneg_of_nonpos_of_nonpos p2.le l2
      have h5 := mul_nonneg_of_nonpos_of_nonpos p3.le l3
      rcases hi with rfl | rfl | rfl
      · have := (mul_eq_zero.1 (le_antisymm (by linarith) h3)).resolve_left p1.ne
        linarith
      · have := (mul_eq_zero.1 (le_antisymm (by linarith) h4)).resolve_left p2.ne
        linarith
      · have := (mul_eq_zero.1 (le_antisymm (by linarith) h5)).resolve_left p3.ne
        linarith
    obtain ⟨d, hd⟩ := M.vt_surj k
    have hd1 : M.vt (M.φ (M.α d)) = k := by rw [M.vt_φ, M.αα, hd]
    obtain ⟨i, hi, hi1, hi2⟩ : ∃ i, (i = a ∨ i = b ∨ i = c) ∧ i ≠ M.vt d ∧ i ≠ M.vt (M.α d) := by
      by_cases h : a = M.vt (M.α d)
      · exact ⟨b, Or.inr (Or.inl rfl), by rw [hd]; exact hcon.2.1.symm, fun h' =>
          S.ab (h.trans h'.symm)⟩
      · exact ⟨a, Or.inl rfl, by rw [hd]; exact hcon.1.symm, h⟩
    have e1 := flat d hd i hi
    have e2 := flat _ hd1 i hi
    rw [M.fc_φ] at e2
    have i2 := inner _ hd1
    rw [M.fc_φ] at i2
    exact ne_plane d (inner d hd) i2 i hi1 hi2 (e1.trans e2.symm)
  -- a vertex off the outer triangle
  obtain ⟨k0, hk0⟩ : ∃ k0, k0 ≠ a ∧ k0 ≠ b ∧ k0 ≠ c := by
    by_contra! h
    have : (univ : Finset V) ⊆ {a, b, c} := fun i _ => by
      simp only [mem_insert, mem_singleton]
      by_cases h1 : i = a
      · exact Or.inl h1
      · by_cases h2 : i = b
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (h i h1 h2))
    have := (card_le_card this).trans card_le_three
    rw [card_univ] at this; omega
  have inner0 : ∀ d, M.vt d = k0 → M.fc d ≠ S.f0 := fun d hd hd' => by
    have := (mem0 k0).1 ⟨d, hd, hd'⟩; tauto
  -- every inner face misses a vertex
  have miss : ∀ f, f ≠ S.f0 → ∃ i, A f * P.x i + B f * P.y i + C f < z i := by
    intro f hf
    by_cases h : A f * P.x k0 + B f * P.y k0 + C f = z k0
    · obtain ⟨d, hd, rfl⟩ := heq f hf k0 h
      have h3 : M.vt (M.φ (M.α d)) = k0 := by rw [M.vt_φ, M.αα, hd]
      have h4 := inner0 _ h3
      rw [M.fc_φ] at h4
      set l := M.vt (M.α (M.φ (M.α d))) with hl
      have l1 : l ≠ M.vt d := by rw [hd, ← h3]; exact S.loop _
      have l2 : l ≠ M.vt (M.α d) := by
        intro h5
        have h6 : M.φ (M.α d) = d := S.simple _ _ (h3.trans hd.symm) h5
        have h7 : M.σ d = d := by
          have := M.σφ (M.α d)
          rwa [h6, M.αα] at this
        exact S.σ_ne d h7
      refine ⟨l, lt_of_le_of_ne (hle _ hf l) fun h5 => ne_plane d hf h4 l l1 l2 ?_⟩
      rw [h5]
      exact (hinc _ l ⟨M.φ (M.φ (M.α d)), M.vt_φ _, by rw [M.fc_φ, M.fc_φ]⟩).symm
    · exact ⟨k0, lt_of_le_of_ne (hle f hf k0) h⟩
  -- normalize at the centroid
  let s : F → ℝ := fun f => if f = S.f0 then -1 else 1
  let L : F → V → ℝ := fun f i => s f * (A f * P.x i + B f * P.y i + C f - z i)
  have hL : ∀ f i, L f i ≤ 0 := by
    intro f i
    simp only [L, s]
    split_ifs with h
    · subst h; have := top i; linarith
    · have := hle f h i; linarith
  have hL0 : ∀ f i, L f i = 0 ↔ ∃ d, M.vt d = i ∧ M.fc d = f := by
    intro f i
    constructor
    · intro h
      simp only [L, s] at h
      split_ifs at h with h'
      · subst h'; exact (mem0 i).2 (top_eq i (by linarith))
      · exact heq f h' i (by linarith)
    · intro h; simp only [L, hinc f i h]; ring
  have hL1 : ∀ f, ∑ i, L f i < 0 := by
    intro f
    refine sum_neg' (fun i _ => hL f i) ?_
    by_cases h : f = S.f0
    · refine ⟨k0, mem_univ _, lt_of_le_of_ne (hL f k0) fun h' => ?_⟩
      have := (mem0 k0).1 (by rw [← h]; exact (hL0 f k0).1 h'); tauto
    · obtain ⟨i, hi⟩ := miss f h
      refine ⟨i, mem_univ _, ?_⟩
      simp only [L, s, h, ite_false]; linarith
  set N : ℝ := (Fintype.card V : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast (by omega : 0 < Fintype.card V)
  set ox := (∑ i, P.x i) / N with hox
  set oy := (∑ i, P.y i) / N with hoy
  set oz := (∑ i, z i) / N with hoz
  have hLo : ∀ f, s f * (A f * ox + B f * oy + C f - oz) = (∑ i, L f i) / N := by
    intro f
    have : ∑ i, L f i = s f * (A f * ∑ i, P.x i + B f * ∑ i, P.y i + C f * N - ∑ i, z i) := by
      simp only [L, ← mul_sum, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
        nsmul_eq_mul]
      rw [← hN]; ring
    rw [this, hox, hoy, hoz]; field_simp
  let r : F → ℝ := fun f => -((∑ i, L f i) / N)
  have hr : ∀ f, 0 < r f := fun f => neg_pos.2 (div_neg_of_neg_of_pos (hL1 f) hNpos)
  refine ⟨fun i => ![P.x i - ox, P.y i - oy, z i - oz],
    fun f => ![s f * A f / r f, s f * B f / r f, - s f / r f], fun i f => ?_, fun l hl => ?_⟩
  swap
  · -- a functional that is nonpositive on points with centroid zero vanishes on them
    have hsum : ∑ i, l ⬝ᵥ ![P.x i - ox, P.y i - oy, z i - oz] = 0 := by
      simp only [Matrix.vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
      rw [← hN, hox, hoy, hoz]; field_simp; ring
    have hzero : ∀ i, l 0 * (P.x i - ox) + l 1 * (P.y i - oy) + l 2 * (z i - oz) = 0 := by
      intro i
      have := (sum_eq_zero_iff_of_nonpos (fun i _ => hl i)).1 hsum i (mem_univ i)
      simpa only [Matrix.vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] using this
    have ea := hzero a
    have eb := hzero b
    have ec := hzero c
    have e0 := hzero k0
    -- eliminate with barycentric coordinates
    have b1 := bary (l 0) (l 1) (- l 0 * ox - l 1 * oy - l 2 * oz) k0
    have hk := top k0
    have hl2 : l 2 = 0 := by
      have b2 := bary (A S.f0) (B S.f0) (C S.f0) k0
      rw [za, zb, zc] at b2
      have b3 := bary 0 0 1 k0
      have h3 : orient P.x P.y a b c * (l 2 * (A S.f0 * P.x k0 + B S.f0 * P.y k0 + C S.f0 - z k0)) =
          0 := by
        linear_combination (l 2) * b2 + b1 - orient P.x P.y a b c * e0 +
          orient P.x P.y b c k0 * ea + orient P.x P.y c a k0 * eb + orient P.x P.y a b k0 * ec
      have h4 := (mul_eq_zero.1 h3).resolve_left hΔ.ne
      refine (mul_eq_zero.1 h4).resolve_right fun h5 => ?_
      have := top_eq k0 (by linarith)
      tauto
    rw [hl2] at ea eb ec
    unfold orient at hΔ
    have hl0 : l 0 = 0 := by
      have : ((P.x b - P.x a) * (P.y c - P.y a) - (P.y b - P.y a) * (P.x c - P.x a)) * l 0 = 0 := by
        linear_combination (P.y c - P.y a) * (eb - ea) - (P.y b - P.y a) * (ec - ea)
      exact (mul_eq_zero.1 this).resolve_left hΔ.ne
    have hl1 : l 1 = 0 := by
      have : ((P.x b - P.x a) * (P.y c - P.y a) - (P.y b - P.y a) * (P.x c - P.x a)) * l 1 = 0 := by
        linear_combination (P.x b - P.x a) * (ec - ea) - (P.x c - P.x a) * (eb - ea)
      exact (mul_eq_zero.1 this).resolve_left hΔ.ne
    ext i; fin_cases i
    exacts [hl0, hl1, hl2]
  have hval : ![s f * A f / r f, s f * B f / r f, - s f / r f] ⬝ᵥ
      ![P.x i - ox, P.y i - oy, z i - oz] = 1 + L f i / r f := by
    have h3 : r f = - (s f * (A f * ox + B f * oy + C f - oz)) := by rw [hLo f]
    have h4 := (hr f).ne'
    simp only [Matrix.vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp
    simp only [L]
    rw [h3]; ring
  rw [hval]
  constructor
  · have := div_nonpos_of_nonpos_of_nonneg (hL f i) (hr f).le
    linarith
  · rw [← hL0 f i, add_eq_left, div_eq_zero_iff, or_iff_left (hr f).ne']

end Placement

end

/-! ### Three disjoint connected classes -/

section

open Finset

variable {V : Type*} [Fintype V]

/-- The graph `H` with a source next to `I` and a sink next to `N`. -/
private def aug (H : SimpleGraph V) (I N : Finset V) : SimpleGraph (V ⊕ Bool) where
  Adj x y := match x, y with
    | .inl u, .inl v => H.Adj u v
    | .inl u, .inr false => u ∈ I
    | .inr false, .inl u => u ∈ I
    | .inl u, .inr true => u ∈ N
    | .inr true, .inl u => u ∈ N
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (u | _ | _) (v | _ | _) h <;>
      first | exact h | exact SimpleGraph.Adj.symm (G := H) h⟩
  loopless := ⟨by rintro (u | _ | _) h <;> first | exact h | exact H.irrefl h⟩

omit [Fintype V] in
/-- On a path to the sink, some vertex is in `N`, and every property that passes along the edges of
the path reaches it. -/
private theorem aug_walk_end {H : SimpleGraph V} {I N : Finset V} {x : V ⊕ Bool}
    (p : (aug H I N).Walk x (.inr true)) (hp : p.support.Nodup) (hs : .inr false ∉ p.support)
    {u : V} (hx : x = .inl u) :
    ∃ v ∈ N, .inl v ∈ p.support ∧ ∀ P : V → Prop, (∀ m m', H.Adj m m' → .inl m ∈ p.support →
      .inl m' ∈ p.support → P m → P m') → ∀ m, .inl m ∈ p.support → P m → P v := by
  induction hn : p.length generalizing x u with
  | zero =>
    have := SimpleGraph.Walk.eq_of_length_eq_zero hn
    rw [hx] at this; cases this
  | succ n ih =>
    cases p with
    | nil => cases hx
    | @cons _ y _ h q =>
      subst hx
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hp
      rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hs
      match y, h, q with
      | .inl v, h, q =>
        obtain ⟨w, hw, hw1, hw2⟩ := ih q hp.2 hs.2 rfl (by simpa using hn)
        refine ⟨w, hw, by simp [hw1], fun P hP m hm hPm => ?_⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hm
        have hP' : ∀ m m', H.Adj m m' → .inl m ∈ q.support → .inl m' ∈ q.support → P m → P m' :=
          fun m m' h1 h2 h3 => hP m m' h1 (by simp [h2]) (by simp [h3])
        rcases hm with hm | hm
        · have : m = u := Sum.inl_injective hm
          subst this
          exact hw2 P hP' v q.start_mem_support (hP m v h (by simp) (by simp) hPm)
        · exact hw2 P hP' m hm hPm
      | .inr false, h, q => exact absurd q.start_mem_support hs.2
      | .inr true, h, q =>
        refine ⟨u, h, by simp, fun P _ m hm hPm => ?_⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hm
        rcases hm with hm | hm
        · have : m = u := Sum.inl_injective hm
          exact this ▸ hPm
        · have hq : q.support = [.inr true] := by
            cases q with
            | nil => rfl
            | cons h' q' =>
              have := hp.2
              rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at this
              exact absurd q'.end_mem_support this.1
          rw [hq] at hm; simp at hm

/-- In a 3-connected graph, two sets of at least three vertices are joined by three disjoint
connected sets. -/
private theorem three_sets {H : SimpleGraph V} (hH : H.IsVertexConnected 3) {I N : Finset V}
    (hI : 3 ≤ I.card) (hN : 3 ≤ N.card) :
    ∃ S : Fin 3 → Set V, (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧ ∀ i, (∃ u ∈ I, u ∈ S i) ∧
      ∃ v ∈ N, v ∈ S i ∧ ∀ P : V → Prop, (∀ m m', H.Adj m m' → m ∈ S i → m' ∈ S i → P m → P m') →
        ∀ m ∈ S i, P m → P v := by
  classical
  obtain ⟨n, ⟨C, hC, hsC, htC, hcut, -⟩, ⟨p, hp1, hp2, -⟩⟩ :=
    MetaMathlibExt.menger_vertex (aug H I N) (.inr false) (.inr true) (by simp) (fun h => h)
  have hn : 3 ≤ n := by
    by_contra! hlt
    set C' : Finset V := univ.filter (fun v => .inl v ∈ C)
    have hC' : C'.card < 3 := by
      refine lt_of_le_of_lt ?_ (hC.trans_lt hlt)
      refine card_le_card_of_injOn (fun v => (.inl v : V ⊕ Bool)) ?_
        (fun _ _ _ _ h => Sum.inl_injective h)
      intro v hv; exact (mem_filter.1 hv).2
    obtain ⟨u, hu, huC⟩ := exists_mem_notMem_of_card_lt_card (hC'.trans_le hI)
    obtain ⟨v, hv, hvC⟩ := exists_mem_notMem_of_card_lt_card (hC'.trans_le hN)
    have hconn := (hH.2 C' hC').preconnected ⟨u, by simpa using huC⟩ ⟨v, by simpa using hvC⟩
    obtain ⟨w⟩ := hconn
    let φ : H.induce ((C' : Set V)ᶜ) →g aug H I N := ⟨fun x => .inl x.1, fun h => h⟩
    have hw : ∀ x ∈ (w.map φ).support, x ∉ C := by
      intro x hx
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hx
      obtain ⟨y, -, rfl⟩ := hx
      have := y.2
      intro h
      exact this (by simp only [mem_coe, C', mem_filter, mem_univ, true_and]; exact h)
    have hadj1 : (aug H I N).Adj (.inr false) (φ ⟨u, by simpa using huC⟩) := hu
    have hadj2 : (aug H I N).Adj (φ ⟨v, by simpa using hvC⟩) (.inr true) := hv
    obtain ⟨x, hx, hxC⟩ := hcut (.cons hadj1 ((w.map φ).append (.cons hadj2 .nil)))
    rw [SimpleGraph.Walk.support_cons, List.mem_cons, SimpleGraph.Walk.mem_support_append_iff] at hx
    rcases hx with rfl | hx | hx
    · exact hsC hxC
    · exact hw x hx hxC
    · rw [SimpleGraph.Walk.support_cons, List.mem_cons, SimpleGraph.Walk.support_nil,
        List.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hw _ (SimpleGraph.Walk.end_mem_support _) hxC
      · exact htC hxC
  refine ⟨fun i => {v | .inl v ∈ (p (Fin.castLE hn i)).support}, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro v hv hv'
    have := hp2 _ _ (fun h => hij (Fin.castLE_injective hn h)) _ hv hv'
    simp at this
  · have key : ∀ w : (aug H I N).Walk (.inr false) (.inr true), w.support.Nodup →
        (∃ u ∈ I, .inl u ∈ w.support) ∧ ∃ v ∈ N, .inl v ∈ w.support ∧ ∀ P : V → Prop,
          (∀ m m', H.Adj m m' → .inl m ∈ w.support → .inl m' ∈ w.support → P m → P m') →
          ∀ m, .inl m ∈ w.support → P m → P v := by
      intro w hnd
      cases w with
      | @cons _ y _ h q =>
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        match y, h, q with
        | .inl u, h, q =>
          obtain ⟨v, hv, hv1, hv2⟩ := aug_walk_end q hnd.2 hnd.1 rfl
          refine ⟨⟨u, h, by simp⟩, v, hv, by simp [hv1], fun P hP m hm hPm => ?_⟩
          refine hv2 P (fun m m' h1 h2 h3 => hP m m' h1 (by simp [h2]) (by simp [h3])) m ?_ hPm
          simpa using hm
    exact fun i => key _ (hp1 _)

/-- Let `a, b, c` and `i, j, k` be triples of distinct vertices of a 3-connected graph. The vertices
can be divided into connected classes represented by `a`, `b` and `c` such that `i`, `j` and `k` are
in different classes. -/
private theorem exists_classes {H : SimpleGraph V} (hH : H.IsVertexConnected 3) {a b c i j k : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    ∃ cl : V → V, (∀ m, cl m = a ∨ cl m = b ∨ cl m = c) ∧ cl a = a ∧ cl b = b ∧ cl c = c ∧
      cl i ≠ cl j ∧ cl j ≠ cl k ∧ cl k ≠ cl i ∧
      ∀ P : V → Prop, (∀ m m', H.Adj m m' → cl m = cl m' → P m → P m') → ∀ m, P m → P (cl m) := by
  classical
  have hI : ({i, j, k} : Finset V).card = 3 := card_eq_three.2 ⟨i, j, k, hij, hki.symm, hjk, rfl⟩
  have hN : ({a, b, c} : Finset V).card = 3 := card_eq_three.2 ⟨a, b, c, hab, hca.symm, hbc, rfl⟩
  obtain ⟨S, hS, hS'⟩ := three_sets hH hI.ge hN.ge
  choose u hu hu' using fun i => (hS' i).1
  choose v hv hv' hP using fun i => (hS' i).2
  have huniq : ∀ {m n n'}, m ∈ S n → m ∈ S n' → n = n' := by
    intro m n n' h1 h2
    by_contra h
    exact Set.disjoint_left.1 (hS n n' h) h1 h2
  have uinj : Function.Injective u := fun n n' h => huniq (hu' n) (h ▸ hu' n')
  have vinj : Function.Injective v := fun n n' h => huniq (hv' n) (h ▸ hv' n')
  have uim : univ.image u = {i, j, k} := eq_of_subset_of_card_le
    (fun x hx => by obtain ⟨n, -, rfl⟩ := mem_image.1 hx; exact hu n)
    (by rw [card_image_of_injective _ uinj, hI]; simp)
  have vim : univ.image v = {a, b, c} := eq_of_subset_of_card_le
    (fun x hx => by obtain ⟨n, -, rfl⟩ := mem_image.1 hx; exact hv n)
    (by rw [card_image_of_injective _ vinj, hN]; simp)
  have usurj : ∀ x, x ∈ ({i, j, k} : Finset V) → ∃ n, u n = x := fun x hx => by
    rw [← uim] at hx; obtain ⟨n, -, h⟩ := mem_image.1 hx; exact ⟨n, h⟩
  have vsurj : ∀ x, x ∈ ({a, b, c} : Finset V) → ∃ n, v n = x := fun x hx => by
    rw [← vim] at hx; obtain ⟨n, -, h⟩ := mem_image.1 hx; exact ⟨n, h⟩
  let cl0 : V → V := fun m => if h : ∃ n, m ∈ S n then v h.choose else a
  have hcl0 : ∀ {m n}, m ∈ S n → cl0 m = v n := by
    intro m n hm
    have h : ∃ n, m ∈ S n := ⟨n, hm⟩
    simp only [cl0, dite_eq_left h]
    rw [huniq h.choose_spec hm]
  -- a largest set of vertices with classes
  let Valid : Finset V → Prop := fun T => ∃ cl : V → V, (∀ n, ∀ m ∈ S n, m ∈ T ∧ cl m = v n) ∧
    (∀ m ∈ T, ∃ n, cl m = v n) ∧
    ∀ P : V → Prop, (∀ m m', H.Adj m m' → m ∈ T → m' ∈ T → cl m = cl m' → P m → P m') →
      ∀ m ∈ T, P m → P (cl m)
  have hG0 : Valid (univ.filter fun m => ∃ n, m ∈ S n) := by
    refine ⟨cl0, fun n m hm => ⟨mem_filter.2 ⟨mem_univ _, n, hm⟩, hcl0 hm⟩, fun m hm => ?_,
      fun P hPc m hm hPm => ?_⟩
    · obtain ⟨n, hn⟩ := (mem_filter.1 hm).2; exact ⟨n, hcl0 hn⟩
    · obtain ⟨n, hn⟩ := (mem_filter.1 hm).2
      rw [hcl0 hn]
      refine hP n P (fun m m' h1 h2 h3 => hPc m m' h1 ?_ ?_ (by rw [hcl0 h2, hcl0 h3])) m hn hPm
      · simp only [mem_filter, mem_univ, true_and]; exact ⟨n, h2⟩
      · simp only [mem_filter, mem_univ, true_and]; exact ⟨n, h3⟩
  obtain ⟨T, hT, hTmax⟩ := exists_max_image (univ.filter Valid) card ⟨_, by simpa using hG0⟩
  simp only [mem_filter, mem_univ, true_and] at hT hTmax
  obtain ⟨cl, h1, h2, h3⟩ := hT
  have hTu : T = univ := by
    by_contra hne
    obtain ⟨y, hy⟩ : ∃ y, y ∉ T := by
      by_contra! h; exact hne (eq_univ_iff_forall.2 h)
    have hx : v 0 ∈ T := (h1 0 _ (hv' 0)).1
    obtain ⟨p⟩ := (hH.connected (by norm_num)).preconnected (v 0) y
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (T : Set V) hx hy
    have hd1 : d.fst ∈ T := hd1
    have hd2 : d.snd ∉ T := hd2
    have hgood : Valid (insert d.snd T) := by
      have hup : ∀ m ∈ T, Function.update cl d.snd (cl d.fst) m = cl m := fun m hm =>
        Function.update_of_ne (by rintro rfl; exact hd2 hm) _ _
      refine ⟨Function.update cl d.snd (cl d.fst), fun n m hm => ?_, fun m hm => ?_,
        fun P hPc m hm hPm => ?_⟩
      · have := h1 n m hm
        exact ⟨mem_insert_of_mem this.1, by rw [hup m this.1, this.2]⟩
      · rcases mem_insert.1 hm with rfl | hm
        · rw [Function.update_self]; exact h2 _ hd1
        · rw [hup m hm]; exact h2 _ hm
      · have hPc' : ∀ m m', H.Adj m m' → m ∈ T → m' ∈ T → cl m = cl m' → P m → P m' :=
          fun m m' a1 a2 a3 a4 => hPc m m' a1 (mem_insert_of_mem a2) (mem_insert_of_mem a3)
            (by rw [hup m a2, hup m' a3, a4])
        rcases mem_insert.1 hm with rfl | hm
        · rw [Function.update_self]
          refine h3 P hPc' _ hd1
            (hPc _ _ d.adj.symm (mem_insert_self _ _) (mem_insert_of_mem hd1) ?_ hPm)
          rw [Function.update_self, hup _ hd1]
        · rw [hup m hm]; exact h3 P hPc' m hm hPm
    have := hTmax _ hgood
    rw [card_insert_of_notMem hd2] at this
    omega
  subst hTu
  have hfix : ∀ x, x ∈ ({a, b, c} : Finset V) → cl x = x := by
    intro x hx
    obtain ⟨n, rfl⟩ := vsurj x hx
    exact (h1 n _ (hv' n)).2
  have hdist : ∀ x y, x ∈ ({i, j, k} : Finset V) → y ∈ ({i, j, k} : Finset V) → x ≠ y →
      cl x ≠ cl y := by
    intro x y hx hy hxy h
    obtain ⟨n, rfl⟩ := usurj x hx
    obtain ⟨n', rfl⟩ := usurj y hy
    rw [(h1 n _ (hu' n)).2, (h1 n' _ (hu' n')).2] at h
    exact hxy (by rw [vinj h])
  refine ⟨cl, fun m => ?_, hfix a (by simp), hfix b (by simp), hfix c (by simp),
    hdist _ _ (by simp) (by simp) hij, hdist _ _ (by simp) (by simp) hjk,
    hdist _ _ (by simp) (by simp) hki,
    fun P hPc m hPm => h3 P (fun m m' a1 _ _ => hPc m m' a1) m (mem_univ m) hPm⟩
  obtain ⟨n, hn⟩ := h2 m (mem_univ m)
  have := hv n
  rw [hn]; simpa using this

end

/-! ### Generic weights -/

section

open Finset Matrix

variable {V F D : Type*} [Fintype V] [Fintype F] [Fintype D] [DecidableEq V]
  {M : CombMap V F D} (S : OuterTriangle M)

namespace OuterTriangle

/-- The vertex `i` is off the outer triangle. -/
private abbrev Inner (i : V) : Prop := i ≠ M.vt S.da ∧ i ≠ M.vt S.db ∧ i ≠ M.vt S.dc

/-- The vertices off the outer triangle. -/
private abbrev InnerVertex : Type _ := {i : V // S.Inner i}

section ring

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- The Laplacian matrix for the weights `w d + w (α d)`, reduced to the vertices off the outer
triangle. -/
private def laplacian (w : D → R) : Matrix S.InnerVertex S.InnerVertex R := fun i j =>
  (if i = j then ∑ d with M.vt d = i, (w d + w (M.α d)) else 0) -
    ∑ d with M.vt d = i ∧ M.vt (M.α d) = j, (w d + w (M.α d))

/-- The contribution of the values `x0` on the outer triangle to the balance equations. -/
private def boundaryTerm (w : D → R) (x0 : V → R) : S.InnerVertex → R := fun i =>
  ∑ d with M.vt d = i ∧ ¬ S.Inner (M.vt (M.α d)), (w d + w (M.α d)) * x0 (M.vt (M.α d))

/-- The harmonic extension of the values `x0` on the outer triangle, multiplied by the determinant
of the reduced Laplacian. -/
private def numerator (w : D → R) (x0 : V → R) (i : V) : R :=
  if h : S.Inner i then ((S.laplacian w).adjugate *ᵥ S.boundaryTerm w x0) ⟨i, h⟩
    else (S.laplacian w).det * x0 i

/-- The numerators are compatible with ring homomorphisms. -/
private theorem map_numerator (f : R →+* R') (w : D → R) (x0 : V → R) (i : V) :
    f (S.numerator w x0 i) = S.numerator (fun d => f (w d)) (fun i => f (x0 i)) i := by
  have h1 : (S.laplacian w).map f = S.laplacian (fun d => f (w d)) := by
    ext i j
    simp only [laplacian, map_apply, map_sub, map_sum, map_add]
    split_ifs <;> simp
  have h2 : ⇑f ∘ S.boundaryTerm w x0 = S.boundaryTerm (fun d => f (w d)) (fun i => f (x0 i)) := by
    ext i; simp [boundaryTerm]
  have h3 : (S.laplacian w).adjugate.map f = (S.laplacian (fun d => f (w d))).adjugate := by
    rw [← h1]; exact f.map_adjugate _
  unfold numerator
  split_ifs with h
  · rw [RingHom.map_mulVec, h2, h3]
  · rw [map_mul, f.map_det, ← h1]; rfl

private theorem laplacian_mulVec (w : D → R) (y : S.InnerVertex → R) (z : V → R)
    (hz : ∀ j : S.InnerVertex, z j = y j) (i : S.InnerVertex) :
    (S.laplacian w *ᵥ y) i = (∑ d with M.vt d = i, (w d + w (M.α d))) * z i -
      ∑ d with M.vt d = i ∧ S.Inner (M.vt (M.α d)), (w d + w (M.α d)) * z (M.vt (M.α d)) := by
  classical
  simp only [mulVec, dotProduct, laplacian, sub_mul, sum_sub_distrib, ite_mul, zero_mul]
  rw [sum_ite_eq, ite_eq_left (mem_univ _), hz i]
  congr 1
  simp only [sum_mul]
  rw [sum_sigma']
  refine sum_bij' (fun x _ => x.2) (fun d hd => ⟨⟨M.vt (M.α d), (mem_filter.1 hd).2.2⟩, d⟩)
    ?_ ?_ ?_ (fun _ _ => rfl) ?_
  · rintro ⟨j, d⟩ h
    simp only [mem_sigma, mem_univ, true_and, mem_filter] at h ⊢
    exact ⟨h.1, h.2 ▸ j.2⟩
  · intro d hd
    simp only [mem_sigma, mem_univ, true_and, mem_filter] at hd ⊢
    exact ⟨hd.1, trivial⟩
  · rintro ⟨j, d⟩ h
    simp only [mem_sigma, mem_univ, true_and, mem_filter] at h
    have : (⟨M.vt (M.α d), h.2 ▸ j.2⟩ : S.InnerVertex) = j := Subtype.ext h.2
    simp only [this]
  · rintro ⟨j, d⟩ h
    simp only [mem_sigma, mem_univ, true_and, mem_filter] at h
    simp only
    rw [← hz j, h.2]

/-- The numerators satisfy the balance equations. -/
private theorem numerator_balance (w : D → R) (x0 : V → R) (i : V) (hi : S.Inner i) :
    ∑ d with M.vt d = i,
      (w d + w (M.α d)) * (S.numerator w x0 (M.vt (M.α d)) - S.numerator w x0 i) = 0 := by
  classical
  have h1 : (S.laplacian w *ᵥ ((S.laplacian w).adjugate *ᵥ S.boundaryTerm w x0)) ⟨i, hi⟩ =
      (S.laplacian w).det * S.boundaryTerm w x0 ⟨i, hi⟩ := by
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]; rfl
  have e2 : (S.laplacian w).det * S.boundaryTerm w x0 ⟨i, hi⟩ =
      ∑ d with M.vt d = i ∧ ¬ S.Inner (M.vt (M.α d)),
        (w d + w (M.α d)) * S.numerator w x0 (M.vt (M.α d)) := by
    simp only [boundaryTerm, mul_sum]
    refine sum_congr rfl fun d hd => ?_
    simp only [numerator, dite_eq_right (mem_filter.1 hd).2.2]; ring
  rw [S.laplacian_mulVec w _ (S.numerator w x0)
    (fun j => by simp only [numerator, dite_eq_left j.2]), e2] at h1
  simp only [mul_sub, sum_sub_distrib]
  rw [← sum_mul, sub_eq_zero,
    ← sum_filter_add_sum_filter_not ({d | M.vt d = i}) (fun d => S.Inner (M.vt (M.α d))),
    filter_filter, filter_filter, ← h1]
  ring

end ring

variable {S}

/-- The maximum principle for functions in balance off the outer triangle. -/
private theorem max_principle {ω : D → ℝ} (hω : ∀ d, 0 ≤ ω d) {h : V → ℝ}
    (hb : ∀ i, S.Inner i → ∑ d with M.vt d = i, ω d * (h (M.vt (M.α d)) - h i) = 0)
    (reach : ∀ P : V → Prop, (∀ d, S.Inner (M.vt d) → 0 < ω d → P (M.vt d) → P (M.vt (M.α d))) →
      ∀ i, P i → P (M.vt S.da) ∨ P (M.vt S.db) ∨ P (M.vt S.dc))
    {r : ℝ} (ha : h (M.vt S.da) ≤ r) (hb' : h (M.vt S.db) ≤ r) (hc : h (M.vt S.dc) ≤ r) (k : V) :
    h k ≤ r := by
  obtain ⟨m, -, hm⟩ := exists_max_image univ h ⟨k, mem_univ k⟩
  have := reach (fun i => h i = h m) ?_ m rfl
  · have hk := hm k (mem_univ k)
    rcases this with h1 | h1 | h1 <;> linarith
  · intro d hd hd' hdm
    have h1 := hb _ hd
    have h2 : ∀ e ∈ ({e | M.vt e = M.vt d} : Finset D),
        ω e * (h (M.vt (M.α e)) - h (M.vt d)) ≤ 0 := fun e _ =>
      mul_nonpos_of_nonneg_of_nonpos (hω e) (sub_nonpos.2 (by rw [hdm]; exact hm _ (mem_univ _)))
    have h3 := (sum_eq_zero_iff_of_nonpos h2).1 h1 d (by simp)
    have := (mul_eq_zero.1 h3).resolve_left hd'.ne'
    change h (M.vt (M.α d)) = h m
    have hdm : h (M.vt d) = h m := hdm
    linarith

/-- A function in balance off the outer triangle that vanishes on it is zero. -/
private theorem harmonic_unique {ω : D → ℝ} (hω : ∀ d, 0 ≤ ω d) {h : V → ℝ}
    (hb : ∀ i, S.Inner i → ∑ d with M.vt d = i, ω d * (h (M.vt (M.α d)) - h i) = 0)
    (reach : ∀ P : V → Prop, (∀ d, S.Inner (M.vt d) → 0 < ω d → P (M.vt d) → P (M.vt (M.α d))) →
      ∀ i, P i → P (M.vt S.da) ∨ P (M.vt S.db) ∨ P (M.vt S.dc))
    (ha : h (M.vt S.da) = 0) (hb' : h (M.vt S.db) = 0) (hc : h (M.vt S.dc) = 0) (k : V) :
    h k = 0 := by
  refine le_antisymm (max_principle hω hb reach ha.le hb'.le hc.le k) ?_
  have := max_principle (h := fun i => - h i) (r := 0) hω (fun i hi => ?_) reach (by simp [ha])
    (by simp [hb']) (by simp [hc]) k
  · linarith
  · rw [← neg_eq_zero, ← hb i hi, ← sum_neg_distrib]
    exact sum_congr rfl fun d _ => by ring

/-- The reduced Laplacian is invertible if edges of positive weight join every vertex to the outer
triangle. -/
private theorem det_ne {w : D → ℝ} (hω : ∀ d, 0 ≤ w d + w (M.α d))
    (reach : ∀ P : V → Prop, (∀ d, S.Inner (M.vt d) → 0 < w d + w (M.α d) → P (M.vt d) →
      P (M.vt (M.α d))) → ∀ i, P i → P (M.vt S.da) ∨ P (M.vt S.db) ∨ P (M.vt S.dc)) :
    (S.laplacian w).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨v, hv, hv'⟩ := exists_mulVec_eq_zero_iff.2 hdet
  let h : V → ℝ := fun i => if hi : S.Inner i then v ⟨i, hi⟩ else 0
  have hh : ∀ j : S.InnerVertex, h j = v j := fun j => by simp [h, j.2]
  refine hv (funext fun j => ?_)
  rw [← hh j]
  refine harmonic_unique (S := S) (h := h) hω (fun i hi => ?_) reach (by simp [h, Inner])
    (by simp [h, Inner]) (by simp [h, Inner]) j
  have h1 := congrFun hv' ⟨i, hi⟩
  have hz : ∑ d with M.vt d = i ∧ ¬ S.Inner (M.vt (M.α d)), (w d + w (M.α d)) * h (M.vt (M.α d)) =
      0 :=
    sum_eq_zero fun d hd => by simp only [h, dite_eq_right (mem_filter.1 hd).2.2, mul_zero]
  rw [S.laplacian_mulVec w v h hh, Pi.zero_apply] at h1
  simp only [mul_sub, sum_sub_distrib]
  rw [← sum_mul,
    ← sum_filter_add_sum_filter_not ({d | M.vt d = i}) (fun d => S.Inner (M.vt (M.α d))),
    filter_filter, filter_filter, hz]
  linarith

/-- The indicator function of the vertex `e`. -/
private def ind (R : Type*) [CommRing R] (e : V) : V → R := fun i => if i = e then 1 else 0

omit [DecidableEq V] in
private theorem not_in {i : V} (hi : ¬ S.Inner i) :
    i = M.vt S.da ∨ i = M.vt S.db ∨ i = M.vt S.dc := by
  by_contra! h; exact hi h

/-- The harmonic extension of the indicator function of the outer vertex `e`. -/
private noncomputable def harmonic (S : OuterTriangle M) (w : D → ℝ) (e i : V) : ℝ :=
  S.numerator w (ind ℝ e) i / (S.laplacian w).det

private theorem harmonic_balance (w : D → ℝ) (e i : V) (hi : S.Inner i) : ∑ d with M.vt d = i,
    (w d + w (M.α d)) * (S.harmonic w e (M.vt (M.α d)) - S.harmonic w e i) = 0 := by
  have h := S.numerator_balance w (ind ℝ e) i hi
  have : ∑ d with M.vt d = i,
      (w d + w (M.α d)) * (S.harmonic w e (M.vt (M.α d)) - S.harmonic w e i) =
      (∑ d with M.vt d = i, (w d + w (M.α d)) * (S.numerator w (ind ℝ e) (M.vt (M.α d)) -
        S.numerator w (ind ℝ e) i)) / (S.laplacian w).det := by
    rw [sum_div]
    exact sum_congr rfl fun d _ => by unfold harmonic; ring
  rw [this, h, zero_div]

private theorem harmonic_boundary {w : D → ℝ} (hd : (S.laplacian w).det ≠ 0) (e : V) {i : V}
    (hi : ¬ S.Inner i) :
    S.harmonic w e i = if i = e then 1 else 0 := by
  unfold harmonic numerator ind
  rw [dite_eq_right hi, mul_div_cancel_left₀ _ hd]

/-- A polynomial in the weights that detects whether the vertices of the triple `t` are collinear in
the harmonic placement. -/
private noncomputable def collinearity (S : OuterTriangle M) (e e' : V) (t : V × V × V) :
    MvPolynomial D ℝ :=
  (S.numerator MvPolynomial.X (ind _ e) t.2.1 - S.numerator MvPolynomial.X (ind _ e) t.1) *
    (S.numerator MvPolynomial.X (ind _ e') t.2.2 - S.numerator MvPolynomial.X (ind _ e') t.1) -
  (S.numerator MvPolynomial.X (ind _ e') t.2.1 - S.numerator MvPolynomial.X (ind _ e') t.1) *
    (S.numerator MvPolynomial.X (ind _ e) t.2.2 - S.numerator MvPolynomial.X (ind _ e) t.1)

private theorem eval_numerator (w : D → ℝ) (e i : V) : MvPolynomial.eval w
    (S.numerator MvPolynomial.X (ind _ e) i) = S.numerator w (ind ℝ e) i := by
  rw [S.map_numerator]
  simp only [MvPolynomial.eval_X, ind, apply_ite (MvPolynomial.eval w), map_one, map_zero]
  rfl

private theorem eval_collinearity {w : D → ℝ} (hd : (S.laplacian w).det ≠ 0) (e e' i j k : V) :
    MvPolynomial.eval w (S.collinearity e e' (i, j, k)) =
      (S.laplacian w).det ^ 2 * orient (S.harmonic w e) (S.harmonic w e') i j k := by
  simp only [collinearity, map_sub, map_mul, eval_numerator, orient, harmonic]
  field_simp

/-- The collinearity polynomials are nonzero: with weight one inside three connected classes and
weight zero between them, the three vertices are at the corners of the triangle. -/
private theorem collinearity_ne {H : SimpleGraph V} (hH : H.IsVertexConnected 3)
    (hadj : ∀ i j, H.Adj i j → ∃ d, M.vt d = i ∧ M.vt (M.α d) = j) {i j k : V} (hij : i ≠ j)
    (hjk : j ≠ k) (hki : k ≠ i) : S.collinearity (M.vt S.dc) (M.vt S.db) (i, j, k) ≠ 0 := by
  classical
  intro h0
  set a := M.vt S.da with ha
  set b := M.vt S.db with hb
  set c := M.vt S.dc with hc
  have hab : a ≠ b := S.ab
  have hbc : b ≠ c := S.bc
  have hca : c ≠ a := S.ca
  have nIna : ¬ S.Inner a := fun h => h.1 rfl
  have nInb : ¬ S.Inner b := fun h => h.2.1 rfl
  have nInc : ¬ S.Inner c := fun h => h.2.2 rfl
  obtain ⟨cl, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_classes hH hab hbc hca hij hjk hki
  let w : D → ℝ := fun d => if cl (M.vt d) = cl (M.vt (M.α d)) then 1 else 0
  have hw0 : ∀ d, 0 ≤ w d := fun d => by simp only [w]; split_ifs <;> norm_num
  have hω : ∀ d, 0 ≤ w d + w (M.α d) := fun d => add_nonneg (hw0 _) (hw0 _)
  have hwne : ∀ d, cl (M.vt d) ≠ cl (M.vt (M.α d)) → w d + w (M.α d) = 0 := by
    intro d hd
    simp only [w, M.αα, hd, hd.symm, ite_false, add_zero]
  have reach : ∀ P : V → Prop, (∀ d, S.Inner (M.vt d) → 0 < w d + w (M.α d) → P (M.vt d) →
      P (M.vt (M.α d))) → ∀ i, P i → P (M.vt S.da) ∨ P (M.vt S.db) ∨ P (M.vt S.dc) := by
    intro P hP i hPi
    have := h8 (fun m => P m ∨ P a ∨ P b ∨ P c) ?_ i (Or.inl hPi)
    · rcases this with h | h
      · rcases h1 i with h' | h' | h' <;> rw [h'] at h
        exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]
      · exact h
    · intro m m' hm hcl hPm
      rcases hPm with hPm | hPm
      · by_cases hin : S.Inner m
        · obtain ⟨d, rfl, rfl⟩ := hadj m m' hm
          refine Or.inl (hP d hin ?_ hPm)
          simp only [w, M.αα, hcl, ite_true]; norm_num
        · refine Or.inr ?_
          rcases not_in hin with rfl | rfl | rfl
          exacts [Or.inl hPm, Or.inr (Or.inl hPm), Or.inr (Or.inr hPm)]
      · exact Or.inr hPm
  have hdet := det_ne hω reach
  have hval : ∀ e, (e = a ∨ e = b ∨ e = c) → ∀ m, S.harmonic w e m = if cl m = e then 1 else 0 := by
    intro e he m
    rw [← sub_eq_zero]
    refine harmonic_unique (S := S) (ω := fun d => w d + w (M.α d))
      (h := fun m => S.harmonic w e m - if cl m = e then 1 else 0) hω
      (fun i hi => ?_) reach ?_ ?_ ?_ m
    · refine Eq.trans ?_ (harmonic_balance w e i hi)
      refine sum_congr rfl fun d hd => ?_
      have hd : M.vt d = i := (mem_filter.1 hd).2
      by_cases hcl : cl (M.vt d) = cl (M.vt (M.α d))
      · rw [← hcl, ← hd]; ring
      · rw [hwne d hcl]; ring
    · change S.harmonic w e a - (if cl a = e then 1 else 0) = 0
      rw [harmonic_boundary hdet e nIna, h2, sub_self]
    · change S.harmonic w e b - (if cl b = e then 1 else 0) = 0
      rw [harmonic_boundary hdet e nInb, h3, sub_self]
    · change S.harmonic w e c - (if cl c = e then 1 else 0) = 0
      rw [harmonic_boundary hdet e nInc, h4, sub_self]
  have := eval_collinearity hdet c b i j k
  rw [h0, map_zero] at this
  have h9 := (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero 2 hdet)
  unfold orient at h9
  simp only [hval c (by tauto), hval b (by tauto)] at h9
  clear_value a b c w
  rcases h1 i with e1 | e1 | e1 <;> rcases h1 j with e2 | e2 | e2 <;>
    rcases h1 k with e3 | e3 | e3 <;>
    first
      | exact absurd (e1.trans e2.symm) h5
      | exact absurd (e2.trans e3.symm) h6
      | exact absurd (e3.trans e1.symm) h7
      | (rw [e1, e2, e3] at h9; simp [hab, hbc, hbc.symm, hca.symm] at h9)

end OuterTriangle

open OuterTriangle in
/-- A 3-connected graph with an outer triangle has a placement. -/
private theorem exists_placement {H : SimpleGraph V} (hH : H.IsVertexConnected 3)
    (hadj : ∀ i j, H.Adj i j → ∃ d, M.vt d = i ∧ M.vt (M.α d) = j) : Nonempty (Placement S) := by
  classical
  -- a common choice of positive weights
  obtain ⟨w, hw, hwQ⟩ : ∃ w : D → ℝ, (∀ d, 0 < w d) ∧ ∀ i j k, i ≠ j → j ≠ k → k ≠ i →
      MvPolynomial.eval w (S.collinearity (M.vt S.dc) (M.vt S.db) (i, j, k)) ≠ 0 := by
    set T : Finset (V × V × V) := {t | t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1} with hT
    have hprod : ∏ t ∈ T, S.collinearity (M.vt S.dc) (M.vt S.db) t ≠ 0 :=
      prod_ne_zero_iff.2 fun t ht => by
        simp only [hT, mem_filter, mem_univ, true_and] at ht
        exact collinearity_ne hH hadj ht.1 ht.2.1 ht.2.2
    by_contra! hcon
    refine hprod (MvPolynomial.funext_set (fun _ => Set.Ioi 0) (fun _ => Set.Ioi_infinite 0) ?_)
    intro w hw
    obtain ⟨i, j, k, h1, h2, h3, h4⟩ := hcon w (fun d => hw d (Set.mem_univ d))
    rw [map_prod, map_zero]
    exact prod_eq_zero (i := (i, j, k)) (by simp [hT, h1, h2, h3]) h4
  have hω : ∀ d, 0 < w d + w (M.α d) := fun d => add_pos (hw _) (hw _)
  have reach : ∀ P : V → Prop, (∀ d, S.Inner (M.vt d) → 0 < w d + w (M.α d) → P (M.vt d) →
      P (M.vt (M.α d))) → ∀ i, P i → P (M.vt S.da) ∨ P (M.vt S.db) ∨ P (M.vt S.dc) := by
    intro P hP i hPi
    have := S.conn (fun m => P m ∨ P (M.vt S.da) ∨ P (M.vt S.db) ∨ P (M.vt S.dc)) ?_ i
      (M.vt S.da) (Or.inl hPi)
    · rcases this with h | h
      exacts [Or.inl h, h]
    · intro d hPm
      rcases hPm with hPm | hPm
      · by_cases hin : S.Inner (M.vt d)
        · exact Or.inl (hP d hin (hω d) hPm)
        · refine Or.inr ?_
          rcases not_in hin with h | h | h <;> rw [h] at hPm
          exacts [Or.inl hPm, Or.inr (Or.inl hPm), Or.inr (Or.inr hPm)]
      · exact Or.inr hPm
  have hdet := OuterTriangle.det_ne (fun d => (hω d).le) reach
  refine ⟨⟨S.harmonic w (M.vt S.dc), S.harmonic w (M.vt S.db), fun d => w d + w (M.α d), hω,
    fun d => by rw [M.αα, add_comm],
    fun i h1 h2 h3 => harmonic_balance w _ i ⟨h1, h2, h3⟩,
    fun i h1 h2 h3 => harmonic_balance w _ i ⟨h1, h2, h3⟩,
    fun i j k h1 h2 h3 h => hwQ i j k h1 h2 h3 (by rw [eval_collinearity hdet, h, mul_zero]), ?_⟩⟩
  have hab := S.ab
  have hbc := S.bc
  have hca := S.ca
  unfold orient
  rw [harmonic_boundary hdet _ (fun h => h.1 rfl), harmonic_boundary hdet _ (fun h => h.1 rfl),
    harmonic_boundary hdet _ (fun h => h.2.1 rfl), harmonic_boundary hdet _ (fun h => h.2.1 rfl),
    harmonic_boundary hdet _ (fun h => h.2.2 rfl), harmonic_boundary hdet _ (fun h => h.2.2 rfl)]
  simp [hab, hbc, hbc.symm, hca.symm]

end

/-! ### Cyclic orders -/

section

open Finset

/-- The element `e` follows `d` in the cyclic order by `key` on the fibre of `vt` through `d`. -/
private def IsCyclicSucc {D V K : Type*} [LinearOrder K] (vt : D → V) (key : D → K) (d e : D) :
    Prop :=
  vt e = vt d ∧ ((key d < key e ∧ ∀ g, vt g = vt d → key d < key g → key e ≤ key g) ∨
    ((∀ g, vt g = vt d → key g ≤ key d) ∧ ∀ g, vt g = vt d → key e ≤ key g))

/-- The cyclic successors in all fibres form a permutation, and the fibres are its cycles. -/
private theorem exists_succ {D V K : Type*} [Finite D] [LinearOrder K] (vt : D → V) (key : D → K)
    (hkey : ∀ d e, vt d = vt e → key d = key e → d = e) :
    ∃ σ : Equiv.Perm D, (∀ d, IsCyclicSucc vt key d (σ d)) ∧
      ∀ d e, vt d = vt e → σ.SameCycle d e := by
  classical
  have := Fintype.ofFinite D
  have hex : ∀ d, ∃ e, IsCyclicSucc vt key d e := by
    intro d
    by_cases h : ∃ g, vt g = vt d ∧ key d < key g
    · obtain ⟨g, hg⟩ := h
      obtain ⟨m, hm, hmin⟩ :=
        exists_min_image (univ.filter fun g => vt g = vt d ∧ key d < key g) key
        ⟨g, by simp [hg]⟩
      simp only [mem_filter, mem_univ, true_and] at hm hmin
      exact ⟨m, hm.1, Or.inl ⟨hm.2, fun g h1 h2 => hmin g ⟨h1, h2⟩⟩⟩
    · push Not at h
      obtain ⟨m, hm, hmin⟩ := exists_min_image (univ.filter fun g => vt g = vt d) key ⟨d, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hm hmin
      exact ⟨m, hm, Or.inr ⟨h, hmin⟩⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro d d' h
    obtain ⟨h1, h2⟩ := hf d
    obtain ⟨h1', h2'⟩ := hf d'
    rw [← h] at h1' h2'
    have hv : vt d = vt d' := h1.symm.trans h1'
    refine hkey d d' hv ?_
    rcases h2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h2' with ⟨a', b'⟩ | ⟨a', b'⟩
    · rcases lt_trichotomy (key d) (key d') with h | h | h
      · exact absurd (b d' hv.symm h) (not_le.2 a')
      · exact h
      · exact absurd (b' d hv h) (not_le.2 a)
    · exact absurd (b' d hv) (not_le.2 a)
    · exact absurd (b d' hv.symm) (not_le.2 a')
    · exact le_antisymm (a' d hv) (a d' hv.symm)
  let σ : Equiv.Perm D := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
  have hσ : ∀ d, σ d = f d := fun d => rfl
  refine ⟨σ, fun d => by rw [hσ]; exact hf d, ?_⟩
  -- every element is reached from a smallest one
  have key2 : ∀ n, ∀ m e, vt m = vt e → (∀ g, vt g = vt e → key m ≤ key g) →
      #{g | vt g = vt e ∧ key g < key e} = n → σ.SameCycle m e := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro m e hme hmin hn
      by_cases h : ∃ g, vt g = vt e ∧ key g < key e
      · obtain ⟨g, hg⟩ := h
        obtain ⟨p, hp, hmax⟩ := exists_max_image (univ.filter fun g => vt g = vt e ∧ key g < key e)
          key ⟨g, by simp [hg]⟩
        simp only [mem_filter, mem_univ, true_and] at hp hmax
        have hpe : σ p = e := by
          rw [hσ]
          obtain ⟨h1, h2⟩ := hf p
          have hv : vt (f p) = vt e := h1.trans hp.1
          refine hkey _ _ hv ?_
          rcases h2 with ⟨a, b⟩ | ⟨a, b⟩
          · refine le_antisymm (b e hp.1.symm hp.2) ?_
            by_contra! h
            exact absurd (hmax _ ⟨hv, h⟩) (not_le.2 a)
          · exact absurd (a e hp.1.symm) (not_le.2 hp.2)
        have : σ.SameCycle m p := by
          refine ih #{g | vt g = vt p ∧ key g < key p} ?_ m p (hme.trans hp.1.symm)
            (fun g hg => hmin g (hg.trans hp.1)) rfl
          rw [← hn]
          refine card_lt_card ⟨?_, ?_⟩
          · intro g hg
            simp only [mem_filter, mem_univ, true_and] at hg ⊢
            exact ⟨hg.1.trans hp.1, hg.2.trans hp.2⟩
          · intro hsub
            have := hsub (mem_filter.2 ⟨mem_univ p, hp⟩)
            simp at this
        rw [← hpe]
        exact Equiv.Perm.sameCycle_apply_right.2 this
      · push Not at h
        rw [hkey m e hme (le_antisymm (hmin e rfl) (h m hme))]
  intro d e hde
  obtain ⟨m, hm, hmin⟩ := exists_min_image (univ.filter fun g => vt g = vt e) key ⟨e, by simp⟩
  simp only [mem_filter, mem_univ, true_and] at hm hmin
  exact (key2 _ m d (hm.trans hde.symm) (fun g hg => hmin g (hg.trans hde)) rfl).symm.trans
    (key2 _ m e hm hmin rfl)

/-- The partial sums of a function with sum zero on every fibre grow by one term from an element to
its cyclic successor. -/
private theorem partial_sum {D V K : Type*} [Fintype D] [DecidableEq V] [LinearOrder K] {vt : D → V}
    {key : D → K} (hkey : ∀ d e, vt d = vt e → key d = key e → d = e) {θ : D → ℝ}
    (hθ : ∀ i, ∑ d with vt d = i, θ d = 0) {d e : D} (h : IsCyclicSucc vt key d e) :
    ∑ g with vt g = vt e ∧ key g ≤ key e, θ g =
      ∑ g with vt g = vt d ∧ key g ≤ key d, θ g + θ e := by
  classical
  obtain ⟨h1, h2⟩ := h
  rw [h1]
  rcases h2 with ⟨a, b⟩ | ⟨a, b⟩
  · have : (univ.filter fun g => vt g = vt d ∧ key g ≤ key e) =
        insert e (univ.filter fun g => vt g = vt d ∧ key g ≤ key d) := by
      ext g
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨h3, h4⟩
        by_cases h5 : key g ≤ key d
        · exact Or.inr ⟨h3, h5⟩
        · refine Or.inl (hkey _ _ (h3.trans h1.symm) (le_antisymm h4 (b g h3 (not_le.1 h5))))
      · rintro (rfl | ⟨h3, h4⟩)
        · exact ⟨h1, le_rfl⟩
        · exact ⟨h3, h4.trans a.le⟩
    rw [this, sum_insert (by simp [a]), add_comm]
  · have h3 : (univ.filter fun g => vt g = vt d ∧ key g ≤ key e) = {e} := by
      ext g
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨h3, h4⟩
        exact hkey _ _ (h3.trans h1.symm) (le_antisymm h4 (b g h3))
      · rintro rfl; exact ⟨h1, le_rfl⟩
    have h4 : (univ.filter fun g => vt g = vt d ∧ key g ≤ key d) =
        univ.filter fun g => vt g = vt d := by
      ext g
      simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
      exact a g
    rw [h3, h4, hθ, zero_add, sum_singleton]

end

/-! ### Ray sums of a straight-line drawing -/

section

open Finset MetaMathlibExt.FiveColor

variable {V : Type*} {G : SimpleGraph V} (D : Drawing G)

/-- One if the dart `ab` leaves `i` to the right and above the edge `ij`, and zero otherwise. -/
private noncomputable def aboveStart (i j a b : V) : ℤ :=
  tick (a = i ∧ D.x i < D.x b ∧ D.slope i j < D.slope a b)

/-- One if the dart `ab` leaves `j` to the left and above the edge `ij`, and zero otherwise. -/
private noncomputable def aboveEnd (i j a b : V) : ℤ :=
  tick (a = j ∧ D.x b < D.x j ∧ D.slope a b < D.slope i j)

private theorem tick_true {P : Prop} (h : P) : tick P = 1 := by simp [tick, h]

private theorem tick_false {P : Prop} (h : ¬ P) : tick P = 0 := by simp [tick, h]

private theorem tick_congr {P Q : Prop} (h : P ↔ Q) : tick P = tick Q := by rw [propext h]

/-- An edge off `i` does not meet the edge `ij` between `i` and a point before `j`. -/
private theorem hsep_start {i j a b : V} (hij : G.Adj i j) (hab : G.Adj a b) (hx : D.x i < D.x j)
    {t : ℝ} (ht : t < D.x j) (ha : a ≠ i) (hb : b ≠ i) :
    ∀ z, D.x i ≤ z → z ≤ t → Span D a b z → D.height i j z ≠ D.height a b z := by
  intro z h1 h2 h3 h4
  obtain ⟨w, hw1, hw2, hw3⟩ := shared_of_equal D hij hab (by
    intro he
    have : i ∈ ({a, b} : Set V) := he ▸ Set.mem_insert _ _
    rcases this with h | h
    · exact ha h.symm
    · exact hb (Set.mem_singleton_iff.1 h).symm) (t := z)
    ⟨by rw [min_eq_left hx.le]; exact h1, by rw [max_eq_right hx.le]; exact h2.trans ht.le⟩ h3 h4
  rcases hw1 with rfl | hw1
  · rcases hw2 with h | h
    · exact ha h.symm
    · exact hb (Set.mem_singleton_iff.1 h).symm
  · rw [Set.mem_singleton_iff.1 hw1] at hw3; linarith

/-- An edge off `j` does not meet the edge `ij` between a point after `i` and `j`. -/
private theorem hsep_end {i j a b : V} (hij : G.Adj i j) (hab : G.Adj a b) (hx : D.x i < D.x j)
    {t : ℝ} (ht : D.x i < t) (ha : a ≠ j) (hb : b ≠ j) :
    ∀ z, t ≤ z → z ≤ D.x j → Span D a b z → D.height i j z ≠ D.height a b z := by
  intro z h1 h2 h3 h4
  obtain ⟨w, hw1, hw2, hw3⟩ := shared_of_equal D hij hab (by
    intro he
    have : j ∈ ({a, b} : Set V) := he ▸ Set.mem_insert_of_mem _ rfl
    rcases this with h | h
    · exact ha h.symm
    · exact hb (Set.mem_singleton_iff.1 h).symm) (t := z)
    ⟨by rw [min_eq_left hx.le]; exact ht.le.trans h1, by rw [max_eq_right hx.le]; exact h2⟩ h3 h4
  rcases hw1 with rfl | hw1
  · linarith
  · rw [Set.mem_singleton_iff.1 hw1] at hw2
    rcases hw2 with h | h
    · exact ha h.symm
    · exact hb (Set.mem_singleton_iff.1 h).symm

private theorem height_right' {a b : V} (h : a ≠ b) (t : ℝ) :
    D.height a b t = D.y b + (t - D.x b) * D.slope a b := by
  rw [D.height_symm h, Drawing.height, D.slope_symm]

/-- The change of the ray crossings of an edge at `i` when the ray leaves `i` along `ij`. -/
private theorem diff_start_aux {i j b : V} (hib : G.Adj i b)
    {t : ℝ} (hit : D.x i < t) :
    rayEdge D i b t (D.height i j t) - rayEdge D i b (D.x i) (D.height i j (D.x i)) =
      cut D i j (D.x i) t i - cut D i j (D.x i) t b + aboveStart D i j i b := by
  have h0 : rayEdge D i b (D.x i) (D.height i j (D.x i)) = 0 := by
    rw [rayEdge, D.height_left, D.height_left, tick_false (lt_irrefl _), zero_mul]
  have hc : cut D i j (D.x i) t i = 0 := tick_false fun h => lt_irrefl _ h.1
  rw [h0, hc, sub_zero, zero_sub]
  unfold rayEdge cut aboveStart
  rw [tick_true hit.le]
  rcases lt_or_gt_of_ne (D.xinj.ne hib.ne) with h | h
  · change D.x i < D.x b at h
    rw [tick_congr (D.height_lt_iff_slope (a := i) (b := j) (c := b) hit)]
    have h1 : (D.x i < D.x b ∧ D.x b ≤ t ∧ D.height i j (D.x b) < D.y b) ↔
        (D.slope i j < D.slope i b ∧ D.x b ≤ t) := by
      rw [← D.height_right hib.ne, D.height_lt_iff_slope h]
      exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h' => ⟨h, h'.2, h'.1⟩⟩
    rw [tick_congr h1, tick_congr (P := i = i ∧ _) (Q := D.slope i j < D.slope i b) (by simp [h])]
    by_cases h2 : D.slope i j < D.slope i b <;> by_cases h3 : D.x b ≤ t <;> simp [tick, h2, h3]
  · change D.x b < D.x i at h
    rw [tick_true (h.trans hit).le, sub_self, mul_zero, tick_false (fun h' => lt_asymm h h'.1),
      tick_false (fun h' => lt_asymm h h'.2.1)]; rfl

/-- The change of the ray crossings of an edge at `j` when the ray reaches `j` along `ij`. -/
private theorem diff_end_aux {i j b : V} (hjb : G.Adj j b) (hij : i ≠ j)
    {t : ℝ} (htj : t < D.x j) :
    rayEdge D j b (D.x j) (D.height i j (D.x j)) - rayEdge D j b t (D.height i j t) =
      cut D i j t (D.x j) j - cut D i j t (D.x j) b + aboveEnd D i j j b := by
  have h0 : rayEdge D j b (D.x j) (D.height i j (D.x j)) = 0 := by
    rw [rayEdge, D.height_left, D.height_right hij, tick_false (lt_irrefl _), zero_mul]
  have hc : cut D i j t (D.x j) j = 0 := tick_false fun h => by
    rw [D.height_right hij] at h; exact lt_irrefl _ h.2.2
  rw [h0, hc, zero_sub, zero_sub]
  unfold rayEdge cut aboveEnd
  rw [tick_false (P := D.x j ≤ t) (not_le.2 htj), zero_sub]
  have hh : D.height i j t < D.height j b t ↔ D.slope j b < D.slope i j := by
    rw [height_right' D hij, Drawing.height, add_lt_add_iff_left]
    constructor
    · intro h; by_contra! h'; nlinarith
    · intro h; nlinarith
  rw [tick_congr hh]
  rcases lt_or_gt_of_ne (D.xinj.ne hjb.ne) with h | h
  · change D.x j < D.x b at h
    rw [tick_false (P := D.x b ≤ t) (not_le.2 (htj.trans h)),
      tick_false (P := t < D.x b ∧ _) (fun h' => not_le.2 h h'.2.1),
      tick_false (P := j = j ∧ _) (fun h' => lt_asymm h h'.2.1)]
    simp
  · change D.x b < D.x j at h
    have h1 : (t < D.x b ∧ D.x b ≤ D.x j ∧ D.height i j (D.x b) < D.y b) ↔
        (D.slope j b < D.slope i j ∧ ¬ D.x b ≤ t) := by
      rw [← D.height_right hjb.ne, height_right' D hij, Drawing.height, add_lt_add_iff_left, not_le]
      constructor
      · rintro ⟨h1, -, h2⟩
        refine ⟨?_, h1⟩
        by_contra! h'; nlinarith
      · rintro ⟨h1, h2⟩
        exact ⟨h2, h.le, by nlinarith⟩
    rw [tick_congr h1, tick_congr (P := j = j ∧ _) (Q := D.slope j b < D.slope i j) (by simp [h])]
    by_cases h2 : D.slope j b < D.slope i j <;> by_cases h3 : D.x b ≤ t <;> simp [tick, h2, h3]

/-- The change of the ray crossings of any edge when the ray leaves `i` along `ij`. -/
private theorem diff_start {i j a b : V} (hij : G.Adj i j) (hab : G.Adj a b) (hx : D.x i < D.x j)
    {t : ℝ} (hit : D.x i < t) (htj : t < D.x j) :
    rayEdge D a b t (D.height i j t) - rayEdge D a b (D.x i) (D.height i j (D.x i)) =
      cut D i j (D.x i) t a - cut D i j (D.x i) t b +
        aboveStart D i j a b - aboveStart D i j b a := by
  by_cases ha : a = i
  · subst ha
    rw [diff_start_aux D hab hit]
    have : aboveStart D a j b a = 0 := tick_false fun h => hab.ne h.1.symm
    rw [this, sub_zero]
  by_cases hb : b = i
  · subst hb
    have := diff_start_aux D (j := j) hab.symm hit
    rw [rayEdge_rev D hab.ne, rayEdge_rev D hab.ne] at this
    have h1 : aboveStart D b j a b = 0 := tick_false fun h => ha h.1
    rw [h1]; linarith
  · rw [edge_diff D hab.ne hit.le (hsep_start D hij hab hx htj ha hb)]
    have h1 : aboveStart D i j a b = 0 := tick_false fun h => ha h.1
    have h2 : aboveStart D i j b a = 0 := tick_false fun h => hb h.1
    rw [h1, h2]; ring

/-- The change of the ray crossings of any edge when the ray reaches `j` along `ij`. -/
private theorem diff_end {i j a b : V} (hij : G.Adj i j) (hab : G.Adj a b) (hx : D.x i < D.x j)
    {t : ℝ} (hit : D.x i < t) (htj : t < D.x j) :
    rayEdge D a b (D.x j) (D.height i j (D.x j)) - rayEdge D a b t (D.height i j t) =
      cut D i j t (D.x j) a - cut D i j t (D.x j) b + aboveEnd D i j a b - aboveEnd D i j b a := by
  by_cases ha : a = j
  · subst ha
    rw [diff_end_aux D hab hij.ne htj]
    have : aboveEnd D i a b a = 0 := tick_false fun h => hab.ne h.1.symm
    rw [this, sub_zero]
  by_cases hb : b = j
  · subst hb
    have := diff_end_aux D hab.symm hij.ne htj
    rw [rayEdge_rev D hab.ne, rayEdge_rev D hab.ne] at this
    have h1 : aboveEnd D i b a b = 0 := tick_false fun h => ha h.1
    rw [h1]; linarith
  · rw [edge_diff D hab.ne htj.le (hsep_end D hij hab hx hit ha hb)]
    have h1 : aboveEnd D i j a b = 0 := tick_false fun h => ha h.1
    have h2 : aboveEnd D i j b a = 0 := tick_false fun h => hb h.1
    rw [h1, h2]; ring

section flow

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  {θ : G.Dart → ℝ} (hanti : ∀ d, θ d.symm = -θ d) (hcons : ∀ i, ∑ d with d.fst = i, θ d = 0)

include hanti hcons in
/-- A conserved flow is orthogonal to the differences of a vertex function. -/
private theorem sum_pot (f : V → ℤ) : ∑ d, θ d * ((f d.fst - f d.snd : ℤ) : ℝ) = 0 := by
  have h1 : ∑ d, θ d * (f d.fst : ℝ) = 0 := by
    rw [← sum_fiberwise (g := fun d : G.Dart => d.fst)]
    refine sum_eq_zero fun i _ => ?_
    have : ∑ d with (fun d : G.Dart => d.fst) d = i, θ d * (f d.fst : ℝ) =
        (∑ d with d.fst = i, θ d) * (f i : ℝ) := by
      rw [sum_mul]
      refine sum_congr rfl fun d hd => ?_
      simp only [mem_filter, mem_univ, true_and] at hd
      rw [hd]
    rw [this, hcons, zero_mul]
  have h2 : ∑ d, θ d * (f d.snd : ℝ) = -∑ d, θ d * (f d.fst : ℝ) := by
    rw [← sum_neg_distrib]
    refine (Equiv.sum_comp (⟨SimpleGraph.Dart.symm, SimpleGraph.Dart.symm,
      SimpleGraph.Dart.symm_symm, SimpleGraph.Dart.symm_symm⟩ : Equiv.Perm G.Dart) _).symm.trans ?_
    refine sum_congr rfl fun d _ => ?_
    simp [hanti]
  simp only [Int.cast_sub, mul_sub, sum_sub_distrib, h2, h1]; simp

include hanti in
omit [DecidableEq V] in
/-- An antisymmetric flow pairs with `f a b - f b a` to twice its pairing with `f a b`. -/
private theorem sum_antisymm (f : V → V → ℤ) :
    ∑ d, θ d * ((f d.fst d.snd - f d.snd d.fst : ℤ) : ℝ) =
    2 * ∑ d, θ d * (f d.fst d.snd : ℝ) := by
  have h2 : ∑ d, θ d * (f d.snd d.fst : ℝ) = -∑ d, θ d * (f d.fst d.snd : ℝ) := by
    rw [← sum_neg_distrib]
    refine (Equiv.sum_comp (⟨SimpleGraph.Dart.symm, SimpleGraph.Dart.symm,
      SimpleGraph.Dart.symm_symm, SimpleGraph.Dart.symm_symm⟩ : Equiv.Perm G.Dart) _).symm.trans ?_
    refine sum_congr rfl fun d _ => ?_
    simp [hanti]
  simp only [Int.cast_sub, mul_sub, sum_sub_distrib, h2]; ring

/-- The sum of the flow `θ` over the ray crossings of all darts, for the ray from the vertex `i`. -/
private noncomputable def pot (θ : G.Dart → ℝ) (i : V) : ℝ :=
  ∑ d, θ d * (rayEdge D d.fst d.snd (D.x i) (D.y i) : ℝ)

include hanti hcons in
/-- The change of `pot` along an edge. -/
private theorem pot_edge {i j : V} (hij : G.Adj i j) (hx : D.x i < D.x j) :
    pot D θ j - pot D θ i = 2 * ∑ d, θ d * (aboveStart D i j d.fst d.snd : ℝ) +
      2 * ∑ d, θ d * (aboveEnd D i j d.fst d.snd : ℝ) := by
  obtain ⟨t, h1, h2⟩ := exists_between hx
  have e1 : ∑ d, θ d * ((rayEdge D d.fst d.snd t (D.height i j t) -
      rayEdge D d.fst d.snd (D.x i) (D.height i j (D.x i)) : ℤ) : ℝ) =
      2 * ∑ d, θ d * (aboveStart D i j d.fst d.snd : ℝ) := by
    rw [← sum_antisymm hanti, ← sub_eq_zero, ← sum_sub_distrib,
      ← sum_pot hanti hcons (cut D i j (D.x i) t)]
    refine sum_congr rfl fun d _ => ?_
    rw [diff_start D hij d.adj hx h1 h2]
    push_cast; ring
  have e2 : ∑ d, θ d * ((rayEdge D d.fst d.snd (D.x j) (D.height i j (D.x j)) -
      rayEdge D d.fst d.snd t (D.height i j t) : ℤ) : ℝ) =
      2 * ∑ d, θ d * (aboveEnd D i j d.fst d.snd : ℝ) := by
    rw [← sum_antisymm hanti, ← sub_eq_zero, ← sum_sub_distrib,
      ← sum_pot hanti hcons (cut D i j t (D.x j))]
    refine sum_congr rfl fun d _ => ?_
    rw [diff_end D hij d.adj hx h1 h2]
    push_cast; ring
  rw [← e1, ← e2, D.height_left, D.height_right hij.ne, pot, pot, ← sum_sub_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  push_cast; ring

end flow

end

/-! ### The combinatorial map of a drawing -/

section

open Finset MetaMathlibExt.FiveColor

variable {V : Type*} {G : SimpleGraph V} (D : Drawing G)

/-- The cyclic position of a dart at its source: darts to the right by slope, then darts to the left
by slope. -/
private noncomputable def key (d : G.Dart) : ℕ ×ₗ ℝ :=
  toLex (if D.x d.fst < D.x d.snd then 0 else 1, D.slope d.fst d.snd)

/-- Two edges from a vertex to the left have different slopes. -/
private theorem slope_ne_left {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c)
    (hb : D.x b < D.x a) (hc : D.x c < D.x a) (hne : b ≠ c) : D.slope a b ≠ D.slope a c := by
  intro he
  obtain ⟨t, h1, h2⟩ := exists_between (max_lt hb hc)
  have h3 := (le_max_left _ _).trans_lt h1
  have h4 := (le_max_right _ _).trans_lt h1
  obtain ⟨w, hw, hw', hxt⟩ := shared_of_equal D hab hac (t := t) (by
    intro h
    have : b ∈ ({a, c} : Set V) := h ▸ Set.mem_insert_of_mem _ rfl
    rcases this with h | h
    · exact hab.ne h.symm
    · exact hne h)
    ⟨by rw [min_eq_right hb.le]; exact h3.le, by rw [max_eq_left hb.le]; exact h2.le⟩
    ⟨by rw [min_eq_right hc.le]; exact h4.le, by rw [max_eq_left hc.le]; exact h2.le⟩
    (by simp only [Drawing.height, he])
  rcases hw with rfl | hw
  · exact h2.ne' hxt
  · rw [Set.mem_singleton_iff.1 hw] at hxt; exact h3.ne hxt

/-- The darts at a vertex have different positions. -/
private theorem key_inj (d e : G.Dart) (h : d.fst = e.fst) (hk : key D d = key D e) : d = e := by
  obtain ⟨⟨a, b⟩, hab⟩ := d
  obtain ⟨⟨a', c⟩, hac⟩ := e
  simp only at h
  subst h
  have hk' := congrArg ofLex hk
  simp only [key, ofLex_toLex, Prod.mk.injEq] at hk'
  obtain ⟨h1, h2⟩ := hk'
  by_contra hne
  have hbc : b ≠ c := fun h => hne (by subst h; rfl)
  rcases lt_or_gt_of_ne (D.xinj.ne hab.ne) with hb | hb <;>
    rcases lt_or_gt_of_ne (D.xinj.ne hac.ne) with hc | hc <;>
    simp only at hb hc
  · exact D.slope_ne hab hac hb hc hbc h2
  · rw [ite_eq_left hb, ite_eq_right hc.not_gt] at h1; exact absurd h1 (by norm_num)
  · rw [ite_eq_right hb.not_gt, ite_eq_left hc] at h1; exact absurd h1 (by norm_num)
  · exact slope_ne_left D hab hac hb hc hbc h2

variable [Fintype V] [DecidableRel G.Adj]

/-- The rotation of the darts around their sources. -/
private noncomputable def rotσ : Equiv.Perm G.Dart :=
  (exists_succ (fun d : G.Dart => d.fst) (key D) (key_inj D)).choose

private theorem rotσ_nx (d : G.Dart) :
    IsCyclicSucc (fun d : G.Dart => d.fst) (key D) d (rotσ D d) :=
  (exists_succ (fun d : G.Dart => d.fst) (key D) (key_inj D)).choose_spec.1 d

private theorem rotσ_trans (d e : G.Dart) (h : d.fst = e.fst) : (rotσ D).SameCycle d e :=
  (exists_succ (fun d : G.Dart => d.fst) (key D) (key_inj D)).choose_spec.2 d e h

/-- The next dart along the face on the left. -/
private noncomputable def rotφ : Equiv.Perm G.Dart :=
  (⟨SimpleGraph.Dart.symm, SimpleGraph.Dart.symm, SimpleGraph.Dart.symm_symm,
    SimpleGraph.Dart.symm_symm⟩ : Equiv.Perm G.Dart).trans (rotσ D).symm

/-- The combinatorial map of a drawing. Its faces are the cycles of `rotφ`. -/
private noncomputable def drawMap (hdeg : ∀ i : V, ∃ d : G.Dart, d.fst = i) :
    CombMap V (Quotient (Equiv.Perm.SameCycle.setoid (rotφ D))) G.Dart where
  α := SimpleGraph.Dart.symm
  σ := rotσ D
  φ := rotφ D
  vt := fun d => d.fst
  fc := fun d => Quotient.mk _ d
  αα := SimpleGraph.Dart.symm_symm
  α_ne := SimpleGraph.Dart.symm_ne
  σφ d := by simp [rotφ]
  vt_σ d := (rotσ_nx D d).1
  fc_φ d := Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))
  vt_trans d e h := rotσ_trans D d e h
  fc_trans d e h := Quotient.exact h
  vt_surj := hdeg
  fc_surj := Quotient.mk_surjective

/-- The value on the left of the dart `d` of the face function with differences `-θ`, computed at
the source of `d`. -/
private noncomputable def side [DecidableEq V] (θ : G.Dart → ℝ) (d : G.Dart) : ℝ :=
  pot D θ d.fst / 2 - ∑ e with e.fst = d.fst ∧ D.x e.snd < D.x e.fst, θ e -
    ∑ e with e.fst = d.fst ∧ key D e ≤ key D d, θ e

/-- The values on the two sides of a dart to the right differ by the flow. -/
private theorem side_right [DecidableEq V] {θ : G.Dart → ℝ} (hanti : ∀ d, θ d.symm = -θ d)
    (hcons : ∀ i, ∑ d with d.fst = i, θ d = 0) (d : G.Dart) (hd : D.x d.fst < D.x d.snd) :
    side D θ d - side D θ d.symm = -θ d := by
  obtain ⟨⟨i, j⟩, hij⟩ := d
  simp only at hd
  have hp := pot_edge D hanti hcons hij hd
  simp only at hp
  have hs : D.slope i j = D.slope j i := D.slope_symm i j
  -- values at the source
  have e1 : ∑ e with e.fst = i ∧ D.x e.snd < D.x e.fst, θ e +
      ∑ e with e.fst = i ∧ key D e ≤ key D ⟨(i, j), hij⟩, θ e +
      ∑ d, θ d * (aboveStart D i j d.fst d.snd : ℝ) = 0 := by
    rw [← hcons i, sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    by_cases h1 : e.fst = i
    · have hne : D.x e.fst ≠ D.x e.snd := D.xinj.ne e.adj.ne
      simp only [key, Prod.Lex.toLex_le_toLex, aboveStart, h1, true_and, hd, ite_true] at hne ⊢
      rcases lt_or_gt_of_ne hne with h2 | h2
      · by_cases h3 : D.slope i e.snd ≤ D.slope i j
        · simp [tick, h2, h2.not_gt, h3, h3.not_gt]
        · simp [tick, h2, h2.not_gt, h3, not_le.1 h3]
      · simp [tick, h2, h2.not_gt]
    · simp [aboveStart, tick, h1]
  have e2 : ∑ e with e.fst = j ∧ D.x e.snd < D.x e.fst, θ e +
      ∑ e with e.fst = j ∧ key D e ≤ key D ⟨(j, i), hij.symm⟩, θ e =
      ∑ d, θ d * (aboveEnd D i j d.fst d.snd : ℝ) - θ ⟨(i, j), hij⟩ := by
    have h0 : θ ⟨(i, j), hij⟩ = -∑ e, θ e * (if e = ⟨(j, i), hij.symm⟩ then 1 else 0) := by
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
      rw [← hanti ⟨(j, i), hij.symm⟩]; rfl
    suffices h : ∑ e with e.fst = j ∧ D.x e.snd < D.x e.fst, θ e +
        ∑ e with e.fst = j ∧ key D e ≤ key D ⟨(j, i), hij.symm⟩, θ e =
        ∑ e with e.fst = j, θ e + ∑ d, θ d * (aboveEnd D i j d.fst d.snd : ℝ) +
        ∑ e, θ e * (if e = ⟨(j, i), hij.symm⟩ then 1 else 0) by
      rw [h, hcons j, h0]; ring
    rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    by_cases h1 : e.fst = j
    · have hne : D.x e.fst ≠ D.x e.snd := D.xinj.ne e.adj.ne
      have hiff : e = ⟨(j, i), hij.symm⟩ ↔
          D.x e.snd < D.x e.fst ∧ D.slope j e.snd = D.slope i j := by
        constructor
        · rintro rfl; exact ⟨hd, hs.symm⟩
        · rintro ⟨h2, h3⟩
          refine key_inj D _ _ h1 ?_
          simp only [key, h2.not_gt, hd.not_gt, ite_false]
          rw [h1, h3, hs]
      simp only [key, Prod.Lex.toLex_le_toLex, aboveEnd, h1, true_and, hd.not_gt, ite_false,
        ← hs] at hne hiff ⊢
      simp only [hiff]
      rcases lt_or_gt_of_ne hne with h2 | h2
      · simp [tick, h2, h2.not_gt]
      · rcases lt_trichotomy (D.slope j e.snd) (D.slope i j) with h3 | h3 | h3
        · simp [tick, h2, h2.not_gt, h3, h3.le, h3.ne]
        · simp [tick, h2, h2.not_gt, h3]
        · simp [tick, h2, h2.not_gt, h3.not_ge, h3.not_gt, h3.ne']
    · have : e ≠ ⟨(j, i), hij.symm⟩ := by rintro rfl; exact h1 rfl
      simp [aboveEnd, tick, h1, this]
  have e3 : side D θ ⟨(i, j), hij⟩ = pot D θ i / 2 -
      ∑ e with e.fst = i ∧ D.x e.snd < D.x e.fst, θ e -
      ∑ e with e.fst = i ∧ key D e ≤ key D ⟨(i, j), hij⟩, θ e := rfl
  have e4 : side D θ (SimpleGraph.Dart.symm ⟨(i, j), hij⟩) = pot D θ j / 2 -
      ∑ e with e.fst = j ∧ D.x e.snd < D.x e.fst, θ e -
      ∑ e with e.fst = j ∧ key D e ≤ key D ⟨(j, i), hij.symm⟩, θ e := rfl
  rw [e3, e4]
  linarith

/-- The values on the two sides of a dart differ by the flow. -/
private theorem side_diff [DecidableEq V] {θ : G.Dart → ℝ} (hanti : ∀ d, θ d.symm = -θ d)
    (hcons : ∀ i, ∑ d with d.fst = i, θ d = 0) (d : G.Dart) :
    side D θ d - side D θ d.symm = -θ d := by
  rcases lt_or_gt_of_ne (D.xinj.ne d.adj.ne) with h | h
  · exact side_right D hanti hcons d h
  · have := side_right D hanti hcons d.symm h
    rw [SimpleGraph.Dart.symm_symm, hanti] at this
    linarith

/-- The combinatorial map of a drawing has genus zero. -/
private theorem drawMap_flow [DecidableEq V]
    (hdeg : ∀ i : V, ∃ d : G.Dart, d.fst = i) : FlowExact (drawMap D hdeg) := by
  classical
  intro θ hanti hcons
  have hanti : ∀ d : G.Dart, θ d.symm = -θ d := hanti
  have hcons : ∀ i, ∑ d : G.Dart with d.fst = i, θ d = 0 := hcons
  have hφ : ∀ d, side D θ (rotφ D d) = side D θ d := by
    intro d
    have h1 := side_diff D hanti hcons d
    have h2 := rotσ_nx D (rotφ D d)
    have h3 : rotσ D (rotφ D d) = d.symm := by simp [rotφ]
    rw [h3] at h2
    have h4 := partial_sum (key_inj D) hcons h2
    have h5 : d.symm.fst = (rotφ D d).fst := h2.1
    have h6 := hanti d
    simp only [side, ← h5] at h1 h4 ⊢
    linarith
  have hconst : ∀ d e, (rotφ D).SameCycle d e → side D θ e = side D θ d := fun d e h =>
    cyc_ind (P := fun e => side D θ e = side D θ d) (fun x hx => by rw [hφ, hx]) h rfl
  refine ⟨fun f => - side D θ f.out, fun d => ?_⟩
  have h1 : ∀ d : G.Dart, side D θ ((drawMap D hdeg).fc d).out = side D θ d := by
    intro d
    have h : (rotφ D).SameCycle (Quotient.mk (Equiv.Perm.SameCycle.setoid (rotφ D)) d).out d :=
      Quotient.exact (s := Equiv.Perm.SameCycle.setoid (rotφ D)) (Quotient.out_eq _)
    exact (hconst _ _ h).symm
  have h2 := side_diff D hanti hcons d
  change θ d = - side D θ ((drawMap D hdeg).fc d).out - - side D θ ((drawMap D hdeg).fc d.symm).out
  rw [h1, h1]
  linarith

end

/-! ### Euler's formula and the dual flows -/

section

open Finset Module

variable {V F D : Type*} (M : CombMap V F D)

/-- The underlying graph is connected: a property that passes along the darts holds everywhere or
nowhere. -/
private def Conn : Prop := ∀ P : V → Prop, (∀ d, P (M.vt d) → P (M.vt (M.α d))) → ∀ i j, P i → P j

/-- The dual of a connected map is connected. -/
private theorem conn_dual [Finite D] (h : Conn M) : Conn M.dual := by
  classical
  intro P hP
  change ∀ d, P (M.fc d) → P (M.fc (M.α d)) at hP
  have hP' : ∀ d, P (M.fc d) ↔ P (M.fc (M.α d)) := fun d =>
    ⟨hP d, fun h => by have := hP _ h; rwa [M.αα] at this⟩
  -- constant around a vertex
  have hv : ∀ d e, M.vt d = M.vt e → P (M.fc d) → P (M.fc e) := by
    intro d e hde hd
    refine cyc_ind (P := fun x => P (M.fc x)) (fun x hx => ?_) (M.vt_trans d e hde) hd
    rw [hP', M.fc_ασ]; exact hx
  intro f g hf
  obtain ⟨d, rfl⟩ := M.fc_surj f
  obtain ⟨e, rfl⟩ := M.fc_surj g
  refine h (fun i => ∀ x, M.vt x = i → P (M.fc x)) ?_ (M.vt d) (M.vt e)
    (fun x hx => hv _ _ hx.symm hf) e rfl
  intro x hx y hy
  refine hv (M.φ x) y (by rw [M.vt_φ, hy]) ?_
  rw [M.fc_φ]; exact hx x rfl

/-- The differences of a vertex function along the darts. -/
private noncomputable def diff : (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ D where
  toFun h := WithLp.toLp 2 fun d => h (M.vt (M.α d)) - h (M.vt d)
  map_add' h h' := by ext d; simp; ring
  map_smul' c h := by ext d; simp; ring

/-- The antisymmetric functions on the darts. -/
private noncomputable def antisymm : Submodule ℝ (EuclideanSpace ℝ D) where
  carrier := {θ | ∀ d, θ (M.α d) = -θ d}
  zero_mem' := by simp
  add_mem' {a b} ha hb d := by simp [ha d, hb d]; ring
  smul_mem' c a ha d := by simp [ha d]

/-- The symmetric functions on the darts. -/
private noncomputable def symmetric : Submodule ℝ (EuclideanSpace ℝ D) where
  carrier := {θ | ∀ d, θ (M.α d) = θ d}
  zero_mem' := by simp
  add_mem' {a b} ha hb d := by simp [ha d, hb d]
  smul_mem' c a ha d := by simp [ha d]

private theorem sum_α [Fintype D] (f : D → ℝ) : ∑ d, f (M.α d) = ∑ d, f d :=
  Equiv.sum_comp (⟨M.α, M.α, M.αα, M.αα⟩ : Equiv.Perm D) f

/-- The antisymmetric functions have half the dimension of all functions on the darts. -/
private theorem finrank_antisymm [Fintype D] : 2 * finrank ℝ (antisymm M) = Fintype.card D := by
  classical
  obtain ⟨o⟩ : Nonempty (D ≃ Fin (Fintype.card D)) := ⟨Fintype.equivFin D⟩
  let s : D → ℝ := fun d => if o d < o (M.α d) then 1 else -1
  have hs : ∀ d, s (M.α d) = - s d := by
    intro d
    have hne : o d ≠ o (M.α d) := fun h => M.α_ne d (o.injective h).symm
    simp only [s, M.αα]
    rcases lt_or_gt_of_ne hne with h | h
    · simp [h, h.not_gt]
    · simp [h, h.not_gt]
  have hs2 : ∀ d, s d * s d = 1 := by intro d; simp only [s]; split_ifs <;> norm_num
  let E : EuclideanSpace ℝ D ≃ₗ[ℝ] EuclideanSpace ℝ D :=
    { toFun := fun θ => WithLp.toLp 2 fun d => s d * θ d
      invFun := fun θ => WithLp.toLp 2 fun d => s d * θ d
      map_add' := fun a b => by ext d; simp; ring
      map_smul' := fun c a => by ext d; simp; ring
      left_inv := fun θ => by ext d; simp [← mul_assoc, hs2]
      right_inv := fun θ => by ext d; simp [← mul_assoc, hs2] }
  have hE : (antisymm M).map (E : EuclideanSpace ℝ D →ₗ[ℝ] EuclideanSpace ℝ D) = symmetric M := by
    ext θ
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨η, hη, rfl⟩ d
      have := hη d
      change s (M.α d) * η (M.α d) = s d * η d
      rw [this, hs]; ring
    · intro hθ
      refine ⟨E.symm θ, fun d => ?_, E.apply_symm_apply θ⟩
      change s (M.α d) * θ (M.α d) = - (s d * θ d)
      rw [hθ d, hs]; ring
  have horth : symmetric M = (antisymm M)ᗮ := by
    ext θ
    rw [Submodule.mem_orthogonal]
    constructor
    · intro hθ η hη
      have h1 : (inner ℝ η θ : ℝ) = ∑ d, θ d * η d := by simp [PiLp.inner_apply]
      have h2 := sum_α M (fun d => θ d * η d)
      have h3 : ∑ d, θ (M.α d) * η (M.α d) = -∑ d, θ d * η d := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun d _ => by rw [hθ d, hη d]; ring
      rw [h1]; linarith
    · intro h d
      let η : EuclideanSpace ℝ D := WithLp.toLp 2 fun e => θ e - θ (M.α e)
      have hη : η ∈ antisymm M := fun e => by
        change θ (M.α e) - θ (M.α (M.α e)) = - (θ e - θ (M.α e)); rw [M.αα]; ring
      have h1 := h η hη
      have h2 : (inner ℝ η θ : ℝ) = ∑ d, θ d * (θ d - θ (M.α d)) := by
        simp [PiLp.inner_apply, η]
      have h3 : ∑ d, θ d * (θ d - θ (M.α d)) = ∑ d, (θ d - θ (M.α d)) ^ 2 / 2 := by
        have : ∑ d, θ (M.α d) ^ 2 = ∑ d, θ d ^ 2 := sum_α M (fun d => θ d ^ 2)
        have e1 : ∀ d, (θ d - θ (M.α d)) ^ 2 / 2 = θ d * (θ d - θ (M.α d)) +
          (θ (M.α d) ^ 2 / 2 - θ d ^ 2 / 2) := fun d => by ring
        simp only [e1, sum_add_distrib, sum_sub_distrib, ← sum_div, this]; ring
      rw [h2, h3] at h1
      have := (sum_eq_zero_iff_of_nonneg (fun d _ => by positivity)).1 h1 d (mem_univ d)
      have : (θ d - θ (M.α d)) ^ 2 = 0 := by linarith
      have := pow_eq_zero_iff (two_ne_zero) |>.1 this
      linarith
  have h1 := Submodule.finrank_add_finrank_orthogonal (antisymm M)
  rw [← horth, ← hE, LinearEquiv.finrank_map_eq, finrank_euclideanSpace] at h1
  omega

/-- For a connected map, the differences of vertex functions have dimension one less than the number
of vertices. -/
private theorem finrank_diff [Fintype V] [hD : Nonempty V] (h : Conn M) :
    finrank ℝ (LinearMap.range (diff M)) + 1 = Fintype.card V := by
  classical
  have h1 := LinearMap.finrank_range_add_finrank_ker (diff M)
  have h2 : LinearMap.ker (diff M) = Submodule.span ℝ {fun _ => (1 : ℝ)} := by
    ext f
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hf
      obtain ⟨i0⟩ := hD
      refine ⟨f i0, funext fun i => ?_⟩
      have := h (fun i => f i = f i0) (fun d hd => ?_) i0 i rfl
      · simp [this]
      · have := congrFun (congrArg WithLp.ofLp hf) d
        have : f (M.vt (M.α d)) - f (M.vt d) = 0 := this
        linarith
    · rintro ⟨c, rfl⟩
      ext d; simp [diff]
  rw [h2, finrank_span_singleton (by intro h0; have := congrFun h0 hD.some; simp at this),
    finrank_fintype_fun_eq_card] at h1
  exact h1

private theorem diff_mem (f : V → ℝ) : diff M f ∈ antisymm M := by
  intro d
  change f (M.vt (M.α (M.α d))) - f (M.vt (M.α d)) = - (f (M.vt (M.α d)) - f (M.vt d))
  rw [M.αα]; ring

/-- Summation by parts: the inner product of a difference with an antisymmetric function. -/
private theorem inner_diff [Fintype V] [Fintype D] [DecidableEq V] {θ : EuclideanSpace ℝ D}
    (hθ : θ ∈ antisymm M) (f : V → ℝ) :
    (inner ℝ (diff M f) θ : ℝ) = - 2 * ∑ i, f i * ∑ d with M.vt d = i, θ d := by
  classical
  have h1 : (inner ℝ (diff M f) θ : ℝ) = ∑ d, θ d * (f (M.vt (M.α d)) - f (M.vt d)) := by
    simp [PiLp.inner_apply, diff]
  have h2 : ∑ i, f i * ∑ d with M.vt d = i, θ d = ∑ d, θ d * f (M.vt d) := by
    rw [← sum_fiberwise (g := M.vt)]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun d hd => ?_
    rw [(mem_filter.1 hd).2]; ring
  have h3 : ∑ d, θ d * f (M.vt (M.α d)) = -∑ d, θ d * f (M.vt d) := by
    rw [← sum_α M (fun d => θ d * f (M.vt (M.α d))), ← sum_neg_distrib]
    exact sum_congr rfl fun d _ => by rw [hθ d, M.αα]; ring
  rw [h1, h2]
  simp only [mul_sub, sum_sub_distrib, h3]; ring

/-- An antisymmetric function is orthogonal to all differences exactly if it is conserved at every
vertex. -/
private theorem mem_orth [Fintype D] [DecidableEq V] {θ : EuclideanSpace ℝ D}
    (hθ : θ ∈ antisymm M) :
    θ ∈ (LinearMap.range (diff M))ᗮ ↔ ∀ i, ∑ d with M.vt d = i, θ d = 0 := by
  classical
  have := Finite.of_surjective _ M.vt_surj
  have := Fintype.ofFinite V
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h i
    have := h _ ⟨Pi.single i 1, rfl⟩
    rw [inner_diff M hθ] at this
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true] at this
    linarith
  · rintro h _ ⟨f, rfl⟩
    rw [inner_diff M hθ]; simp [h]

/-- The conserved flows are the differences of face functions. -/
private theorem flow_eq [Fintype D] [DecidableEq V] (hflow : FlowExact M) :
    (LinearMap.range (diff M))ᗮ ⊓ antisymm M = LinearMap.range (diff M.dual) := by
  ext θ
  rw [Submodule.mem_inf]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨g, hg⟩ := hflow (fun d => θ d) h2 ((mem_orth M h2).1 h1)
    refine ⟨fun f => - g f, ?_⟩
    ext d
    change - g (M.fc (M.α d)) - - g (M.fc d) = θ d
    rw [hg d]; ring
  · rintro ⟨g, rfl⟩
    have h2 : diff M.dual g ∈ antisymm M := diff_mem M.dual g
    refine ⟨(mem_orth M h2).2 fun i => ?_, h2⟩
    have key : ∑ d with M.vt d = i, g (M.fc (M.α d)) = ∑ d with M.vt d = i, g (M.fc d) := by
      symm
      refine sum_bij (fun d _ => M.σ d) ?_ (fun _ _ _ _ h => M.σ.injective h) ?_ ?_
      · intro d hd; simp only [mem_filter, mem_univ, true_and] at hd ⊢; rw [M.vt_σ, hd]
      · intro d hd; simp only [mem_filter, mem_univ, true_and] at hd ⊢
        exact ⟨M.σ.symm d, by rw [← M.vt_σ, Equiv.apply_symm_apply, hd], by simp⟩
      · intro d _; rw [M.fc_ασ]
    change ∑ d with M.vt d = i, (g (M.fc (M.α d)) - g (M.fc d)) = 0
    rw [sum_sub_distrib, key, sub_self]

private theorem range_le : LinearMap.range (diff M) ≤ antisymm M := by
  rintro _ ⟨f, rfl⟩; exact diff_mem M f

/-- Euler's formula, with the number of darts for twice the number of edges. -/
private theorem euler [Fintype V] [Fintype F] [Fintype D] [DecidableEq V] [Nonempty V]
    (hflow : FlowExact M) (h : Conn M) :
    Fintype.card D + 4 = 2 * Fintype.card V + 2 * Fintype.card F := by
  have : Nonempty F := by
    obtain ⟨d, -⟩ := M.vt_surj (Classical.arbitrary V)
    exact ⟨M.fc d⟩
  have h1 := Submodule.finrank_add_inf_finrank_orthogonal (range_le M)
  rw [flow_eq M hflow] at h1
  have h2 := finrank_diff M h
  have h3 := finrank_diff M.dual (conn_dual M h)
  have h4 := finrank_antisymm M
  omega

/-- If the conserved flows of a map are differences of face functions, so are those of its dual. -/
private theorem flow_dual [Fintype D] [DecidableEq V] [DecidableEq F]
    (hflow : FlowExact M) : FlowExact M.dual := by
  intro θ hanti hcons
  let t : EuclideanSpace ℝ D := WithLp.toLp 2 θ
  have ht : t ∈ antisymm M := hanti
  have ht' : t ∈ (LinearMap.range (diff M.dual))ᗮ := (mem_orth M.dual ht).2 hcons
  have hsup := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (range_le M)
  rw [flow_eq M hflow] at hsup
  rw [← hsup] at ht
  obtain ⟨a, ⟨f, rfl⟩, b, hb, hab⟩ := Submodule.mem_sup.1 ht
  have hb0 : b = 0 := by
    have h1 := (Submodule.mem_orthogonal _ _).1 ht' b hb
    have h2 : (inner ℝ b (diff M f) : ℝ) = 0 := by
      have : b ∈ (LinearMap.range (diff M))ᗮ ⊓ antisymm M := by rw [flow_eq M hflow]; exact hb
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).1 this.1 _ ⟨f, rfl⟩
    rw [← hab, inner_add_right, h2, zero_add] at h1
    exact inner_self_eq_zero.1 h1
  refine ⟨f, fun d => ?_⟩
  have h1 := congrFun (congrArg WithLp.ofLp hab) d
  rw [hb0, add_zero] at h1
  have h1 : f (M.vt (M.α d)) - f (M.vt d) = θ d := h1
  change θ d = f (M.vt (M.α d)) - f (M.vt (M.α (M.α d)))
  rw [M.αα, ← h1]

end

/-! ### Three-connected maps and their duals -/

section

open Finset Module

variable {V F D : Type*}

/-- The map `M` has genus zero and no vertex of degree at most two, and its graph is the simple
3-connected graph `H`. -/
private structure Polyhedral [Fintype V] [Fintype D] [DecidableEq V] (M : CombMap V F D)
    (H : SimpleGraph V) : Prop where
  flow : FlowExact M
  adj : ∀ i j, H.Adj i j ↔ ∃ d, M.vt d = i ∧ M.vt (M.α d) = j
  three : H.IsVertexConnected 3
  simple : ∀ d e, M.vt d = M.vt e → M.vt (M.α d) = M.vt (M.α e) → d = e
  deg : ∀ d, M.σ (M.σ d) ≠ d

/-- Let `d` and `d'` be different darts at a vertex. Some set of darts at this vertex is entered by
the rotation only after `d` and left only after `d'`. -/
private theorem exists_sector [Finite D] (M : CombMap V F D) {d d' : D} (hv : M.vt d = M.vt d')
    (hne : d ≠ d') :
    ∃ S : Set D, (∀ x ∈ S, M.vt x = M.vt d) ∧ d' ∈ S ∧ d ∉ S ∧ M.σ d ∈ S ∧ M.σ d' ∉ S ∧
      ∀ x, x ≠ d → x ≠ d' → (M.σ x ∈ S ↔ x ∈ S) := by
  classical
  have hex : ∃ n : ℕ, 1 ≤ n ∧ (M.σ ^ n) d = d' := by
    obtain ⟨n, hn⟩ := (M.vt_trans d d' hv).exists_nat_pow_eq
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; exact absurd (by simpa using hn) hne
    · exact ⟨n, h0, hn⟩
  obtain ⟨n, ⟨n1, n2⟩, nmin⟩ : ∃ n : ℕ, (1 ≤ n ∧ (M.σ ^ n) d = d') ∧
      ∀ k, 1 ≤ k → k < n → (M.σ ^ k) d ≠ d' :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k h1 h2 h3 => Nat.find_min hex h2 ⟨h1, h3⟩⟩
  have step : ∀ k, (M.σ ^ (k + 1)) d = M.σ ((M.σ ^ k) d) := fun k => by
    rw [pow_succ', Equiv.Perm.mul_apply]
  have hvt : ∀ k, M.vt ((M.σ ^ k) d) = M.vt d := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [step, M.vt_σ, ih]
  have back : ∀ x k, M.σ x = (M.σ ^ (k + 1)) d → x = (M.σ ^ k) d := fun x k h =>
    M.σ.injective (by rw [h, step])
  refine ⟨{x | ∃ k, 1 ≤ k ∧ k ≤ n ∧ x = (M.σ ^ k) d}, ?_, ⟨n, n1, le_rfl, n2.symm⟩, ?_,
    ⟨1, le_rfl, n1, by simp⟩, ?_, ?_⟩
  · rintro x ⟨k, -, -, rfl⟩; exact hvt k
  · rintro ⟨k, k1, k2, hk⟩
    have h1 : (M.σ ^ (n - k)) d = d' := by
      have : (M.σ ^ n) d = (M.σ ^ (n - k)) ((M.σ ^ k) d) := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel k2]
      rw [← hk, n2] at this
      exact this.symm
    rcases Nat.eq_zero_or_pos (n - k) with h0 | h0
    · rw [h0] at h1; exact hne (by simpa using h1)
    · exact nmin _ h0 (by omega) h1
  · rintro ⟨k, k1, k2, hk⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have := back _ _ hk
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; exact hne (by simpa using this.symm)
    · exact nmin m h0 (by omega) this.symm
  · intro x h1 h2
    constructor
    · rintro ⟨k, k1, k2, hk⟩
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have := back _ _ hk
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; exact absurd (by simpa using this) h1
      · exact ⟨m, h0, by omega, this⟩
    · rintro ⟨k, k1, k2, rfl⟩
      rcases eq_or_lt_of_le k2 with h0 | h0
      · subst h0; exact absurd n2 h2
      · exact ⟨k + 1, by omega, h0, (step k).symm⟩

variable [Fintype V] [Fintype D] [DecidableEq V] {M : CombMap V F D} {H : SimpleGraph V}

private theorem Polyhedral.conn (h : Polyhedral M H) : Conn M := by
  intro P hP i j hi
  obtain ⟨w⟩ := (h.three.connected (by norm_num)).preconnected i j
  induction w with
  | nil => exact hi
  | cons hab _ ih =>
    obtain ⟨d, rfl, rfl⟩ := (h.adj _ _).1 hab
    exact ih (hP d hi)

private theorem Polyhedral.loop (h : Polyhedral M H) (d : D) : M.vt (M.α d) ≠ M.vt d := fun he =>
  H.irrefl ((h.adj _ _).2 ⟨d, rfl, he⟩)

/-- A property that passes along the edges off a set of at most two vertices holds for all vertices
off this set or for none. -/
private theorem Polyhedral.const_off (h : Polyhedral M H) {W : Finset V} (hW : W.card < 3)
    {P : V → Prop} (hP : ∀ d, M.vt d ∉ W → M.vt (M.α d) ∉ W → P (M.vt d) → P (M.vt (M.α d)))
    {i j : V} (hi : i ∉ W) (hj : j ∉ W) (hPi : P i) : P j := by
  obtain ⟨w⟩ := (h.three.2 W hW).preconnected ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩
  have key : ∀ {a b : ((W : Set V)ᶜ : Set V)}, (H.induce ((W : Set V)ᶜ)).Walk a b → P a → P b := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons a c b hab _ ih =>
      intro ha
      obtain ⟨d, h1, h2⟩ := (h.adj _ _).1 hab
      have h1 : M.vt d = a.1 := h1
      have h2 : M.vt (M.α d) = c.1 := h2
      refine ih ?_
      rw [← h2]
      refine hP d ?_ ?_ (by rw [h1]; exact ha)
      · rw [h1]; exact fun h' => a.2 (mem_coe.2 h')
      · rw [h2]; exact fun h' => c.2 (mem_coe.2 h')
  exact key w hPi

/-- If the changes of `χ` under the rotation have sum zero on every face, the function
`χ d - χ (α d)` is a difference of a vertex function. -/
private theorem Polyhedral.curve [DecidableEq F] (h : Polyhedral M H) (χ : D → ℝ)
    (hχ : ∀ f, ∑ x with M.fc x = f, (χ x - χ (M.σ x)) = 0) :
    ∃ g : V → ℝ, ∀ x, χ x - χ (M.α x) = g (M.vt (M.α x)) - g (M.vt x) := by
  obtain ⟨g, hg⟩ := flow_dual M h.flow (fun x => χ x - χ (M.α x))
    (fun x => by change χ (M.α x) - χ (M.α (M.α x)) = _; rw [M.αα]; ring) (fun f => by
      change ∑ x with M.fc x = f, (χ x - χ (M.α x)) = 0
      rw [← hχ f, sum_sub_distrib, sum_sub_distrib, ← M.sum_face f (fun x => χ (M.σ x))]
      simp only [M.σφ])
  refine ⟨g, fun x => ?_⟩
  have := hg x
  change _ = g (M.vt (M.α x)) - g (M.vt (M.α (M.α x))) at this
  rwa [M.αα] at this

/-- A face visits a vertex only once. -/
private theorem Polyhedral.face_once (h : Polyhedral M H) {d d' : D} (hv : M.vt d = M.vt d')
    (hf : M.fc d = M.fc d') : d = d' := by
  classical
  by_contra hne
  obtain ⟨S, s1, s2, s3, s4, s5, s6⟩ := exists_sector M hv hne
  obtain ⟨g, hg⟩ := h.curve (fun x => if x ∈ S then 1 else 0) (fun f => by
    have key : ∀ x, ((if x ∈ S then 1 else 0) - (if M.σ x ∈ S then 1 else 0) : ℝ) =
        (if x = d' then 1 else 0) - (if x = d then 1 else 0) := by
      intro x
      by_cases h1 : x = d
      · subst h1; simp [s3, s4, hne]
      · by_cases h2 : x = d'
        · subst h2; simp [s2, s5, h1]
        · simp [s6 x h1 h2, h1, h2]
    simp only [key, sum_sub_distrib, sum_ite_eq', mem_filter, mem_univ, true_and, hf, sub_self])
  have hS : ∀ x, M.vt x ≠ M.vt d → x ∉ S := fun x hx hxS => hx (s1 x hxS)
  have hc := h.const_off (W := {M.vt d}) (by simp) (P := fun k => g k = g (M.vt (M.α d)))
    (i := M.vt (M.α d)) (j := M.vt (M.α d')) (fun x h1 h2 h3 => by
      have := hg x
      simp only [mem_singleton] at h1 h2
      simp only [hS x h1, hS _ h2, ite_false, sub_self] at this
      linarith) (by simpa using h.loop d) (by rw [hv]; simpa using h.loop d') rfl
  have e1 := hg d
  have e2 := hg d'
  have a1 : M.α d ∉ S := hS _ (h.loop d)
  have a2 : M.α d' ∉ S := hS _ (by rw [hv]; exact h.loop d')
  simp only [s2, s3, a1, a2, ite_true, ite_false] at e1 e2
  rw [← hv] at e2
  linarith

/-- If two different faces share two vertices, one side of each is the edge between these vertices.
-/
private theorem Polyhedral.share (h : Polyhedral M H) {d₁ d₂ e₁ e₂ : D} (hd : M.vt d₁ = M.vt d₂)
    (he : M.vt e₁ = M.vt e₂) (hv : M.vt d₁ ≠ M.vt e₁) (h1 : M.fc d₁ = M.fc e₁)
    (h2 : M.fc d₂ = M.fc e₂) (hf : M.fc d₁ ≠ M.fc d₂) :
    (d₂ = M.σ d₁ ∧ M.vt (M.α d₂) = M.vt e₁) ∨ (d₁ = M.σ d₂ ∧ M.vt (M.α d₁) = M.vt e₁) := by
  classical
  have hdne : d₁ ≠ d₂ := fun h => hf (by rw [h])
  have hene : e₂ ≠ e₁ := fun h => hf (by rw [h1, h2, h])
  obtain ⟨S, s1, s2, s3, s4, s5, s6⟩ := exists_sector M hd hdne
  obtain ⟨T, t1, t2, t3, t4, t5, t6⟩ := exists_sector M he.symm hene
  obtain ⟨g, hg⟩ := h.curve
    (fun x => (if x ∈ S then 1 else 0) + (if x ∈ T then 1 else 0)) (fun f => by
    have key : ∀ x, (((if x ∈ S then 1 else 0) + (if x ∈ T then 1 else 0)) -
        ((if M.σ x ∈ S then 1 else 0) + (if M.σ x ∈ T then 1 else 0)) : ℝ) =
        ((if x = d₂ then 1 else 0) - (if x = d₁ then 1 else 0)) +
        ((if x = e₁ then 1 else 0) - (if x = e₂ then 1 else 0)) := by
      intro x
      have k1 : ((if x ∈ S then 1 else 0) - (if M.σ x ∈ S then 1 else 0) : ℝ) =
          (if x = d₂ then 1 else 0) - (if x = d₁ then 1 else 0) := by
        by_cases b1 : x = d₁
        · subst b1; simp [s3, s4, hdne]
        · by_cases b2 : x = d₂
          · subst b2; simp [s2, s5, b1]
          · simp [s6 x b1 b2, b1, b2]
      have k2 : ((if x ∈ T then 1 else 0) - (if M.σ x ∈ T then 1 else 0) : ℝ) =
          (if x = e₁ then 1 else 0) - (if x = e₂ then 1 else 0) := by
        by_cases b1 : x = e₂
        · subst b1; simp [t3, t4, hene]
        · by_cases b2 : x = e₁
          · subst b2; simp [t2, t5, b1]
          · simp [t6 x b1 b2, b1, b2]
      linarith
    simp only [key, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_filter, mem_univ, true_and,
      h1, h2]
    ring)
  have hS : ∀ x, M.vt x ≠ M.vt d₁ → x ∉ S := fun x hx hxS => hx (s1 x hxS)
  have hT : ∀ x, M.vt x ≠ M.vt e₁ → x ∉ T := fun x hx hxT => hx ((t1 x hxT).trans he.symm)
  have hc : ∀ i j, i ≠ M.vt d₁ → i ≠ M.vt e₁ → j ≠ M.vt d₁ → j ≠ M.vt e₁ → g j = g i :=
    fun i j a1 a2 a3 a4 => h.const_off (W := {M.vt d₁, M.vt e₁})
      (card_le_two.trans_lt (by norm_num)) (P := fun k => g k = g i) (fun x b1 b2 b3 => by
        have := hg x
        simp only [mem_insert, mem_singleton, not_or] at b1 b2
        simp only [hS x b1.1, hS _ b2.1, hT x b1.2, hT _ b2.2, ite_false, sub_self] at this
        linarith) (by simp [a1, a2]) (by simp [a3, a4]) rfl
  -- at the first vertex, the darts on one of the two sides all go to the second vertex
  have hSd : ∀ x, M.vt x = M.vt d₁ → M.vt (M.α x) ≠ M.vt e₁ →
      g (M.vt (M.α x)) = g (M.vt d₁) + if x ∈ S then 1 else 0 := by
    intro x hx hx'
    have := hg x
    have b1 : M.α x ∉ S := hS _ (by rw [← hx]; exact h.loop x)
    have b2 : M.α x ∉ T := hT _ hx'
    have b3 : x ∉ T := hT _ (by rw [hx]; exact hv)
    simp only [b1, b2, b3, ite_false, add_zero] at this
    rw [hx] at this; linarith
  have hside : (∀ x, x ∈ S → M.vt (M.α x) = M.vt e₁) ∨
      (∀ x, M.vt x = M.vt d₁ → x ∉ S → M.vt (M.α x) = M.vt e₁) := by
    by_contra! hcon
    obtain ⟨⟨x, x1, x2⟩, y, y1, y2, y3⟩ := hcon
    have g1 := hSd x (s1 x x1) x2
    have g2 := hSd y y1 y3
    have g3 := hc (M.vt (M.α x)) (M.vt (M.α y)) (by rw [← s1 x x1]; exact h.loop x) x2
      (by rw [← y1]; exact h.loop y) y3
    simp only [x1, y2, ite_true, ite_false] at g1 g2
    linarith
  rcases hside with hs | hs
  · refine Or.inl ⟨h.simple _ _ (by rw [M.vt_σ, hd]) ?_, hs _ s2⟩
    rw [hs _ s2, hs _ s4]
  · refine Or.inr ⟨h.simple _ _ (by rw [M.vt_σ, hd]) ?_, hs _ rfl s3⟩
    rw [hs _ rfl s3, hs _ (by rw [M.vt_σ, hd]) s5]

private theorem Polyhedral.σ_ne (h : Polyhedral M H) (d : D) : M.σ d ≠ d :=
  fun h' => h.deg d (by rw [h', h'])

private theorem Polyhedral.φ_ne (h : Polyhedral M H) (d : D) : M.φ d ≠ d :=
  fun h' => h.loop d (by rw [← M.vt_φ, h'])

/-- No face has only two darts. -/
private theorem Polyhedral.φφ (h : Polyhedral M H) (d : D) : M.φ (M.φ d) ≠ d := by
  intro h0
  have h1 : M.φ d = M.α d := by
    refine h.simple _ _ (M.vt_φ d) ?_
    rw [← M.vt_φ, h0, M.αα]
  have h2 : M.σ (M.α d) = M.α d := by rw [← h1, M.σφ, h1]
  exact h.σ_ne _ h2

/-- The faces on the two sides of a dart are different. -/
private theorem Polyhedral.face_loop (h : Polyhedral M H) (d : D) : M.fc (M.α d) ≠ M.fc d := by
  intro h0
  have h1 : M.φ (M.α d) = d := h.face_once (by rw [M.vt_φ, M.αα]) (by rw [M.fc_φ, h0])
  have h2 := M.σφ (M.α d)
  rw [h1, M.αα] at h2
  exact h.σ_ne d h2

/-- The vertex `i` is on both faces `s` and `t`. -/
private def common (M : CombMap V F D) (s t : F) (i : V) : Prop :=
  (∃ d, M.vt d = i ∧ M.fc d = s) ∧ ∃ d, M.vt d = i ∧ M.fc d = t

/-- Two different faces have at most two common vertices. -/
private theorem Polyhedral.common_le (h : Polyhedral M H) {s t : F} (hst : s ≠ t) {i j k : V}
    (hi : common M s t i) (hj : common M s t j) (hk : common M s t k) : i = j ∨ i = k ∨ j = k := by
  by_contra! hne
  obtain ⟨hij, hik, hjk⟩ := hne
  obtain ⟨⟨d₁, a1, a2⟩, d₂, a3, a4⟩ := hi
  obtain ⟨⟨e₁, b1, b2⟩, e₂, b3, b4⟩ := hj
  obtain ⟨⟨f₁, c1, c2⟩, f₂, c3, c4⟩ := hk
  have s1 := h.share (a1.trans a3.symm) (b1.trans b3.symm) (by rw [a1, b1]; exact hij)
    (a2.trans b2.symm) (a4.trans b4.symm) (by rw [a2, a4]; exact hst)
  have s2 := h.share (a1.trans a3.symm) (c1.trans c3.symm) (by rw [a1, c1]; exact hik)
    (a2.trans c2.symm) (a4.trans c4.symm) (by rw [a2, a4]; exact hst)
  rcases s1 with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rcases s2 with ⟨q1, q2⟩ | ⟨q1, q2⟩
  · exact hjk (by rw [← b1, ← c1, ← p2, ← q2])
  · exact h.deg d₁ (by rw [← p1, ← q1])
  · exact h.deg d₂ (by rw [← p1, ← q1])
  · exact hjk (by rw [← b1, ← c1, ← p2, ← q2])

/-- Two different faces have at most one common edge. -/
private theorem Polyhedral.dual_simple (h : Polyhedral M H) (d e : D) (h1 : M.fc d = M.fc e)
    (h2 : M.fc (M.α d) = M.fc (M.α e)) : d = e := by
  have hst : M.fc d ≠ M.fc (M.α d) := (h.face_loop d).symm
  have c1 : common M (M.fc d) (M.fc (M.α d)) (M.vt d) :=
    ⟨⟨d, rfl, rfl⟩, M.φ (M.α d), by rw [M.vt_φ, M.αα], by rw [M.fc_φ]⟩
  have c2 : common M (M.fc d) (M.fc (M.α d)) (M.vt (M.α d)) :=
    ⟨⟨M.φ d, M.vt_φ d, M.fc_φ d⟩, M.α d, rfl, rfl⟩
  have c3 : common M (M.fc d) (M.fc (M.α d)) (M.vt e) :=
    ⟨⟨e, rfl, h1.symm⟩, M.φ (M.α e), by rw [M.vt_φ, M.αα], by rw [M.fc_φ, h2]⟩
  have c4 : common M (M.fc d) (M.fc (M.α d)) (M.vt (M.α e)) :=
    ⟨⟨M.φ e, M.vt_φ e, by rw [M.fc_φ, h1]⟩, M.α e, rfl, h2.symm⟩
  by_cases h3 : M.vt e = M.vt d
  · exact (h.face_once h3 h1.symm).symm
  exfalso
  have h4 : M.vt e = M.vt (M.α d) := by
    rcases h.common_le hst c1 c2 c3 with h | h' | h'
    · exact absurd h.symm (Polyhedral.loop ‹_› d)
    · exact absurd h'.symm h3
    · exact h'.symm
  have h5 : M.vt (M.α e) = M.vt d := by
    rcases h.common_le hst c1 c2 c4 with h | h' | h'
    · exact absurd h.symm (Polyhedral.loop ‹_› d)
    · exact h'.symm
    · exact absurd (h'.symm.trans h4.symm) (h.loop e)
  have h6 : e = M.φ d := h.face_once (by rw [M.vt_φ, h4]) (by rw [M.fc_φ, h1])
  have h7 : e = M.α d := h.simple _ _ h4 (by rw [h5, M.αα])
  have h8 := M.σφ d
  rw [← h6, ← h7] at h8
  exact h.σ_ne e h8

/-- There are at least three darts at every vertex. -/
private theorem Polyhedral.card_dart (h : Polyhedral M H) :
    3 * Fintype.card V ≤ Fintype.card D := by
  classical
  have h1 : ∀ i, 3 ≤ #{d | M.vt d = i} := by
    intro i
    obtain ⟨d, rfl⟩ := M.vt_surj i
    have : ({d, M.σ d, M.σ (M.σ d)} : Finset D).card = 3 :=
      card_eq_three.2 ⟨_, _, _, (h.σ_ne d).symm, (h.deg d).symm, (h.σ_ne _).symm, rfl⟩
    rw [← this]
    refine card_le_card fun x hx => ?_
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [M.vt_σ]
  rw [← card_univ (α := D), card_eq_sum_card_fiberwise (f := M.vt) (t := univ)
    (fun _ _ => mem_univ _)]
  calc 3 * Fintype.card V = ∑ _i : V, 3 := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
    _ ≤ _ := sum_le_sum fun i _ => h1 i

/-- The graph of the dual map: two faces are adjacent if they share an edge. -/
private def dualGraph (h : Polyhedral M H) : SimpleGraph F where
  Adj f g := ∃ x, M.fc x = f ∧ M.fc (M.α x) = g
  symm := ⟨by rintro _ _ ⟨x, rfl, rfl⟩; exact ⟨M.α x, rfl, by rw [M.αα]⟩⟩
  loopless := ⟨by rintro f ⟨x, h1, h2⟩; exact h.face_loop x (h2.trans h1.symm)⟩

/-- A property that passes between adjacent faces different from `s` and `t` holds for all faces
different from `s` and `t` or for none. -/
private theorem Polyhedral.dual_off (h : Polyhedral M H) {s t : F} (hst : s ≠ t) {Q : F → Prop}
    (hQ : ∀ x, M.fc x ≠ s → M.fc x ≠ t → M.fc (M.α x) ≠ s → M.fc (M.α x) ≠ t →
      Q (M.fc x) → Q (M.fc (M.α x))) {a b : F} (ha : a ≠ s ∧ a ≠ t) (hb : b ≠ s ∧ b ≠ t)
    (hQa : Q a) : Q b := by
  classical
  let W : Finset V := {i | common M s t i}
  have hW : W.card < 3 := by
    by_contra! hcon
    obtain ⟨i, j, k, hi, hj, hk, h1, h2, h3⟩ := two_lt_card_iff.1 hcon
    simp only [W, mem_filter, mem_univ, true_and] at hi hj hk
    rcases h.common_le hst hi hj hk with h | h | h
    exacts [h1 h, h2 h, h3 h]
  -- off `W` all faces at a vertex behave the same
  have star : ∀ d e, M.vt d = M.vt e → M.vt d ∉ W → (M.fc d ≠ s ∧ M.fc d ≠ t) →
      (M.fc e ≠ s ∧ M.fc e ≠ t) → Q (M.fc d) → Q (M.fc e) := by
    intro d e hde hdW hd he hQd
    have hcm : ¬ common M s t (M.vt d) := by simpa [W] using hdW
    refine M.run hde (bad := fun x => M.fc x = s ∨ M.fc x = t) (g := fun x => Q (M.fc x))
      ?_ ?_ (by push Not; exact hd) (by push Not; exact he) hQd
    · intro x y hx hy hx' hy'
      rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy'
      · exact h.face_once (hx.trans hy.symm) (hx'.trans hy'.symm)
      · exact absurd ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ hcm
      · exact absurd ⟨⟨y, hy, hy'⟩, x, hx, hx'⟩ hcm
      · exact h.face_once (hx.trans hy.symm) (hx'.trans hy'.symm)
    · intro x _ h1 h2
      push Not at h1 h2
      have h3 : M.fc (M.α (M.σ x)) = M.fc x := M.fc_ασ x
      constructor
      · intro hq
        have := hQ (M.α (M.σ x)) (by rw [h3]; exact h1.1) (by rw [h3]; exact h1.2)
          (by rw [M.αα]; exact h2.1) (by rw [M.αα]; exact h2.2) (by rw [h3]; exact hq)
        rwa [M.αα] at this
      · intro hq
        have := hQ (M.σ x) h2.1 h2.2 (by rw [h3]; exact h1.1) (by rw [h3]; exact h1.2) hq
        rwa [h3] at this
  -- every face has a vertex off `W`
  have off : ∀ f : F, ∃ d, M.fc d = f ∧ M.vt d ∉ W := by
    intro f
    obtain ⟨d, rfl⟩ := M.fc_surj f
    by_contra! hcon
    have i1 := hcon d rfl
    have i2 := hcon (M.φ d) (M.fc_φ d)
    have i3 := hcon (M.φ (M.φ d)) (by rw [M.fc_φ, M.fc_φ])
    have : 2 < W.card := two_lt_card_iff.2 ⟨_, _, _, i1, i2, i3,
      fun h' => h.φ_ne d (h.face_once h' (M.fc_φ d).symm).symm,
      fun h' => h.φφ d (h.face_once h' (by rw [M.fc_φ, M.fc_φ])).symm,
      fun h' => h.φ_ne (M.φ d) (h.face_once h' (M.fc_φ _).symm).symm⟩
    omega
  obtain ⟨d, rfl, hd⟩ := off a
  obtain ⟨e, rfl, he⟩ := off b
  refine h.const_off hW (P := fun i => ∀ x, M.vt x = i → (M.fc x ≠ s ∧ M.fc x ≠ t) → Q (M.fc x))
    ?_ hd he (fun x hx hx' => star d x hx.symm hd ha hx' hQa) e rfl hb
  intro x h1 h2 h3 y hy hy'
  have hcm : ¬ common M s t (M.vt x) := by simpa [W] using h1
  have hαx : M.vt (M.φ (M.α x)) = M.vt x := by rw [M.vt_φ, M.αα]
  by_cases hs : M.fc x ≠ s ∧ M.fc x ≠ t
  · refine star (M.φ x) y (by rw [M.vt_φ, hy]) (by rwa [M.vt_φ]) (by rwa [M.fc_φ]) hy' ?_
    rw [M.fc_φ]; exact h3 x rfl hs
  · have hs' : M.fc (M.α x) ≠ s ∧ M.fc (M.α x) ≠ t := by
      have hl := h.face_loop x
      rw [not_and_or, not_not, not_not] at hs
      constructor
      · intro h4
        rcases hs with hs | hs
        · exact hl (h4.trans hs.symm)
        · exact hcm ⟨⟨_, hαx, by rw [M.fc_φ, h4]⟩, x, rfl, hs⟩
      · intro h4
        rcases hs with hs | hs
        · exact hcm ⟨⟨x, rfl, hs⟩, _, hαx, by rw [M.fc_φ, h4]⟩
        · exact hl (h4.trans hs.symm)
    refine star (M.α x) y hy.symm h2 hs' hy' ?_
    have := h3 _ hαx (by rwa [M.fc_φ])
    rwa [M.fc_φ] at this

/-- The dual map has the same properties; in particular its graph is 3-connected. -/
private theorem Polyhedral.dual [Fintype F] [DecidableEq F] (h : Polyhedral M H) :
    Polyhedral M.dual (dualGraph h) where
  flow := flow_dual M h.flow
  adj f g := Iff.rfl
  simple := h.dual_simple
  deg := h.φφ
  three := by
    classical
    have hne : Nonempty V := Fintype.card_pos_iff.1 (by have := h.three.1; omega)
    have hE := euler M h.flow h.conn
    have hD := h.card_dart
    have hV := h.three.1
    have hF : 3 < Fintype.card F := by omega
    refine ⟨hF, fun S hS => ?_⟩
    obtain ⟨s, t, hst, hSst⟩ : ∃ s t : F, s ≠ t ∧ S ⊆ {s, t} := by
      obtain ⟨T, hST, hT⟩ := exists_superset_card_eq (s := S) (n := 2) (by omega) (by omega)
      obtain ⟨s, t, hst, rfl⟩ := card_eq_two.1 hT
      exact ⟨s, t, hst, hST⟩
    -- vertices of the dual graph in `{s, t} \ S` are joined to the rest
    have hstep : ∀ f : F, f ∉ S → ∃ g, g ≠ s ∧ g ≠ t ∧ ∃ hg : g ∉ S, ∃ hf : f ∉ S,
        ((dualGraph h).induce ((S : Set F)ᶜ)).Reachable ⟨f, by simpa using hf⟩
        ⟨g, by simpa using hg⟩ := by
      intro f hf
      by_cases h1 : f ≠ s ∧ f ≠ t
      · exact ⟨f, h1.1, h1.2, hf, hf, .refl _⟩
      -- a neighbouring face different from both
      obtain ⟨d, hd⟩ := M.fc_surj f
      obtain ⟨x, hx, hx1, hx2⟩ : ∃ x, M.fc x = f ∧ M.fc (M.α x) ≠ s ∧ M.fc (M.α x) ≠ t := by
        by_contra! hcon
        have key : ∀ x, M.fc x = f → M.fc (M.α x) = s ∨ M.fc (M.α x) = t := fun x hx => by
          by_cases h2 : M.fc (M.α x) = s
          · exact Or.inl h2
          · exact Or.inr (hcon x hx h2)
        have k1 := key d hd
        have k2 := key (M.φ d) (by rw [M.fc_φ, hd])
        have hl1 := h.face_loop d
        have hl2 := h.face_loop (M.φ d)
        rw [M.fc_φ] at hl2
        rw [hd] at hl1 hl2
        have : M.fc (M.α d) = M.fc (M.α (M.φ d)) := by
          rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2
          · rw [k1, k2]
          · rcases not_and_or.1 h1 with h3 | h3 <;> rw [not_not] at h3
            · exact absurd (k1.trans h3.symm) hl1
            · exact absurd (k2.trans h3.symm) hl2
          · rcases not_and_or.1 h1 with h3 | h3 <;> rw [not_not] at h3
            · exact absurd (k2.trans h3.symm) hl2
            · exact absurd (k1.trans h3.symm) hl1
          · rw [k1, k2]
        exact h.φ_ne d (h.dual_simple d (M.φ d) (M.fc_φ d).symm this).symm
      have hg : M.fc (M.α x) ∉ S := fun h' => by
        have := hSst h'
        simp only [mem_insert, mem_singleton] at this
        rcases this with h3 | h3
        exacts [hx1 h3, hx2 h3]
      refine ⟨_, hx1, hx2, hg, hf, SimpleGraph.Adj.reachable ?_⟩
      exact ⟨x, hx, rfl⟩
    have hoff : ∀ g : F, g ≠ s → g ≠ t → g ∉ S := fun g h1 h2 h' => by
      have := hSst h'
      simp only [mem_insert, mem_singleton] at this
      rcases this with h3 | h3
      exacts [h1 h3, h2 h3]
    have : Nonempty ((S : Set F)ᶜ : Set F) := by
      obtain ⟨g, hg⟩ : ∃ g, g ∉ S := by
        by_contra! hcon
        have := card_le_card (fun x _ => hcon x : (univ : Finset F) ⊆ S)
        rw [card_univ] at this; omega
      exact ⟨⟨g, by simpa using hg⟩⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨a', a1, a2, a3, a4, a5⟩ := hstep a.1 (fun h' => a.2 (mem_coe.2 h'))
    obtain ⟨b', b1, b2, b3, b4, b5⟩ := hstep b.1 (fun h' => b.2 (mem_coe.2 h'))
    refine a5.trans (SimpleGraph.Reachable.trans ?_ b5.symm)
    have := h.dual_off hst (Q := fun g => ∃ hg : g ∉ S,
      ((dualGraph h).induce ((S : Set F)ᶜ)).Reachable ⟨a', by simpa using a3⟩
      ⟨g, by simpa using hg⟩)
      ?_ ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨a3, .refl _⟩
    · exact this.2
    · rintro x x1 x2 x3 x4 ⟨hg, hr⟩
      refine ⟨hoff _ x3 x4, hr.trans (SimpleGraph.Adj.reachable ?_)⟩
      exact ⟨x, rfl, rfl⟩

end

/-! ### The polytope of a polar pair -/

section

open Finset Module

variable {V F D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
  {M : CombMap V F D} {H : SimpleGraph V}

/-- A vector orthogonal to three independent vectors of `ℝ³` vanishes. -/
private theorem eq_zero_of_dot {a b c r p q w : Fin 3 → ℝ} (ha : r ⬝ᵥ a = 0) (hb : r ⬝ᵥ b = 0)
    (hc : r ⬝ᵥ c = 0) (h1 : w ⬝ᵥ a = 1) (h2 : p ⬝ᵥ a = 0) (h3 : q ⬝ᵥ a = 0) (h4 : p ⬝ᵥ b = 0)
    (h5 : q ⬝ᵥ b ≠ 0) (h6 : p ⬝ᵥ c ≠ 0) (h7 : q ⬝ᵥ c = 0) : r = 0 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![a, b, c]
  have hA : A.det ≠ 0 := by
    intro hdet
    obtain ⟨v, hv, hv'⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
    have key : ∀ x : Fin 3 → ℝ, v 0 * (x ⬝ᵥ a) + v 1 * (x ⬝ᵥ b) + v 2 * (x ⬝ᵥ c) = 0 := by
      intro x
      have : Matrix.vecMul v A ⬝ᵥ x = 0 := by rw [hv', zero_dotProduct]
      rw [← this]
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, A]; ring
    have k1 := key p
    have k2 := key q
    have k3 := key w
    rw [h2, h4] at k1
    rw [h3, h7] at k2
    have v2 : v 2 = 0 := by simpa [h6] using k1
    have v1 : v 1 = 0 := by simpa [h5] using k2
    rw [v1, v2, h1] at k3
    refine hv (funext fun i => ?_)
    fin_cases i
    · simpa using k3
    · exact v1
    · exact v2
  refine Matrix.eq_zero_of_mulVec_eq_zero hA ?_
  ext i; fin_cases i
  · simpa [A, Matrix.mulVec, dotProduct_comm] using ha
  · simpa [A, Matrix.mulVec, dotProduct_comm] using hb
  · simpa [A, Matrix.mulVec, dotProduct_comm] using hc

/-- A point in the convex hull of a finite family is a combination of it with nonnegative weights.
-/
private theorem weights_of_mem {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    {T : Finset ι} {f : ι → E} {x : E} (hx : x ∈ convexHull ℝ (f '' (T : Set ι))) :
    ∃ μ : ι → ℝ, (∀ d, 0 ≤ μ d) ∧ (∀ d ∉ T, μ d = 0) ∧ x = ∑ d, μ d • f d := by
  classical
  refine convexHull_min (t := {x | ∃ μ : ι → ℝ, (∀ d, 0 ≤ μ d) ∧ (∀ d ∉ T, μ d = 0) ∧
    x = ∑ d, μ d • f d}) ?_ ?_ hx
  · rintro _ ⟨d, hd, rfl⟩
    refine ⟨Pi.single d 1, fun e => ?_, fun e he => ?_, ?_⟩
    · by_cases h : e = d
      · subst h; simp
      · simp [h]
    · exact Pi.single_eq_of_ne (by rintro rfl; exact he (mem_coe.1 hd)) _
    · simp [Pi.single_apply, ite_smul]
  · rintro _ ⟨μ, m1, m2, rfl⟩ _ ⟨ν, n1, n2, rfl⟩ a b ha hb hab
    refine ⟨fun d => a * μ d + b * ν d, fun d => ?_, fun d hd => ?_, ?_⟩
    · exact add_nonneg (mul_nonneg ha (m1 d)) (mul_nonneg hb (n1 d))
    · simp [m2 d hd, n2 d hd]
    · simp only [smul_sum, add_smul, sum_add_distrib, mul_smul]

variable {U : V → Fin 3 → ℝ} {W : F → Fin 3 → ℝ}

/-- The face of `σ d` does not contain the head of `d`. -/
private theorem face_next (h : Polyhedral M H) (d e : D) (he : M.vt e = M.vt (M.α d)) :
    M.fc e ≠ M.fc (M.σ d) := by
  intro hf
  have hl := h.loop d
  have hne : M.fc d ≠ M.fc (M.σ d) := fun h' => h.σ_ne d (h.face_once (M.vt_σ d) h'.symm)
  rcases h.share (d₁ := d) (d₂ := M.σ d) (e₁ := M.φ d) (e₂ := e) (M.vt_σ d).symm
    (by rw [M.vt_φ, he]) (by rw [M.vt_φ]; exact hl.symm) (M.fc_φ d).symm hf.symm hne with
    ⟨-, h2⟩ | ⟨h1, -⟩
  · rw [M.vt_φ] at h2
    exact h.σ_ne d (h.simple _ _ (M.vt_σ d) h2)
  · exact h.deg d h1.symm

/-- The face of `σ⁻¹ d` does not contain the head of `σ d`. -/
private theorem face_prev (h : Polyhedral M H) (d e : D) (he : M.vt e = M.vt (M.α (M.σ d))) :
    M.fc e ≠ M.fc (M.σ.symm d) := by
  intro hf
  have hs : M.vt (M.σ.symm d) = M.vt d := M.vt_σ' d
  have hne : M.fc (M.σ.symm d) ≠ M.fc d := fun h' => by
    have := h.face_once hs h'
    rw [Equiv.symm_apply_eq] at this
    exact h.σ_ne d this.symm
  have hv : M.vt (M.σ.symm d) ≠ M.vt e := by
    rw [hs, he, ← M.vt_σ d]; exact (h.loop _).symm
  rcases h.share (d₁ := M.σ.symm d) (d₂ := d) (e₁ := e) (e₂ := M.α (M.σ d)) hs
    he hv hf.symm (M.fc_ασ d).symm hne with ⟨-, h2⟩ | ⟨h1, -⟩
  · rw [he] at h2
    exact h.σ_ne d (h.simple _ _ (M.vt_σ d) h2.symm)
  · refine h.deg (M.σ.symm d) ?_
    rw [Equiv.apply_symm_apply, ← h1]

/-- A functional that is positive at a vertex and maximal there among all vertices is a nonnegative
combination of the vectors of the faces at this vertex. -/
private theorem normal_cone (h : Polyhedral M H)
    (hUW : ∀ i f, W f ⬝ᵥ U i ≤ 1 ∧ (W f ⬝ᵥ U i = 1 ↔ ∃ d, M.vt d = i ∧ M.fc d = f)) (i : V)
    (l : Fin 3 → ℝ) (hl : ∀ k, l ⬝ᵥ U k ≤ l ⬝ᵥ U i) (hpos : 0 < l ⬝ᵥ U i) :
    ∃ μ : D → ℝ, (∀ d, 0 ≤ μ d) ∧ (∀ d, M.vt d ≠ i → μ d = 0) ∧ l = ∑ d, μ d • W (M.fc d) := by
  classical
  set m := l ⬝ᵥ U i with hm
  set y : Fin 3 → ℝ := m⁻¹ • l with hy
  have hyU : ∀ k, y ⬝ᵥ U k ≤ 1 := fun k => by
    rw [hy, smul_dotProduct, smul_eq_mul, inv_mul_le_one₀ hpos]; exact hl k
  have hyi : y ⬝ᵥ U i = 1 := by
    rw [hy, smul_dotProduct, smul_eq_mul, ← hm, inv_mul_cancel₀ hpos.ne']
  let T : Finset D := {d | M.vt d = i}
  have hK : y ∈ convexHull ℝ ((T.image fun d => W (M.fc d) : Finset (Fin 3 → ℝ)) :
      Set (Fin 3 → ℝ)) := by
    by_contra hcon
    have hcl : IsClosed (convexHull ℝ ((T.image fun d => W (M.fc d) : Finset (Fin 3 → ℝ)) :
        Set (Fin 3 → ℝ))) := ((finite_toSet _).isCompact_convexHull ℝ).isClosed
    obtain ⟨φ, u, h1, h2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hcl hcon
    obtain ⟨d0, hd0⟩ := M.vt_surj i
    obtain ⟨d, hd, hmax⟩ := exists_max_image T (fun d => φ (W (M.fc d))) ⟨d0, by simp [T, hd0]⟩
    simp only [T, mem_filter, mem_univ, true_and] at hd hmax
    have hs : M.vt (M.σ.symm d) = i := by rw [M.vt_σ', hd]
    set w := W (M.fc d) with hw
    set p := W (M.fc (M.σ.symm d)) - w with hp
    set q := W (M.fc (M.σ d)) - w with hq
    set a := U (M.vt (M.α d)) with ha
    set b := U (M.vt (M.α (M.σ d))) with hb
    -- incidences
    have on : ∀ {f k}, (∃ d, M.vt d = k ∧ M.fc d = f) → W f ⬝ᵥ U k = 1 := fun h => (hUW _ _).2.2 h
    have off : ∀ {f k}, (∀ e, M.vt e = k → M.fc e ≠ f) → W f ⬝ᵥ U k < 1 := fun {f k} h' =>
      lt_of_le_of_ne (hUW k f).1 fun h'' => by
        obtain ⟨e, e1, e2⟩ := (hUW k f).2.1 h''; exact h' e e1 e2
    have w1 : w ⬝ᵥ U i = 1 := on ⟨d, hd, rfl⟩
    have w2 : w ⬝ᵥ a = 1 := on ⟨M.φ d, M.vt_φ d, M.fc_φ d⟩
    have w3 : w ⬝ᵥ b = 1 := on ⟨M.α (M.σ d), rfl, M.fc_ασ d⟩
    have p1 : p ⬝ᵥ U i = 0 := by rw [hp, sub_dotProduct, w1, on ⟨_, hs, rfl⟩, sub_self]
    have q1 : q ⬝ᵥ U i = 0 := by
      rw [hq, sub_dotProduct, w1, on ⟨M.σ d, by rw [M.vt_σ, hd], rfl⟩, sub_self]
    have p2 : p ⬝ᵥ a = 0 := by
      rw [hp, sub_dotProduct, w2, on ⟨M.α d, rfl, ?_⟩, sub_self]
      have := M.fc_ασ (M.σ.symm d); rwa [Equiv.apply_symm_apply] at this
    have q2 : q ⬝ᵥ b = 0 := by
      rw [hq, sub_dotProduct, w3, on ⟨M.φ (M.σ d), M.vt_φ _, M.fc_φ _⟩, sub_self]
    have q3 : q ⬝ᵥ a < 0 := by
      rw [hq, sub_dotProduct, w2, sub_neg]
      exact off fun e he => face_next h d e he
    have p3 : p ⬝ᵥ b < 0 := by
      rw [hp, sub_dotProduct, w3, sub_neg]
      exact off fun e he => face_prev h d e he
    set e := y - w with he
    have e1 : e ⬝ᵥ U i = 0 := by rw [he, sub_dotProduct, hyi, w1, sub_self]
    have e2 : e ⬝ᵥ a ≤ 0 := by rw [he, sub_dotProduct, w2, sub_nonpos]; exact hyU _
    have e3 : e ⬝ᵥ b ≤ 0 := by rw [he, sub_dotProduct, w3, sub_nonpos]; exact hyU _
    have hr : e - ((e ⬝ᵥ b / (p ⬝ᵥ b)) • p + (e ⬝ᵥ a / (q ⬝ᵥ a)) • q) = 0 := by
      refine eq_zero_of_dot (a := U i) (b := a) (c := b) (w := w) (p := p) (q := q)
        ?_ ?_ ?_ w1 p1 q1 p2 q3.ne p3.ne q2
      · simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul, e1, p1, q1]; ring
      · simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul, p2]
        rw [div_mul_cancel₀ _ q3.ne]; ring
      · simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul, q2]
        rw [div_mul_cancel₀ _ p3.ne]; ring
    have hφp : φ p ≤ 0 := by
      rw [hp, map_sub, sub_nonpos]; exact hmax _ hs
    have hφq : φ q ≤ 0 := by
      rw [hq, map_sub, sub_nonpos]; exact hmax _ (by rw [M.vt_σ, hd])
    have hφe : φ e ≤ 0 := by
      rw [sub_eq_zero.1 hr, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have c1 := mul_nonpos_of_nonneg_of_nonpos (div_nonneg_of_nonpos e3 p3.le) hφp
      have c2 := mul_nonpos_of_nonneg_of_nonpos (div_nonneg_of_nonpos e2 q3.le) hφq
      linarith
    have h3 := h1 w (subset_convexHull ℝ _ (mem_coe.2 (mem_image.2 ⟨d, by simp [T, hd], rfl⟩)))
    rw [he, map_sub] at hφe
    linarith
  -- read off the weights
  rw [Finset.coe_image] at hK
  obtain ⟨μ, h1, h2, h3⟩ := weights_of_mem hK
  refine ⟨fun d => m * μ d, fun d => mul_nonneg hpos.le (h1 d), fun d hd => ?_, ?_⟩
  · simp only [h2 d (by simpa [T] using hd), mul_zero]
  · simp only [mul_smul, ← smul_sum]
    rw [← h3, hy, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- A polar pair for the dual map is a polar pair for the map after exchanging points and vectors.
-/
private theorem PolarPair.of_dual (h : Polyhedral M H) (hp : PolarPair M.dual) : PolarPair M := by
  classical
  have := Finite.of_surjective _ M.fc_surj
  have := Fintype.ofFinite F
  obtain ⟨U, W, hUW, hU⟩ := hp
  refine ⟨W, U, fun i f => ⟨by rw [dotProduct_comm]; exact (hUW f i).1, ?_⟩, fun x hx => ?_⟩
  · rw [dotProduct_comm, (hUW f i).2]
    constructor
    · rintro ⟨d, h1, h2⟩
      exact ⟨M.φ d, by rw [M.vt_φ]; exact h2, by rw [M.fc_φ]; exact h1⟩
    · rintro ⟨d, h1, h2⟩
      refine ⟨M.φ.symm d, ?_, ?_⟩
      · change M.fc _ = f
        rw [M.fc_φ', h2]
      · change M.vt (M.α _) = i
        rw [M.vt_αφ', h1]
  · by_contra hne
    have hF : Nonempty F := by
      by_contra hF
      rw [not_nonempty_iff] at hF
      exact hne (hU x (fun i => (hF.false i).elim))
    obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => x ⬝ᵥ U i) (univ_nonempty (α := F))
    have hpos : 0 < x ⬝ᵥ U i := by
      by_contra! h0
      exact hne (hU x fun k => (hi k (mem_univ k)).trans h0)
    obtain ⟨μ, m1, -, m3⟩ := normal_cone h.dual hUW i x (fun k => hi k (mem_univ k)) hpos
    have h1 : x ⬝ᵥ x ≤ 0 := by
      nth_rewrite 1 [m3]
      rw [sum_dotProduct]
      refine sum_nonpos fun d _ => ?_
      rw [smul_dotProduct, smul_eq_mul, dotProduct_comm]
      exact mul_nonpos_of_nonneg_of_nonpos (m1 d) (hx _)
    exact hne (dotProduct_self_eq_zero.1
      (le_antisymm h1 (sum_nonneg fun i _ => mul_self_nonneg (x i))))

open MathlibExt.Geometry.Polytope in
/-- The points of a polar pair span a 3-polytope whose graph is the graph of the map. -/
private theorem PolarPair.exists_polytope (h : Polyhedral M H) (hp : PolarPair M) :
    ∃ s : Finset (EuclideanSpace ℝ (Fin 3)),
      (interior (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))).Nonempty ∧
        Nonempty (H ≃g graph s) := by
  classical
  obtain ⟨U, W, hUW, hU⟩ := hp
  let P : V → EuclideanSpace ℝ (Fin 3) := fun i => WithLp.toLp 2 (U i)
  let s : Finset (EuclideanSpace ℝ (Fin 3)) := univ.image P
  let L : (Fin 3 → ℝ) → StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := fun l =>
    innerSL ℝ (WithLp.toLp 2 l)
  have hL : ∀ l i, L l (P i) = l ⬝ᵥ U i := by
    intro l i
    change inner ℝ (WithLp.toLp 2 l) (WithLp.toLp 2 (U i)) = _
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]; simp
  have hLs : ∀ φ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)), ∃ l, (∀ i, φ (P i) = l ⬝ᵥ U i) ∧
      (l = 0 → φ = 0) := by
    intro φ
    have key : ∀ x, φ x = (fun k => φ (EuclideanSpace.single k 1)) ⬝ᵥ x.ofLp := by
      intro x
      have : x = ∑ k, x k • EuclideanSpace.single k (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [this, map_sum]
      simp [dotProduct, mul_comm]
    refine ⟨fun k => φ (EuclideanSpace.single k 1), fun i => key _, fun h0 => ?_⟩
    ext x
    rw [key, h0, zero_dotProduct]; rfl
  have hs : ∀ y ∈ s, ∃ i, P i = y := fun y hy => by simpa [s] using hy
  have hPs : ∀ i, P i ∈ s := fun i => mem_image_of_mem _ (mem_univ i)
  have on : ∀ {f k}, (∃ d, M.vt d = k ∧ M.fc d = f) → W f ⬝ᵥ U k = 1 := fun h => (hUW _ _).2.2 h
  -- a vertex is determined by the faces at it
  have hsep : ∀ i k, i ≠ k → ∃ d, M.vt d = i ∧ W (M.fc d) ⬝ᵥ U k < 1 := by
    intro i k hik
    by_contra! hcon
    obtain ⟨d, rfl⟩ := M.vt_surj i
    have hinc : ∀ e, M.vt e = M.vt d → ∃ d', M.vt d' = k ∧ M.fc d' = M.fc e := fun e he =>
      (hUW _ _).2.1 (le_antisymm (hUW _ _).1 (hcon e he))
    have key : ∀ x, M.vt x = M.vt d → M.vt (M.α (M.σ x)) = k := by
      intro x hx
      obtain ⟨e₁, a1, a2⟩ := hinc x hx
      obtain ⟨e₂, b1, b2⟩ := hinc (M.σ x) (by rw [M.vt_σ, hx])
      rcases h.share (d₁ := x) (d₂ := M.σ x) (e₁ := e₁) (e₂ := e₂) (M.vt_σ x).symm
        (a1.trans b1.symm) (by rw [hx, a1]; exact hik) a2.symm b2.symm
        (fun h' => h.σ_ne x (h.face_once (M.vt_σ x) h'.symm)) with ⟨-, h2⟩ | ⟨h1, -⟩
      · rw [h2, a1]
      · exact absurd h1.symm (h.deg x)
    have k1 := key d rfl
    have k2 := key (M.σ d) (M.vt_σ d)
    exact h.σ_ne (M.σ d) (h.simple _ _ (M.vt_σ _) (k2.trans k1.symm))
  have hPinj : Function.Injective P := by
    intro i k hik
    by_contra hne
    obtain ⟨d, hd, hd'⟩ := hsep i k hne
    have hU' : U i = U k := congrArg WithLp.ofLp hik
    rw [← hU', on ⟨d, hd, rfl⟩] at hd'
    exact lt_irrefl _ hd'
  -- the points are vertices
  have hext : ∀ i, P i ∈ (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))).extremePoints ℝ := by
    intro i
    let l : Fin 3 → ℝ := ∑ d with M.vt d = i, W (M.fc d)
    have hl : ∀ k, l ⬝ᵥ U k = ∑ d with M.vt d = i, W (M.fc d) ⬝ᵥ U k := fun k =>
      sum_dotProduct _ _ _
    have hexp := isExposed_convexHull_of_forall_le s {P i} (L l) (l ⬝ᵥ U i) ?_ ?_ ?_
    · rw [convexHull_singleton] at hexp
      exact isExtreme_singleton.1 hexp.isExtreme
    · intro y hy
      obtain ⟨k, rfl⟩ := hs y hy
      rw [hL, hl, hl]
      refine sum_le_sum fun d hd => ?_
      rw [on ⟨d, (mem_filter.1 hd).2, rfl⟩]; exact (hUW _ _).1
    · rintro y rfl; exact ⟨hPs i, hL _ _⟩
    · intro y hy hy'
      obtain ⟨k, rfl⟩ := hs y hy
      rw [hL, hl, hl] at hy'
      by_contra hne
      obtain ⟨d, hd, hd'⟩ := hsep i k (fun h' => hne (by rw [h']; rfl))
      refine absurd hy' (sum_lt_sum (fun d hd => ?_) ⟨d, by simp [hd], ?_⟩).ne
      · rw [on ⟨d, (mem_filter.1 hd).2, rfl⟩]; exact (hUW _ _).1
      · rw [on ⟨d, hd, rfl⟩]; exact hd'
  have hverts : ∀ y ∈ (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))).extremePoints ℝ,
      ∃ i, P i = y := fun y hy => hs y (mem_coe.1 (extremePoints_convexHull_subset hy))
  -- edges
  have hedge : ∀ i j, i ≠ j → (H.Adj i j ↔ IsExposed ℝ
      (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) (segment ℝ (P i) (P j))) := by
    intro i j hij
    constructor
    · intro hadj
      obtain ⟨x, rfl, rfl⟩ := (h.adj _ _).1 hadj
      have i1 : W (M.fc x) ⬝ᵥ U (M.vt x) = 1 := on ⟨x, rfl, rfl⟩
      have i2 : W (M.fc x) ⬝ᵥ U (M.vt (M.α x)) = 1 := on ⟨M.φ x, M.vt_φ x, M.fc_φ x⟩
      have i3 : W (M.fc (M.α x)) ⬝ᵥ U (M.vt x) = 1 :=
        on ⟨M.φ (M.α x), by rw [M.vt_φ, M.αα], M.fc_φ _⟩
      have i4 : W (M.fc (M.α x)) ⬝ᵥ U (M.vt (M.α x)) = 1 := on ⟨M.α x, rfl, rfl⟩
      rw [← convexHull_pair]
      refine isExposed_convexHull_of_forall_le s {P _, P _} (L (W (M.fc x) + W (M.fc (M.α x)))) 2
        ?_ ?_ ?_
      · intro y hy
        obtain ⟨k, rfl⟩ := hs y hy
        rw [hL, add_dotProduct]
        linarith [(hUW k (M.fc x)).1, (hUW k (M.fc (M.α x))).1]
      · rintro y (rfl | rfl)
        · exact ⟨hPs _, by rw [hL, add_dotProduct, i1, i3]; norm_num⟩
        · exact ⟨hPs _, by rw [hL, add_dotProduct, i2, i4]; norm_num⟩
      · intro y hy hy'
        obtain ⟨k, rfl⟩ := hs y hy
        rw [hL, add_dotProduct] at hy'
        have k1 := (hUW k (M.fc x)).1
        have k2 := (hUW k (M.fc (M.α x))).1
        have c1 : common M (M.fc x) (M.fc (M.α x)) k :=
          ⟨(hUW k _).2.1 (by linarith), (hUW k _).2.1 (by linarith)⟩
        have c2 : common M (M.fc x) (M.fc (M.α x)) (M.vt x) := ⟨(hUW _ _).2.1 i1, (hUW _ _).2.1 i3⟩
        have c3 : common M (M.fc x) (M.fc (M.α x)) (M.vt (M.α x)) :=
          ⟨(hUW _ _).2.1 i2, (hUW _ _).2.1 i4⟩
        rcases h.common_le (h.face_loop x).symm c2 c3 c1 with h' | h' | h'
        · exact absurd h' hij
        · exact Or.inl (by rw [h'])
        · exact Or.inr (by rw [h']; rfl)
    · intro hexp
      obtain ⟨φ, hφ⟩ := hexp ⟨P i, left_mem_segment ℝ _ _⟩
      obtain ⟨l, hl, -⟩ := hLs φ
      have hi : P i ∈ segment ℝ (P i) (P j) := left_mem_segment ℝ _ _
      have hj : P j ∈ segment ℝ (P i) (P j) := right_mem_segment ℝ _ _
      have hin : ∀ k, P k ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) := fun k =>
        subset_convexHull ℝ _ (mem_coe.2 (hPs k))
      have m1 : ∀ k, l ⬝ᵥ U k ≤ l ⬝ᵥ U i := fun k => by
        rw [hφ] at hi; rw [← hl, ← hl]; exact hi.2 _ (hin k)
      have m2 : l ⬝ᵥ U j = l ⬝ᵥ U i := le_antisymm (m1 j) (by
        rw [hφ] at hj; rw [← hl, ← hl]; exact hj.2 _ (hin i))
      have m3 : ∀ k, l ⬝ᵥ U k = l ⬝ᵥ U i → k = i ∨ k = j := by
        intro k hk
        have hmem : P k ∈ segment ℝ (P i) (P j) := by
          rw [hφ] at hi ⊢
          refine ⟨hin k, fun y hy => ?_⟩
          rw [hl k, hk, ← hl i]; exact hi.2 y hy
        rcases eq_or_ne k i with h1 | h1
        · exact Or.inl h1
        rcases eq_or_ne k j with h2 | h2
        · exact Or.inr h2
        have := (mem_extremePoints_iff_forall_segment.1 (hext k)).2 _ (hin i) _ (hin j) hmem
        rcases this with h' | h'
        · exact absurd (hPinj h').symm h1
        · exact absurd (hPinj h').symm h2
      have hpos : 0 < l ⬝ᵥ U i := by
        by_contra! h0
        have hl0 := hU l fun k => (m1 k).trans h0
        obtain ⟨k, hk1, hk2⟩ : ∃ k, k ≠ i ∧ k ≠ j := by
          by_contra! hcon
          have : (univ : Finset V) ⊆ {i, j} := fun k _ => by
            simp only [mem_insert, mem_singleton]
            by_cases hk : k = i
            · exact Or.inl hk
            · exact Or.inr (hcon k hk)
          have := (card_le_card this).trans card_le_two
          have hV := h.three.1
          rw [card_univ] at this; omega
        rcases m3 k (by simp [hl0]) with h' | h'
        exacts [hk1 h', hk2 h']
      obtain ⟨μ, n1, n2, n3⟩ := normal_cone h hUW i l m1 hpos
      -- the faces with a positive weight contain both vertices
      have hval : ∀ k, l ⬝ᵥ U k = ∑ d, μ d * (W (M.fc d) ⬝ᵥ U k) := by
        intro k
        conv_lhs => rw [n3]
        rw [sum_dotProduct]
        exact sum_congr rfl fun d _ => by rw [smul_dotProduct, smul_eq_mul]
      have hvi : l ⬝ᵥ U i = ∑ d, μ d := by
        rw [hval]
        refine sum_congr rfl fun d _ => ?_
        by_cases hd : M.vt d = i
        · rw [on ⟨d, hd, rfl⟩, mul_one]
        · rw [n2 d hd, zero_mul]
      have hboth : ∀ k, l ⬝ᵥ U k = l ⬝ᵥ U i → ∀ d, 0 < μ d → ∃ e, M.vt e = k ∧ M.fc e = M.fc d := by
        intro k hk d hd
        rw [hvi, hval] at hk
        have hz : ∑ d, (μ d - μ d * (W (M.fc d) ⬝ᵥ U k)) = 0 := by
          rw [sum_sub_distrib, hk, sub_self]
        have := (sum_eq_zero_iff_of_nonneg (fun d _ => sub_nonneg.2
          (mul_le_of_le_one_right (n1 d) (hUW _ _).1))).1 hz d (mem_univ d)
        refine (hUW _ _).2.1 ?_
        have h3 : μ d * (1 - W (M.fc d) ⬝ᵥ U k) = 0 := by linarith
        linarith [(mul_eq_zero.1 h3).resolve_left hd.ne']
      have hex : ∃ d, 0 < μ d := by
        by_contra! hcon
        rw [hvi] at hpos
        exact absurd hpos (not_lt.2 (sum_nonpos fun d _ => hcon d))
      obtain ⟨d, hd⟩ := hex
      have hdi : M.vt d = i := by by_contra h'; exact hd.ne' (n2 d h')
      obtain ⟨d', hd', hne⟩ : ∃ d', 0 < μ d' ∧ d' ≠ d := by
        by_contra! hcon
        -- otherwise the functional is constant on a whole face
        have hall : ∀ k, (∃ e, M.vt e = k ∧ M.fc e = M.fc d) → k = i ∨ k = j := by
          intro k hk
          refine m3 k ?_
          rw [hvi, hval]
          refine sum_congr rfl fun e _ => ?_
          rcases (n1 e).eq_or_lt with h0 | h0
          · rw [← h0, zero_mul]
          · rw [hcon e h0, on hk, mul_one]
        have a1 := hall _ ⟨d, rfl, rfl⟩
        have a2 := hall _ ⟨M.φ d, rfl, M.fc_φ d⟩
        have a3 := hall _ ⟨M.φ (M.φ d), rfl, by rw [M.fc_φ, M.fc_φ]⟩
        have b1 : M.vt (M.φ d) ≠ M.vt d := fun h' => h.φ_ne d (h.face_once h' (M.fc_φ d))
        have b2 : M.vt (M.φ (M.φ d)) ≠ M.vt d := fun h' =>
          h.φφ d (h.face_once h' (by rw [M.fc_φ, M.fc_φ]))
        have b3 : M.vt (M.φ (M.φ d)) ≠ M.vt (M.φ d) := fun h' =>
          h.φ_ne (M.φ d) (h.face_once h' (M.fc_φ _))
        rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> rcases a3 with a3 | a3 <;>
          first
            | exact b1 (a2.trans a1.symm)
            | exact b2 (a3.trans a1.symm)
            | exact b3 (a3.trans a2.symm)
      have hdi' : M.vt d' = i := by by_contra h'; exact hd'.ne' (n2 d' h')
      obtain ⟨e, e1, e2⟩ := hboth j m2 d hd
      obtain ⟨e', e1', e2'⟩ := hboth j m2 d' hd'
      rcases h.share (d₁ := d) (d₂ := d') (e₁ := e) (e₂ := e') (hdi.trans hdi'.symm)
        (e1.trans e1'.symm) (by rw [hdi, e1]; exact hij) e2.symm e2'.symm
        (fun h' => hne (h.face_once (hdi'.trans hdi.symm) h'.symm)) with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact (h.adj _ _).2 ⟨d', hdi', h2.trans e1⟩
      · exact (h.adj _ _).2 ⟨d, hdi, h2.trans e1⟩
  refine ⟨s, ?_, ⟨⟨Equiv.ofBijective (fun i => ⟨P i, hext i⟩) ⟨fun i j hij => ?_, ?_⟩, ?_⟩⟩⟩
  · -- the points span the space
    rw [interior_convexHull_nonempty_iff_affineSpan_eq_top]
    by_contra hne
    have hsne : (s : Set (EuclideanSpace ℝ (Fin 3))).Nonempty := by
      have : Nonempty V := Fintype.card_pos_iff.1 (by have := h.three.1; omega)
      exact ⟨P this.some, mem_coe.2 (hPs _)⟩
    have hdir : (affineSpan ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))).direction ≠ ⊤ := fun h' =>
      hne ((AffineSubspace.direction_eq_top_iff_of_nonempty
        ((affineSpan_nonempty ℝ).2 hsne)).1 h')
    obtain ⟨φ, hφ, hφ'⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hdir)
    obtain ⟨l, hl, hl'⟩ := hLs φ.toContinuousLinearMap
    have hconst : ∀ i j, l ⬝ᵥ U i = l ⬝ᵥ U j := by
      intro i j
      rw [← hl, ← hl, ← sub_eq_zero, ← map_sub]
      have : P i - P j ∈ (affineSpan ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))).direction :=
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (mem_coe.2 (hPs i)))
          (subset_affineSpan ℝ _ (mem_coe.2 (hPs j)))
      exact hφ' this
    obtain ⟨y, hy⟩ := hsne
    obtain ⟨i0, -⟩ := hs y hy
    have hl0 : l = 0 := by
      rcases le_total (l ⬝ᵥ U i0) 0 with h0 | h0
      · exact hU l fun i => (hconst i i0).trans_le h0
      · have := hU (-l) fun i => by rw [neg_dotProduct, hconst i i0]; linarith
        simpa using this
    exact hφ (LinearMap.ext fun x => congrArg (fun ψ : StrongDual ℝ _ => ψ x) (hl' hl0))
  · exact hPinj (congrArg Subtype.val hij)
  · rintro ⟨y, hy⟩
    obtain ⟨i, rfl⟩ := hverts y hy
    exact ⟨i, rfl⟩
  · intro i j
    change (_ ≠ _ ∧ IsExposed ℝ _ (segment ℝ (P i) (P j))) ↔ H.Adj i j
    constructor
    · rintro ⟨h1, h2⟩
      exact (hedge i j (fun h' => h1 (by rw [h']))).2 h2
    · intro h1
      exact ⟨fun h' => h1.ne (hPinj (congrArg Subtype.val h')), (hedge i j h1.ne).1 h1⟩

end

/-! ### From planar 3-connected graphs to polytopes -/

section

open Finset MetaMathlibExt.FiveColor MathlibExt.Geometry.Polytope

/-- A map with a triangular face has a polar pair. -/
private theorem Polyhedral.polar_of_tri {V F D : Type*} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq F] {M : CombMap V F D} {H : SimpleGraph V} (h : Polyhedral M H)
    {f : F} (hf : #{d | M.fc d = f} = 3) : PolarPair M := by
  classical
  have := Finite.of_surjective _ M.fc_surj
  have := Fintype.ofFinite F
  have hV := h.three.1
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨d, rfl⟩ := M.fc_surj f
  have h3 : M.φ (M.φ (M.φ d)) = d := by
    have hc : ({d, M.φ d, M.φ (M.φ d)} : Finset D).card = 3 :=
      card_eq_three.2 ⟨_, _, _, (h.φ_ne d).symm, (h.φφ d).symm, (h.φ_ne _).symm, rfl⟩
    have heq : ({d, M.φ d, M.φ (M.φ d)} : Finset D) = ({x | M.fc x = M.fc d} : Finset D) := by
      refine eq_of_subset_of_card_le (fun x hx => ?_) (by rw [hc, hf])
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [M.fc_φ]
    have hm : M.φ (M.φ (M.φ d)) ∈ ({d, M.φ d, M.φ (M.φ d)} : Finset D) := by
      rw [heq]; simp [M.fc_φ]
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with hm | hm | hm
    · exact hm
    · exact absurd hm (h.φφ _)
    · exact absurd hm (h.φ_ne _)
  let S : OuterTriangle M :=
    { euler := euler M h.flow h.conn
      loop := h.loop
      simple := h.simple
      deg := h.deg
      conn := h.conn
      da := d
      db := M.φ d
      dc := M.φ (M.φ d)
      hab := rfl
      hbc := rfl
      hca := h3
      ab := fun h' => h.φ_ne d (h.face_once h' (M.fc_φ d).symm).symm
      bc := fun h' => h.φ_ne _ (h.face_once h' (M.fc_φ _).symm).symm
      ca := fun h' => h.φφ d (h.face_once h' (by rw [M.fc_φ, M.fc_φ])) }
  obtain ⟨P⟩ := exists_placement (S := S) h.three (fun i j hij => (h.adj i j).1 hij)
  exact P.polar h.flow hV

/-- The vertices of a 3-connected graph have degree at least three. -/
private theorem three_le_degree {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsVertexConnected 3) (v : V) : 3 ≤ G.degree v := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by have := hG.1; omega)
  have h := SimpleGraph.whitney_connectivity_inequalities G 3
  exact (h.2 (h.1 hG)).trans (G.minDegree_le_degree v)

/-- A planar 3-connected graph is the graph of a 3-polytope. By Euler's formula, the map of a
drawing or its dual has a triangular face. -/
private theorem forward {V : Type*} [Fintype V] (G : SimpleGraph V) (hP : G.IsPlanar)
    (hG : G.IsVertexConnected 3) : ∃ s : Finset (EuclideanSpace ℝ (Fin 3)),
      (interior (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))).Nonempty ∧
        Nonempty (G ≃g graph s) := by
  classical
  have hV := hG.1
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨Dr⟩ := drawing_of_planar hP
  have hfib : ∀ v, 3 ≤ #{d : G.Dart | d.fst = v} := fun v => by
    rw [G.dart_fst_fiber_card_eq_degree]; exact three_le_degree hG v
  have hdeg : ∀ v : V, ∃ d : G.Dart, d.fst = v := fun v => by
    obtain ⟨d, hd⟩ := card_pos.1 (lt_of_lt_of_le (by norm_num) (hfib v))
    exact ⟨d, (mem_filter.1 hd).2⟩
  let M := drawMap Dr hdeg
  have hgood : Polyhedral M G :=
    { flow := drawMap_flow Dr hdeg
      adj := fun i j => ⟨fun h => ⟨⟨(i, j), h⟩, rfl, rfl⟩, by rintro ⟨d, rfl, rfl⟩; exact d.adj⟩
      three := hG
      simple := fun d e h1 h2 => SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
      deg := fun d hd => by
        have h1 := hfib d.fst
        have h2 : ({x : G.Dart | x.fst = d.fst} : Finset G.Dart) ⊆ {d, M.σ d} := by
          intro x hx
          have hx : M.vt d = M.vt x := (mem_filter.1 hx).2.symm
          have := cyc_ind (P := fun x => x = d ∨ x = M.σ d) (σ := M.σ) (fun x hx => ?_)
            (M.vt_trans d x hx) (Or.inl rfl)
          · simpa using this
          · rcases hx with rfl | rfl
            · exact Or.inr rfl
            · exact Or.inl hd
        have h3 := (card_le_card h2).trans card_le_two
        omega }
  let : Fintype (Quotient (Equiv.Perm.SameCycle.setoid (rotφ Dr))) := Fintype.ofFinite _
  refine PolarPair.exists_polytope hgood ?_
  have hE := euler M hgood.flow hgood.conn
  by_cases htri : ∃ f, #{d | M.fc d = f} = 3
  · obtain ⟨f, hf⟩ := htri
    exact hgood.polar_of_tri hf
  -- otherwise there is a vertex of degree three
  obtain ⟨v, hv⟩ : ∃ v, #{d | M.vt d = v} = 3 := by
    by_contra! hcon
    push Not at htri
    have hv4 : ∀ v, 4 ≤ #{d | M.vt d = v} := fun v => by
      have h1 : 3 ≤ #{d | M.vt d = v} := hfib v
      have h2 := hcon v
      omega
    have hf4 : ∀ f, 4 ≤ #{d | M.fc d = f} := fun f => by
      have h1 : 3 ≤ #{d | M.fc d = f} := by
        obtain ⟨d, rfl⟩ := M.fc_surj f
        have hc : ({d, M.φ d, M.φ (M.φ d)} : Finset G.Dart).card = 3 :=
          card_eq_three.2 ⟨_, _, _, (hgood.φ_ne d).symm, (hgood.φφ d).symm, (hgood.φ_ne _).symm,
            rfl⟩
        rw [← hc]
        refine card_le_card fun x hx => ?_
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp [M.fc_φ]
      have h2 := htri f
      omega
    have h1 : 4 * Fintype.card V ≤ Fintype.card G.Dart := by
      rw [← card_univ (α := G.Dart), card_eq_sum_card_fiberwise (f := M.vt) (t := univ)
        (fun _ _ => mem_univ _)]
      calc 4 * Fintype.card V = ∑ _i : V, 4 := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun i _ => hv4 i
    have h2 : 4 * Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid (rotφ Dr))) ≤
        Fintype.card G.Dart := by
      rw [← card_univ (α := G.Dart), card_eq_sum_card_fiberwise (f := M.fc) (t := univ)
        (fun _ _ => mem_univ _)]
      calc 4 * Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid (rotφ Dr))) =
          ∑ _i : Quotient (Equiv.Perm.SameCycle.setoid (rotφ Dr)), 4 := by
            rw [sum_const, card_univ, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun i _ => hf4 i
    omega
  refine PolarPair.of_dual hgood (hgood.dual.polar_of_tri (f := v) ?_)
  rw [← hv]
  refine card_bij (fun d _ => M.α d) (fun d hd => ?_) (fun a _ b _ hab => ?_) (fun d hd => ?_)
  · have : M.vt (M.α d) = v := (mem_filter.1 hd).2
    simpa using this
  · rw [← M.αα a, hab, M.αα]
  · refine ⟨M.α d, ?_, M.αα d⟩
    have : M.vt d = v := (mem_filter.1 hd).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    change M.vt (M.α (M.α d)) = v
    rw [M.αα, this]

end

/-! ### From polytopes to planar 3-connected graphs -/

section

open Set Filter Topology Module MathlibExt.Geometry.Polytope

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Let `A` be a compact set in `ℝ³` with an interior point, and let finitely many functionals `l i`
be at most `c i` on `A`, each with equality only on a segment. Then some point off `A` satisfies
`l i x < c i` for all `i`. -/
private theorem exists_beneath {I : Type*} [Finite I] {A : Set E3} (hA : IsCompact A)
    (hint : (interior A).Nonempty) (a b : I → E3) (l : I → StrongDual ℝ E3) (c : I → ℝ)
    (hl : ∀ i, ∀ y ∈ A, l i y ≤ c i) (hl' : ∀ i, ∀ y ∈ A, l i y = c i → y ∈ segment ℝ (a i) (b i)) :
    ∃ x, x ∉ A ∧ ∀ i, l i x < c i := by
  classical
  obtain ⟨o, ho⟩ := hint
  -- a direction off the planes through `o` and an edge
  let p : Option I → Submodule ℝ E3 := fun i => i.elim ⊥ fun i =>
    Submodule.span ℝ {a i - o, b i - o}
  have hfin : finrank ℝ E3 = 3 := by simp
  have hp : ∀ i, p i ≠ ⊤ := by
    rintro (_ | i) h
    · have h1 : finrank ℝ (⊤ : Submodule ℝ E3) = 0 := by rw [← h]; exact finrank_bot ℝ E3
      rw [finrank_top, hfin] at h1; norm_num at h1
    · have h1 : finrank ℝ (Submodule.span ℝ {a i - o, b i - o} : Submodule ℝ E3) ≤ 2 := by
        have := finrank_span_finset_le_card (R := ℝ) ({a i - o, b i - o} : Finset E3)
        rw [Finset.coe_pair] at this
        exact this.trans Finset.card_le_two
      have h2 : (Submodule.span ℝ {a i - o, b i - o} : Submodule ℝ E3) = ⊤ := h
      rw [h2, finrank_top, hfin] at h1; norm_num at h1
  obtain ⟨d, hd⟩ : ∃ d, ∀ i, d ∉ p i := by
    by_contra! hcon
    obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := p)
      (eq_univ_of_forall fun x => by
        obtain ⟨i, hi⟩ := hcon x
        exact mem_iUnion.2 ⟨i, hi⟩)
    exact hp i hi
  have hd0 : d ≠ 0 := fun h => hd none (by simp [p, h])
  -- the exit point of the ray
  let T : Set ℝ := {t | o + t • d ∈ A}
  have hcont : Continuous fun t : ℝ => o + t • d := by fun_prop
  have hTcl : IsClosed T := hA.isClosed.preimage hcont
  obtain ⟨R, hR⟩ := hA.isBounded.subset_closedBall 0
  have hTc : IsCompact T := by
    refine (isCompact_Icc (a := -((R + ‖o‖) / ‖d‖)) (b := (R + ‖o‖) / ‖d‖)).of_isClosed_subset
      hTcl ?_
    intro t ht
    have h1 := hR ht
    rw [mem_closedBall_zero_iff] at h1
    have h2 : |t| * ‖d‖ ≤ R + ‖o‖ := by
      have : ‖t • d‖ ≤ ‖o + t • d‖ + ‖o‖ := by
        have := norm_sub_le (o + t • d) o; rwa [add_sub_cancel_left] at this
      rw [norm_smul, Real.norm_eq_abs] at this
      linarith
    exact abs_le.1 ((le_div_iff₀ (norm_pos_iff.2 hd0)).2 h2)
  have hT0 : ∀ᶠ t : ℝ in 𝓝 0, t ∈ T := by
    have : ∀ᶠ y in 𝓝 o, y ∈ A := mem_interior_iff_mem_nhds.1 ho
    have h1 : Tendsto (fun t : ℝ => o + t • d) (𝓝 0) (𝓝 o) := by
      have := hcont.tendsto 0; simpa using this
    exact h1.eventually this
  obtain ⟨m, hm, hmax⟩ := hTc.exists_isGreatest ⟨0, hT0.self_of_nhds⟩
  have hmpos : 0 < m := by
    obtain ⟨t, ht, ht'⟩ := ((eventually_nhdsWithin_of_eventually_nhds hT0).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact lt_of_lt_of_le ht' (hmax ht)
  have hlm : ∀ i, l i (o + m • d) < c i := by
    intro i
    refine lt_of_le_of_ne (hl i _ hm) fun h => ?_
    have h1 := hl' i _ hm h
    refine hd (some i) ?_
    change d ∈ Submodule.span ℝ {a i - o, b i - o}
    obtain ⟨u, v, hu, hv, huv, h2⟩ := h1
    have h3 : m • d = u • (a i - o) + v • (b i - o) := by
      have : o = u • o + v • o := by rw [← add_smul, huv, one_smul]
      rw [smul_sub, smul_sub, sub_add_sub_comm, h2, ← this, add_sub_cancel_left]
    have h4 : d = m⁻¹ • (u • (a i - o) + v • (b i - o)) := by
      rw [← h3, smul_smul, inv_mul_cancel₀ hmpos.ne', one_smul]
    rw [h4]
    refine Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_)
      (Submodule.smul_mem _ _ ?_))
    · exact Submodule.subset_span (mem_insert _ _)
    · exact Submodule.subset_span (mem_insert_of_mem _ rfl)
  have hev : ∀ᶠ t in 𝓝[>] m, ∀ i, l i (o + t • d) < c i := by
    refine eventually_nhdsWithin_of_eventually_nhds (eventually_all.2 fun i => ?_)
    exact ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (hlm i)
  obtain ⟨t, h1, h2⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨o + t • d, fun h => absurd (hmax h) (not_le.2 h2), h1⟩

/-- The graph of a 3-polytope is planar if every vertex has a neighbour: the central projection of
the edges from a suitable point outside the polytope is a drawing. -/
private theorem graph_planar (s : Finset E3)
    (hint : (interior (convexHull ℝ (s : Set E3))).Nonempty) (hnb : ∀ v, ∃ w, (graph s).Adj v w) :
    (graph s).IsPlanar := by
  classical
  have hX := extremePoints_finite s
  set A := convexHull ℝ (s : Set E3) with hA
  have hAc : IsCompact A := s.finite_toSet.isCompact_convexHull ℝ
  have hAcv : Convex ℝ A := convex_convexHull ℝ _
  have : Finite (A.extremePoints ℝ) := hX
  let I := {p : A.extremePoints ℝ × A.extremePoints ℝ // (graph s).Adj p.1 p.2}
  have hex : ∀ p : I, ∃ l : StrongDual ℝ E3, segment ℝ (p.1.1 : E3) p.1.2 =
      {x ∈ A | ∀ y ∈ A, l y ≤ l x} :=
    fun p => p.2.2 ⟨_, left_mem_segment ℝ _ _⟩
  choose l hl using hex
  have hle : ∀ p : I, ∀ y ∈ A, l p y ≤ l p p.1.1 := fun p => by
    have h : (p.1.1 : E3) ∈ segment ℝ (p.1.1 : E3) p.1.2 := left_mem_segment ℝ _ _
    rw [hl p] at h; exact h.2
  have heq : ∀ p : I, ∀ y ∈ A, l p y = l p p.1.1 → y ∈ segment ℝ (p.1.1 : E3) p.1.2 := by
    intro p y hy h
    rw [hl p]
    exact ⟨hy, fun z hz => by rw [h]; exact hle p z hz⟩
  have hmem : ∀ p : I, ∀ y ∈ segment ℝ (p.1.1 : E3) p.1.2, y ∈ A ∧ l p y = l p p.1.1 := by
    intro p y hy
    rw [hl p] at hy
    exact ⟨hy.1, le_antisymm (hle p y hy.1) (hy.2 _ p.1.1.2.1)⟩
  obtain ⟨x, hxA, hx⟩ := exists_beneath hAc hint (fun p : I => (p.1.1 : E3)) (fun p => p.1.2) l
    (fun p => l p p.1.1) hle heq
  -- the central projection from `x`
  obtain ⟨f, u, hf1, hf2⟩ := geometric_hahn_banach_closed_point hAcv hAc.isClosed hxA
  have hh : ∀ y ∈ A, 0 < f x - f y := fun y hy => by linarith [hf1 y hy]
  have hfne : f ≠ 0 := by
    rintro rfl
    obtain ⟨o, ho⟩ := hint
    have := hf1 o (interior_subset ho)
    simp only [zero_apply] at this hf2; linarith
  obtain ⟨n, hn⟩ : ∃ n, f n = 1 := by
    obtain ⟨n, hn⟩ : ∃ n, f n ≠ 0 := by
      by_contra! h; exact hfne (ContinuousLinearMap.ext h)
    exact ⟨(f n)⁻¹ • n, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hn]⟩
  have hker : finrank ℝ (LinearMap.ker (f : E3 →ₗ[ℝ] ℝ)) = 2 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (f : E3 →ₗ[ℝ] ℝ)
    have h2 : LinearMap.range (f : E3 →ₗ[ℝ] ℝ) = ⊤ :=
      LinearMap.range_eq_top.2 fun r => ⟨r • n, by simp [hn]⟩
    rw [h2, finrank_top, finrank_self] at h1
    have h3 : finrank ℝ E3 = 3 := by simp
    omega
  let ψ : LinearMap.ker (f : E3 →ₗ[ℝ] ℝ) ≃ₗ[ℝ] ℝ × ℝ :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hker]; simp)
  let pr : E3 →ₗ[ℝ] LinearMap.ker (f : E3 →ₗ[ℝ] ℝ) :=
    LinearMap.codRestrict _ (LinearMap.id - (f : E3 →ₗ[ℝ] ℝ).smulRight n) fun y => by
      simp [hn]
  let g : E3 →ₗ[ℝ] ℝ × ℝ := (ψ : _ →ₗ[ℝ] _).comp pr
  have hg : ∀ y y', f y = f y' → g y = g y' → y = y' := by
    intro y y' h1 h2
    have h3 : pr y = pr y' := ψ.injective h2
    have h4 : y - f y • n = y' - f y' • n := congrArg Subtype.val h3
    rw [h1] at h4; exact sub_left_injective h4
  let P : E3 → ℝ × ℝ := fun y => (f x - f y)⁻¹ • g (y - x)
  -- two points with the same projection are collinear with `x`
  have hcol : ∀ y ∈ A, ∀ y' ∈ A, P y = P y' → y - x = ((f x - f y) / (f x - f y')) • (y' - x) := by
    intro y hy y' hy' h
    have h1 := (hh y hy).ne'
    have h2 := (hh y' hy').ne'
    refine hg _ _ ?_ ?_
    · rw [map_smul, map_sub, map_sub, smul_eq_mul]; field_simp; ring
    · rw [map_smul, div_eq_mul_inv, mul_smul]
      change _ = (f x - f y) • P y'
      rw [← h, smul_smul, mul_inv_cancel₀ h1, one_smul]
  have hinj : ∀ (p q : I), ∀ y ∈ segment ℝ (p.1.1 : E3) p.1.2, ∀ y' ∈ segment ℝ (q.1.1 : E3) q.1.2,
      P y = P y' → y = y' := by
    -- a point of an edge is not strictly between `x` and a point of the polytope
    have key : ∀ (p : I), ∀ y ∈ segment ℝ (p.1.1 : E3) p.1.2, ∀ y' ∈ A, ∀ t : ℝ, 0 < t → t < 1 →
        y - x = t • (y' - x) → False := by
      intro p y hy y' hy' t ht ht' h
      obtain ⟨-, h1⟩ := hmem p y hy
      have h2 := hle p y' hy'
      have h3 := hx p
      have h4 : l p y - l p x = t * (l p y' - l p x) := by
        rw [← map_sub, ← map_sub, h, map_smul, smul_eq_mul]
      nlinarith
    intro p q y hy y' hy' h
    have hyA := (hmem p y hy).1
    have hyA' := (hmem q y' hy').1
    have h1 := hcol y hyA y' hyA' h
    have a1 := hh y hyA
    have a2 := hh y' hyA'
    rcases lt_trichotomy (f x - f y) (f x - f y') with h2 | h2 | h2
    · exact (key p y hy y' hyA' _ (div_pos a1 a2) ((div_lt_one a2).2 h2) h1).elim
    · rw [h2, div_self a2.ne', one_smul] at h1
      exact sub_left_injective h1
    · exact (key q y' hy' y hyA _ (div_pos a2 a1) ((div_lt_one a1).2 h2)
        (hcol y' hyA' y hyA h.symm)).elim
  -- the projection of an edge covers the segment between the projections of its ends
  have hseg : ∀ p : I, ∀ z ∈ SimpleGraph.Segment (P p.1.1) (P p.1.2),
      ∃ y ∈ segment ℝ (p.1.1 : E3) p.1.2, P y = z := by
    rintro p z ⟨t, ht0, ht1, hz1, hz2⟩
    have a1 := hh _ p.1.1.2.1
    have a2 := hh _ p.1.2.2.1
    set a : E3 := p.1.1.1
    set b : E3 := p.1.2.1
    set α := f x - f a with hα
    set β := f x - f b with hβ
    have hD : 0 < t * α + (1 - t) * β := by
      rcases ht0.eq_or_lt with h | h
      · rw [← h]; linarith
      · have := mul_pos h a1
        have := mul_nonneg (sub_nonneg.2 ht1) a2.le
        linarith
    refine ⟨((1 - t) * β / (t * α + (1 - t) * β)) • a + (t * α / (t * α + (1 - t) * β)) • b,
      ⟨_, _, div_nonneg (mul_nonneg (sub_nonneg.2 ht1) a2.le) hD.le,
        div_nonneg (mul_nonneg ht0 a1.le) hD.le, by field_simp; ring, rfl⟩, ?_⟩
    have hz : z = (1 - t) • P a + t • P b := by
      ext
      · rw [hz1]; simp; ring
      · rw [hz2]; simp; ring
    set Dn := t * α + (1 - t) * β with hDn
    have e1 : ((1 - t) * β / Dn) • a + (t * α / Dn) • b - x =
        ((1 - t) * β / Dn) • (a - x) + (t * α / Dn) • (b - x) := by
      have : x = ((1 - t) * β / Dn) • x + (t * α / Dn) • x := by
        rw [← add_smul, ← add_div, add_comm, ← hDn, div_self hD.ne', one_smul]
      nth_rewrite 1 [this]
      module
    have e2 : f x - f (((1 - t) * β / Dn) • a + (t * α / Dn) • b) = α * β / Dn := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h1 : f a = f x - α := by rw [hα]; ring
      have h2 : f b = f x - β := by rw [hβ]; ring
      rw [h1, h2]; field_simp; rw [hDn]; ring
    rw [hz]
    simp only [P]
    rw [e1, e2, map_add, map_smul, map_smul, ← hα, ← hβ, smul_add, smul_smul, smul_smul, smul_smul,
      smul_smul]
    congr 2
    · field_simp
    · field_simp
  refine Or.inr ⟨fun v => P v, ?_, ?_, ?_⟩
  · intro v w hvw
    obtain ⟨v', hv'⟩ := hnb v
    obtain ⟨w', hw'⟩ := hnb w
    exact Subtype.ext (hinj ⟨(v, v'), hv'⟩ ⟨(w, w'), hw'⟩ _ (left_mem_segment ℝ _ _) _
      (left_mem_segment ℝ _ _) hvw)
  · intro v w hvw h
    exact hvw.1 (Subtype.ext (hinj ⟨(v, w), hvw⟩ ⟨(v, w), hvw⟩ _ (left_mem_segment ℝ _ _) _
      (right_mem_segment ℝ _ _) h))
  · intro v w a b hvw hab hne z hz
    obtain ⟨y, hy, rfl⟩ := hseg ⟨(v, w), hvw⟩ z hz.1
    obtain ⟨y', hy', h⟩ := hseg ⟨(a, b), hab⟩ _ hz.2
    have hyy := hinj ⟨(a, b), hab⟩ ⟨(v, w), hvw⟩ _ hy' _ hy h
    subst hyy
    -- an edge is a face, so another edge meets it only in a common vertex
    have key : ∀ (p q : I), ({p.1.1, p.1.2} : Set (A.extremePoints ℝ)) ≠ {q.1.1, q.1.2} →
        ∀ y ∈ segment ℝ (p.1.1 : E3) p.1.2, y ∈ segment ℝ (q.1.1 : E3) q.1.2 →
        y = p.1.1 ∨ y = p.1.2 := by
      intro p q hpq y hyp hyq
      by_contra! hcon
      obtain ⟨t1, t2, h1, h2, h3, rfl⟩ := hyp
      have h1' : 0 < t1 := by
        rcases h1.eq_or_lt with h | h
        · exfalso; rw [← h, zero_add] at h3
          exact hcon.2 (by rw [← h, h3]; simp)
        · exact h
      have h2' : 0 < t2 := by
        rcases h2.eq_or_lt with h | h
        · exfalso; rw [← h, add_zero] at h3
          exact hcon.1 (by rw [← h, h3]; simp)
        · exact h
      have h4 := (hmem q _ hyq).2
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h4
      have h5 := hle q _ p.1.1.2.1
      have h6 := hle q _ p.1.2.2.1
      have h7 : l q p.1.1 = l q q.1.1 := by
        by_contra h
        have h := lt_of_le_of_ne h5 h
        have e1 := mul_lt_mul_of_pos_left h h1'
        have e2 := mul_le_mul_of_nonneg_left h6 h2'.le
        have e3 : t1 * l q q.1.1 + t2 * l q q.1.1 = l q q.1.1 := by rw [← add_mul, h3, one_mul]
        linarith
      have h8 : l q p.1.2 = l q q.1.1 := by
        by_contra h
        have h := lt_of_le_of_ne h6 h
        have e1 := mul_le_mul_of_nonneg_left h5 h1'.le
        have e2 := mul_lt_mul_of_pos_left h h2'
        have e3 : t1 * l q q.1.1 + t2 * l q q.1.1 = l q q.1.1 := by rw [← add_mul, h3, one_mul]
        linarith
      have h9 := heq q _ p.1.1.2.1 h7
      have h10 := heq q _ p.1.2.2.1 h8
      have ends : ∀ v : A.extremePoints ℝ, (v : E3) ∈ segment ℝ (q.1.1 : E3) q.1.2 →
          v = q.1.1 ∨ v = q.1.2 := by
        intro v hv
        have := (mem_extremePoints_iff_forall_segment.1 v.2).2 _ q.1.1.2.1 _ q.1.2.2.1 hv
        rcases this with h | h
        · exact Or.inl (Subtype.ext h.symm)
        · exact Or.inr (Subtype.ext h.symm)
      have hp12 : p.1.1 ≠ p.1.2 := p.2.1
      refine hpq ?_
      rcases ends _ h9 with e1 | e1 <;> rcases ends _ h10 with e2 | e2
      · exact absurd (e1.trans e2.symm) hp12
      · rw [e1, e2]
      · rw [e1, e2, pair_comm]
      · exact absurd (e1.trans e2.symm) hp12
    refine ⟨?_, ?_⟩
    · rcases key ⟨(v, w), hvw⟩ ⟨(a, b), hab⟩ hne _ hy hy' with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h]; rfl)
    · rcases key ⟨(a, b), hab⟩ ⟨(v, w), hvw⟩ hne.symm _ hy' hy with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h]; rfl)

/-- Vertex connectivity is invariant under isomorphism. -/
private theorem connected_of_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} (hH : H.IsVertexConnected k) :
    G.IsVertexConnected k := by
  classical
  refine ⟨by rw [Fintype.card_congr e.toEquiv]; exact hH.1, fun S hS => ?_⟩
  have h1 := hH.2 (S.map e.toEquiv.toEmbedding) (by rwa [Finset.card_map])
  have hmem : ∀ x : W, x ∉ S.map e.toEquiv.toEmbedding → e.symm x ∉ S := fun x hx h =>
    hx (Finset.mem_map.2 ⟨e.symm x, h, e.apply_symm_apply x⟩)
  let φ : H.induce ((S.map e.toEquiv.toEmbedding : Finset W) : Set W)ᶜ →g G.induce (S : Set V)ᶜ :=
    { toFun := fun x => ⟨e.symm x.1, fun h => hmem x.1 (fun h' => x.2 (Finset.mem_coe.2 h'))
        (Finset.mem_coe.1 h)⟩
      map_rel' := fun {x y} hxy => e.symm.map_rel_iff.2 hxy }
  refine h1.map φ fun x => ?_
  refine ⟨⟨e x.1, fun hx => x.2 ?_⟩, Subtype.ext (e.symm_apply_apply x.1)⟩
  obtain ⟨y, hy, hy'⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hx)
  have : y = x.1 := e.toEquiv.injective hy'
  exact Finset.mem_coe.2 (this ▸ hy)

/-- The graph of a 3-polytope is planar and 3-connected. -/
private theorem backward {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Finset E3)
    (hint : (interior (convexHull ℝ (s : Set E3))).Nonempty) (e : G ≃g graph s) :
    G.IsPlanar ∧ G.IsVertexConnected 3 := by
  classical
  let : Fintype ((convexHull ℝ (s : Set E3)).extremePoints ℝ) := (extremePoints_finite s).fintype
  have hs : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hint
  have hdim : dim s = 3 := by
    have h1 := interior_convexHull_nonempty_iff_affineSpan_eq_top.1 hint
    rw [dim, affineSpan_convexHull, h1, AffineSubspace.direction_top, finrank_top]
    simp
  have h3 := MathlibExt.Geometry.Polytope.GraphWanted.balinski s hs hdim
  have hnb : ∀ v, ∃ w, (graph s).Adj v w := by
    intro v
    obtain ⟨w, hw⟩ : ∃ w, w ≠ v := by
      by_contra! hcon
      have := Fintype.card_le_one_iff_subsingleton.2 ⟨fun a b => (hcon a).trans (hcon b).symm⟩
      have := h3.1
      omega
    obtain ⟨p⟩ := (h3.connected (by norm_num)).preconnected v w
    cases p with
    | nil => exact absurd rfl hw
    | @cons _ c _ h _ => exact ⟨c, h⟩
  exact ⟨MetaMathlibExt.FiveColor.planar_of_injective_hom (graph_planar s hint hnb) e.toHom
    e.toEquiv.injective, connected_of_iso e h3⟩

end

end MathlibExt.Geometry.Polytope.Steinitz

namespace MathlibExt.Geometry.Polytope.GraphWanted

/-- **Steinitz's theorem.** A finite simple graph is the graph of a 3-dimensional convex polytope
if and only if it is planar and 3-connected. Here "graph of a 3-polytope" means isomorphic to
`graph s` for a finite set `s` in `ℝ^3` whose convex hull has nonempty interior; planarity is
the existence of a crossing-free straight-line drawing (by Fáry's theorem, equivalent to
planarity); and 3-connectivity includes having at least 4 vertices (E. Steinitz, 1922;
G. M. Ziegler, "Convex polytopes: extremal constructions and f-vector shapes", IAS/Park City
Math. Ser. 14 (2004), Theorem 1.2, arXiv:math/0411400v2). -/
public theorem steinitz {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (G.IsPlanar ∧ G.IsVertexConnected 3) ↔
      ∃ s : Finset (EuclideanSpace ℝ (Fin 3)),
        (interior (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))).Nonempty ∧
          Nonempty (G ≃g graph s) :=
  ⟨fun h => Steinitz.forward G h.1 h.2, fun ⟨s, hs, ⟨e⟩⟩ => Steinitz.backward G s hs e⟩

end MathlibExt.Geometry.Polytope.GraphWanted
