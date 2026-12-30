/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroup.FixedInertia.Cocycles
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod

/-!
# Finite families in a descending chain of subgroups

In a free group, a finite family in the intersection of a descending sequence of
subgroups is fixed by a homomorphism from some term into the intersection.
We lift edge labels by a semidirect product and use `finite_trace` to compare
the resulting path products with the original ones.
-/

namespace FreeGroup.FixedInertia

variable {G I J : Type} [Group G]

-- Index a right coset by the left coset of the inverse. At the identity coset
-- a product of loops in U then reads the product of their labels in order.
private theorem read_labels (a : FreeGroupBasis J G) (U H : Subgroup G)
    (z : J → G ⧸ U → H) :
    ∃ d : G → H, d 1 = 1 ∧ (∀ g j, d (g * a j) = d g * z j (g⁻¹ : G)) ∧
      ∀ x y : U, d (x.val * y.val) = d x * d y := by
  let F : G →* ((G ⧸ U) → H) ⋊[mulAutArrow] G := a.lift fun j => ⟨z j, a j⟩
  have hF (j) : F (a j) = ⟨z j, a j⟩ := by simp [F]
  have he : SemidirectProduct.rightHom.comp F = MonoidHom.id G := by
    apply a.ext_hom
    intro j
    rw [MonoidHom.comp_apply, hF]
    rfl
  let d (g : G) := (F g).left (1 : G)
  have hd (g h : G) : d (g * h) = d g * (F h).left (g⁻¹ : G) := by
    have hg : (F g).right = g := DFunLike.congr_fun he g
    unfold d
    rw [_root_.map_mul, SemidirectProduct.mul_left, hg]
    change _ * (F h).left (↑(g⁻¹ * 1) : G ⧸ U) = _
    rw [mul_one]
  refine ⟨d, by simp [d], fun g j => ?_, fun x y => ?_⟩
  · rw [hd, hF]
  · have hx : (↑(x.val⁻¹) : G ⧸ U) = (1 : G) := QuotientGroup.eq.mpr (by simp)
    rw [hd, hx]

private theorem coset_stage (U : ℕ → Subgroup G) (hU : Antitone U) (S : Finset G) :
    ∃ n, ∀ x y : S, x.val * y.val⁻¹ ∈ U n → x.val * y.val⁻¹ ∈ ⨅ i, U i := by
  classical
  have h (p : ↥S × ↥S) : ∃ n, p.1.val * p.2.val⁻¹ ∈ U n →
      p.1.val * p.2.val⁻¹ ∈ ⨅ i, U i := by
    by_cases he : p.1.val * p.2.val⁻¹ ∈ ⨅ i, U i
    · exact ⟨0, fun _ => he⟩
    obtain ⟨n, hn⟩ := not_forall.mp (mt Subgroup.mem_iInf.mpr he)
    exact ⟨n, fun hm => (hn hm).elim⟩
  choose k hk using h
  exact ⟨Finset.univ.sup k, fun x y hxy =>
    hk (x, y) (hU (Finset.le_sup (f := k) (Finset.mem_univ (x, y))) hxy)⟩

/-- For any descending sequence of subgroups of a group with a free basis and any
finite family in their intersection, some term admits a homomorphism into the
intersection that fixes every member of the family. -/
public theorem finite_retraction [Finite I] (a : FreeGroupBasis J G) (U : ℕ → Subgroup G)
    (hU : Antitone U) (w : I → ↥(⨅ i, U i)) :
    ∃ (n : ℕ) (q : U n →* ↥(⨅ i, U i)),
      ∀ i, q (Subgroup.inclusion (iInf_le U n) (w i)) = w i := by
  classical
  let H := ⨅ i, U i
  obtain ⟨S, hS⟩ := finite_trace a (fun i => (w i).val)
  obtain ⟨n, hn⟩ := coset_stage U hU S
  obtain ⟨r, h1, hr, hc⟩ := right_representatives H
  let p (g : G) : H := ⟨g * (r g)⁻¹, hr g⟩
  have hp (x : H) : p x = x := by
    have hx : r x = 1 := (hc x 1 (by simp)).trans h1
    exact Subtype.ext (by simp [p, hx])
  let c (x : S) : G ⧸ U n := (x.val⁻¹ : G)
  have hrc : Function.FactorsThrough (fun x : S => r x) c := by
    intro x y hxy
    exact hc _ _ (hn x y (by simpa using QuotientGroup.eq.mp hxy))
  let t := Function.extend c (fun x : S => r x) (fun _ => 1)
  let z (j : J) (u : G ⧸ U n) := p (t u * a j)
  obtain ⟨d, hd, he, hm⟩ := read_labels a (U n) H z
  let q : U n →* H := { toFun x := d x, map_one' := hd, map_mul' := hm }
  refine ⟨n, q, fun i => ?_⟩
  -- The indicator of disagreement has zero increments on the trace.
  let e (g : G) : ℝ := if d g = p g then 0 else 1
  have e1 : e 1 = 0 := ite_eq_left (hd.trans (hp 1).symm)
  have step (g) (hg : g ∈ S) (j) : e (g * a j) = e g := by
    have ht : t (g⁻¹ : G) = r g := hrc.extend_apply _ ⟨g, hg⟩
    have hr' : r (g * a j) = r (r g * a j) := hc _ _ (by simpa [mul_assoc] using hr g)
    have hp' : p (g * a j) = p g * p (r g * a j) := by
      apply Subtype.ext
      simp [p, hr', mul_assoc]
    simp only [e, he, hp', z, ht, mul_left_inj]
  obtain ⟨B, hB⟩ := hS ℝ ℝ (fun _ _ => 0)
  have h := hB 0 e e1 (fun g hg j _ => by simp [step g hg j]) i
  have heq : d (w i) = p (w i) := by simpa [e] using h
  exact heq.trans (hp (w i))

end FreeGroup.FixedInertia
