/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MotionIncidences.Intersections
import MathlibExt.Geometry.MotionIncidences.TwoForms
import MathlibExt.Geometry.MotionIncidences.ThreeLines
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Surfaces with many common transversals

Scaling one of two complementary summands maps each common transversal
into itself. If an irreducible surface of degree `d > 2` contains more than
`d²` common transversals, the two-form bound makes its zero set stable
under these maps. A line on the surface missing one summand and distinct
from the other would then sweep out infinitely many lines on a common quadric.
-/

namespace MathlibExt.Geometry.MotionIncidences

local notation "V" => (Fin 4 → ℝ)
local notation "Poly" => MvPolynomial (Fin 4) ℝ

variable {A B L M : Line} {F G : Poly} {d e : ℕ}

/-- An irreducible real form of degree `d` and a nonzero form of lower
degree `e` in four variables have at most `de` common projective lines,
by `common_lines`. -/
public theorem common_lines_of_lt (hF : F.IsHomogeneous d) (hf : Irreducible F)
    (hG : G.IsHomogeneous e) (hg : G ≠ 0) (he : e < d)
    (S : Finset Line) (hs : ∀ L ∈ S, Contains F L ∧ Contains G L) :
    S.card ≤ d * e := by
  refine common_lines hF hG hf.ne_zero hg (hf.isRelPrime_iff_not_dvd.mpr ?_) S hs
  rintro ⟨P, hp⟩
  have hn : P ≠ 0 := fun h => hg (by rw [hp, h, mul_zero])
  have h := hG.totalDegree hg
  rw [hp, MvPolynomial.totalDegree_mul_of_isDomain hf.ne_zero hn,
    hF.totalDegree hf.ne_zero] at h
  omega

private noncomputable def dilate (h : IsCompl A.val B.val) (t : ℝ) : V →ₗ[ℝ] V :=
  LinearMap.id + t • A.val.projection B.val h

private theorem dilate_mem (h : IsCompl A.val B.val) (t : ℝ)
    (ha : ¬Disjoint L.val A.val) (hb : ¬Disjoint L.val B.val) {x : V} (hx : x ∈ L.val) :
    dilate h t x ∈ L.val := by
  obtain ⟨u, hu, v, hv, rfl⟩ := split_transversal h.disjoint ha hb hx
  change u + v + t • A.val.projection B.val h (u + v) ∈ L.val
  rw [map_add, Submodule.projection_apply_of_mem_left h hu.2,
    Submodule.projection_apply_of_mem_right h hv.2, add_zero]
  exact L.val.add_mem (L.val.add_mem hu.1 hv.1) (L.val.smul_mem _ hu.1)

private theorem dilate_eq (h : IsCompl A.val B.val) (hm : Disjoint M.val A.val)
    {s t : ℝ} {x y : V} (hx : x ∈ M.val) (hy : y ∈ M.val)
    (he : dilate h s x = dilate h t y) : x = y := by
  let P := A.val.projection B.val h
  change x + s • P x = y + t • P y at he
  have heq : x - y = t • P y - s • P x := by
    rw [sub_eq_sub_iff_add_eq_add, he, add_comm y]
  apply sub_eq_zero.mp
  apply Submodule.disjoint_def.mp hm _ (M.val.sub_mem hx hy)
  rw [heq]
  exact A.val.sub_mem (A.val.smul_mem _ (Submodule.projection_apply_mem h y))
    (A.val.smul_mem _ (Submodule.projection_apply_mem h x))

private noncomputable def shifted (h : IsCompl A.val B.val) (hm : Disjoint M.val A.val)
    (t : ℝ) : Line :=
  ⟨LinearMap.range ((dilate h t).comp M.val.subtype), by
    refine (LinearMap.finrank_range_of_inj ?_).trans M.property
    exact fun x y he => Subtype.ext (dilate_eq h hm x.property y.property he)⟩

private theorem shifted_injective (h : IsCompl A.val B.val) (hm : Disjoint M.val A.val)
    (hn : M ≠ B) : Function.Injective (shifted h hm) := by
  have hle : ¬M.val ≤ B.val := fun e =>
    hn (Subtype.ext (Submodule.eq_of_le_of_finrank_eq e (M.property.trans B.property.symm)))
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp (show ¬(M.val : Set V) ⊆ B.val from hle)
  intro s t he
  have hy : dilate h s x ∈ (shifted h hm t).val := by rw [← he]; exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨y, e⟩ := hy
  have he' : dilate h t y.val = dilate h s x := e
  rw [dilate_eq h hm y.property hx he'] at he'
  change x + t • A.val.projection B.val h x = x + s • A.val.projection B.val h x at he'
  have hh := sub_eq_zero.mpr (add_left_cancel he'.symm)
  rw [← sub_smul] at hh
  exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_right
    (mt (Submodule.projection_apply_eq_zero_iff h).mp hx'))

private theorem invariant (h : IsCompl A.val B.val) (hF : F.IsHomogeneous d)
    (hf : Irreducible F) (S : Finset Line) (hc : d * d < S.card)
    (hs : ∀ L ∈ S, Contains F L ∧ ¬Disjoint L.val A.val ∧ ¬Disjoint L.val B.val)
    (t : ℝ) : F ∣ pull (dilate h t) F := by
  by_contra hn
  apply hc.not_ge
  refine common_lines hF (homogeneous_pull _ hF) hf.ne_zero
    (fun e => hn (e.symm ▸ dvd_zero _)) (hf.isRelPrime_iff_not_dvd.mpr hn) S ?_
  intro L hl
  obtain ⟨ha, hb, hc⟩ := hs L hl
  refine ⟨ha, fun x hx => ?_⟩
  rw [eval_pull]
  exact ha _ (dilate_mem h t hb hc hx)

private theorem must_meet (h : IsCompl A.val B.val) (hF : F.IsHomogeneous d)
    (hf : Irreducible F) (hd : 2 < d)
    (hs : ∀ t, F ∣ pull (dilate h t) F) (hm : Contains F M) (hn : M ≠ B) :
    ¬Disjoint M.val A.val := by
  classical
  intro hdj
  obtain ⟨Q, hQ, hq, qa, qb, qm⟩ := quadric_through_three A B M
  let f : ℕ → Line := fun t => shifted h hdj t
  have hi : Function.Injective f := fun _ _ e => Nat.cast_injective (shifted_injective h hdj hn e)
  have hc := common_lines_of_lt hF hf hQ hq hd ((Finset.range (d * 2 + 1)).image f)
  rw [Finset.card_image_of_injective _ hi, Finset.card_range] at hc
  refine (Nat.not_succ_le_self _) (hc ?_)
  intro L hl
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hl
  constructor
  · rintro _ ⟨x, rfl⟩
    change MvPolynomial.eval (dilate h t x.val) F = 0
    obtain ⟨R, hR⟩ := hs t
    rw [← eval_pull, hR, map_mul, hm _ x.property, zero_mul]
  · rintro _ ⟨x, rfl⟩
    let u := A.val.projection B.val h x.val
    let v := B.val.projection A.val h.symm x.val
    have he : u + v = x.val := Submodule.projection_add_projection_eq_self h _
    have he' : dilate h t x.val = ((t : ℝ) + 1) • u + v := by
      change x.val + (t : ℝ) • u = _
      rw [add_smul, one_smul, add_assoc, he, add_comm]
    change MvPolynomial.eval (dilate h t x.val) Q = 0
    rw [he', quadratic_eval hQ, qa _ (Submodule.projection_apply_mem h _),
      qb _ (Submodule.projection_apply_mem h.symm _), he, qm _ x.property]
    simp

/-- If a real irreducible surface of degree `d > 2` contains more than `d²`
common transversals of two skew projective lines, every line on the
surface other than the two given lines meets both. -/
public theorem skew_directrices (h : Disjoint A.val B.val) (hF : F.IsHomogeneous d)
    (hf : Irreducible F) (hd : 2 < d)
    (S : Finset Line) (hc : d * d < S.card)
    (hs : ∀ L ∈ S, Contains F L ∧ ¬Disjoint L.val A.val ∧ ¬Disjoint L.val B.val)
    (hm : Contains F M) (hma : M ≠ A) (hmb : M ≠ B) :
    ¬Disjoint M.val A.val ∧ ¬Disjoint M.val B.val := by
  refine ⟨must_meet (complementary h) hF hf hd
    (invariant (complementary h) hF hf S hc hs) hm hmb,
    must_meet (complementary h.symm) hF hf hd
      (invariant (complementary h.symm) hF hf S hc ?_) hm hma⟩
  exact fun L hL => ⟨(hs L hL).1, (hs L hL).2.2, (hs L hL).2.1⟩

end MathlibExt.Geometry.MotionIncidences
