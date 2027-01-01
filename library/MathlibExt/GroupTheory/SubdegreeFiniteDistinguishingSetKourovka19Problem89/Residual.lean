/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.MinimalNormal
import Mathlib.Data.SetLike.Fintype

/-!
# Independent coordinates of a finite group

Each perfect simple quotient of a finite group has a least normal subgroup
mapping onto it. This gives independent control of projections with distinct
kernels and lets detection on the derived subgroup pass to quotients.
-/

namespace DistinguishingSet

open Function Subgroup

variable {G H : Type} [Group G] [Group H] {m : ℕ}

namespace SimpleProjection

/-- The intersection of all normal subgroups mapping onto the target of `p`. -/
@[expose] public def support (p : SimpleProjection G) : Subgroup G :=
  ⨅ (N : Subgroup G) (_ : N.Normal) (_ : N.map p.proj = ⊤), N

private theorem support_le (p : SimpleProjection G) {N : Subgroup G} [hn : N.Normal]
    (h : N.map p.proj = ⊤) : p.support ≤ N :=
  iInf_le_of_le N (iInf_le_of_le hn (iInf_le _ h))

/-- For a simple projection, the intersection of all normal subgroups mapping
onto the target lies in the derived subgroup. -/
public theorem support_le_derived (p : SimpleProjection G) : p.support ≤ commutator G :=
  p.support_le ((map_commutator_of_surjective p.onto).trans p.derived)

/-- Every normal subgroup either lies in the kernel of a simple projection or
contains the intersection of all normal subgroups mapping onto the target. -/
public theorem le_kernel_or_support_le (p : SimpleProjection G) (N : Subgroup G)
    [hn : N.Normal] : N ≤ p.proj.ker ∨ p.support ≤ N := by
  have := hn.map p.proj p.onto
  exact (Normal.eq_bot_or_eq_top (N.map p.proj)).imp
    (Subgroup.map_eq_bot_iff N).mp p.support_le

private theorem kernel_eq (p q : SimpleProjection G) (h : p.proj.ker ≤ q.proj.ker) :
    p.proj.ker = q.proj.ker := by
  have := (show q.proj.ker.Normal from inferInstance).map p.proj p.onto
  rcases Normal.eq_bot_or_eq_top (q.proj.ker.map p.proj) with hk | hk
  · exact le_antisymm h ((Subgroup.map_eq_bot_iff _).mp hk)
  · have ht : q.proj.ker = ⊤ := by rw [← comap_map_eq_self h, hk, comap_top]
    have he := (Subgroup.map_eq_bot_iff q.proj.ker (f := q.proj)).mpr le_rfl
    rw [ht, Subgroup.map_top, q.proj.range_eq_top_of_surjective q.onto] at he
    exact (top_ne_bot he).elim

/-- If two simple projections have distinct kernels, the support of the first
lies in the kernel of the second. -/
public theorem support_le_other (p q : SimpleProjection G) (h : p.proj.ker ≠ q.proj.ker) :
    p.support ≤ q.proj.ker :=
  (p.le_kernel_or_support_le _).resolve_left fun he => h (q.kernel_eq p he).symm

variable [Finite G]

/-- In a finite group, the intersection of all normal subgroups mapping onto
the target of a simple projection still maps onto that target. -/
public theorem map_support (p : SimpleProjection G) : p.support.map p.proj = ⊤ := by
  obtain ⟨L, ⟨hl, hL⟩, hmin⟩ := exists_minimal_of_wellFoundedLT
    (fun N : Subgroup G => N.Normal ∧ N.map p.proj = ⊤)
    ⟨⊤, inferInstance, (Subgroup.map_top _).trans (p.proj.range_eq_top_of_surjective p.onto)⟩
  suffices L ≤ p.support from top_unique (hL.ge.trans (map_mono this))
  refine le_iInf fun N => le_iInf fun hn => le_iInf fun hN => ?_
  have hfull : ⁅L, N⁆.map p.proj = ⊤ := by
    rw [Subgroup.map_commutator, hL, hN]
    exact p.derived
  exact (hmin ⟨inferInstance, hfull⟩ ((commutator_le_inf L N).trans inf_le_left)).trans
    ((commutator_le_inf L N).trans inf_le_right)

/-- In a finite group, prescribe one element per kernel. A subgroup contains
an element matching every prescription modulo those simple projection kernels
whose corresponding supports lie in the subgroup. -/
public theorem prescribe (N : Subgroup G) (w : Subgroup G → G) :
    ∃ x ∈ N, ∀ p : SimpleProjection G, p.support ≤ N → p.proj x = p.proj (w p.proj.ker) := by
  classical
  let _ := Fintype.ofFinite (Subgroup G)
  let s := Finset.univ (α := Subgroup G)
  suffices ∀ t : Finset (Subgroup G), ∃ x ∈ N, ∀ p : SimpleProjection G, p.proj.ker ∈ t →
      p.support ≤ N → p.proj x = p.proj (w p.proj.ker) by
    obtain ⟨x, hx, h⟩ := this s
    exact ⟨x, hx, fun p => h p (Finset.mem_univ _)⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨1, N.one_mem, by simp⟩
  | @insert K t hK ih =>
    obtain ⟨x, hx, h⟩ := ih
    by_cases he : ∃ p : SimpleProjection G, p.proj.ker = K ∧ p.support ≤ N
    · obtain ⟨p, rfl, hp⟩ := he
      have hy : p.proj (w p.proj.ker) * (p.proj x)⁻¹ ∈ p.support.map p.proj := by
        rw [p.map_support]
        exact mem_top _
      obtain ⟨y, hy, heq⟩ := hy
      refine ⟨y * x, N.mul_mem (hp hy) hx, fun q hq hqn => ?_⟩
      rcases Finset.mem_insert.mp hq with hk | hk
      · rw [hk, ← mul_inv_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker, hk,
          MonoidHom.mem_ker, map_mul, map_mul, heq, inv_mul_cancel_right, map_inv, mul_inv_cancel]
      · have hne : p.proj.ker ≠ q.proj.ker := fun he => hK (he.symm ▸ hk)
        have hqy : q.proj y = 1 := p.support_le_other q hne hy
        rw [map_mul, hqy, one_mul, h q hk hqn]
    · refine ⟨x, hx, fun q hq hqn => ?_⟩
      exact h q ((Finset.mem_insert.mp hq).resolve_left fun heq => he ⟨q, heq, hqn⟩) hqn

end SimpleProjection

variable [Finite G]

private theorem detects_image (h : DetectsDerived m G) (f : G →* H) (hf : Surjective f) :
    DetectsDerived m H := by
  intro y hy hall
  have hym := (map_commutator_of_surjective hf).ge hy
  obtain ⟨x, hx, rfl⟩ := hym
  obtain ⟨z, ⟨hz, hz'⟩, hmatch⟩ :=
    SimpleProjection.prescribe (f.ker ⊓ commutator G) (fun _ => x)
  suffices x * z⁻¹ = 1 by rw [mul_inv_eq_one.mp this]; exact hz
  refine h _ ((commutator G).mul_mem hx ((commutator G).inv_mem hz')) fun p hp => ?_
  rw [map_mul, map_inv, mul_inv_eq_one]
  rcases p.le_kernel_or_support_le f.ker with hk | hk
  · let q := f.liftOfSurjective hf ⟨p.proj, hk⟩
    have he : ∀ u, q (f u) = p.proj u := fun u => MonoidHom.liftOfRightInverse_comp_apply
      f _ (rightInverse_surjInv hf) ⟨p.proj, hk⟩ u
    have hq : Surjective q := by
      intro t
      obtain ⟨u, rfl⟩ := p.onto t
      exact ⟨f u, he u⟩
    exact ((he x).symm.trans (hall ⟨p.S, p.derived, q, hq⟩ hp)).trans
      (MonoidHom.mem_ker.mp (hk hz)).symm
  · exact (hmatch p (le_inf hk p.support_le_derived)).symm

/-- For a bounded section at `d + 1`, simple projections of order at most
`d + 1` separate the derived subgroup of its residual at `d`. -/
public theorem BoundedSection.detects_residual {d : ℕ} (h : BoundedSection (d + 1) G) :
    DetectsDerived (d + 1) (sectionResidual d G) := by
  obtain ⟨U, _, _, hu, f, hf⟩ := h
  exact detects_image hu.detects_residual (onResidual d f) (onResidual_surjective d hf)

end DistinguishingSet
