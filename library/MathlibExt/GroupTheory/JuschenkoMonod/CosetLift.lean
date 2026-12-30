/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.JuschenkoMonod.OrbitSelection
public import MathlibExt.GroupTheory.AmenableGroup
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
/-! # Lifting finite Følner sets from an orbit

For finitely many internal transitions between chosen orbit representatives, the correction
elements generate a finite subgroup of the stabilizer. Left cosets of this subgroup over
the selected points are disjoint, and internal transitions preserve the full coset fibers.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

open scoped Pointwise symmDiff

variable {G X : Type*} [Group G]

private theorem coset_lift (ρ : G →* Equiv.Perm X) (K : Finset G) (p : X) (A : Finset X)
    (hA : A.Nonempty) (orbit : ∀ x ∈ A, ∃ g : G, ρ g p = x)
    (loc : ∀ L : Finset G, (∀ g ∈ L, ρ g p = p) → Finite (Subgroup.closure (L : Set G))) :
    ∃ (F : Finset G) (m : ℕ), 0 < m ∧ F.Nonempty ∧ F.card = A.card * m ∧
      ∀ g ∈ K, exits (g * ·) F ≤ exits (ρ g) A * m := by
  classical
  let r (x : X) := if hx : x ∈ A then (orbit x hx).choose else 1
  have hr (x : X) (hx : x ∈ A) : ρ (r x) p = x := by simpa [r, hx] using (orbit x hx).choose_spec
  let corr (g : G) (x : X) := (r (ρ g x))⁻¹ * g * r x
  let P := (K ×ˢ A).filter fun z => ρ z.1 z.2 ∈ A
  let L := P.image fun z => corr z.1 z.2
  let H := Subgroup.closure (L : Set G)
  have correct (g : G) (hg : g ∈ K) (x : X) (hx : x ∈ A) (hy : ρ g x ∈ A) : corr g x ∈ H :=
    Subgroup.subset_closure (Finset.mem_image.mpr
      ⟨(g,x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hg,hx⟩, hy⟩, rfl⟩)
  have fixL (g : G) (hg : g ∈ L) : ρ g p = p := by
    obtain ⟨⟨a,x⟩, hz, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hprod, hy⟩ := Finset.mem_filter.mp hz
    have hx : x ∈ A := (Finset.mem_product.mp hprod).2
    change ρ a x ∈ A at hy
    simp only [corr, map_mul, map_inv, Equiv.Perm.mul_apply, hr x hx]
    change (ρ (r (ρ a x))).symm (ρ a x) = p
    exact (ρ (r (ρ a x))).symm_apply_eq.mpr (hr _ hy).symm
  let finiteH : Finite H := loc L fixL
  let act := MulAction.compHom X ρ
  have hstab : H ≤ MulAction.stabilizer G p := (Subgroup.closure_le _).mpr fixL
  let hset : Set.Finite (H : Set G) := finiteH
  let U := hset.toFinset
  have hU {u : G} : u ∈ U ↔ u ∈ H := hset.mem_toFinset
  have hpos : 0 < U.card := Finset.card_pos.mpr ⟨1, hU.mpr H.one_mem⟩
  let C (x : X) := U.image (r x * ·)
  have size (x : X) : (C x).card = U.card :=
    Finset.card_image_of_injective _ (mul_right_injective _)
  have eval (x : X) (hx : x ∈ A) (g : G) (hg : g ∈ C x) : ρ g p = x := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hg
    have hf : ρ u p = p := hstab (hU.mp hu)
    rw [map_mul, Equiv.Perm.mul_apply, hf, hr x hx]
  let F := A.biUnion C
  have disj : (A : Set X).PairwiseDisjoint C := by
    intro x hx y hy hxy
    exact Finset.disjoint_left.mpr fun g hg hgy =>
      hxy ((eval x hx g hg).symm.trans (eval y hy g hgy))
  have hcard : F.card = A.card * U.card := by rw [Finset.card_biUnion disj]; simp [size]
  refine ⟨F, U.card, hpos, Finset.card_pos.mp (hcard ▸ Nat.mul_pos hA.card_pos hpos), hcard, ?_⟩
  intro g hg
  let bad := A.filter fun x => ρ g x ∉ A
  have sub : F.filter (fun f => g * f ∉ F) ⊆ bad.biUnion C := by
    intro f hf
    obtain ⟨hfF, hout⟩ := Finset.mem_filter.mp hf
    obtain ⟨x, hx, hxf⟩ := Finset.mem_biUnion.mp hfF
    refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, fun hy => hout ?_⟩, hxf⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxf
    refine Finset.mem_biUnion.mpr ⟨ρ g x, hy, Finset.mem_image.mpr ⟨corr g x * u,
      hU.mpr (H.mul_mem (correct g hg x hx hy) (hU.mp hu)), ?_⟩⟩
    change r (ρ g x) * ((r (ρ g x))⁻¹ * g * r x * u) = g * (r x * u)
    group
  calc
    _ ≤ (bad.biUnion C).card := Finset.card_le_card sub
    _ ≤ ∑ x ∈ bad, (C x).card := Finset.card_biUnion_le
    _ = _ := by simp [size, bad, exits]

open Classical in
private theorem symmDiff_le_exits (s : G) (F : Finset G) :
    ((s • F) ∆ F).card ≤ 2 * exits (s * ·) F := by
  classical
  have he : s • (F.filter fun x => s * x ∉ F) = s • F \ F := by
    ext x
    obtain ⟨y, rfl⟩ := (Equiv.mulLeft s).surjective x
    change s * y ∈ s • (F.filter _) ↔ s * y ∈ s • F \ F
    simp [Finset.mul_mem_smul_finset_iff]
  have hcard : (s • F \ F).card = exits (s * ·) F := by
    rw [← he, Finset.card_smul_finset]; rfl
  rw [Finset.symmDiff_def]
  have h₂ := Finset.card_sdiff_comm (Finset.card_smul_finset s F)
  have hle := Finset.card_union_le (s • F \ F) (F \ s • F)
  omega

/-- A discrete group satisfies the left Følner condition if its action admits finite sets
with arbitrarily small summed relative exit count and all point stabilizers are locally finite. -/
theorem isAmenable_of_action (ρ : G →* Equiv.Perm X)
    (loc : ∀ (p : X) (L : Finset G), (∀ g ∈ L, ρ g p = p) → Finite (Subgroup.closure (L : Set G)))
    (almost : ∀ (K : Finset G) (d : ℝ), 0 < d → ∃ A : Finset X,
      (∑ g ∈ K, (exits (ρ g) A : ℝ)) < d * A.card) : IsAmenable G := by
  classical
  intro K ε hε
  obtain ⟨S, hS⟩ := almost K (ε / 2) (half_pos hε)
  obtain ⟨p, A, hA, horb, hsmall⟩ := exists_orbit_small_exits ρ K (ε / 2) S hS
  obtain ⟨F, m, hm, hF, hcard, he⟩ := coset_lift ρ K p A hA horb (loc p)
  refine ⟨F, hF, fun g hg => (div_lt_iff₀ (by exact_mod_cast hF.card_pos)).mpr ?_⟩
  have hb := (symmDiff_le_exits g F).trans (Nat.mul_le_mul_left 2 (he g hg))
  have hb' : (((g • F) ∆ F).card : ℝ) ≤ 2 * ((exits (ρ g) A : ℝ) * m) := by exact_mod_cast hb
  have hel := (Finset.single_le_sum (f := fun g => (exits (ρ g) A : ℝ))
    (fun _ _ => Nat.cast_nonneg _) hg).trans_lt hsmall
  have hlt := mul_lt_mul_of_pos_right hel (show (0 : ℝ) < m by exact_mod_cast hm)
  rw [hcard, Nat.cast_mul]
  linarith

end MathlibExt.GroupTheory.JuschenkoMonod
