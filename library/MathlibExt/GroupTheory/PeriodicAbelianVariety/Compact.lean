/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Crown
import Mathlib.Tactic.Linarith

/-! # Local finiteness and properness after quotienting the cones -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Capped

open Metric Mesh Mesh.Node QuotientGroup Subgroup

variable {X G : Type} [MetricSpace X] [Group G] [MulAction G X] [IsIsometricSMul G X]
  {M : Mesh X (Line G X)} [Preserves G M] {δ B : ℝ} {ν : G → ℕ}
  (C : Capped M ν δ B)

omit [IsIsometricSMul G X] [Preserves G M] in
private theorem posts (i : Line G X) (x : X) :
    {a : M.Node | tag a = some i ∧ shadow a = x}.Finite := by
  by_cases hx : x ∈ M.Y i
  · apply ((Set.finite_Iic (M.depth + 1)).image (post i x hx)).subset
    rintro a ⟨ha, rfl⟩
    obtain ⟨h, e⟩ := of_tag ha
    exact ⟨height a, height_le a, e⟩
  · apply Set.finite_empty.subset
    rintro a ⟨ha, rfl⟩
    exact False.elim (hx (of_tag ha).choose)

/-- The tube condition, finite base balls, 4-hyperbolicity, proper orbits, rigid centralisers
and depth at least two. -/
public structure Local (M : Mesh X (Line G X)) : Prop where
  /-- Each indexed subset is the tube of the chosen axis. -/
  tubes (i : Line G X) : M.Y i = i.axis.tube
  /-- All closed balls in the base are finite. -/
  finite (x : X) (r : ℝ) : {y | dist x y ≤ r}.Finite
  /-- The base is 4-hyperbolic. -/
  hyp : IsDeltaHyperbolic X 4
  /-- The action on the base has proper orbits. -/
  proper : ProperOrbit G X
  /-- Commutation is transitive through a nonidentity element. -/
  centre : RigidCentre G
  /-- The truncation depth is at least two. -/
  depth : 2 ≤ M.depth

namespace Local

variable (L : Local M)

include L in
omit [IsIsometricSMul G X] [Preserves G M] in
/-- Under `Local M`, every shadow fibre is finite before taking the quotient. -/
private theorem above (x : X) : {a : M.Node | shadow a = x}.Finite := by
  have H := Line.finite_incident L.proper L.centre x
  have K := H.biUnion (fun i _ => posts (M := M) i x)
  apply (K.insert (ground x)).subset
  intro a ha
  change shadow a = x at ha
  by_cases he : 0 < level a
  · obtain ⟨i, hi⟩ := (tag_iff a).mp he
    have hx := (of_tag hi).choose
    rw [ha, L.tubes] at hx
    exact Or.inr (Set.mem_biUnion (show i ∈ {i : Line G X | x ∈ i.axis.tube} from hx) ⟨hi, ha⟩)
  · have e : level a = 0 := le_antisymm (not_lt.mp he) (Nat.cast_nonneg _)
    unfold level at e
    exact Or.inl ((height_zero (by exact_mod_cast e : height a = 0)).trans (congrArg ground ha))

include L in
/-- Under `Local M`, each tagged cone has finite image in the capped quotient. -/
private theorem cone (i : Line G X) : (C.data.π '' {a : M.Node | tag a = some i}).Finite := by
  have : Nonempty X := ⟨(M.inhabited i).choose⟩
  obtain ⟨o, ho⟩ := min_vertex M.vertex i.axis.step
  have fs := (L.finite o 15000).biUnion (fun x _ => L.above x)
  have he : i.axis.step ∈ i.carrier := by
    rw [← i.axis_eq]
    exact Subgroup.pow_mem _ (mem_zpowers _) _
  have ht := C.finite_image i he
  let T := zpowers (mk' C.K i.axis.step)
  have hT : Finite T := Nat.finite_of_card_ne_zero (by
    rw [show T = zpowers (mk' C.K i.axis.step) from rfl, Nat.card_zpowers]
    exact ht.orderOf_pos.ne')
  have hh : (T : Set (G ⧸ C.K)).Finite := Set.finite_coe_iff.mp hT
  apply ((hh.biUnion fun g _ => fs.image (fun a => g • C.data.π a)).insert
    (C.data.π (peak i))).subset
  rintro _ ⟨a, ha, rfl⟩
  change tag a = some i at ha
  by_cases h : level a ≤ M.depth
  · obtain ⟨hx, _⟩ := of_tag ha
    rw [L.tubes] at hx
    obtain ⟨n, hn⟩ := i.axis.cover M.vertex L.hyp (shadow a) o
      ((show mv i.axis.step (shadow a) ≤ 11000 from hx).trans (by norm_num)) ho
    let g := i.axis.step ^ n
    have hg : mk' C.K g ∈ T := mem_zpowers_iff.mpr ⟨n, (map_zpow _ _ _).symm⟩
    have hd : dist o (shadow (g⁻¹ • a)) ≤ 15000 := by
      rw [smul_shadow g⁻¹ h, ← dist_smul g, smul_inv_smul, dist_comm]
      exact hn
    refine Or.inr (Set.mem_biUnion hg ⟨g⁻¹ • a, Set.mem_biUnion
      (show shadow (g⁻¹ • a) ∈ {y | dist o y ≤ 15000} from hd) rfl, ?_⟩)
    change mk' C.K g • C.data.π (g⁻¹ • a) = C.data.π a
    rw [← C.data.projection.equivariant, smul_inv_smul]
  · have e : a = peak i := by
      obtain ⟨hx, he⟩ := of_tag ha
      have hh : height a = M.depth + 1 := by
        have h₀ : ¬ height a ≤ M.depth := fun e => h (by unfold level; exact_mod_cast e)
        have h₁ := height_le a
        omega
      rw [hh, post_top] at he
      exact he.symm
    exact Or.inl (congrArg C.data.π e)

include L in
private theorem unit_ball (a : M.Node) : {y | dist (C.data.π a) y ≤ 1}.Finite := by
  by_cases h : 1 < level a
  · obtain ⟨i, hi⟩ := (tag_iff a).mp (by linarith)
    apply (L.cone C i).subset
    intro y hy
    obtain ⟨z, hz, he⟩ := C.data.projection.lift a y
    exact ⟨z, (same_tag (he.trans_le hy |>.trans_lt h)).symm.trans hi, hz⟩
  · have fs := (L.finite (shadow a) 4).biUnion (fun x _ => L.above x)
    apply (fs.image C.data.π).subset
    intro y hy
    obtain ⟨z, hz, he⟩ := C.data.projection.lift a y
    have ht : dist a z ≤ 1 := he.trans_le hy
    have hh := shadow_radius (a := a) (b := z) L.depth (by push_cast; linarith)
    have h₀ : dist (shadow a) (shadow z) ≤ 4 := by linarith
    exact ⟨z, Set.mem_biUnion (show shadow z ∈ {x | dist (shadow a) x ≤ 4} from h₀) rfl, hz⟩

include L in
/-- Under `Local M`, the capped quotient has finite balls of every radius. -/
public theorem balls (y : C.data.Y) (r : ℝ) : {z | dist y z ≤ r}.Finite := by
  refine C.data.vertex.finite_balls ?_ y r
  intro u
  obtain ⟨x, rfl⟩ := C.data.onto u
  exact L.unit_ball C x

end Local

private theorem finite_orbit_fibre {H Y : Type} [Group H] [MulAction H Y] (x y : Y)
    (h : {g : H | g • x = x}.Finite) : {g : H | g • x = y}.Finite := by
  by_cases e : ∃ g : H, g • x = y
  · obtain ⟨g, rfl⟩ := e
    apply (h.image (g * ·)).subset
    intro a ha
    refine ⟨g⁻¹ * a, ?_, mul_inv_cancel_left _ _⟩
    change (g⁻¹ * a) • x = x
    rw [mul_smul, show a • x = g • x from ha, inv_smul_smul]
  · exact Set.finite_empty.subset fun g hg => (e ⟨g, hg⟩).elim

/-- For a capped quotient with `Local M` and a point of the base, the quotient action has
proper orbits. -/
public theorem proper (L : Local M) (o : X) : ProperOrbit (G ⧸ C.K) C.data.Y := by
  let x := C.data.π (ground o)
  have hs : {g : G ⧸ C.K | g • x = x}.Finite := by
    apply ((L.proper o 0).image (mk' C.K)).subset
    intro g hg
    obtain ⟨a, ha, e⟩ := C.data.projection.representative (ground o) g
    rw [show g • x = x from hg, dist_self, dist_eq_zero, smul_ground] at e
    exact ⟨a, by change dist o (a • o) ≤ 0; rw [← Node.ground.inj e, dist_self], ha⟩
  intro y r
  have H := (L.balls C x (r + 2 * dist x y)).biUnion (fun z _ => finite_orbit_fibre x z hs)
  refine H.subset fun a ha => Set.mem_biUnion ?_ (show a • x = a • x from rfl)
  exact (mv_other a x y).trans (by linarith [show mv a y ≤ r from ha])

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Capped
