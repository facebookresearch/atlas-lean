/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal.LieAlgebra
public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# One-parameter subgroups of closed subgroups

Let `G` be a locally compact group without small subgroups. The one-parameter subgroups of a closed
subgroup `H` form a linear subspace, and small elements of `H` lie on them. For a closed normal
subgroup `K` this subspace is an ideal, and one-parameter subgroups whose bracket lies in it
commute modulo `K`.
-/

public section

open Filter Topology
open scoped Pointwise commutatorElement

namespace MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [NoSmallSubgroups G]

/-- A subgroup that contains a closed subgroup `Q` and stays close to `Q` is equal to `Q`. -/
lemma exists_nhds_mul_subgroup {Q : Subgroup G} (hQ : IsClosed (Q : Set G)) :
    ∃ W ∈ 𝓝 (1 : G), ∀ H : Subgroup G, Q ≤ H → (H : Set G) ⊆ W * (Q : Set G) → H = Q := by
  by_contra! hn
  have hex (m : ℕ) : ∃ (z : G) (r : ℕ), m ≤ r ∧ z ∈ scale G r ∧
      (∀ y ∈ Q, z * y ∉ scale G (r + 1)) ∧ ∀ j : ℤ, z ^ j ∈ scale G m * (Q : Set G) := by
    obtain ⟨H, hQH, hH, hne⟩ := hn _ (scale_mem_nhds m)
    obtain ⟨h, hh, hhQ⟩ := Set.not_subset.mp fun h : (H : Set G) ⊆ Q => hne (le_antisymm h hQH)
    obtain ⟨w, hw, q, hq, rfl⟩ := hH hh
    have hwQ : w ∉ Q := fun h => hhQ (Q.mul_mem h hq)
    let R := {r : ℕ | ∃ y ∈ Q, w * y ∈ scale G r}
    have hb : BddAbove R := by
      by_contra hb
      refine hwQ (hQ.closure_subset (mem_closure_iff_nhds.mpr fun V hV => ?_))
      have hV' : (fun x : G => x⁻¹ * w) ⁻¹' V ∈ 𝓝 (1 : G) :=
        (show Continuous fun x : G => x⁻¹ * w by fun_prop).continuousAt.preimage_mem_nhds
          (by simpa)
      obtain ⟨k, hk⟩ := exists_scale_subset hV'
      obtain ⟨r, ⟨y, hy, hyr⟩, hkr⟩ := not_bddAbove_iff.mp hb k
      exact ⟨y⁻¹, by simpa using hk (scale_anti hkr.le hyr), Q.inv_mem hy⟩
    have hm : m ∈ R := ⟨1, Q.one_mem, by simpa using hw⟩
    obtain ⟨y, hy, hyr⟩ := Nat.sSup_mem ⟨m, hm⟩ hb
    refine ⟨w * y, sSup R, le_csSup hb hm, hyr, fun y' hy' hc => ?_,
      fun j => hH (H.zpow_mem ?_ j)⟩
    · have := le_csSup hb (show sSup R + 1 ∈ R from
        ⟨y * y', Q.mul_mem hy hy', by rwa [← mul_assoc]⟩)
      omega
    · exact H.mul_mem (by simpa using H.mul_mem hh (H.inv_mem (hQH hq))) (hQH hy)
  choose z r hr hz hmax hzH using hex
  have hrt : Tendsto r (hyperfilter ℕ) atTop :=
    (tendsto_atTop_mono hr tendsto_id).mono_left Nat.hyperfilter_le_atTop
  obtain ⟨a, ha, hlim⟩ := exists_limit_line hrt (Eventually.of_forall hz)
  have haQ (t : ℝ) : a.fn t ∈ Q := by
    choose w hw q hq he using fun m => hzH m ⌊(r m : ℝ) * t⌋
    have hw1 : Tendsto w (hyperfilter ℕ) (𝓝 1) := tendsto_def.mpr fun V hV => by
      obtain ⟨k, hk⟩ := exists_scale_subset hV
      filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop k)] with i hi
      exact hk (scale_anti hi (hw i))
    have h := hw1.inv.mul (hlim t)
    rw [inv_one, one_mul] at h
    exact hQ.mem_of_tendsto h (Eventually.of_forall fun m => by
      rw [← he m]; simpa using hq m)
  obtain ⟨m, hm, hm0⟩ := ((mul_inv_mem_scale_of_limit 2 hrt (Eventually.of_forall hz) ha hlim).and
    (hrt.eventually_ge_atTop 1)).exists
  exact hmax m _ (Q.inv_mem (haQ _)) (scale_anti (by omega) hm)

/-! ### The subspace of a closed subgroup -/

/-- The one-parameter subgroups contained in a closed subgroup. -/
@[expose] def lineSub (H : Subgroup G) (hH : IsClosed (H : Set G)) : Submodule ℝ (Line G) where
  carrier := {a | ∀ t, a.fn t ∈ H}
  zero_mem' := fun t => by rw [zero_fn]; exact H.one_mem
  add_mem' := fun {a b} ha hb t => hH.mem_of_tendsto (add_limit a b t)
    (Eventually.of_forall fun _ => H.zpow_mem (H.mul_mem (ha _) (hb _)) _)
  smul_mem' := fun _ _ ha _ => ha _

/-- Subgroups inherit the absence of small subgroups. -/
instance instNoSmallSubgroupsSubgroup (H : Subgroup G) : NoSmallSubgroups H := by
  obtain ⟨V, hV, h⟩ := NoSmallSubgroups.exists_nhds (G := G)
  refine ⟨Subtype.val ⁻¹' V, continuous_subtype_val.continuousAt.preimage_mem_nhds
    (by simpa using hV), fun A hA => ?_⟩
  have := h (A.map H.subtype) (by rintro _ ⟨x, hx, rfl⟩; exact hA hx)
  exact (Subgroup.map_eq_bot_iff_of_injective _ H.subtype_injective).mp this

/-- One-parameter subgroups of a subgroup, seen in the whole group. -/
@[expose] noncomputable def incl (H : Subgroup G) [LocallyCompactSpace H] :
    Line H →ₗ[ℝ] Line G where
  toFun a := ⟨fun t => a.fn t, fun x y => by rw [a.add]; rfl, continuous_subtype_val.comp a.cont⟩
  map_add' a b := by
    ext t
    exact tendsto_nhds_unique ((continuous_subtype_val.tendsto _).comp (add_limit a b t))
      ((add_limit _ _ t).congr fun n => by simp)
  map_smul' r a := rfl

/-- A one-parameter subgroup of the group whose values lie in a subgroup. -/
@[expose] def Line.restrict {H : Subgroup G} (a : Line G) (ha : ∀ t, a.fn t ∈ H) : Line H :=
  ⟨fun t => ⟨a.fn t, ha t⟩, fun x y => Subtype.ext (a.add x y), a.cont.subtype_mk _⟩

/-- The one-parameter subgroups of a closed subgroup `H` have the dimension of `lineSub H`. -/
lemma finrank_line_subgroup (H : Subgroup G) (hH : IsClosed (H : Set G)) [LocallyCompactSpace H] :
    Module.finrank ℝ (Line H) = Module.finrank ℝ (lineSub H hH) := by
  have hi : Function.Injective (incl H) := fun a b hab => by
    ext t; exact congrArg (fun c : Line G => c.fn t) hab
  have hr : LinearMap.range (incl H) = lineSub H hH := by
    ext a
    exact ⟨by rintro ⟨b, rfl⟩ t; exact (b.fn t).2, fun ha => ⟨a.restrict ha, rfl⟩⟩
  rw [← hr, LinearMap.finrank_range_of_inj hi]

/-- Small elements of a closed subgroup lie on one-parameter subgroups of this subgroup. -/
lemma exists_mem_lineSub {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    ∃ W ∈ 𝓝 (1 : G), ∀ h ∈ H, h ∈ W → ∃ a ∈ lineSub H hH, a.fn 1 = h := by
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  obtain ⟨V, hV, hv⟩ := exists_line_of_mem_nhds (G := H) 1
  rw [nhds_subtype_eq_comap] at hV
  obtain ⟨W, hW, hWV⟩ := hV
  refine ⟨W, hW, fun h hh hhW => ?_⟩
  obtain ⟨a, -, ha⟩ := hv ⟨h, hh⟩ (hWV hhW)
  exact ⟨incl H a, fun t => (a.fn t).2, congrArg Subtype.val ha⟩

/-! ### Normal subgroups -/

section Normal
variable {K : Subgroup G} [hn : K.Normal] {hK : IsClosed (K : Set G)}

/-- The adjoint action preserves the one-parameter subgroups of a closed normal subgroup. -/
lemma Ad_mem_lineSub {a : Line G} (ha : a ∈ lineSub K hK) (g : G) : Ad g a ∈ lineSub K hK :=
  fun t => hn.conj_mem _ (ha t) g

/-- If `a - b` lies in `lineSub K hK`, then the values of `a` and `b` are congruent modulo `K`. -/
lemma mul_inv_mem_of_sub_mem {a b : Line G} (h : a - b ∈ lineSub K hK) (t : ℝ) :
    a.fn t * (b.fn t)⁻¹ ∈ K := by
  have hlim := (add_limit (a - b) b t).mul (b.limit t).inv
  rw [sub_add_cancel] at hlim
  refine hK.mem_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  rw [SetLike.mem_coe, ← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_zpow,
    QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr (h _), one_mul, QuotientGroup.mk_inv,
    QuotientGroup.mk_zpow, mul_inv_cancel]

variable (K hK) in
/-- The one-parameter subgroups of a closed normal subgroup form an ideal. -/
@[expose] noncomputable def lineIdeal : LieIdeal ℝ (Line G) :=
  { lineSub K hK with
    lie_mem := fun hm => lie_mem_of_Ad_mem (S := lineSub K hK) (fun _ _ hs => Ad_mem_lineSub hs _)
      hm }

/-- One-parameter subgroups whose bracket lies in a closed normal subgroup commute modulo it. -/
lemma commutator_mem_of_lie_mem {x y : Line G} (h : ⁅x, y⁆ ∈ lineSub K hK) (s t : ℝ) :
    ⁅x.fn s, y.fn t⁆ ∈ K := by
  refine mul_inv_mem_of_sub_mem (hK := hK) (a := Ad (x.fn s) y) (b := y) ?_ t
  by_contra hn
  obtain ⟨f, hf, hK'⟩ := Submodule.exists_le_ker_of_notMem hn
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => f (Ad (x.fn t) y)) 0 t := by
    have h1 := hasDerivAt_Ad f x y t
    rwa [show f (Ad (x.fn t) ⁅x, y⁆) = 0 from hK' (Ad_mem_lineSub h _)] at h1
  have h1 := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) s 0
  simp only [x.zero, Ad_one] at h1
  exact hf (by rw [map_sub, h1, sub_self])

/-- One-parameter subgroups that commute modulo a closed normal subgroup add up modulo it. -/
lemma add_fn_mod (hK : IsClosed (K : Set G)) {x y : Line G} (h : ∀ s t, ⁅x.fn s, y.fn t⁆ ∈ K)
    (t : ℝ) : ((x + y).fn t)⁻¹ * (x.fn t * y.fn t) ∈ K := by
  refine hK.mem_of_tendsto ((add_limit x y t).inv.mul ((x.limit t).mul (y.limit t)))
    (Eventually.of_forall fun n => (QuotientGroup.eq_one_iff _).mp ?_)
  have hc : Commute (QuotientGroup.mk' K (x.fn (1 / (n : ℝ))))
      (QuotientGroup.mk' K (y.fn (1 / (n : ℝ)))) :=
    commutatorElement_eq_one_iff_commute.mp ((QuotientGroup.eq_one_iff _).mpr (h _ _))
  change QuotientGroup.mk' K _ = 1
  rw [map_mul, map_inv, map_zpow, map_mul, map_mul, map_zpow, map_zpow, hc.mul_zpow,
    inv_mul_cancel]

/-- One-parameter subgroups that commute modulo a closed normal subgroup subtract modulo it. -/
lemma sub_fn_mod (hK : IsClosed (K : Set G)) {x y : Line G} (h : ∀ s t, ⁅x.fn s, y.fn t⁆ ∈ K)
    (t : ℝ) : ((x - y).fn t)⁻¹ * (x.fn t * (y.fn t)⁻¹) ∈ K := by
  have := add_fn_mod hK (x := x) (y := -y) (fun s t => by
    rw [neg_fn, ← y.neg]; exact h s (-t)) t
  rwa [← sub_eq_add_neg, neg_fn] at this

end Normal

/-- Some linear map vanishes on `S` and changes vectors only by elements of `S`. -/
lemma exists_projection (S : Submodule ℝ (Line G)) :
    ∃ E : Line G →ₗ[ℝ] Line G, (∀ z ∈ S, E z = 0) ∧ ∀ z, E z - z ∈ S := by
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective S.mkQ
    (LinearMap.range_eq_top.mpr S.mkQ_surjective)
  refine ⟨σ ∘ₗ S.mkQ, fun z hz => ?_, fun z => ?_⟩
  · rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hz,
      map_zero]
  · rw [← Submodule.Quotient.mk_eq_zero S, Submodule.Quotient.mk_sub, sub_eq_zero]
    exact LinearMap.congr_fun hσ (S.mkQ z)

end MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal
