/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal.Expansion
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import MathlibExt.Topology.Algebra.Group.ConnectedGeneration
import MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal.LieObstruction

/-!
# Topologically quasinormal subgroups of groups without small subgroups

In a connected locally compact group without small subgroups, topologically quasinormal subgroups
are normal.
-/

public section

open Filter Topology MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33Wanted

namespace MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [NoSmallSubgroups G] {Q : Subgroup G}

/-! ### The Lie algebra modulo a normal subgroup -/

private lemma exp_pair {K : Subgroup G} [K.Normal] {hK : IsClosed (K : Set G)} {y x z : Line G}
    {a b : ℝ} (h1 : ⁅y, x⁆ - (a • x - b • z) ∈ lineSub K hK)
    (h2 : ⁅y, z⁆ - (b • x + a • z) ∈ lineSub K hK) (f : Line G →ₗ[ℝ] ℝ)
    (hf : ∀ w ∈ lineSub K hK, f w = 0) :
    f (Ad (y.fn 1) x) = Real.exp a * (Real.cos b * f x - Real.sin b * f z) ∧
      f (Ad (y.fn 1) z) = Real.exp a * (Real.sin b * f x + Real.cos b * f z) := by
  let u : ℝ → ℝ := fun t => f (Ad (y.fn t) x)
  let v : ℝ → ℝ := fun t => f (Ad (y.fn t) z)
  have hu (t : ℝ) : HasDerivAt u (a * u t - b * v t) t := by
    have h4 := hf _ (Ad_mem_lineSub h1 (y.fn t))
    rw [map_sub, map_sub, sub_eq_zero] at h4
    simpa [u, v] using (hasDerivAt_Ad f y x t).congr_deriv h4
  have hv (t : ℝ) : HasDerivAt v (b * u t + a * v t) t := by
    have h4 := hf _ (Ad_mem_lineSub h2 (y.fn t))
    rw [map_sub, map_sub, sub_eq_zero] at h4
    simpa [u, v] using (hasDerivAt_Ad f y z t).congr_deriv h4
  have hE (t : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-(a * t))) (-(a * Real.exp (-(a * t)))) t :=
    (hasDerivAt_const_mul a).fun_neg.exp.congr_deriv (by ring)
  have hC (t : ℝ) : HasDerivAt (fun t : ℝ => Real.cos (b * t)) (-(b * Real.sin (b * t))) t :=
    (hasDerivAt_const_mul b).cos.congr_deriv (by ring)
  have hS (t : ℝ) : HasDerivAt (fun t : ℝ => Real.sin (b * t)) (b * Real.cos (b * t)) t :=
    (hasDerivAt_const_mul b).sin.congr_deriv (by ring)
  have hP (t : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-(a * t)) *
      (Real.cos (b * t) * u t + Real.sin (b * t) * v t)) 0 t :=
    ((hE t).mul (((hC t).mul (hu t)).add ((hS t).mul (hv t)))).congr_deriv
      (by simp only [Pi.mul_apply, Pi.add_apply]; ring)
  have hR (t : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-(a * t)) *
      (Real.cos (b * t) * v t - Real.sin (b * t) * u t)) 0 t :=
    ((hE t).mul (((hC t).mul (hv t)).sub ((hS t).mul (hu t)))).congr_deriv
      (by simp only [Pi.mul_apply, Pi.sub_apply]; ring)
  have e1 := is_const_of_deriv_eq_zero (fun t => (hP t).differentiableAt)
    (fun t => (hP t).deriv) 1 0
  have e2 := is_const_of_deriv_eq_zero (fun t => (hR t).differentiableAt)
    (fun t => (hR t).deriv) 1 0
  have hu0 : u 0 = f x := by simp [u, y.zero]
  have hv0 : v 0 = f z := by simp [v, y.zero]
  simp only [mul_one, mul_zero, neg_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, one_mul,
    zero_mul, add_zero, sub_zero, hu0, hv0, Real.exp_neg] at e1 e2
  have hsc := Real.sin_sq_add_cos_sq b
  rw [inv_mul_eq_iff_eq_mul₀ (Real.exp_pos a).ne'] at e1 e2
  change u 1 = _ ∧ v 1 = _
  constructor
  · linear_combination Real.cos b * e1 - Real.sin b * e2 - u 1 * hsc
  · linear_combination Real.sin b * e1 + Real.cos b * e2 - v 1 * hsc

section Quotient
variable (K : Subgroup G) [hKn : K.Normal] (hK : IsClosed (K : Set G))

private abbrev LineQuot : Type := Line G ⧸ lineIdeal K hK

private instance instFiniteDimensionalLineQuot : FiniteDimensional ℝ (LineQuot K hK) :=
  inferInstanceAs (FiniteDimensional ℝ (Line G ⧸ (lineIdeal K hK).toSubmodule))

private noncomputable def proj : Line G →ₗ[ℝ] LineQuot K hK := (lineIdeal K hK).toSubmodule.mkQ

private lemma proj_surjective : Function.Surjective (proj K hK) :=
  (lineIdeal K hK).toSubmodule.mkQ_surjective

private lemma proj_eq_zero {x : Line G} : proj K hK x = 0 ↔ x ∈ lineSub K hK :=
  Submodule.Quotient.mk_eq_zero (lineIdeal K hK).toSubmodule

private lemma proj_lie (x y : Line G) : proj K hK ⁅x, y⁆ = ⁅proj K hK x, proj K hK y⁆ := rfl

private lemma exists_factor (f : Line G →ₗ[ℝ] ℝ) (hf : ∀ z ∈ lineSub K hK, f z = 0) :
    ∃ f' : LineQuot K hK →ₗ[ℝ] ℝ, ∀ x, f' (proj K hK x) = f x :=
  ⟨(lineIdeal K hK).toSubmodule.liftQ f fun z hz => hf z hz, fun _ => rfl⟩

private noncomputable def AdQuot : G →* (LineQuot K hK ≃ₗ[ℝ] LineQuot K hK) :=
  let A (g : G) : LineQuot K hK →ₗ[ℝ] LineQuot K hK := Submodule.mapQ (lineIdeal K hK).toSubmodule
    (lineIdeal K hK).toSubmodule (Ad g) fun _ hx => Ad_mem_lineSub (hK := hK) hx g
  have hA (g h : G) (x : LineQuot K hK) : A (g * h) x = A g (A h x) := by
    obtain ⟨x, rfl⟩ := proj_surjective K hK x
    exact congrArg (proj K hK) (Ad_mul g h x)
  have hA1 (x : LineQuot K hK) : A 1 x = x := by
    obtain ⟨x, rfl⟩ := proj_surjective K hK x
    exact congrArg (proj K hK) (Ad_one x)
  { toFun := fun g => LinearEquiv.ofLinearMap (A g) (A g⁻¹)
      (LinearMap.ext fun x => by rw [LinearMap.comp_apply, ← hA, mul_inv_cancel, hA1]; rfl)
      (LinearMap.ext fun x => by rw [LinearMap.comp_apply, ← hA, inv_mul_cancel, hA1]; rfl)
    map_one' := LinearEquiv.ext hA1
    map_mul' := fun g h => LinearEquiv.ext (hA g h) }

private lemma AdQuot_proj (g : G) (x : Line G) :
    AdQuot K hK g (proj K hK x) = proj K hK (Ad g x) := rfl

private lemma AdQuot_symm (g : G) : (AdQuot K hK g).symm = AdQuot K hK g⁻¹ := by
  rw [map_inv]; rfl

private lemma AdQuot_zpow (g : G) (j : ℤ) (x : Line G) :
    ((AdQuot K hK g) ^ j) (proj K hK x) = proj K hK (Ad (g ^ j) x) := by
  rw [← map_zpow, AdQuot_proj]

private lemma AdQuot_pow (g : G) (j : ℕ) (x : Line G) :
    ((AdQuot K hK g).toLinearMap ^ j) (proj K hK x) = proj K hK (Ad (g ^ j) x) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', Ad_mul]; rfl

end Quotient

/-! ### General position is impossible -/

private theorem Full.false {hQ : IsTopologicallyQuasinormal Q} (h : Full hQ)
    (hcod : ∀ (R : Subgroup G) (hR : IsTopologicallyQuasinormal R),
      lineSub Q hQ.1 < lineSub R hR.1 → ∀ a, a ∈ nLine hR) : False := by
  let K := Q.normalCore
  have hK : IsClosed (K : Set G) := Q.normalCore_isClosed hQ.1
  have hKQ : K ≤ Q := Subgroup.normalCore_le Q
  have hKN : K ≤ Nor Q := hKQ.trans Subgroup.le_normalizer
  have hcore {a : Line G} (ha : ∀ g, Ad g a ∈ nLine hQ) : a ∈ lineSub K hK := fun t g =>
    h.core hcod (a := Ad g a) (fun g' => by rw [← Ad_mul]; exact ha _) t
  obtain ⟨q, hq, hout⟩ := h.out
  obtain ⟨b, hb⟩ := h.ex
  set π := proj K hK
  have hπs := proj_surjective K hK
  let n : Submodule ℝ (LineQuot K hK) := (nLine hQ).map π
  have hn {x : Line G} : π x ∈ n ↔ x ∈ nLine hQ := by
    refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
    rintro ⟨y, hy, he⟩
    have h1 : y - x ∈ lineSub K hK := by
      rw [← proj_eq_zero K hK, map_sub]; exact sub_eq_zero.mpr he
    simpa using Submodule.sub_mem _ hy (show y - x ∈ nLine hQ from fun t => hKN (h1 t))
  let M : Set G := {m | m ∈ Q ∨ ∃ y ∈ nLine hQ, y.fn 1 = m}
  have hMN {m : G} (hm : m ∈ M) : m ∈ Nor Q := by
    rcases hm with hm | ⟨y, hy, rfl⟩
    · exact Subgroup.le_normalizer hm
    · exact hy 1
  have hMi {m : G} (hm : m ∈ M) : m⁻¹ ∈ M := by
    rcases hm with hm | ⟨y, hy, rfl⟩
    · exact Or.inl (inv_mem hm)
    · exact Or.inr ⟨-y, Submodule.neg_mem _ hy, neg_fn y 1⟩
  have hdual {x y : LineQuot K hK} (hxy : ∀ f : LineQuot K hK →ₗ[ℝ] ℝ, f x = f y) : x = y := by
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℝ]
    exact fun f => by rw [map_sub, hxy f, sub_self]
  refine false_of_stable_subspace (n := n) (fun ht => hb (hn.mp (by rw [ht]; trivial))) ?_
    (F := AdQuot K hK '' M) ?_ ?_ ?_ ?_ (T := AdQuot K hK q) ⟨q, Or.inl hq, rfl⟩ ?_ ?_ ?_
  · -- subspaces of the normalizer stable under an outer element are trivial
    intro S hS hS0 x hx
    obtain ⟨x, rfl⟩ := hπs x
    refine hn.mpr (by_contra fun hxn => hS0 ((Submodule.eq_bot_iff _).mpr fun s hs => ?_))
    obtain ⟨s, rfl⟩ := hπs s
    exact (proj_eq_zero K hK).mpr (hcore fun g => h.Ad_mem_of_stable (S := S.comap π)
      (fun z hz => hn.mp (hS hz)) (x := x) (fun z hz => hx (π z) hz) hxn hs g)
  · rintro _ ⟨m, _, rfl⟩ x y
    obtain ⟨x, rfl⟩ := hπs x
    obtain ⟨y, rfl⟩ := hπs y
    rw [AdQuot_proj, AdQuot_proj, ← proj_lie, ← proj_lie, AdQuot_proj, Ad_lie]
  · rintro _ ⟨m, hm, rfl⟩
    exact ⟨m⁻¹, hMi hm, (AdQuot_symm K hK m).symm⟩
  · rintro _ ⟨m, hm, rfl⟩ _ ⟨x, hx, rfl⟩
    exact ⟨_, Ad_mem_nLine hx (hMN hm), rfl⟩
  · -- exponentials
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨AdQuot K hK (y.fn 1), ⟨_, Or.inr ⟨y, hy, rfl⟩, rfl⟩, fun x z a b h1 h2 => ?_⟩
    obtain ⟨x, rfl⟩ := hπs x
    obtain ⟨z, rfl⟩ := hπs z
    have key (f : LineQuot K hK →ₗ[ℝ] ℝ) := exp_pair (K := K) (hK := hK) (y := y) (x := x)
      (z := z) (a := a) (b := b) ((proj_eq_zero K hK).mp (by
        rw [map_sub, map_sub, map_smul, map_smul, proj_lie]; exact sub_eq_zero.mpr h1))
      ((proj_eq_zero K hK).mp (by
        rw [map_sub, map_add, map_smul, map_smul, proj_lie]; exact sub_eq_zero.mpr h2))
      (f ∘ₗ π) fun w hw => by rw [LinearMap.comp_apply, (proj_eq_zero K hK).mpr hw, map_zero]
    refine ⟨hdual fun f => ?_, hdual fun f => ?_⟩
    · rw [AdQuot_proj, map_smul, map_sub, map_smul, map_smul]; exact (key f).1
    · rw [AdQuot_proj, map_smul, map_add, map_smul, map_smul]; exact (key f).2
  · intro x hx
    obtain ⟨x, rfl⟩ := hπs x
    refine hn.mpr (h.mem_nLine_of_fixed (hK := hK) hKN hq hout ?_)
    rw [← proj_eq_zero K hK, map_sub, ← AdQuot_proj]
    exact sub_eq_zero.mpr hx
  · intro v hv
    obtain ⟨v, rfl⟩ := hπs v
    have h1 := hn.mpr (sub_mem_nLine_of_bounded hQ hK hKQ hq (v := v) fun f hf => by
      obtain ⟨f', hf'⟩ := exists_factor K hK f hf
      obtain ⟨C, hC⟩ := hv f'
      exact ⟨C, fun j => by rw [← hf', ← AdQuot_zpow]; exact hC j⟩)
    rwa [map_sub, ← AdQuot_proj] at h1
  · -- expanded subspaces
    rintro _ ⟨m, hm, rfl⟩ S hab hstab hcon x hx
    have hE : Expanded K hK m (S.comap π) := by
      refine ⟨fun z hz => ?_, fun x hx y hy => ?_, fun x hx => hstab _ hx, fun x hx f hf => ?_⟩
      · rw [Submodule.mem_comap, (proj_eq_zero K hK).mpr hz]; exact S.zero_mem
      · refine commutator_mem_of_lie_mem (hK := hK) ((proj_eq_zero K hK).mp ?_)
        rw [proj_lie]; exact hab _ hx _ hy
      · obtain ⟨f', hf'⟩ := exists_factor K hK f hf
        refine (hcon _ hx f').congr fun j => ?_
        rw [AdQuot_symm, AdQuot_pow, hf']
    obtain ⟨x, rfl⟩ := hπs x
    exact hn.mpr (hE.le_nLine h hKN hm hx)

/-! ### Induction -/

private lemma incl_mem_nLine {hQ : IsTopologicallyQuasinormal Q} {H : Subgroup G}
    [LocallyCompactSpace H] (hQH : Q ≤ H) {hQ' : IsTopologicallyQuasinormal (Q.subgroupOf H)}
    {a : Line H} (ha : a ∈ nLine hQ') : incl H a ∈ nLine hQ := by
  intro t
  have h1 : a.fn t ∈ Subgroup.normalizer ((Q.subgroupOf H : Subgroup H) : Set H) := ha t
  rw [← Subgroup.subgroupOf_normalizer_eq hQH] at h1
  exact h1

private lemma finrank_lineSub_le {H : Subgroup G} [LocallyCompactSpace H]
    (hQ : IsClosed (Q : Set G)) (hQH : Q ≤ H)
    (hQ' : IsClosed ((Q.subgroupOf H : Subgroup H) : Set H)) :
    Module.finrank ℝ (lineSub Q hQ) ≤ Module.finrank ℝ (lineSub (Q.subgroupOf H) hQ') := by
  have : lineSub Q hQ = (lineSub (Q.subgroupOf H) hQ').map (incl H) := by
    ext a
    refine ⟨fun ha => ⟨a.restrict fun t => hQH (ha t), fun t => ha t, rfl⟩, ?_⟩
    rintro ⟨b, hb, rfl⟩ t
    exact hb t
  rw [this]
  exact Submodule.finrank_map_le _ _

private def ClaimIn (d : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [NoSmallSubgroups G] (Q : Subgroup G)
    (hQ : IsTopologicallyQuasinormal Q), Module.finrank ℝ (Line G) = d → ∀ a, a ∈ nLine hQ

private lemma lineSub_eq_top {d : ℕ} (ih : ∀ d' < d, ClaimIn d')
    (hQ : IsTopologicallyQuasinormal Q) (hd : Module.finrank ℝ (Line G) = d) {b : Line G}
    (hb : b ∉ nLine hQ) {H : Subgroup G} (hH : IsClosed (H : Set G)) (hQH : Q ≤ H)
    (hbH : ∀ t, b.fn t ∈ H) : lineSub H hH = ⊤ := by
  by_contra hne
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have h1 := Submodule.finrank_lt hne
  rw [← finrank_line_subgroup H hH, hd] at h1
  exact hb (incl_mem_nLine hQH (ih _ h1 H (Q.subgroupOf H)
    (isTopologicallyQuasinormal_subgroupOf hQ hH hQH) rfl (b.restrict hbH)))

private theorem claimIn (d : ℕ) : ClaimIn d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  suffices hs : ∀ e : ℕ, ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] [NoSmallSubgroups G] (Q : Subgroup G)
      (hQ : IsTopologicallyQuasinormal Q), Module.finrank ℝ (Line G) = d →
      d ≤ Module.finrank ℝ (lineSub Q hQ.1) + e → ∀ a, a ∈ nLine hQ from
    fun G _ _ _ _ _ _ Q hQ hd a => hs d G Q hQ hd (Nat.le_add_left _ _) a
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ihe =>
  intro G _ _ _ _ _ _ Q hQ hd he a
  by_contra ha
  -- pass to the closed subgroup generated by `Q` and `a`
  let H := (a.range ⊔ Q).topologicalClosure
  have hH : IsClosed (H : Set G) := Subgroup.isClosed_topologicalClosure _
  have hQH : Q ≤ H := le_sup_right.trans (Subgroup.le_topologicalClosure _)
  have haH (t : ℝ) : a.fn t ∈ H :=
    (le_sup_left.trans (Subgroup.le_topologicalClosure (a.range ⊔ Q))) ⟨t, rfl⟩
  have hlc : LocallyCompactSpace H := hH.locallyCompactSpace
  have hHd : Module.finrank ℝ (Line H) = d := by
    rw [finrank_line_subgroup H hH, lineSub_eq_top ih hQ hd ha hH hQH haH, finrank_top, hd]
  have hQ' := isTopologicallyQuasinormal_subgroupOf hQ hH hQH
  have hF : Full hQ' := by
    refine ⟨fun b hb H' hH' hQH' hbH' => ?_, _,
      fun h => ha (incl_mem_nLine (a := a.restrict haH) hQH h)⟩
    have h2 : a.restrict haH ∈ lineSub H' hH' := by
      rw [lineSub_eq_top ih hQ' hHd hb hH' hQH' hbH']; trivial
    have h3 : H ≤ H'.map H.subtype := by
      refine Subgroup.topologicalClosure_minimal _ (sup_le ?_ ?_)
        (hH.isClosedEmbedding_subtypeVal.isClosedMap _ hH')
      · rintro _ ⟨t, rfl⟩
        exact ⟨_, h2 t, rfl⟩
      · exact fun q hq => ⟨⟨q, hQH hq⟩, hQH' hq, rfl⟩
    refine (Subgroup.eq_top_iff' _).mpr fun x => ?_
    obtain ⟨y, hy, hyx⟩ := h3 x.2
    rwa [← Subtype.ext hyx]
  refine hF.false fun R hR hlt b => ?_
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := finrank_lineSub_le hQ.1 hQH hQ'.1
  have h3 := Submodule.finrank_le (lineSub R hR.1)
  rw [hHd] at h3
  exact ihe (d - Module.finrank ℝ (lineSub R hR.1)) (by omega) H R hR hHd (by omega) b

/-- Topologically quasinormal subgroups of connected locally compact groups without small subgroups
are normal. -/
theorem normal_of_noSmallSubgroups [ConnectedSpace G] (hQ : IsTopologicallyQuasinormal Q) :
    Q.Normal := by
  have h1 : (Nor Q : Set G) ∈ 𝓝 1 := by
    obtain ⟨V, hV, hv⟩ := exists_line_of_mem_nhds (G := G) 1
    filter_upwards [hV] with v hvV
    obtain ⟨a, -, rfl⟩ := hv v hvV
    exact claimIn _ G Q hQ rfl a 1
  refine Subgroup.normalizer_eq_top_iff.mp (top_le_iff.mp ?_)
  rw [← Subgroup.closure_eq_top_of_mem_nhds h1]
  exact (Subgroup.closure_le _).mpr Set.Subset.rfl

end MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal
