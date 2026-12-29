/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal.GeneralPosition
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Expanded one-parameter subgroups

Let `Q` be a topologically quasinormal subgroup in general position in a locally compact group
without small subgroups, and let `K` be a closed normal subgroup contained in the normalizer of `Q`.
A space of one-parameter subgroups that commute modulo `K` and that are expanded, modulo `K`, by an
element of `Q` or by a value of a one-parameter subgroup of the normalizer lies in the normalizer.
-/

public section

open Filter Topology MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33Wanted
open scoped Pointwise commutatorElement

namespace MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal

/-! ### Orbits of expanding maps -/

private lemma exists_pow_contracting {n : ℕ} (M : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (h : ∀ v, Tendsto (fun j : ℕ => (M ^ j) v) atTop (𝓝 0)) :
    ∃ k : ℕ, 0 < k ∧ ∀ v, ‖(M ^ k) v‖ ≤ ‖v‖ / 10 := by
  have hs : Tendsto (fun j : ℕ => ∑ i : Fin n, ‖(M ^ j) (fun l => if i = l then 1 else 0)‖)
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun i _ =>
      (h (fun l => if i = l then 1 else 0)).norm
  obtain ⟨k, hk, hk0⟩ := ((hs.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num))).and
    (eventually_gt_atTop 0)).exists
  refine ⟨k, hk0, fun v => ?_⟩
  rw [LinearMap.pi_apply_eq_sum_univ (M ^ k) v]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖v i • (M ^ k) (fun l => if i = l then 1 else 0)‖
      ≤ ∑ i, ‖v‖ * ‖(M ^ k) (fun l => if i = l then 1 else 0)‖ :=
        Finset.sum_le_sum fun i _ => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (norm_le_pi_norm v i) (norm_nonneg _)
    _ = ‖v‖ * ∑ i, ‖(M ^ k) (fun l => if i = l then 1 else 0)‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ ‖v‖ * (1 / 10) := mul_le_mul_of_nonneg_left hk.le (norm_nonneg v)
    _ = _ := by ring

/-- An expanding map has an orbit that avoids a set no two of whose points are at a distance between
`4` and `8`. -/
private lemma exists_orbit_avoiding {n : ℕ} {B M : Module.End ℝ (Fin n → ℝ)} (hBM : B * M = 1)
    (hMB : M * B = 1)
    (hlim : ∀ v, Tendsto (fun j : ℕ => (M ^ j) v) atTop (𝓝 0)) {e : Fin n → ℝ} (he : e ≠ 0)
    {P : Set (Fin n → ℝ)} (hP : ∀ v ∈ P, ∀ w ∈ P, 4 ≤ ‖v - w‖ → ‖v - w‖ ≤ 8 → False) :
    ∃ k : ℕ, 0 < k ∧ ∃ v, ∀ j : ℕ, (B ^ (k * j)) v ∉ P := by
  obtain ⟨k, hk, hkM⟩ := exists_pow_contracting M hlim
  have hpow (j : ℕ) (v) : (B ^ j) ((M ^ j) v) = v :=
    LinearMap.congr_fun (pow_mul_pow_eq_one j hBM) v
  have hpow' (j : ℕ) (v) : (M ^ j) ((B ^ j) v) = v :=
    LinearMap.congr_fun (pow_mul_pow_eq_one j hMB) v
  refine ⟨k, hk, ?_⟩
  have hpick : ∀ z : Fin n → ℝ, ∃ c, ‖c - z‖ = 3 ∧ ∀ w, ‖w - c‖ ≤ 1 → w ∉ P := by
    intro z
    by_contra! hcon
    set e' := ‖e‖⁻¹ • e
    have he' : ‖e'‖ = 1 := norm_smul_inv_norm he
    have h3 : ‖(3 : ℝ) • e'‖ = 3 := by rw [norm_smul, he']; norm_num
    have h6 : ‖(6 : ℝ) • e'‖ = 6 := by rw [norm_smul, he']; norm_num
    obtain ⟨w, hw, hwP⟩ := hcon (z + (3 : ℝ) • e') (by rw [add_sub_cancel_left, h3])
    obtain ⟨w', hw', hwP'⟩ := hcon (z - (3 : ℝ) • e') (by rw [sub_sub_cancel_left, norm_neg, h3])
    have hd : w - w' = (6 : ℝ) • e' + ((w - (z + (3 : ℝ) • e')) - (w' - (z - (3 : ℝ) • e'))) := by
      module
    have h1 := (norm_sub_le (w - (z + (3 : ℝ) • e')) (w' - (z - (3 : ℝ) • e'))).trans
      (add_le_add hw hw')
    refine hP w hwP w' hwP' ?_ ?_ <;> rw [hd]
    · linarith [norm_sub_le_norm_add ((6 : ℝ) • e')
        ((w - (z + (3 : ℝ) • e')) - (w' - (z - (3 : ℝ) • e')))]
    · exact (norm_add_le _ _).trans (by linarith)
  choose pick hp1 hp2 using hpick
  let c : ℕ → Fin n → ℝ := fun j => Nat.rec (pick 0) (fun _ x => pick ((B ^ k) x)) j
  have hc (j : ℕ) : ‖c (j + 1) - (B ^ k) (c j)‖ = 3 := hp1 _
  have hcP (j : ℕ) : ∀ w, ‖w - c j‖ ≤ 1 → w ∉ P := by cases j <;> exact hp2 _
  have key : ∀ l i : ℕ, ‖(M ^ (k * l)) (c (i + l)) - c i‖ ≤ 1 := by
    intro l
    induction l with
    | zero => intro i; simp
    | succ l ih =>
      intro i
      have h2 : (M ^ (k * (l + 1))) (c (i + (l + 1))) - c i = (M ^ k)
          (((M ^ (k * l)) (c (i + 1 + l)) - c (i + 1)) + (c (i + 1) - (B ^ k) (c i))) := by
        rw [sub_add_sub_cancel, map_sub, hpow', mul_add_one, add_comm (k * l), pow_add,
          mul_apply_eq_comp, show i + (l + 1) = i + 1 + l by omega]
      rw [h2]
      refine (hkM _).trans ?_
      have := norm_add_le ((M ^ (k * l)) (c (i + 1 + l)) - c (i + 1)) (c (i + 1) - (B ^ k) (c i))
      rw [hc] at this
      linarith [ih (i + 1)]
  let K : ℕ → Set (Fin n → ℝ) := fun j => {v | ∀ i ≤ j, ‖(B ^ (k * i)) v - c i‖ ≤ 1}
  have hne (j : ℕ) : (K j).Nonempty := by
    refine ⟨(M ^ (k * j)) (c j), fun i hi => ?_⟩
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [mul_add, pow_add, mul_apply_eq_comp, hpow]
    exact key l i
  have hcl (j : ℕ) : IsClosed (K j) := by
    have : K j = ⋂ i ≤ j, {v | ‖(B ^ (k * i)) v - c i‖ ≤ 1} := by ext v; simp [K]
    rw [this]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le
      (((B ^ (k * i)).continuous_of_finiteDimensional.sub continuous_const).norm) continuous_const
  have hcomp : IsCompact (K 0) := by
    refine (isCompact_closedBall (c 0) 1).of_isClosed_subset (hcl 0) fun v hv => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    simpa using hv 0 le_rfl
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun j v hv i hi => hv i (hi.trans (Nat.le_succ j))) hne hcomp hcl
  exact ⟨v, fun j => hcP j _ (Set.mem_iInter.mp hv j j le_rfl)⟩

/-! ### Expanded subspaces -/

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [NoSmallSubgroups G] {Q : Subgroup G}

/-- A space of one-parameter subgroups that commute modulo `K` and that are expanded by `m` modulo
those of `K`. -/
structure Expanded (K : Subgroup G) (hK : IsClosed (K : Set G)) (m : G)
    (S : Submodule ℝ (Line G)) : Prop where
  /-- The space contains the one-parameter subgroups of `K`. -/
  le : lineSub K hK ≤ S
  /-- Its elements commute modulo `K`. -/
  ab : ∀ x ∈ S, ∀ y ∈ S, ∀ s t, ⁅x.fn s, y.fn t⁆ ∈ K
  /-- It is stable under conjugation by `m`. -/
  stab : ∀ x ∈ S, Ad m x ∈ S
  /-- Conjugation by the inverse of `m` contracts it modulo the one-parameter subgroups of `K`. -/
  contr : ∀ x ∈ S, ∀ f : Line G →ₗ[ℝ] ℝ, (∀ z ∈ lineSub K hK, f z = 0) →
    Tendsto (fun j : ℕ => f (Ad (m⁻¹ ^ j) x)) atTop (𝓝 0)

namespace Expanded
variable {hQ : IsTopologicallyQuasinormal Q} {K : Subgroup G} {hK : IsClosed (K : Set G)} {m : G}
  {S : Submodule ℝ (Line G)} (h : Expanded K hK m S)
include h

private lemma stab_inv : ∀ x ∈ S, Ad m⁻¹ x ∈ S := by
  intro x hx
  have hi : Function.Injective ((Ad m).restrict h.stab) := fun a b hab => Subtype.ext (by
    simpa using congrArg (Ad m⁻¹) (congrArg Subtype.val hab))
  obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.mp hi ⟨x, hx⟩
  rw [← show Ad m (y : Line G) = x from congrArg Subtype.val hy, Ad_inv_Ad]
  exact y.2

omit h in
private lemma stab_pow {g : G} (hg : ∀ x ∈ S, Ad g x ∈ S) (j : ℕ) : ∀ x ∈ S, Ad (g ^ j) x ∈ S := by
  intro x hx
  induction j with
  | zero => simpa
  | succ j ih => rw [pow_succ', Ad_mul]; exact hg _ ih

private lemma mem_nLine_of_fixed (hKN : K ≤ Nor Q) (hm : m ∈ Nor Q) {x : Line G} (hx : x ∈ S)
    {k : ℕ} (hk : 0 < k) (hfix : Ad (m ^ k) x - x ∈ nLine hQ) : x ∈ nLine hQ := by
  by_contra hn
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_le_ker_of_notMem hn
  have h1 : Ad (m⁻¹ ^ k) x - x ∈ nLine hQ := by
    have h2 := Ad_mem_nLine hfix (inv_mem (pow_mem hm k))
    rw [map_sub, Ad_inv_Ad] at h2
    rw [← neg_sub, inv_pow]
    exact Submodule.neg_mem _ h2
  have h2 (j : ℕ) : Ad (m⁻¹ ^ (k * j)) x - x ∈ nLine hQ := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h3 := Ad_mem_nLine ih (pow_mem (inv_mem hm) k)
      rw [map_sub, ← Ad_mul, ← pow_add, add_comm k, ← mul_add_one] at h3
      simpa using Submodule.add_mem _ h3 h1
  have h5 := (h.contr x hx f fun z hz => hf0 (fun t => hKN (hz t))).comp
    (tendsto_id.const_mul_atTop' hk)
  rw [show (fun j : ℕ => f (Ad (m⁻¹ ^ j) x)) ∘ (fun j : ℕ => k * id j) = fun _ => f x from
    funext fun j => sub_eq_zero.mp (by
      have h3 := hf0 (h2 j)
      rwa [LinearMap.mem_ker, map_sub] at h3)] at h5
  exact hf (tendsto_nhds_unique tendsto_const_nhds h5)

/-- Some one-parameter subgroup has a forward orbit that stays away from the normalizer. -/
private lemma exists_escape [hKn : K.Normal] (hKN : K ≤ Nor Q) (hm : m ∈ Nor Q)
    (hS : ¬ S ≤ nLine hQ) : ∃ U ∈ 𝓝 (1 : G), ∃ k : ℕ, 0 < k ∧ ∃ x ∈ S,
      ∀ j : ℕ, ∀ u ∈ U, u⁻¹ * (Ad (m ^ (k * j)) x).fn 1 ∉ Nor Q := by
  obtain ⟨s₀, hs₀, hs₀n⟩ := Set.not_subset.mp hS
  -- coordinates on `S` modulo the normalizer
  let Λ : Submodule ℝ S := (nLine hQ).comap S.subtype
  let ψ : S →ₗ[ℝ] (Fin (Module.finrank ℝ (S ⧸ Λ)) → ℝ) :=
    (Module.finBasis ℝ (S ⧸ Λ)).equivFun.toLinearMap ∘ₗ Λ.mkQ
  have hψ (s : S) : ψ s = 0 ↔ (s : Line G) ∈ nLine hQ := by
    change (Module.finBasis ℝ (S ⧸ Λ)).equivFun (Λ.mkQ s) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective ψ (LinearMap.range_eq_top.mpr
    ((Module.finBasis ℝ (S ⧸ Λ)).equivFun.surjective.comp Λ.mkQ_surjective))
  have hσ (v) : ψ (σ v) = v := LinearMap.congr_fun hσ v
  have hA {g : G} (hg : g ∈ Nor Q) (hgS : ∀ x ∈ S, Ad g x ∈ S) :
      ∃ A : Module.End ℝ (Fin (Module.finrank ℝ (S ⧸ Λ)) → ℝ), ∀ s s' : S,
        (s' : Line G) = Ad g s → ψ s' = A (ψ s) := by
    refine ⟨ψ ∘ₗ (Ad g).restrict hgS ∘ₗ σ, fun s s' hs => ?_⟩
    have h1 : ((s - σ (ψ s) : S) : Line G) ∈ nLine hQ := by rw [← hψ, map_sub, hσ, sub_self]
    have h2 := Ad_mem_nLine h1 hg
    rw [Submodule.coe_sub, map_sub, ← hs] at h2
    have h3 : ψ (s' - (Ad g).restrict hgS (σ (ψ s))) = 0 := (hψ _).mpr h2
    rw [map_sub, sub_eq_zero] at h3
    exact h3
  obtain ⟨B, hB⟩ := hA hm h.stab
  obtain ⟨M, hM⟩ := hA (inv_mem hm) h.stab_inv
  have hpow {g : G} (hgS : ∀ x ∈ S, Ad g x ∈ S) {A : Module.End ℝ _}
      (hA : ∀ s s' : S, (s' : Line G) = Ad g s → ψ s' = A (ψ s)) (j : ℕ) (s : S) :
      ∀ s' : S, (s' : Line G) = Ad (g ^ j) s → ψ s' = (A ^ j) (ψ s) := by
    induction j with
    | zero => intro s' hs; rw [show s' = s from Subtype.ext (by simpa using hs)]; simp
    | succ j ih =>
      intro s' hs
      rw [pow_succ', Ad_mul] at hs
      rw [pow_succ', mul_apply_eq_comp, ← ih ⟨_, stab_pow hgS j _ s.2⟩ rfl]
      exact hA _ _ hs
  have hBM : B * M = 1 := LinearMap.ext fun v => by
    rw [← hσ v, mul_apply_eq_comp, ← hM (σ v) ⟨_, h.stab_inv _ (σ v).2⟩ rfl, ← hB _ (σ v)] <;> simp
  have hMB : M * B = 1 := LinearMap.ext fun v => by
    rw [← hσ v, mul_apply_eq_comp, ← hB (σ v) ⟨_, h.stab _ (σ v).2⟩ rfl, ← hM _ (σ v)] <;> simp
  have hlim (v) : Tendsto (fun j : ℕ => (M ^ j) v) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    obtain ⟨F, hF⟩ := LinearMap.exists_extend ((LinearMap.proj i) ∘ₗ ψ)
    have hF (s : S) : F s = ψ s i := LinearMap.congr_fun hF s
    refine (h.contr (σ v) (σ v).2 F fun z hz => ?_).congr fun j => ?_
    · rw [hF ⟨z, h.le hz⟩, (hψ _).mpr fun t => hKN (hz t), Pi.zero_apply]
    · rw [← hσ v, ← hpow h.stab_inv hM j (σ v) ⟨_, stab_pow h.stab_inv j _ (σ v).2⟩ rfl, ← hF,
        hσ]
  -- differences of moderate size stay away from the normalizer
  let g : (Fin (Module.finrank ℝ (S ⧸ Λ)) → ℝ) → G := fun v => ((σ v : S) : Line G).fn 1
  have hg : Continuous g := (continuous_fn 1).comp
    (S.subtype ∘ₗ σ).continuous_of_finiteDimensional
  have hD : IsCompact {v : Fin (Module.finrank ℝ (S ⧸ Λ)) → ℝ | 4 ≤ ‖v‖ ∧ ‖v‖ ≤ 8} :=
    (isCompact_closedBall 0 8).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun v hv => by
          rw [mem_closedBall_zero_iff]; exact hv.2
  have hU : ∀ᶠ p : G × G in 𝓝 1 ×ˢ 𝓝 1,
      ∀ v ∈ {v | 4 ≤ ‖v‖ ∧ ‖v‖ ≤ 8}, p.1⁻¹ * g v * p.2 ∉ Nor Q := by
    rw [← nhds_prod_eq]
    refine hD.eventually_forall_of_forall_eventually fun v hv => ?_
    refine ((isClosed_normalizer hQ.1).isOpen_compl.preimage (f := fun z : (G × G) ×
      (Fin (Module.finrank ℝ (S ⧸ Λ)) → ℝ) => z.1.1⁻¹ * g z.2 * z.1.2) (by fun_prop)).mem_nhds ?_
    intro hn
    have h1 := (hψ (σ v)).mpr (mem_nLine_of_ne one_ne_zero (by simpa [g] using hn))
    have h2 := hv.1
    rw [← hσ v, h1, norm_zero] at h2
    norm_num at h2
  obtain ⟨U, hU, hUD⟩ := mem_prod_same_iff.mp hU
  obtain ⟨k, hk, v, hv⟩ := exists_orbit_avoiding hBM hMB hlim (e := ψ ⟨s₀, hs₀⟩)
    (fun h0 => hs₀n ((hψ _).mp h0))
    (P := {v | ∃ s : S, ψ s = v ∧ ∃ u ∈ U, u⁻¹ * (s : Line G).fn 1 ∈ Nor Q}) (by
      rintro _ ⟨s, rfl, u, hu, hus⟩ _ ⟨s', rfl, u', hu', hus'⟩ h4 h8
      refine hUD (Set.mk_mem_prod hu hu') (ψ s - ψ s') ⟨h4, h8⟩ ?_
      let r : S := s - s' - σ (ψ s - ψ s')
      have hr : (r : Line G) ∈ nLine hQ := by
        rw [← hψ]
        simp only [r, map_sub, hσ, sub_self]
      have hsum : (s : Line G) = (σ (ψ s - ψ s') : S) + ((s' : Line G) + r) := by
        simp only [r, Submodule.coe_sub]
        abel
      have e1 := add_fn_mod hK (h.ab _ (σ (ψ s - ψ s')).2 _ (S.add_mem s'.2 r.2)) 1
      have e2 := add_fn_mod hK (h.ab _ s'.2 _ r.2) 1
      rw [← hsum] at e1
      convert mul_mem (mul_mem (mul_mem (mul_mem hus (hKN e1)) (hKN e2)) (inv_mem (hr 1)))
        (inv_mem hus') using 1
      simp only [g]
      group)
  refine ⟨U, hU, k, hk, σ v, (σ v).2, fun j u hu hn => hv j ⟨⟨_, stab_pow h.stab _ _ (σ v).2⟩,
    ?_, u, hu, hn⟩⟩
  rw [hpow h.stab hB (k * j) (σ v) _ rfl, hσ]

private lemma mem_nLine_of_conj [K.Normal] (hKN : K ≤ Nor Q) (hm : m ∈ Nor Q) {x : Line G}
    (hx : x ∈ S) {k : ℕ} (hk : 0 < k) (hg : (x.fn 1)⁻¹ * m ^ k * x.fn 1 ∈ Nor Q) :
    x ∈ nLine hQ := by
  refine h.mem_nLine_of_fixed hKN hm hx hk (mem_nLine_of_ne one_ne_zero ?_)
  have hxk := stab_pow h.stab k x hx
  have h1 := sub_fn_mod hK (h.ab _ hxk _ hx) 1
  have h2 := h.ab _ hxk _ hx 1 (-1)
  rw [x.neg] at h2
  set a := (Ad (m ^ k) x).fn 1 with ha
  have h3 : (x.fn 1)⁻¹ * a ∈ Nor Q := by
    convert mul_mem hg (inv_mem (pow_mem hm k)) using 1
    rw [ha, Ad_fn]; group
  convert mul_mem (mul_mem (hKN h2) h3) (inv_mem (hKN h1)) using 1
  rw [commutatorElement_def]; group

omit h in
private lemma mem_nLine_of_nhds {c z : G} (hz : {y | c * y ∈ Nor Q} ∈ 𝓝 z) (a : Line G) :
    a ∈ nLine hQ := by
  have h1 : Tendsto (fun t => z * a.fn t) (𝓝 0) (𝓝 z) := by
    simpa [a.zero] using (a.cont.tendsto 0).const_mul z
  obtain ⟨t, ht0, ht⟩ := (h1.eventually hz).exists_gt
  have hcz : z ∈ {y | c * y ∈ Nor Q} := mem_of_mem_nhds hz
  refine mem_nLine_of_ne (ne_of_gt ht0) ?_
  rwa [← mul_assoc, (Nor Q).mul_mem_cancel_left hcz] at ht

omit h in
/-- Lines that tend to zero modulo `K`, corrected by lines of `K`. -/
private lemma tendsto_projection {E : Line G →ₗ[ℝ] Line G} (hE0 : ∀ z ∈ lineSub K hK, E z = 0)
    {x : ℕ → Line G} (hx : ∀ f : Line G →ₗ[ℝ] ℝ, (∀ z ∈ lineSub K hK, f z = 0) →
      Tendsto (fun j => f (x j)) atTop (𝓝 0)) :
    Tendsto (fun j => (E (x j)).fn 1) atTop (𝓝 1) := by
  have h1 : Tendsto (fun j => E (x j)) atTop (𝓝 0) := tendsto_zero_of_functionals fun f =>
    hx (f ∘ₗ E) fun z hz => by rw [LinearMap.comp_apply, hE0 z hz, map_zero]
  have h2 := (continuous_fn (G := G) 1).tendsto 0
  rw [zero_fn] at h2
  exact h2.comp h1

/-- If the conjugates of powers of `m` by expanded one-parameter subgroups generate the group modulo
the normalizer, then the expanded one-parameter subgroups lie in the normalizer. -/
private lemma le_of_dense [hKn : K.Normal] (hKN : K ≤ Nor Q) (hm : m ∈ Nor Q)
    (hgen : ∀ k : ℕ, 0 < k → ∀ x ∈ S, x ∉ nLine hQ → ∀ X : Set G, IsClosed X →
      (∀ j : ℤ, ∀ y ∈ Nor Q, ((x.fn 1)⁻¹ * m ^ k * x.fn 1) ^ j * y ∈ X) → ∀ g, g ∈ X) :
    S ≤ nLine hQ := by
  by_contra hS
  obtain ⟨U, hU, k, hk, x, hx, hxU⟩ := h.exists_escape hKN hm hS
  have hxn : x ∉ nLine hQ := fun hxn => hxU 0 1 (mem_of_mem_nhds hU) (by simpa using hxn 1)
  have hgen' := hgen k hk x hx hxn
  set p := x.fn 1 with hp
  set g := p⁻¹ * m ^ k * p with hg
  have hN := isClosed_normalizer hQ.1
  have hpow (j : ℤ) : p * g ^ j = (m ^ k) ^ j * p := by
    have := conj_zpow (i := j) (a := p⁻¹) (b := m ^ k)
    rw [inv_inv] at this
    rw [hg, this]; group
  -- the set `O` contains no positive power of `g` modulo the normalizer
  let O : Set G := (fun z => p * z) ⁻¹' (interior U * (Nor Q : Set G))
  have hO : IsOpen O := (isOpen_interior.mul_right).preimage (continuous_const_mul p)
  have hjO (j : ℕ) (y : G) (hy : y ∈ Nor Q) : g ^ (j : ℤ) * y ∉ O := by
    rintro ⟨u, hu, n, hn, he⟩
    refine hxU j u (interior_subset hu) ?_
    change u * n = p * (g ^ (j : ℤ) * y) at he
    rw [← mul_assoc, hpow, zpow_natCast, ← pow_mul] at he
    convert mul_mem (mul_mem hn (inv_mem hy)) (inv_mem (pow_mem hm (k * j))) using 1
    rw [Ad_fn, ← hp, eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq, ← mul_right_inj u, he]
    group
  -- negative powers of `g` tend to `p⁻¹` modulo the normalizer
  obtain ⟨E, hE0, hE⟩ := exists_projection (lineSub K hK)
  let w : ℕ → Line G := fun i => E (Ad (m⁻¹ ^ (k * i)) x)
  have hw : Tendsto (fun i => (w i).fn 1) atTop (𝓝 1) := tendsto_projection hE0 fun f hf =>
    (h.contr x hx f hf).comp (tendsto_id.const_mul_atTop' hk)
  have hwN (i : ℕ) (y : G) (hy : y ∈ Nor Q) :
      ((w i).fn 1)⁻¹ * (p * (g ^ (-(i : ℤ)) * y)) ∈ Nor Q := by
    have h1 : ((w i).fn 1)⁻¹ * ((w i).fn 1 * ((Ad (m⁻¹ ^ (k * i)) x).fn 1)⁻¹)⁻¹ *
        ((w i).fn 1)⁻¹⁻¹ ∈ K := hKn.conj_mem _ (inv_mem (mul_inv_mem_of_sub_mem (hE _) 1)) _
    convert mul_mem (hKN h1) (mul_mem (pow_mem (inv_mem hm) (k * i)) hy) using 1
    rw [← mul_assoc p, hpow, zpow_neg, zpow_natCast, ← pow_mul, ← inv_pow, Ad_fn, hp]
    group
  -- countably many translates of the normalizer cover `O`
  let c : Option ℕ → G := fun o => o.elim p (g ^ ·)
  have hcov : ∀ z ∈ O, ∃ o, c o * z ∈ Nor Q := by
    intro z hz
    by_contra! hcon
    obtain ⟨C, hC, hC1, hCs⟩ := exists_compact_subset isOpen_interior
      (mem_interior_iff_mem_nhds.mpr ((hN.isOpen_compl.preimage
        (f := fun u : G => u⁻¹ * (p * z)) (by fun_prop)).mem_nhds
          (show (1 : G)⁻¹ * (p * z) ∉ Nor Q by simpa [c] using hcon none)))
    obtain ⟨I, hI⟩ := eventually_atTop.mp (hw (mem_interior_iff_mem_nhds.mp hC1))
    let X : Set G := ((fun z => p * z) ⁻¹' (C * (Nor Q : Set G)) ∪
      ⋃ i ∈ Finset.range I, (fun z => g ^ i * z) ⁻¹' (Nor Q : Set G)) ∪ Oᶜ
    have hX : IsClosed X :=
      (((IsClosed.mul_left_of_isCompact hN hC).preimage (continuous_const_mul p)).union
        ((Finset.range I).finite_toSet.isClosed_biUnion fun i _ =>
          hN.preimage (continuous_const_mul _))).union hO.isClosed_compl
    have hXm : ∀ j : ℤ, ∀ y ∈ Nor Q, g ^ j * y ∈ X := by
      intro j y hy
      obtain ⟨i, rfl | rfl⟩ := j.eq_nat_or_neg
      · exact Or.inr (hjO i y hy)
      · refine Or.inl ?_
        by_cases hi : i < I
        · exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, by simpa using hy⟩)
        · exact Or.inl ⟨(w i).fn 1, hI i (not_lt.mp hi), _, hwN i y hy, mul_inv_cancel_left _ _⟩
    rcases hgen' X hX hXm z with (⟨c, hc, n, hn, he⟩ | h2) | h3
    · refine interior_subset (hCs hc) ?_
      change c * n = p * z at he
      change c⁻¹ * (p * z) ∈ Nor Q
      rwa [← he, inv_mul_cancel_left]
    · obtain ⟨i, _, hi⟩ := Set.mem_iUnion₂.mp h2
      exact hcon (some i) hi
    · exact h3 hz
  -- by the Baire property one of them has interior points
  let f : Option (Option ℕ) → Set G := fun o => o.elim Oᶜ fun o => {z | c o * z ∈ Nor Q}
  have hf : ∀ o, IsClosed (f o) := by
    rintro (_ | o)
    exacts [hO.isClosed_compl, hN.preimage (continuous_const_mul _)]
  have hfu : ⋃ o, f o = Set.univ := Set.eq_univ_iff_forall.mpr fun z => Set.mem_iUnion.mpr (by
    by_cases hz : z ∈ O
    · exact (hcov z hz).imp' some fun _ => id
    · exact ⟨none, hz⟩)
  obtain ⟨z, hzO, hz⟩ := (dense_iUnion_interior_of_closed hf hfu).inter_open_nonempty O hO
    ⟨p⁻¹, 1, mem_interior_iff_mem_nhds.mpr hU, 1, (Nor Q).one_mem, by simp⟩
  obtain ⟨_ | o, ho⟩ := Set.mem_iUnion.mp hz
  · exact interior_subset ho hzO
  · exact hxn (mem_nLine_of_nhds (mem_interior_iff_mem_nhds.mp ho) x)

private lemma dense_of_line [K.Normal] (hF : Full hQ) (hKN : K ≤ Nor Q) {y : Line G}
    (hy : y ∈ nLine hQ) (hm : y.fn 1 = m) {k : ℕ} (hk : 0 < k) {x : Line G} (hx : x ∈ S)
    (hxn : x ∉ nLine hQ) {X : Set G} (hX : IsClosed X)
    (hXm : ∀ j : ℤ, ∀ y ∈ Nor Q, ((x.fn 1)⁻¹ * m ^ k * x.fn 1) ^ j * y ∈ X) (g : G) : g ∈ X := by
  have hb1 : (Ad (x.fn 1)⁻¹ ((k : ℝ) • y)).fn 1 = (x.fn 1)⁻¹ * m ^ k * x.fn 1 := by
    rw [Ad_fn, smul_fn, inv_inv, y.npow, hm]
  have hb : Ad (x.fn 1)⁻¹ ((k : ℝ) • y) ∉ nLine hQ := fun hb =>
    hxn (h.mem_nLine_of_conj hKN (by rw [← hm]; exact hy 1) hx hk (by rw [← hb1]; exact hb 1))
  refine mem_of_mem_hull hQ (g := (Ad (x.fn 1)⁻¹ ((k : ℝ) • y)).fn 1)
    (by rw [hF.hull_eq_top hb]; trivial) hX fun j q hq => ?_
  rw [hb1]
  exact hXm j q (Subgroup.le_normalizer hq)

private lemma dense_of_mem [hKn : K.Normal] (hF : Full hQ) (hKN : K ≤ Nor Q) (hm : m ∈ Q) {k : ℕ}
    (hk : 0 < k) {x : Line G} (hx : x ∈ S) (hxn : x ∉ nLine hQ) {X : Set G} (hX : IsClosed X)
    (hXm : ∀ j : ℤ, ∀ y ∈ Nor Q, ((x.fn 1)⁻¹ * m ^ k * x.fn 1) ^ j * y ∈ X) (g : G) : g ∈ X := by
  have hmN := Subgroup.le_normalizer (H := Q) hm
  set p := x.fn 1 with hp
  set c := p⁻¹ * m ^ k * p with hc
  let H := (hull Q c ⊔ K).topologicalClosure
  have hH : IsClosed (H : Set G) := Subgroup.isClosed_topologicalClosure _
  have hKH : K ≤ H := le_sup_right.trans (Subgroup.le_topologicalClosure _)
  have hhH : hull Q c ≤ H := le_sup_left.trans (Subgroup.le_topologicalClosure _)
  have hQH : Q ≤ H := (le_hull Q c).trans hhH
  have hHX : (H : Set G) ⊆ X := by
    refine closure_minimal ?_ hX
    rw [Subgroup.mul_normal]
    rintro _ ⟨y, hy, κ, hκ, rfl⟩
    refine mem_of_mem_hull hQ hy (hX.preimage (continuous_mul_const κ)) fun j q hq => ?_
    rw [Set.mem_preimage, mul_assoc]
    exact hXm j _ (mul_mem (Subgroup.le_normalizer hq) (hKN hκ))
  suffices hH : H = ⊤ from hHX (by rw [hH]; trivial)
  -- a one-parameter subgroup outside the normalizer with a value in `H`
  have hxk := stab_pow h.stab_inv k x hx
  let x' := x - Ad (m⁻¹ ^ k) x
  have hx'n : x' ∉ nLine hQ := fun hn => hxn (h.mem_nLine_of_fixed hKN hmN hx hk (by
    have h1 := Ad_mem_nLine hn (pow_mem hmN k)
    rwa [map_sub, inv_pow, Ad_Ad_inv] at h1))
  have hx'H : x'.fn 1 ∈ H := by
    set a := (Ad (m⁻¹ ^ k) x).fn 1 with ha
    have h1 : (x'.fn 1)⁻¹ * (p * a⁻¹) ∈ K := sub_fn_mod hK (h.ab _ hx _ hxk) 1
    have h2 : ⁅p, a⁻¹⁆ ∈ K := by
      have h3 := h.ab _ hx _ hxk 1 (-1)
      rwa [Line.neg] at h3
    have h3 : a⁻¹ * p ∈ H := by
      convert mul_mem (hQH (inv_mem (pow_mem hm k))) (hhH (mem_hull Q c)) using 1
      rw [ha, Ad_fn, hc, hp, inv_pow]; group
    convert mul_mem (mul_mem (hKH h2) h3) (inv_mem (hKH h1)) using 1
    rw [commutatorElement_def]; group
  -- its contracted images are small, so `H` contains a one-parameter subgroup outside
  obtain ⟨E, hE0, hE⟩ := exists_projection (lineSub K hK)
  obtain ⟨W, hW, hWH⟩ := exists_mem_lineSub hH
  obtain ⟨i, hi⟩ := ((tendsto_projection hE0
    (h.contr x' (S.sub_mem hx hxk))).eventually hW).exists
  have hmi : m⁻¹ ^ i ∈ H := hQH (pow_mem (inv_mem hm) i)
  obtain ⟨a, ha, ha1⟩ := hWH _ (by
    have h1 := mul_mem (hKH (mul_inv_mem_of_sub_mem (hK := hK) (hE (Ad (m⁻¹ ^ i) x')) 1))
      (mul_mem (mul_mem hmi hx'H) (inv_mem hmi))
    rwa [← Ad_fn, inv_mul_cancel_right] at h1) hi
  refine hF.dense a (fun han => hx'n ?_) H hH hQH ha
  have h1 : E (Ad (m⁻¹ ^ i) x') ∈ nLine hQ := mem_nLine_of_ne one_ne_zero (ha1 ▸ han 1)
  have h2 : Ad (m⁻¹ ^ i) x' ∈ nLine hQ := by
    simpa using Submodule.sub_mem _ h1
      (show E (Ad (m⁻¹ ^ i) x') - Ad (m⁻¹ ^ i) x' ∈ nLine hQ from fun t => hKN (hE _ t))
  have h3 := Ad_mem_nLine h2 (pow_mem hmN i)
  rwa [inv_pow, Ad_Ad_inv] at h3

/-- Let `Q` be in general position and let the closed normal subgroup `K` lie in the normalizer. A
space expanded modulo `K` by an element of `Q`, or by a value of a one-parameter subgroup of the
normalizer, lies in the normalizer. -/
theorem le_nLine [K.Normal] (hF : Full hQ) (hKN : K ≤ Nor Q)
    (hm : m ∈ Q ∨ ∃ y ∈ nLine hQ, y.fn 1 = m) : S ≤ nLine hQ := by
  rcases hm with hm | ⟨y, hy, hm⟩
  · exact h.le_of_dense hKN (Subgroup.le_normalizer hm)
      fun k hk x hx hxn X hX hXm => h.dense_of_mem hF hKN hm hk hx hxn hX hXm
  · exact h.le_of_dense hKN (by rw [← hm]; exact hy 1)
      fun k hk x hx hxn X hX hXm => h.dense_of_line hF hKN hy hm hk hx hxn hX hXm

end Expanded

end MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal
