/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MobiusMaximal.Regularity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp

/-!
# Interpolation on the line

Consider an orbit of a finite tuple that fails to approximate a prescribed increasing image,
although each smaller tuple succeeds. Varying just one endpoint then leaves the closed orbit.
A weighted nearest point gives a supporting inequality whose coefficient at that endpoint is
nonzero. Applying this at each end forces affine rigidity.
-/

open Set Filter Topology Metric

noncomputable section

namespace MobiusMaximal

variable {n : ℕ} {K U : Set (Fin n → ℝ)} {j : Fin n} {A p : Fin n → ℝ}

private def normalAt (K : Set (Fin n → ℝ)) (j : Fin n) (u : Fin n → ℝ) : Prop :=
  ∃ w : Fin n → ℝ, w j ≠ 0 ∧ ∀ v ∈ K,
    (∑ i, w i * (v i - u i)) ≤ ∑ i, (v i - u i) ^ 2

-- Downweight the moving coordinate. The other coordinates then stay so close to the
-- exterior point that the moving coordinate cannot agree with it at a minimizer.
private lemma weighted_normal (hK : IsClosed K) (hA : A ∈ K) (hp : p ∉ K)
    (he : ∀ i, i ≠ j → A i = p i) :
    ∃ u ∈ K, dist u p ≤ dist A p ∧ normalAt K j u := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl p hp
  let r := |A j - p j|
  have hsmall : ∀ᶠ c : ℝ in 𝓝[>] 0, c * r ^ 2 < δ ^ 2 := by
    have hc : Continuous (fun c : ℝ => c * r ^ 2) := by fun_prop
    exact (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.eventually_lt_const
      (by simpa using sq_pos_of_pos hδ)
  obtain ⟨c, hc, hc', hcr⟩ := ((show ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c from self_mem_nhdsWithin).and
    ((eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds zero_lt_one)).and hsmall)).exists
  let m (i : Fin n) := if i = j then c else 1
  have hm (i) : c ≤ m i ∧ m i ≤ 1 := by unfold m; split <;> simp [hc'.le]
  let D (u : Fin n → ℝ) := ∑ i, m i * (u i - p i) ^ 2
  have hD : Continuous D := by unfold D; fun_prop
  have hDA : D A = c * r ^ 2 := by
    rw [show D A = m j * (A j - p j) ^ 2 from Finset.sum_eq_single j
      (fun i _ hi => by rw [he i hi, sub_self]; ring) (by simp)]
    simp [m, r]
  have hcoord (u : Fin n → ℝ) (i) : m i * (u i - p i) ^ 2 ≤ D u := by
    exact Finset.single_le_sum (f := fun k => m k * (u k - p k) ^ 2)
      (fun k _ => mul_nonneg (hc.le.trans (hm k).1) (sq_nonneg _)) (Finset.mem_univ i)
  have hd (u) (hu : D u ≤ D A) : dist u p ≤ dist A p := by
    refine (dist_pi_le_iff dist_nonneg).mpr fun i => ?_
    have hi : c * (u i - p i) ^ 2 ≤ c * r ^ 2 := by
      rw [← hDA]
      exact (mul_le_mul_of_nonneg_right (hm i).1 (sq_nonneg _)).trans ((hcoord u i).trans hu)
    rw [Real.dist_eq]
    exact (abs_le_of_sq_le_sq (le_of_mul_le_mul_left hi hc) (abs_nonneg _)).trans
      (by simpa only [Real.dist_eq, r] using dist_le_pi_dist A p j)
  obtain ⟨u, ⟨_, hu⟩, hmin⟩ := ((isCompact_closedBall p (dist A p)).inter_right hK).exists_isMinOn
    ⟨A, mem_closedBall.mpr le_rfl, hA⟩ hD.continuousOn
  have hmin' : D u ≤ D A := hmin ⟨mem_closedBall.mpr le_rfl, hA⟩
  have hne : u j ≠ p j := by
    intro h
    apply hball _ hu
    refine mem_ball.mpr ((dist_pi_lt_iff hδ).mpr fun i => ?_)
    by_cases hij : i = j
    · simpa [hij, h] using hδ
    have hi := (hcoord u i).trans_lt (hmin'.trans_lt (hDA.trans_lt hcr))
    rw [Real.dist_eq]
    exact abs_lt_of_sq_lt_sq (by simpa [m, hij] using hi) hδ.le
  refine ⟨u, hu, hd u hmin', fun i => 2 * m i * (p i - u i),
    mul_ne_zero (mul_ne_zero two_ne_zero (hc.trans_le (hm j).1).ne') (sub_ne_zero.mpr hne.symm), ?_⟩
  intro v hv
  have hle : D u ≤ D v := by
    rcases le_total (D v) (D A) with ha | ha
    · exact hmin ⟨mem_closedBall.mpr (hd v ha), hv⟩
    · exact hmin'.trans ha
  have hsum : (∑ i, 2 * m i * (p i - u i) * (v i - u i)) ≤
      (∑ i, (v i - u i) ^ 2) + D u - D v := by
    unfold D
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    linarith [mul_le_mul_of_nonneg_right (hm i).2 (sq_nonneg (v i - u i))]
  linarith

private lemma axial_normal (hK : IsClosed K) (hU : IsOpen U) (hA : A ∈ K) (hp : p ∉ K)
    (he : ∀ i, i ≠ j → A i = p i)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (fun i => (1 - t) * A i + t * p i) ∈ U) :
    ∃ u ∈ K, u ∈ U ∧ normalAt K j u := by
  let F (t : ℝ) (i : Fin n) := (1 - t) * A i + t * p i
  have hc : Continuous F := by unfold F; fun_prop
  have h0 : F 0 = A := by ext i; simp [F]
  have h1 : F 1 = p := by ext i; simp [F]
  let S := F ⁻¹' K
  have hs : IsClosed S := hK.preimage hc
  by_contra hn
  have hsub : Icc (0 : ℝ) 1 ⊆ interior S ∪ Sᶜ := by
    intro t ht
    by_cases h : t ∈ S
    · left
      obtain ⟨ε, hε, hu⟩ := Metric.isOpen_iff.mp hU (F t) (hseg t ht)
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [hc.continuousAt (x := t) |>.preimage_mem_nhds
        (Metric.ball_mem_nhds (F t) (half_pos hε))] with v hv
      by_contra hv'
      have hdist : dist (F v) (F t) < ε / 2 := hv
      have he' (i : Fin n) (hi : i ≠ j) : F t i = F v i := by
        unfold F; rw [he i hi]; ring
      obtain ⟨u, huk, hd, hnormal⟩ := weighted_normal hK (show F t ∈ K from h)
        (show F v ∉ K from hv') he'
      rw [dist_comm (F t)] at hd
      exact hn ⟨u, huk, hu (mem_ball.mpr (by linarith [dist_triangle u (F v) (F t)])), hnormal⟩
    · exact .inr h
  have hdis : Disjoint (interior S) Sᶜ :=
    Set.disjoint_left.mpr fun _ hx hx' => hx' (interior_subset hx)
  rcases isPreconnected_Icc.subset_or_subset isOpen_interior hs.isOpen_compl hdis hsub with h | h
  · have he' : (1 : ℝ) ∈ S := interior_subset (h (right_mem_Icc.mpr zero_le_one))
    change F 1 ∈ K at he'
    exact hp (h1 ▸ he')
  · have he' : F 0 ∉ K := h (left_mem_Icc.mpr zero_le_one)
    exact he' (h0.symm ▸ hA)

private def chamber (a : Fin n → ℝ) := {u : Fin n → ℝ | ∀ i k, a i < a k → u i < u k}

private lemma chamber_open (a : Fin n → ℝ) : IsOpen (chamber a) := by
  simp only [chamber, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply i) (continuous_apply k)

private lemma normal_support {a u : Fin n → ℝ} {w : Fin n → ℝ} {g : ℝ ≃o ℝ}
    (hn : ∀ v ∈ K, (∑ i, w i * (v i - u i)) ≤ ∑ i, (v i - u i) ^ 2)
    (hK : ∀ b t : ℝ, 0 < t → (fun i => (g (t * u i + b) - b) / t) ∈ K)
    (ha : ∀ i, a i = u i - u j) : Supports Finset.univ a w g := by
  intro x t ht
  let b := x - t * u j
  have he (i) : (g (t * u i + b) - b) / t - u i = shift g (a i * t + x) / t := by
    have harg : a i * t + x = t * u i + b := by rw [ha]; unfold b; ring
    rw [shift, harg]
    field_simp
    ring
  have h := hn _ (hK b t ht)
  simp only [he, div_pow, ← mul_div_assoc, ← Finset.sum_div] at h
  rw [← Finset.sum_div]
  rw [div_le_div_iff₀ ht (sq_pos_of_pos ht)] at h
  rw [le_div_iff₀ ht]
  apply le_of_mul_le_mul_right _ ht
  linarith

variable {H : Set (ℝ → ℝ)} {f : ℝ ≃o ℝ}

private lemma closed_orbit_support {a : Fin n → ℝ} (ha : Function.Injective a)
    (hne : Nonempty (Fin n)) (hn : ∀ j, ∃ u ∈ K, u ∈ chamber a ∧ normalAt K j u)
    (hk : ∀ u ∈ K, ∀ τ b t : ℝ, 0 < t →
      (fun i => (flow f τ (t * u i + b) - b) / t) ∈ K) : EndSupports f := by
  intro left
  have hj : ∃ j, ∀ i, if left then a j ≤ a i else a i ≤ a j := by
    cases left
    · obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image a (by exact Finset.univ_nonempty)
      exact ⟨j, fun i => by simpa using hj i (Finset.mem_univ _)⟩
    · obtain ⟨j, _, hj⟩ := Finset.univ.exists_min_image a (by exact Finset.univ_nonempty)
      exact ⟨j, fun i => by simpa using hj i (Finset.mem_univ _)⟩
  obtain ⟨j, hj⟩ := hj
  obtain ⟨u, hu, ho, w, hw, hn'⟩ := hn j
  have hm (i k : Fin n) (h : a i ≤ a k) : u i ≤ u k := by
    rcases h.eq_or_lt with he | he
    · exact (congrArg u (ha he)).le
    · exact (ho i k he).le
  refine ⟨n, j, fun i => u i - u j, w, ?_, sub_self _, hw, ?_, fun τ =>
    normal_support (j := j) hn' (hk u hu τ) (fun _ => rfl)⟩
  · intro i k h
    have he : u i = u k := sub_left_inj.mp h
    by_contra hne'
    rcases lt_or_gt_of_ne (ha.ne hne') with h' | h'
    · exact (ho i k h').ne he
    · exact (ho k i h').ne he.symm
  · intro i
    specialize hj i
    split at hj <;> rename_i h <;> simp only [h, ite_true, Bool.false_eq_true, ite_false]
    · exact sub_nonneg.mpr (hm _ _ hj)
    · exact sub_nonpos.mpr (hm _ _ hj)

private lemma flow_invariant (hcomp : ∀ g ∈ H, ∀ h ∈ H, g ∘ h ∈ H)
    (hAff : ∀ a b : ℝ, 0 < a → (fun x => a * x + b) ∈ H)
    (hf : ⇑f ∈ H) (hi : ⇑f.symm ∈ H) (a : Fin n → ℝ) :
    ∀ u ∈ closure ((fun g : ℝ → ℝ => g ∘ a) '' H), ∀ τ b t : ℝ, 0 < t →
      (fun i => (flow f τ (t * u i + b) - b) / t) ∈
        closure ((fun g : ℝ → ℝ => g ∘ a) '' H) := by
  intro u hu τ b t ht
  have hadd : (fun x : ℝ => x + τ) ∈ H := by simpa using hAff 1 τ one_pos
  have hinv : (fun x : ℝ => (x - b) / t) ∈ H := by
    convert hAff t⁻¹ (-b / t) (inv_pos.mpr ht) using 1
    ext x; ring
  let T (x : ℝ) := (flow f τ (t * x + b) - b) / t
  have hT : T ∈ H := hcomp _ hinv _ (hcomp _ hf _ (hcomp _ hadd _
    (hcomp _ hi _ (hAff t b ht))))
  have hm : MapsTo (fun v : Fin n → ℝ => T ∘ v) ((fun g : ℝ → ℝ => g ∘ a) '' H)
      ((fun g : ℝ → ℝ => g ∘ a) '' H) := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨T ∘ g, hcomp _ hT _ hg, rfl⟩
  have hc : Continuous (fun v : Fin n → ℝ => T ∘ v) := by
    apply continuous_pi
    intro i
    change Continuous (fun v : Fin n → ℝ => (flow f τ (t * v i + b) - b) / t)
    fun_prop
  exact hm.closure hc hu

/-- A composition-closed family of increasing real functions containing the positive affine
maps, a non-affine increasing bijection and its inverse approximates each strictly increasing
real map on every finite subset of the line. -/
public theorem approximate_finite (hmono : ∀ g ∈ H, StrictMono g)
    (hcomp : ∀ g ∈ H, ∀ h ∈ H, g ∘ h ∈ H)
    (hAff : ∀ a b : ℝ, 0 < a → (fun x => a * x + b) ∈ H)
    (hf : ⇑f ∈ H) (hi : ⇑f.symm ∈ H)
    (hne : ¬∃ a b : ℝ, 0 < a ∧ ∀ x : ℝ, f x = a * x + b)
    (B : ℝ → ℝ) (hB : StrictMono B) (s : Finset ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ g ∈ H, ∀ x ∈ s, |g x - B x| < ε := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro ε hε
    by_contra hbad
    have hs : s.Nonempty := by
      by_contra! hempty
      exact hbad ⟨_, hf, by simp [hempty]⟩
    let a (i : Fin s.card) := (s.equivFin.symm i).val
    have ha : Function.Injective a := Subtype.val_injective.comp s.equivFin.symm.injective
    have hn : Nonempty (Fin s.card) := ⟨⟨0, Finset.card_pos.mpr hs⟩⟩
    let K := closure ((fun g : ℝ → ℝ => g ∘ a) '' H)
    have hK : IsClosed K := isClosed_closure
    have htarget : B ∘ a ∉ K := by
      intro h
      obtain ⟨_, ⟨g, hg, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp h ε hε
      refine hbad ⟨g, hg, fun x hx => ?_⟩
      have hh := (dist_pi_lt_iff hε).mp hd (s.equivFin ⟨x, hx⟩)
      simpa [a, Real.dist_eq, abs_sub_comm] using hh
    have hu : B ∘ a ∈ chamber a := fun _ _ h => hB h
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
      ((chamber_open a).inter hK.isOpen_compl) _ (show B ∘ a ∈ chamber a ∩ Kᶜ from ⟨hu, htarget⟩)
    have hnrm (j : Fin s.card) : ∃ u ∈ K, u ∈ chamber a ∧ normalAt K j u := by
      obtain ⟨g, hg, happ⟩ := ih _ (Finset.erase_ssubset (show a j ∈ s from
        (s.equivFin.symm j).property)) δ hδ
      let A := g ∘ a
      let p := Function.update A j (B (a j))
      have hA : A ∈ K := subset_closure ⟨g, hg, rfl⟩
      have he (i) (hi : i ≠ j) : A i = p i := (Function.update_of_ne hi _ _).symm
      have hp : p ∈ ball (B ∘ a) δ := by
        refine mem_ball.mpr ((dist_pi_lt_iff hδ).mpr fun i => ?_)
        by_cases hij : i = j
        · simpa [p, hij] using hδ
        rw [← he i hij, Real.dist_eq]
        exact happ (a i) (Finset.mem_erase.mpr ⟨ha.ne hij, (s.equivFin.symm i).property⟩)
      obtain ⟨hpo, hpk⟩ := hball hp
      refine axial_normal hK (chamber_open a) hA hpk he ?_
      intro t ht i k hik
      have h₁ : A i < A k := hmono _ hg hik
      have h₂ : p i < p k := hpo i k hik
      rcases ht.1.eq_or_lt with h | h
      · rw [← h]; simpa using h₁
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.mpr ht.2))
          (mul_lt_mul_of_pos_left h₂ h)
    exact hne (affine_of_endSupports
      (closed_orbit_support ha hn hnrm (flow_invariant hcomp hAff hf hi a))
      (closed_orbit_support ha hn hnrm (flow_invariant hcomp hAff hi hf a)))

end MobiusMaximal
