/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Connected.Basic
import MathlibExt.Topology.Compactness.CompactIntersections
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A global attractor for a pulsed consumer–resource system

A bound on the resource does not make a rectangle invariant: at intermediate resource
levels consumers can grow. Instead, allow large consumer populations only in the part
of the rectangle where the resource is scarce.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Dynamics.Pulse

open Set Filter Topology

local notation "Q" => Set.prod (Ici (0 : ℝ)) (Ici (0 : ℝ))

/-- Pulse parameters: survival fractions strictly between zero and one, positive
consumption coefficients, positive group defense and positive recruitment.

Source: J. Arroyo-Esquivel, A. Hastings, M. L. Baskett, "Characterizing long transients in
consumer-resource systems with group defense and discrete reproductive pulses", Bulletin of
Mathematical Biology (2022), Model section (Eqs. (1)–(5)) and Theorem 2,
<https://doi.org/10.1007/s11538-022-01059-7>, PMCID PMC9376152 (not read; unverified) -/
structure Data where
  /-- Consumer survival between pulses. -/
  dp : ℝ
  /-- Resource survival between pulses. -/
  dn : ℝ
  /-- Consumer gain coefficient. -/
  gp : ℝ
  /-- Resource loss coefficient. -/
  gn : ℝ
  /-- Group defense strength. -/
  σ : ℝ
  /-- Resource recruitment coefficient. -/
  R : ℝ
  /-- Admissible parameter ranges. -/
  rates : dp ∈ Ioo (0 : ℝ) 1 ∧ dn ∈ Ioo (0 : ℝ) 1 ∧ 0 < gp ∧ 0 < gn ∧ 0 < σ ∧ 0 < R

/-- One reproductive pulse on the closed first quadrant, in consumer–resource order.
Consumption has a Holling type IV response and recruitment has Beverton–Holt density
dependence.

Source: J. Arroyo-Esquivel, A. Hastings, M. L. Baskett, "Characterizing long transients in
consumer-resource systems with group defense and discrete reproductive pulses", Bulletin of
Mathematical Biology (2022), Model section (Eqs. (1)–(5)) and Theorem 2,
<https://doi.org/10.1007/s11538-022-01059-7>, PMCID PMC9376152 (not read; unverified) -/
def map (a : Data) (x : ℝ × ℝ) : ℝ × ℝ :=
  (a.dp * x.1 + a.gp * x.1 * x.2 / (1 + a.σ * x.2 ^ 2),
    a.dn * x.2 * Real.exp (-(a.gn * x.1) / (1 + a.σ * x.2 ^ 2)) +
      a.R * x.2 * Real.exp (-x.1) / (1 + x.2))

/-- Every bounded set of nonnegative initial populations is eventually mapped inside
any open neighborhood of `K` and stays there. -/
def attracts (a : Data) (K : Set (ℝ × ℝ)) : Prop :=
  ∀ D ⊆ Q, Bornology.IsBounded D → ∀ U, IsOpen U → K ⊆ U →
    ∀ᶠ j : ℕ in atTop, (map a)^[j] '' D ⊆ U

variable (a : Data)

private lemma preserves : MapsTo (map a) Q Q := by
  obtain ⟨⟨hp, _⟩, ⟨hn, _⟩, hg, _, hσ, hR⟩ := a.rates
  rintro x ⟨hx, hy⟩
  change 0 ≤ x.1 at hx
  change 0 ≤ x.2 at hy
  change 0 ≤ (map a x).1 ∧ 0 ≤ (map a x).2
  simp only [map]
  constructor <;> positivity

private lemma continuous : ContinuousOn (map a) Q := by
  have hσ := a.rates.2.2.2.2.1
  have h₁ (x : ℝ × ℝ) : 1 + a.σ * x.2 ^ 2 ≠ 0 := by positivity
  have h₂ (x : ℝ × ℝ) (hx : x ∈ Q) : 1 + x.2 ≠ 0 := by
    have : 0 ≤ x.2 := hx.2
    positivity
  unfold map
  fun_prop (disch := first | exact fun x _ => h₁ x | exact fun x hx => h₂ x hx)

-- Both exponential factors are at most `exp (-b)` under these two lower bounds.
private lemma resource_bound {x : ℝ × ℝ} (hx : x ∈ Q) {b : ℝ} (hp : b ≤ x.1)
    (hg : b ≤ a.gn * x.1 / (1 + a.σ * x.2 ^ 2)) :
    (map a x).2 ≤ (a.dn * x.2 + a.R) * Real.exp (-b) := by
  obtain ⟨_, ⟨hd, _⟩, _, _, _, hR⟩ := a.rates
  have hn : 0 ≤ x.2 := hx.2
  simp only [map, neg_div, add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hg))
    (mul_nonneg hd.le hn)) ?_
  rw [div_le_iff₀ (by positivity : 0 < 1 + x.2)]
  calc
    _ ≤ a.R * x.2 * Real.exp (-b) := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg hp)) (by positivity)
    _ ≤ _ := by nlinarith [mul_pos hR (Real.exp_pos (-b))]

private lemma consumer_bound {x : ℝ × ℝ} (hx : x ∈ Q) {C : ℝ} (hn : x.2 ≤ C) :
    (map a x).1 ≤ (a.dp + a.gp * C) * x.1 := by
  obtain ⟨_, _, hg, _, hσ, _⟩ := a.rates
  have hp : 0 ≤ x.1 := hx.1
  have h : 0 ≤ x.2 := hx.2
  calc
    _ ≤ a.dp * x.1 + a.gp * x.1 * x.2 := add_le_add le_rfl
      (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity)))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ a.gp * x.1)]

-- A sufficiently large consumer population drives the resource below `η` in one step.
private lemma cutoff {C η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    ∃ B, ∀ x ∈ Q, x.2 ≤ C → B < x.1 → (map a x).2 ≤ η := by
  obtain ⟨_, ⟨hd, _⟩, _, hg, hσ, _⟩ := a.rates
  let c := min 1 (a.gn / (1 + a.σ * C ^ 2))
  have hc : 0 < c := by unfold c; positivity
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (a.dn * C + a.R)
  rw [mul_zero] at ht
  obtain ⟨b, hb⟩ := (ht.eventually (gt_mem_nhds hη)).exists
  refine ⟨b / c, ?_⟩
  intro x hx hn hp
  have hx₁ : 0 ≤ x.1 := hx.1
  have hx₂ : 0 ≤ x.2 := hx.2
  have hbx : b ≤ c * x.1 := ((div_lt_iff₀' hc).mp hp).le
  have h₁ : b ≤ x.1 := hbx.trans (mul_le_of_le_one_left hx₁ (min_le_left _ _))
  have h₂ : b ≤ a.gn * x.1 / (1 + a.σ * x.2 ^ 2) := by
    refine hbx.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) hx₁).trans ?_)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx₂ hn 2) hσ.le))
  exact (resource_bound a hx h₁ h₂).trans ((mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left hn hd.le) le_rfl) (Real.exp_pos _).le).trans hb.le)

-- A coordinate drops by at least `δ` on every step ending above `L`.
private lemma enter {S A : Set (ℝ × ℝ)} (hs : MapsTo (map a) S S) (ha : A ⊆ S)
    (hA : Bornology.IsBounded A) {v : ℝ × ℝ → ℝ} (hv : Continuous v)
    {δ L : ℝ} (hδ : 0 < δ) (drop : ∀ x ∈ S, L < v (map a x) → v (map a x) + δ ≤ v x) :
    ∃ m : ℕ, ∀ x ∈ A, v ((map a)^[m] x) ≤ L := by
  obtain ⟨M, hM⟩ := hA.isCompact_closure.bddAbove_image hv.continuousOn
  obtain ⟨m, hm⟩ := exists_nat_gt ((M - L) / δ)
  rw [div_lt_iff₀ hδ] at hm
  refine ⟨m, ?_⟩
  intro x hx
  have bound (j : ℕ) (hj : L < v ((map a)^[j] x)) : v ((map a)^[j] x) + j * δ ≤ v x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply'] at hj ⊢
      have h := drop _ (hs.iterate j (ha hx)) hj
      push_cast
      linarith [ih (by linarith)]
  by_contra! h
  have hm' : v x ≤ M := hM (mem_image_of_mem v (subset_closure hx))
  linarith [bound m h]

private def strip (C P D η : ℝ) : Set (ℝ × ℝ) :=
  {x | x ∈ Q ∧ x.2 ≤ C ∧ (D * x.1 ≤ P ∨ x.2 ≤ η)}

private lemma block_shape {C P D η : ℝ} (hC : 0 < C) (hP : 1 ≤ P) (hD : 1 ≤ D)
    (hη : 0 < η) :
    let B := {x ∈ strip C P D η | x.1 ≤ P}
    IsCompact B ∧ IsConnected B := by
  intro B
  have hD' := zero_lt_one.trans_le hD
  have hP' := zero_le_one.trans hP
  have hd := div_nonneg hP' hD'.le
  have hm := le_min hC.le hη.le
  have he : B = (Icc 0 (P / D) ×ˢ Icc 0 C) ∪ (Icc 0 P ×ˢ Icc 0 (min C η)) := by
    ext x
    simp only [B, strip, mem_ofPred_eq, mem_union, mem_prod, mem_Icc, le_min_iff,
      le_div_iff₀' hD']
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, hn, h | h⟩, hp⟩
      · exact Or.inl ⟨⟨hx, h⟩, hy, hn⟩
      · exact Or.inr ⟨⟨hx, hp⟩, hy, hn, h⟩
    · rintro (⟨⟨hx, h⟩, hy, hn⟩ | ⟨⟨hx, hp⟩, hy, hn, h⟩)
      · exact ⟨⟨⟨hx, hy⟩, hn, Or.inl h⟩, (le_mul_of_one_le_left hx hD).trans h⟩
      · exact ⟨⟨⟨hx, hy⟩, hn, Or.inr h⟩, hp⟩
  rw [he]
  refine ⟨(isCompact_Icc.prod isCompact_Icc).union (isCompact_Icc.prod isCompact_Icc),
    IsConnected.union ?_ ((isConnected_Icc hd).prod (isConnected_Icc hC.le))
      ((isConnected_Icc hP').prod (isConnected_Icc hm))⟩
  exact ⟨(0, 0), ⟨left_mem_Icc.mpr hd, left_mem_Icc.mpr hC.le⟩,
    left_mem_Icc.mpr hP', left_mem_Icc.mpr hm⟩

private lemma absorbing_block :
    ∃ B ⊆ Q, IsCompact B ∧ IsConnected B ∧ MapsTo (map a) B B ∧
      ∀ A ⊆ Q, Bornology.IsBounded A → ∃ m : ℕ, MapsTo (map a)^[m] A B := by
  obtain ⟨⟨_, hp⟩, ⟨hd, hn⟩, hg, hgn, hσ, hR⟩ := a.rates
  let C := (a.R + 1) / (1 - a.dn)
  have hdn := sub_pos.mpr hn
  have hC : 0 < C := by unfold C; positivity
  have hCeq : C * (1 - a.dn) = a.R + 1 := div_mul_cancel₀ _ hdn.ne'
  have dropN (x) (hx : x ∈ Q) (h : C < (map a x).2) : (map a x).2 + 1 ≤ x.2 := by
    have hx₁ : 0 ≤ x.1 := hx.1
    have hb := resource_bound a hx hx₁ (by positivity)
    rw [neg_zero, Real.exp_zero, mul_one] at hb
    have hbig : C < x.2 := by
      by_contra! he
      nlinarith [mul_le_mul_of_nonneg_left he hd.le]
    nlinarith [mul_lt_mul_of_pos_right hbig hdn]
  let δ := (1 - a.dp) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hp)
  let η := δ / a.gp
  have hη : 0 < η := div_pos hδ hg
  have he : a.dp + a.gp * η = 1 - δ := by
    rw [show a.gp * η = δ from mul_div_cancel₀ _ hg.ne']
    unfold δ
    ring
  let D := max 1 (a.dp + a.gp * C)
  have hD : 1 ≤ D := le_max_left _ _
  obtain ⟨b, hb⟩ := cutoff a hC hη
  let P := max 1 (D ^ 2 * b)
  have hP : 1 ≤ P := le_max_left _ _
  -- One step in the resource strip establishes the disjunction at the next pulse.
  have step (x) (hx : x ∈ Q) (h : x.2 ≤ C) : map a x ∈ strip C P D η := by
    have h₁ : 0 ≤ x.1 := hx.1
    have hD' := zero_lt_one.trans_le hD
    have grow : (map a x).1 ≤ D * x.1 := (consumer_bound a hx h).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) h₁)
    refine ⟨preserves a hx, le_of_not_gt fun hi => ?_, or_iff_not_imp_left.mpr fun hi => ?_⟩
    · linarith [dropN x hx hi]
    · apply hb x hx h
      apply lt_of_mul_lt_mul_left _ (sq_nonneg D)
      calc
        D ^ 2 * b ≤ P := le_max_right _ _
        _ < D * (map a x).1 := not_le.mp hi
        _ ≤ D ^ 2 * x.1 := by rw [sq, mul_assoc]; gcongr
  let S := strip C P D η
  have hS : MapsTo (map a) S S := fun x hx => step x hx.1 hx.2.1
  have dropP (x) (hx : x ∈ S) (h : P < (map a x).1) : (map a x).1 + δ ≤ x.1 := by
    have hx₁ : 0 ≤ x.1 := hx.1.1
    rcases hx.2.2 with hcut | hcut
    · have grow : (map a x).1 ≤ D * x.1 := (consumer_bound a hx.1 hx.2.1).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hx₁)
      exact (h.not_ge (grow.trans hcut)).elim
    · have hsmall := consumer_bound a hx.1 hcut
      rw [he] at hsmall
      have hbig : 1 ≤ x.1 := by nlinarith [mul_nonneg hδ.le hx₁]
      nlinarith [mul_le_mul_of_nonneg_left hbig hδ.le]
  let B := {x ∈ S | x.1 ≤ P}
  obtain ⟨hc, hk⟩ := block_shape hC hP hD hη
  refine ⟨B, fun x hx => hx.1.1, hc, hk, ?_, ?_⟩
  · intro x hx
    refine ⟨hS hx.1, le_of_not_gt fun hi => ?_⟩
    linarith [dropP x hx.1 hi, hx.2]
  · intro A hA ha
    obtain ⟨m, hm⟩ := enter a (preserves a) hA ha continuous_snd zero_lt_one dropN
    let T := (map a)^[m + 1] '' A
    have hT : T ⊆ S := by
      rintro _ ⟨x, hx, rfl⟩
      rw [Function.iterate_succ_apply']
      exact step _ ((preserves a).iterate m (hA hx)) (hm x hx)
    have hcl : closure A ⊆ Q := closure_minimal hA (isClosed_Ici.prod isClosed_Ici)
    have ht : Bornology.IsBounded T := (ha.isCompact_closure.image_of_continuousOn
      (((continuous a).iterate (preserves a) (m + 1)).mono hcl)).isBounded.subset
        (image_mono subset_closure)
    obtain ⟨j, hj⟩ := enter a hS hT ht continuous_fst hδ dropP
    refine ⟨j + (m + 1), ?_⟩
    intro x hx
    rw [Function.iterate_add_apply]
    have hy : (map a)^[m + 1] x ∈ T := mem_image_of_mem _ hx
    exact ⟨hS.iterate j (hT hy), hj _ hy⟩

/-- For both survival fractions in `(0,1)` and strictly positive consumption, defense and
recruitment parameters, the pulse map preserves the closed first quadrant and has a
compact connected global attractor there. The attractor maps onto itself and attracts
every bounded subset of the quadrant, uniformly over its initial conditions.

Source: J. Arroyo-Esquivel, A. Hastings, M. L. Baskett, "Characterizing long transients in
consumer-resource systems with group defense and discrete reproductive pulses", Bulletin of
Mathematical Biology (2022), Model section (Eqs. (1)–(5)) and Theorem 2,
<https://doi.org/10.1007/s11538-022-01059-7>, PMCID PMC9376152 (not read; unverified) -/
theorem globalAttractor : MapsTo (map a) Q Q ∧ ∃ K ⊆ Q,
    IsCompact K ∧ IsConnected K ∧ map a '' K = K ∧ attracts a K := by
  obtain ⟨B, hB, hc, hk, hmap, henter⟩ := absorbing_block a
  let V := fun j : ℕ => (map a)^[j] '' B
  have anti : Antitone V := by
    apply antitone_nat_of_succ_le
    rintro j _ ⟨x, hx, rfl⟩
    exact ⟨map a x, hmap hx, rfl⟩
  have hsub (j) : V j ⊆ Q := (hmap.iterate j).image_subset.trans hB
  have hcont (j) : ContinuousOn (map a)^[j] B := ((continuous a).iterate (preserves a) j).mono hB
  have compact (j) : IsCompact (V j) := hc.image_of_continuousOn (hcont j)
  have conn (j) : IsConnected (V j) := hk.image _ (hcont j)
  let K := ⋂ j, V j
  refine ⟨preserves a, K, (iInter_subset V 0).trans (hsub 0),
    (compact 0).of_isClosed_subset (isClosed_iInter fun j => (compact j).isClosed)
      (iInter_subset V 0), isConnected_iInter_of_antitone_isCompact anti compact conn, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      apply mem_iInter.mpr
      intro j
      obtain ⟨y, hy, rfl⟩ := mem_iInter.mp hx j
      exact anti (Nat.le_succ j) ⟨y, hy, Function.iterate_succ_apply' _ _ _⟩
    · intro y hy
      -- Every image contains a preimage of `y`. Take one common to all the images.
      let F := fun j => V j ∩ map a ⁻¹' {y}
      have closed (j) : IsClosed (F j) :=
        ((continuous a).mono (hsub j)).preimage_isClosed_of_isClosed
          (compact j).isClosed isClosed_singleton
      have hne (j) : (F j).Nonempty := by
        obtain ⟨x, hx, he⟩ := mem_iInter.mp hy (j + 1)
        rw [Function.iterate_succ_apply'] at he
        exact ⟨(map a)^[j] x, ⟨x, hx, rfl⟩, he⟩
      obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
        (fun j => inter_subset_inter_left _ (anti (Nat.le_succ j))) hne
        ((compact 0).of_isClosed_subset (closed 0) inter_subset_left) closed
      exact ⟨x, mem_iInter.mpr fun j => (mem_iInter.mp hx j).1, (mem_iInter.mp hx 0).2⟩
  · intro A hA ha U hU hKU
    obtain ⟨m, hm⟩ := henter A hA ha
    obtain ⟨j, hj⟩ := exists_subset_nhds_of_isCompact anti.directed_ge compact
      (hU.mem_nhdsSet.mpr hKU)
    filter_upwards [eventually_ge_atTop (j + m)] with k hk
    rintro _ ⟨x, hx, rfl⟩
    have he : k = k - m + m := (Nat.sub_add_cancel (by omega)).symm
    rw [he, Function.iterate_add_apply]
    exact hj (anti (by omega : j ≤ k - m) ⟨(map a)^[m] x, hm hx, rfl⟩)

end Domains.Biology.Dynamics.Pulse
