/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.ConfigurationModelSIR.LargeOutbreak.Survival
public import MathlibExt.Combinatorics.PerfectMatchingSimple
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first stage of the epidemic

The first stage is a bounded number of transmissions to susceptible vertices, whose revealed pairs
form no loop and no multiple edge. The predicate `Stage` records the invariants that the proof
maintains during it; it does not say that the epidemic can reach the state. Let `K` and `D` be
given. Suppose that, at all states that satisfy `Stage` with the bound `D` and `s ≤ K + 1`, and
where `growthPot` is small or few vertices are susceptible, the sum of `p` over the matchings of `G`
that contain the revealed pairs is at least a given multiple of the number of all matchings that
contain them. Under numerical conditions, the same then holds at the initial state, with a smaller
multiple (`stage_lower_bound`).
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted.LargeOutbreak

open Finset

variable {H V : Type*} [Fintype H] [DecidableEq H] [Fintype V] [DecidableEq V] {v : H → V}
  {β ρ : ℝ} {x₀ x : V → Fin 3} {F : Finset H} {σ₀ : Pairing H}

/-- The invariants maintained during the first stage, for a state `x`, its set `F` of free
half-edges and the revealed pairs, which are the `s` pairs of `σ₀` outside `F`: the state satisfies
`Reach`, the revealed pairs form no loop and no multiple edge, their vertices have at most `D` free
half-edges, and the vertices that have recovered since the start have none. In the first stage every
revealed pair is a transmission to a susceptible vertex, but the invariants do not say this, nor
that the epidemic can get from `x₀` to `x`: they also hold at other states. -/
structure Stage (v : H → V) (x₀ : V → Fin 3) (D : ℕ) (x : V → Fin 3) (F : Finset H)
    (σ₀ : Pairing H) (s : ℕ) : Prop where
  /-- The state satisfies `Reach`. -/
  reach : Reach v x₀ x F
  /-- The free half-edges are a union of pairs of `σ₀`. -/
  closed : Pairing.Closed σ₀ F
  /-- The revealed pairs form no loop and no multiple edge. -/
  simple : SimpleOff v σ₀ F
  /-- There are `s` revealed pairs. -/
  used : #F + 2 * s = Fintype.card H
  /-- The vertices of the revealed pairs have at most `D` free half-edges. -/
  deg : ∀ g, g ∉ F → freeDeg v F (v g) ≤ D
  /-- The vertices that are recovered in `x` but not in `x₀` have no free half-edge. -/
  spent : ∀ i, x i = 2 → x₀ i ≠ 2 → freeDeg v F i = 0

omit [DecidableEq H] [Fintype V] in
private theorem Stage.init (v : H → V) (x₀ : V → Fin 3) (D : ℕ) (σ₀ : Pairing H) :
    Stage v x₀ D x₀ univ σ₀ 0 :=
  ⟨Reach.refl v x₀, Pairing.closed_univ σ₀, ⟨fun h hh => absurd (mem_univ h) hh,
    fun h _ hh => absurd (mem_univ h) hh⟩, by simp, fun g hg => absurd (mem_univ g) hg,
    fun _ h h' => absurd h h'⟩

omit [DecidableEq H] [Fintype V] in
-- The recovery of a vertex without free half-edges preserves the invariants `Stage`.
private theorem Stage.recover {D s : ℕ} (h : Stage v x₀ D x F σ₀ s) {i : V} (hi : x i = 1)
    (hf : freeDeg v F i = 0) : Stage v x₀ D (Function.update x i 2) F σ₀ s := by
  refine ⟨h.reach.recover hi, h.closed, h.simple, h.used, h.deg, fun j hj hj' => ?_⟩
  by_cases hji : j = i
  · rw [hji, hf]
  · rw [Function.update_of_ne hji] at hj
    exact h.spent j hj hj'

omit [Fintype V] in
-- A transmission between vertices with at most `D` free half-edges, to a susceptible one, preserves
-- the invariants `Stage`, with one more revealed pair.
private theorem Stage.hit {D s : ℕ} (h : Stage v x₀ D x F σ₀ s) {a h' : H} (ha : a ∈ F)
    (hxa : x (v a) = 1) (hh' : h' ∈ F) (hx' : x (v h') = 0) (hDa : freeDeg v F (v a) ≤ D)
    (hDh : freeDeg v F (v h') ≤ D) {σ₁ : Pairing H} (hσ₁ : σ₁ ∈ Pairing.agree σ₀ F)
    (hσa : σ₁.1 a = h') : Stage v x₀ D (hit v x h') (F \ {a, h'}) σ₁ (s + 1) := by
  have hva : v h' ≠ v a := fun e => by rw [e, hxa] at hx'; exact absurd hx' (by decide)
  have hne : h' ≠ a := fun e => hva (by rw [e])
  have hag := Pairing.mem_agree.1 hσ₁
  have hσh : σ₁.1 h' = a := Pairing.apply_eq_comm _ hσa
  have hcl := h.closed.of_agree hσ₁
  -- the half-edges of the new vertex were all free
  have hnew : ∀ g, v g = v h' → g ∈ F := fun g hg => h.reach.susc g (by rw [hg, hx'])
  have hmem : ∀ g, g ∉ F \ {a, h'} → g ∉ F ∨ g = a ∨ g = h' := by
    intro g hg
    by_contra h1
    push Not at h1
    exact hg (by simp [h1.1, h1.2.1, h1.2.2])
  refine ⟨h.reach.hit ha hxa hh' hne, h.closed.sdiff_pair hσ₁ hσa, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro g hg
    rcases hmem g hg with h1 | rfl | rfl
    · rw [hag g h1]; exact h.simple.1 g h1
    · rw [hσa]; exact hva.symm
    · rw [hσh]; exact hva
  · intro g g' hg hg' hgg hvg
    have hold : ∀ g₁, g₁ ∉ F → v (σ₁.1 g₁) ≠ v h' := by
      intro g₁ h1 h2
      have h3 := hnew _ h2
      rw [hag g₁ h1] at h3
      exact h.closed.apply_notMem h1 h3
    rcases hmem g hg with h1 | rfl | rfl <;> rcases hmem g' hg' with h2 | rfl | rfl
    · rw [hag g h1, hag g' h2]; exact h.simple.2 g g' h1 h2 hgg hvg
    · rw [hσa]; exact hold g h1
    · exact absurd (hnew g hvg) h1
    · rw [hσa]; exact (hold g' h2).symm
    · exact absurd rfl hgg
    · exact absurd hvg hva.symm
    · exact absurd (hnew g' hvg.symm) h2
    · exact absurd hvg hva
    · exact absurd rfl hgg
  · have h1 := card_sdiff_pair ha hh' hne
    have h2 : 2 ≤ #F := by
      rw [← card_pair hne]
      exact card_le_card (insert_subset hh' (singleton_subset_iff.2 ha))
    have h3 := h.used
    omega
  · intro g hg
    refine (freeDeg_mono sdiff_subset _).trans ?_
    rcases hmem g hg with h1 | rfl | rfl
    · exact h.deg g h1
    · exact hDa
    · exact hDh
  · intro i hi hi'
    have h1 : x i = 2 := by
      by_cases h2 : x i = 0
      · unfold LargeOutbreak.hit at hi
        rw [ite_eq_left hx'] at hi
        by_cases h4 : i = v h'
        · subst h4; simp at hi
        · rwa [Function.update_of_ne h4] at hi
      · rwa [hit_of_ne_zero h2] at hi
    have h2 := h.spent i h1 hi'
    have h3 := freeDeg_mono (v := v) (sdiff_subset (s := F) (t := {a, h'})) i
    omega

-- One transmission of the first stage: a lower bound `κ` for the average of `p` over the good
-- matchings follows from a lower bound `κ'` after a transmission to one of the half-edges of `E`.
private theorem stage_step (hβ : 0 < β) (hρ : 0 ≤ ρ) (G : Finset (Pairing H))
    (p : Pairing H → (V → Fin 3) → ℝ) (hp0 : ∀ σ x, 0 ≤ p σ x)
    (hF : Pairing.Closed σ₀ F) (hS : SuscFree v x F)
    (hp : ∀ σ, fixedGen v β ρ σ (p σ) x = 0) {a : H} (ha : a ∈ F) (hxa : x (v a) = 1)
    {κ κ' c Rm : ℝ} (hκ' : 0 ≤ κ')
    (hJ : ∀ i, x i = 1 → freeDeg v F i = 0 → κ * #(Pairing.agree σ₀ F) ≤
      ∑ σ ∈ Pairing.agree σ₀ F with σ ∈ G, p σ (Function.update x i 2))
    (hrate : ρ * #{i | x i = 1 ∧ freeDeg v F i ≠ 0} + β * #(F.filter fun h => x (v h) = 1) ≤ Rm)
    (hκ0 : 0 ≤ κ) (hκ : κ * Rm ≤ β * (c * κ')) {E : Finset H} (hE : E ⊆ F.erase a)
    (hEc : c * ((#F : ℝ) - 1) ≤ #E)
    (hI : ∀ h' ∈ E, ∀ σ₁ ∈ Pairing.agree σ₀ F, σ₁.1 a = h' →
      κ' * #(Pairing.agree σ₁ (F \ {a, h'})) ≤
        ∑ σ ∈ Pairing.agree σ₁ (F \ {a, h'}) with σ ∈ G, p σ (hit v x h')) :
    κ * #(Pairing.agree σ₀ F) ≤ ∑ σ ∈ Pairing.agree σ₀ F with σ ∈ G, p σ x := by
  set A := Pairing.agree σ₀ F with hA
  set AG := A.filter fun σ => σ ∈ G with hAG
  set c₁ : ℝ := ((#A : ℕ) : ℝ) with hc₁
  have hc₁0 : 0 ≤ c₁ := Nat.cast_nonneg _
  set Y : ℝ := ((#(F.filter fun h => x (v h) = 1) : ℕ) : ℝ) with hY
  set J₀ : ℝ := ((#{i | x i = 1 ∧ freeDeg v F i = 0} : ℕ) : ℝ) with hJ₀
  set J₁ : ℝ := ((#{i | x i = 1 ∧ freeDeg v F i ≠ 0} : ℕ) : ℝ) with hJ₁
  have hI01 : ((#{i | x i = 1} : ℕ) : ℝ) = J₀ + J₁ := by
    rw [hJ₀, hJ₁, ← Nat.cast_add, ← card_filter_add_card_filter_not
      (s := univ.filter fun i => x i = 1) (fun i => freeDeg v F i = 0), filter_filter,
      filter_filter]
  have hY1 : 0 < Y := by
    have : 0 < #(F.filter fun h => x (v h) = 1) := card_pos.2 ⟨a, mem_filter.2 ⟨ha, hxa⟩⟩
    rw [hY]; exact_mod_cast this
  have hF1 : (0 : ℝ) < (#F : ℝ) - 1 := by
    have h1 := hF a ha
    have h2 : 1 < #F := one_lt_card.2 ⟨_, h1, a, ha, (σ₀.2 a).1⟩
    have : (1 : ℝ) < #F := by exact_mod_cast h2
    linarith
  have hR : 0 < ρ * (J₀ + J₁) + β * Y := by positivity
  refine le_of_mul_le_mul_left ?_ hR
  have h1 : (ρ * (J₀ + J₁) + β * Y) * ∑ σ ∈ AG, p σ x =
      ρ * ∑ i with x i = 1, ∑ σ ∈ AG, p σ (Function.update x i 2) +
        β * ∑ h ∈ F with x (v h) = 1, ∑ σ ∈ AG, p σ (hit v x (σ.1 h)) := by
    rw [mul_sum, sum_comm (t := AG), sum_comm (t := AG), mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun σ hσ => ?_
    rw [← mul_eq_of_fixedGen_eq_zero v hF (mem_filter.1 hσ).1 hS (hp σ), hI01]
  have h2 : J₀ * (κ * c₁) ≤ ∑ i with x i = 1, ∑ σ ∈ AG, p σ (Function.update x i 2) := by
    calc J₀ * (κ * c₁) = ∑ _i with x _i = 1 ∧ freeDeg v F _i = 0, κ * c₁ := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i with x i = 1 ∧ freeDeg v F i = 0, ∑ σ ∈ AG, p σ (Function.update x i 2) :=
          sum_le_sum fun i hi => hJ i (mem_filter.1 hi).2.1 (mem_filter.1 hi).2.2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
          (fun i hi => mem_filter.2 ⟨mem_univ i, (mem_filter.1 hi).2.1⟩)
          fun i _ _ => sum_nonneg fun σ _ => hp0 σ _
  have h3 : c * κ' * c₁ ≤ ∑ h ∈ F with x (v h) = 1, ∑ σ ∈ AG, p σ (hit v x (σ.1 h)) := by
    have h4 : ∑ σ ∈ AG, p σ (hit v x (σ.1 a)) ≤
        ∑ h ∈ F with x (v h) = 1, ∑ σ ∈ AG, p σ (hit v x (σ.1 h)) :=
      single_le_sum (f := fun h => ∑ σ ∈ AG, p σ (hit v x (σ.1 h)))
        (fun h _ => sum_nonneg fun σ _ => hp0 σ _) (mem_filter.2 ⟨ha, hxa⟩)
    refine le_trans ?_ h4
    have h5 : ∑ σ ∈ AG, p σ (hit v x (σ.1 a)) =
        ∑ h' ∈ F.erase a, ∑ σ ∈ A with σ.1 a = h', if σ ∈ G then p σ (hit v x h') else 0 := by
      rw [hAG, sum_filter, hA, Pairing.sum_agree_fiber hF ha]
      refine sum_congr rfl fun h' _ => sum_congr rfl fun σ hσ => ?_
      rw [(mem_filter.1 hσ).2]
    rw [h5]
    have h6 : ∀ h' ∈ E, κ' * (c₁ / ((#F : ℝ) - 1)) ≤
        ∑ σ ∈ A with σ.1 a = h', if σ ∈ G then p σ (hit v x h') else 0 := by
      intro h' hh'
      have hh'' := mem_erase.1 (hE hh')
      obtain ⟨σ₁, h7, h8⟩ := Pairing.exists_agree_partner hF ha hh''.2 hh''.1
      have h9 := hI h' hh' σ₁ h7 h8
      rw [← Pairing.filter_agree_eq h7 h8, sum_filter] at h9
      rw [hc₁, hA, Pairing.card_agree_eq hF ha hh''.2 hh''.1, mul_div_cancel_left₀ _ hF1.ne']
      exact h9
    calc c * κ' * c₁ = c * ((#F : ℝ) - 1) * (κ' * (c₁ / ((#F : ℝ) - 1))) := by field_simp
      _ ≤ #E * (κ' * (c₁ / ((#F : ℝ) - 1))) := by gcongr
      _ = ∑ _h' ∈ E, κ' * (c₁ / ((#F : ℝ) - 1)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ h' ∈ E, ∑ σ ∈ A with σ.1 a = h', (if σ ∈ G then p σ (hit v x h') else 0) :=
          sum_le_sum h6
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hE fun h' _ _ => sum_nonneg fun σ _ => by
          split_ifs
          · exact hp0 _ _
          · exact le_rfl
  rw [h1]
  calc (ρ * (J₀ + J₁) + β * Y) * (κ * c₁)
      = ρ * (J₀ * (κ * c₁)) + (κ * (ρ * J₁ + β * Y)) * c₁ := by ring
    _ ≤ ρ * (J₀ * (κ * c₁)) + β * (c * κ') * c₁ := by
        have h4 : κ * (ρ * J₁ + β * Y) ≤ β * (c * κ') :=
          (mul_le_mul_of_nonneg_left hrate hκ0).trans hκ
        have h5 := mul_le_mul_of_nonneg_right h4 hc₁0
        linarith
    _ ≤ _ := by
        have h4 := mul_le_mul_of_nonneg_left h2 hρ
        have h5 := mul_le_mul_of_nonneg_left h3 hβ.le
        linarith

-- The number of infective vertices that still have a free half-edge.
private def liveCount (v : H → V) (x : V → Fin 3) (F : Finset H) : ℕ :=
  #{i | x i = 1 ∧ freeDeg v F i ≠ 0}

omit [Fintype H] [DecidableEq H] in
private theorem growthPot_le_pow (hβ : 0 < β) (hρ : 0 ≤ ρ) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1)
    (x : V → Fin 3) (F : Finset H) :
    growthPot v β ρ z x F ≤ transGen β ρ z 1 ^ liveCount v x F := by
  have hpos := transGen_pos (z := z) hβ hρ hz
  rw [liveCount, ← prod_const, prod_filter, growthPot]
  refine prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
  · split_ifs
    · exact (hpos _).le
    · exact zero_le_one
  · by_cases h1 : x i = 1
    · by_cases h2 : freeDeg v F i = 0
      · simp [h1, h2]
      · simp only [h1, h2, ne_eq, not_false_eq_true, and_self, ite_true]
        exact transGen_antitone hβ hρ hz hz1 (Nat.one_le_iff_ne_zero.2 h2)
    · simp [h1]

omit [Fintype H] [DecidableEq H] in
private theorem growthPot_le_transGen (hβ : 0 < β) (hρ : 0 ≤ ρ) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1)
    {x : V → Fin 3} (F : Finset H) {i : V} (hi : x i = 1) :
    growthPot v β ρ z x F ≤ transGen β ρ z (freeDeg v F i) := by
  have hpos := transGen_pos (z := z) hβ hρ hz
  have hle := transGen_le_one hβ hρ hz hz1
  rw [growthPot, ← mul_prod_erase univ _ (mem_univ i), ite_eq_left hi]
  refine mul_le_of_le_one_right (hpos _).le (prod_le_one₀ (fun j _ => ?_) fun j _ => ?_)
  · split_ifs
    · exact (hpos _).le
    · exact zero_le_one
  · split_ifs
    · exact hle _
    · exact le_rfl

omit [Fintype H] [DecidableEq H] in
-- The number of infective free half-edges, from bounds on the vertices.
private theorem card_infective_free_le {D : ℕ} (hD : ∀ i, x i = 1 → freeDeg v F i ≤ D) :
    #(F.filter fun h => x (v h) = 1) ≤ liveCount v x F * D := by
  rw [card_eq_sum_card_fiberwise (f := v) (t := univ.filter fun i => x i = 1 ∧ freeDeg v F i ≠ 0)
    (fun h hh => by
      have hh' := mem_filter.1 hh
      have h1 : 0 < freeDeg v F (v h) := card_pos.2 ⟨h, mem_filter.2 ⟨hh'.1, rfl⟩⟩
      simpa using ⟨hh'.2, h1.ne'⟩), liveCount, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi => ?_
  refine le_trans (card_le_card ?_) (hD i (mem_filter.1 hi).2.1)
  intro h hh
  simp only [mem_filter] at hh ⊢
  exact ⟨hh.1.1, hh.2⟩

/-- **The first stage.** Let `β > 0`, `ρ ≥ 0`, `0 < z ≤ 1`, `κ₀ ≥ 0`, and let `p σ x ≥ 0` satisfy
`fixedGen v β ρ σ (p σ) x = 0` if more than `m` vertices are susceptible in `x`. Suppose that some
vertex infective in `x₀` has a half-edge, and that:

* for all `x`, `F`, `σ₀` and `s ≤ K + 1` with `Stage v x₀ D x F σ₀ s`, if at most `m` vertices are
  susceptible in `x` or `growthPot v β ρ z x F ≤ δ`, the sum of `p σ x` over the matchings `σ ∈ G`
  that agree with `σ₀` outside `F` is at least `κ₀` times the number of all matchings that agree
  with `σ₀` outside `F`;
* `transGen β ρ z 1 ^ K ≤ δ` and `transGen β ρ z D ≤ δ`;
* for all `x`, `F`, `σ₀` and `s ≤ K` with `Stage v x₀ D x F σ₀ s`, at least `c (#F - 1)` half-edges
  are at susceptible vertices with `k₀` half-edges, where `3 ≤ k₀ ≤ D`;
* `0 ≤ r ≤ 1` and `r (ρ K + β K D) ≤ β c`.

The first and the third condition are about all states with the invariants `Stage`, whether or not
the epidemic can reach them. Then the sum of `p σ x₀` over the matchings of `G` is at least
`κ₀ r ^ (K + 1)` times the number of all matchings. -/
theorem stage_lower_bound (hβ : 0 < β) (hρ : 0 ≤ ρ) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1)
    (G : Finset (Pairing H)) (p : Pairing H → (V → Fin 3) → ℝ) (hp0 : ∀ σ x, 0 ≤ p σ x) {m : ℝ}
    (hp : ∀ σ x, ¬ (#{i | x i = 0} : ℝ) ≤ m → fixedGen v β ρ σ (p σ) x = 0)
    {D K k₀ : ℕ} {κ₀ c r δ : ℝ} (hκ₀ : 0 ≤ κ₀) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hrc : r * (ρ * K + β * (K * D)) ≤ β * c) (hk₀ : 3 ≤ k₀) (hk₀D : k₀ ≤ D)
    (hδK : transGen β ρ z 1 ^ K ≤ δ) (hδD : transGen β ρ z D ≤ δ)
    (hT : ∀ x F σ₀ s, Stage v x₀ D x F σ₀ s → s ≤ K + 1 → (#{i | x i = 0} : ℝ) ≤ m →
      κ₀ * #(Pairing.agree σ₀ F) ≤ ∑ σ ∈ Pairing.agree σ₀ F with σ ∈ G, p σ x)
    (hG : ∀ x F σ₀ s, Stage v x₀ D x F σ₀ s → s ≤ K + 1 → growthPot v β ρ z x F ≤ δ →
      κ₀ * #(Pairing.agree σ₀ F) ≤ ∑ σ ∈ Pairing.agree σ₀ F with σ ∈ G, p σ x)
    (hc : ∀ x F σ₀ s, Stage v x₀ D x F σ₀ s → s ≤ K →
      c * ((#F : ℝ) - 1) ≤ k₀ * suscDeg v k₀ x)
    (hstart : ∃ i, x₀ i = 1 ∧ 0 < freeDeg v univ i) (σ₀ : Pairing H) :
    κ₀ * r ^ (K + 1) * #(Pairing.agree σ₀ univ) ≤
      ∑ σ ∈ Pairing.agree σ₀ univ with σ ∈ G, p σ x₀ := by
  have key : ∀ (t s : ℕ) (x : V → Fin 3) (F : Finset H) (σ₀ : Pairing H),
      Stage v x₀ D x F σ₀ s → s + t ≤ K + 1 →
      (((∃ i, x i = 1 ∧ 2 ≤ freeDeg v F i) ∧ K ≤ liveCount v x F + t) ∨
        ((∃ i, x i = 1 ∧ 1 ≤ freeDeg v F i) ∧ t = K + 1)) →
      κ₀ * r ^ t * #(Pairing.agree σ₀ F) ≤ ∑ σ ∈ Pairing.agree σ₀ F with σ ∈ G, p σ x := by
    have hφ0 := (transGen_pos (z := z) hβ hρ hz 1).le
    have hφ1 := transGen_le_one (z := z) hβ hρ hz hz1 1
    have hlive : ∀ (x : V → Fin 3) (F : Finset H), K ≤ liveCount v x F →
        growthPot v β ρ z x F ≤ δ := fun x F h =>
      (growthPot_le_pow hβ hρ hz hz1 x F).trans ((pow_le_pow_of_le_one hφ0 hφ1 h).trans hδK)
    intro t
    induction t with
    | zero =>
      intro s x F σ₀ hst hs hor
      rw [pow_zero, mul_one]
      rcases hor with h | h
      · exact hG x F σ₀ s hst (by omega) (hlive x F (by simpa using h.2))
      · exact absurd h.2 (by omega)
    | succ t ih =>
      intro s x F σ₀ hst hs hor
      induction hN : #{i | x i ≠ 2} using Nat.strong_induction_on generalizing x with
      | _ N ihN =>
      subst hN
      have hle : κ₀ * r ^ (t + 1) * #(Pairing.agree σ₀ F) ≤ κ₀ * #(Pairing.agree σ₀ F) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact mul_le_of_le_one_right hκ₀ (pow_le_one₀ hr hr1)
      by_cases hxT : (#{i | x i = 0} : ℝ) ≤ m
      · exact hle.trans (hT x F σ₀ s hst (by omega) hxT)
      by_cases hgr : growthPot v β ρ z x F ≤ δ
      · exact hle.trans (hG x F σ₀ s hst (by omega) hgr)
      have hK : liveCount v x F < K := by
        by_contra h
        exact hgr (hlive x F (not_lt.1 h))
      have hDi : ∀ i, x i = 1 → freeDeg v F i ≤ D := by
        intro i hi
        by_contra h
        exact hgr ((growthPot_le_transGen hβ hρ hz hz1 F hi).trans
          ((transGen_antitone hβ hρ hz hz1 (not_le.1 h).le).trans hδD))
      obtain ⟨j, hxj, hfj, hor'⟩ : ∃ j, x j = 1 ∧ 1 ≤ freeDeg v F j ∧
          ((2 ≤ freeDeg v F j ∧ K ≤ liveCount v x F + (t + 1)) ∨ t = K) := by
        rcases hor with ⟨⟨j, h1, h2⟩, h3⟩ | ⟨⟨j, h1, h2⟩, h3⟩
        · exact ⟨j, h1, by omega, Or.inl ⟨h2, h3⟩⟩
        · exact ⟨j, h1, h2, Or.inr (by omega)⟩
      obtain ⟨a, ha⟩ := card_pos.1 (show 0 < #(F.filter fun h => v h = j) from hfj)
      obtain ⟨haF, rfl⟩ := mem_filter.1 ha
      refine stage_step (κ' := κ₀ * r ^ t) (c := c) (Rm := ρ * K + β * (K * D))
        (E := F.filter fun h' => x (v h') = 0 ∧ freeDeg v univ (v h') = k₀) hβ hρ G p hp0
        hst.closed hst.reach.susc (fun σ => hp σ x hxT) haF hxj
        (mul_nonneg hκ₀ (pow_nonneg hr _)) ?_ ?_ (mul_nonneg hκ₀ (pow_nonneg hr _)) ?_ ?_ ?_ ?_
      · intro i hi hfi
        have hia : ∀ i', freeDeg v F i' ≠ 0 → i' ≠ i := fun i' h h' => h (by rw [h', hfi])
        refine ihN _ (card_lt_card ?_) _ (hst.recover hi hfi) ?_ rfl
        · rw [ssubset_iff_of_subset]
          · exact ⟨i, by simp [hi], by simp⟩
          · intro i'
            simp only [mem_filter, mem_univ, true_and]
            by_cases h : i' = i
            · subst h; simp
            · simp [Function.update_of_ne h]
        · have hl : liveCount v (Function.update x i 2) F = liveCount v x F := by
            unfold liveCount
            congr 1
            ext i'
            simp only [mem_filter, mem_univ, true_and]
            by_cases h : freeDeg v F i' = 0
            · simp [h]
            · rw [Function.update_of_ne (hia i' h)]
          rw [hl]
          rcases hor with ⟨⟨j', h1, h2⟩, h3⟩ | ⟨⟨j', h1, h2⟩, h3⟩
          · exact Or.inl ⟨⟨j', by rwa [Function.update_of_ne (hia j' (by omega))], h2⟩, h3⟩
          · exact Or.inr ⟨⟨j', by rwa [Function.update_of_ne (hia j' (by omega))], h2⟩, h3⟩
      · have h1 : (liveCount v x F : ℝ) ≤ K := by exact_mod_cast hK.le
        have h2 : ((#(F.filter fun h => x (v h) = 1) : ℕ) : ℝ) ≤ K * D := by
          have h3 := (card_infective_free_le hDi).trans (Nat.mul_le_mul_right D hK.le)
          exact_mod_cast h3
        exact add_le_add (mul_le_mul_of_nonneg_left h1 hρ) (mul_le_mul_of_nonneg_left h2 hβ.le)
      · have h1 := mul_le_mul_of_nonneg_left hrc (mul_nonneg hκ₀ (pow_nonneg hr t))
        rw [pow_succ]
        linarith
      · intro h' hh'
        have hh'' := mem_filter.1 hh'
        refine mem_erase.2 ⟨?_, hh''.1⟩
        rintro rfl
        rw [hxj] at hh''
        exact absurd hh''.2.1 (by decide)
      · rw [card_filter_suscDeg hst.reach.susc]
        push_cast
        exact hc x F σ₀ s hst (by omega)
      · intro h' hh' σ₁ hσ₁ hσa
        obtain ⟨hh'F, hx', hdeg⟩ := mem_filter.1 hh'
        have hva : v a ≠ v h' := fun e => by rw [e, hx'] at hxj; exact absurd hxj (by decide)
        have hne : h' ≠ a := fun e => hva (by rw [e])
        have hfh : freeDeg v F (v h') = k₀ := by rw [hst.reach.susc.freeDeg_eq hx', hdeg]
        have hhit : hit v x h' (v h') = 1 := by simp [LargeOutbreak.hit, hx']
        have hfh' := freeDeg_sdiff_pair v haF hh'F hne (v h')
        rw [ite_eq_right hva, ite_eq_left rfl, hfh] at hfh'
        refine ih (s + 1) (hit v x h') (F \ {a, h'}) σ₁
          (hst.hit haF hxj hh'F hx' (hDi _ hxj) (by omega) hσ₁ hσa) (by omega)
          (Or.inl ⟨⟨v h', hhit, by omega⟩, ?_⟩)
        rcases hor' with ⟨h2, h3⟩ | h2
        · have h4 : insert (v h') (univ.filter fun i => x i = 1 ∧ freeDeg v F i ≠ 0) ⊆
              univ.filter fun i => hit v x h' i = 1 ∧ freeDeg v (F \ {a, h'}) i ≠ 0 := by
            intro i hi
            simp only [mem_insert, mem_filter, mem_univ, true_and] at hi ⊢
            rcases hi with rfl | ⟨hi1, hi2⟩
            · exact ⟨hhit, by omega⟩
            · refine ⟨by rw [hit_of_ne_zero (by rw [hi1]; decide), hi1], ?_⟩
              have h5 := freeDeg_sdiff_pair v haF hh'F hne i
              have h6 : v h' ≠ i := fun e => by
                rw [← e, hx'] at hi1; exact absurd hi1 (by decide)
              rw [ite_eq_right h6] at h5
              by_cases h7 : v a = i
              · rw [← h7] at h5 ⊢
                rw [ite_eq_left rfl] at h5
                omega
              · rw [ite_eq_right h7] at h5
                omega
          have h5 := card_le_card h4
          rw [card_insert_of_notMem (by simp [hx'])] at h5
          unfold liveCount at h3 ⊢
          omega
        · omega
  obtain ⟨i, hi, hi'⟩ := hstart
  exact key (K + 1) 0 x₀ univ σ₀ (Stage.init v x₀ D σ₀) (by omega) (Or.inr ⟨⟨i, hi, hi'⟩, rfl⟩)

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted.LargeOutbreak
