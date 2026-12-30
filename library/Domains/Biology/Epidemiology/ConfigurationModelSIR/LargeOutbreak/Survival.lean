/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.ConfigurationModelSIR.LargeOutbreak.Functionals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A bound for the probability that the epidemic ends early

Let `p σ x` be the probability that at most `m` vertices are susceptible at some time in the
epidemic on the multigraph of the matching `σ`, started at `x`, or any function with the properties
that `sum_one_sub_le_survivalPot` asks for. Under numerical conditions, `survivalPot` bounds the
mean of `1 - p σ x` over the matchings `σ` that contain the revealed pairs.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted.LargeOutbreak

open Finset

variable {H V : Type*} [Fintype H] [DecidableEq H] [Fintype V] [DecidableEq V] {v : H → V}
  {β ρ : ℝ} {x₀ x : V → Fin 3} {F : Finset H}

/-- Invariants of the epidemic with its matching revealed, for a state `x` and its set `F` of free
half-edges, where `v` sends each half-edge to its vertex. They hold at the start, at `x₀` with all
half-edges free (`Reach.refl`), and recoveries (`Reach.recover`) and pairings (`Reach.hit`) preserve
them. They are necessary for the epidemic to get from this start to `x` and `F`, but not
sufficient. -/
structure Reach (v : H → V) (x₀ x : V → Fin 3) (F : Finset H) : Prop where
  /-- Every half-edge of a vertex that is susceptible in `x` is free. -/
  susc : SuscFree v x F
  /-- A vertex that is susceptible in `x₀` but not in `x` has a half-edge that is not free. -/
  used : ∀ i, x₀ i = 0 → x i ≠ 0 → freeDeg v F i < freeDeg v univ i
  /-- A vertex that is recovered in `x₀` is recovered in `x`. -/
  recovered : ∀ i, x₀ i = 2 → x i = 2
  /-- A vertex that is not susceptible in `x₀` is not susceptible in `x`. -/
  notSusc : ∀ i, x₀ i ≠ 0 → x i ≠ 0

omit [DecidableEq H] [Fintype V] in
/-- The initial state, with all half-edges free, satisfies `Reach`. -/
theorem Reach.refl (v : H → V) (x₀ : V → Fin 3) : Reach v x₀ x₀ univ :=
  ⟨fun h _ => mem_univ h, fun _ h h' => absurd h h', fun _ h => h, fun _ h => h⟩

omit [DecidableEq H] [Fintype V] in
/-- The recovery of an infective vertex preserves `Reach`. -/
theorem Reach.recover (h : Reach v x₀ x F) {i : V} (hi : x i = 1) :
    Reach v x₀ (Function.update x i 2) F := by
  refine ⟨fun a ha => h.susc a ?_, fun j hj hj' => h.used j hj ?_, fun j hj => ?_,
    fun j hj => ?_⟩
  · by_cases hai : v a = i
    · subst hai; simp at ha
    · rwa [Function.update_of_ne hai] at ha
  · by_cases hji : j = i
    · subst hji; rw [hi]; decide
    · rwa [Function.update_of_ne hji] at hj'
  · by_cases hji : j = i
    · subst hji; simp
    · rw [Function.update_of_ne hji]; exact h.recovered j hj
  · by_cases hji : j = i
    · subst hji; simp
    · rw [Function.update_of_ne hji]; exact h.notSusc j hj

omit [Fintype H] [DecidableEq H] [Fintype V] in
/-- A subset of `F` has at most as many half-edges at a vertex as `F`. -/
theorem freeDeg_mono {F' : Finset H} (h : F' ⊆ F) (i : V) : freeDeg v F' i ≤ freeDeg v F i :=
  card_le_card (filter_subset_filter _ h)

omit [Fintype H] [DecidableEq H] [Fintype V] in
/-- `hit` does not change the state of a vertex that is not susceptible. -/
theorem hit_of_ne_zero {i : V} (hi : x i ≠ 0) (h' : H) : hit v x h' i = x i := by
  unfold hit
  split_ifs with h
  · rw [Function.update_of_ne]
    rintro rfl
    exact hi h
  · rfl

omit [Fintype V] in
/-- The pairing of a free half-edge `a` of an infective vertex with another free half-edge `h'`
preserves `Reach`. -/
theorem Reach.hit (h : Reach v x₀ x F) {a h' : H} (ha : a ∈ F) (hxa : x (v a) = 1)
    (hh' : h' ∈ F) (hne : h' ≠ a) : Reach v x₀ (hit v x h') (F \ {a, h'}) := by
  refine ⟨fun g hg => ?_, fun j hj hj' => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have h1 := h.susc g (hit_eq_zero hg)
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
    refine ⟨h1, ?_, ?_⟩
    · rintro rfl
      rw [hit_eq_zero hg] at hxa
      exact absurd hxa (by decide)
    · rintro rfl
      exact hit_ne_zero v x _ hg
  · by_cases hj0 : x j = 0
    · have h1 : j = v h' := by
        by_contra h2
        unfold LargeOutbreak.hit at hj'
        split_ifs at hj' with h3
        · rw [Function.update_of_ne h2] at hj'; exact hj' hj0
        · exact hj' hj0
      have h3 := freeDeg_sdiff_pair v ha hh' hne j
      rw [ite_eq_left (show v h' = j from h1.symm)] at h3
      have h4 := freeDeg_mono (v := v) (subset_univ F) j
      omega
    · exact (freeDeg_mono sdiff_subset j).trans_lt (h.used j hj hj0)
  · rw [hit_of_ne_zero (by rw [h.recovered j hj]; decide), h.recovered j hj]
  · rw [hit_of_ne_zero (h.notSusc j hj)]; exact h.notSusc j hj

omit [DecidableEq H] in
/-- Let `x` and `F` satisfy `Reach`. The number of vertices that are susceptible in `x₀` but not in
`x` is at most the number of half-edges that are not free. -/
theorem Reach.card_infected_le (h : Reach v x₀ x F) :
    #{i | x₀ i = 0 ∧ x i ≠ 0} ≤ Fintype.card H - #F := by
  classical
  rw [← card_compl]
  refine card_le_card_of_surjOn v fun i hi => ?_
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
  have h1 := h.used i hi.1 hi.2
  obtain ⟨a, ha, ha'⟩ := exists_mem_notMem_of_card_lt_card h1
  simp only [mem_filter, mem_univ, true_and] at ha ha'
  refine ⟨a, ?_, ha⟩
  simp only [coe_compl, Set.mem_compl_iff, mem_coe]
  exact fun h2 => ha' ⟨h2, ha⟩

omit [Fintype H] in
private theorem revealGen_mono (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (hF : 1 < #F)
    {u w : (V → Fin 3) → Finset H → ℝ} (h₀ : u x F = w x F)
    (h₁ : ∀ i, x i = 1 → u (Function.update x i 2) F ≤ w (Function.update x i 2) F)
    (h₂ : ∀ a ∈ F, x (v a) = 1 → ∀ h' ∈ F, h' ≠ a →
      u (hit v x h') (F \ {a, h'}) ≤ w (hit v x h') (F \ {a, h'})) :
    revealGen v β ρ u x F ≤ revealGen v β ρ w x F := by
  have hF1 : (0 : ℝ) < (#F : ℝ) - 1 := by
    have : (1 : ℝ) < #F := by exact_mod_cast hF
    linarith
  unfold revealGen
  rw [h₀]
  refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) hρ)
    (mul_le_mul_of_nonneg_left (sum_le_sum fun a ha => ?_) hβ)
  · exact sub_le_sub_right (h₁ i (mem_filter.1 hi).2) _
  · refine sub_le_sub_right (div_le_div_of_nonneg_right (sum_le_sum fun h' hh' => ?_) hF1.le) _
    exact h₂ a (mem_filter.1 ha).1 (mem_filter.1 ha).2 h' (mem_of_mem_erase hh')
      (ne_of_mem_erase hh')

/-! ### The potential of the whole epidemic -/

/-- The vertices that are recovered in `x₀`, and those that are susceptible in `x₀` and have at most
`M` half-edges: the vertices whose half-edges `lawPot` counts. -/
def lowSet (v : H → V) (x₀ : V → Fin 3) (M : ℕ) : Finset V :=
  {i | x₀ i = 2 ∨ (x₀ i = 0 ∧ freeDeg v univ i ≤ M)}

/-- The sum of the deviation potentials (`devPot`, with the scaling factors `scale`) of `inertPot`
for the vertices of `lowSet v x₀ M`, above the level `gB`, and of the numbers of susceptible
vertices with `k` half-edges, above the level `g k`, for `k ≤ M`. -/
noncomputable def lawPot (v : H → V) (β ρ : ℝ) (x₀ : V → Fin 3) (M : ℕ) (g : ℕ → ℝ) (gB C : ℝ)
    (x : V → Fin 3) (F : Finset H) : ℝ :=
  devPot (inertPot v (lowSet v x₀ M) (ρ / (ρ + β))) (scale (Fintype.card H) 1) gB C C x F +
    ∑ k ∈ range (M + 1),
      devPot (fun x _ => (suscDeg v k x : ℝ)) (scale (Fintype.card H) k) (g k) C C x F

/-- The sum of `growthPot`, while more than `X₀` half-edges are free, and of `lawPot` divided by
`e ^ 2`. Under the conditions of `sum_one_sub_le_survivalPot`, it bounds the mean probability that
the epidemic ends early. -/
noncomputable def survivalPot (v : H → V) (β ρ z : ℝ) (x₀ : V → Fin 3) (M : ℕ) (g : ℕ → ℝ)
    (gB C e X₀ : ℝ) (x : V → Fin 3) (F : Finset H) : ℝ :=
  (if X₀ < #F then growthPot v β ρ z x F else 0) +
    (e ^ 2)⁻¹ * lawPot v β ρ x₀ M g gB C x F

omit [Fintype H] [DecidableEq H] [DecidableEq V] in
private theorem devPot_nonneg {G : (V → Fin 3) → Finset H → ℝ} {r : ℕ → ℝ} {g₀ C : ℝ} (hC : 0 ≤ C)
    (x : V → Fin 3) (F : Finset H) : 0 ≤ devPot G r g₀ C C x F := by
  unfold devPot; positivity

omit [Fintype H] [DecidableEq H] [DecidableEq V] in
private theorem lt_of_devPot_lt {G : (V → Fin 3) → Finset H → ℝ} {r : ℕ → ℝ} {g₀ C e : ℝ}
    (hC : 0 ≤ C) (he : 0 < e) (h : devPot G r g₀ C C x F < e ^ 2) : G x F * r #F < g₀ + e := by
  have h1 : (max (G x F * r #F - g₀) 0) ^ 2 < e ^ 2 := by
    refine lt_of_le_of_lt ?_ h
    unfold devPot
    have : 0 ≤ C * (#F : ℝ) + C * (#{i | x i ≠ 2} : ℝ) := by positivity
    linarith
  have h2 := lt_of_pow_lt_pow_left₀ 2 he.le h1
  linarith [le_max_left (G x F * r #F - g₀) 0]

variable {z : ℝ} {M : ℕ} {g : ℕ → ℝ} {gB C e : ℝ}

omit [DecidableEq H] in
private theorem lawPot_nonneg (hC : 0 ≤ C) (x : V → Fin 3) (F : Finset H) :
    0 ≤ lawPot v β ρ x₀ M g gB C x F :=
  add_nonneg (devPot_nonneg hC x F) (sum_nonneg fun _ _ => devPot_nonneg hC x F)

omit [DecidableEq H] in
-- Where `lawPot < e ^ 2`, the susceptible vertices of each low degree are few.
private theorem suscDeg_lt_of_lawPot_lt (hC : 0 ≤ C) (he : 0 < e) (hF : 0 < #F)
    (h : lawPot v β ρ x₀ M g gB C x F < e ^ 2) {k : ℕ} (hk : k ≤ M) :
    (suscDeg v k x : ℝ) < √((#F : ℝ) / Fintype.card H) ^ k * (g k + e) := by
  have hN : 0 < Fintype.card H := hF.trans_le (card_le_univ F)
  have h1 : devPot (fun x _ => (suscDeg v k x : ℝ)) (scale (Fintype.card H) k) (g k) C C x F <
      e ^ 2 := by
    refine lt_of_le_of_lt ?_ h
    have h2 := single_le_sum (f := fun k =>
      devPot (fun x _ => (suscDeg v k x : ℝ)) (scale (Fintype.card H) k) (g k) C C x F)
      (fun _ _ => devPot_nonneg hC x F) (mem_range.2 (Nat.lt_succ_of_le hk))
    have h3 := devPot_nonneg (G := inertPot v (lowSet v x₀ M) (ρ / (ρ + β)))
      (r := scale (Fintype.card H) 1) (g₀ := gB) hC x F
    unfold lawPot
    linarith
  have h2 := lt_of_devPot_lt hC he h1
  have h3 : 0 < √((#F : ℝ) / Fintype.card H) := by
    have : (0 : ℝ) < #F := by exact_mod_cast hF
    have : (0 : ℝ) < Fintype.card H := by exact_mod_cast hN
    exact Real.sqrt_pos.2 (by positivity)
  rw [scale, inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (pow_pos h3 k)] at h2
  linarith

omit [DecidableEq H] in
private theorem inertPot_lt_of_lawPot_lt (hC : 0 ≤ C) (he : 0 < e) (hF : 0 < #F)
    (h : lawPot v β ρ x₀ M g gB C x F < e ^ 2) :
    inertPot v (lowSet v x₀ M) (ρ / (ρ + β)) x F < √((#F : ℝ) / Fintype.card H) * (gB + e) := by
  have hN : 0 < Fintype.card H := hF.trans_le (card_le_univ F)
  have h1 : devPot (inertPot v (lowSet v x₀ M) (ρ / (ρ + β))) (scale (Fintype.card H) 1) gB C C
      x F < e ^ 2 := by
    refine lt_of_le_of_lt ?_ h
    have h2 : 0 ≤ ∑ k ∈ range (M + 1),
        devPot (fun x _ => (suscDeg v k x : ℝ)) (scale (Fintype.card H) k) (g k) C C x F :=
      sum_nonneg fun _ _ => devPot_nonneg hC x F
    unfold lawPot
    linarith
  have h2 := lt_of_devPot_lt hC he h1
  have h3 : 0 < √((#F : ℝ) / Fintype.card H) := by
    have : (0 : ℝ) < #F := by exact_mod_cast hF
    have : (0 : ℝ) < Fintype.card H := by exact_mod_cast hN
    exact Real.sqrt_pos.2 (by positivity)
  rw [scale, pow_one, ← div_eq_mul_inv, div_lt_iff₀ h3] at h2
  linarith

omit [DecidableEq H] in
-- Few susceptible vertices are left if the low degrees are few.
private theorem card_susc_le (hR : Reach v x₀ x F) (M : ℕ) :
    #{i | x i = 0} ≤ ∑ k ∈ range (M + 1), suscDeg v k x +
      #{i | x₀ i = 0 ∧ M < freeDeg v univ i} := by
  have h1 : (univ.filter fun i => x i = 0) ⊆
      ((range (M + 1)).biUnion fun k => univ.filter fun i => x i = 0 ∧ freeDeg v univ i = k) ∪
        univ.filter fun i => x₀ i = 0 ∧ M < freeDeg v univ i := by
    intro i hi
    have hi' := (mem_filter.1 hi).2
    simp only [mem_union, mem_biUnion, mem_range, mem_filter, mem_univ, true_and]
    rcases le_or_gt (freeDeg v univ i) M with h | h
    · exact Or.inl ⟨_, Nat.lt_succ_of_le h, hi', rfl⟩
    · refine Or.inr ⟨?_, h⟩
      by_contra h0
      exact hR.notSusc i h0 hi'
  exact (card_le_card h1).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right card_biUnion_le _))

omit [DecidableEq H] in
-- If no infective half-edge is free, then the free half-edges are inert or susceptible.
private theorem card_free_le (hβ : 0 < β) (hρ : 0 ≤ ρ) (hR : Reach v x₀ x F)
    (h0 : ∀ a ∈ F, x (v a) ≠ 1) (M : ℕ) :
    (#F : ℝ) ≤ inertPot v (lowSet v x₀ M) (ρ / (ρ + β)) x F + 1 +
      ∑ k ∈ range (M + 1), β / (ρ + β) * (k * suscDeg v k x) +
      ∑ i with i ∉ lowSet v x₀ M, (freeDeg v univ i : ℝ) := by
  classical
  set γ := ρ / (ρ + β) with hγ
  have hγ0 : 0 ≤ γ := by positivity
  have hγ1 : γ ≤ 1 := by rw [hγ, div_le_one (by positivity)]; linarith
  have hγ2 : β / (ρ + β) = 1 - γ := by rw [hγ]; field_simp; ring
  set L := lowSet v x₀ M with hL
  have h1 : ∀ h ∈ F, (1 : ℝ) ≤ inertWeight L γ (v h) (x (v h)) +
      (if x (v h) = 0 ∧ freeDeg v univ (v h) ≤ M then 1 - γ else 0) +
        (if v h ∉ L then 1 else 0) := by
    intro h hh
    by_cases hhL : v h ∈ L
    · have h2 : x (v h) = 0 ∨ x (v h) = 1 ∨ x (v h) = 2 := by
        generalize x (v h) = c
        fin_cases c
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      rw [inertWeight, ite_eq_left hhL]
      rcases h2 with h2 | h2 | h2
      · have h3 : freeDeg v univ (v h) ≤ M := by
          rcases (mem_filter.1 hhL).2 with h4 | h4
          · rw [hR.recovered _ h4] at h2; exact absurd h2 (by decide)
          · exact h4.2
        have h5 : ¬ x (v h) = 2 := by rw [h2]; decide
        rw [ite_eq_right h5, ite_eq_left ⟨h2, h3⟩, ite_eq_right (not_not.2 hhL)]
        linarith
      · exact absurd h2 (h0 h hh)
      · rw [ite_eq_left h2]
        have : (0 : ℝ) ≤ if x (v h) = 0 ∧ freeDeg v univ (v h) ≤ M then 1 - γ else 0 := by
          split_ifs
          · linarith
          · exact le_rfl
        have : (0 : ℝ) ≤ if v h ∉ L then 1 else 0 := by rw [ite_eq_right (not_not.2 hhL)]
        linarith
    · rw [ite_eq_left hhL]
      have := inertWeight_nonneg (L := L) hγ0 (v h) (x (v h))
      have : (0 : ℝ) ≤ if x (v h) = 0 ∧ freeDeg v univ (v h) ≤ M then 1 - γ else 0 := by
        split_ifs
        · linarith
        · exact le_rfl
      linarith
  have h2 : (#F : ℝ) ≤ ∑ h ∈ F, inertWeight L γ (v h) (x (v h)) +
      (1 - γ) * #(F.filter fun h => x (v h) = 0 ∧ freeDeg v univ (v h) ≤ M) +
        #(F.filter fun h => v h ∉ L) := by
    calc (#F : ℝ) = ∑ _h ∈ F, (1 : ℝ) := by simp
      _ ≤ _ := sum_le_sum h1
      _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
          nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_comm (1 - γ)]
  have h3 : #(F.filter fun h => x (v h) = 0 ∧ freeDeg v univ (v h) ≤ M) ≤
      ∑ k ∈ range (M + 1), k * suscDeg v k x := by
    have h4 : (F.filter fun h => x (v h) = 0 ∧ freeDeg v univ (v h) ≤ M) ⊆
        (range (M + 1)).biUnion fun k =>
          F.filter fun h => x (v h) = 0 ∧ freeDeg v univ (v h) = k := by
      intro h hh
      simp only [mem_filter, mem_biUnion, mem_range] at hh ⊢
      exact ⟨_, Nat.lt_succ_of_le hh.2.2, hh.1, hh.2.1, rfl⟩
    refine (card_le_card h4).trans (card_biUnion_le.trans (sum_le_sum fun k _ => ?_))
    rw [card_filter_suscDeg hR.susc]
  have h5 : #(F.filter fun h => v h ∉ L) ≤ ∑ i with i ∉ L, freeDeg v univ i := by
    rw [card_eq_sum_card_fiberwise (f := v) (t := univ.filter fun i => i ∉ L)
      (fun h hh => by simpa using (mem_filter.1 hh).2)]
    refine sum_le_sum fun i _ => card_le_card ?_
    intro h hh
    simp only [mem_filter, mem_univ, true_and] at hh ⊢
    exact hh.2
  have h6 : ((#(F.filter fun h => x (v h) = 0 ∧ freeDeg v univ (v h) ≤ M) : ℕ) : ℝ) ≤
      ∑ k ∈ range (M + 1), ((k : ℝ) * suscDeg v k x) := by exact_mod_cast h3
  have h7 : ((#(F.filter fun h => v h ∉ L) : ℕ) : ℝ) ≤ ∑ i with i ∉ L, (freeDeg v univ i : ℝ) := by
    exact_mod_cast h5
  have h8 : ∑ h ∈ F, inertWeight L γ (v h) (x (v h)) = inertPot v L γ x F + γ := by
    unfold inertPot; ring
  rw [h8] at h2
  rw [hγ2, ← mul_sum]
  have h9 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 1 - γ by linarith)
  linarith

-- `lawPot` is superharmonic while more than `a ^ 2 * N` half-edges are free.
private theorem revealGen_lawPot_le (hβ : 0 < β) (hρ : 0 ≤ ρ) (hR : Reach v x₀ x F)
    {a R : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hN : 4 ≤ a ^ 2 * Fintype.card H)
    (hF : a ^ 2 * Fintype.card H < #F) (hRa : (2 / a) ^ (M + 1) ≤ R)
    (hC : ((4 + M) * R) ^ 2 ≤ C) (hg : ∀ k, 0 ≤ g k) (hgB : 0 ≤ gB) :
    revealGen v β ρ (lawPot v β ρ x₀ M g gB C) x F ≤ 0 := by
  have hF4 : (4 : ℝ) < #F := by linarith
  have hF4' : 4 < #F := by exact_mod_cast hF4
  have hN0 : 0 < Fintype.card H := by
    rcases Nat.eq_zero_or_pos (Fintype.card H) with h | h
    · rw [h] at hN; norm_num at hN
    · exact h
  have hN0' : (0 : ℝ) < Fintype.card H := by exact_mod_cast hN0
  have h2a : 1 ≤ 2 / a := by rw [le_div_iff₀ ha]; linarith
  have hscale : ∀ k ≤ M + 1, scale (Fintype.card H) k (#F - 2) ≤ R := by
    intro k hk
    have h1 : a / 2 ≤ √(((#F - 2 : ℕ) : ℝ) / Fintype.card H) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ hN0', Nat.cast_sub (by omega)]
      push_cast
      nlinarith
    calc scale (Fintype.card H) k (#F - 2) ≤ (2 / a) ^ k := by
          refine pow_le_pow_left₀ (inv_nonneg.2 (Real.sqrt_nonneg _)) ?_ k
          exact (inv_anti₀ (by positivity) h1).trans_eq (inv_div a 2)
      _ ≤ (2 / a) ^ (M + 1) := pow_le_pow_right₀ h2a hk
      _ ≤ R := hRa
  have hR0 : 0 ≤ R := (by positivity : (0 : ℝ) ≤ (2 / a) ^ (M + 1)).trans hRa
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have h1 : revealGen v β ρ (lawPot v β ρ x₀ M g gB C) x F =
      revealGen v β ρ (devPot (inertPot v (lowSet v x₀ M) (ρ / (ρ + β)))
        (scale (Fintype.card H) 1) gB C C) x F +
      ∑ k ∈ range (M + 1), revealGen v β ρ
        (devPot (fun x _ => (suscDeg v k x : ℝ)) (scale (Fintype.card H) k) (g k) C C) x F := by
    rw [← revealGen_sum, ← revealGen_add]
    rfl
  rw [h1]
  refine add_nonpos ?_ (sum_nonpos fun k hk => ?_)
  · refine revealGen_devPot_inertPot_le hβ hρ (M := M) (R := R) (fun i hi hxi => ?_) hN0 (by omega)
      (hscale 1 (by omega)) hgB hC
    refine (freeDeg_mono (subset_univ F) i).trans ?_
    rcases (mem_filter.1 hi).2 with h2 | h2
    · rw [hR.recovered i h2] at hxi; exact absurd hxi (by decide)
    · exact h2.2
  · refine revealGen_devPot_suscDeg_le hβ.le hρ hR.susc hN0 (by omega)
      (hscale k (mem_range.1 hk).le) (hg k) (le_trans ?_ hC)
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2

-- `survivalPot` is superharmonic while more than `a ^ 2 * N` half-edges are free.
private theorem revealGen_survivalPot_le (hβ : 0 < β) (hρ : 0 ≤ ρ) (hz : 0 < z)
    (hR : Reach v x₀ x F) {a R X₀ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hN : 4 ≤ a ^ 2 * Fintype.card H)
    (hF : a ^ 2 * Fintype.card H < #F) (hRa : (2 / a) ^ (M + 1) ≤ R)
    (hC : ((4 + M) * R) ^ 2 ≤ C) (hg : ∀ k, 0 ≤ g k) (hgB : 0 ≤ gB)
    (hdrift : X₀ < #F → ∀ b ∈ F, x (v b) = 1 →
      ∑ h' ∈ F.erase b, growthFactor v β ρ z x F h' ≤ z * ((#F : ℝ) - 1)) :
    revealGen v β ρ (survivalPot v β ρ z x₀ M g gB C e X₀) x F ≤ 0 := by
  have hF4 : (4 : ℝ) < #F := by linarith
  have hF4' : 4 < #F := by exact_mod_cast hF4
  have h1 : revealGen v β ρ (survivalPot v β ρ z x₀ M g gB C e X₀) x F =
      revealGen v β ρ (fun x F => if X₀ < (#F : ℝ) then growthPot v β ρ z x F else 0) x F +
        (e ^ 2)⁻¹ * revealGen v β ρ (lawPot v β ρ x₀ M g gB C) x F := by
    rw [← revealGen_const_mul, ← revealGen_add]
    rfl
  rw [h1]
  refine add_nonpos ?_ (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (revealGen_lawPot_le hβ hρ hR ha ha1 hN hF hRa hC hg hgB))
  by_cases hX : X₀ < #F
  · refine le_trans (revealGen_mono (w := growthPot v β ρ z) hβ.le hρ (by omega) ?_ ?_ ?_)
      (revealGen_growthPot_le hβ hρ hz (by omega) (hdrift hX))
    · simp only [hX, ite_true]
    · intro i _; simp only [hX, ite_true, le_refl]
    · intro b _ _ h' _ _
      split_ifs
      · exact le_rfl
      · exact (growthPot_pos hβ hρ hz _ _).le
  · refine le_trans (revealGen_mono (w := fun _ _ => 0) hβ.le hρ (by omega) ?_ ?_ ?_) ?_
    · simp only [hX, ite_false]
    · intro i _; simp only [hX, ite_false, le_refl]
    · intro b hb _ h' hh' hne
      rw [ite_eq_right]
      rw [card_sdiff_pair hb hh' hne, Nat.cast_sub (by omega)]
      push_cast
      push Not at hX
      linarith
    · simp [revealGen]

/-- **A bound for an early end of the epidemic.** Let `p σ x ≥ 0` be `1` if at most `m` vertices are
susceptible in `x`, and satisfy `fixedGen v β ρ σ (p σ) x = 0` otherwise. Let `N` be the number of
half-edges, `β, z, e > 0`, `ρ, gB, g k ≥ 0`, `0 < a ≤ 1`, `4 ≤ a ^ 2 N`, `(2 / a) ^ (M + 1) ≤ R` and
`((4 + M) R) ^ 2 ≤ C`. Let `U` be the number of half-edges at the vertices outside `lowSet v x₀ M`,
and `u` the number of vertices that are susceptible in `x₀` and have more than `M` half-edges.
Suppose that:

* (`hdrift`) for all `x` and `F` with `Reach v x₀ x F` and `X₀ < #F`, and for each half-edge of `F`
  at an infective vertex, the mean of `growthFactor` over the other half-edges of `F` is at most
  `z`;
* (`hmid`) `t (gB + e) + 1 + ∑_{k ≤ M} β / (ρ + β) k t ^ k (g k + e) + U < t ^ 2 N` for all `t > a`
  with `t ^ 2 N ≤ X₀`;
* (`hend`) `∑_{k ≤ M} a ^ k (g k + e) + u ≤ m`.

Then, for all `x` and `F` with `Reach v x₀ x F` and `a ^ 2 N < #F`, if `F` is a union of pairs of
`σ₀`, the mean of `1 - p σ x` over the matchings `σ` that agree with `σ₀` outside `F` is at most
`survivalPot v β ρ z x₀ M g gB C e X₀ x F`. -/
theorem sum_one_sub_le_survivalPot (hβ : 0 < β) (hρ : 0 ≤ ρ) (hz : 0 < z)
    (p : Pairing H → (V → Fin 3) → ℝ) {m : ℝ}
    (hp0 : ∀ σ x, 0 ≤ p σ x) (hpT : ∀ σ x, (#{i | x i = 0} : ℝ) ≤ m → p σ x = 1)
    (hp : ∀ σ x, ¬ (#{i | x i = 0} : ℝ) ≤ m → fixedGen v β ρ σ (p σ) x = 0)
    {a R X₀ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hN : 4 ≤ a ^ 2 * Fintype.card H)
    (hRa : (2 / a) ^ (M + 1) ≤ R) (hC : ((4 + M) * R) ^ 2 ≤ C) (hg : ∀ k, 0 ≤ g k)
    (hgB : 0 ≤ gB) (he : 0 < e)
    (hdrift : ∀ x F, Reach v x₀ x F → X₀ < #F → ∀ b ∈ F, x (v b) = 1 →
      ∑ h' ∈ F.erase b, growthFactor v β ρ z x F h' ≤ z * ((#F : ℝ) - 1))
    (hmid : ∀ t : ℝ, a < t → t ^ 2 * Fintype.card H ≤ X₀ →
      t * (gB + e) + 1 + ∑ k ∈ range (M + 1), β / (ρ + β) * (k * (t ^ k * (g k + e))) +
        ∑ i with i ∉ lowSet v x₀ M, (freeDeg v univ i : ℝ) < t ^ 2 * Fintype.card H)
    (hend : ∑ k ∈ range (M + 1), a ^ k * (g k + e) + #{i | x₀ i = 0 ∧ M < freeDeg v univ i} ≤ m)
    (x : V → Fin 3) (F : Finset H) (σ₀ : Pairing H) (hσ₀ : Pairing.Closed σ₀ F)
    (hx : Reach v x₀ x F) (hF : a ^ 2 * Fintype.card H < #F) :
    ∑ σ ∈ Pairing.agree σ₀ F, (1 - p σ x) ≤
      #(Pairing.agree σ₀ F) * survivalPot v β ρ z x₀ M g gB C e X₀ x F := by
  have hC0 : 0 ≤ C := (sq_nonneg _).trans hC
  have hN0' : (0 : ℝ) < Fintype.card H := by
    by_contra h
    have h1 : (Fintype.card H : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [h1] at hN; norm_num at hN
  have he2 : 0 < e ^ 2 := by positivity
  have hgrow : ∀ (x : V → Fin 3) (F : Finset H),
      0 ≤ if X₀ < (#F : ℝ) then growthPot v β ρ z x F else 0 := by
    intro x F
    split_ifs
    · exact (growthPot_pos hβ hρ hz x F).le
    · exact le_rfl
  have key : ∀ (x : V → Fin 3) (F : Finset H), Reach v x₀ x F →
      a ^ 2 * Fintype.card H - 2 < #F → ¬ (#{i | x i = 0} : ℝ) ≤ m →
        survivalPot v β ρ z x₀ M g gB C e X₀ x F < 1 →
          a ^ 2 * Fintype.card H < #F ∧ ∃ b ∈ F, x (v b) = 1 := by
    intro x F hR hF2 hxT hu
    have hF0' : (0 : ℝ) < #F := by linarith
    have hF0 : 0 < #F := by exact_mod_cast hF0'
    have hlaw : lawPot v β ρ x₀ M g gB C x F < e ^ 2 := by
      have h1 : (e ^ 2)⁻¹ * lawPot v β ρ x₀ M g gB C x F < 1 := by
        unfold survivalPot at hu
        linarith [hgrow x F]
      rwa [inv_mul_lt_iff₀ he2, mul_one] at h1
    set t := √((#F : ℝ) / Fintype.card H) with ht
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    have ht2 : t ^ 2 * Fintype.card H = #F := by
      rw [ht, Real.sq_sqrt (by positivity)]
      field_simp
    have hsusc : ∀ k ∈ range (M + 1), (suscDeg v k x : ℝ) ≤ t ^ k * (g k + e) := fun k hk =>
      (suscDeg_lt_of_lawPot_lt hC0 he hF0 hlaw (Nat.lt_succ_iff.1 (mem_range.1 hk))).le
    have h1 : a ^ 2 * Fintype.card H < #F := by
      by_contra h
      push Not at h
      apply hxT
      have hta : t ≤ a := by
        refine Real.sqrt_le_iff.2 ⟨ha.le, ?_⟩
        rwa [div_le_iff₀ hN0']
      have h2 : (#{i | x i = 0} : ℝ) ≤ ∑ k ∈ range (M + 1), (suscDeg v k x : ℝ) +
          #{i | x₀ i = 0 ∧ M < freeDeg v univ i} := by exact_mod_cast card_susc_le hR M
      refine h2.trans (le_trans (add_le_add_left (sum_le_sum fun k hk => ?_) _) hend)
      refine (hsusc k hk).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0 hta k) ?_)
      linarith [hg k]
    refine ⟨h1, ?_⟩
    by_contra h0
    push Not at h0
    rcases lt_or_ge X₀ (#F : ℝ) with hX | hX
    · have h2 : growthPot v β ρ z x F = 1 := by
        refine prod_eq_one fun i _ => ?_
        split_ifs with hi
        · have h3 : freeDeg v F i = 0 := by
            rw [freeDeg, card_eq_zero, filter_eq_empty_iff]
            intro h hh hhi
            exact h0 h hh (by rw [hhi, hi])
          rw [h3, transGen_zero]
        · rfl
      unfold survivalPot at hu
      rw [ite_eq_left hX, h2] at hu
      have h3 : 0 ≤ (e ^ 2)⁻¹ * lawPot v β ρ x₀ M g gB C x F :=
        mul_nonneg (by positivity) (lawPot_nonneg hC0 x F)
      linarith
    · have hta : a < t := by
        refine Real.lt_sqrt_of_sq_lt ?_
        rwa [lt_div_iff₀ hN0']
      have h2 := hmid t hta (by rw [ht2]; exact hX)
      rw [ht2] at h2
      have h3 := card_free_le hβ hρ hR h0 M
      have h4 := inertPot_lt_of_lawPot_lt hC0 he hF0 hlaw
      have h5 : ∑ k ∈ range (M + 1), β / (ρ + β) * ((k : ℝ) * suscDeg v k x) ≤
          ∑ k ∈ range (M + 1), β / (ρ + β) * (k * (t ^ k * (g k + e))) := by
        refine sum_le_sum fun k hk => ?_
        have h6 := hsusc k hk
        have h7 : 0 ≤ β / (ρ + β) := by positivity
        gcongr
      linarith
  refine sum_one_sub_le v hβ.le hρ {x | (#{i | x i = 0} : ℝ) ≤ m} p hp0 hpT hp
    (fun x F => Reach v x₀ x F ∧ a ^ 2 * Fintype.card H - 2 < #F)
    (survivalPot v β ρ z x₀ M g gB C e X₀) ?_ ?_ ?_ ?_ ?_ ?_ x F σ₀ hσ₀ ⟨hx, by linarith⟩
  · intro x F _
    exact add_nonneg (hgrow x F) (mul_nonneg (by positivity) (lawPot_nonneg hC0 x F))
  · exact fun x F h => h.1.susc
  · exact fun x F h _ _ i hi => ⟨h.1.recover hi, h.2⟩
  · intro x F h hxT hu b hb hxb h' hh' hne
    have h1 := (key x F h.1 h.2 hxT hu).1
    refine ⟨h.1.hit hb hxb hh' hne, ?_⟩
    have h2 : 2 ≤ #F := by
      have : (2 : ℝ) ≤ #F := by linarith
      exact_mod_cast this
    rw [card_sdiff_pair hb hh' hne, Nat.cast_sub h2]
    push_cast
    linarith
  · intro x F h hxT hu
    obtain ⟨b, hb, hxb⟩ := (key x F h.1 h.2 hxT hu).2
    have h1 : 0 < #(F.filter fun h => x (v h) = 1) := card_pos.2 ⟨b, mem_filter.2 ⟨hb, hxb⟩⟩
    have h2 : (0 : ℝ) < #(F.filter fun h => x (v h) = 1) := by exact_mod_cast h1
    positivity
  · intro x F h hxT hu
    have h1 := (key x F h.1 h.2 hxT hu).1
    exact revealGen_survivalPot_le hβ hρ hz h.1 ha ha1 hN h1 hRa hC hg hgB (hdrift x F h.1)

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted.LargeOutbreak
