/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Cascade
public import MathlibExt.GraphTheory.HamiltonCyclePacking.LogClosing

import MathlibExt.GraphTheory.HamiltonCyclePacking.Balance
import MathlibExt.GraphTheory.HamiltonCyclePacking.EvenOrient
import MathlibExt.GraphTheory.HamiltonCyclePacking.LogEvents
import MathlibExt.GraphTheory.HamiltonCyclePacking.SparseArcs
import MathlibExt.GraphTheory.HamiltonCyclePacking.StarReserve
import MathlibExt.GraphTheory.HamiltonCyclePacking.Regularize
import Mathlib.Tactic

/-!
# A chain of stages with random closing pairs
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

open Classical in
/-- A sparse graph in which the vertices of `X` are far apart and short cycles are rare. -/
structure NiceGraph (n : ℕ) (G : Finset (Sym2 (Fin n))) (X : Finset (Fin n)) (q : ℕ) (Δ : ℝ) :
    Prop where
  nd : ∀ e ∈ G, ¬ e.IsDiag
  noX : ∀ x ∈ X, ∀ y ∈ X, s(x, y) ∉ G
  one : ∀ v, #{x ∈ X | s(x, v) ∈ G} ≤ 1
  two : ∀ a ∉ X, #{c | s(a, c) ∈ G ∧ ∃ x ∈ X, s(x, c) ∈ G} ≤ 1
  cyc : ∀ U : Finset (Fin n), #U ≤ 6 * q → #{e ∈ G | ∀ v ∈ e, v ∈ U} ≤ #U
  max : ∀ v, (#{u | s(v, u) ∈ G} : ℝ) ≤ Δ

open Classical in
/-- The `NiceGraph` conditions are inherited by subsets of the edge set. -/
theorem NiceGraph.mono {n : ℕ} {G G' : Finset (Sym2 (Fin n))} {X : Finset (Fin n)} {q : ℕ} {Δ : ℝ}
    (h : NiceGraph n G' X q Δ) (hG : G ⊆ G') : NiceGraph n G X q Δ := by
  refine ⟨fun e he => h.nd e (hG he), fun x hx y hy h' => h.noX x hx y hy (hG h'), fun v => ?_,
    fun a ha => ?_, fun U hU => ?_, fun v => ?_⟩
  · exact (card_le_card fun x hx => mem_filter.mpr
      ⟨(mem_filter.mp hx).1, hG (mem_filter.mp hx).2⟩).trans (h.one v)
  · refine (card_le_card fun c hc => ?_).trans (h.two a ha)
    obtain ⟨-, h1, x, hx, h2⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨mem_univ _, hG h1, x, hx, hG h2⟩
  · exact (card_le_card (filter_subset_filter _ hG)).trans (h.cyc U hU)
  · refine le_trans ?_ (h.max v)
    exact_mod_cast card_le_card fun u hu => mem_filter.mpr ⟨mem_univ _, hG (mem_filter.mp hu).2⟩

open Classical in
/- One stage for a regular graph. Random pairs of density `w / n` off `X` and outside the known
graph `G`, together with a reserve in `G`, turn a `2 a`-regular subgraph of `G` into `a`
edge-disjoint Hamilton cycles, except with an exponentially small probability. -/
private theorem pr_regular_stage (η Λ R κ : ℝ) (hη : 0 < η) (hΛ : 1 ≤ Λ) (hR : 1 ≤ R) (hκ0 : 0 < κ)
    (hκ1 : κ ≤ 1) : ∃ (q : ℕ) (δ c₁ C₁ : ℝ), 0 < q ∧ 0 < δ ∧ δ ≤ 1 / 100 ∧ 0 < c₁ ∧ 0 < C₁ ∧
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (a : ℕ) (r w : ℝ) (X : Finset (Fin n))
      (G W Ea : Finset (Sym2 (Fin n))), η * Real.log n ≤ r → r ≤ Real.log n ^ 80 →
      (a : ℝ) ≤ Λ * r → (#X : ℝ) ≤ n / 100 → NiceGraph n G X q (Real.log n ^ 80) → W ⊆ G →
      Ea ⊆ G → Disjoint W Ea → (∀ v, #{u | s(v, u) ∈ W} = 2 * a) → IsWide n Ea X r R κ δ →
      C₁ * √r ≤ w → w ≤ n →
      pr (closingPool n G X) (w / n) (fun C => ¬ HasCycles (W ∪ (Ea ∪ C)) a) ≤
        Real.exp (-(c₁ * n * w)) := by
  obtain ⟨δ, c₁, C₁, hδ0, hδ1, hc₁, hC₁, hstage⟩ := pr_wide_stage η Λ R κ hη hΛ hR hκ0 hκ1
  have hR0 : 0 < R := by linarith
  have hΛ0 : 0 < Λ := by linarith
  -- the length of short cycles
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = 400 * R / (κ * η) := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = ⌈800 * R * Λ * Real.exp lam / (κ * lam)⌉₊ := ⟨_, rfl⟩
  have hq1 : 800 * R * Λ * Real.exp lam / (κ * lam) ≤ q := by rw [hq]; exact Nat.le_ceil _
  have hq0' : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hq1
  have hq0 : 0 < q := by exact_mod_cast hq0'
  refine ⟨q, δ, c₁, C₁, hq0, hδ0, hδ1, hc₁, hC₁, ?_⟩
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hstage, hlog.eventually_ge_atTop (400 * R / (κ * η)),
    hlog.eventually_ge_atTop (8 / η), Filter.eventually_ge_atTop 1]
      with n h1 n1 n2 hn a r w X G W Ea
    hr hrl ha hX hG hWG hEaG hWE hWd hwide hw hwn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hl0 : 0 < Real.log n := lt_of_lt_of_le (by positivity) n2
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hw0 : 0 ≤ w := le_trans (by positivity) hw
  -- the permutations
  obtain ⟨S, s1, s2, s3, s4⟩ := exists_even_orientation W (fun e he => hG.nd e (hWG he)) hWd
  obtain ⟨σ, c1, c2, c3, c4, c5⟩ := exists_oriented_permutations (H := W)
    (B := fun x y => y ∈ S x) ⟨fun x y h => s3 x y h, fun x y h => s4 x y h⟩
    (fun e he => hG.nd e (hWG he)) (fun x y h => h) s1 s2
  obtain ⟨Ds, d1, d2, d3, d4⟩ := exists_sparse_designated (q := q) hn hq0 (H := W) (X := X)
    (fun x hx y hy h => hG.noX x hx y hy (hWG h)) ((hG.mono hWG).one) ((hG.mono hWG).cyc)
    c1 c2 c3 c4 hlam0
  refine le_trans (pr_mono (by positivity) ((div_le_one hn0).mpr hwn) fun C hC h => ?_)
    (h1 a r w X Ea (closingPool n G X) σ Ds hr hrl ha hX hwide c2 c3 c4
      (fun i hi x h => disjoint_left.mp hWE (c1 i hi x) h)
      (fun i hi x h => (mem_closingPool.mp h).1.2 (hWG (c1 i hi x))) d1 d3 ?_ ?_ ?_ ?_ ?_ ?_ hw hwn)
  · exact fun h' => h (hasCycles_of_family c1 h')
  · rw [disjoint_left]
    exact fun e he he' => (mem_closingPool.mp he').1.2 (hEaG he)
  · refine le_trans ?_ (card_completeBoard_le n)
    exact_mod_cast card_le_card ((filter_subset _ _).trans sdiff_subset)
  · have h2 := two_card_le_degrees hG.nd hG.max
    have h3 : (#{e : Sym2 (Fin n) | ¬ e.IsDiag ∧ (∀ x ∈ e, x ∉ X) ∧ e ∉ closingPool n G X} : ℝ) ≤
        #G := by
      refine Nat.cast_le.mpr (card_le_card fun e he => ?_)
      obtain ⟨-, h3, h4, h5⟩ := mem_filter.mp he
      by_contra hno
      refine h5 (mem_closingPool.mpr ⟨⟨?_, hno⟩, h4⟩)
      obtain ⟨⟨x, y⟩, rfl⟩ := Sym2.mk_surjective e
      exact mem_completeBoard.mpr (by simpa using h3)
    have h4 : (0 : ℝ) ≤ #G := Nat.cast_nonneg _
    linarith
  · intro i hi v hv
    have h2 : #{p | s(v, p) ∈ Ea ∧ ¬ (p ∉ X ∧ σ i p ∉ X ∧ (σ i)⁻¹ p ∉ X)} ≤
        #{x ∈ X | s(x, v) ∈ G} + #{c | s(v, c) ∈ G ∧ ∃ x ∈ X, s(x, c) ∈ G} := by
      refine (card_le_card fun p hp => ?_).trans (card_union_le _ _)
      obtain ⟨-, h3, h4⟩ := mem_filter.mp hp
      by_cases h5 : p ∈ X
      · refine mem_union_left _ (mem_filter.mpr ⟨h5, ?_⟩)
        rw [Sym2.eq_swap]; exact hEaG h3
      · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hEaG h3, ?_⟩)
        by_cases h6 : σ i p ∈ X
        · refine ⟨_, h6, ?_⟩
          rw [Sym2.eq_swap]; exact hWG (c1 i hi p)
        · by_cases h7 : (σ i)⁻¹ p ∈ X
          · refine ⟨_, h7, ?_⟩
            have h8 := c1 i hi ((σ i)⁻¹ p)
            rw [show σ i ((σ i)⁻¹ p) = p from (σ i).apply_symm_apply p] at h8
            exact hWG h8
          · exact absurd ⟨h5, h6, h7⟩ h4
    have h3 : (#{p | s(v, p) ∈ Ea ∧ ¬ (p ∉ X ∧ σ i p ∉ X ∧ (σ i)⁻¹ p ∉ X)} : ℝ) ≤ 2 := by
      exact_mod_cast h2.trans (Nat.add_le_add (hG.one v) (hG.two v hv))
    rw [div_le_iff₀ hη] at n2
    linarith
  · intro v _
    refine (d4 v).trans ?_
    obtain ⟨x, hx⟩ : ∃ x, x = κ / (400 * R) * r := ⟨_, rfl⟩
    have e1 : κ / (100 * R) * r = 4 * x := by rw [hx]; field_simp; norm_num
    have e2 : Real.log n / lam ≤ x := by
      have h2 : Real.log n / lam = κ / (400 * R) * (η * Real.log n) := by rw [hlam]; field_simp
      rw [h2, hx]; gcongr
    have e3 : 2 * a * Real.exp lam / q / lam ≤ x := by
      have h2 : 2 * a * Real.exp lam / q / lam ≤ 2 * (Λ * r) * Real.exp lam / q / lam := by gcongr
      refine h2.trans ?_
      rw [div_div, div_le_iff₀ (by positivity), hx]
      rw [div_le_iff₀ (by positivity)] at hq1
      have h3 : κ / (400 * R) * r * (q * lam) = r / (400 * R) * (q * (κ * lam)) := by ring
      rw [h3]
      calc 2 * (Λ * r) * Real.exp lam = r / (400 * R) * (800 * R * Λ * Real.exp lam) := by
            field_simp; norm_num
        _ ≤ _ := by gcongr
    have e4 : 1 ≤ x := by
      rw [div_le_iff₀ (by positivity)] at n1
      rw [hx, div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
      calc 400 * R ≤ Real.log n * (κ * η) := n1
        _ = κ * (η * Real.log n) := by ring
        _ ≤ κ * r := by gcongr
    rw [add_div, e1]; linarith
  · refine (c5 Ds d2).trans ?_
    have h3 : √(a : ℝ) ≤ √(Λ * r) := Real.sqrt_le_sqrt ha
    have h4 : 16 * (n : ℝ) * √a ≤ 17 * n * √(Λ * r) := by gcongr; norm_num
    linarith

open Classical in
/-- A reserve whose degrees can be corrected: for every small even degree sequence `D` that
vanishes on `X` it contains a wide reserve of degrees `2 c - D v`. -/
def Correctable (n : ℕ) (X : Finset (Fin n)) (N₃ : ℕ) (P : Finset (Sym2 (Fin n))) (c : ℕ)
    (r R κ δ : ℝ) : Prop :=
  ∀ D : Fin n → ℕ, (∀ v ∈ X, D v = 0) → (∀ v, D v ≤ N₃) → Even (∑ v, D v) →
    ∃ P' ⊆ P, (∀ v, #{u | s(v, u) ∈ P'} + D v = 2 * c) ∧ IsWide n P' X r R κ δ

/-- The numerical conditions of a stage. -/
def StageSize (n : ℕ) (η Λ C₁ w : ℝ) (a : ℕ) (r : ℝ) : Prop :=
  η * Real.log n ≤ r ∧ r ≤ Real.log n ^ 80 ∧ (a : ℝ) ≤ Λ * r ∧ C₁ * √r ≤ w

/-- A disjoint chain of `m` correctable reserves and a final wide reserve, with the specified
stage sizes. The parameter `k` is the sum of the input half-degrees over all stages. -/
inductive MidChain (n : ℕ) (X : Finset (Fin n)) (N₃ : ℕ) (η Λ R κ δ C₁ w : ℝ) :
    ℕ → ℕ → ℕ → Finset (Sym2 (Fin n)) → Prop
  | last {a : ℕ} {r : ℝ} {Ea : Finset (Sym2 (Fin n))} (h : IsWide n Ea X r R κ δ)
      (hs : StageSize n η Λ C₁ w a r) : MidChain n X N₃ η Λ R κ δ C₁ w 0 a a Ea
  | step {m a c k : ℕ} {r : ℝ} {P F : Finset (Sym2 (Fin n))} (h : Correctable n X N₃ P c r R κ δ)
      (hs : StageSize n η Λ C₁ w a r) (hd : Disjoint P F)
      (hF : MidChain n X N₃ η Λ R κ δ C₁ w m c k F) :
      MidChain n X N₃ η Λ R κ δ C₁ w (m + 1) a (a + k) (P ∪ F)

open Classical in
/-- The degree at a vertex in a union of disjoint pair sets equals the sum of its degrees in the
two sets. -/
theorem card_nbr_union {n : ℕ} {A B : Finset (Sym2 (Fin n))} (h : Disjoint A B) (v : Fin n) :
    #{u | s(v, u) ∈ A ∪ B} = #{u | s(v, u) ∈ A} + #{u | s(v, u) ∈ B} := by
  rw [← card_union_of_disjoint]
  · congr 1; ext u; simp
  · rw [disjoint_left]
    intro u hu hu'
    exact disjoint_left.mp h (mem_filter.mp hu).2 (mem_filter.mp hu').2

open Classical in
/-- The sum of degrees of a loopless pair set is even. -/
theorem even_sum_degrees {n : ℕ} {C : Finset (Sym2 (Fin n))} (hC : ∀ e ∈ C, ¬ e.IsDiag) :
    Even (∑ v, #{u | s(v, u) ∈ C}) := by
  have h : ∑ v, #{u | s(v, u) ∈ C} = 2 * #C := by
    rw [← sum_pairDeg hC]
    refine sum_congr rfl fun v _ => ?_
    rw [pairDeg_eq_card_nbrs]
  rw [h]; exact even_two_mul _

/-- The product weight of an event impossible on subsets of `E` is at most any nonnegative bound.
-/
theorem pr_void {α : Type*} {E : Finset α} {ρ b : ℝ} {A : Finset α → Prop}
    (h : ∀ S ⊆ E, ¬ A S) (hb : 0 ≤ b) : pr E ρ A ≤ b := by
  refine le_trans (le_of_eq ?_) hb
  rw [pr_congr (B := fun _ => False) fun S hS => ⟨h S hS, False.elim⟩]
  simp [pr]

/-- For `0 ≤ ρ ≤ 1`, the sum of upper bounds on two event probabilities bounds the probability of
their union. -/
theorem pr_or_le_add {α : Type*} {E : Finset α} {ρ a b : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    {A B : Finset α → Prop} (ha : pr E ρ A ≤ a) (hb : pr E ρ B ≤ b) :
    pr E ρ (fun S => A S ∨ B S) ≤ a + b := (pr_or_le h0 h1).trans (add_le_add ha hb)

open Classical in
/-- Under the stated fixed parameter bounds there are positive constants giving a uniform closing
failure estimate for a chain of middle-range stages at sufficiently large orders. -/
theorem pr_mid_chain (η Λ R κ : ℝ) (hη : 0 < η) (hΛ : 1 ≤ Λ) (hR : 1 ≤ R) (hκ0 : 0 < κ)
    (hκ1 : κ ≤ 1) : ∃ (q : ℕ) (δ c₁ C₁ : ℝ), 0 < q ∧ 0 < δ ∧ δ ≤ 1 / 100 ∧ 0 < c₁ ∧ 0 < C₁ ∧
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (N₃ : ℕ) (w : ℝ) (X : Finset (Fin n)), (#X : ℝ) ≤ n / 100 →
      0 ≤ w → w ≤ n → ∀ (m a k : ℕ) (F : Finset (Sym2 (Fin n))),
      MidChain n X N₃ η Λ R κ δ C₁ w m a k F → ∀ (G W : Finset (Sym2 (Fin n))), W ⊆ G → F ⊆ G →
      Disjoint W F → (∀ v, #{u | s(v, u) ∈ W} = 2 * a) →
      pr (closingPool n G X) (1 - (1 - w / n) ^ (m + 1)) (fun C =>
        NiceGraph n (G ∪ C) X q (Real.log n ^ 80) ∧ (∀ v, #{u | s(v, u) ∈ C} ≤ N₃) ∧
          ¬ HasCycles (W ∪ F ∪ C) k) ≤
            (m + 1) * (((N₃ : ℝ) + 1) ^ n * Real.exp (-(c₁ * n * w))) := by
  obtain ⟨q, δ, c₁, C₁, hq0, hδ0, hδ1, hc₁, hC₁, hstage⟩ :=
      pr_regular_stage η Λ R κ hη hΛ hR hκ0 hκ1
  refine ⟨q, δ, c₁, C₁, hq0, hδ0, hδ1, hc₁, hC₁, ?_⟩
  filter_upwards [hstage, Filter.eventually_ge_atTop 3] with n hst hn N₃ w X hX hw0 hwn m a k F hF
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hρ0 : 0 ≤ w / n := by positivity
  have hρ1 : w / n ≤ 1 := (div_le_one hn0).mpr hwn
  have hN1 : (1 : ℝ) ≤ ((N₃ : ℝ) + 1) ^ n :=
    one_le_pow₀ (by have : (0 : ℝ) ≤ N₃ := Nat.cast_nonneg _; linarith)
  have he0 := Real.exp_pos (-(c₁ * n * w))
  induction hF with
  | @last a r Ea hwide hs =>
    intro G W hWG hFG hWF hWd
    obtain ⟨s1, s2, s3, s4⟩ := hs
    rw [zero_add, pow_one, sub_sub_cancel, Nat.cast_zero, zero_add, one_mul]
    by_cases hG : NiceGraph n G X q (Real.log n ^ 80)
    · refine le_trans (pr_mono hρ0 hρ1 fun C _ h => ?_) ((hst a r w X G W Ea s1 s2 s3 hX hG hWG hFG
        hWF hWd hwide s4 hwn).trans (le_mul_of_one_le_left he0.le hN1))
      rw [← union_assoc]; exact h.2.2
    · exact pr_void (fun C _ h => hG (h.1.mono subset_union_left)) (by positivity)
  | @step m a c k r P F hcor hs hd hF ih =>
    intro G W hWG hFG hWF hWd
    obtain ⟨s1, s2, s3, s4⟩ := hs
    have hPG : P ⊆ G := subset_union_left.trans hFG
    have hF'G : F ⊆ G := subset_union_right.trans hFG
    have hWP : Disjoint W P := disjoint_of_subset_right subset_union_left hWF
    have hWF' : Disjoint W F := disjoint_of_subset_right subset_union_right hWF
    have hb0 : 0 ≤ ((m : ℝ) + 1) * (((N₃ : ℝ) + 1) ^ n * Real.exp (-(c₁ * n * w))) := by positivity
    -- void cases
    by_cases hG : NiceGraph n G X q (Real.log n ^ 80)
    swap
    · exact pr_void (fun C _ h => hG (h.1.mono subset_union_left)) (by positivity)
    -- the choice of the reserves
    choose! Q hQ1 hQ2 hQ3 using hcor
    -- the failure of the first stage
    let 𝒟 : Finset (Fin n → ℕ) := Fintype.piFinset fun _ => range (N₃ + 1)
    have h𝒟 : (#𝒟 : ℝ) = ((N₃ : ℝ) + 1) ^ n := by
      simp only [𝒟, Fintype.card_piFinset, card_range, prod_const, card_univ, Fintype.card_fin]
      push_cast; rfl
    let Good : (Fin n → ℕ) → Prop := fun D => (∀ v ∈ X, D v = 0) ∧ (∀ v, D v ≤ N₃) ∧ Even (∑ v, D v)
    have hfail : pr (closingPool n G X) (w / n) (fun C => ∃ D ∈ 𝒟, Good D ∧
        ¬ HasCycles (W ∪ (Q D ∪ C)) a) ≤ ((N₃ : ℝ) + 1) ^ n * Real.exp (-(c₁ * n * w)) := by
      rw [← h𝒟]
      refine pr_exists_card_le hρ0 hρ1 𝒟 _ fun D _ => ?_
      by_cases hD : Good D
      · refine le_trans (pr_mono hρ0 hρ1 fun C _ h => h.2) (hst a r w X G W (Q D) s1 s2 s3 hX hG hWG
          ((hQ1 D hD.1 hD.2.1 hD.2.2).trans hPG)
          (disjoint_of_subset_right (hQ1 D hD.1 hD.2.1 hD.2.2) hWP) hWd
          (hQ3 D hD.1 hD.2.1 hD.2.2) s4 hwn)
      · exact pr_void (fun C _ h => hD h.1) he0.le
    -- two rounds
    have e1 : 1 - (1 - w / n) ^ (m + 1 + 1) =
      1 - (1 - w / n) * (1 - (1 - (1 - w / n) ^ (m + 1))) := by
      rw [sub_sub_cancel]; ring
    have hpos : (0 : ℝ) ≤ 1 - w / n := by linarith
    have h1 : (1 - w / n) ^ (m + 1) ≤ 1 := pow_le_one₀ hpos (by linarith)
    have h2 : 0 ≤ (1 - w / n) ^ (m + 1) := by positivity
    rw [e1, ← pr_split]
    have key : ∀ C₁ ⊆ closingPool n G X, pr (closingPool n G X \ C₁) (1 - (1 - w / n) ^ (m + 1))
        (fun C₂ => NiceGraph n (G ∪ (C₁ ∪ C₂)) X q (Real.log n ^ 80) ∧
          (∀ v, #{u | s(v, u) ∈ C₁ ∪ C₂} ≤ N₃) ∧ ¬ HasCycles (W ∪ (P ∪ F) ∪ (C₁ ∪ C₂)) (a + k)) ≤
        (if ∃ D ∈ 𝒟, Good D ∧ ¬ HasCycles (W ∪ (Q D ∪ C₁)) a then 1 else 0) +
          (m + 1) * (((N₃ : ℝ) + 1) ^ n * Real.exp (-(c₁ * n * w))) := by
      intro C₁ hC₁
      by_cases hbad : ∃ D ∈ 𝒟, Good D ∧ ¬ HasCycles (W ∪ (Q D ∪ C₁)) a
      · rw [ite_eq_left hbad]
        have := pr_le_one (E := closingPool n G X \ C₁) (A := fun C₂ =>
          NiceGraph n (G ∪ (C₁ ∪ C₂)) X q (Real.log n ^ 80) ∧ (∀ v, #{u | s(v, u) ∈ C₁ ∪ C₂} ≤ N₃) ∧
            ¬ HasCycles (W ∪ (P ∪ F) ∪ (C₁ ∪ C₂)) (a + k))
              (by linarith : 0 ≤ 1 - (1 - w / n) ^ (m + 1))
          (by linarith)
        linarith
      rw [ite_eq_right hbad, zero_add]
      by_cases hvoid : ∀ v, #{u | s(v, u) ∈ C₁} ≤ N₃
      swap
      · exact pr_void (fun C _ h => hvoid fun v => le_trans (card_le_card fun u hu =>
          mem_filter.mpr ⟨mem_univ _, mem_union_left _ (mem_filter.mp hu).2⟩) (h.2.1 v)) hb0
      -- the degrees of the closing pairs
      have hC₁d : ∀ e ∈ C₁, ¬ e.IsDiag := fun e he =>
        not_isDiag_of_mem_completeBoard (mem_closingPool.mp (hC₁ he)).1.1
      obtain ⟨D, hD⟩ : ∃ D : Fin n → ℕ, ∀ v, D v = #{u | s(v, u) ∈ C₁} := ⟨_, fun _ => rfl⟩
      have hDgood : Good D := by
        refine ⟨fun v hv => ?_, fun v => by rw [hD]; exact hvoid v, ?_⟩
        · rw [hD, card_eq_zero, filter_eq_empty_iff]
          exact fun u _ h => (mem_closingPool.mp (hC₁ h)).2 v (Sym2.mem_mk_left _ _) hv
        · rw [sum_congr rfl fun v _ => hD v]; exact even_sum_degrees hC₁d
      have hDmem : D ∈ 𝒟 := Fintype.mem_piFinset.mpr fun v =>
        mem_range.mpr (Nat.lt_succ_of_le (hDgood.2.1 v))
      have hcyc : HasCycles (W ∪ (Q D ∪ C₁)) a := by
        by_contra h; exact hbad ⟨D, hDmem, hDgood, h⟩
      have q1 := hQ1 D hDgood.1 hDgood.2.1 hDgood.2.2
      have q2 := hQ2 D hDgood.1 hDgood.2.1 hDgood.2.2
      have hGC : Disjoint G C₁ := by
        rw [disjoint_left]
        exact fun e he he' => (mem_closingPool.mp (hC₁ he')).1.2 he
      have hQC : Disjoint (Q D) C₁ := disjoint_of_subset_left (q1.trans hPG) hGC
      obtain ⟨W', w1, w2, w3⟩ := HasCycles.exists_rest hn hWd (P := Q D ∪ C₁) (c := c) (fun v => by
        rw [card_nbr_union hQC, ← hD]; exact q2 v) (by
        rw [disjoint_union_right]
        exact ⟨disjoint_of_subset_right q1 hWP, disjoint_of_subset_left hWG hGC⟩) hcyc
      have hW'G : W' ⊆ G ∪ C₁ := w1.trans (union_subset (hWG.trans subset_union_left)
        (union_subset ((q1.trans hPG).trans subset_union_left) subset_union_right))
      have hpool : closingPool n G X \ C₁ = closingPool n (G ∪ C₁) X := by
        ext e
        rw [mem_sdiff, mem_closingPool, mem_closingPool, mem_union]
        tauto
      have hdisF : Disjoint (W ∪ (Q D ∪ C₁)) F := by
        rw [disjoint_union_left, disjoint_union_left]
        exact ⟨hWF', disjoint_of_subset_left q1 hd, (disjoint_of_subset_left hF'G hGC).symm⟩
      rw [hpool]
      refine le_trans (pr_mono (by linarith) (by linarith) fun C₂ hC₂ h => ?_)
        (ih (G ∪ C₁) W' hW'G (hF'G.trans subset_union_left) (disjoint_of_subset_left w1 hdisF) w2)
      obtain ⟨h3, h4, h5⟩ := h
      refine ⟨by rwa [union_assoc], fun v => le_trans (card_le_card fun u hu => mem_filter.mpr
        ⟨mem_univ _, mem_union_right _ (mem_filter.mp hu).2⟩) (h4 v), fun h6 => h5 ?_⟩
      have h7 : Disjoint (W ∪ (Q D ∪ C₁)) (F ∪ C₂) := by
        rw [disjoint_union_right]
        refine ⟨hdisF, ?_⟩
        rw [disjoint_left]
        intro e he he'
        have h8 := (mem_closingPool.mp (hC₂ he')).1.2
        rcases mem_union.mp he with h | h
        · exact h8 (mem_union_left _ (hWG h))
        · rcases mem_union.mp h with h | h
          · exact h8 (mem_union_left _ (hPG (q1 h)))
          · exact h8 (mem_union_right _ h)
      refine (w3 (F ∪ C₂) k h7 (by rwa [← union_assoc])).mono ?_
      intro e he
      simp only [mem_union] at he ⊢
      rcases he with (h | h | h) | h | h
      · exact .inl (.inl h)
      · exact .inl (.inr (.inl (q1 h)))
      · exact .inr (.inl h)
      · exact .inl (.inr (.inr h))
      · exact .inr (.inr h)
    refine (ex_mono hρ0 hρ1 key).trans ?_
    rw [ex_add, ex_const, ex_ite_eq_pr]
    push_cast
    linarith

end MathlibExt.GraphTheory.HamiltonCyclePacking
