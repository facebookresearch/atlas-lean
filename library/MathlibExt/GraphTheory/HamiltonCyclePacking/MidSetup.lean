/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.MidPieces

import MathlibExt.GraphTheory.HamiltonCyclePacking.Balance
import Mathlib.Tactic

/-!
# The chain of reserves in a random graph
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

/- The members of a decreasing chain. -/
private theorem chain_subset {α : Type*} {U : ℕ → Finset α} {J : ℕ} (h : ∀ i < J, U (i + 1) ⊆ U i)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ J) : U j ⊆ U i := by
  induction j, hij using Nat.le_induction with
  | base => exact Subset.rfl
  | succ j hij ih => exact (h j (by omega)).trans (ih (by omega))

/-- The numerical conditions for the chain of reserves. -/
structure SetupSize (n m k N₃ κ κ₀ : ℕ) (c : ℕ → ℕ) (p₁ ε₁ l δ C₁ w r' s E δ₀ : ℝ) : Prop where
  m0 : 0 < m
  r'e : r' = p₁ / 2 ^ (m + 1) * n / 2
  p0 : 0 < p₁
  piece : ∀ j < m, PieceSize n κ (c j) N₃ (p₁ / 2 ^ (j + 2)) ε₁ l δ
  δ0 : 0 < δ
  last1 : 96 * l ≤ δ * (p₁ / 2 ^ (m + 1) * n)
  last2 : 128 ≤ δ * (p₁ / 2 ^ (m + 1) * n)
  st1 : ∀ j < m, Real.log n ≤ c j ∧ (c j : ℝ) ≤ Real.log n ^ 80 ∧ C₁ * √(c j) ≤ w
  st2 : ∀ j, j + 1 < m → (c j : ℝ) ≤ 10 * c (j + 1)
  st3 : (c (m - 1) : ℝ) ≤ 10 * r'
  st4 : Real.log n ≤ r' ∧ r' ≤ Real.log n ^ 80 ∧ C₁ * √r' ≤ w
  sum1 : ∑ j ∈ range m, c j ≤ k
  sum2 : (k : ℝ) ≤ ((∑ j ∈ range m, c j : ℕ) : ℝ) + 10 * c 0
  slack : 2 * δ₀ + 2 + m * (2 * N₃ + 4) + 10 * r' ≤ s
  δ₀0 : 0 < δ₀
  E0 : 1 / 2 ≤ E
  κ₀4 : 4 ≤ κ₀
  l0 : 0 ≤ l
  n0 : 2 * E ≤ p₁ / 4 * ((n : ℝ) - 1) / 4
  n1 : E ≤ 3 / 16 * (p₁ / 4) * κ₀
  n2 : (E / δ₀ + 1) * (2 * p₁ * κ₀ + 48 * l) + E + 48 * l + 1 ≤ p₁ / 4 * ((n : ℝ) - 1) / 4

open Classical in
/-- Under the stated chain, separation, degree and size hypotheses, `H` contains a middle-range
chain and a disjoint regular input graph. -/
theorem exists_midChain {n m k N₃ κ κ₀ : ℕ} {c : ℕ → ℕ} {p₁ ε₁ l δ C₁ w r' s E δ₀ : ℝ}
    (N : SetupSize n m k N₃ κ κ₀ c p₁ ε₁ l δ C₁ w r' s E δ₀) (hn : 100 ≤ n)
    {H : Finset (Sym2 (Fin n))} {U : ℕ → Finset (Sym2 (Fin n))} {X : Finset (Fin n)}
    (hU0 : U 0 ⊆ H) (hH : H ⊆ completeBoard n) (hU : ∀ i < m + 1, U (i + 1) ⊆ U i)
    (hXX : ∀ x ∈ X, ∀ y ∈ X, s(x, y) ∉ H) (hX1 : ∀ v, #{x ∈ X | s(x, v) ∈ H} ≤ 1)
    (hXn : 256 * (#X : ℝ) ≤ δ ^ 2 * n)
    (hmain : IsCorrector n (U 0 \ U 1) (p₁ / 4) (2 * p₁) (48 * l) κ₀)
    (hpiece : ∀ j < m, MidPiece n (U (j + 1) \ U (j + 1 + 1)) (p₁ / 2 ^ (j + 2)) ε₁ l κ)
    (hlast : MidPiece n (U (m + 1)) (p₁ / 2 ^ (m + 1)) ε₁ l κ)
    (hk : ∀ v, 2 * k ≤ #{u | s(v, u) ∈ H}) (hs : ∀ v ∉ X, 2 * (k : ℝ) + s ≤ #{u | s(v, u) ∈ H})
    (hE : ∀ v, (#{u | s(v, u) ∈ H} : ℝ) + 1 ≤ 2 * k + 2 * E) :
    ∃ (a : ℕ) (W F : Finset (Sym2 (Fin n))), MidChain n X N₃ 1 10 10 (1 / 16) δ C₁ w m a k F ∧
      W ⊆ H ∧ F ⊆ H ∧ Disjoint W F ∧ ∀ v, #{u | s(v, u) ∈ W} = 2 * a := by
  have hn0 : 0 < n := by omega
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20,
    z21⟩ := N
  have hUH : ∀ i ≤ m + 1, U i ⊆ H := fun i hi => (chain_subset hU (Nat.zero_le i) hi).trans hU0
  -- the reserves
  have hex : ∀ j < m, ∃ P ⊆ U (j + 1) \ U (j + 1 + 1), (∀ v ∈ X, #{u | s(v, u) ∈ P} = 2 * c j) ∧
      (∀ v ∉ X, #{u | s(v, u) ∈ P} = 2 * c j + (2 * N₃ + 4)) ∧
      Correctable n X N₃ P (c j) (c j) 10 (1 / 16) δ := by
    intro j hj
    have h1 : U (j + 1) \ U (j + 1 + 1) ⊆ H := sdiff_subset.trans (hUH (j + 1) (by omega))
    exact (hpiece j hj).exists_correctable (z4 j hj) hn (h1.trans hH)
      (fun x hx y hy h => hXX x hx y hy (h1 h)) fun v => (card_le_card fun x hx => mem_filter.mpr
        ⟨(mem_filter.mp hx).1, h1 (mem_filter.mp hx).2⟩).trans (hX1 v)
  choose! P hP1 hP2 hP3 hP4 using hex
  -- the last reserve
  obtain ⟨Ea, hEa⟩ : ∃ Ea, Ea = (U (m + 1)).filter fun e => ∀ x ∈ e, x ∉ X := ⟨_, rfl⟩
  have hEaU : Ea ⊆ U (m + 1) := by rw [hEa]; exact filter_subset _ _
  have z4' := z4 0 z1
  have hδ1 : δ ≤ 1 / 100 := z4'.δ1
  have hε1 : ε₁ ≤ 1 / 100 := by linarith [z4'.ε1]
  have hwide : IsWide n Ea X r' 10 (1 / 16) δ := by
    rw [hEa, z2]
    exact hlast.isWide_last hn0 (by positivity) hε1 z5 z4'.κ4 z4'.κ2 z6 z7 (by linarith) hXn
      fun v => (card_le_card fun x hx => mem_filter.mpr
        ⟨(mem_filter.mp hx).1, hUH (m + 1) le_rfl (mem_filter.mp hx).2⟩).trans (hX1 v)
  -- the union of the reserves from a stage on
  let F : ℕ → Finset (Sym2 (Fin n)) := fun i => (Ico i m).biUnion P ∪ Ea
  have hFU : ∀ i ≤ m, F i ⊆ U (i + 1) := by
    intro i hi
    refine union_subset (biUnion_subset.mpr fun j hj => ?_) (hEaU.trans
      (chain_subset hU (by omega) le_rfl))
    obtain ⟨h1, h2⟩ := mem_Ico.mp hj
    exact ((hP1 j h2).trans sdiff_subset).trans (chain_subset hU (by omega) (by omega))
  have hFs : ∀ i < m, F i = P i ∪ F (i + 1) := by
    intro i hi
    simp only [F]
    rw [← union_assoc, ← biUnion_insert]
    congr 2
    ext j; simp only [mem_Ico, mem_insert]; omega
  have hPF : ∀ i < m, Disjoint (P i) (F (i + 1)) := by
    intro i hi
    rw [disjoint_left]
    exact fun e he he' => (mem_sdiff.mp (hP1 i hi he)).2 (hFU (i + 1) (by omega) he')
  have hchain : ∀ t ≤ m, ∀ a : ℕ, (a : ℝ) ≤ 10 * (if t = 0 then r' else (c (m - t) : ℝ)) →
      MidChain n X N₃ 1 10 10 (1 / 16) δ C₁ w t a (a + ∑ j ∈ Ico (m - t) m, c j) (F (m - t)) := by
    intro t
    induction t with
    | zero =>
      intro _ a ha
      rw [ite_eq_left rfl] at ha
      have h1 : F (m - 0) = Ea := by simp [F]
      have h2 : a + ∑ j ∈ Ico (m - 0) m, c j = a := by simp
      rw [h1, h2]
      exact .last hwide ⟨by rw [one_mul]; exact z11.1, z11.2.1, ha, z11.2.2⟩
    | succ t ih =>
      intro ht a ha
      rw [ite_eq_right (Nat.succ_ne_zero t)] at ha
      obtain ⟨i, hi⟩ : ∃ i, i = m - (t + 1) := ⟨_, rfl⟩
      have hi1 : m - t = i + 1 := by omega
      have him : i < m := by omega
      rw [← hi] at ha ⊢
      have h1 := ih (by omega) (c i) (by
        by_cases h : t = 0
        · rw [ite_eq_left h]
          have : i = m - 1 := by omega
          rw [this]; exact z10
        · rw [ite_eq_right h, hi1]; exact z9 i (by omega))
      rw [hi1] at h1
      have h2 : a + ∑ j ∈ Ico i m, c j = a + (c i + ∑ j ∈ Ico (i + 1) m, c j) := by
        rw [sum_eq_sum_Ico_succ_bot him]
      rw [hFs i him, h2]
      exact .step (hP4 i him) ⟨by rw [one_mul]; exact (z8 i him).1, (z8 i him).2.1, ha,
        (z8 i him).2.2⟩ (hPF i him) h1
  -- the degrees of the reserves
  have hdegF : ∀ (g : ℕ → ℕ) (v : Fin n), (∀ j < m, #{u | s(v, u) ∈ P j} = g j) → ∀ t ≤ m,
      #{u | s(v, u) ∈ F (m - t)} = ∑ j ∈ Ico (m - t) m, g j + #{u | s(v, u) ∈ Ea} := by
    intro g v hg t
    induction t with
    | zero => intro _; have h1 : F (m - 0) = Ea := by simp [F]
              rw [h1]; simp
    | succ t ih =>
      intro ht
      obtain ⟨i, hi⟩ : ∃ i, i = m - (t + 1) := ⟨_, rfl⟩
      have hi1 : m - t = i + 1 := by omega
      have him : i < m := by omega
      have h1 := ih (by omega)
      rw [hi1] at h1
      rw [← hi, hFs i him, card_nbr_union (hPF i him), hg i him, h1,
        sum_eq_sum_Ico_succ_bot him, add_assoc]
  have hF0 : F (m - m) = F 0 := by rw [Nat.sub_self]
  have hIco : Ico (m - m) m = range m := by rw [Nat.sub_self]; exact (range_eq_Ico m).symm
  -- the main part
  obtain ⟨csum, hcs⟩ : ∃ S : ℕ, S = ∑ j ∈ range m, c j := ⟨_, rfl⟩
  rw [← hcs] at z12 z13
  have hFH : F 0 ⊆ H := (hFU 0 (Nat.zero_le m)).trans (hUH 1 (by omega))
  have hdegX : ∀ v ∈ X, #{u | s(v, u) ∈ F 0} = 2 * csum := by
    intro v hv
    have h1 := hdegF (fun j => 2 * c j) v (fun j hj => hP2 j hj v hv) m le_rfl
    rw [hF0, hIco, ← mul_sum, ← hcs] at h1
    have h2 : #{u | s(v, u) ∈ Ea} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro u _ h
      rw [hEa] at h
      exact (mem_filter.mp h).2 v (Sym2.mem_mk_left _ _) hv
    rw [h1, h2, add_zero]
  have hdego : ∀ v ∉ X, (#{u | s(v, u) ∈ F 0} : ℝ) ≤ 2 * csum + m * (2 * N₃ + 4) + 10 * r' := by
    intro v hv
    have h1 := hdegF (fun j => 2 * c j + (2 * N₃ + 4)) v (fun j hj => hP3 j hj v hv) m le_rfl
    rw [hF0, hIco, sum_add_distrib, ← mul_sum, ← hcs, sum_const, card_range, smul_eq_mul] at h1
    have h2 := hwide.hi v
    have h3 : (#{u | s(v, u) ∈ F 0} : ℝ) = 2 * csum + m * (2 * N₃ + 4) + #{u | s(v, u) ∈ Ea} := by
      exact_mod_cast h1
    linarith
  have hdeglo : ∀ v, 2 * csum ≤ #{u | s(v, u) ∈ F 0} := by
    intro v
    by_cases hv : v ∈ X
    · exact (hdegX v hv).ge
    · have h1 := hdegF (fun j => 2 * c j + (2 * N₃ + 4)) v (fun j hj => hP3 j hj v hv) m le_rfl
      rw [hF0, hIco, sum_add_distrib, ← mul_sum, ← hcs] at h1
      omega
  have hsum : ∀ v, #{u | s(v, u) ∈ H \ F 0} + #{u | s(v, u) ∈ F 0} = #{u | s(v, u) ∈ H} :=
    fun v => card_nbr_sdiff hFH v
  have hsumr : ∀ v, (#{u | s(v, u) ∈ H \ F 0} : ℝ) + #{u | s(v, u) ∈ F 0} = #{u | s(v, u) ∈ H} :=
    fun v => by exact_mod_cast hsum v
  have hak : ((k - csum : ℕ) : ℝ) = k - csum := by rw [Nat.cast_sub z12]
  obtain ⟨W, w1, w2⟩ := hmain.exists_regular (M' := H \ F 0) (X := X) (a := k - csum) (E := E)
    (δ := δ₀) (fun e he => mem_sdiff.mpr ⟨hU0 (mem_sdiff.mp he).1, fun h =>
      (mem_sdiff.mp he).2 (hFU 0 (Nat.zero_le m) h)⟩) (sdiff_subset.trans hH)
    (fun x hx y hy h => hXX x hx y hy (mem_sdiff.mp h).1) (fun v => (card_le_card fun x hx =>
      mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_sdiff.mp (mem_filter.mp hx).2).1⟩).trans (hX1 v))
    (by positivity) z17 (by positivity) (by positivity) z16 z15 (fun v => by
      by_cases hv : v ∈ X
      · have h1 := hsum v
        rw [hdegX v hv] at h1
        have h2 := hk v
        omega
      · have h1 := hsumr v
        have h2 := hs v hv
        have h3 := hdego v hv
        have h4 : ((2 * (k - csum) : ℕ) : ℝ) ≤ #{u | s(v, u) ∈ H \ F 0} := by
          push_cast [hak]; linarith
        exact_mod_cast h4) (fun v hv => by
      have h1 := hsumr v
      have h2 := hs v hv
      have h3 := hdego v hv
      rw [hak]; linarith) (fun v => by
      have h1 := hsumr v
      have h2 := hE v
      have h3 : (2 * (csum : ℝ)) ≤ #{u | s(v, u) ∈ F 0} := by exact_mod_cast hdeglo v
      rw [hak]; linarith) z19 z20 z21
  have h5 := hchain m le_rfl (k - csum) (by
    rw [ite_eq_right z1.ne', Nat.sub_self, hak]; linarith)
  rw [hF0, hIco, ← hcs, Nat.sub_add_cancel z12] at h5
  exact ⟨k - csum, W, F 0, h5, w1.trans sdiff_subset, hFH,
    disjoint_of_subset_left w1 disjoint_sdiff_self_left, w2⟩

end MathlibExt.GraphTheory.HamiltonCyclePacking
