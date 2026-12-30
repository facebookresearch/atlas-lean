/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.HenonWanderingDomain.Parameters
public import MathlibExt.Dynamics.HenonWanderingDomain.Shadowing
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.LinearCombination

/-!
# Existence of Hénon maps with a wandering Fatou component

The pseudo-orbit for the itinerary and the parameters of `IsFamily.exists_words` is a tangent
chain, and the corresponding Hénon map has a component of its bounded-iterate Fatou set whose
forward images are pairwise disjoint (`exists_henon_wandering`).
-/

public section

open Filter Topology Polynomial
open MathlibExt.Analysis.SeveralComplexVariablesShared

namespace MathlibExt.Dynamics.HenonWanderingDomain

private theorem eval_map_ofReal (p : ℝ[X]) (x : ℝ) :
    (p.map Complex.ofRealHom).eval (x : ℂ) = ((p.eval x : ℝ) : ℂ) :=
  (eval_map _ _).trans (eval₂_at_apply Complex.ofRealHom x)

private theorem critPoint_paramIndex (k : ℕ) : critPoint (paramIndex k) = critPoint k := by
  simp only [critPoint, paramIndex, Nat.mod_mod]

private theorem cell_le {κ : Cell} (h : ∀ i, κ ≠ .c i) {z : ℝ} (hz : |z - κ.center| ≤ κ.radius) :
    z ≤ 5 := by
  have h1 := (abs_le.mp hz).2
  have hg := gapWidth_bounds
  rcases κ with j | _ | _ | e | i
  · have h2 := multSq_pos
    have h3 := (abs_le.mp (abs_digit_le (j := j) (by omega))).2
    have h4 := multSq_bounds
    change z - digit j / multSq ≤ (1 + gapWidth / 2 + 13 * jac ^ 2) / multSq at h1
    rw [jac_sq] at *
    have h5 : digit j / multSq ≤ 1 := by
      rw [div_le_one h2]; linarith
    have h6 : (1 + gapWidth / 2 + 13 * (1 / 10 ^ 24)) / multSq ≤ 1 := by
      rw [div_le_one h2]; linarith
    linarith
  · change z - 3 ≤ 1 / 5 at h1
    linarith
  · change z - (1 + gapWidth / 2) ≤ gapWidth / 4 at h1
    linarith
  · cases e
    · change z - 43 / 10 ≤ 1 / 10 at h1
      linarith
    · change z - 49 / 10 ≤ 1 / 10 at h1
      linarith
  · exact absurd rfl (h i)

-- The numerical inequality for the errors at the tangency times.
private theorem error_succ {K u u' σN ΛN X : ℝ} (hK : 1 ≤ K) (hu : 0 < u)
    (hu1 : 100 * (8 * K + 2) ^ 3 * 22 ^ 20 * u ≤ 1) (hu' : u ^ 6 / 22 ^ 4 ≤ u' ^ 4)
    (hσ : σN ≤ u ^ 8) (hΛ0 : 0 ≤ ΛN) (hΛ : ΛN * u ≤ 1)
    (hX : X = 4 * K * (u ^ 4) ^ 2 + u ^ 8 + jac * ((4 * K + 1) * u ^ 8)) :
    σN * u ^ 4 + 2 * (ΛN * X) ≤ u' ^ 4 := by
  have hj := jac_pos
  have hj' : jac ≤ 1 := by norm_num [jac]
  have hX1 : X ≤ (8 * K + 2) * u ^ 8 := by
    have h1 : jac * ((4 * K + 1) * u ^ 8) ≤ 1 * ((4 * K + 1) * u ^ 8) := by gcongr
    rw [hX]
    calc _ ≤ 4 * K * (u ^ 4) ^ 2 + u ^ 8 + 1 * ((4 * K + 1) * u ^ 8) := by gcongr
      _ = _ := by ring
  have hC : (0 : ℝ) < 8 * K + 2 := by linarith
  have h2 : ΛN * X ≤ (8 * K + 2) * u ^ 7 := by
    calc ΛN * X ≤ ΛN * ((8 * K + 2) * u ^ 8) := by gcongr
      _ = (ΛN * u) * ((8 * K + 2) * u ^ 7) := by ring
      _ ≤ 1 * ((8 * K + 2) * u ^ 7) := by gcongr
      _ = _ := one_mul _
  have hu2 : u ≤ 1 := by
    have : (1 : ℝ) ≤ 100 * (8 * K + 2) ^ 3 * 22 ^ 20 := by
      have : (1 : ℝ) ≤ (8 * K + 2) ^ 3 := one_le_pow₀ (by linarith)
      linarith
    nlinarith
  have h3 : σN * u ^ 4 ≤ u ^ 7 := by
    calc σN * u ^ 4 ≤ u ^ 8 * u ^ 4 := by gcongr
      _ = u ^ 7 * u ^ 5 := by ring
      _ ≤ u ^ 7 * 1 := by gcongr; exact pow_le_one₀ hu.le hu2
      _ = _ := mul_one _
  refine le_trans ?_ hu'
  rw [le_div_iff₀ (by norm_num)]
  have h4 : (16 * K + 5) * 22 ^ 4 * u ≤ 1 := by
    refine le_trans ?_ hu1
    gcongr
    · have h5 : (8 * K + 2) * 1 ≤ (8 * K + 2) * (8 * K + 2) ^ 2 := by
        gcongr
        exact one_le_pow₀ (by linarith)
      nlinarith
    · norm_num
    · norm_num
  calc (σN * u ^ 4 + 2 * (ΛN * X)) * 22 ^ 4
      ≤ (u ^ 7 + 2 * ((8 * K + 2) * u ^ 7)) * 22 ^ 4 := by gcongr
    _ = ((16 * K + 5) * 22 ^ 4 * u) * u ^ 6 := by ring
    _ ≤ 1 * u ^ 6 := by gcongr
    _ = _ := one_mul _

-- The numerical inequality for the second error at the tangency times.
private theorem error_succ' {K u u' ϑN ΛN X : ℝ} (hK : 1 ≤ K) (hu : 0 < u)
    (hu1 : 100 * (8 * K + 2) ^ 3 * 22 ^ 20 * u ≤ 1) (hu' : u ^ 12 / 22 ^ 8 ≤ u' ^ 8)
    (hϑ : ϑN ≤ 22 ^ 9 * u ^ 9) (hΛ0 : 0 ≤ ΛN) (hΛ : ΛN * u ≤ 1) (hX0 : 0 ≤ X)
    (hX : X = 4 * K * (u ^ 4) ^ 2 + u ^ 8 + jac * ((4 * K + 1) * u ^ 8)) :
    2 * ϑN * u ^ 4 + 16 * K * (ΛN * X) ^ 2 ≤ (4 * K + 1) * u' ^ 8 := by
  have hj := jac_pos
  have hj' : jac ≤ 1 := by norm_num [jac]
  have hX1 : X ≤ (8 * K + 2) * u ^ 8 := by
    have h1 : jac * ((4 * K + 1) * u ^ 8) ≤ 1 * ((4 * K + 1) * u ^ 8) := by gcongr
    rw [hX]
    calc _ ≤ 4 * K * (u ^ 4) ^ 2 + u ^ 8 + 1 * ((4 * K + 1) * u ^ 8) := by gcongr
      _ = _ := by ring
  have hC : (0 : ℝ) < 8 * K + 2 := by linarith
  have h2 : ΛN * X ≤ (8 * K + 2) * u ^ 7 := by
    calc ΛN * X ≤ ΛN * ((8 * K + 2) * u ^ 8) := by gcongr
      _ = (ΛN * u) * ((8 * K + 2) * u ^ 7) := by ring
      _ ≤ 1 * ((8 * K + 2) * u ^ 7) := by gcongr
      _ = _ := one_mul _
  have hC3 : (1 : ℝ) ≤ (8 * K + 2) ^ 3 := one_le_pow₀ (by linarith)
  have hu2 : u ≤ 1 := by
    have : (1 : ℝ) ≤ 100 * (8 * K + 2) ^ 3 * 22 ^ 20 := by linarith
    nlinarith
  have h3 : u ^ 12 / 22 ^ 8 ≤ (4 * K + 1) * u' ^ 8 := by
    refine hu'.trans ?_
    have : 0 ≤ u' ^ 8 := le_trans (by positivity) hu'
    nlinarith
  refine le_trans ?_ h3
  rw [le_div_iff₀ (by norm_num)]
  have h4 : 4 * 22 ^ 17 * u ≤ 1 := by
    refine le_trans ?_ hu1
    have : (4 * 22 ^ 17 : ℝ) ≤ 100 * (8 * K + 2) ^ 3 * 22 ^ 20 := by linarith
    gcongr
  have h5 : 32 * K * (8 * K + 2) ^ 2 * 22 ^ 8 * u ≤ 1 := by
    refine le_trans ?_ hu1
    have h6 : 32 * K * (8 * K + 2) ^ 2 ≤ 100 * (8 * K + 2) ^ 3 := by
      have h7 : 0 ≤ (8 * K + 2) ^ 2 := by positivity
      have h8 : 32 * K ≤ 100 * (8 * K + 2) := by linarith
      calc 32 * K * (8 * K + 2) ^ 2 ≤ 100 * (8 * K + 2) * (8 * K + 2) ^ 2 := by gcongr
        _ = _ := by ring
    have h9 : (0 : ℝ) ≤ 100 * (8 * K + 2) ^ 3 := by positivity
    gcongr
    · norm_num
    · norm_num
  have hΛX : 0 ≤ ΛN * X := mul_nonneg hΛ0 hX0
  calc (2 * ϑN * u ^ 4 + 16 * K * (ΛN * X) ^ 2) * 22 ^ 8
      ≤ (2 * (22 ^ 9 * u ^ 9) * u ^ 4 + 16 * K * ((8 * K + 2) * u ^ 7) ^ 2) * 22 ^ 8 := by
        gcongr
    _ = 1 / 2 * (4 * 22 ^ 17 * u) * u ^ 12 +
          1 / 2 * (32 * K * (8 * K + 2) ^ 2 * 22 ^ 8 * u) * u * u ^ 12 := by ring
    _ ≤ 1 / 2 * 1 * u ^ 12 + 1 / 2 * 1 * 1 * u ^ 12 := by gcongr
    _ = _ := by ring

private theorem exists_segment_length (C : ℝ) :
    ∃ N₀ ≥ 1000, ∀ n ≥ N₀, C * (1 / 22 : ℝ) ^ n ≤ 1 := by
  have h1 : Tendsto (fun n : ℕ => C * (1 / 22 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 22)
      (by norm_num)).const_mul C
  obtain ⟨n, hn⟩ := eventually_atTop.mp (h1.eventually_le_const (by norm_num : (0 : ℝ) < 1))
  exact ⟨max n 1000, le_max_right _ _, fun m hm => hn m ((le_max_left _ _).trans hm)⟩

-- The properties of the pseudo-orbit in terms of the real polynomial `p`.
private structure IsRealChain (p : ℝ[X]) (N₀ : ℕ) (z s r : ℤ → ℝ) : Prop where
  reg : ∀ k d : ℕ, 0 < d → d < segLen N₀ k → p.eval (z (critTime N₀ k + 1 + d)) =
    z (critTime N₀ k + 1 + d + 1) + jac * z (critTime N₀ k + 1 + d - 1)
  stable : ∀ k d : ℕ, 0 < d → d < segLen N₀ k → s (critTime N₀ k + 1 + d) *
    (p.derivative.eval (z (critTime N₀ k + 1 + d)) - s (critTime N₀ k + 1 + d + 1)) = jac
  unstable : ∀ k d : ℕ, 0 < d → d < segLen N₀ k → r (critTime N₀ k + 1 + d + 1) *
    (p.derivative.eval (z (critTime N₀ k + 1 + d)) - jac * r (critTime N₀ k + 1 + d)) = 1
  mult_le : ∀ k d : ℕ, 0 < d → d < segLen N₀ k →
    |p.derivative.eval (z (critTime N₀ k + 1 + d)) - s (critTime N₀ k + 1 + d + 1)| ≤ 11
  pos_le : ∀ k d : ℕ, 0 < d → d < segLen N₀ k → z (critTime N₀ k + 1 + d) ≤ 5
  crit : ∀ k : ℕ, |z (critTime N₀ k + 1 + 1) - (p.eval (z (critTime N₀ k + 1)) -
    jac * z (critTime N₀ k + 1 - 1))| ≤ (1 / 22 : ℝ) ^ (8 * segLen N₀ k)
  tangent : ∀ k : ℕ, p.derivative.eval (z (critTime N₀ k + 1)) =
    s (critTime N₀ k + 1 + 1) + jac * r (critTime N₀ k + 1)
  unstable_start : ∀ k : ℕ, r (critTime N₀ k + 1 + 1) = 0
  le_pos_crit : ∀ k : ℕ, 539 / 100 ≤ z (critTime N₀ k + 1)
  abs_pos_le : ∀ n, |z n| ≤ 10
  abs_stable_le : ∀ n, |s n| ≤ jac
  abs_unstable_le : ∀ n, |r n| ≤ 1 / 4

private theorem IsFamily.exists_realChain {P : (Fin 16 → ℝ) → ℝ[X]}
    {E E' : (Fin 16 → ℝ) → ℝ → ℝ} (h : IsFamily P E E') {N₀ : ℕ} (hN : 1000 ≤ N₀) :
    ∃ (t : Fin 16 → ℝ) (z s r : ℤ → ℝ), (∀ i, |t i| ≤ 1) ∧ IsRealChain (P t) N₀ z s r := by
  obtain ⟨X, Y, t, hY, ht, hdef⟩ := h.exists_words hN
  have hE := h.pert t ht
  have hz := isChain_chainSol hE (itinLim_bounded (N₀ := N₀) (X := X) hY)
  simp only [blockDefect, chainDefect] at hdef
  generalize chainSol (E t) (E' t) (itinLim N₀ X Y) = x at hz hdef
  refine ⟨t, fun n => (x n).1, fun n => (x n).2.1, fun n => (x n).2.2, ht, ?_⟩
  · have hj := jac_pos
    have hj' := jac_le
    have ht' := tiny_le
    have hm := ten_le_mult
    have hm' : mult ≤ 10 + 1 / 100 := by norm_num [mult]
    have hcell := fun k (d : ℕ) (hd : 0 < d) (hd' : d < segLen N₀ k) =>
      (isSegment_itinLim (X := X) hN hY k).exists_cell hE hz hd hd'
    have hcrit := fun k => hz.abs_sub_crit_le hE (itinLim_crit (X := X) (Y := Y) hN k)
    have hP : ∀ k, (P t).eval (x (critTime N₀ k + 1)).1 = 3 + t (paramIndex k) +
        10 * ((x (critTime N₀ k + 1)).1 - critPoint k) ^ 2 + E t (x (critTime N₀ k + 1)).1 ∧
        (P t).derivative.eval (x (critTime N₀ k + 1)).1 =
          20 * ((x (critTime N₀ k + 1)).1 - critPoint k) + E' t (x (critTime N₀ k + 1)).1 := by
      intro k
      have := h.crit t (paramIndex k) (x (critTime N₀ k + 1)).1 (by
        rw [critPoint_paramIndex]; exact hcrit k)
      rwa [critPoint_paramIndex] at this
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hz.pos_le, hz.stable_le, hz.unstable_le⟩
    · intro k d hd hd'
      obtain ⟨κ, hκ, hι, hκz⟩ := hcell k d hd hd'
      have h1 := (h.reg t κ _ hκ hκz).1
      have h2 := hz.pos_reg _ _ hι
      rw [h1]
      linarith
    · intro k d hd hd'
      obtain ⟨κ, hκ, hι, hκz⟩ := hcell k d hd hd'
      rw [(h.reg t κ _ hκ hκz).2]
      exact hz.stable_reg _ _ hι
    · intro k d hd hd'
      obtain ⟨κ, hκ, hι, hκz⟩ := hcell k d hd hd'
      rw [(h.reg t κ _ hκ hκz).2]
      exact hz.unstable_reg _ _ hι
    · intro k d hd hd'
      obtain ⟨κ, hκ, -, hκz⟩ := hcell k d hd hd'
      rw [(h.reg t κ _ hκ hκz).2]
      have h1 := abs_le.mp (hE.abs_deriv_le (x (critTime N₀ k + 1 + d)).1)
      have h2 := abs_le.mp (hz.stable_le (critTime N₀ k + 1 + d + 1))
      rw [abs_le]
      constructor <;> linarith
    · intro k d hd hd'
      obtain ⟨κ, hκ, -, hκz⟩ := hcell k d hd hd'
      exact cell_le hκ hκz
    · intro k
      rw [(hP k).1, abs_sub_comm]
      refine le_trans (le_of_eq ?_) (hdef k)
      congr 1
      ring
    · intro k
      rw [(hP k).2]
      exact hz.pos_crit _ _ (itinLim_crit hN k)
    · intro k
      exact hz.unstable_crit _ _ (itinLim_crit (X := X) (Y := Y) hN k)
    · intro k
      have h1 := abs_le.mp (hcrit k)
      have h2 := critPoint_mem k
      linarith [h2.1]

-- The pseudo-orbit of the construction is a tangent chain.
private theorem IsFamily.exists_tangentChain {P : (Fin 16 → ℝ) → ℝ[X]} {E E' : (Fin 16 → ℝ) → ℝ → ℝ}
    (h : IsFamily P E E') : ∃ t : Fin 16 → ℝ, (∀ i, |t i| ≤ 1) ∧
      ∃ (K Λ σ ϑ : ℝ) (T N : ℕ → ℕ) (z s r : ℕ → ℂ) (w Ω e : ℕ → ℝ),
        TangentChain (fun x => ((P t).map Complex.ofRealHom).eval x)
          (fun x => ((P t).map Complex.ofRealHom).derivative.eval x) (jac : ℂ) K Λ σ ϑ T N z s r
          w Ω e := by
  obtain ⟨K, hK1, hK⟩ := h.taylor
  obtain ⟨N₀, hN, hsmall⟩ := exists_segment_length (100 * (8 * K + 2) ^ 3 * 22 ^ 20)
  obtain ⟨t, z, s, r, ht, H⟩ := h.exists_realChain hN
  have hj := jac_pos
  have hj' := jac_le
  have hj1 : jac ≤ 1 := by linarith
  have hd : ∀ x : ℝ, ((P t).map Complex.ofRealHom).derivative.eval (x : ℂ) =
      (((P t).derivative.eval x : ℝ) : ℂ) := by
    intro x
    rw [derivative_map, eval_map_ofReal]
  have hidx : ∀ k i : ℕ, ((critTime N₀ k + 1 + i + 1 : ℕ) : ℤ) =
      critTime N₀ k + 1 + (i + 1 : ℕ) := by
    intro k i; push_cast; ring
  have hidx' : ∀ k i : ℕ, ((critTime N₀ k + 1 + i + 2 : ℕ) : ℤ) =
      critTime N₀ k + 1 + (i + 1 : ℕ) + 1 := by
    intro k i; push_cast; ring
  have hidx'' : ∀ k i : ℕ, ((critTime N₀ k + 1 + i : ℕ) : ℤ) =
      critTime N₀ k + 1 + (i + 1 : ℕ) - 1 := by
    intro k i; push_cast; ring
  have hc1 : ∀ k : ℕ, ((critTime N₀ k + 1 : ℕ) : ℤ) = critTime N₀ k + 1 := by
    intro k; push_cast; ring
  have hc2 : ∀ k : ℕ, ((critTime N₀ k + 2 : ℕ) : ℤ) = critTime N₀ k + 1 + 1 := by
    intro k; push_cast; ring
  have hc0 : ∀ k : ℕ, ((critTime N₀ k : ℕ) : ℤ) = critTime N₀ k + 1 - 1 := by
    intro k; ring
  set u : ℕ → ℝ := fun k => (1 / 22 : ℝ) ^ segLen N₀ k with hu
  have hu0 : ∀ k, 0 < u k := fun k => by positivity
  have hus : ∀ k, 100 * (8 * K + 2) ^ 3 * 22 ^ 20 * u k ≤ 1 := fun k =>
    hsmall _ ((Nat.le_add_right _ _).trans (le_segLen N₀ k))
  have hu6 : ∀ k, u k ^ 6 / 22 ^ 4 ≤ u (k + 1) ^ 4 := by
    intro k
    have h1 : segLen N₀ (k + 1) * 4 ≤ segLen N₀ k * 6 + 4 := by rw [segLen_succ]; omega
    have h2 := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 22) (by norm_num) h1
    rw [pow_add, pow_mul, pow_mul] at h2
    refine le_trans (le_of_eq ?_) h2
    rw [div_pow 1 22 4, one_pow, mul_one_div]
  have hu12 : ∀ k, u k ^ 12 / 22 ^ 8 ≤ u (k + 1) ^ 8 := by
    intro k
    have h1 : segLen N₀ (k + 1) * 8 ≤ segLen N₀ k * 12 + 8 := by rw [segLen_succ]; omega
    have h2 := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 22) (by norm_num) h1
    rw [pow_add, pow_mul, pow_mul] at h2
    refine le_trans (le_of_eq ?_) h2
    rw [div_pow 1 22 8, one_pow, mul_one_div]
  have hNpos : ∀ k, 1 ≤ segLen N₀ k := fun k => by have := le_segLen N₀ k; omega
  have hΛ : ∀ k, (22 : ℝ) ^ (segLen N₀ k - 1) * u k ≤ 1 := by
    intro k
    have h1 : (22 : ℝ) ^ (segLen N₀ k - 1) ≤ 22 ^ segLen N₀ k :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    have h2 : (22 : ℝ) ^ segLen N₀ k * u k = 1 := by
      rw [hu, ← mul_pow]
      norm_num
    have := hu0 k
    calc _ ≤ (22 : ℝ) ^ segLen N₀ k * u k := by gcongr
      _ = 1 := h2
  have hσ : ∀ k, jac ^ segLen N₀ k ≤ u k ^ 8 := by
    intro k
    rw [hu, ← pow_mul, mul_comm, pow_mul]
    gcongr
    norm_num [jac]
  have hϑ : ∀ k, (jac / 2) ^ (segLen N₀ k - 1) ≤ 22 ^ 9 * u k ^ 9 := by
    intro k
    obtain ⟨m, hm⟩ : ∃ m, segLen N₀ k = m + 1 := ⟨segLen N₀ k - 1, by have := hNpos k; omega⟩
    have h1 : 22 ^ 9 * u k ^ 9 = ((1 / 22 : ℝ) ^ 9) ^ m := by
      simp only [hu, hm]
      rw [← pow_mul, ← pow_mul, add_mul, pow_add, mul_comm 9 m, one_mul]
      rw [← mul_assoc, mul_comm ((22 : ℝ) ^ 9), mul_assoc, ← mul_pow]
      norm_num
    rw [h1, hm, Nat.add_sub_cancel]
    gcongr
    norm_num [jac]
  refine ⟨t, ht, K, 22, jac, jac / 2, critTime N₀, segLen N₀, fun n => (z n : ℂ),
    fun n => (s n : ℂ), fun n => (r n : ℂ), fun k => u k ^ 4, fun k => (4 * K + 1) * u k ^ 8,
    fun k => u k ^ 8, ?_⟩
  have hX : ∀ k, 0 ≤ 4 * K * (u k ^ 4) ^ 2 + u k ^ 8 + jac * ((4 * K + 1) * u k ^ 8) := by
    intro k
    have := hu0 k
    positivity
  have hnj : ‖(jac : ℂ)‖ = jac := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hj]
  have hsegt : Tendsto (segLen N₀) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.le_add_left k N₀).trans (le_segLen N₀ k)) tendsto_id
  exact
  { one_le_K := hK1
    two_le_Λ := by norm_num
    σ_nonneg := hj.le
    σ_le_one := hj1
    σ_sq_le := by norm_num [jac]
    ϑ_le_one := by linarith
    T_zero := rfl
    T_succ := critTime_succ N₀
    one_le_N := hNpos
    tendsto_N := hsegt
    taylor := fun n ζ hζ => hK t ht (z n) (H.abs_pos_le n) ζ hζ
    reg := fun k i hi => by
      have h1 := H.reg k (i + 1) (Nat.succ_pos i) hi
      rw [hidx, hidx', hidx'', eval_map_ofReal, h1]
      push_cast
      ring
    crit := fun k => by
      have h1 := H.crit k
      have h2 : u k ^ 8 = (1 / 22 : ℝ) ^ (8 * segLen N₀ k) := by
        rw [hu, ← pow_mul, mul_comm 8]
      rw [hc0, hc1, hc2, eval_map_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, h2]
      exact h1
    s_eq := fun k i hi => by
      have h1 := H.stable k (i + 1) (Nat.succ_pos i) hi
      rw [hidx, hidx', hd, ← Complex.ofReal_sub, ← Complex.ofReal_mul, h1]
    r_eq := fun k i hi => by
      have h1 := H.unstable k (i + 1) (Nat.succ_pos i) hi
      rw [hidx, hidx', hd, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_mul, h1,
        Complex.ofReal_one]
    r_start := fun k => by
      rw [hc2, H.unstable_start k, Complex.ofReal_zero]
    tang := fun k => by
      rw [hc1, hc2, hd, H.tangent k]
      push_cast
      ring
    s_le := fun n => by
      rw [Complex.norm_real]
      exact H.abs_stable_le n
    r_le := fun n => by
      rw [Complex.norm_real]
      exact (H.abs_unstable_le n).trans (by norm_num)
    δr_le := fun n => by
      rw [norm_mul, hnj, Complex.norm_real]
      calc jac * ‖r n‖ ≤ jac * (1 / 4) := by gcongr; exact H.abs_unstable_le n
        _ = jac / 2 / 2 := by ring
    mult_le := fun k i hi => by
      have h1 := H.mult_le k (i + 1) (Nat.succ_pos i) hi
      rw [hidx, hidx', hd, ← Complex.ofReal_sub, Complex.norm_real]
      exact h1.trans (by norm_num)
    w_pos := fun k => pow_pos (hu0 k) 4
    Ω_pos := fun k => mul_pos (by linarith) (pow_pos (hu0 k) 8)
    w_le := fun k => by
      have h1 := hus k
      have h2 := hu0 k
      have h3 : (1 : ℝ) ≤ (8 * K + 2) ^ 2 := one_le_pow₀ (by linarith)
      have h4 : 8 * K ≤ 100 * (8 * K + 2) ^ 3 * 22 ^ 20 := by
        have h5 : (8 * K + 2) * 1 ≤ (8 * K + 2) * (8 * K + 2) ^ 2 := by gcongr
        have h6 : (8 * K + 2) * (8 * K + 2) ^ 2 = (8 * K + 2) ^ 3 := by ring
        linarith
      have h7 : u k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h8 : u k ^ 4 ≤ u k := by
        calc u k ^ 4 = u k * u k ^ 3 := by ring
          _ ≤ u k * 1 := by gcongr; exact pow_le_one₀ h2.le h7
          _ = u k := mul_one _
      calc 8 * K * u k ^ 4 ≤ (100 * (8 * K + 2) ^ 3 * 22 ^ 20) * u k := by gcongr
        _ ≤ 1 := h1
    tendsto_w := by
      have h1 : Tendsto u atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 22)
          (by norm_num)).comp hsegt
      simpa using h1.pow 4
    w_succ := fun k => by
      rw [hnj]
      exact error_succ hK1 (hu0 k) (hus k) (hu6 k) (hσ k) (by positivity) (hΛ k) rfl
    Ω_succ := fun k => by
      rw [hnj]
      exact error_succ' hK1 (hu0 k) (hus k) (hu12 k) (hϑ k) (by positivity) (hΛ k) (hX k) rfl
    bounded := ⟨10, fun n => by rw [Complex.norm_real]; exact H.abs_pos_le n⟩
    separated := ⟨39 / 100, by norm_num, fun k j hj1 hj2 => by
      have h1 := H.pos_le k j hj1 hj2
      have h2 := H.le_pos_crit k
      rw [show ((critTime N₀ k + 1 + j : ℕ) : ℤ) = critTime N₀ k + 1 + j by push_cast; ring, hc1,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)⟩ }

-- The polynomials of the family are not affine.
private theorem IsFamily.two_le_natDegree {P : (Fin 16 → ℝ) → ℝ[X]}
    {E E' : (Fin 16 → ℝ) → ℝ → ℝ} (h : IsFamily P E E') {t : Fin 16 → ℝ} (ht : ∀ i, |t i| ≤ 1) :
    2 ≤ (P t).natDegree := by
  by_contra hcon
  push Not at hcon
  have h1 : (P t).derivative.natDegree ≤ 0 := by
    have := natDegree_derivative_le (P t)
    omega
  have h2 := eq_C_of_natDegree_le_zero h1
  have h3 := (h.crit t 0 (critPoint ((0 : Fin 16) : ℕ)) (by norm_num)).2
  have h4 := (h.reg t .o 3 (by simp) (by
    change |(3 : ℝ) - 3| ≤ 1 / 5
    norm_num)).2
  rw [h2, eval_C] at h3 h4
  have hE := h.pert t ht
  have h5 := abs_le.mp (hE.abs_deriv_le (critPoint ((0 : Fin 16) : ℕ)))
  have h6 := abs_le.mp (hE.abs_deriv_le 3)
  have h7 := ten_le_mult
  have h8 := tiny_le
  rw [sub_self, mul_zero, zero_add] at h3
  linarith

/-- Existence of a wandering domain. There are a complex polynomial `p` of degree at least two and a
nonzero complex number `δ` such that the Hénon map `(x, y) ↦ (p x - δ y, x)` has a component of its
bounded-iterate Fatou set whose forward images are pairwise disjoint. -/
theorem exists_henon_wandering : ∃ (p : ℂ[X]) (δ : ℂ), 2 ≤ p.natDegree ∧ δ ≠ 0 ∧
    ∃ x₀ ∈ fatouSet fun v : Fin 2 → ℂ => ![p.eval (v 0) - δ * v 1, 1 * v 0], ∀ n m : ℕ, n ≠ m →
      Disjoint ((fun v : Fin 2 → ℂ => ![p.eval (v 0) - δ * v 1, 1 * v 0])^[n] ''
          connectedComponentIn
            (fatouSet fun v : Fin 2 → ℂ => ![p.eval (v 0) - δ * v 1, 1 * v 0]) x₀)
        ((fun v : Fin 2 → ℂ => ![p.eval (v 0) - δ * v 1, 1 * v 0])^[m] ''
          connectedComponentIn
            (fatouSet fun v : Fin 2 → ℂ => ![p.eval (v 0) - δ * v 1, 1 * v 0]) x₀) := by
  obtain ⟨P, E, E', h⟩ := exists_isFamily
  obtain ⟨t, ht, K, Λ, σ, ϑ, T, N, z, s, r, w, Ω, e, hchain⟩ := h.exists_tangentChain
  have hj : (jac : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr jac_pos.ne'
  refine ⟨(P t).map Complex.ofRealHom, jac, ?_, hj, ?_⟩
  · rw [natDegree_map_eq_of_injective Complex.ofRealHom.injective]
    exact h.two_le_natDegree ht
  · exact hchain.exists_wandering hj (Polynomial.differentiable _)

end MathlibExt.Dynamics.HenonWanderingDomain
