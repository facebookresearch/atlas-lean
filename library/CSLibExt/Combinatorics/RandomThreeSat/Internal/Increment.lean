/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Secant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A comparison on one sufficiently short time step
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal

noncomputable section

open Filter Topology Rates Finset Census Occupancy Axis

variable {n K T J : ℕ} {x : Census n} {s : Slab} {R b H m d u v a c t ε P : ℝ}

private theorem tube_of_small (hu : u ∈ Set.Ico (0 : ℝ) 1) (hn : 0 < (n : ℝ)) (hb : x.Balanced)
    (hq : x.Quiet) (hx : x.score (expWeight 2) ≤ R * n) (h : ∀ i ∈ axes K, over s u a x i ≤ t) :
    Tube s R K u (a+t) x := by
  refine ⟨hu,hn,hb,hq,hx,?_,?_,?_⟩
  · have hp := h moreTwo (by simp [axes])
    have hm := h lessTwo (by simp [axes])
    simp only [over,value_moreTwo,value_lessTwo,target] at hp hm
    rw [abs_le]; constructor <;> linarith
  · have hp := h moreThree (by simp [axes])
    have hm := h lessThree (by simp [axes])
    simp only [over,value_moreThree,value_lessThree,target] at hp hm
    rw [abs_le]; constructor <;> linarith
  · intro ij hij
    have hi := h (pair ij) (pair_mem.mpr hij)
    rw [over,value_pair,target] at hi
    linarith

private theorem adjacent_cell (h : Region s R b H K u (a + t) x) (ht : 0 < t)
    (htail : R ≤ a * 2 ^ K) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    x.freq i j ≤ s.bound u i j + a + t := by
  by_cases he : (i,j) ∈ square K
  · rw [add_assoc]; exact h.tube.cells _ he
  simp only [square,mem_product,mem_Ico] at he
  have hv := x.freq_exp h.tube.pop h.tube.moment i j
  have h₀ := (x.freq_bounds i j).1
  have hw := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show K ≤ i+j by omega)) h₀
  have hh := le_of_mul_le_mul_right (hw.trans (hv.trans htail)) (by positivity : 0 < (2:ℝ)^K)
  linarith only [hh,ht,h.good.bound_nonneg h.time i j]

private theorem active_axis (h : Region s R b H K u (a + t) x) (ha : 0 < a) (ht : 0 < t)
    (htail : R ≤ a * 2 ^ K) (hs : (2 * (K : ℝ) + 1) * t ≤ a) (i : Axis) (hi : i ∈ axes K)
    (hactive : target s i u + a - t ≤ i.value x) :
    fluid (s.drive u x.density) x (s.free u) i.obs ≤ speed s i u + 34*H^2*(a+t) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := fluid_clause (s.drive u x.density) x (s.free u)
  have hp : 0 ≤ H^2*(a+t) := by positivity
  have hv := h.velocity
  cases i with
  | moreTwo => rw [h₁,speed]; linarith only [hp,abs_le.mp hv.1]
  | lessTwo => rw [h₂,speed]; linarith only [hp,abs_le.mp hv.1]
  | moreThree => rw [h₃,speed]; linarith only [hp,abs_le.mp hv.2]
  | lessThree => rw [h₄,speed]; linarith only [hp,abs_le.mp hv.2]
  | pair ij =>
    rw [pair_mem] at hi
    rw [fluid_pair _ _ hi,speed]
    rw [target,value_pair] at hactive
    simp only [square,mem_product,mem_Ico] at hi
    have hj : (ij.1:ℝ) + ij.2 + 1 ≤ 2*(K:ℝ)+1 := by
      exact_mod_cast (show ij.1+ij.2+1 ≤ 2*K+1 by omega)
    exact h.cell_velocity ha.le ht.le (le_add_of_nonneg_right ht.le)
      ((mul_le_mul_of_nonneg_right hj ht.le).trans hs) hactive
      (adjacent_cell h ht htail (by omega) hi.2.1) (adjacent_cell h ht htail hi.1.1 (by omega))

/-- Upper-obstacle increment estimates for a single time step. -/
def Increments (s : Slab) (K : ℕ) (H u v a c t : ℝ) : Prop :=
  ∀ i ∈ axes K,
    |(target s i v + c) - (target s i u + a)| ≤ t ∧
      (speed s i u - t + (1+68*H^2)*a)*(v-u) ≤ (target s i v+c)-(target s i u+a)

private theorem obstacle_change (h : Region s R b H K u (a + t) x) (ha : 0 < a) (ht : 0 < t)
    (htail : R ≤ a * 2 ^ K) (hs : (2 * (K : ℝ) + 1) * t ≤ a) (hi : Increments s K H u v a c t)
    (hT : 0 < (T : ℝ)) (hstep : (T : ℝ) * n * (v - u) = 1) (i : Axis) (hmem : i ∈ axes K)
    (hactive : 0 < over s v c x i) :
    fluid (s.drive u x.density) x (s.free u) i.obs ≤
      (T:ℝ)*n*((target s i v + c)-(target s i u + a)) := by
  obtain ⟨hd,he⟩ := hi i hmem
  have h₁ : target s i u+a-t ≤ i.value x := by
    unfold over at hactive; linarith only [hactive,abs_le.mp hd]
  have h₂ := active_axis h ha ht htail hs i hmem h₁
  have hta : t ≤ a := by linarith only [hs,mul_nonneg (Nat.cast_nonneg (α := ℝ) K) ht.le]
  have h₃ := mul_le_mul_of_nonneg_left he (mul_nonneg hT.le h.tube.pop.le)
  rw [show (T:ℝ)*n*((speed s i u - t + (1+68*H^2)*a)*(v-u)) =
    (speed s i u - t + (1+68*H^2)*a) * (T*n*(v-u)) by ring,hstep,mul_one] at h₃
  linarith only [h₂,h₃,hta,mul_le_mul_of_nonneg_left hta (sq_nonneg H)]

-- Use the stable region, cutoff and tail bounds, penalty and increment hypotheses to obtain the
-- first-order comparison with margin `ε/4` over one grid step.
theorem StableRegion.first_order (h : StableRegion s R b H T m d J) (hs : Good s) (hK : J ≤ K)
    (hε : 0 < ε) (hn : 0 < (n : ℝ)) (hu : u ∈ Set.Ico (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 < a) (hc : 0 < c) (ht : 0 < t) (ht' : t ≤ 1) (hd : a + t ≤ d)
    (hP : 0 < P) (hP' : 1 ≤ P * t ^ 2) (htail : R ≤ a * 2 ^ K) (he : (2 * (K : ℝ) + 1) * t ≤ a)
    (hi : Increments s K H u v a c t) (hstep : (T : ℝ) * n * (v - u) = 1) :
    FirstOrder m H (curvature K P) T (ε/4) (energy s R K P ε u a)
      (energy s R K P ε v c : Census n → ℝ) := by
  intro x hb hq hf _
  obtain ⟨hx,hsml⟩ := energy_small hP hε hu.2.le ht hP' hf
  have htube := tube_of_small hu hn hb hq hx hsml
  obtain ⟨hreg,hcore,hfeas⟩ := h.admissible hK hd htube
  have hbnd (i) (hmem : i ∈ axes K) : over s v c x i ≤ 2 := by
    have h₀ := hsml i hmem
    unfold over at *
    linarith only [h₀,ht',abs_le.mp (hi i hmem).1]
  have hT : 0 < (T:ℝ) := Nat.cast_pos.mpr h.ticks
  refine ⟨hcore,_,_,_,hfeas,tangent_valid hP hε hs hv hc.le hn hx hbnd,?_⟩
  exact energy_drop hT hn hP hx hstep (obstacle_change hreg ha ht htail he hi hT hstep) ε

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal
