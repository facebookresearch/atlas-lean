/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Increment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Propagation across a certified interval

The width of the comparison grows exponentially at a rate independent of the number of
observables. We first choose the width, then the finite square needed for the exponential
tail, and finally the penalty enforcing proximity to its boundary.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal

noncomputable section

open Filter Topology Rates Finset Census Occupancy Axis

variable {n K T J I : ℕ} {s : Slab} {R b H m d δ γ ε P t : ℝ}

-- For `d > 0`, choose a cutoff `K ≥ J` with `R ≤ d*2^K`.
private theorem tail_cut {R d : ℝ} (hd : 0 < d) (J : ℕ) :
    ∃ K ≥ J, R ≤ d * (2:ℝ)^K := by
  have hh := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  obtain ⟨K,hK,hR⟩ :=
    ((eventually_ge_atTop J).and (hh.eventually (eventually_ge_atTop (R/d)))).exists
  exact ⟨K,hK,by rw [mul_comm]; exact (div_le_iff₀ hd).mp hR⟩

private theorem endpoint (hn : 0 < (n : ℝ)) (hK : I ≤ K) {a : ℝ} (ha : a + t ≤ γ)
    (ht : 0 < t) (hp : 0 < P) (hp' : 1 ≤ P * t ^ 2) (he : 0 < ε) (x : Census n)
    (h : energy s R K P ε 1 a x < 1) : Close x (point s 1) R I γ := by
  obtain ⟨hx,hi⟩ := energy_small hp he le_rfl ht hp' h
  rw [close_iff hn]
  refine ⟨hx,?_⟩
  intro i hmem
  have hi' : i ∈ axes K := by
    cases i with
    | pair ij =>
      simp only [pair_mem,square,mem_product,mem_Ico] at hmem ⊢
      omega
    | _ => simp [axes]
  have hh := hi _ hi'
  unfold over at hh; linarith

private theorem grid {N : ℕ} (hN : 0 < N) {i : ℕ} (hi : i < N) :
    let u := (i:ℝ)/N
    let v := ((i+1:ℕ):ℝ)/N
    u ∈ Set.Ico (0:ℝ) 1 ∧ v ∈ Set.Icc (0:ℝ) 1 ∧ u < v ∧ v-u = 1/N := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  dsimp only
  refine ⟨⟨by positivity,(div_lt_one hn).mpr (by exact_mod_cast hi)⟩,
    ⟨by positivity,(div_le_one hn).mpr (by exact_mod_cast hi)⟩,?_,?_⟩
  · rw [div_lt_div_iff_of_pos_right hn]; exact_mod_cast Nat.lt_succ_self i
  · rw [div_sub_div_same,Nat.cast_add,Nat.cast_one,add_sub_cancel_left]

private theorem barrier (h : StableRegion s R b H T m d J) (hs : Good s) (hK : J ≤ K)
    (hI : I ≤ K) (hε : 0 < ε) (hδ : 0 < δ) (ht : 0 < t) (ht' : t ≤ 1)
    (hsz : δ * Real.exp (1 + 68 * H ^ 2) + t ≤ min d γ) (hp : 0 < P) (hp' : 1 ≤ P * t ^ 2)
    (htail : R ≤ δ * 2 ^ K) (he : (2 * (K : ℝ) + 1) * t ≤ δ) :
    ∀ᶠ n : ℕ in atTop, FluidBarrier s R K δ I γ ε m H (curvature K P) T (ε/4) n := by
  let L := 1+68*H^2
  have hL : 0 ≤ L := by unfold L; positivity
  obtain ⟨η,hη,hmesh⟩ := mesh hs K L hδ ht
  have hT := h.ticks
  have hn : Tendsto (fun n : ℕ => ((T*n:ℕ):ℝ)) atTop atTop := by
    apply (tendsto_natCast_atTop_atTop (R := ℝ)).comp
    exact tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ hT) tendsto_id
  filter_upwards [hn.eventually (eventually_ge_atTop (1/η)),eventually_gt_atTop (0:ℕ)] with n hηn hn
  let N := T*n
  have hN : 0 < N := Nat.mul_pos hT hn
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hδn : 1/(N:ℝ) ≤ η := by
    rw [div_le_iff₀ hN',mul_comm]
    exact (div_le_iff₀ hη).mp hηn
  let f := fun i : ℕ => energy s R K P ε (i/N) (width L δ (i/N)) (n := n)
  refine ⟨N,f,?_,?_,?_⟩
  · intro i hi
    let u := (i:ℝ)/N
    let v := ((i+1:ℕ):ℝ)/N
    obtain ⟨hu,hv,huv,hstep⟩ := grid hN hi
    have hu' : u ∈ Set.Icc (0:ℝ) 1 := ⟨hu.1,hu.2.le⟩
    obtain ⟨ha,ha'⟩ := width_bounds hL hδ hu'
    have hc := (width_bounds hL hδ hv).1
    have hd : width L δ u + t ≤ d :=
      (add_le_add_left ha' _).trans (hsz.trans (min_le_left _ _))
    have htail' := htail.trans (mul_le_mul_of_nonneg_right ha (by positivity))
    have hh : Increments s K H u v (width L δ u) (width L δ v) t :=
      hmesh _ hu' _ hv huv (hstep.le.trans hδn)
    have hg : (T:ℝ)*n*(v-u) = 1 := by
      rw [show v-u = 1/(N:ℝ) from hstep,← Nat.cast_mul]; exact mul_one_div_cancel hN'.ne'
    exact h.first_order hs hK hε hn' hu hv (hδ.trans_le ha) (hδ.trans_le hc) ht ht' hd hp hp'
      htail' (he.trans ha) hh hg
  · intro x _ _ hx
    simpa only [f,Nat.cast_zero,zero_div,width,mul_zero,Real.exp_zero,mul_one] using
      (energy_start (K := K) hε hx hn' P)
  · intro x _ _
    have he' : width L δ 1 + t ≤ γ := by
      rw [width,mul_one]; exact hsz.trans (min_le_right _ _)
    simp only [f,div_self hN'.ne']
    exact ⟨energy_lower hp.le hε le_rfl _ _ _ _ _,endpoint hn' hI he' ht hp hp' hε x⟩

-- The smooth first-order comparison exists on every verified slab.
theorem Rates.Good.smooth (hs : Good s) : Census.Smooth s := by
  intro R hR I γ ε hγ hε
  obtain ⟨b,H,T,m,d,J,h⟩ := hs.stable_region hR
  have hd := h.radius
  let z := min d γ
  have hz : 0 < z := lt_min hd hγ
  let L := 1+68*H^2
  let δ := (z/2)/Real.exp L
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hK,htail⟩ := tail_cut (R := R) hδ (max I J)
  let t := min 1 (min (z/2) (δ/(2*(K:ℝ)+1)))
  have ht : 0 < t := by unfold t; positivity
  have he : (2*(K:ℝ)+1)*t ≤ δ := by
    rw [mul_comm,← le_div_iff₀ (by positivity)]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hs' : δ*Real.exp L + t ≤ z := by
    have ht' : t ≤ z/2 := (min_le_right _ _).trans (min_le_left _ _)
    rw [show δ*Real.exp L = z/2 from div_mul_cancel₀ _ (Real.exp_pos _).ne']
    linarith
  let P := 1/t^2
  have hp : 0 < P := by unfold P; positivity
  have hp' : 1 ≤ P*t^2 := le_of_eq (div_mul_cancel₀ _ (by positivity : t^2 ≠ 0)).symm
  have hH : 0 < H := by linarith [h.bounds.large]
  have hT : 0 < (T:ℝ) := Nat.cast_pos.mpr h.ticks
  refine ⟨K,δ,m,H,curvature K P,T,ε/4,hδ,h.gap,hH,by unfold curvature; positivity,hT,
    by positivity,?_⟩
  exact barrier h hs ((le_max_right _ _).trans hK) ((le_max_left _ _).trans hK) hε hδ ht
    (min_le_left _ _) hs' hp hp' htail he

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal
