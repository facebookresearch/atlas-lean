/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SemigroupPrimes.Strips

/-!
# The triangular mass

Fix a natural threshold `ℓ` and coprime generators `1 < c < d`. For a positive
integer `J`, use `J` strips of width `1 / J` for an upper approximation and `J`
strips of width `1 / (J+1)` for a lower one. The lower approximation fits below
the cutoff for sufficiently large `c` at fixed `J`. After taking the limit as `c`
tends to infinity, both normalized mass bounds tend to one half as `J` grows.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SemigroupPrimes.Generators

open Filter Topology Finset Real

variable (ℓ : ℕ) {J : ℕ}

private theorem inner_subset (J : ℕ) : ∀ᶠ g : Generators in large,
    g.stairs ℓ J (J + 1) 0 ⊆ g.selected ℓ := by
  have hd : 0 < (J : ℝ) + 1 := by positivity
  have h : level ℓ (J + 1) J < ℓ + (1 : ℝ) := by
    unfold level
    exact add_lt_add_right ((div_lt_one hd).mpr (by linarith)) _
  filter_upwards [(tendsto_cutoff_ratio ℓ).eventually_const_lt h] with g hg
  intro n hn
  obtain ⟨i, hi, hi'⟩ := mem_biUnion.mp hn
  obtain ⟨hl, hu, hp, he⟩ := (g.mem_strip ℓ hd).mp hi'
  refine (g.mem_selected ℓ).mpr ⟨hp, (Nat.cast_le (α := ℝ)).mp ?_, ?_⟩
  · exact hu.trans ((mul_le_mul_of_nonneg_right
      (level_mono ℓ hd (show i + 1 ≤ J from mem_range.mp hi)) g.area_pos.le).trans
      ((lt_div_iff₀ g.area_pos).mp hg).le)
  · rw [add_zero] at he
    exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl he) g.area_pos.le).trans hl.le

private theorem outer_subset (hJ : 0 < J) (g : Generators) :
    g.selected ℓ ⊆ g.stairs ℓ J J 1 := by
  have hd : 0 < (J : ℝ) := Nat.cast_pos.mpr hJ
  intro n hn
  have hl := g.selected_lower ℓ hn
  obtain ⟨hp, hn, hy⟩ := (g.mem_selected ℓ).mp hn
  let p (i : ℕ) := i ≤ J ∧ (n : ℝ) ≤ level ℓ J i * g.area
  have ex : ∃ i, p i := by
    refine ⟨J, le_rfl, ?_⟩
    rw [level, div_self hd.ne']
    have h : (n : ℝ) ≤ g.cutoff ℓ := by exact_mod_cast hn
    rw [cutoff_cast] at h
    linarith [Nat.cast_nonneg (α := ℝ) g.c, Nat.cast_nonneg (α := ℝ) g.d]
  let : DecidablePred p := fun i => by unfold p; infer_instance
  obtain ⟨hi, hu⟩ := Nat.find_spec ex
  have hi' : Nat.find ex ≠ 0 := by
    intro h
    rw [h] at hu
    exact hl.not_ge (by simpa [level] using hu)
  let i := Nat.find ex - 1
  have he : i + 1 = Nat.find ex := Nat.sub_add_cancel (by omega)
  refine mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), (g.mem_strip ℓ hd).mpr ⟨?_, ?_, hp, ?_⟩⟩
  · exact lt_of_not_ge fun h => Nat.find_min ex (show i < Nat.find ex by omega) ⟨by omega, h⟩
  · rwa [he]
  · rw [← he, level, Nat.cast_succ] at hu
    exact le_of_add_le_add_left (le_of_mul_le_mul_right (hy.trans hu) g.area_pos)

private theorem limit_inner :
    Tendsto (fun j : ℕ => (j : ℝ) / (j + 1) * ((j : ℝ) / (j + 1) +
      (2 * 0 - 1) / (j + 1 : ℝ)) / 2) atTop (𝓝 (1 / 2 : ℝ)) := by
  have h : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun j => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have h' : Tendsto (fun j : ℕ => (j : ℝ) / (j + 1)) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub (h.const_div_atTop 1)
    rw [sub_zero] at hh
    refine hh.congr fun j => ?_
    field_simp
    ring
  simpa only [add_zero, mul_one] using
    (h'.mul (h'.add (h.const_div_atTop (2 * 0 - 1)))).div_const 2

private theorem limit_outer :
    Tendsto (fun j : ℕ => (j : ℝ) / j * ((j : ℝ) / j +
      (2 * 1 - 1) / (j : ℝ)) / 2) atTop (𝓝 (1 / 2 : ℝ)) := by
  have h : Tendsto (fun j : ℕ => (j : ℝ) / j) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with j hj
    exact (div_self (by positivity : (j : ℝ) ≠ 0)).symm
  simpa only [add_zero, mul_one] using (h.mul (h.add
    (tendsto_natCast_atTop_atTop.const_div_atTop (2 * 1 - 1 : ℝ)))).div_const 2

private theorem mass_mono {s t : Finset ℕ} (h : s ⊆ t) : mass s ≤ mass t :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Real.log_natCast_nonneg _)

/-- For fixed natural `ℓ`, sum `log p` over primes up to `(ℓ + 1)cd - c - d` with more than `ℓ`
representations as `cx + dy` for natural `x,y`. This sum divided by `cd` tends to one half as `c`
tends to infinity over coprime generators `1 < c < d`. -/
theorem triangle_limit :
    Tendsto (fun g : Generators => mass (g.selected ℓ) / g.area) large (𝓝 (1 / 2 : ℝ)) := by
  rw [tendsto_order]
  constructor
  · intro u hu
    obtain ⟨J, hJ, h⟩ := ((eventually_gt_atTop 0).and
      (limit_inner.eventually_const_lt hu)).exists
    have hi := stairs_limit ℓ hJ (show (J : ℝ) ≤ J + 1 by linarith)
      (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by simp)
    filter_upwards [hi.eventually_const_lt h, inner_subset ℓ J] with g hg hg'
    exact hg.trans_le (div_le_div_of_nonneg_right (mass_mono hg') g.area_pos.le)
  · intro u hu
    obtain ⟨J, hJ, h⟩ := ((eventually_gt_atTop 0).and
      (limit_outer.eventually_lt_const hu)).exists
    have hi := stairs_limit ℓ hJ le_rfl (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by simp)
    filter_upwards [hi.eventually_lt_const h] with g hg
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (mass_mono (outer_subset ℓ hJ g))
      g.area_pos.le) hg

end MetaMathlibExt.SemigroupPrimes.Generators
