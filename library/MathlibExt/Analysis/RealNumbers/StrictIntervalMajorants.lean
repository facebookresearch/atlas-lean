/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strictly increasing majorants with prescribed endpoint values

A nondecreasing function can be increased to a strictly increasing one without changing its
initial value. Keeping the final value as well is possible precisely when that maximum is not
already reached earlier. No continuity of the initial function is needed.
-/

public section

open Set

namespace Real

/-- **Attainable right endpoints of strictly increasing majorants.**
Suppose $a<b$ and $f$ is nondecreasing on $[a,b]$. A strictly increasing majorant $g$ there
with $g(a)=f(a)$ and $g(b)=c$ exists exactly when $f(b)\le c$ and $f(x)<c$ throughout
$[a,b)$. In particular, $c=f(b)$ is allowed precisely when the maximum is not reached early.

Source: The strict majorant problem with a small terminal increase on the unit interval is
posed in Jiří Lebl, *Basic Analysis I*, v6.3, §3.6, Exercise 3.6.13, p. 154,
https://www.jirka.org/ra/. The criterion for a prescribed endpoint is derived here. -/
theorem exists_strictMonoOn_majorant_iff_endpoint {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hf : MonotoneOn f (Icc a b)) :
    (∃ g : ℝ → ℝ, StrictMonoOn g (Icc a b) ∧ g a = f a ∧ g b = c ∧
      ∀ x ∈ Icc a b, f x ≤ g x) ↔ f b ≤ c ∧ ∀ x ∈ Ico a b, f x < c := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  constructor
  · rintro ⟨g, hg, _, hc, hm⟩
    refine ⟨hc ▸ hm b hb, ?_⟩
    intro x hx
    rw [← hc]
    exact (hm x ⟨hx.1, hx.2.le⟩).trans_lt (hg ⟨hx.1, hx.2.le⟩ hb hx.2)
  · rintro ⟨hbc, hlt⟩
    let t (x : ℝ) := (x - a) / (b - a)
    let g (x : ℝ) := f x + t x * (c - f x)
    have hd : 0 < b - a := sub_pos.mpr hab
    have ht : StrictMono t := fun x y h ↦ (div_lt_div_iff_of_pos_right hd).mpr (by linarith)
    have ht₀ : t a = 0 := by simp [t]
    have ht₁ : t b = 1 := by simp [t, hd.ne']
    have hfc (x : ℝ) (hx : x ∈ Icc a b) : f x ≤ c := (hf hx hb hx.2).trans hbc
    refine ⟨g, ?_, by simp [g, ht₀], by simp [g, ht₁], ?_⟩
    · intro x hx y hy hxy
      have htxy := ht hxy
      have hty : t y ≤ 1 := ht₁ ▸ ht.monotone hy.2
      have hfx : f x < c := hlt x ⟨hx.1, hxy.trans_le hy.2⟩
      have hinc := mul_pos (sub_pos.mpr htxy) (sub_pos.mpr hfx)
      have hn := mul_nonneg (sub_nonneg.mpr hty) (sub_nonneg.mpr (hf hx hy hxy.le))
      dsimp only [g]
      nlinarith
    · intro x hx
      have htx : 0 ≤ t x := ht₀ ▸ ht.monotone hx.1
      exact le_add_of_nonneg_right (mul_nonneg htx (sub_nonneg.mpr (hfc x hx)))

/-- **A strict majorant inside the open unit interval.**
For a nondecreasing function on $[0,1]$ with values in $(0,1)$ and any $\varepsilon>0$,
there is a strictly increasing function on the same interval with values in $(0,1)$ that
agrees at zero, dominates the given function everywhere on the interval, and raises its value
at one by less than $\varepsilon$.

Source: Posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, §3.6,
Exercise 3.6.13, p. 154, https://www.jirka.org/ra/. -/
theorem exists_strictMonoOn_majorant_unitInterval {f : ℝ → ℝ} (hf : MonotoneOn f (Icc 0 1))
    (hr : MapsTo f (Icc 0 1) (Ioo 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, StrictMonoOn g (Icc 0 1) ∧ MapsTo g (Icc 0 1) (Ioo 0 1) ∧
      g 0 = f 0 ∧ (∀ x ∈ Icc 0 1, f x ≤ g x) ∧ g 1 - f 1 < ε := by
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hlt := (hr h₁).2
  obtain ⟨δ, hδ, hsmall⟩ := exists_between (lt_min hε (sub_pos.mpr hlt))
  obtain ⟨g, hg, h₀, hend, hmaj⟩ :=
    (exists_strictMonoOn_majorant_iff_endpoint (c := f 1 + δ) zero_lt_one hf).2
      ⟨by linarith, fun x hx ↦ (hf ⟨hx.1, hx.2.le⟩ h₁ hx.2.le).trans_lt (by linarith)⟩
  refine ⟨g, hg, ?_, h₀, hmaj, by rw [hend]; linarith [(lt_min_iff.mp hsmall).1]⟩
  intro x hx
  refine ⟨(hr hx).1.trans_le (hmaj x hx), (hg.monotoneOn hx h₁ hx.2).trans_lt ?_⟩
  rw [hend]
  linarith [(lt_min_iff.mp hsmall).2]

end Real
