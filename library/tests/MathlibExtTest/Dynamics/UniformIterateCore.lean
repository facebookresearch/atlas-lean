/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.UniformIterateCore
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

open Function Set Filter Metric MathlibExt.UniformIterateCore
open scoped Topology unitInterval

private def square (x : ℝ) := x ^ 2

private lemma square_iter (n : ℕ) (x : ℝ) : square^[n] x = x ^ (2^n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', ih]; simp [square, pow_succ, pow_mul]

-- Jiří Lebl, Basic Analysis I, v6.3, §6.2, Exercise 6.2.5, p. 243: the continuous iterates of
-- squaring on (0,1) tend pointwise to zero, yet cannot converge uniformly to any function.
example : (∀ n : ℕ, Continuous square^[n]) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, Tendsto (fun n ↦ square^[n] x) atTop (𝓝 0)) ∧
    ¬ ∃ L, TendstoUniformlyOn (fun n : ℕ ↦ square^[n]) L atTop (Ioo 0 1) := by
  refine ⟨fun n ↦ (show Continuous square from continuous_id.pow 2).iterate n, ?_, ?_⟩
  · intro x hx; simp only [square_iter]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hx.1.le hx.2).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
  · rintro ⟨L, h⟩
    have onto : SurjOn square (Ioo 0 1) (Ioo 0 1) := by
      intro y hy; refine ⟨Real.sqrt y, ⟨Real.sqrt_pos.mpr hy.1, ?_⟩, Real.sq_sqrt hy.1.le⟩
      simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hy.1.le hy.2
    have bad := fixed_of_persistent_image (y := 1/2) h (mem_iInter.mpr fun n ↦
      (onto.iterate n) (show (1/2 : ℝ) ∈ Ioo 0 1 by constructor <;> norm_num))
    norm_num [square] at bad

private abbrev Box := I × I
private def proj (p : Box) : Box := (p.1, 0)
private lemma proj_iter (n : ℕ) (p : Box) : proj^[n+1] p = proj p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih]; rfl

-- Collapsing the vertical coordinate is a nonconstant uniform limit. Use only the criterion on
-- the persistent image: its points already have zero vertical coordinate.
private lemma proj_limit : ∃ L, TendstoUniformly (fun n : ℕ ↦ proj^[n]) L atTop := by
  apply (uniform_limit_iff_on_core (f := proj) (continuous_fst.prodMk continuous_const)).mpr
  intro y hy
  obtain ⟨p, rfl⟩ := mem_iInter.mp hy 1
  refine ⟨rfl, Metric.equicontinuousAt_iff.mpr fun ε he ↦ ⟨ε, he, ?_⟩⟩
  intro x hx n; cases n with
  | zero => simpa only [iterate_zero_apply, dist_comm x] using hx
  | succ n =>
    change max (dist x.1 p.1) (dist x.2 (0 : I)) < ε at hx
    change dist (proj^[n+1] (proj p)) (proj^[n+1] x) < ε
    rw [proj_iter n (proj p), proj_iter n x]
    change max (dist p.1 x.1) (dist (0 : I) 0) < ε
    rw [dist_self, max_eq_left dist_nonneg, dist_comm]
    exact (le_max_left ..).trans_lt hx

example : ∃ L : Box → Box, TendstoUniformly (fun n : ℕ ↦ proj^[n]) L atTop ∧
    Continuous L ∧ range L = {p | p.2 = 0} ∧ L ∘ L = L ∧ L ∘ proj = L ∧ proj ∘ L = L := by
  obtain ⟨L, h⟩ := proj_limit
  obtain ⟨hc, hr, hi, hright, hleft⟩ :=
    limit_retracts_onto_core (continuous_fst.prodMk continuous_const) h
  refine ⟨L, h, hc, hr.trans ?_, hi, hright, hleft⟩
  ext p; constructor
  · intro hp; obtain ⟨x, rfl⟩ := mem_iInter.mp hp 1; rfl
  · intro hp; apply mem_iInter.mpr; intro n
    have fp : IsFixedPt proj p := Prod.ext rfl (show 0 = p.2 from hp.symm)
    exact ⟨p, fp.iterate n⟩

-- A map may fix its entire persistent image without attracting nearby points uniformly.
-- On the square, advance horizontally by the height, stopping at the right edge.
private def slide (p : Box) : Box :=
  (⟨min 1 ((p.1 : ℝ) + p.2), le_min zero_le_one (add_nonneg p.1.2.1 p.2.2.1), min_le_left ..⟩, p.2)

private lemma slide_coord (n : ℕ) (p : Box) :
    ((slide^[n] p).1 : ℝ) = min 1 ((p.1 : ℝ) + n * (p.2 : ℝ)) ∧ (slide^[n] p).2 = p.2 := by
  induction n with
  | zero => simp [min_eq_right p.1.2.2]
  | succ n ih =>
    rw [iterate_succ_apply']; change min 1 (((slide^[n] p).1 : ℝ) + (slide^[n] p).2) = _ ∧ _
    rw [ih.1, ih.2]; push_cast
    have h := p.2.2.1
    constructor
    · rw [← min_add_add_right, ← min_assoc, min_eq_left (by linarith : (1 : ℝ) ≤ 1 + p.2)]
      congr 1; ring
    · exact ih.2

private lemma slide_cont : Continuous slide := by
  unfold slide; fun_prop

example : (∀ y ∈ ⋂ n : ℕ, range slide^[n], slide y = y) ∧
    ¬ ∃ L, TendstoUniformly (fun n : ℕ ↦ slide^[n]) L atTop := by
  constructor
  · intro y hy
    by_cases b : (y.2 : ℝ) = 0
    · refine Prod.ext ?_ rfl; apply Subtype.ext; simp [slide, b, min_eq_right y.1.2.2]
    · have pos := lt_of_le_of_ne y.2.2.1 (Ne.symm b)
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (y.2 : ℝ))
      obtain ⟨p, e⟩ := mem_iInter.mp hy n
      have gr := slide_coord n p
      rw [e] at gr
      have big : 1 ≤ (n : ℝ) * (y.2 : ℝ) := ((div_lt_iff₀ pos).mp hn).le
      have yy : (y.1 : ℝ) = 1 := by
        rw [gr.1, ← gr.2, min_eq_left (by linarith [p.1.2.1])]
      refine Prod.ext ?_ rfl; apply Subtype.ext
      change min 1 ((y.1 : ℝ) + y.2) = y.1; rw [yy]; exact min_eq_left (by linarith [y.2.2.1])
  · rintro ⟨L, h⟩
    let o : Box := (0,0)
    have fixo : IsFixedPt slide o := by
      refine Prod.ext ?_ rfl; apply Subtype.ext; norm_num [slide,o]
    have eqc := ((uniform_limit_iff_on_core slide_cont).mp ⟨L,h⟩ o
      (mem_iInter.mpr fun n ↦ ⟨o, fixo.iterate n⟩)).2
    obtain ⟨δ, hd, near⟩ := Metric.equicontinuousAt_iff.mp eqc 1 zero_lt_one
    let t := min (δ/2) 1
    have ht : 0 < t := lt_min (by linarith) zero_lt_one
    let p : Box := (0, ⟨t, ht.le, min_le_right ..⟩)
    have close : dist p o < δ := by
      change max (dist (0 : I) 0) (dist (t : ℝ) 0) < δ
      simp [Real.dist_eq, abs_of_pos ht, hd, t, min_lt_iff, ht.le]
    obtain ⟨n, hn⟩ := exists_nat_gt (1/t)
    have far := near p close n; rw [show slide^[n] o = o from fixo.iterate n, Prod.dist_eq] at far
    have z : ((slide^[n] p).1 : ℝ) = 1 := by
      rw [(slide_coord n p).1]; change min 1 (0 + (n:ℝ)*t) = 1
      rw [zero_add]; exact min_eq_left ((div_lt_iff₀ ht).mp hn).le
    have wrong := (le_max_left ..).trans_lt far
    change dist (0 : ℝ) ((slide^[n] p).1 : ℝ) < 1 at wrong
    norm_num [Real.dist_eq,z] at wrong

-- Swapping the coordinates preserves distances at every iterate, but it moves a persistent
-- point. Equicontinuity alone therefore does not suffice, even on the compact square.
example : (∀ (n : ℕ) (x y : Box),
    dist (Prod.swap^[n] x) (Prod.swap^[n] y) = dist x y) ∧
    ¬ ∃ L : Box → Box, TendstoUniformly (fun n : ℕ ↦ Prod.swap^[n]) L atTop := by
  constructor
  · intro n x y; induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply']
      simpa only [Prod.dist_eq, Prod.fst_swap, Prod.snd_swap, max_comm] using ih
  · rintro ⟨L, h⟩
    have surj : Surjective (Prod.swap : Box → Box) := fun p ↦ ⟨p.swap, Prod.swap_swap p⟩
    have core : ((0, 1) : Box) ∈ ⋂ n : ℕ, range (Prod.swap : Box → Box)^[n] :=
      mem_iInter.mpr fun n ↦ surj.iterate n _
    have wrong := ((uniform_limit_iff_on_core continuous_swap).mp ⟨L,h⟩ _ core).1
    exact zero_ne_one (congrArg (fun p : Box ↦ (p.2 : ℝ)) wrong)
