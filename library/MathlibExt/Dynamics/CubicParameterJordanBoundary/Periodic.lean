/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.CubicParameterJordanBoundary.Branches
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic

/-!
# Periodic parameter impressions
-/

@[expose] public section

/-!
## Logarithmic sectors near a periodic angle
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

noncomputable section

variable {lam e w q : ℂ} {p n : ℕ} {δ : ℝ}

def logPoint (e q : ℂ) := e * Complex.exp (-q)

theorem norm_logPoint (he : ‖e‖ = 1) (q : ℂ) : ‖logPoint e q‖ = Real.exp (-q.re) := by
  rw [logPoint, norm_mul, he, one_mul, Complex.norm_exp, Complex.neg_re]

theorem logPoint_eq (he : ‖e‖ = 1) (q : ℂ) :
    logPoint e q = (‖logPoint e q‖ : ℂ) * logPoint e (q.im * Complex.I) := by
  rw [norm_logPoint he, Complex.ofReal_exp, logPoint, logPoint, mul_left_comm, ← Complex.exp_add]
  congr 2; apply Complex.ext <;> simp

theorem logPoint_pow {d : ℕ} (h : e ^ d = e) (q : ℂ) :
    logPoint e ((d : ℂ) * q) = (logPoint e q) ^ d := by
  rw [logPoint, logPoint, mul_pow, h, ← Complex.exp_nat_mul, mul_neg]

theorem pow_period_mul (h : e ^ 2 ^ p = e) (n : ℕ) : e ^ 2 ^ (p * n) = e := by
  have hp : Function.IsPeriodicPt (fun x : ℂ => x ^ 2) p e := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, pow_iterate]; exact h
  have hn := hp.mul_const n
  rwa [Function.IsPeriodicPt, Function.IsFixedPt, pow_iterate] at hn

def orbitAngles (e : ℂ) : Set ℂ := insert 1 (range (fun n : ℕ => e ^ 2 ^ n))

theorem orbitAngles_finite (hp : 0 < p) (h : e ^ 2 ^ p = e) : (orbitAngles e).Finite := by
  refine Set.Finite.insert _ (Set.Finite.subset ((finite_Iio p).image (fun n : ℕ => e ^ 2 ^ n)) ?_)
  rintro _ ⟨n, rfl⟩
  refine ⟨n % p, Nat.mod_lt n hp, ?_⟩
  have he : e ^ 2 ^ (p * (n / p) + n % p) = e ^ 2 ^ (n % p) := by
    rw [pow_add, pow_mul, pow_period_mul h]
  rw [Nat.add_comm, Nat.mod_add_div] at he; exact he.symm

theorem orbitAngles_norm (he : ‖e‖ = 1) : ∀ u ∈ orbitAngles e, ‖u‖ = 1 := by
  rintro _ (rfl | ⟨n, rfl⟩) <;> simp [norm_pow, he]

def sideTarget (e : ℂ) (δ b : ℝ) : Set ℂ := logPoint e ''
  (closedBall (0 : ℂ) 2 ∩ {z : ℂ | δ / 2 ≤ |z.im| ∧ |z.im| ≤ b})

theorem compact_sideTarget (e : ℂ) (δ b : ℝ) : IsCompact (sideTarget e δ b) := by
  have hc := Complex.continuous_im.abs
  exact ((isCompact_closedBall _ _).inter_right ((isClosed_le continuous_const hc).inter
    (isClosed_le hc continuous_const))).image (by unfold logPoint; fun_prop)

theorem small_sideTarget (he : ‖e‖ = 1) (hp : 0 < p) (h : e ^ 2 ^ p = e) :
    ∃ δ > 0, (2 : ℝ) ^ p * δ ≤ 1 ∧ Disjoint (sideTarget e δ (2 ^ p * δ)) (spokes (orbitAngles e)) ∧
      ∀ w ∈ sideTarget e δ (2 ^ p * δ), w ≠ (‖w‖ : ℂ) := by
  have hf := (orbitAngles_finite hp h).sdiff (t := {e})
  have h0 : ∀ᶠ t : ℝ in 𝓝 0, logPoint e (t * Complex.I) ∉ orbitAngles e \ {e} :=
    (hf.isClosed.isOpen_compl.preimage
      (by unfold logPoint; fun_prop : Continuous fun t : ℝ => logPoint e (t * Complex.I))).mem_nhds
      (by simp [logPoint])
  obtain ⟨d, hd, hB⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h0
  let δ := min d 1 / 2 ^ p
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : (2 : ℝ) ^ p * δ = min d 1 := mul_div_cancel₀ _ (by positivity)
  have hle : (2 : ℝ) ^ p * δ ≤ 1 := hδ'.trans_le (min_le_right _ _)
  have hn := norm_ne_zero_iff.1 (he.trans_ne one_ne_zero)
  have h1 : ∀ z ∈ sideTarget e δ (2 ^ p * δ), ∀ v ∈ orbitAngles e, z ≠ (‖z‖ : ℂ) * v := by
    rintro _ ⟨q, ⟨-, hi, hi'⟩, rfl⟩ v hv heq
    have hn' : (‖logPoint e q‖ : ℂ) ≠ 0 := by
      rw [norm_logPoint he]; exact_mod_cast (Real.exp_pos _).ne'
    have hv' := mul_left_cancel₀ hn' ((logPoint_eq he q).symm.trans heq)
    have hBd := hB (show q.im ∈ closedBall (0 : ℝ) d by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs];
      exact hi'.trans (hδ'.trans_le (min_le_left _ _)))
    have hev : logPoint e (q.im * Complex.I) = e := by
      by_contra hne; exact hBd ⟨hv'.symm ▸ hv, hne⟩
    have he1 : Complex.exp (-(q.im * Complex.I)) = Complex.exp 0 :=
      mul_left_cancel₀ hn (by rw [Complex.exp_zero, mul_one]; exact hev)
    have hlt := hi'.trans hle
    have hzero := Complex.exp_inj_of_neg_pi_lt_of_le_pi
      (x := -(q.im * Complex.I)) (y := 0)
      (by simp only [Complex.neg_im, Complex.mul_I_im, Complex.ofReal_re];
          linarith [Real.pi_gt_three, le_abs_self q.im])
      (by simp only [Complex.neg_im, Complex.mul_I_im, Complex.ofReal_re];
          linarith [Real.pi_gt_three, neg_le_abs q.im])
      (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]) he1
    have := congrArg Complex.im hzero
    have heq : q.im = 0 := by simpa using this
    rw [heq, abs_zero] at hi; linarith
  refine ⟨δ, hδ, hle, disjoint_left.2 ?_, fun z hz heq => h1 z hz 1 (Or.inl rfl)
    (by rw [mul_one]; exact heq)⟩
  rintro z hz ⟨⟨t,v⟩, ⟨ht,hv⟩, heq⟩
  change (t : ℂ) * v = z at heq
  apply h1 z hz v hv
  rw [← heq, norm_mul, orbitAngles_norm he _ hv, mul_one, Complex.norm_of_nonneg ht.1]

def zoom (e : ℂ) (N : ℕ) (q : ℂ) := logPoint e (q / 2 ^ N)

theorem zoom_norm (he : ‖e‖ = 1) (N : ℕ) (q : ℂ) :
    ‖zoom e N q‖ = Real.exp (-(q.re / 2 ^ N)) := by
  rw [zoom, norm_logPoint he, show (2 : ℂ) ^ N = (((2 : ℝ) ^ N : ℝ) : ℂ) by push_cast; rfl,
    Complex.div_ofReal_re]

theorem zoom_step (h : e ^ 2 ^ p = e) (N : ℕ) (q : ℂ) :
    zoom e N ((2 : ℂ) ^ p * q) = (zoom e N q) ^ 2 ^ p := by
  rw [zoom, zoom, ← logPoint_pow h]; push_cast; rw [mul_div_assoc]

theorem zoom_mem (he : ‖e‖ = 1) {N : ℕ} (h : Real.exp (-(q.re / 2 ^ N)) < rad lam) :
    zoom e N q ∈ ball (0 : ℂ) (rad lam) := by rw [mem_ball_zero_iff, zoom_norm he]; exact h

theorem zoom_mono (he : ‖e‖ = 1) {N : ℕ} {v : ℂ} (h : zoom e N q ∈ ball (0 : ℂ) (rad lam))
    (hq : q.re ≤ v.re) : zoom e N v ∈ ball (0 : ℂ) (rad lam) := by
  rw [mem_ball_zero_iff, zoom_norm he] at h ⊢
  exact lt_of_le_of_lt (Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right hq
    (by positivity)))) h

theorem zoom_pos (hl : lam ≠ 0) (he : ‖e‖ = 1) {N : ℕ}
    (h : zoom e N q ∈ ball (0 : ℂ) (rad lam)) : 0 < q.re := by
  rw [mem_ball_zero_iff, zoom_norm he] at h
  have h1 := Real.exp_lt_one_iff.1 (h.trans_le (rad_le_one hl))
  exact (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 2 ^ N)).1 (neg_neg_iff_pos.1 h1)

theorem differentiable_zoom (e : ℂ) (N : ℕ) : Differentiable ℂ (zoom e N) := by
  unfold zoom logPoint; fun_prop

end

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## Convergence on rescaled logarithmic sectors
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

noncomputable section

variable {lam P e : ℂ} {p : ℕ} {δ r : ℝ}

def view (e : ℂ) (N : ℕ) (μ : ℂ) (q : ℂ) := psi μ (zoom e N q)

structure ViewSequence (e lam P : ℂ) (p : ℕ) (δ : ℝ) (μ : ℕ → ℂ) (N : ℕ → ℕ) : Prop where
  pos : ∀ i, 0 < (μ i).re
  bound : ∀ i, ‖μ i‖ < 4
  depth : Tendsto N atTop atTop
  periodic : ∀ i, e ^ 2 ^ N i = e
  tends : Tendsto μ atTop (𝓝 lam)
  anchor : Tendsto (fun i => view e (N i) (μ i) 1) atTop (𝓝 P)
  radius : ∀ i, Real.exp (-(δ / 4 / 2 ^ N i)) < rad (μ i)
  repelling : 1 < ‖deriv ((cub lam)^[p]) P‖
  fixed : (cub lam)^[p] P = P
  unit : ‖e‖ = 1
  small : 0 < δ ∧ δ ≤ 1

namespace ViewSequence

variable {μ q : ℕ → ℂ} {N : ℕ → ℕ}

theorem norm_psi_lt (h : ViewSequence e lam P p δ μ N) (i : ℕ) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) (rad (μ i))) : ‖psi (μ i) w‖ < 6 := by
  have hn := ne_zero_of_re_pos (h.pos i)
  have hm := (isInvCoord_psi hn).mem_basin (rad_le_one hn) (rad_pos hn) hw
  exact (mem_ball_zero_iff.1 (basin_subset_ball _ hm)).trans (by linarith [h.bound i])

theorem central_mem (h : ViewSequence e lam P p δ μ N) (i : ℕ) {w : ℂ} (hw : δ / 4 ≤ w.re) :
    zoom e (N i) w ∈ ball (0 : ℂ) (rad (μ i)) := by
  refine zoom_mem h.unit (lt_of_le_of_lt ?_ (h.radius i))
  exact Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right hw (by positivity)))

theorem central (h : ViewSequence e lam P p δ μ N) (hq : ∀ i, δ / 2 ≤ (q i).re)
    (hqb : ∀ i, ‖q i‖ ≤ 2) : Tendsto (fun i => view e (N i) (μ i) (q i)) atTop (𝓝 P) := by
  let T := {w : ℂ | δ / 2 ≤ w.re} ∩ closedBall (0 : ℂ) 2
  let D := {w : ℂ | δ / 4 ≤ w.re}
  let H := fun i => view e (N i) (μ i)
  obtain ⟨hδ, hδ'⟩ := h.small
  have htc : IsPreconnected T :=
    ((convex_halfSpace_re_ge _).inter (convex_closedBall _ _)).isPreconnected
  have htb : T ⊆ closedBall (0 : ℂ) 10 := inter_subset_right.trans
    (closedBall_subset_closedBall (by norm_num))
  have htd : ∀ w ∈ T, ball w (δ / 4) ⊆ D := by
    intro w hw z hz
    have hr := Complex.re_le_norm (w - z)
    rw [Complex.sub_re, ← dist_eq_norm, dist_comm] at hr
    have hw' : δ / 2 ≤ w.re := hw.1
    change δ / 4 ≤ z.re; linarith [mem_ball.1 hz]
  have hc : ∀ i, DifferentiableOn ℂ (H i) D := fun i =>
    (isInvCoord_psi (ne_zero_of_re_pos (h.pos i))).diff.comp
      (differentiable_zoom e (N i)).differentiableOn (fun _ hz => h.central_mem i hz)
  have hb : ∀ i, ∀ w ∈ D, ‖H i w‖ ≤ 6 := fun i _ hw => (h.norm_psi_lt i (h.central_mem i hw)).le
  have hav : ∀ W ∈ 𝓝 P, ∃ O : Set ℂ, IsOpen O ∧ (W ∩ O).Nonempty ∧
      ∀ᶠ i in atTop, ∀ w ∈ D, H i w ∉ O := by
    intro W hW
    obtain ⟨O, ho, hw, m, hm⟩ := escape_near_repelling h.fixed h.repelling hW
    refine ⟨O, ho, hw, ?_⟩
    filter_upwards [h.tends.eventually hm] with i hi w hw hin
    have hn := ne_zero_of_re_pos (h.pos i)
    have h1 := (isInvCoord_psi hn).mem_basin (rad_le_one hn) (rad_pos hn) (h.central_mem i hw)
    have h2 := mem_ball_zero_iff.1 (basin_subset_ball _ ((iterate_mem_basin_iff m).2 h1))
    exact (hi _ hin).not_ge (h2.le.trans (by linarith [h.bound i]))
  refine collapse_on_moving_domains (T := fun _ => T) (V := fun _ => D) (a := fun _ => 1)
    (b := q) (H := H) (show 0 < δ / 4 by positivity) (by norm_num : (0 : ℝ) ≤ 6)
    (fun _ => htc) (fun _ => htb) (fun _ => htd) ?_
    (fun i => ⟨hq i, mem_closedBall_zero_iff.2 (hqb i)⟩) hc hb hav h.anchor
  intro i
  exact ⟨by rw [mem_ofPred_eq, Complex.one_re]; linarith, by simp⟩

theorem side (h : ViewSequence e lam P p δ μ N) (hr : 0 < r)
    (hq : ∀ i, zoom e (N i) (q i) ∈ ball (0 : ℂ) (rad (μ i)))
    (hqb : ∀ i, ‖q i‖ ≤ 1) (hqi : ∀ i, δ / 2 ≤ |(q i).im| ∧ |(q i).im| ≤ 2 ^ p * δ)
    {D : ℕ → Set ℂ} (ho : ∀ i, IsOpen (D i)) (hi : ∀ i, NoIslands (D i)) (hz : ∀ i, 0 ∉ D i)
    (hbound : ∀ i, ∀ z ∈ D i, ‖z‖ ≤ 2000000)
    (hcrit : ∀ i, ∀ j < N i, critIter (j + 1) (μ i) ∉ D i)
    (hclear : ∀ i, ∀ w ∈ ball (0 : ℂ) (rad (μ i)), w ∈ sideTarget e δ (2 ^ p * δ) →
      ball (psi (μ i) w) r ⊆ D i) :
    Tendsto (fun i => view e (N i) (μ i) (q i)) atTop (𝓝 P) := by
  let path := fun (i : ℕ) (t : ℝ) => q i + (t : ℂ)
  let A := fun i => (fun t => view e (N i) (μ i) (path i t)) '' Icc (0 : ℝ) 1
  have hp : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      zoom e (N i) (path i t) ∈ ball (0 : ℂ) (rad (μ i)) := by
    intro i t ht
    apply zoom_mono h.unit (hq i)
    simpa [path] using ht.1
  have hpb : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ‖path i t‖ ≤ 2 := by
    intro i t ht
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_of_nonneg ht.1]; linarith [hqb i, ht.2]
  have hc : ∀ i, IsPreconnected (A i) := by
    intro i
    have hn := ne_zero_of_re_pos (h.pos i)
    exact isPreconnected_Icc.image _ ((isInvCoord_psi hn).diff.continuousOn.comp
      (((differentiable_zoom _ _).continuous.comp
        (show Continuous (path i) by unfold path; fun_prop)).continuousOn)
      (hp i))
  have hlim := h.central (q := fun i => path i 1) (fun i => by
    have h1 := zoom_pos (ne_zero_of_re_pos (h.pos i)) h.unit (hq i)
    simp only [path, Complex.add_re, Complex.ofReal_re]; linarith [h.small.2])
    (fun i => hpb i 1 (right_mem_Icc.2 zero_le_one))
  refine shrink_preimage (A := A) (D := D) (a := fun i => view e (N i) (μ i) (path i 1))
    (b := fun i => view e (N i) (μ i) (q i)) h.fixed h.repelling h.tends
    (fun i => ne_zero_of_re_pos (h.pos i)) h.bound h.depth hr ho hi hz hbound hcrit hc
    (fun i => ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩)
    (fun i => ⟨0, left_mem_Icc.2 zero_le_one, by simp [path]⟩) ?_ hlim
  rintro i _ ⟨t, ht, rfl⟩
  have hn := ne_zero_of_re_pos (h.pos i)
  have hpow : zoom e (N i) (path i t) ^ 2 ^ N i = logPoint e (path i t) := by
    rw [zoom, ← logPoint_pow (h.periodic i)]
    push_cast; rw [mul_div_cancel₀ _ (pow_ne_zero _ (two_ne_zero : (2 : ℂ) ≠ 0))]
  have hmem := pow_pow_mem_ball two_ne_zero (rad_le_one hn) (hp i t ht) (N i)
  rw [hpow] at hmem
  change ‖(cub (μ i))^[N i] (psi (μ i) (zoom e (N i) (path i t)))‖ ≤ 10 ∧ _
  simp only [view, (isInvCoord_psi hn).iterate (rad_le_one hn) (hp i t ht), hpow]
  refine ⟨(h.norm_psi_lt i hmem).le.trans (by norm_num), hclear _ _ hmem ?_⟩
  exact ⟨path i t, ⟨mem_closedBall_zero_iff.2 (hpb i t ht), by simpa [path] using hqi i⟩, rfl⟩

end ViewSequence

end

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## The rescaled annulus and the cap it encloses
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

variable {lam P e : ℂ} {p N : ℕ} {δ r R : ℝ}

namespace ViewSequence

variable {μ q : ℕ → ℂ} {n : ℕ → ℕ}

theorem subsequence (h : ViewSequence e lam P p δ μ n) {f : ℕ → ℕ} (hf : StrictMono f) :
    ViewSequence e lam P p δ (μ ∘ f) (n ∘ f) :=
  ⟨fun _ => h.pos _, fun _ => h.bound _, h.depth.comp hf.tendsto_atTop, fun _ => h.periodic _,
    h.tends.comp hf.tendsto_atTop, h.anchor.comp hf.tendsto_atTop, fun _ => h.radius _,
    h.repelling, h.fixed, h.unit, h.small⟩

theorem annulus (h : ViewSequence e lam P p δ μ n) (hr : 0 < r) (hR : 0 < R)
    (hδ : (2 : ℝ) ^ p * δ ≤ 1)
    {D : ℕ → Set ℂ} (ho : ∀ i, IsOpen (D i)) (hi : ∀ i, NoIslands (D i)) (hz : ∀ i, 0 ∉ D i)
    (hbound : ∀ i, ∀ z ∈ D i, ‖z‖ ≤ 2000000)
    (hcrit : ∀ i, ∀ j < n i, critIter (j + 1) (μ i) ∉ D i)
    (hclear : ∀ i, ∀ w ∈ ball (0 : ℂ) (rad (μ i)), w ∈ sideTarget e δ (2 ^ p * δ) →
      ball (psi (μ i) w) r ⊆ D i) :
    ∃ i, ∀ z : ℂ, zoom e (n i) z ∈ ball (0 : ℂ) (rad (μ i)) → δ ≤ ‖z‖ →
      ‖z‖ ≤ 2 ^ p * δ → dist (view e (n i) (μ i) z) P < R := by
  by_contra! hno
  choose u hu hub hub' hbad using hno
  have hu' : ∀ i, ‖u i‖ ≤ 1 := fun i => (hub' i).trans hδ
  have hs : ∃ᶠ i in atTop, δ / 2 ≤ (u i).re ∨ δ / 2 ≤ |(u i).im| := by
    refine (Eventually.of_forall fun i => ?_).frequently
    have h1 := Complex.norm_le_abs_re_add_abs_im (u i)
    rw [abs_of_pos (zoom_pos (ne_zero_of_re_pos (h.pos i)) h.unit (hu i))] at h1
    by_contra! h2
    linarith [hub i, h2.1, h2.2]
  rcases frequently_or_distrib.1 hs with hc | hs
  · obtain ⟨f, hf, hfc⟩ := extraction_of_frequently_atTop hc
    have ht := (h.subsequence hf).central (q := u ∘ f) hfc (fun i =>
      (hu' (f i)).trans (by norm_num))
    obtain ⟨i, hi⟩ := (ht.eventually (ball_mem_nhds P hR)).exists
    exact (hbad (f i)).not_gt hi
  · obtain ⟨f, hf, hfs⟩ := extraction_of_frequently_atTop hs
    have ht := (h.subsequence hf).side (q := u ∘ f) (D := D ∘ f) hr (fun i => hu (f i))
      (fun i => hu' (f i)) (fun i => ⟨hfs i, (Complex.abs_im_le_norm _).trans (hub' _)⟩)
      (fun i => ho (f i)) (fun i => hi (f i)) (fun i => hz (f i)) (fun i => hbound (f i))
      (fun i => hcrit (f i)) (fun i => hclear (f i))
    obtain ⟨i, hi⟩ := (ht.eventually (ball_mem_nhds P hR)).exists
    exact (hbad (f i)).not_gt hi

end ViewSequence

private theorem scale_out {q : ℂ} (hl : lam ≠ 0) (he : ‖e‖ = 1)
    (hper : e ^ 2 ^ p = e) (hδ : 0 < δ)
    (hs : ∀ z ∈ sphere P R, R < dist ((cub lam)^[p] z) P)
    (hgood : ∀ w : ℂ, zoom e N w ∈ ball (0 : ℂ) (rad lam) → δ ≤ ‖w‖ →
      ‖w‖ ≤ 2 ^ p * δ → dist (view e N lam w) P < R)
    (hq : zoom e N q ∈ ball (0 : ℂ) (rad lam)) (hsmall : ‖q‖ < δ)
    (hbad : R ≤ dist (view e N lam q) P) :
    ∃ w : ℂ, zoom e N w ∈ ball (0 : ℂ) (rad lam) ∧ (2 : ℝ) ^ p * ‖q‖ ≤ ‖w‖ ∧
      ‖w‖ < δ ∧ R ≤ dist (view e N lam w) P := by
  have hpos := zoom_pos hl he hq
  have hn := hpos.trans_le (Complex.re_le_norm q)
  let a := δ / ‖q‖
  have ha : 1 ≤ a := (one_le_div hn).2 hsmall.le
  let ray := fun t : ℝ => (t : ℂ) * q
  have hm : ∀ t ∈ Icc 1 a, zoom e N (ray t) ∈ ball (0 : ℂ) (rad lam) := by
    intro t ht
    apply zoom_mono he hq
    rw [show ray t = _ from rfl, Complex.re_ofReal_mul]
    exact le_mul_of_one_le_left hpos.le ht.1
  have hnorm : ∀ t ∈ Icc 1 a, ‖q‖ ≤ ‖ray t‖ ∧ ‖ray t‖ ≤ δ := by
    intro t ht
    unfold ray
    rw [norm_mul, Complex.norm_of_nonneg (zero_le_one.trans ht.1)]
    exact ⟨le_mul_of_one_le_left hn.le ht.1, (le_div_iff₀ hn).1 ht.2⟩
  have heq : ‖ray a‖ = δ := by
    unfold ray;
    rw [norm_mul, Complex.norm_of_nonneg (zero_le_one.trans ha), div_mul_cancel₀ _ hn.ne']
  have h1 : dist (view e N lam (ray a)) P < R := hgood _ (hm _ (right_mem_Icc.2 ha)) heq.ge
    (heq.le.trans (le_mul_of_one_le_left hδ.le (one_le_pow₀ (by norm_num))))
  have h2 : R ≤ dist (view e N lam (ray 1)) P := by simpa [ray] using hbad
  have hc : ContinuousOn (fun t => dist (view e N lam (ray t)) P) (Icc 1 a) := by
    have h3 := (differentiable_zoom e N).continuous.comp
      (show Continuous ray by unfold ray; fun_prop)
    simp only [dist_eq_norm]
    exact (((isInvCoord_psi hl).diff.continuousOn.comp h3.continuousOn hm).sub
      continuousOn_const).norm
  obtain ⟨t, ht, ht'⟩ := isPreconnected_Icc.intermediate_value (right_mem_Icc.2 ha)
    (left_mem_Icc.2 ha) hc (show R ∈ Icc _ _ from ⟨h1.le, h2⟩)
  let w := (2 : ℂ) ^ p * ray t
  have hw : ‖w‖ = (2 : ℝ) ^ p * ‖ray t‖ := by simp [w, norm_pow]
  have hmw : zoom e N w ∈ ball (0 : ℂ) (rad lam) := by
    unfold w; rw [zoom_step hper]; exact pow_pow_mem_ball two_ne_zero (rad_le_one hl) (hm t ht) p
  have hw' : R < dist (view e N lam w) P := by
    have h := hs (view e N lam (ray t)) ht'
    unfold view w
    rw [zoom_step hper, ← (isInvCoord_psi hl).iterate (rad_le_one hl) (hm t ht) p]
    exact h
  refine ⟨w, hmw, by rw [hw]; gcongr; exact (hnorm t ht).1, ?_, hw'.le⟩
  have hu : ‖w‖ ≤ 2 ^ p * δ := by rw [hw]; gcongr; exact (hnorm t ht).2
  exact lt_of_not_ge fun h => hw'.not_ge (hgood _ hmw h hu).le

theorem cap_good (hl : lam ≠ 0) (he : ‖e‖ = 1) (hp : 0 < p) (hper : e ^ 2 ^ p = e) (hδ : 0 < δ)
    (hs : ∀ z ∈ sphere P R, R < dist ((cub lam)^[p] z) P)
    (hgood : ∀ w : ℂ, zoom e N w ∈ ball (0 : ℂ) (rad lam) → δ ≤ ‖w‖ →
      ‖w‖ ≤ 2 ^ p * δ → dist (view e N lam w) P < R)
    {q : ℂ} (hq : zoom e N q ∈ ball (0 : ℂ) (rad lam)) (hsmall : ‖q‖ < δ) :
    dist (view e N lam q) P < R := by
  by_contra! hbad
  have hn := (zoom_pos hl he hq).trans_le (Complex.re_le_norm q)
  have hex : ∀ k : ℕ, ∃ w : ℂ, zoom e N w ∈ ball (0 : ℂ) (rad lam) ∧
      ((2 : ℝ) ^ p) ^ k * ‖q‖ ≤ ‖w‖ ∧ ‖w‖ < δ ∧ R ≤ dist (view e N lam w) P := by
    intro k
    induction k with
    | zero => exact ⟨q, hq, by simp, hsmall, hbad⟩
    | succ k ih =>
      obtain ⟨w, hw, hw', hwδ, hwR⟩ := ih
      obtain ⟨v, hv, hv', hvδ, hvR⟩ := scale_out hl he hper hδ hs hgood hw hwδ hwR
      exact ⟨v, hv, by rw [pow_succ', mul_assoc]; exact
        (mul_le_mul_of_nonneg_left hw' (by positivity)).trans hv', hvδ, hvR⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (δ / ‖q‖) (one_lt_pow₀ one_lt_two hp.ne')
  obtain ⟨w, _, h1, h2, _⟩ := hex k
  exact h2.not_ge (((div_lt_iff₀ hn).1 hk).le.trans h1)

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## A repelling periodic landing separates the critical mark from a small cap
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

variable {lam P e ζ ξ : ℂ} {p N : ℕ} {δ r R : ℝ}

theorem expansion_sphere (hp : 0 < p) (hf : (cub lam)^[p] P = P)
    (hr : 1 < ‖deriv ((cub lam)^[p]) P‖) :
    ∃ R > 0, ∀ᶠ μ in 𝓝 lam, R < dist (crit μ) P ∧
      ∀ z ∈ sphere P R, R < dist ((cub μ)^[p] z) P := by
  have hne : crit lam ≠ P := by
    rintro rfl
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have he : (cub lam)^[n + 1] = (cub lam)^[n] ∘ cub lam := rfl
    rw [he, deriv_comp _ (((differentiable_cub lam).iterate n) _) (differentiable_cub lam _),
      deriv_cub, show 3 * crit lam + 2 * lam = 0 by unfold crit; ring, mul_zero, mul_zero,
      norm_zero] at hr
    exact not_lt_of_ge zero_le_one hr
  have ht := (((differentiable_cub lam).iterate p) P).hasDerivAt.tendsto_slope.norm
  obtain ⟨d, hd, hB⟩ := Metric.mem_nhdsWithin_iff.1 (ht.eventually (lt_mem_nhds hr))
  obtain ⟨R, hR, hmin⟩ := exists_between (lt_min hd (dist_pos.2 hne))
  have h1 : ∀ z ∈ sphere P R, R < dist ((cub lam)^[p] z) P := by
    intro z hz
    have he := mem_sphere.1 hz
    have hzn : z ≠ P := dist_pos.1 (he.symm ▸ hR)
    have hs : 1 < ‖slope ((cub lam)^[p]) P z‖ := hB ⟨mem_ball.2 (he.trans_lt
      (hmin.trans_le (min_le_left _ _))), hzn⟩
    rw [slope_def_field, hf, norm_div, ← dist_eq_norm, ← dist_eq_norm, he, one_lt_div hR] at hs
    exact hs
  have hopen : IsOpen {q : ℂ × ℂ | R < dist ((cub q.1)^[p] q.2) P} :=
    isOpen_lt continuous_const ((differentiable_uncurry_iterate p).continuous.dist continuous_const)
  obtain ⟨U, V, hU, -, hlu, hs, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := lam)) (isCompact_sphere P R) hopen (by
      rintro ⟨μ,z⟩ ⟨hμ, hz⟩; change μ = lam at hμ; subst μ; exact h1 z hz)
  refine ⟨R, hR, ?_⟩
  filter_upwards [hU.mem_nhds (hlu (mem_singleton _)),
    (isOpen_lt continuous_const (continuous_crit.dist (continuous_const (y := P)))).mem_nhds
      (hmin.trans_le (min_le_right _ _))] with μ hμ hμ'
  exact ⟨hμ', fun z hz => huv (show (μ,z) ∈ U ×ˢ V from ⟨hμ, hs hz⟩)⟩

noncomputable def logMark (e : ℂ) (N : ℕ) (ξ : ℂ) :=
  (2 : ℂ) ^ N * -Complex.log (ξ / e)

theorem eventually_logMark (he : ‖e‖ = 1) (N : ℕ) (hδ : 0 < δ) :
    ∀ᶠ ξ in 𝓝 e, ‖logMark e N ξ‖ < δ ∧ ξ / e ∈ Complex.slitPlane ∧ ξ ≠ 0 := by
  have hn := norm_ne_zero_iff.1 (he.trans_ne one_ne_zero)
  have hd : ContinuousAt (fun w => w / e) e := continuousAt_id.div_const _
  have hm : e / e ∈ Complex.slitPlane := (div_self hn).symm ▸ Complex.one_mem_slitPlane
  have hc : ContinuousAt (logMark e N) e := continuousAt_const.mul (hd.clog hm).neg
  have h0 : ‖logMark e N e‖ < δ := by simp [logMark, div_self hn, hδ]
  exact (hc.norm.tendsto.eventually (gt_mem_nhds h0)).and
    ((hd.tendsto.eventually (Complex.isOpen_slitPlane.mem_nhds hm)).and
      (isOpen_ne.mem_nhds hn))

theorem no_critical_cap (hl : lam ≠ 0) (he : ‖e‖ = 1) (hp : 0 < p) (hper : e ^ 2 ^ p = e)
    (hδ : 0 < δ) (hsep : R < dist (crit lam) P)
    (hs : ∀ z ∈ sphere P R, R < dist ((cub lam)^[p] z) P)
    (hmark : ‖logMark e N ξ‖ < δ) (hsl : ξ / e ∈ Complex.slitPlane) (hξ : ξ ≠ 0)
    (hξr : ‖ξ‖ = rad lam) (hc : IsCritPt lam ξ)
    (hgood : ∀ w : ℂ, zoom e N w ∈ ball (0 : ℂ) (rad lam) → δ ≤ ‖w‖ →
      ‖w‖ ≤ 2 ^ p * δ → dist (view e N lam w) P < R) : False := by
  have hn := norm_ne_zero_iff.1 (he.trans_ne one_ne_zero)
  have hd : ContinuousAt (fun w => w / e) ξ := continuousAt_id.div_const _
  have ht : ContinuousAt (logMark e N) ξ := continuousAt_const.mul (hd.clog hsl).neg
  have hcl : ξ ∈ closure (ball (0 : ℂ) (rad lam)) := by
    rw [closure_ball _ (rad_pos hl).ne', mem_closedBall_zero_iff]; exact hξr.le
  have := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hbad : ∀ᶠ u in 𝓝[ball (0 : ℂ) (rad lam)] ξ, R < dist (psi lam u) P :=
    (show Tendsto (psi lam) (𝓝[ball (0 : ℂ) (rad lam)] ξ) (𝓝 (crit lam)) from hc).eventually
      ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hsep)
  obtain ⟨u, hu, hub, hum, hun⟩ := (hbad.and (Eventually.and self_mem_nhdsWithin
    (Eventually.and (nhdsWithin_le_nhds (ht.norm.tendsto.eventually (gt_mem_nhds hmark)))
      (nhdsWithin_le_nhds (isOpen_ne.mem_nhds hξ))))).exists
  have heq : zoom e N (logMark e N u) = u := by
    rw [zoom, logMark, mul_div_cancel_left₀ _ (pow_ne_zero _ two_ne_zero), logPoint, neg_neg,
      Complex.exp_log (div_ne_zero hun hn), mul_div_cancel₀ _ hn]
  have h1 := cap_good hl he hp hper hδ hs hgood (q := logMark e N u) (by rwa [heq]) hum
  rw [view, heq] at h1; exact h1.not_ge hu.le

theorem view_anchor {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hr : Tendsto (radial (psi lam) e) (𝓝[<] (1 : ℝ)) (𝓝 P)) :
    Tendsto (fun i => view e (n i) lam 1) atTop (𝓝 P) := by
  have hp := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).comp hn
  have h1 : Tendsto (fun i => Real.exp (-(1 / 2 ^ n i))) atTop (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun i =>
      Real.exp_lt_one_iff.2 (by exact neg_neg_of_pos (by positivity))⟩
    simpa only [Function.comp_apply, neg_zero, Real.exp_zero] using (hp.const_div_atTop 1).neg.rexp
  refine (hr.comp h1).congr fun i => ?_
  simp only [Function.comp_apply, radial, view, zoom, logPoint, Complex.ofReal_exp,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_one, mul_comm]

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## Parameter impressions at periodic angles

A parameter in an impression at a periodic angle in the right half-plane has a parabolic
cycle. In particular, each such impression is finite.
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

variable {U : Set ℂ} {Ψ Θ : ℂ → ℂ} {ζ lam e P : ℂ} {δ r R ε : ℝ} {p : ℕ}

private theorem choose_parameter (hζ : ζ ∈ sphere (0 : ℂ) 1) (hx : lam ∈ clusterAt Ψ ζ)
    (hl : 0 < lam.re) (hr : rad lam = 1) (hδ : 0 < δ) (hr' : 0 < r) (hε : 0 < ε)
    (hS : ∀ᶠ μ in 𝓝 lam, R < dist (crit μ) P ∧ ∀ z ∈ sphere P R, R < dist ((cub μ)^[p] z) P)
    (N : ℕ) :
    ∃ w ∈ ball (0 : ℂ) 1, w ≠ 0 ∧ ‖logMark (ζ ^ 2) N (w ^ 2)‖ < δ ∧
      w ^ 2 / ζ ^ 2 ∈ Complex.slitPlane ∧
      (∀ j < N, dist ((w ^ 2) ^ 2 ^ (j + 1)) ((ζ ^ 2) ^ 2 ^ (j + 1)) < r) ∧
      Ψ w ∈ ball lam r ∧ Ψ w ∈ ball lam ε ∧ 0 < (Ψ w).re ∧
      dist (view (ζ ^ 2) N lam 1) (view (ζ ^ 2) N (Ψ w) 1) < ε ∧
      Real.exp (-(δ / 4 / 2 ^ N)) < rad (Ψ w) ∧ R < dist (crit (Ψ w)) P ∧
      ∀ z ∈ sphere P R, R < dist ((cub (Ψ w))^[p] z) P := by
  have hn := ne_zero_of_re_pos hl
  have hz := mem_sphere_zero_iff_norm.1 hζ
  have he : ‖ζ ^ 2‖ = 1 := by rw [norm_pow, hz, one_pow]
  have ht : ∀ᶠ w in 𝓝 ζ, ∀ j < N, dist ((w ^ 2) ^ 2 ^ (j + 1)) ((ζ ^ 2) ^ 2 ^ (j + 1)) < r := by
    refine (eventually_all_finite (finite_Iio N)).2 fun j _ => ?_
    exact ((show Continuous fun w : ℂ => (w ^ 2) ^ 2 ^ (j + 1) by fun_prop).tendsto ζ).eventually
      (ball_mem_nhds _ hr')
  have hS' := ((continuous_pow 2).tendsto ζ).eventually (eventually_logMark he N hδ)
  have hS'' : ∀ᶠ w in 𝓝 ζ, w ≠ 0 ∧ ‖logMark (ζ ^ 2) N (w ^ 2)‖ < δ ∧
      w ^ 2 / ζ ^ 2 ∈ Complex.slitPlane ∧
      (∀ j < N, dist ((w ^ 2) ^ 2 ^ (j + 1)) ((ζ ^ 2) ^ 2 ^ (j + 1)) < r) := by
    filter_upwards [hS', ht] with w hw hw' using ⟨fun h => hw.2.2 (by rw [h]; norm_num), hw.1,
      hw.2.1, hw'⟩
  have h1 : ‖zoom (ζ ^ 2) N 1‖ < rad lam := by
    rw [zoom_norm he, Complex.one_re, hr, Real.exp_lt_one_iff]; exact neg_neg_of_pos (by positivity)
  have h2 : Tendsto (fun μ => view (ζ ^ 2) N μ 1) (𝓝 lam) (𝓝 (view (ζ ^ 2) N lam 1)) :=
    (continuousAt_uncurry_psi hn h1).tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have h3 : Real.exp (-(δ / 4 / 2 ^ N)) < rad lam := by
    rw [hr, Real.exp_lt_one_iff]; exact neg_neg_of_pos (by positivity)
  have h4 : ∀ᶠ μ in 𝓝 lam, dist (view (ζ ^ 2) N lam 1) (view (ζ ^ 2) N μ 1) < ε := by
    filter_upwards [h2.eventually (ball_mem_nhds _ hε)] with μ hμ
    rw [dist_comm]; exact hμ
  have hT := Eventually.and (ball_mem_nhds lam hr') (Eventually.and (ball_mem_nhds lam hε)
    (Eventually.and (isOpen_rhp.mem_nhds hl) (h4.and
      (((continuousAt_rad hn).tendsto.eventually (lt_mem_nhds h3)).and hS))))
  obtain ⟨w, hw, ⟨hw0, hwm, hws, hwi⟩, hμ⟩ := exists_in_cluster_neighbourhood hx hS'' hT
  exact ⟨w, hw, hw0, hwm, hws, hwi, hμ⟩

private theorem good_annulus (h : IsParam U Ψ Θ) (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hx : lam ∈ clusterAt Ψ ζ) (hl : 0 < lam.re) (hp : 0 < p)
    (hper : (ζ ^ 2) ^ 2 ^ p = ζ ^ 2) (hlan : RayLanding (psi lam) ((cub lam)^[p]) (ζ ^ 2) P (2 ^ p))
    (hrep : 1 < ‖deriv ((cub lam)^[p]) P‖) : False := by
  have hr := h.comp.rad_frontier (h.clusterAt_subset_frontier hζ hx)
  have he := hlan.unit
  obtain ⟨R, hR, hS⟩ := expansion_sphere hp hlan.fix hrep
  obtain ⟨δ, hδ, hδ', hdis, hne⟩ := small_sideTarget he hp hper
  obtain ⟨r, hr', hclear⟩ := uniform_unmarked hl hr (compact_sideTarget _ _ _)
    (orbitAngles_finite hp hper).isCompact hne hdis
  let n := fun i : ℕ => p * (i + 1)
  have hnt : Tendsto n atTop atTop := (show StrictMono n from fun _ _ hij =>
    Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ hij) hp).tendsto_atTop
  let ε := fun i : ℕ => 1 / ((i : ℝ) + 1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose w hw hw0 hwm hws hwi hμr hμε hμp hv hrμ hcrit hs using fun i =>
    choose_parameter hζ hx hl hr hδ hr' (show 0 < ε i from Nat.one_div_pos_of_nat) hS (n i)
  let μ := Ψ ∘ w
  have hb : ∀ i, ‖μ i‖ < 4 := fun i => (norm_lt_two_of_mem_paramSet
    (h.comp.subset (h.maps (hw i)))).trans (by norm_num)
  have hμ : Tendsto μ atTop (𝓝 lam) := by
    rw [Metric.tendsto_nhds]
    intro d hd
    filter_upwards [hε.eventually (gt_mem_nhds hd)] with i hi using (mem_ball.1 (hμε i)).trans hi
  have hanchor : Tendsto (fun i => view (ζ ^ 2) (n i) (μ i) 1) atTop (𝓝 P) :=
    tendsto_of_tendsto_of_dist (view_anchor hnt hlan.lands)
      (squeeze_zero (fun _ => dist_nonneg) (fun i => (hv i).le) hε)
  have hview : ViewSequence (ζ ^ 2) lam P p δ μ n :=
    ⟨hμp, hb, hnt, fun i => pow_period_mul hper _, hμ, hanchor, hrμ, hrep, hlan.fix,
      he, hδ, (le_mul_of_one_le_left hδ.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans hδ'⟩
  let B := fun i => (fun j : ℕ => (w i ^ 2) ^ 2 ^ (j + 1)) '' Iio (n i)
  let D := fun i => unmarked (μ i) (B i)
  have hB : ∀ i, B i ⊆ ball (0 : ℂ) (rad (μ i)) := by
    rintro i _ ⟨j, -, rfl⟩; exact (h.critIter_eq_psi (hw i) (hw0 i) j).1
  have hBn : ∀ i, (B i).Nonempty := fun i => ⟨_, 0, Nat.mul_pos hp (Nat.succ_pos i), rfl⟩
  have ho : ∀ i, IsOpen (D i) := fun i => isOpen_unmarked (ne_zero_of_re_pos (hμp i))
    (((finite_Iio (n i)).image _).isCompact) (hB i)
  have hi : ∀ i, NoIslands (D i) := fun i => noIslands_unmarked (hμp i) (hb i).le (hBn i) (hB i)
  have hz : ∀ i, 0 ∉ D i := fun i h0 => slit_subset (hμp i) h0.1 (Or.inl rfl)
  have hbound : ∀ i, ∀ z ∈ D i, ‖z‖ ≤ 2000000 := by
    intro i z hz
    have hlt : ‖z‖ < outR (μ i) := lt_of_not_ge fun hle =>
      slit_subset (hμp i) hz.1 (Or.inr (Or.inr hle))
    unfold outR at hlt; linarith [hb i]
  have havoid : ∀ i, ∀ j < n i, critIter (j + 1) (μ i) ∉ D i := by
    intro i j hj hmem
    exact hmem.2 ⟨_, self_subset_spokes (B i) (mem_image_of_mem _ hj),
      (h.critIter_eq_psi (hw i) (hw0 i) j).2.symm⟩
  have hsep : ∀ i, ∀ z ∈ ball (0 : ℂ) (rad (μ i)), z ∈ sideTarget (ζ ^ 2) δ (2 ^ p * δ) →
      ball (psi (μ i) z) r ⊆ D i := by
    intro i z hz hz'
    refine hclear _ (hμr i) z hz hz' _ (hB i) ?_
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨_, Or.inr ⟨j + 1, rfl⟩, hwi i _ hj⟩
  obtain ⟨i, hg⟩ := hview.annulus hr' hR hδ' ho hi hz hbound havoid hsep
  exact no_critical_cap (h.ne_zero (hw i) (hw0 i)) he hp hper hδ (hcrit i) (hs i) (hwm i) (hws i)
    (pow_ne_zero 2 (hw0 i)) (by rw [norm_pow, h.rad_eq _ (hw i) (hw0 i)])
    (h.crit _ (hw i) (hw0 i)) hg

theorem IsParam.parabolic_of_periodic (h : IsParam U Ψ Θ) (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hx : lam ∈ clusterAt Ψ ζ) (hl : 0 < lam.re) (hp : 0 < p) (hper : (ζ ^ 2) ^ 2 ^ p = ζ ^ 2) :
    lam ∈ parabolic p := by
  by_contra hn
  have he : ‖ζ ^ 2‖ = 1 := by rw [norm_pow, mem_sphere_zero_iff_norm.1 hζ, one_pow]
  obtain ⟨P, hlan, hrep⟩ := h.comp.repelling_of_not_parabolic (h.clusterAt_subset_frontier hζ hx)
    hp hn he hper
  exact good_annulus h hζ hx hl hp hper hlan hrep

theorem IsParam.periodic (h : IsParam U Ψ Θ) (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hp : 0 < p) (hper : (ζ ^ 2) ^ 2 ^ p = ζ ^ 2) : (clusterAt Ψ ζ).Finite := by
  have hf := finite_parabolic hp
  refine (h.comp.axis_finite.union (hf.union (hf.image (fun z : ℂ => -z)))).subset ?_
  intro z hz
  rcases lt_trichotomy z.re 0 with hl | hl | hl
  · exact Or.inr (Or.inr ⟨-z, h.negate.parabolic_of_periodic hζ (neg_mem_clusterAt hz)
      (by simpa using hl) hp hper, neg_neg z⟩)
  · exact Or.inl ⟨h.clusterAt_subset_frontier hζ hz, hl⟩
  · exact Or.inr (Or.inl (h.parabolic_of_periodic hζ hz hl hp hper))

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end
