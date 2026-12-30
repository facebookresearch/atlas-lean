/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.DiffusiveFear.Slices

/-!
# Global classical solutions of the diffusive allelopathic phytoplankton model with fear

The diffusive version of the allelopathic phytoplankton model with fear of
`Domains.Biology.Dynamics.AllelopathicPhytoplanktonFear`, on a smooth bounded domain `Ω ⊆ ℝⁿ`
with homogeneous Neumann conditions,

  `u_t = d₁ Δu + b u (1 - u - c v)`,  `v_t = d₂ Δv + v (1 / (1 + k u) - v - a u - m u v)`,

has global classical solutions for positive coefficients and bounded nonnegative measurable
data. Among nonnegative solutions bounded on each `(0,T]` with the prescribed `L¹(Ω)`
trace, the solution is unique at positive times in `Ω`.
We start the short-time flow repeatedly on overlapping intervals. For uniqueness, put
the two solutions in a common box on each finite time interval. Joint continuity on
the closed spatial domain at positive times follows from the slice argument, so each
solution can be restarted from times tending to zero. Its integral trace then identifies
it with the short-time flow before comparison propagates equality.

Source: S. Chen, F. Chen, V. Srivastava and R. D. Parshad, *Dynamical analysis of an
allelopathic phytoplankton model with fear effect*, arXiv:2309.08383 (2023), version 1, Section 8.
-/

@[expose] public noncomputable section

open Domains.Biology.Dynamics.AllelopathicPhytoplanktonFear
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSmoothBoundedDomain)
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace Domains.Biology.Dynamics.DiffusiveFear

variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
  {p : Model} {a b t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
  {f : EuclideanSpace ℝ (Fin n) → Fin 2 → ℝ}
  {u v : ℝ → EuclideanSpace ℝ (Fin n) → Fin 2 → ℝ}

private def Trace (Ω : Set X) (u : ℝ → X → Fin 2 → ℝ) (f : X → Fin 2 → ℝ) : Prop :=
  ∀ i, Tendsto (fun t => ∫ x in Ω, |u t x i - f x i|) (𝓝[>] 0) (𝓝 0)

private def ClassicalPair (Ω : Set X) (ρ : X → ℝ) (p : Model) (u : ℝ → X → Fin 2 → ℝ) :=
  IsClassicalSolution Ω ρ (p.d 0) (p.d 1) p.a p.b p.c p.k p.m
    (fun t x => u t x 0) (fun t x => u t x 1)

namespace Collar

variable (c : Collar Ω ρ)

include c in
private lemma classical_of_slab (h : Slab Ω ρ p (Ioi 0) u) : ClassicalPair Ω ρ p u := by
  have hj : ∀ i, ContDiffOn ℝ 1 (fun z : ℝ × X => u z.1 z.2 i) (Ioi 0 ×ˢ Ω) := by
    intro i
    exact (isOpen_Ioi.prod c.isOpen).contDiffOn_iff.mpr fun _ hz =>
      (h.solves _ hz.1).joint i _ hz.2
  refine ⟨hj 0,hj 1,fun s hs => ?_,fun s hs y hy => ?_,fun s hs y hy => ?_⟩
  · have hc := (h.solves _ hs).component
    exact ⟨(hc 0).space,(hc 1).space,(hc 0).closed,(hc 1).closed⟩
  · have hz := p.clip_eq (z := u s y) (fun i =>
      ⟨(h.box s hs i).2 y hy,(le_abs_self _).trans ((h.box s hs i).1.bound y hy)⟩)
    have h₀ := ((h.solves _ hs).component 0).time y hy
    have h₁ := ((h.solves _ hs).component 1).time y hy
    unfold Model.reaction at h₀ h₁
    rw [hz] at h₀ h₁
    exact ⟨h₀,h₁⟩
  · exact ⟨((h.solves _ hs).component 0).normal y hy,((h.solves _ hs).component 1).normal y hy⟩

include c in
private lemma slab_of_classical (h : ClassicalPair Ω ρ p u)
    (hb : ∀ s ∈ Ioo 0 b, ∀ x ∈ Ω, ∀ i, u s x i ∈ Icc 0 p.L) : Slab Ω ρ p (Ioo 0 b) u := by
  obtain ⟨hu,hv,hreg,hd,hN⟩ := h
  have hc : ∀ s ∈ Ioo 0 b, ContinuousOn (u s) (closure Ω) := by
    intro s hs
    apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · exact (hreg s hs.1).2.2.1.continuousOn
    · exact (hreg s hs.1).2.2.2.continuousOn
  refine ⟨isOpen_Ioo,fun s hs => ?_,fun s hs => c.box_of_cont (hc s hs) (hb s hs)⟩
  constructor
  · intro i y hy
    have hn := (isOpen_Ioi.prod c.isOpen).mem_nhds (show (s,y) ∈ Ioi 0 ×ˢ Ω from ⟨hs.1,hy⟩)
    fin_cases i
    · exact hu.contDiffAt hn
    · exact hv.contDiffAt hn
  · intro i
    obtain ⟨hu₂,hv₂,hu₁,hv₁⟩ := hreg s hs.1
    fin_cases i
    · refine ⟨hu₂,hu₁,fun y hy => ?_,fun y hy => (hN s hs.1 y hy).1⟩
      rw [Model.reaction,p.clip_eq (hb s hs y hy)]
      exact (hd s hs.1 y hy).1
    · refine ⟨hv₂,hv₁,fun y hy => ?_,fun y hy => (hN s hs.1 y hy).2⟩
      rw [Model.reaction,p.clip_eq (hb s hs y hy)]
      exact (hd s hs.1 y hy).2

namespace Solver

variable {c : Collar Ω ρ} (w : c.Solver p)

private lemma flow_slab (hf : p.Box Ω f) : Slab Ω ρ p (Ioo 0 w.length) (w.flow f) := by
  exact ⟨isOpen_Ioo,fun _ ht => w.flow_solves hf ht,fun _ ht =>
    c.box_of_cont (w.flow_solves hf ht).cont (fun x hx i => w.bounds hf ht (subset_closure hx) i)⟩

private lemma overlap (hf : p.Box Ω f) (ha : 0 < a) (ht : a ≤ t) (hl : t < w.length) :
    EqOn (w.flow f t) (w.flow (w.flow f a) (t - a)) (closure Ω) := by
  have h : Icc a t ⊆ Ioo 0 w.length := fun _ hs => ⟨ha.trans_le hs.1,hs.2.trans_lt hl⟩
  exact w.restart (w.flow_slab hf) h ht (by linarith)
    ((w.cont hf).mono (prod_mono_left (h.trans Ioo_subset_Ioc_self)))

include w in
private lemma global (hf : p.Box Ω f) :
    ∃ u : ℝ → X → Fin 2 → ℝ, Slab Ω ρ p (Ioi 0) u ∧ Trace Ω u f := by
  let a := w.length / 2
  have hl : w.length = 2 * a := by unfold a; ring
  have ha : 0 < a := half_pos w.small.1
  have ha' : a ∈ Ioo 0 w.length := ⟨ha,by linarith⟩
  let F := fun k : ℕ => (fun g => w.flow g a)^[k] f
  have hs : ∀ k, F (k + 1) = w.flow (F k) a := fun k => Function.iterate_succ_apply' _ _ _
  have hF : ∀ k, p.Box Ω (F k) := by
    intro k
    induction k with
    | zero => exact hf
    | succ k ih => rw [hs]; exact (w.flow_slab ih).box a ha'
  let j := fun r : ℝ => ⌈r / a⌉₊ - 1
  have hj : ∀ r > 0, (j r : ℝ) * a < r ∧ r ≤ (j r + 1 : ℝ) * a := by
    intro r hr
    have hp := div_pos hr ha
    have hn : 1 ≤ ⌈r / a⌉₊ := Nat.ceil_pos.mpr hp
    unfold j
    rw [Nat.cast_sub hn,Nat.cast_one,sub_add_cancel]
    exact ⟨(lt_div_iff₀ ha).mp (by linarith [Nat.ceil_lt_add_one hp.le]),
      (div_le_iff₀ ha).mp (Nat.le_ceil _)⟩
  let U := fun r => w.flow (F (j r)) (-(j r : ℝ) * a + r)
  have hwindow : ∀ k : ℕ, ∀ r ∈ Ioo (k * a) (k * a + w.length),
      EqOn (U r) (w.flow (F k) (-(k : ℝ) * a + r)) (closure Ω) := by
    intro k r hr
    have hr' : 0 < r := lt_of_le_of_lt (by positivity) hr.1
    obtain ⟨h₁,h₂⟩ := hj r hr'
    have hk : (k : ℝ) < j r + 1 := (mul_lt_mul_iff_left₀ ha).mp (hr.1.trans_le h₂)
    have hk' : (j r : ℝ) < (k : ℝ) + 2 := (mul_lt_mul_iff_left₀ ha).mp
      (by linarith [hr.2])
    have h₃ : k < j r + 1 := by exact_mod_cast hk
    have h₄ : j r < k + 2 := by exact_mod_cast hk'
    rcases (show j r = k ∨ j r = k + 1 by omega) with hj'|hj'
    · unfold U
      rw [hj']
      exact fun _ _ => rfl
    · rw [hj',Nat.cast_add,Nat.cast_one] at h₁
      unfold U
      rw [hj',hs,Nat.cast_add,Nat.cast_one,
        show -((k : ℝ) + 1) * a + r = (-(k : ℝ) * a + r) - a by ring]
      exact (w.overlap (hF k) ha (by linarith) (by linarith [hr.2])).symm
  refine ⟨U,⟨isOpen_Ioi,?_,?_⟩,?_⟩
  · intro t ht
    obtain ⟨h₁,h₂⟩ := hj t ht
    have hi : t ∈ Ioo (j t * a) (j t * a + w.length) := ⟨h₁,by linarith⟩
    have hsol := w.flow_solves (hF (j t)) (t := -(j t : ℝ) * a + t) ⟨by linarith,by linarith⟩
    refine c.solves_congr (SolvesAt.translate (t := t) (-(j t : ℝ) * a) hsol) ?_
    filter_upwards [isOpen_Ioo.mem_nhds hi] with s hs' using hwindow _ _ hs'
  · intro t ht
    obtain ⟨h₁,h₂⟩ := hj t ht
    exact (w.flow_slab (hF (j t))).box _ ⟨by linarith, by linarith⟩
  · intro i
    refine (w.trace hf i).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT w.small.1] with t ht
    have h₀ := hwindow 0 t (by simpa using ht)
    simp only [Nat.cast_zero,neg_zero,zero_mul,zero_add] at h₀
    exact setIntegral_congr_fun c.isOpen.measurableSet fun y hy => by
      rw [h₀ (subset_closure hy)]; rfl

include c in
private lemma initial_subsequence (h : Slab Ω ρ p (Ioo 0 b) u) (hf : p.Box Ω f)
    (hi : Trace Ω u f) (ht : t ∈ Ioo 0 b) :
    ∃ r : ℕ → ℝ, (∀ j, r j ∈ Ioo 0 t) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ᵐ y ∂volume.restrict Ω, Tendsto (fun j => u (r j) y) atTop (𝓝 (f y)) := by
  have hn : ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝[>] 0) ∧ ∀ j, r j ∈ Ioo 0 t :=
    exists_seq_forall_of_frequently (eventually_mem_set.mpr (Ioo_mem_nhdsGT ht.1)).frequently
  obtain ⟨r,hr,hpos⟩ := hn
  have hs : ∀ (z : ℕ → ℝ), Tendsto z atTop (𝓝[>] 0) → (∀ j, z j ∈ Ioo 0 t) →
      ∀ i, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ y ∂volume.restrict Ω,
        Tendsto (fun j => u (z (φ j)) y i) atTop (𝓝 (f y i)) := by
    intro z hz hzi i
    apply subsequence_L1 (F := fun j y => u (z j) y i) (g := fun y => f y i)
    · intro j
      exact c.data_integrable (h.box _ ⟨(hzi j).1,(hzi j).2.trans ht.2⟩ i).1
    · exact c.data_integrable (hf i).1
    · simp only [Real.norm_eq_abs]
      exact (hi i).comp hz
  obtain ⟨φ,hφ,h₀⟩ := hs r hr hpos 0
  obtain ⟨ψ,hψ,h₁⟩ := hs (r ∘ φ) (hr.comp hφ.tendsto_atTop) (fun j => hpos _) 1
  refine ⟨fun j => r (φ (ψ j)),fun _ => hpos _,
    ((tendsto_nhdsWithin_iff.mp hr).1.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop,?_⟩
  filter_upwards [h₀,h₁] with y hy₀ hy₁
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact hy₀.comp hψ.tendsto_atTop
  · exact hy₁

private lemma identify (h : Slab Ω ρ p (Ioo 0 b) u) (hf : p.Box Ω f)
    (hi : Trace Ω u f) (ht : t ∈ Ioo 0 b) (hl : t < w.length) :
    EqOn (u t) (w.flow f t) (closure Ω) := by
  obtain ⟨r,hpos,hr,ha⟩ := initial_subsequence c h hf hi ht
  have hc := w.joint_closure h
  have hsub : ∀ j, Icc (r j) t ⊆ Ioo 0 b :=
    fun j _ hs => ⟨(hpos j).1.trans_le hs.1,hs.2.trans_lt ht.2⟩
  have he : ∀ j, EqOn (u t) (w.flow (u (r j)) (t - r j)) (closure Ω) := by
    intro j
    exact w.restart h (hsub j) (hpos j).2.le (by linarith [(hpos j).1])
      (hc.mono (prod_mono_left (hsub j)))
  intro y hy
  have hlim := w.stable_flow (F := fun j => u (r j)) hf
    (fun j => h.box _ ⟨(hpos j).1,(hpos j).2.trans ht.2⟩) ha ⟨ht.1,hl.le⟩ hy
    (r := fun j => t - r j) (z := fun _ => y)
    (fun j => ⟨⟨sub_pos.mpr (hpos j).2,by linarith [(hpos j).1]⟩,hy⟩)
    (by simpa only [sub_zero] using hr.const_sub t) tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds
    (hlim.congr' (Eventually.of_forall fun j => (he j hy).symm))

include w in
private lemma unique (hu : Slab Ω ρ p (Ioo 0 b) u) (hv : Slab Ω ρ p (Ioo 0 b) v)
    (hf : p.Box Ω f) (hi : Trace Ω u f) (hj : Trace Ω v f) (ht : t ∈ Ioo 0 b) :
    EqOn (u t) (v t) (closure Ω) := by
  let a := min t (w.length / 2)
  have ha : 0 < a := lt_min ht.1 (half_pos w.small.1)
  have hat : a ≤ t := min_le_left _ _
  have ha' : a ∈ Ioo 0 b := ⟨ha,hat.trans_lt ht.2⟩
  have hl : a < w.length := (min_le_right _ _).trans_lt (half_lt_self w.small.1)
  have he := (w.identify hu hf hi ha' hl).trans (w.identify hv hf hj ha' hl).symm
  have hsub : Icc a t ⊆ Ioo 0 b := fun _ hs => ⟨ha.trans_le hs.1,hs.2.trans_lt ht.2⟩
  exact fun y hy => c.comparison ((w.joint_closure hu).mono (prod_mono_left hsub))
    ((w.joint_closure hv).mono (prod_mono_left hsub)) (fun _ hx => he hx)
    (fun _ hs => hu.solves _ (hsub (Ioc_subset_Icc_self hs)))
    (fun _ hs => hv.solves _ (hsub (Ioc_subset_Icc_self hs))) t ⟨hat,le_rfl⟩ y hy

end Solver

include c in
private lemma unique_global (h : Slab Ω ρ p (Ioi 0) u) (hv : ClassicalPair Ω ρ p v)
    (hf : p.Box Ω f) (hi : Trace Ω u f) (hj : Trace Ω v f)
    (hb : ∀ T, ∃ B, ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ∀ i, v t x i ∈ Icc 0 B)
    (ht : 0 < t) (hx : x ∈ Ω) : v t x = u t x := by
  obtain ⟨B,hB⟩ := hb (t + 1)
  let q := {p with L := max p.L B, one := p.one.trans (le_max_left _ _)}
  have hL : p.L ≤ q.L := le_max_left _ _
  have hq : p.Box Ω f → q.Box Ω f := fun hf i =>
    ⟨⟨zero_le_one.trans q.one,(hf i).1.meas,fun y hy => ((hf i).1.bound y hy).trans hL⟩,(hf i).2⟩
  have hs : Slab Ω ρ q (Ioo 0 (t + 1)) v := c.slab_of_classical hv (fun s hs y hy i =>
    ⟨(hB s (Ioo_subset_Ioc_self hs) y hy i).1,
      (hB s (Ioo_subset_Ioc_self hs) y hy i).2.trans (le_max_right _ _)⟩)
  have hs' : Slab Ω ρ q (Ioo 0 (t + 1)) u := by
    have hclass := c.classical_of_slab h
    refine c.slab_of_classical hclass ?_
    intro s hsi y hy i
    have hu := h.box s hsi.1 i
    exact ⟨hu.2 y hy,(le_abs_self _).trans ((hu.1.bound y hy).trans hL)⟩
  obtain ⟨w⟩ := c.solver_exists q
  exact w.unique hs hs' (hq hf) hj hi ⟨ht,lt_add_one _⟩ (subset_closure hx)

end Collar

end Domains.Biology.Dynamics.DiffusiveFear

namespace WantedExt.Biology.Dynamics.AllelopathicPhytoplanktonFearWanted

open Domains.Biology.Dynamics.DiffusiveFear

/-- **Diffusive allelopathic phytoplankton model with fear: global classical solutions.** Let
`Ω ⊆ ℝⁿ` (`ℝⁿ = EuclideanSpace ℝ (Fin n)`) be a smooth bounded domain (`IsSmoothBoundedDomain`)
with `Ω = {x | ρ x < 0}` for a `C^∞` function `ρ : ℝⁿ → ℝ` whose derivative does not vanish where
`ρ = 0`, let `d₁, d₂, a, b, c, k, m > 0`, and let `u₀, v₀ : ℝⁿ → ℝ` be measurable with
`0 ≤ u₀(x), v₀(x) ≤ M` for every `x ∈ Ω`. Then there is a classical solution `(u, v)` for `t > 0`
of the diffusive model with zero derivative in the direction `∇ρ` on `∂Ω`
(`IsClassicalSolution Ω ρ d₁ d₂ a b c k m u v`) such that for every `T` some `B` has
`0 ≤ u(t, x), v(t, x) ≤ B` for all `t ∈ (0, T]` and `x ∈ Ω`, and
`∫_Ω |u(t, x) - u₀(x)| dx → 0` and `∫_Ω |v(t, x) - v₀(x)| dx → 0` as `t → 0⁺`. Every classical
solution `(u', v')` with the same three properties equals `(u, v)` at every `t > 0` and `x ∈ Ω`.

The source's Lemmas 3 and 4 and Theorem 11 are stated for the general reaction–diffusion system
(30), with `dᵢ > 0`: a unique classical solution up to a maximal time, at which the `L^∞` norm
blows up if that time is finite, and global strong solutions. Its Section 8 applies them to its
system (32), whose fear function `k(x)` may vary in space, as Lemma 5 (nonnegativity) and Lemma 6
(classical solutions, `(u, v) ∈ C¹(0, T; C²(Ω))` for every `T`, for `(u₀, v₀) ∈ L^∞(Ω)`). The
reading of the initial condition in `L¹`, and the class in which uniqueness is stated (classical
solutions that are nonnegative and bounded on each `(0, T]`), are choices made here.

Source: S. Chen, F. Chen, V. Srivastava and R. D. Parshad, arXiv:2309.08383 (2023), version 1,
Section 8: Lemmas 3 and 4 and Theorem 11, for system (30), applied to system (32) as Lemmas 5
and 6. -/
public theorem diffusive_global_classical {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsSmoothBoundedDomain Ω) (hρ : ContDiff ℝ ∞ ρ)
    (hΩρ : Ω = {x | ρ x < 0}) (hρ0 : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0)
    {d₁ d₂ a b c k m : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hk : 0 < k) (hm : 0 < m) {u₀ v₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀ : Measurable u₀)
    (hv₀ : Measurable v₀) {M : ℝ}
    (h₀ : ∀ x ∈ Ω, 0 ≤ u₀ x ∧ u₀ x ≤ M ∧ 0 ≤ v₀ x ∧ v₀ x ≤ M) :
    ∃ u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      (IsClassicalSolution Ω ρ d₁ d₂ a b c k m u v ∧
        (∀ T, ∃ B, ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, 0 ≤ u t x ∧ u t x ≤ B ∧ 0 ≤ v t x ∧ v t x ≤ B) ∧
        Tendsto (fun t => ∫ x in Ω, |u t x - u₀ x|) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun t => ∫ x in Ω, |v t x - v₀ x|) (𝓝[>] 0) (𝓝 0)) ∧
      ∀ u' v' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
        IsClassicalSolution Ω ρ d₁ d₂ a b c k m u' v' →
        (∀ T, ∃ B, ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω,
          0 ≤ u' t x ∧ u' t x ≤ B ∧ 0 ≤ v' t x ∧ v' t x ≤ B) →
        Tendsto (fun t => ∫ x in Ω, |u' t x - u₀ x|) (𝓝[>] 0) (𝓝 0) →
        Tendsto (fun t => ∫ x in Ω, |v' t x - v₀ x|) (𝓝[>] 0) (𝓝 0) →
        ∀ t, 0 < t → ∀ x ∈ Ω, u' t x = u t x ∧ v' t x = v t x := by
  obtain ⟨C⟩ := exists_collar hΩ hρ hΩρ hρ0
  let p : Model := ⟨![d₁,d₂],a,b,c,k,m,max 1 M,by
    intro i
    fin_cases i
    · exact hd₁
    · exact hd₂,⟨ha,hb,hc,hk,hm⟩,le_max_left _ _⟩
  let f := fun x => ![u₀ x,v₀ x]
  have hf : p.Box Ω f := by
    intro i
    have hL : M ≤ p.L := le_max_right _ _
    have hB : ∀ x ∈ Ω, f x i ∈ Icc 0 p.L := by
      intro x hx
      obtain ⟨hu,hu',hv,hv'⟩ := h₀ x hx
      fin_cases i
      · exact ⟨hu,hu'.trans hL⟩
      · exact ⟨hv,hv'.trans hL⟩
    have hm' : Measurable (fun x => f x i) := by
      fin_cases i
      · exact hu₀
      · exact hv₀
    exact ⟨⟨zero_le_one.trans p.one,hm'.aestronglyMeasurable,fun x hx => by
      rw [Real.norm_of_nonneg (hB _ hx).1]; exact (hB _ hx).2⟩,fun _ hx => (hB _ hx).1⟩
  obtain ⟨w⟩ := C.solver_exists p
  obtain ⟨U,hU,hI⟩ := w.global hf
  refine ⟨fun t x => U t x 0, fun t x => U t x 1,
    ⟨C.classical_of_slab hU,?_,hI 0,hI 1⟩,?_⟩
  · intro T
    refine ⟨p.L,fun t ht x hx => ?_⟩
    have h := hU.box t ht.1
    exact ⟨(h 0).2 x hx,(le_abs_self _).trans ((h 0).1.bound x hx),
      (h 1).2 x hx,(le_abs_self _).trans ((h 1).1.bound x hx)⟩
  · intro u' v' hs hb' hu hv t ht x hx
    let V := fun t x => ![u' t x,v' t x]
    have hj : Trace Ω V f := by
      intro i
      fin_cases i
      · exact hu
      · exact hv
    have he := C.unique_global (v := V) hU hs hf hI hj (fun T => by
      obtain ⟨B,hB⟩ := hb' T
      refine ⟨B,fun s hs y hy i => ?_⟩
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hB s hs y hy
      fin_cases i
      · exact ⟨h₁,h₂⟩
      · exact ⟨h₃,h₄⟩) ht hx
    exact ⟨congrFun he 0,congrFun he 1⟩

end WantedExt.Biology.Dynamics.AllelopathicPhytoplanktonFearWanted
