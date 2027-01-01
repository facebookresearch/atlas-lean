/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AnalyticChartBall
public import MathlibExt.AlgebraicGeometry.AnalyticDenominators

import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Local denominators of a function on an affine open subset

Let `b` be a function on an affine open subset `W` of a complex scheme that is separated and locally
of finite type, and assume that the analytic pullback is left exact. Near every point of the closure
of the complex points of `W` there is a holomorphic function `h`, not zero at the points of `W`,
such that `h * b` extends holomorphically and that divides every other holomorphic function with
this property, at all points near the given one. The inverse of `h` is a combination of functions on
`W` with holomorphic coefficients.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.AnalyticExtension

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Filter Topology
open MathlibExt.AlgebraicGeometry.AnalyticRealization
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.AnalyticFunctionSheaf

variable {X : ComplexScheme} {Z : Scheme.{0}} {f : Z ⟶ X.left} [IsOpenImmersion f]

/-- The functions on an open subset that vanish outside the image of the open immersion. -/
private def vanishingIdeal (f : Z ⟶ X.left) [IsOpenImmersion f] (V : X.left.Opens) :
    Ideal Γ(X.left, V) where
  carrier := {r | X.left.basicOpen r ≤ f.opensRange}
  zero_mem' := by
    change X.left.basicOpen (0 : Γ(X.left, V)) ≤ _
    rw [Scheme.basicOpen_zero]
    exact bot_le
  add_mem' {r r'} hr hr' := (X.left.basicOpen_add_le r r').trans (sup_le hr hr')
  smul_mem' c r hr := by
    change X.left.basicOpen (c * r) ≤ _
    rw [Scheme.basicOpen_mul]
    exact inf_le_right.trans hr

/-- The functions on an open subset whose product with `b` extends to a function on the open
subset. -/
private def denominatorIdeal (b : Γ(X.left, f.opensRange)) (V : X.left.Opens) :
    Ideal Γ(X.left, V) where
  carrier := {r | ∃ s : Γ(X.left, V),
    (show X.left.ringCatSheaf.obj.obj (op V) from r) • glob f b V =
      (show X.left.ringCatSheaf.obj.obj (op V) from s) • glob f 1 V}
  zero_mem' := ⟨0, fn_injective (by rw [fn_smul, fn_smul, map_zero, zero_mul, zero_mul])⟩
  add_mem' {r r'} := by
    rintro ⟨s, hs⟩ ⟨s', hs'⟩
    refine ⟨s + s', fn_injective ?_⟩
    have h₁ := congrArg fn hs
    have h₂ := congrArg fn hs'
    rw [fn_smul, fn_smul] at h₁ h₂ ⊢
    rw [map_add, map_add, add_mul, add_mul, h₁, h₂]
  smul_mem' c r := by
    rintro ⟨s, hs⟩
    refine ⟨c * s, fn_injective ?_⟩
    have h₁ := congrArg fn hs
    rw [fn_smul, fn_smul] at h₁ ⊢
    rw [smul_eq_mul, map_mul, map_mul, mul_assoc, mul_assoc, h₁]

private theorem ev_denominator {b : Γ(X.left, f.opensRange)} {V : X.left.Opens}
    {r s : Γ(X.left, V)} (h : (show X.left.ringCatSheaf.obj.obj (op V) from r) • glob f b V =
      (show X.left.ringCatSheaf.obj.obj (op V) from s) • glob f 1 V) {q : space X}
    (hq : q ∈ analyticOpen X V) (hqW : ComplexPoints.Mem q f.opensRange) :
    ev r q * ev b q = ev s q := by
  have h₁ : ev (fn ((show X.left.ringCatSheaf.obj.obj (op V) from r) • glob f b V)) q =
      ev (fn ((show X.left.ringCatSheaf.obj.obj (op V) from s) • glob f 1 V)) q := by rw [h]
  rwa [ev_fn_smul, ev_fn_smul, ev_fn_glob _ hq, ev_fn_glob _ hq, ev_one hqW, mul_one] at h₁

private theorem sum_ev_mul_eq_one {V : X.left.Opens} {ι : Type} [Fintype ι]
    {r : ι → Γ(X.left, V)} {b : ι → Γ(X.left, f.opensRange)}
    (h : ∀ b' : Γ(X.left, f.opensRange), ∑ k, (show X.left.ringCatSheaf.obj.obj (op V) from r k) •
      glob f (b k * b') V = glob f b' V) {q : space X} (hq : q ∈ analyticOpen X V)
    (hqW : ComplexPoints.Mem q f.opensRange) : ∑ k, ev (r k) q * ev (b k) q = 1 := by
  have h₁ : ev (fn (∑ k, (show X.left.ringCatSheaf.obj.obj (op V) from r k) •
      glob f (b k * 1) V)) q = ev (fn (glob f 1 V)) q := by rw [h 1]
  have h₂ (S : Finset ι) : ev (fn (∑ k ∈ S, (show X.left.ringCatSheaf.obj.obj (op V) from r k) •
      glob f (b k * 1) V)) q = ∑ k ∈ S, ev (r k) q * ev (b k) q := by
    classical
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, fn_zero, ev_zero]
    | insert k S hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, fn_add, ev_add, ih, ev_fn_smul,
        ev_fn_glob _ hq, mul_one]
  rwa [h₂, ev_fn_glob _ hq, ev_one hqW] at h₁

variable [IsSeparated X.hom] (hf : IsAffineOpen f.opensRange)

include hf in
/-- Near a point of the closure of the image of the open immersion, some regular function that
vanishes outside the image is not zero. -/
private theorem exists_frequently_ne_zero {V : X.left.Opens} (hV : IsAffineOpen V) {y : space X}
    (hyV : y ∈ analyticOpen X V)
    (hy : y ∈ closure {q : space X | ComplexPoints.Mem q f.opensRange}) :
    ∃ r : Γ(X.left, V), X.left.basicOpen r ≤ f.opensRange ∧ ∃ᶠ q in 𝓝 y, ev r q ≠ 0 := by
  obtain ⟨ι, _, r, b, hr, hrb⟩ := exists_sum_eq_one X.hom hf hV (vanishingIdeal f V) fun x hx ↦ by
    obtain ⟨r, hr, hxr⟩ := hV.exists_basicOpen_le ⟨x, hx.1⟩ hx.2
    exact ⟨r, hr, hxr⟩
  by_contra hcon
  push Not at hcon
  have h₁ (k : ι) : ∀ᶠ q in 𝓝 y, ev (r k) q = 0 := hcon (r k) (hr k)
  have h₂ : ∀ᶠ q in 𝓝 y, ∀ k, ev (r k) q = 0 := eventually_all.2 h₁
  obtain ⟨q, ⟨hq, hqV⟩, hqW⟩ := mem_closure_iff_nhds.1 hy _
    (inter_mem h₂ ((analyticOpen X V).2.mem_nhds hyV))
  have h₃ : ∑ k, ev (r k) q * ev (b k) q = 1 := sum_ev_mul_eq_one hrb hqV hqW
  have h₄ : ∑ k, ev (r k) q * ev (b k) q = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hq k, zero_mul]
  exact one_ne_zero (h₃.symm.trans h₄)

variable {d : ℕ} [AnalyticManifold X d] [RegularFunctions X d]

include hf in
/-- **Local denominators.** Near a point of the closure of the image of the open immersion, a
function `b` on the image has a holomorphic denominator `h` that divides all other denominators at
all nearby points. On the image, the inverse of `h` is a combination of functions on the image with
holomorphic coefficients. -/
theorem exists_local_denominator [PreservesFiniteLimits (pullback X d)]
    [LocallyOfFiniteType X.hom] (b : Γ(X.left, f.opensRange)) {y : space X}
    (hy : y ∈ closure {q : space X | ComplexPoints.Mem q f.opensRange}) :
    ∃ (O : Opens (space X)) (h t : space X → ℂ), y ∈ O ∧ HolOn X d O h ∧ HolOn X d O t ∧
      (∀ q ∈ O, ComplexPoints.Mem q f.opensRange → h q * ev b q = t q) ∧
      (∀ (p : space X) (N : Opens (space X)) (c s : space X → ℂ), p ∈ O → p ∈ N →
        HolOn X d N c → HolOn X d N s →
        (∀ q ∈ N, ComplexPoints.Mem q f.opensRange → c q * ev b q = s q) →
          ∃ (N' : Opens (space X)) (e : space X → ℂ), p ∈ N' ∧ HolOn X d N' e ∧
            ∀ q ∈ N', c q = h q * e q) ∧
      ∃ (ι : Type) (_ : Fintype ι) (e : ι → space X → ℂ) (a : ι → Γ(X.left, f.opensRange)),
        (∀ k, HolOn X d O (e k)) ∧ ∀ q ∈ O, ComplexPoints.Mem q f.opensRange →
          h q * ∑ k, e k q * ev (a k) q = 1 := by
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (X := X.left)
    (x := ComplexPoints.schemePoint y) (U := ⊤) trivial
  replace hyV : y ∈ analyticOpen X V := hyV
  -- Write the function as a fraction near the point, and reduce the fraction.
  obtain ⟨r, hr, hr₀⟩ := exists_frequently_ne_zero hf hV hyV hy
  obtain ⟨n, a₀, hn⟩ := exists_pow_smul_glob X.hom hf hV r hr b
  let v (q : space X) : ℂ := ev r q ^ (n + 1)
  let u (q : space X) : ℂ := ev r q * ev a₀ q
  have hu : HolOn X d (analyticOpen X V) u := (holOn_ev d r).mul (holOn_ev d a₀)
  have hv : HolOn X d (analyticOpen X V) v := (holOn_ev d r).pow (n + 1)
  have hvb {q : space X} (hq : q ∈ analyticOpen X V)
      (hqW : ComplexPoints.Mem q f.opensRange) : v q * ev b q = u q := by
    have h₁ := ev_denominator hn hq hqW
    rw [ev_pow _ _ (mem_analyticOpen.1 hq)] at h₁
    change ev r q ^ (n + 1) * ev b q = ev r q * ev a₀ q
    rw [← h₁, pow_succ']
    ring
  have hoff {q : space X} (hqW : ¬ ComplexPoints.Mem q f.opensRange) : ev r q = 0 := by
    by_contra h
    exact hqW (((ev_ne_zero_iff r).1 h).mono hr)
  obtain ⟨U, g, t, h, hyU, hg, ht, hh, hfrac, hdiv⟩ := exists_reduced_fraction hyV hu hv
    (hr₀.mono fun q hq ↦ pow_ne_zero _ hq)
  -- The regular denominators are multiples of the reduced denominator near the point.
  have hI : ∀ c ∈ denominatorIdeal b V, ∃ (N : Opens (space X)) (e : space X → ℂ), y ∈ N ∧
      HolOn X d N e ∧ ∀ q ∈ N, ev c q = h q * e q := by
    rintro c ⟨s, hs⟩
    refine hdiv (analyticOpen X V) (ev c) (ev s) hyV (holOn_ev d c) (holOn_ev d s) fun q hq ↦ ?_
    by_cases hqW : ComplexPoints.Mem q f.opensRange
    · rw [← hvb hq hqW, ← ev_denominator hs hq hqW]
      ring
    · change ev c q * (ev r q * ev a₀ q) = ev s q * ev r q ^ (n + 1)
      rw [hoff hqW, zero_mul, mul_zero, zero_pow n.succ_ne_zero, mul_zero]
  have hNoeth : IsNoetherianRing Γ(X.left, V) := by
    have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
    exact IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  obtain ⟨O₁, hyO₁, hO₁V, hO₁⟩ : ∃ O₁ : Opens (space X), y ∈ O₁ ∧ O₁ ≤ analyticOpen X V ∧
      ∀ c ∈ denominatorIdeal b V, ∃ e, HolOn X d O₁ e ∧ ∀ q ∈ O₁, ev c q = h q * e q := by
    obtain ⟨S, hS⟩ := (isNoetherianRing_iff_ideal_fg _).1 hNoeth (denominatorIdeal b V)
    have hSI (c : S) : (c : Γ(X.left, V)) ∈ denominatorIdeal b V :=
      hS ▸ Submodule.subset_span c.2
    choose N e hyN he hNe using fun c : S ↦ hI c (hSI c)
    let O₁ : Opens (space X) :=
      ⟨⋂ c, (N c : Set (space X)), isOpen_iInter_of_finite fun c ↦ (N c).2⟩ ⊓ analyticOpen X V
    have hO₁N (c : S) : (O₁ : Set (space X)) ⊆ N c := fun q hq ↦ Set.mem_iInter.1 hq.1 c
    refine ⟨O₁, ⟨Set.mem_iInter.2 hyN, hyV⟩, inf_le_right, fun c hc ↦ ?_⟩
    rw [← hS] at hc
    refine Submodule.span_induction (p := fun c _ ↦ ∃ e, HolOn X d O₁ e ∧
      ∀ q ∈ O₁, ev c q = h q * e q) ?_ ?_ ?_ ?_ hc
    · intro c hc
      exact ⟨e ⟨c, hc⟩, (he ⟨c, hc⟩).mono (hO₁N _), fun q hq ↦ hNe ⟨c, hc⟩ q (hO₁N _ hq)⟩
    · exact ⟨fun _ ↦ 0, holOn_const _ 0, fun q _ ↦ by rw [ev_zero, mul_zero]⟩
    · rintro c c' - - ⟨e, he, h₁⟩ ⟨e', he', h₂⟩
      exact ⟨fun q ↦ e q + e' q, he.add he', fun q hq ↦ by
        rw [ev_add, h₁ q hq, h₂ q hq, mul_add]⟩
    · rintro a c - ⟨e, he, h₁⟩
      exact ⟨fun q ↦ ev a q * e q, ((holOn_ev d a).mono (show (O₁ : Set (space X)) ⊆
        analyticOpen X V from fun q hq ↦ hq.2)).mul he, fun q hq ↦ by
          rw [smul_eq_mul, ev_mul, h₁ q hq]
          ring⟩
  -- Work in a ball of the chart.
  obtain ⟨ρ, hρ, hball, htarget⟩ := exists_chartBall_le d (O := O₁ ⊓ U) ⟨hyO₁, hyU⟩
  let O : Opens (space X) := chartBall d y ρ
  have hOO₁ : (O : Set (space X)) ⊆ O₁ := fun q hq ↦ (hball hq).1
  have hOU : (O : Set (space X)) ⊆ U := fun q hq ↦ (hball hq).2
  have hOV : (O : Set (space X)) ⊆ analyticOpen X V := fun q hq ↦ hO₁V (hOO₁ hq)
  have hne : ∃ q ∈ chartBall d y ρ, g q ≠ 0 := by
    obtain ⟨q, hq, hqO⟩ :=
      (hr₀.and_eventually (O.2.mem_nhds (mem_chartBall y hρ))).exists
    refine ⟨q, hqO, fun h₀ ↦ ?_⟩
    have h₁ := (hfrac q (hOU hqO)).2
    rw [h₀, zero_mul] at h₁
    exact pow_ne_zero (n + 1) hq h₁
  refine ⟨O, h, t, mem_chartBall y hρ, hh.mono hOU, ht.mono hOU, ?_, ?_, ?_⟩
  · intro q hq hqW
    by_contra hqne
    let W' : Opens (space X) := O ⊓ analyticOpen X f.opensRange
    have hW'O : (W' : Set (space X)) ⊆ O := fun q hq ↦ hq.1
    have hF : HolOn X d W' fun q ↦ h q * ev b q - t q :=
      ((hh.mono (hW'O.trans hOU)).mul ((holOn_ev d b).mono (show (W' : Set (space X)) ⊆
        analyticOpen X f.opensRange from fun q hq ↦ hq.2))).sub (ht.mono (hW'O.trans hOU))
    have hopen := hF.continuousOn.isOpen_inter_preimage W'.2 (isOpen_compl_singleton (x := (0 : ℂ)))
    obtain ⟨q', ⟨⟨hq'O, hq'W⟩, hq'F⟩, -, hq'g⟩ := mem_closure_iff.1
      (mem_closure_ne_zero htarget (hg.mono hOU) hne hq) _ hopen
        ⟨⟨hq, mem_analyticOpen.2 hqW⟩, sub_ne_zero.2 hqne⟩
    refine hq'F ?_
    have h₁ := hvb (hOV hq'O) (mem_analyticOpen.1 hq'W)
    obtain ⟨h₂, h₃⟩ := hfrac q' (hOU hq'O)
    rw [h₂, h₃, mul_assoc] at h₁
    exact sub_eq_zero.2 (mul_left_cancel₀ hq'g h₁)
  · intro p N c s hpO hpN hc hs hcs
    let N₀ : Opens (space X) := N ⊓ O
    have hN₀ : (N₀ : Set (space X)) ⊆ N := fun q hq ↦ hq.1
    obtain ⟨N', V', hpN', hN'N, hN'V', hind⟩ := denominator_induction hf b (N := N₀)
      (hc.mono hN₀) (hs.mono hN₀) (fun q hq ↦ hcs q hq.1) ⟨hpN, hpO⟩
    obtain ⟨g₀, hg₀, hpg₀⟩ := hV.exists_basicOpen_le (V := V')
      ⟨ComplexPoints.schemePoint p, hN'V' hpN'⟩ (hOV hpO)
    let N'' : Opens (space X) := N' ⊓ analyticOpen X (X.left.basicOpen g₀)
    have hN''O : (N'' : Set (space X)) ⊆ O := fun q hq ↦ (hN'N hq.1).2
    have hg₀ne : ∀ q ∈ N'', ev g₀ q ≠ 0 := fun q hq ↦
      (ev_ne_zero_iff g₀).2 (mem_analyticOpen.1 hq.2)
    obtain ⟨e, he, hce⟩ : ∃ e, HolOn X d N'' e ∧ ∀ q ∈ N'', c q = h q * e q := by
      refine hind (fun u ↦ ∃ e, HolOn X d N'' e ∧ ∀ q ∈ N'', u q = h q * e q) ?_ ?_ ?_ ?_ ?_
      · intro r₁ s₁ hrs
        obtain ⟨m, r₂, s₂, h₁, h₂⟩ := exists_denominator X.hom hf hV g₀ hg₀ b r₁ s₁ hrs
        obtain ⟨e, he, h₃⟩ := hO₁ r₂ ⟨s₂, h₁⟩
        refine ⟨fun q ↦ e q * (ev g₀ q ^ m)⁻¹, (he.mono (hN''O.trans hOO₁)).mul
          ((((holOn_ev d g₀).mono (hN''O.trans hOV)).pow m).inv fun q hq ↦
            pow_ne_zero m (hg₀ne q hq)), fun q hq ↦ ?_⟩
        have hqD : ComplexPoints.Mem q (X.left.basicOpen g₀) := mem_analyticOpen.1 hq.2
        have h₄ : ev r₂ q = ev g₀ q ^ m * ev r₁ q := by
          have h₅ : ev (X.left.presheaf.map (homOfLE (X.left.basicOpen_le g₀)).op r₂) q =
            ev (X.left.presheaf.map (homOfLE (X.left.basicOpen_le g₀)).op g₀ ^ m *
              X.left.presheaf.map (homOfLE hg₀).op r₁) q := by rw [h₂]
          rwa [ev_map _ _ hqD, ev_mul, ev_pow _ _ hqD, ev_map _ _ hqD, ev_map _ _ hqD] at h₅
        rw [h₃ q (hOO₁ (hN''O hq))] at h₄
        change ev r₁ q = h q * (e q * (ev g₀ q ^ m)⁻¹)
        rw [← mul_assoc, h₄, mul_comm, inv_mul_cancel_left₀ (pow_ne_zero m (hg₀ne q hq))]
      · exact ⟨fun _ ↦ 0, holOn_const _ 0, fun q _ ↦ (mul_zero _).symm⟩
      · rintro u₁ u₂ ⟨e₁, he₁, h₁⟩ ⟨e₂, he₂, h₂⟩
        refine ⟨fun q ↦ e₁ q + e₂ q, he₁.add he₂, fun q hq ↦ ?_⟩
        change u₁ q + u₂ q = h q * (e₁ q + e₂ q)
        rw [h₁ q hq, h₂ q hq, mul_add]
      · rintro e₁ u₁ he₁ ⟨e₂, he₂, h₂⟩
        refine ⟨fun q ↦ e₁ q * e₂ q, (he₁.mono (show (N'' : Set (space X)) ⊆ N' from
          fun q hq ↦ hq.1)).mul he₂, fun q hq ↦ ?_⟩
        change e₁ q * u₁ q = h q * (e₁ q * e₂ q)
        rw [h₂ q hq]
        ring
      · rintro u₁ u₂ h₁ ⟨e₂, he₂, h₂⟩
        exact ⟨e₂, he₂, fun q hq ↦ (h₁ q hq.1).trans (h₂ q hq)⟩
    exact ⟨N'', e, ⟨hpN', hpg₀⟩, he, hce⟩
  · obtain ⟨ι, _, r', b', hr', hrb'⟩ := exists_sum_eq_one X.hom hf hV (denominatorIdeal b V)
      fun x hx ↦ by
        obtain ⟨r₁, hr₁, hxr₁⟩ := hV.exists_basicOpen_le ⟨x, hx.1⟩ hx.2
        obtain ⟨n₁, a₁, hn₁⟩ := exists_pow_smul_glob X.hom hf hV r₁ hr₁ b
        have h₁ : r₁ ^ n₁ ∈ denominatorIdeal b V := ⟨a₁, hn₁⟩
        refine ⟨r₁ ^ (n₁ + 1), ?_, by rwa [Scheme.basicOpen_pow _ _ n₁.succ_pos]⟩
        rw [pow_succ']
        exact Ideal.mul_mem_left _ _ h₁
    choose e he hre using fun k ↦ hO₁ (r' k) (hr' k)
    refine ⟨ι, inferInstance, e, b', fun k ↦ (he k).mono hOO₁, fun q hq hqW ↦ ?_⟩
    rw [← sum_ev_mul_eq_one hrb' (hOV hq) hqW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hre k q (hOO₁ hq), mul_assoc]

end MathlibExt.AlgebraicGeometry.AnalyticExtension
