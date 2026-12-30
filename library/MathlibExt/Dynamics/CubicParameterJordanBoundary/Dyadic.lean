/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.CubicParameterJordanBoundary.Aperiodic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import MathlibExt.Analysis.Complex.InjectiveHolomorphic
import MathlibExt.Analysis.Complex.NormalFamilies

/-!
# Eventually fixed critical angles
-/

@[expose] public section

/-!
## Limits of inverse branches on domains meeting the attracting basin
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

variable {V : Set ℂ} {lam x z : ℂ} {G : ℂ → ℂ}

theorem no_basin_limit_of_preimages {u : ℕ → ℂ} {p : ℕ → ℕ} (hu : Tendsto u atTop (𝓝 z))
    (hp : Tendsto p atTop atTop) (hx : x ≠ 0)
      (he : ∀ n, (cub lam)^[p n] (u n) = x) : z ∉ basin lam := by
  intro hz
  obtain ⟨k, hk⟩ := mem_basin_iff.1 hz
  have hev : ∀ᶠ n in atTop, (lam, (cub lam)^[k] (u n)) ∈ trap :=
    hu.eventually ((isOpen_trap.preimage (continuous_const.prodMk
      ((continuous_cub lam).iterate k))).mem_nhds hk)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  obtain ⟨m, hm⟩ := hlim.eventually (gt_mem_nhds (norm_pos_iff.2 hx)) |>.exists
  obtain ⟨n, hn, hnk⟩ := (hev.and (hp.eventually (eventually_ge_atTop (m + k)))).exists
  have h := (iterate_mem_trap hn (p n - k)).2
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), he] at h
  have h1 := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    (show m ≤ p n - k by omega)
  exact hm.not_ge (h.trans ((mul_le_of_le_one_left (by positivity)
    (by linarith [hn.1] : ‖(cub lam)^[k] (u n)‖ ≤ 1)).trans h1))

private theorem inverse_limit_constant (ho : IsOpen V) (hc : IsPreconnected V) (h0 : 0 ∉ V)
    (hbas : (V ∩ basin lam).Nonempty) {H : ℕ → ℂ → ℂ} {p : ℕ → ℕ} {f : ℂ → ℂ}
    (hp : Tendsto p atTop atTop) (he : ∀ n, ∀ z ∈ V, (cub lam)^[p n] (H n z) = z)
    (hd : DifferentiableOn ℂ f V) (ht : TendstoLocallyUniformlyOn H f atTop V) :
    ∀ x ∈ V, ∀ y ∈ V, f x = f y := by
  have hn : ∀ w ∈ V, f w ∉ basin lam := fun w hw =>
    no_basin_limit_of_preimages (ht.tendsto_at hw) hp (fun h => h0 (h ▸ hw)) (fun n => he n w hw)
  obtain ⟨w, hw, hwb⟩ := hbas
  have hcl : f w ∈ closure (basin lam) := mem_closure_of_tendsto (ht.tendsto_at hw)
    (Eventually.of_forall fun n => (iterate_mem_basin_iff (p n)).1 (by rw [he n w hw]; exact hwb))
  have hloc : ∀ᶠ y in 𝓝 w, f y = f w := by
    refine (hd.analyticAt (ho.mem_nhds hw)).eventually_constant_or_nhds_le_map_nhds.resolve_right
      fun h => ?_
    obtain ⟨_, ⟨u, hu, rfl⟩, hbu⟩ := mem_closure_iff_nhds.1 hcl _
      (h (image_mem_map (ho.mem_nhds hw)))
    exact hn u hu hbu
  have hconst := (hd.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := f w)) hc hw hloc
  exact fun _ hx _ hy => (hconst hx).trans (hconst hy).symm

theorem fixed_of_return_to_inverse_domain (ho : IsOpen V) (hc : IsPreconnected V)
    (hb : Bornology.IsBounded V) (h0 : 0 ∉ V) (hbas : (V ∩ basin lam).Nonempty)
    (hG : DifferentiableOn ℂ G V) (hmap : MapsTo G V V) (hfg : ∀ z ∈ V, cub lam (G z) = z)
    (hx : ∀ n : ℕ, (cub lam)^[n] x ∈ V)
    (hgf : ∀ n : ℕ, G ((cub lam)^[n + 1] x) = (cub lam)^[n] x)
    {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) (hz : z ∈ V)
    (ht : Tendsto (fun n => (cub lam)^[p n] x) atTop (𝓝 z)) : cub lam x = x := by
  have he : ∀ n : ℕ, ∀ w ∈ V, (cub lam)^[n] (G^[n] w) = w := by
    intro n
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro w hw
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply' G,
        hfg _ (hmap.iterate n hw), ih w hw]
  have hi : ∀ n : ℕ, G^[n] ((cub lam)^[n] x) = x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, hgf, ih]
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (hx 0))
  obtain ⟨φ, hφ, f, hd, hlim⟩ := MathlibExt.Analysis.Complex.NormalFamilies.montel ho
    (fun n => G^[p n]) (fun n => hG.iterate hmap _)
    (MathlibExt.Analysis.Complex.NormalFamilies.isLocallyUniformlyBoundedOn_of_forall_norm_le
      ho hM0 (fun n _ hw => hM _ (hmap.iterate (p n) hw)))
  have hconst := inverse_limit_constant ho hc h0 hbas (hp.comp hφ.tendsto_atTop)
    (fun n => he (p (φ n))) hd hlim
  let y := fun n => (cub lam)^[p (φ n)] x
  have hy : Tendsto y atTop (𝓝[V] z) := tendsto_nhdsWithin_iff.2
    ⟨ht.comp hφ.tendsto_atTop, Eventually.of_forall fun n => hx _⟩
  have h1 := hlim.tendsto_comp (hd.continuousOn z hz) hz hy
  have h2 : Tendsto (fun n => G (y n)) atTop (𝓝[V] G z) := tendsto_nhdsWithin_iff.2
    ⟨(hG.continuousOn z hz).tendsto.comp hy, Eventually.of_forall fun n => hmap (hx _)⟩
  have h3 := hlim.tendsto_comp (hd.continuousOn _ (hmap hz)) (hmap hz) h2
  have h4 : f z = x := tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun _ => (hi _).symm)
  have h5 : f (G z) = G x := by
    refine tendsto_nhds_unique h3 (tendsto_const_nhds.congr fun n => ?_)
    change G x = G^[p (φ n)] (G ((cub lam)^[p (φ n)] x))
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hi]
  have hfix : G x = x := h5.symm.trans ((hconst _ (hmap hz) z hz).trans h4)
  have h := hfg x (hx 0)
  rwa [hfix] at h

theorem cell_inverse_fixed (hl : 0 < lam.re) (hb : ‖lam‖ ≤ 4) {k : ℕ}
    (ho : ∀ n : ℕ, (cub lam)^[n] x ∈ cell lam (k + 1) x)
    (hc : crit lam ∉ cell lam (k + 1) x) (hbas : (cell lam k x ∩ basin lam).Nonempty)
    {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) (hz : z ∈ cell lam k x)
    (ht : Tendsto (fun n => (cub lam)^[p n] x) atTop (𝓝 z)) : cub lam x = x := by
  let W := cell lam (k + 1) x
  let V := cell lam k x
  have hWV : W ⊆ V := cell_anti _ _ (Nat.le_succ k)
  have hx : x ∈ room lam (k + 1) := cell_left (ho 0)
  have hi : InjOn (cub lam) W := cub_injOn_cell hl hb hx hc
  have hsur : cub lam '' W = V :=
    (image_cell hx).trans (cell_eq (show cub lam x ∈ cell lam k x from hWV (ho 1))).symm
  let G := Function.invFunOn (cub lam) W
  have hd : DifferentiableOn ℂ G V := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := hsur.ge hy
    exact (Complex.hasDerivAt_invFunOn (isOpen_cell _ _ _) (differentiable_cub lam).differentiableOn
      hi hw).differentiableAt.differentiableWithinAt
  have hm : MapsTo G V V := fun _ hy => hWV (Function.invFunOn_mem (hsur.ge hy))
  have hb' : Bornology.IsBounded V := isBounded_iff_forall_norm_le.2 ⟨outR lam, fun _ hw =>
    (norm_lt_outR_of_mem_slit hl (cell_subset_slit _ _ _ hw)).le⟩
  have h0 : 0 ∉ V := fun h => slit_subset hl (cell_subset_slit _ _ _ h) (Or.inl rfl)
  refine fixed_of_return_to_inverse_domain (isOpen_cell _ _ _) (isPreconnected_cell _ _ _) hb' h0
    hbas hd hm (fun _ hy => Function.invFunOn_eq (hsur.ge hy)) (fun n => hWV (ho n)) ?_ hp hz ht
  intro n
  rw [Function.iterate_succ_apply']
  exact hi.leftInvOn_invFunOn (ho n)

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## Parameters whose critical orbit is eventually fixed
-/

section

open Set Metric Filter Topology MeasureTheory

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

variable {U : Set ℂ} {Ψ Θ : ℂ → ℂ} {lam ζ z : ℂ}

def postfixed : Set ℂ := {μ | ∃ n, critIter (n + 1) μ = critIter n μ}

theorem critIter_poly (n : ℕ) : ∃ P : Polynomial ℂ, ∀ μ, P.eval μ = critIter n μ := by
  induction n with
  | zero =>
    refine ⟨Polynomial.C (-2 / 3) * Polynomial.X, fun μ => ?_⟩
    simp [critIter, crit]; ring
  | succ n ih =>
    obtain ⟨P, hP⟩ := ih
    exact ⟨Polynomial.X * P ^ 2 + P ^ 3, fun μ => by simp [hP, critIter_succ, cub]⟩

theorem countable_postfixed : postfixed.Countable := by
  have he : postfixed = ⋃ n : ℕ, {μ | critIter (n + 1) μ = critIter n μ} := by
    ext; simp [postfixed]
  rw [he]
  apply countable_iUnion
  intro n
  obtain ⟨P, hP⟩ := critIter_poly n
  obtain ⟨Q, hQ⟩ := critIter_poly (n + 1)
  have hbig : ‖(10 : ℂ)‖ + 2 ≤ ‖critIter 1 10‖ := by
    change ‖(10 : ℂ)‖ + 2 ≤ ‖critVal 10‖
    rw [critVal_eq, norm_div, norm_mul, norm_pow]; norm_num
  have hne : Q - P ≠ 0 := by
    intro e
    have h1 := congrArg (Polynomial.eval 10) e
    rw [Polynomial.eval_sub, hP, hQ, Polynomial.eval_zero, sub_eq_zero] at h1
    cases n with
    | zero =>
      have h2 : critVal 10 = crit 10 := h1
      rw [critVal_eq, crit] at h2; norm_num at h2
    | succ n =>
      have h2 := (norm_critIter_le_of_le (show 1 ≤ n + 1 by omega) hbig).1
      have h3 := two_mul_norm_le_norm_cub h2
      rw [← critIter_succ, h1] at h3
      linarith [norm_nonneg (10 : ℂ)]
  refine (Polynomial.finite_setOfPred_isRoot hne).countable.mono fun μ hμ => ?_
  rw [mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_sub, hP, hQ]
  exact sub_eq_zero.2 hμ

theorem IsParam.finite_clusterAt_of_postfixed (h : IsParam U Ψ Θ) (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hpos : ∀ μ ∈ clusterAt Ψ ζ, 0 < μ.re → μ ∈ postfixed)
    (hneg : ∀ μ ∈ clusterAt (fun w => -Ψ w) ζ, 0 < μ.re → μ ∈ postfixed) :
    (clusterAt Ψ ζ).Finite := by
  have hc : (clusterAt Ψ ζ).Countable := by
    refine (countable_postfixed.union ((countable_postfixed.preimage neg_injective).union
      h.comp.axis_finite.countable)).mono ?_
    intro μ hμ
    rcases lt_trichotomy μ.re 0 with h1 | h1 | h1
    · exact Or.inr (Or.inl (hneg _ (neg_mem_clusterAt hμ) (by simpa using h1)))
    · exact Or.inr (Or.inr ⟨h.clusterAt_subset_frontier hζ hμ, h1⟩)
    · exact Or.inl (hpos _ hμ h1)
  have hp := isPreconnected_clusterAt (ζ := ζ) h.diff.continuousOn
    (h.comp.isBounded.subset h.maps.image_subset)
  suffices (clusterAt Ψ ζ).Subsingleton from this.finite
  intro x hx y hy
  by_contra hne
  have hs : Icc (0 : ℝ) (dist x y) ⊆ (fun z => dist x z) '' clusterAt Ψ ζ := by
    simpa using hp.intermediate_value hx hy (f := fun z => dist x z)
      (continuous_const.dist continuous_id).continuousOn
  have hv := ((hc.image _).mono hs).measure_zero volume
  rw [Real.volume_Icc, sub_zero] at hv
  exact (ENNReal.ofReal_pos.2 (dist_pos.2 hne)).ne' hv

theorem IsParamComp.norm_le_two (h : IsParamComp U) (hf : lam ∈ frontier U) : ‖lam‖ ≤ 2 := by
  have hc := closure_mono (show U ⊆ ball (0 : ℂ) 2 from fun _ hx =>
    mem_ball_zero_iff.2 (norm_lt_two_of_mem_paramSet (h.subset hx))) (frontier_subset_closure hf)
  rwa [closure_ball _ (by norm_num), mem_closedBall_zero_iff] at hc

private def rightCore (lam : ℂ) : Set ℂ :=
  {z | 1 / 64 ≤ ‖z‖ ∧ ‖z‖ ≤ 4 ∧ 0 ≤ z.re ∧ 0 ≤ (cub lam z).re}

private theorem rightCore_compact (lam : ℂ) : IsCompact (rightCore lam) := by
  rw [isCompact_iff_isClosed_bounded]
  exact ⟨(isClosed_le continuous_const continuous_norm).inter
    ((isClosed_le continuous_norm continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le continuous_const (Complex.continuous_re.comp (continuous_cub lam))))),
    isBounded_iff_forall_norm_le.2 ⟨4, fun _ h => h.2.1⟩⟩

private theorem rightCore_subset (hl : 0 < lam.re) : rightCore lam ⊆ rhp := by
  rintro x ⟨hn, -, hx, hf⟩
  refine hx.lt_of_ne fun he => ?_
  have hi : x.im ≠ 0 := by
    intro h
    rw [show x = 0 from Complex.ext he.symm h, norm_zero] at hn; norm_num at hn
  simp only [cub, Complex.add_re, Complex.mul_re, pow_succ, pow_zero, one_mul,
    Complex.mul_im, ← he] at hf
  nlinarith [mul_pos hl (sq_pos_of_ne_zero hi)]

theorem critIter_add (lam : ℂ) (m n : ℕ) :
    critIter (m + n) lam = (cub lam)^[n] (critIter m lam) := by
  rw [add_comm, critIter, Function.iterate_add_apply]; rfl

theorem IsParamComp.frequently_notMem_rhp (h : IsParamComp U) (hf : lam ∈ frontier U)
    (hl : 0 < lam.re) (hn : lam ∉ postfixed) : ∃ᶠ n in atTop, critIter n lam ∉ rhp := by
  by_contra hno
  rw [not_frequently] at hno
  push Not at hno
  obtain ⟨N, hN⟩ := eventually_atTop.1 hno
  have hb := h.norm_le_two hf
  have hcore : ∀ n ≥ N, critIter n lam ∈ rightCore lam := fun n h' =>
    ⟨h.norm_critIter_lower hf (by linarith) n,
      (h.norm_critIter_le (frontier_subset_closure hf) n).trans (by linarith),
      (show 0 < (critIter n lam).re from hN n h').le, by
        rw [← critIter_succ]; exact (show 0 < (critIter (n + 1) lam).re from hN _ (by omega)).le⟩
  have hfix : critIter N lam = betaPt lam := by
    by_contra hne
    have ho : IsOpen ({critIter N lam}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
    obtain ⟨m, hm⟩ := eventually_iterate_invBranch_mem hl ho
      (show betaPt lam ≠ critIter N lam from fun h => hne h.symm)
      (rightCore_compact lam) (rightCore_subset hl)
    have he : ∀ j : ℕ, (invBranch lam)^[j] (critIter (N + j) lam) = critIter N lam := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [← Nat.add_assoc, critIter_succ, Function.iterate_succ_apply,
          invBranch_cub hl (hN _ (by omega)) (by rw [← critIter_succ]; exact hN _ (by omega)), ih]
    exact hm.self_of_nhds m le_rfl _ (hcore (N + m) (by omega)) (he m)
  exact hn ⟨N, by rw [critIter_succ, hfix, cub_betaPt hl]⟩

theorem IsParamComp.subseq_in_room (h : IsParamComp U) (hf : lam ∈ frontier U)
    (hl : 0 < lam.re) (hn : lam ∉ postfixed) (m k : ℕ) :
    ∃ z ∈ room lam k, ∃ p : ℕ → ℕ, StrictMono p ∧
      Tendsto (fun j => (cub lam)^[p j] (critIter m lam)) atTop (𝓝 z) := by
  have hb := h.norm_le_two hf
  let B := {z : ℂ | ‖z‖ ≤ 4 ∧ 1 / 64 ≤ ‖(cub lam)^[k] z‖ ∧ ‖(cub lam)^[k] z‖ ≤ 4 ∧
    ‖cub lam ((cub lam)^[k] z)‖ ≤ 4 ∧ ((cub lam)^[k] z).re ≤ 0}
  have hc := (continuous_cub lam).iterate k
  have hB : IsCompact B := isCompact_iff_isClosed_bounded.2
    ⟨(isClosed_le continuous_norm continuous_const).inter
      ((isClosed_le continuous_const hc.norm).inter
        ((isClosed_le hc.norm continuous_const).inter
          ((isClosed_le ((continuous_cub lam).comp hc).norm continuous_const).inter
            (isClosed_le (Complex.continuous_re.comp hc) continuous_const)))),
      isBounded_iff_forall_norm_le.2 ⟨4, fun _ h => h.1⟩⟩
  have hfreq : ∃ᶠ j in atTop, (cub lam)^[j] (critIter m lam) ∈ B := by
    have h4 : ∀ i, ‖critIter i lam‖ ≤ 4 := fun i =>
      (h.norm_critIter_le (frontier_subset_closure hf) i).trans (by linarith)
    refine frequently_atTop.2 fun j => ?_
    obtain ⟨n, hnj, hnr⟩ := frequently_atTop.1 (h.frequently_notMem_rhp hf hl hn) (m + j + k)
    refine ⟨n - m - k, by omega, ?_⟩
    unfold B
    rw [mem_ofPred_eq, ← critIter_add, ← critIter_add,
      show m + (n - m - k) + k = n by omega, ← critIter_succ]
    exact ⟨h4 _, h.norm_critIter_lower hf (by linarith) _, h4 _, h4 _, le_of_not_gt hnr⟩
  obtain ⟨z, ⟨-, hz0, h1, h2, h3⟩, p, hp, ht⟩ := hB.isSeqCompact.subseq_of_frequently_in hfreq
  refine ⟨z, ?_, p, hp, ht⟩
  have h4 : 4 < outR lam := by unfold outR; linarith [norm_nonneg lam]
  have hz : (cub lam)^[k] z ≠ 0 := by intro he; rw [he] at hz0; norm_num at hz0
  exact by_contra fun hno => h3.not_gt (mem_rhp_of_notMem_slit hl hz hno
    (h1.trans_lt h4) (h2.trans_lt h4))

theorem IsParamComp.crit_mem_room_of_not_postfixed (h : IsParamComp U) (hf : lam ∈ frontier U)
    (hl : 0 < lam.re) (hn : lam ∉ postfixed) (n : ℕ) : crit lam ∈ room lam n := by
  obtain ⟨z, hz, p, hp, ht⟩ := h.subseq_in_room hf hl hn 0 n
  obtain ⟨j, hj⟩ := (ht.eventually ((isOpen_room lam n).mem_nhds hz)).exists
  exact room_anti lam (by omega : n ≤ p j + n) ((critIter_mem_room_iff lam (p j) n).1 hj)

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## Pullback components close to the positive radius
-/

section

open Set Metric Filter Topology ComplexConjugate

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

variable {lam x y w ζ : ℂ} {U : Set ℂ} {Ψ Θ : ℂ → ℂ} {k : ℕ}

theorem nonreal_mem_room (hl : 0 < lam.re) (hx : x ∈ ball (0 : ℂ) (rad lam))
    (hi : (x ^ 2 ^ k).im ≠ 0) : psi lam x ∈ room lam k := by
  have hn := ne_zero_of_re_pos hl
  rw [room, mem_preimage, (isInvCoord_psi hn).iterate (rad_le_one hn) hx k]
  by_contra hno
  have he := norm_eq_of_notMem_slit hl (pow_pow_mem_ball two_ne_zero (rad_le_one hn) hx k) hno
  exact hi (by rw [he, Complex.ofReal_im])

theorem nonreal_of_mem_room_one (hl : 0 < lam.re) (hx : x ∈ ball (0 : ℂ) (rad lam))
    (h : psi lam x ∈ room lam 1) : x.im ≠ 0 := by
  intro hi
  have hn := ne_zero_of_re_pos hl
  have h1 : cub lam (psi lam x) ∈ slit lam := h
  rw [(isInvCoord_psi hn).conj _ hx] at h1
  have h2 := sq_mem_ball (rad_le_one hn) hx
  have he : x ^ 2 = ((x.re ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, (Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2 hi))]
  rw [he] at h1 h2
  rw [mem_ball_zero_iff, Complex.norm_of_nonneg (sq_nonneg _)] at h2
  exact slit_subset hl h1 (psi_mem_cut hl (sq_nonneg _) h2)

theorem im_sign_pow (hx : x.im ≠ 0) (h : ∀ j < k, 0 < (x ^ 2 ^ j).re) :
    (x ^ 2 ^ k).im ≠ 0 ∧ digit (x ^ 2 ^ k) = digit x := by
  induction k with
  | zero => simp [hx]
  | succ k ih =>
    obtain ⟨hi, hd⟩ := ih (fun j hj => h j (by omega))
    have hp := h k (by omega)
    have he : (x ^ 2 ^ (k + 1)).im = (2 * (x ^ 2 ^ k).re) * (x ^ 2 ^ k).im := by
      rw [pow_succ, pow_mul, sq, Complex.mul_im]; ring
    have hh := mul_pos two_pos hp
    exact ⟨he.symm ▸ mul_ne_zero hh.ne' hi, by rw [← hd]; simp [digit, he,
      mul_pos_iff_of_pos_left hh]⟩

theorem exists_radius_re_pos (k : ℕ) : ∃ δ > 0,
    ∀ z ∈ ball (1 : ℂ) δ, ∀ j < k, 0 < (z ^ 2 ^ j).re := by
  have he : ∀ᶠ z : ℂ in 𝓝 1, ∀ j ∈ Finset.range k, 0 < (z ^ 2 ^ j).re := by
    refine (Filter.eventually_all_finset _).2 fun j _ => ?_
    exact (isOpen_lt
      continuous_const (by fun_prop : Continuous fun z : ℂ => (z ^ 2 ^ j).re)).mem_nhds
      (by simp)
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 he
  exact ⟨δ, hδ, fun z hz j hj => hb hz j (Finset.mem_range.2 hj)⟩

theorem same_cell_near_one (hl : 0 < lam.re) {δ : ℝ}
    (hd : ∀ z ∈ ball (1 : ℂ) δ, ∀ j < k, 0 < (z ^ 2 ^ j).re)
    (hx : x ∈ ball (0 : ℂ) (rad lam)) (hy : y ∈ ball (0 : ℂ) (rad lam))
    (hx' : x ∈ ball (1 : ℂ) δ) (hy' : y ∈ ball (1 : ℂ) δ) (hi : x.im ≠ 0) (hi' : y.im ≠ 0)
    (he : digit x = digit y) : psi lam y ∈ cell lam k (psi lam x) := by
  let H := if 0 < x.im then {z : ℂ | 0 < z.im} else {z : ℂ | z.im < 0}
  have hH : Convex ℝ H ∧ x ∈ H ∧ y ∈ H ∧ ∀ z ∈ H, z.im ≠ 0 := by
    have hxy : 0 < x.im ↔ 0 < y.im := by simpa [digit] using he
    unfold H
    split
    next h => exact ⟨convex_halfSpace_im_gt _, h, hxy.1 h, fun z hz =>
      (show 0 < z.im from hz).ne'⟩
    next h => exact ⟨convex_halfSpace_im_lt _, (not_lt.1 h).lt_of_ne hi,
      (not_lt.1 (mt hxy.2 h)).lt_of_ne hi', fun z hz => (show z.im < 0 from hz).ne⟩
  have hc := (((convex_ball (0 : ℂ) (rad lam)).inter (convex_ball 1 δ)).inter hH.1).isPreconnected
  have hpc := hc.image (psi lam) ((isInvCoord_psi (ne_zero_of_re_pos hl)).diff.continuousOn.mono
    (inter_subset_left.trans inter_subset_left))
  refine hpc.subset_connectedComponentIn ⟨x, ⟨⟨hx, hx'⟩, hH.2.1⟩, rfl⟩ ?_
    ⟨y, ⟨⟨hy, hy'⟩, hH.2.2.1⟩, rfl⟩
  rintro _ ⟨z, ⟨⟨hz, hz'⟩, hzH⟩, rfl⟩
  exact nonreal_mem_room hl hz (im_sign_pow (hH.2.2.2 z hzH) (hd _ hz')).1

theorem markers_near_one {δ : ℝ} (hδ : 0 < δ) :
    ∃ v ∈ ball (0 : ℂ) 1, v ∈ ball (1 : ℂ) δ ∧ 0 < v.im := by
  let t := min (δ / 4) (1 / 4)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have h1 : t ≤ 1 / 4 := min_le_right _ _
  have h2 : t ≤ δ / 4 := min_le_left _ _
  let v : ℂ := ⟨1 - t, t⟩
  refine ⟨v, ?_, ?_, ht⟩
  · rw [mem_ball_zero_iff]
    have he := Complex.sq_norm v
    rw [Complex.normSq_apply] at he
    change ‖v‖ ^ 2 = (1 - t) * (1 - t) + t * t at he
    nlinarith [mul_pos ht (by linarith : 0 < 1 - t)]
  · rw [mem_ball, dist_eq_norm]
    have he := Complex.sq_norm (v - 1)
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im] at he
    change ‖v - 1‖ ^ 2 = (1 - t - 1) * (1 - t - 1) + (t - 0) * (t - 0) at he
    nlinarith [sq_pos_of_pos ht]

theorem eventually_room_iter {j : ℕ} (h : critIter j lam ∈ room lam k) :
    ∀ᶠ μ in 𝓝 lam, critIter j μ ∈ room μ k :=
  ((isOpen_room_pairs k).preimage (continuous_id.prodMk
    (differentiable_critIter j).continuous)).mem_nhds h

theorem IsParam.same_cell_tail (h : IsParam U Ψ Θ) (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hw : lam ∈ clusterAt Ψ ζ) (hl : 0 < lam.re) (hn : lam ∉ postfixed) {d : ℕ}
    (hd : (ζ ^ 2) ^ 2 ^ (d + 1) = 1) (k n : ℕ) :
    critIter (d + 1 + n) lam ∈ cell lam k (critIter (d + 1) lam) := by
  have hf := h.clusterAt_subset_frontier hζ hw
  have hb := h.comp.norm_le_two hf
  have hall := h.comp.crit_mem_room_of_not_postfixed hf hl hn
  have hi : ∀ i j, critIter i lam ∈ room lam j :=
    fun i j => (critIter_mem_room_iff _ _ _).2 (hall _)
  by_contra hno
  have hev := eventually_notMem_cell hl (by linarith) k (hall _)
    (differentiable_critIter _).continuous.continuousAt
    (differentiable_critIter _).continuous.continuousAt (hi (d + 1) k) (hi (d + 1 + n) k) hno
  obtain ⟨δ, hδ, hδ'⟩ := exists_radius_re_pos k
  obtain ⟨r, hr, hr'⟩ := exists_radius_re_pos n
  let X := fun v : ℂ => (v ^ 2) ^ 2 ^ (d + 1)
  have ht : Tendsto X (𝓝 ζ) (𝓝 1) := by
    rw [← hd]; exact (by unfold X; fun_prop : Continuous X).tendsto _
  have ht' : Tendsto (fun w => X w ^ 2 ^ n) (𝓝 ζ) (𝓝 1) := by simpa using ht.pow (2 ^ n)
  have hz : ζ ≠ 0 := by rintro rfl; simp at hζ
  obtain ⟨w, hw1, ⟨hw0, hδ1, hr1, hδ2⟩, hμ, hm, hno'⟩ := exists_in_cluster_neighbourhood hw
    (Eventually.and (isOpen_ne.mem_nhds hz) ((ht.eventually (ball_mem_nhds _ hδ)).and
      ((ht.eventually (ball_mem_nhds _ hr)).and (ht'.eventually (ball_mem_nhds _ hδ)))))
    (Eventually.and (isOpen_rhp.mem_nhds hl) ((eventually_room_iter (hi (d + 1) 1)).and hev))
  obtain ⟨h1, h2⟩ := h.critIter_eq_psi hw1 hw0 d
  rw [h2] at hm
  have hIm := nonreal_of_mem_room_one hμ h1 hm
  have hs := im_sign_pow hIm (hr' _ hr1)
  have hrw := rad_le_one (ne_zero_of_re_pos hμ)
  apply hno'
  rw [critIter_add _ (d + 1) n, h2, (isInvCoord_psi (ne_zero_of_re_pos hμ)).iterate hrw h1 n]
  exact same_cell_near_one hμ hδ' h1 (pow_pow_mem_ball two_ne_zero hrw h1 n)
    hδ1 hδ2 hIm hs.1 hs.2.symm

theorem IsParam.basin_meets_tail (h : IsParam U Ψ Θ) (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hw : lam ∈ clusterAt Ψ ζ) (hl : 0 < lam.re) (hn : lam ∉ postfixed) {d : ℕ}
    (hd : (ζ ^ 2) ^ 2 ^ (d + 1) = 1) (k : ℕ) :
    (cell lam k (critIter (d + 1) lam) ∩ basin lam).Nonempty := by
  have hf := h.clusterAt_subset_frontier hζ hw
  have hb := h.comp.norm_le_two hf
  have hall := h.comp.crit_mem_room_of_not_postfixed hf hl hn
  have hi : ∀ j, critIter (d + 1) lam ∈ room lam j := fun j =>
    (critIter_mem_room_iff _ _ _).2 (hall _)
  have hn0 := ne_zero_of_re_pos hl
  have hrad : rad lam = 1 := (rad_le_one hn0).antisymm (le_of_not_gt fun ht =>
    h.comp.frontier_notMem hf ((rad_lt_one_iff hn0).1 ht))
  obtain ⟨δ, hδ, hδ'⟩ := exists_radius_re_pos k
  by_contra hno
  have hmarker : ∀ v ∈ ball (0 : ℂ) 1, v ∈ ball (1 : ℂ) δ → v.im ≠ 0 →
      ∀ᶠ μ in 𝓝 lam, v ∈ ball (0 : ℂ) (rad μ) ∧
        psi μ v ∉ cell μ k (critIter (d + 1) μ) := by
    intro v hv hv' hvi
    have hvr : v ∈ ball (0 : ℂ) (rad lam) := by rwa [hrad]
    have hvc : ContinuousAt (fun μ => psi μ v) lam :=
      (differentiableAt_psi_param hn0 (mem_ball_zero_iff.1 hvr)).continuousAt
    have hroom := nonreal_mem_room hl hvr (im_sign_pow hvi (hδ' _ hv')).1
    have hnb : psi lam v ∉ cell lam k (critIter (d + 1) lam) := fun he => hno
      ⟨_, he, (isInvCoord_psi hn0).mem_basin (rad_le_one hn0) (rad_pos hn0) hvr⟩
    have hne := eventually_notMem_cell hl (by linarith) k (hall _)
      (differentiable_critIter _).continuous.continuousAt hvc (hi k) hroom hnb
    filter_upwards [eventually_lt_rad hn0 (mem_ball_zero_iff.1 hvr), hne]
      with μ h1 h2 using ⟨mem_ball_zero_iff.2 h1, h2⟩
  obtain ⟨v, hv, hv', hvi⟩ := markers_near_one hδ
  have hm1 := hmarker v hv hv' hvi.ne'
  have hvi' : (conj v).im < 0 := by simpa using hvi
  have hvc : conj v ∈ ball (1 : ℂ) δ := by
    rw [mem_ball, dist_eq_norm, ← map_one (conj : ℂ →+* ℂ), ← map_sub, RCLike.norm_conj]
    rwa [mem_ball, dist_eq_norm] at hv'
  have hm2 := hmarker (conj v) (by simpa using hv) hvc hvi'.ne
  have hz : ζ ≠ 0 := by rintro rfl; simp at hζ
  have ht : Tendsto (fun v : ℂ => (v ^ 2) ^ 2 ^ (d + 1)) (𝓝 ζ) (𝓝 1) := by
    rw [← hd]; exact (by fun_prop : Continuous (fun v : ℂ => (v ^ 2) ^ 2 ^ (d + 1))).tendsto _
  obtain ⟨w, hw1, ⟨hw0, hδ1⟩, hμ, hm, ⟨ha, hb'⟩, hc, he⟩ := exists_in_cluster_neighbourhood hw
    (Eventually.and (isOpen_ne.mem_nhds hz) (ht.eventually (ball_mem_nhds _ hδ)))
    (Eventually.and (isOpen_rhp.mem_nhds hl) ((eventually_room_iter (hi 1)).and (hm1.and hm2)))
  obtain ⟨h1, h2⟩ := h.critIter_eq_psi hw1 hw0 d
  rw [h2] at hm hb' he
  have hIm := nonreal_of_mem_room_one hμ h1 hm
  rcases hIm.lt_or_gt with hneg | hpos
  · exact he (same_cell_near_one hμ hδ' h1 hc hδ1 hvc hIm hvi'.ne
      ((digit_false.2 hneg.le).trans (digit_false.2 hvi'.le).symm))
  · exact hb' (same_cell_near_one hμ hδ' h1 ha hδ1 hv' hIm hvi.ne'
      ((digit_iff.2 hpos).trans (digit_iff.2 hvi).symm))

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## Landing at nonzero dyadic critical angles
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

variable {lam x y ζ : ℂ} {U : Set ℂ} {Ψ Θ : ℂ → ℂ}

theorem iterate_mem_cell {k n : ℕ} (h : y ∈ cell lam (k + n) x) :
    (cub lam)^[n] y ∈ cell lam k ((cub lam)^[n] x) := by
  induction n generalizing x y with
  | zero => exact h
  | succ n ih =>
    rw [← Nat.add_assoc] at h
    rw [Function.iterate_succ_apply (cub lam) n y, Function.iterate_succ_apply (cub lam) n x]
    exact ih (cub_mem_cell h)

theorem digit_ne_sq_of_negative (hx : x.re < 0) (hi : x.im ≠ 0) : digit x ≠ digit (x ^ 2) := by
  have he : (x ^ 2).im = 2 * x.re * x.im := by rw [sq, Complex.mul_im]; ring
  intro h
  have hh : 0 < x.im ↔ 0 < 2 * x.re * x.im := by simpa [digit, he] using h
  rcases hi.lt_or_gt with hlt | hgt
  · exact hlt.not_ge (hh.mpr (mul_pos_of_neg_of_neg (by linarith) hlt)).le
  · exact (mul_neg_of_neg_of_pos (by linarith : 2 * x.re < 0) hgt).not_ge (hh.mp hgt).le

theorem IsParam.minus_one_separated (h : IsParam U Ψ Θ) (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hw : lam ∈ clusterAt Ψ ζ) (hl : 0 < lam.re) {d : ℕ} (hd : (ζ ^ 2) ^ 2 ^ d = -1) :
    critIter d lam ∉ cell lam 1 (critIter (d + 1) lam) := by
  intro hm
  have hn : ζ ≠ 0 := by rintro rfl; simp at hζ
  have hev : ∀ᶠ w : ℂ in 𝓝 ζ, ((w ^ 2) ^ 2 ^ d).re < 0 :=
    (isOpen_lt
      (by fun_prop : Continuous fun w : ℂ => ((w ^ 2) ^ 2 ^ d).re) continuous_const).mem_nhds
      (by simp [hd])
  have hc := eventually_mem_cell_of_continuousAt
    (differentiable_critIter _).continuous.continuousAt
    (differentiable_critIter _).continuous.continuousAt hm
  obtain ⟨w, hw1, ⟨hw0, hwneg⟩, hμ, hm'⟩ := exists_in_cluster_neighbourhood hw
    (Eventually.and (isOpen_ne.mem_nhds hn) hev) (Eventually.and (isOpen_rhp.mem_nhds hl) hc)
  obtain ⟨hv, he⟩ := h.critIter_eq_psi hw1 hw0 d
  have hv' : psi (Ψ w) ((w ^ 2) ^ 2 ^ (d + 1)) ∈ room (Ψ w) 1 := by
    rw [← he]; exact cell_left hm'
  have hi := nonreal_of_mem_room_one hμ hv hv'
  have hsq : (w ^ 2) ^ 2 ^ (d + 1) = ((w ^ 2) ^ 2 ^ d) ^ 2 := by rw [pow_succ (2 : ℕ), pow_mul]
  have hj : ((w ^ 2) ^ 2 ^ d).im ≠ 0 := by
    intro h0
    rw [hsq, sq, Complex.mul_im, h0] at hi; simp at hi
  obtain ⟨u, hu, hui, hud, hum⟩ := h.exists_rep_in_cell hw1 hw0 d (cell_subset _ _ _ hm') hj
  have h1 := cell_trans hm' hum
  rw [he] at h1
  have h2 := digit_eq_of_mem_cell hμ hv hu hi hui h1
  rw [hud, hsq] at h2
  exact digit_ne_sq_of_negative hwneg hj h2.symm

theorem IsParam.postfixed_of_minus_one (h : IsParam U Ψ Θ) (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hw : lam ∈ clusterAt Ψ ζ) (hl : 0 < lam.re) {d : ℕ} (hd : (ζ ^ 2) ^ 2 ^ d = -1) :
    lam ∈ postfixed := by
  by_contra hn
  have hf := h.clusterAt_subset_frontier hζ hw
  have h1 : (ζ ^ 2) ^ 2 ^ (d + 1) = 1 := by rw [pow_succ (2 : ℕ), pow_mul, hd]; norm_num
  have ht := h.same_cell_tail hζ hw hl hn h1
  have hcrit : CubicParameterJordanBoundary.crit lam ∉ cell lam (d + 1) (critIter (d + 1) lam) := by
    intro hh
    rw [Nat.add_comm d 1] at hh
    have h2 := iterate_mem_cell (k := 1) (n := d) hh
    rw [Nat.add_comm 1 d, ← critIter_add] at h2
    exact h.minus_one_separated hζ hw hl hd (cell_trans (ht 1 d) h2)
  obtain ⟨z, hz, p, hp, hlim⟩ := h.comp.subseq_in_room hf hl hn (d + 1) d
  have horb : ∀ k n, (cub lam)^[n] (critIter (d + 1) lam) ∈ cell lam k (critIter (d + 1) lam) :=
    fun k n => by rw [← critIter_add]; exact ht k n
  have hzc : z ∈ cell lam d (critIter (d + 1) lam) :=
    component_closure_inter (isOpen_room lam d) ⟨mem_closure_of_tendsto hlim
      (Eventually.of_forall fun j => horb d (p j)), hz⟩
  have hfix := cell_inverse_fixed hl ((h.comp.norm_le_two hf).trans (by norm_num)) (horb (d + 1))
    hcrit (h.basin_meets_tail hζ hw hl hn h1 d) hp.tendsto_atTop hzc hlim
  exact hn ⟨d + 1, (critIter_succ _ _).trans hfix⟩

theorem IsParam.dyadic (h : IsParam U Ψ Θ) (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (h1 : ζ ^ 2 ≠ 1) {m : ℕ} (hm : (ζ ^ 2) ^ 2 ^ m = 1) : (clusterAt Ψ ζ).Finite := by
  have hex : ∃ d : ℕ, (ζ ^ 2) ^ 2 ^ d = -1 := by
    induction m with
    | zero => simp [h1] at hm
    | succ m ih =>
      rw [pow_succ (2 : ℕ), pow_mul] at hm
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hm.trans (one_pow 2).symm) with h' | h'
      · exact ih h'
      · exact ⟨m, h'⟩
  obtain ⟨d, hd⟩ := hex
  exact h.finite_clusterAt_of_postfixed hζ
    (fun _ hw hl => h.postfixed_of_minus_one hζ hw hl hd)
    (fun _ hw hl => h.negate.postfixed_of_minus_one hζ hw hl hd)

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end
