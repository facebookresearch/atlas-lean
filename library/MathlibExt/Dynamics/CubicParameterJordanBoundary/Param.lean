/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.CubicParameterJordanBoundary.CriticalCoordinate
public import MathlibExt.Dynamics.CubicParameterJordanBoundary.Degree
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic
import MathlibExt.Analysis.Complex.InjectiveHolomorphic

/-!
# The parameter domain and its uniformization
-/

@[expose] public section

/-!
## Topology of the components of the parameter set
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

/- The product formula gives the modulus of the Boettcher coordinate at every point of the disc
at which it applies. -/
theorem IsInvCoord.norm_phiZero {lam : ℂ} (hlam : lam ≠ 0) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1)
    {ψ : ℂ → ℂ} (h : IsInvCoord lam r ψ) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) r)
    (hm : ψ ζ ∈ nearZero lam) : ‖phiZero lam (ψ ζ)‖ = ‖ζ‖ := by
  have hζ1 : ‖ζ‖ < 1 := by rw [mem_ball_zero_iff] at hζ; exact hζ.trans_le hr
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hζ1).comp
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).eventually (h.phiZero_comp hlam hr0)).exists
  simp only [Function.comp] at hn
  have hit : ∀ m : ℕ, lam * (cub lam)^[m] (ψ ζ) = (bMap 2 hZero lam)^[m] (lam * ψ ζ) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, bMap_hZero]
      rw [ih]; exact (isBDomain_zero.inv _).iterate m hm
  rw [← h.iterate hr hζ n, phiZero, hit, isBDomain_zero.bCoord_iterate hm] at hn
  have h2 := congrArg norm hn
  rw [norm_pow, norm_pow] at h2
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (pow_pos two_pos n).ne').1 h2

/- The parameter set is closed in the set of parameters whose free critical point lies in the
basin of `0`. -/
theorem mem_paramSet_of_mem_closure {lam : ℂ} (hc : lam ∈ closure paramSet)
    (hb : crit lam ∈ basin lam) : lam ∈ paramSet := by
  by_contra hp
  have hlam : lam ≠ 0 := by rintro rfl; exact hp zero_mem_paramSet
  have hne : (𝓝[paramSet] lam).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hc
  have hq := tendsto_norm_critQ hlam hp
  have hv : critVal lam ∈ basin lam := cub_mem_basin_iff.2 hb
  -- an iterate of the critical value close to `0`
  have hε : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ nearZero lam ∧ ‖lam * z‖ * Real.exp 1 < 1 / 2 := by
    have hc : Continuous fun z : ℂ => ‖lam * z‖ * Real.exp 1 := by fun_prop
    have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖lam * z‖ * Real.exp 1 < 1 / 2 :=
      hc.continuousAt.eventually (gt_mem_nhds (by simp))
    filter_upwards [(isOpen_nearZero lam).mem_nhds (zero_mem_nearZero hlam), h2] with z a b
    exact ⟨a, b⟩
  obtain ⟨n, hn1, hn2⟩ := (hv.eventually hε).exists
  have hcv : Continuous critVal := by
    have : critVal = fun lam => 4 * lam ^ 3 / 27 := funext critVal_eq
    rw [this]; fun_prop
  have hvc : Continuous fun μ : ℂ => (μ, (cub μ)^[n] (critVal μ)) :=
    continuous_id.prodMk
      ((differentiable_uncurry_iterate n).continuous.comp (continuous_id.prodMk hcv))
  have h1 : ∀ᶠ μ in 𝓝 lam, (μ, (cub μ)^[n] (critVal μ)) ∈ nearPairs :=
    hvc.continuousAt.eventually (isOpen_nearPairs.mem_nhds hn1)
  have h2 : ∀ᶠ μ in 𝓝 lam, ‖μ * (cub μ)^[n] (critVal μ)‖ * Real.exp 1 < 1 / 2 := by
    have hc : Continuous fun μ : ℂ => ‖μ * (cub μ)^[n] (critVal μ)‖ * Real.exp 1 :=
      ((continuous_fst.mul continuous_snd).comp hvc).norm.mul continuous_const
    exact hc.continuousAt.eventually (gt_mem_nhds hn2)
  have h3 : ∀ᶠ μ in 𝓝[paramSet] lam, ‖critQ μ‖ ^ 2 ^ n ≤ 1 / 2 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2,
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds hlam)] with μ a b c d
    obtain ⟨-, e1, e2, -⟩ := critQ_spec d ((rad_lt_one_iff d).2 a)
    have hψ := isInvCoord_psi d
    have hit := hψ.iterate (rad_le_one d) e1 n
    rw [e2] at hit
    have hmem := pow_pow_mem_ball two_ne_zero (rad_le_one d) e1 n
    have h4 := hψ.norm_phiZero d (rad_pos d) (rad_le_one d) hmem (by rw [← hit]; exact b)
    rw [← hit, norm_pow] at h4
    rw [← h4]
    exact (isBDomain_zero.norm_bCoord_le b).trans c.le
  have h4 := le_of_tendsto (hq.pow (2 ^ n)) h3
  rw [one_pow] at h4
  norm_num at h4

/- A component of the parameter set. -/
structure IsParamComp (U : Set ℂ) : Prop where
  isOpen : IsOpen U
  nonempty : U.Nonempty
  isPreconnected : IsPreconnected U
  subset : U ⊆ paramSet
  maximal : ∀ x ∈ closure U, x ∈ paramSet → x ∈ U

theorem isParamComp_connectedComponentIn {lam : ℂ} (h : lam ∈ paramSet) :
    IsParamComp (connectedComponentIn paramSet lam) where
  isOpen := isOpen_paramSet.connectedComponentIn
  nonempty := ⟨lam, mem_connectedComponentIn h⟩
  isPreconnected := isPreconnected_connectedComponentIn
  subset := connectedComponentIn_subset _ _
  maximal := fun x hx hxp => by
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hx _ (isOpen_paramSet.connectedComponentIn (x := x))
      (mem_connectedComponentIn hxp)
    rw [connectedComponentIn_eq hy2, ← connectedComponentIn_eq hy1]
    exact mem_connectedComponentIn hxp

namespace IsParamComp

variable {U : Set ℂ}

theorem isBounded (h : IsParamComp U) : Bornology.IsBounded U :=
  isBounded_ball.subset (h.subset.trans paramSet_subset)

theorem frontier_notMem (h : IsParamComp U) {x : ℂ} (hx : x ∈ frontier U) : x ∉ paramSet :=
  fun hp => by
    rw [h.isOpen.frontier_eq] at hx
    exact hx.2 (h.maximal x hx.1 hp)

end IsParamComp

def NoIslands (U : Set ℂ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K.Nonempty → K ⊆ Uᶜ → IsOpen (U ∪ K) → False

theorem NoIslands.isConnected_compl {U : Set ℂ} (h : NoIslands U) (ho : IsOpen U) :
    IsConnected (((↑) : ℂ → OnePoint ℂ) '' U)ᶜ := by
  refine ⟨⟨OnePoint.infty, by simp⟩, ?_⟩
  rw [isPreconnected_closed_iff]
  -- it is enough to exclude a compact piece
  have key : ∀ A B : Set (OnePoint ℂ), IsClosed A → IsClosed B →
      (((↑) : ℂ → OnePoint ℂ) '' U)ᶜ ⊆ A ∪ B → OnePoint.infty ∈ A →
      ((((↑) : ℂ → OnePoint ℂ) '' U)ᶜ ∩ B).Nonempty →
      ((((↑) : ℂ → OnePoint ℂ) '' U)ᶜ ∩ (A ∩ B)).Nonempty := by
    intro A B hA hB hAB hiA hBne
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    have hCc : IsClosed (((↑) : ℂ → OnePoint ℂ) '' U)ᶜ :=
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ ho).isClosed_compl
    set K : Set ℂ := ((↑) : ℂ → OnePoint ℂ) ⁻¹' ((((↑) : ℂ → OnePoint ℂ) '' U)ᶜ ∩ B) with hK
    set A' : Set ℂ := ((↑) : ℂ → OnePoint ℂ) ⁻¹' ((((↑) : ℂ → OnePoint ℂ) '' U)ᶜ ∩ A) with hA'
    have hinf : OnePoint.infty ∉ (((↑) : ℂ → OnePoint ℂ) '' U)ᶜ ∩ B := fun hx => by
      have : OnePoint.infty ∈ (((↑) : ℂ → OnePoint ℂ) '' U)ᶜ ∩ (A ∩ B) := ⟨hx.1, hiA, hx.2⟩
      rw [hcon] at this; exact this
    have hrange : (((↑) : ℂ → OnePoint ℂ) '' U)ᶜ ∩ B ⊆ range ((↑) : ℂ → OnePoint ℂ) := by
      intro x hx
      rcases OnePoint.ne_infty_iff_exists.1 (fun h0 => hinf (h0 ▸ hx)) with ⟨y, rfl⟩
      exact ⟨y, rfl⟩
    have hKc : IsCompact K :=
      OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' ((hCc.inter hB).isCompact) hrange
    have hA'c : IsClosed A' := (hCc.inter hA).preimage OnePoint.continuous_coe
    have hmemU : ∀ x : ℂ, (x : OnePoint ℂ) ∈ (((↑) : ℂ → OnePoint ℂ) '' U)ᶜ ↔ x ∉ U := fun x => by
      simp
    have hUK : U ∪ K = A'ᶜ := by
      ext x
      constructor
      · rintro (hx | hx) hx'
        · exact ((hmemU x).1 hx'.1) hx
        · have : (x : OnePoint ℂ) ∈ (((↑) : ℂ → OnePoint ℂ) '' U)ᶜ ∩ (A ∩ B) :=
            ⟨hx.1, hx'.2, hx.2⟩
          rw [hcon] at this; exact this
      · intro hx
        by_cases hxU : x ∈ U
        · exact Or.inl hxU
        · have h1 := (hmemU x).2 hxU
          rcases hAB h1 with h2 | h2
          · exact absurd ⟨h1, h2⟩ hx
          · exact Or.inr ⟨h1, h2⟩
    have hKU : ∀ x ∈ K, x ∉ U := fun x hx => (hmemU x).1 hx.1
    have hUKo : IsOpen (U ∪ K) := hUK ▸ hA'c.isOpen_compl
    have hKne : K.Nonempty := by
      obtain ⟨x, hx⟩ := hBne
      obtain ⟨y, rfl⟩ := hrange hx
      exact ⟨y, hx⟩
    exact h K hKc hKne (fun x hx => hKU x hx) hUKo
  intro A B hA hB hAB hAne hBne
  rcases hAB (by simp : OnePoint.infty ∈ (((↑) : ℂ → OnePoint ℂ) '' U)ᶜ) with hi | hi
  · exact key A B hA hB hAB hi hBne
  · rw [inter_comm A B]
    exact key B A hB hA (by rwa [union_comm]) hi hAne

namespace IsParamComp

variable {U : Set ℂ}

/- The complement of a component in the sphere is connected. -/
theorem isConnected_compl (h : IsParamComp U) : IsConnected (((↑) : ℂ → OnePoint ℂ) '' U)ᶜ := by
  refine NoIslands.isConnected_compl ?_ h.isOpen
  · intro K hKc hKne hKU' hUKo
    have hKU : ∀ x ∈ K, x ∉ U := fun _ hx => hKU' hx
    -- a point of `K` in the closure of `U`
    obtain ⟨x, hxK, hxU⟩ : ∃ x ∈ K, x ∈ closure U := by
      by_contra hno
      push Not at hno
      have hKo : IsOpen K := by
        have : K = (U ∪ K) ∩ (closure U)ᶜ := by
          ext y
          constructor
          · exact fun hy => ⟨Or.inr hy, hno y hy⟩
          · rintro ⟨hy | hy, hy'⟩
            · exact absurd (subset_closure hy) hy'
            · exact hy
        rw [this]; exact hUKo.inter isClosed_closure.isOpen_compl
      have huniv := IsClopen.eq_univ ⟨hKc.isClosed, hKo⟩ hKne
      exact noncompact_univ ℂ (huniv ▸ hKc)
    refine h.frontier_notMem (h.isOpen.frontier_eq ▸ ⟨hxU, hKU x hxK⟩)
      (mem_paramSet_of_mem_closure (closure_mono h.subset hxU) ?_)
    -- the maximum principle near `K`
    obtain ⟨O, hO, hKO, hOU, hOc⟩ := exists_open_between_and_isCompact_closure hKc hUKo
      subset_union_right
    have hfr : frontier O ⊆ U := fun y hy => by
      rcases hOU (frontier_subset_closure hy) with h1 | h1
      · exact h1
      · rw [hO.frontier_eq] at hy; exact absurd (hKO h1) hy.2
    obtain ⟨R, hR⟩ := hOc.isBounded.exists_norm_le
    set η : ℝ := 1 / (4 * (|R| + 2)) with hη
    have hη0 : 0 < η := by positivity
    have hη2 : η < 1 / 2 := by
      rw [hη, div_lt_div_iff₀ (by positivity) two_pos]; linarith [abs_nonneg R]
    have hηt : ∀ y ∈ closure O, ∀ z : ℂ, ‖z‖ ≤ η → (y, z) ∈ trap := fun y hy z hz => by
      refine ⟨hz.trans_lt hη2, ?_⟩
      have h1 : ‖y‖ ≤ |R| := (hR y hy).trans (le_abs_self R)
      calc ‖y‖ * ‖z‖ ≤ |R| * η := by gcongr
        _ < 1 / 4 := by
          rw [hη, mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith [abs_nonneg R]
    -- one iterate is small on the whole frontier
    have hcri : ∀ n : ℕ, Continuous fun μ : ℂ => (cub μ)^[n] (crit μ) := fun n =>
      (differentiable_uncurry_iterate n).continuous.comp (continuous_id.prodMk continuous_crit)
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ y ∈ frontier O, ‖(cub y)^[N] (crit y)‖ ≤ η := by
      have hfc : IsCompact (frontier O) := hOc.of_isClosed_subset isClosed_frontier
        frontier_subset_closure
      have hmono : Monotone fun n : ℕ =>
          {y : ℂ | (y, (cub y)^[n] (crit y)) ∈ trap ∧ ‖(cub y)^[n] (crit y)‖ < η} := by
        refine monotone_nat_of_le_succ fun n y hy => ?_
        obtain ⟨h1, h2⟩ := hy
        simp only [mem_ofPred_eq, Function.iterate_succ_apply']
        refine ⟨cub_mem_trap h1, ?_⟩
        have := norm_cub_le_of_mem_trap h1
        linarith [norm_nonneg ((cub y)^[n] (crit y))]
      obtain ⟨N, hN⟩ := hfc.elim_directed_cover _
        (fun n => (isOpen_trap.preimage (continuous_id.prodMk (hcri n))).inter
          (isOpen_lt (hcri n).norm continuous_const)) (fun y hy => by
            have h1 : crit y ∈ basin y := immBasin_subset y (h.subset (hfr hy))
            have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), (y, z) ∈ trap ∧ ‖z‖ < η := by
              have h3 : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), ‖z‖ < η :=
                continuous_norm.continuousAt.eventually (gt_mem_nhds (by simpa using hη0))
              filter_upwards [(isOpen_trap.preimage (Continuous.prodMk_right y)).mem_nhds
                (zero_mem_trap y), h3] with z a b using ⟨a, b⟩
            obtain ⟨n, hn⟩ := (h1.eventually h2).exists
            exact mem_iUnion.2 ⟨n, hn⟩) hmono.directed_le
      exact ⟨N, fun y hy => (hN hy).2.le⟩
    have hdiff : Differentiable ℂ fun μ : ℂ => (cub μ)^[N] (crit μ) :=
      (differentiable_uncurry_iterate N).comp (differentiable_id.prodMk
        (by fun_prop : Differentiable ℂ fun μ : ℂ => -2 * μ / 3))
    have hle := Complex.norm_le_of_forall_mem_frontier_norm_le
      (hOc.isBounded.subset subset_closure) hdiff.diffContOnCl hN (subset_closure (hKO hxK))
    exact mem_basin_iff.2 ⟨N, hηt x (subset_closure (hKO hxK)) _ hle⟩

end IsParamComp

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## The components of the parameter set are parametrized by the disc
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

/- Maximum principle for a function whose modulus is bounded near the boundary. -/
theorem norm_le_of_boundary {U : Set ℂ} (hU : IsOpen U) (hb : Bornology.IsBounded U) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) {M : ℝ}
    (hM : ∀ x ∈ frontier U, ∀ ε > 0, ∀ᶠ z in 𝓝[U] x, ‖g z‖ ≤ M + ε) {z₀ : ℂ} (h0 : z₀ ∈ U) :
    ‖g z₀‖ ≤ M := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  by_contra hcon
  push Not at hcon
  set V : Set ℂ := {z | z ∈ U ∧ M + ε < ‖g z‖} with hV
  have hVU : V ⊆ U := fun z hz => hz.1
  have hVo : IsOpen V := by
    have := hg.continuousOn.norm.isOpen_inter_preimage hU (isOpen_Ioi (a := M + ε))
    exact this
  have hVc : closure V ⊆ U := by
    intro x hx
    by_contra hxU
    have hfr : x ∈ frontier U := hU.frontier_eq ▸ ⟨closure_mono hVU hx, hxU⟩
    have h1 := hM x hfr ε hε
    rw [eventually_nhdsWithin_iff] at h1
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.1 hx _ h1
    exact absurd (hy1 hy2.1) (not_le.2 hy2.2)
  have hle : ∀ z ∈ frontier V, ‖g z‖ ≤ M + ε := by
    intro z hz
    rw [hVo.frontier_eq] at hz
    by_contra h1
    exact hz.2 ⟨hVc hz.1, not_le.1 h1⟩
  have hd : DiffContOnCl ℂ g V := (hg.mono hVc).diffContOnCl
  exact absurd (Complex.norm_le_of_forall_mem_frontier_norm_le (hb.subset hVU) hd hle
    (subset_closure ⟨h0, hcon⟩)) (not_le.2 hcon)

theorem critQ_ne_zero {lam : ℂ} (hlam : lam ≠ 0) (hp : lam ∈ paramSet) : critQ lam ≠ 0 := by
  intro h
  have h1 := (critQ_spec hlam ((rad_lt_one_iff hlam).2 hp)).1
  rw [h, norm_zero] at h1
  exact (pow_pos (rad_pos hlam) 2).ne h1

theorem norm_critQ_lt_one {lam : ℂ} (hlam : lam ≠ 0) (hp : lam ∈ paramSet) : ‖critQ lam‖ < 1 := by
  have hr := (rad_lt_one_iff hlam).2 hp
  rw [(critQ_spec hlam hr).1]
  exact pow_lt_one₀ (rad_pos hlam).le hr two_ne_zero

namespace IsParamComp

variable {U : Set ℂ}

theorem tendsto_critQ (h : IsParamComp U) {x : ℂ} (hx : x ∈ frontier U) :
    Tendsto (fun μ => ‖critQ μ‖) (𝓝[U] x) (𝓝 1) := by
  have hxp := h.frontier_notMem hx
  have hx0 : x ≠ 0 := by rintro rfl; exact hxp zero_mem_paramSet
  exact (tendsto_norm_critQ hx0 hxp).mono_left (nhdsWithin_mono _ h.subset)

/- Every component contains `0`. -/
theorem zero_mem (h : IsParamComp U) : (0 : ℂ) ∈ U := by
  by_contra h0
  have hne : ∀ z ∈ U, z ≠ 0 := by rintro z hz rfl; exact h0 hz
  obtain ⟨z₀, hz₀⟩ := h.nonempty
  have hd : DifferentiableOn ℂ (fun μ => (critQ μ)⁻¹) U := fun z hz =>
    ((differentiableAt_critQ (hne z hz) (h.subset hz)).inv
      (critQ_ne_zero (hne z hz) (h.subset hz))).differentiableWithinAt
  have h1 : ‖(critQ z₀)⁻¹‖ ≤ 1 := by
    refine norm_le_of_boundary h.isOpen h.isBounded hd (fun x hx ε hε => ?_) hz₀
    have h2 := (h.tendsto_critQ hx).inv₀ one_ne_zero
    rw [inv_one] at h2
    filter_upwards [h2.eventually (gt_mem_nhds (show (1 : ℝ) < 1 + ε by linarith))] with z hz
    rw [norm_inv]; exact hz.le
  have h3 := norm_critQ_lt_one (hne z₀ hz₀) (h.subset hz₀)
  rw [norm_inv] at h1
  have h4 : 0 < ‖critQ z₀‖ := norm_pos_iff.2 (critQ_ne_zero (hne z₀ hz₀) (h.subset hz₀))
  exact absurd h1 (not_le.2 ((one_lt_inv₀ h4).2 h3))

/- A fourth root of the coordinate of the critical value is a proper map to the disc with a
single simple zero. -/
theorem exists_root (h : IsParamComp U) : ∃ Θ : ℂ → ℂ, IsProperToDisc U Θ ∧ Θ 0 = 0 ∧
    deriv Θ 0 ≠ 0 ∧ (∀ z ∈ U, Θ z = 0 → z = 0) ∧ ∀ z ∈ U, z ≠ 0 → Θ z ^ 4 = critQ z := by
  have h0 := h.zero_mem
  set f : ℂ → ℂ := fun z => critQ z / z ^ 4 with hf
  have hfd : DifferentiableOn ℂ f (U \ {0}) := fun z hz =>
    ((differentiableAt_critQ hz.2 (h.subset hz.1)).div
      (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => z ^ 4) z)
      (pow_ne_zero 4 hz.2)).differentiableWithinAt
  have hbd : BddAbove (norm ∘ f '' (U \ {0})) := by
    refine ⟨1 + 4 / 27 * Real.exp 1, ?_⟩
    rintro _ ⟨z, ⟨hz, hz0⟩, rfl⟩
    have hz0' : z ≠ 0 := hz0
    have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz0'
    simp only [Function.comp, hf, norm_div, norm_pow]
    rcases lt_or_ge ‖z‖ 1 with h1 | h1
    · have h2 := (norm_critQ_bounds hz0' h1 (h.subset hz)).2
      rw [div_le_iff₀ (by positivity)]
      nlinarith [pow_pos hzp 4]
    · have h2 := norm_critQ_lt_one hz0' (h.subset hz)
      have h3 : 1 ≤ ‖z‖ ^ 4 := one_le_pow₀ h1
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.exp_pos 1]
  have hud := Complex.differentiableOn_update_limUnder_of_bddAbove (h.isOpen.mem_nhds h0) hfd hbd
  set u := Function.update f 0 (limUnder (𝓝[≠] 0) f) with hu
  have hune : ∀ z : ℂ, z ≠ 0 → u z = f z := fun z hz => Function.update_of_ne hz _ _
  have hu0 : ∀ z ∈ U, u z ≠ 0 := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · have hc : ContinuousAt u 0 := (hud.differentiableAt (h.isOpen.mem_nhds h0)).continuousAt
      have h1 : 4 / 27 * Real.exp (-1) ≤ ‖u 0‖ := by
        have hne : (𝓝[≠] (0 : ℂ)).NeBot := inferInstance
        have hct : Tendsto (fun x => ‖u x‖) (𝓝[≠] 0) (𝓝 ‖u 0‖) :=
          hc.norm.tendsto.mono_left nhdsWithin_le_nhds
        refine ge_of_tendsto hct ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h.isOpen.mem_nhds h0),
          nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with y hy hyU hy1
        have hy0 : y ≠ 0 := hy
        have hyp : 0 < ‖y‖ := norm_pos_iff.2 hy0
        rw [hune y hy0]
        simp only [hf, norm_div, norm_pow]
        rw [le_div_iff₀ (by positivity)]
        exact (norm_critQ_bounds hy0 (by simpa using hy1) (h.subset hyU)).1
      intro h2
      rw [h2, norm_zero] at h1
      have := Real.exp_pos (-1)
      linarith
    · rw [hune z hz0]
      exact div_ne_zero (critQ_ne_zero hz0 (h.subset hz)) (pow_ne_zero 4 hz0)
  obtain ⟨L, hL, hLe⟩ := exists_log h.isOpen h.isPreconnected h.isConnected_compl hud hu0
  set Θ : ℂ → ℂ := fun z => z * Complex.exp (L z / 4) with hΘ
  have hΘ4 : ∀ z ∈ U, z ≠ 0 → Θ z ^ 4 = critQ z := fun z hz hz0 => by
    have h1 : Complex.exp (L z / 4) ^ 4 = u z := by
      rw [hLe z hz, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    simp only [hΘ]
    rw [mul_pow, h1, hune z hz0]
    simp only [hf]; field_simp
  have hΘ0 : Θ 0 = 0 := by simp [hΘ]
  have hΘd : DifferentiableOn ℂ Θ U := differentiableOn_id.mul (hL.div_const 4).cexp
  have hΘn : ∀ z ∈ U, z ≠ 0 → ‖Θ z‖ = √√‖critQ z‖ := fun z hz hz0 => by
    rw [← hΘ4 z hz hz0, norm_pow, show ‖Θ z‖ ^ 4 = (‖Θ z‖ ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg _)]
  refine ⟨Θ, ⟨⟨h.isOpen, h.isBounded, hΘd, fun z hz => ?_, fun x hx => ?_⟩, h.isPreconnected⟩, hΘ0,
    ?_, fun z hz hz' => ?_, hΘ4⟩
  · rw [mem_ball_zero_iff]
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [hΘ0, norm_zero]; exact one_pos
    · have h1 : ‖Θ z‖ ^ 4 < 1 := by
        rw [← norm_pow, hΘ4 z hz hz0]; exact norm_critQ_lt_one hz0 (h.subset hz)
      exact lt_of_pow_lt_pow_left₀ 4 zero_le_one (by simpa using h1)
  · have hx0 : x ≠ 0 := by rintro rfl; exact h.frontier_notMem hx zero_mem_paramSet
    have h1 : Tendsto (fun z => √√‖critQ z‖) (𝓝[U] x) (𝓝 1) := by
      have h2 : Continuous fun t : ℝ => √√t := by fun_prop
      have h3 := h2.tendsto 1
      rw [Real.sqrt_one, Real.sqrt_one] at h3
      exact h3.comp (h.tendsto_critQ hx)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds hx0)] with z a b
    exact (hΘn z a b).symm
  · have h1 : HasDerivAt Θ (Complex.exp (L 0 / 4)) 0 := by
      have h2 := (((hL 0 h0).differentiableAt (h.isOpen.mem_nhds h0)).div_const 4).hasDerivAt.cexp
      refine ((hasDerivAt_id (0 : ℂ)).mul h2).congr_deriv ?_
      simp
    rw [h1.deriv]; exact Complex.exp_ne_zero _
  · exact (mul_eq_zero.1 hz').resolve_right (Complex.exp_ne_zero _)

/- A component is parametrized by the disc so that `Θ z ^ 2` is the boundary point that
corresponds to the free critical point of the parameter `z`. -/
theorem exists_param (h : IsParamComp U) : ∃ Θ : ℂ → ℂ, DifferentiableOn ℂ Θ U ∧
    BijOn Θ U (ball 0 1) ∧ Θ 0 = 0 ∧
      ∀ z ∈ U, z ≠ 0 → rad z = ‖Θ z‖ ^ 2 ∧ IsCritPt z (Θ z ^ 2) := by
  obtain ⟨Θ, hpr, hΘ0, hΘ1, hΘu, hΘ4⟩ := h.exists_root
  have h0 := h.zero_mem
  have hbij := hpr.bijOn h0 hΘ0 hΘ1 hΘu
  have hrad : ∀ z ∈ U, z ≠ 0 → rad z = ‖Θ z‖ ^ 2 := fun z hz hz0 => by
    have h1 := (critQ_spec hz0 ((rad_lt_one_iff hz0).2 (h.subset hz))).1
    rw [← hΘ4 z hz hz0, norm_pow, show ‖Θ z‖ ^ 4 = (‖Θ z‖ ^ 2) ^ 2 by ring] at h1
    exact ((pow_left_inj₀ (by positivity) (rad_pos hz0).le two_ne_zero).1 h1).symm
  -- the punctured component is connected
  set V : Set ℂ := U \ {0} with hV
  have hVo : IsOpen V := h.isOpen.sdiff isClosed_singleton
  have hVc : IsPreconnected V := by
    have h1 : V = Function.invFunOn Θ U '' {ζ | ζ ∈ ball (0 : ℂ) 1 ∧ ζ ≠ 0} := by
      ext z
      constructor
      · rintro ⟨hz, hz0⟩
        exact ⟨Θ z, ⟨hbij.mapsTo hz, fun h2 => hz0 (hΘu z hz h2)⟩,
          hbij.injOn.leftInvOn_invFunOn hz⟩
      · rintro ⟨ζ, ⟨hζ, hζ0⟩, rfl⟩
        obtain ⟨z, hz, rfl⟩ := hbij.surjOn hζ
        rw [hbij.injOn.leftInvOn_invFunOn hz]
        exact ⟨hz, by rintro rfl; exact hζ0 hΘ0⟩
    rw [h1]
    refine (isPreconnected_punctured_ball 1).image _ fun ζ hζ => ?_
    obtain ⟨z, hz, rfl⟩ := hbij.surjOn hζ.1
    exact (Complex.hasDerivAt_invFunOn h.isOpen hpr.diff
      hbij.injOn hz).continuousAt.continuousWithinAt
  have hev : ∀ z ∈ V, ∀ᶠ μ in 𝓝 z, (IsCritPt μ (Θ μ ^ 2) ↔ IsCritPt z (Θ z ^ 2)) := fun z hz => by
    refine eventually_isCritPt_iff (ξ := fun μ => Θ μ ^ 2) hz.2 (h.subset hz.1)
      ((hpr.analyticAt hz.1).continuousAt.pow 2) ?_
    filter_upwards [hVo.mem_nhds hz] with μ hμ
    rw [← hΘ4 μ hμ.1 hμ.2]; ring
  have hdich : (∀ z ∈ V, IsCritPt z (Θ z ^ 2)) ∨ ∀ z ∈ V, ¬ IsCritPt z (Θ z ^ 2) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hcon
    have ho1 : IsOpen {z | z ∈ V ∧ IsCritPt z (Θ z ^ 2)} := by
      rw [isOpen_iff_mem_nhds]
      rintro z ⟨hz, hz'⟩
      filter_upwards [hVo.mem_nhds hz, hev z hz] with μ hμ hμ' using ⟨hμ, hμ'.2 hz'⟩
    have ho2 : IsOpen {z | z ∈ V ∧ ¬ IsCritPt z (Θ z ^ 2)} := by
      rw [isOpen_iff_mem_nhds]
      rintro z ⟨hz, hz'⟩
      filter_upwards [hVo.mem_nhds hz, hev z hz] with μ hμ hμ' using ⟨hμ, fun h2 => hz' (hμ'.1 h2)⟩
    have h1 := hVc.subset_left_of_subset_union ho1 ho2
      (Set.disjoint_left.2 fun x hx hx' => hx'.2 hx.2)
      (fun x hx => (em (IsCritPt x (Θ x ^ 2))).imp (fun h2 => ⟨hx, h2⟩) fun h2 => ⟨hx, h2⟩)
      ⟨b, hb, hb, hb'⟩
    exact ha' (h1 ha).2
  rcases hdich with hP | hP
  · exact ⟨Θ, hpr.diff, hbij, hΘ0, fun z hz hz0 => ⟨hrad z hz hz0, hP z ⟨hz, hz0⟩⟩⟩
  · -- rotate by a quarter turn
    have hIn : ∀ z, ‖Complex.I * Θ z‖ = ‖Θ z‖ := fun z => by rw [norm_mul, Complex.norm_I, one_mul]
    refine ⟨fun z => Complex.I * Θ z, hpr.diff.const_mul _,
      ⟨fun z hz => ?_, fun x hx y hy hxy => ?_, fun ζ hζ => ?_⟩, by simp [hΘ0],
        fun z hz hz0 => ⟨by rw [hIn]; exact hrad z hz hz0, ?_⟩⟩
    · have := hbij.mapsTo hz
      rw [mem_ball_zero_iff] at this ⊢
      rwa [hIn]
    · exact hbij.injOn hx hy (mul_left_cancel₀ Complex.I_ne_zero hxy)
    · have h1 : -Complex.I * ζ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff] at hζ ⊢
        rwa [norm_mul, norm_neg, Complex.norm_I, one_mul]
      obtain ⟨z, hz, hze⟩ := hbij.surjOn h1
      refine ⟨z, hz, ?_⟩
      simp only [hze]
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    · obtain ⟨-, -, -, ζ₀, -, he, hlim⟩ :=
        critQ_spec hz0 ((rad_lt_one_iff hz0).2 (h.subset hz))
      have h1 : ζ₀ ^ 2 = (Θ z ^ 2) ^ 2 := by rw [he, ← hΘ4 z hz hz0]; ring
      have h2 : (Complex.I * Θ z) ^ 2 = -(Θ z ^ 2) := by rw [mul_pow, Complex.I_sq]; ring
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h3 | h3
      · exact absurd (h3 ▸ hlim) (hP z ⟨hz, hz0⟩)
      · rw [h2, ← h3]; exact hlim

end IsParamComp

/- A parametrization `Ψ` of a component `U` by the unit disc, with inverse `Θ`: the free critical
point of the parameter `Ψ ζ` corresponds to the boundary point `ζ ^ 2` of the largest disc of the
inverse Boettcher coordinate, whose radius is `‖ζ‖ ^ 2`. -/
structure IsParam (U : Set ℂ) (Ψ Θ : ℂ → ℂ) : Prop where
  comp : IsParamComp U
  diff : DifferentiableOn ℂ Ψ (ball 0 1)
  maps : MapsTo Ψ (ball 0 1) U
  diff_inv : DifferentiableOn ℂ Θ U
  maps_inv : MapsTo Θ U (ball 0 1)
  right_inv : ∀ z ∈ U, Ψ (Θ z) = z
  left_inv : ∀ ζ ∈ ball (0 : ℂ) 1, Θ (Ψ ζ) = ζ
  zero : Ψ 0 = 0
  rad_eq : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → rad (Ψ ζ) = ‖ζ‖ ^ 2
  crit : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → IsCritPt (Ψ ζ) (ζ ^ 2)

theorem IsParamComp.exists_isParam {U : Set ℂ} (h : IsParamComp U) : ∃ Ψ Θ, IsParam U Ψ Θ := by
  obtain ⟨Θ, hd, hbij, h0, hc⟩ := h.exists_param
  have hl : ∀ z ∈ U, Function.invFunOn Θ U (Θ z) = z := fun z hz =>
    hbij.injOn.leftInvOn_invFunOn hz
  have hr : ∀ ζ ∈ ball (0 : ℂ) 1, Θ (Function.invFunOn Θ U ζ) = ζ := fun ζ hζ =>
    Function.invFunOn_eq (hbij.surjOn hζ)
  have hm : ∀ ζ ∈ ball (0 : ℂ) 1, Function.invFunOn Θ U ζ ∈ U := fun ζ hζ =>
    Function.invFunOn_mem (hbij.surjOn hζ)
  have hne : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → Function.invFunOn Θ U ζ ≠ 0 := fun ζ hζ hζ0 h1 => by
    have h2 := hr ζ hζ
    rw [h1, h0] at h2; exact hζ0 h2.symm
  refine ⟨Function.invFunOn Θ U, Θ, h, fun ζ hζ => ?_, hm, hd, hbij.mapsTo, hl, hr, ?_,
    fun ζ hζ hζ0 => ?_, fun ζ hζ hζ0 => ?_⟩
  · have h1 := Complex.hasDerivAt_invFunOn h.isOpen hd hbij.injOn (hm ζ hζ)
    rw [hr ζ hζ] at h1
    exact h1.differentiableAt.differentiableWithinAt
  · have := hl 0 h.zero_mem
    rwa [h0] at this
  · rw [(hc _ (hm ζ hζ) (hne ζ hζ hζ0)).1, hr ζ hζ]
  · have h1 := (hc _ (hm ζ hζ) (hne ζ hζ hζ0)).2
    rwa [hr ζ hζ] at h1

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end
