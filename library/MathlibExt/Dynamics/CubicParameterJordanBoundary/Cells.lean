/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.CubicParameterJordanBoundary.Borders
public import MathlibExt.Dynamics.CubicParameterJordanBoundary.Slit
import Mathlib.Tactic
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Dynamical cells, binary codes and critical returns
-/

@[expose] public section

/-!
## Components of iterated pullbacks and their movement
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

noncomputable section

variable {lam x y z : ℂ} {n m : ℕ}

def room (lam : ℂ) (n : ℕ) : Set ℂ := (cub lam)^[n] ⁻¹' slit lam

def cell (lam : ℂ) (n : ℕ) (x : ℂ) : Set ℂ := connectedComponentIn (room lam n) x

theorem room_succ (lam : ℂ) (n : ℕ) : room lam (n + 1) = cub lam ⁻¹' room lam n := by
  ext; simp only [room, mem_preimage, Function.iterate_succ_apply]

theorem room_anti (lam : ℂ) : Antitone (room lam) := by
  refine antitone_nat_of_succ_le fun n z hz => mem_slit_of_cub ?_
  change (cub lam)^[n + 1] z ∈ slit lam at hz
  rwa [Function.iterate_succ_apply'] at hz

theorem room_subset_slit (lam : ℂ) (n : ℕ) : room lam n ⊆ slit lam := room_anti lam (Nat.zero_le n)

theorem isOpen_room (lam : ℂ) (n : ℕ) : IsOpen (room lam n) :=
  (isOpen_slit lam).preimage ((continuous_cub lam).iterate n)

theorem isOpen_room_pairs (n : ℕ) : IsOpen {q : ℂ × ℂ | q.2 ∈ room q.1 n} :=
  isOpen_slit_pairs.preimage (continuous_fst.prodMk (differentiable_uncurry_iterate n).continuous)

theorem noIslands_room (hl : 0 < lam.re) (hb : ‖lam‖ ≤ 4) (n : ℕ) : NoIslands (room lam n) := by
  induction n with
  | zero => exact noIslands_slit hl hb
  | succ n ih => rw [room_succ]; exact ih.preimage_cub (isOpen_room lam n) lam

theorem noIslands_cell (hl : 0 < lam.re) (hb : ‖lam‖ ≤ 4) (n : ℕ) (x : ℂ) :
    NoIslands (cell lam n x) := (noIslands_room hl hb n).component (isOpen_room lam n) x

theorem isOpen_cell (lam : ℂ) (n : ℕ) (x : ℂ) : IsOpen (cell lam n x) :=
  (isOpen_room lam n).connectedComponentIn

theorem isPreconnected_cell (lam : ℂ) (n : ℕ) (x : ℂ) : IsPreconnected (cell lam n x) :=
  isPreconnected_connectedComponentIn

theorem cell_subset (lam : ℂ) (n : ℕ) (x : ℂ) : cell lam n x ⊆ room lam n :=
  connectedComponentIn_subset _ _

theorem cell_subset_slit (lam : ℂ) (n : ℕ) (x : ℂ) : cell lam n x ⊆ slit lam :=
  (cell_subset lam n x).trans (room_subset_slit lam n)

theorem cell_self (hx : x ∈ room lam n) : x ∈ cell lam n x := mem_connectedComponentIn hx

theorem cell_eq (hy : y ∈ cell lam n x) : cell lam n x = cell lam n y := connectedComponentIn_eq hy

theorem cell_left (hy : y ∈ cell lam n x) : x ∈ room lam n := by
  by_contra h
  exact (connectedComponentIn_eq_empty h ▸ (show y ∈ connectedComponentIn (room lam n) x from hy) :
    y ∈ (∅ : Set ℂ))

theorem cell_symm (hy : y ∈ cell lam n x) : x ∈ cell lam n y := by
  rw [← cell_eq hy]; exact cell_self (cell_left hy)

theorem cell_trans (hy : y ∈ cell lam n x) (hz : z ∈ cell lam n y) : z ∈ cell lam n x := by
  rw [cell_eq hy]; exact hz

theorem cell_anti (lam : ℂ) (x : ℂ) (hm : m ≤ n) : cell lam n x ⊆ cell lam m x :=
  connectedComponentIn_mono x (room_anti lam hm)

theorem cub_mem_room (hx : x ∈ room lam (n + 1)) : cub lam x ∈ room lam n := by
  rwa [room_succ] at hx

theorem cub_mem_cell (hy : y ∈ cell lam (n + 1) x) : cub lam y ∈ cell lam n (cub lam x) := by
  have hi := (isPreconnected_cell lam (n + 1) x).image _ (continuous_cub lam).continuousOn
  have hsub : cub lam '' cell lam (n + 1) x ⊆ room lam n := by
    rintro _ ⟨z, hz, rfl⟩; exact cub_mem_room (cell_subset _ _ _ hz)
  exact hi.subset_connectedComponentIn (mem_image_of_mem _ (cell_self (cell_left hy))) hsub
    (mem_image_of_mem _ hy)

theorem cell_succ (hx : x ∈ room lam (n + 1)) :
    cell lam (n + 1) x = connectedComponentIn (cub lam ⁻¹' cell lam n (cub lam x)) x := by
  refine Subset.antisymm ((isPreconnected_cell _ _ _).subset_connectedComponentIn
    (cell_self hx) (fun _ hy => cub_mem_cell hy)) ?_
  unfold cell
  rw [room_succ]
  exact connectedComponentIn_mono _ (preimage_mono (connectedComponentIn_subset _ _))

theorem image_cell (hx : x ∈ room lam (n + 1)) :
    cub lam '' cell lam (n + 1) x = cell lam n (cub lam x) := by
  rw [cell_succ hx]
  exact image_component_cub (isOpen_cell _ _ _) (isPreconnected_cell _ _ _)
    (cell_self (cub_mem_room hx))

theorem cub_injOn_cell (hl : 0 < lam.re) (hb : ‖lam‖ ≤ 4) (hx : x ∈ room lam (n + 1))
    (hn : crit lam ∉ cell lam (n + 1) x) : InjOn (cub lam) (cell lam (n + 1) x) := by
  rw [cell_succ hx] at hn ⊢
  exact cub_injOn_of_notMem_component hl (isOpen_cell _ _ _) (isPreconnected_cell _ _ _)
    (cell_subset_slit _ _ _) (noIslands_cell hl hb _ _) (cell_self (cub_mem_room hx)) hn

theorem encard_fiber_cell (hl : 0 < lam.re) (hx : x ∈ room lam (n + 1)) (y : ℂ) :
    (cell lam (n + 1) x ∩ cub lam ⁻¹' {y}).encard ≤ 2 := by
  rw [cell_succ hx]
  exact encard_cub_le_two hl (cell_subset_slit _ _ _) (cell_self (cub_mem_room hx)) y

theorem cell_zero (hl : 0 < lam.re) (hx : x ∈ room lam 0) : cell lam 0 x = slit lam :=
  (isConnected_slit hl).isPreconnected.connectedComponentIn hx

theorem not_same_cell_crit (hl : 0 < lam.re) (n : ℕ) : lam / 3 ∉ cell lam (n + 1) (crit lam) := by
  intro h
  apply crit_separation hl
  refine connectedComponentIn_mono _ ?_ (show lam / 3 ∈ connectedComponentIn _ _ from h)
  rw [room_succ]; exact preimage_mono (room_subset_slit lam n)

theorem crit_or_third_mem_cell (hx : x ∈ room lam (n + 1))
    (hv : critVal lam ∈ cell lam n (cub lam x)) :
    crit lam ∈ cell lam (n + 1) x ∨ lam / 3 ∈ cell lam (n + 1) x := by
  obtain ⟨w, hw, hwe⟩ := (image_cell hx).ge hv
  rcases eq_or_ne w (crit lam) with h | h
  · exact Or.inl (h ▸ hw)
  · exact Or.inr ((fiber_critVal hwe h) ▸ hw)

private theorem ball_room (hx : x ∈ room lam n) :
    ∃ r > 0, ∀ᶠ μ in 𝓝 lam, ball x r ⊆ room μ n := by
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1
    ((isOpen_room_pairs n).mem_nhds (x := (lam, x)) hx)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨r, hr, ?_⟩
  filter_upwards [hU] with μ hμ w hw using hUV (show (μ, w) ∈ U ×ˢ V from ⟨hμ, hb hw⟩)

theorem eventually_mem_cell (h : y ∈ cell lam n x) :
    ∀ᶠ q : ℂ × ℂ × ℂ in 𝓝 (lam, x, y), q.2.2 ∈ cell q.1 n q.2.1 := by
  have hx := cell_left h
  have hy := cell_subset _ _ _ h
  obtain ⟨r, hr, hr'⟩ := ball_room hx
  obtain ⟨s, hs, hs'⟩ := ball_room hy
  have hp := (isOpen_cell lam n x).isConnected_iff_isPathConnected.1
    (isConnected_connectedComponentIn_iff.2 hx)
  obtain ⟨γ, hγ⟩ := hp.joinedIn _ (cell_self hx) _ h
  have hK : IsCompact (range γ) := isCompact_range γ.continuous
  have hKr : ∀ᶠ μ in 𝓝 lam, ∀ w ∈ range γ, w ∈ room μ n := by
    refine hK.eventually_forall_of_forall_eventually ?_
    rintro _ ⟨u, rfl⟩
    exact (isOpen_room_pairs n).mem_nhds (cell_subset _ _ _ (hγ u))
  have ht : Tendsto Prod.fst (𝓝 (lam, x, y)) (𝓝 lam) := continuous_fst.tendsto _
  have hx' : Tendsto (fun q : ℂ × ℂ × ℂ => q.2.1) (𝓝 (lam, x, y)) (𝓝 x) :=
    (continuous_fst.comp continuous_snd).tendsto _
  have hy' : Tendsto (fun q : ℂ × ℂ × ℂ => q.2.2) (𝓝 (lam, x, y)) (𝓝 y) :=
    (continuous_snd.comp continuous_snd).tendsto _
  filter_upwards [ht.eventually hr', ht.eventually hs', ht.eventually hKr,
    hx'.eventually (ball_mem_nhds x hr), hy'.eventually (ball_mem_nhds y hs)] with q h1 h2 h3 h4 h5
  have hxy : y ∈ cell q.1 n x := (isPreconnected_range γ.continuous).subset_connectedComponentIn
    γ.source_mem_range (fun _ hw => h3 _ hw) γ.target_mem_range
  have hxq : x ∈ cell q.1 n q.2.1 :=
    (convex_ball x r).isPreconnected.subset_connectedComponentIn h4 h1 (mem_ball_self hr)
  have hyq : q.2.2 ∈ cell q.1 n y :=
    (convex_ball y s).isPreconnected.subset_connectedComponentIn (mem_ball_self hs) h2 h5
  exact cell_trans hxq (cell_trans hxy hyq)

variable {X Y : ℂ → ℂ}

theorem eventually_mem_cell_of_continuousAt (hX : ContinuousAt X lam) (hY : ContinuousAt Y lam)
    (h : Y lam ∈ cell lam n (X lam)) : ∀ᶠ μ in 𝓝 lam, Y μ ∈ cell μ n (X μ) :=
  (tendsto_id.prodMk_nhds (hX.tendsto.prodMk_nhds hY.tendsto)).eventually (eventually_mem_cell h)

private theorem eventually_root_in_cell (hl : lam ≠ 0) (hX : ContinuousAt X lam)
    (hY : ContinuousAt Y lam) (hw : z ∈ cell lam n (X lam)) (hz : cub lam z = cub lam (Y lam))
    (hne : z ≠ Y lam) :
    ∀ᶠ μ in 𝓝 lam, ∃ w ∈ cell μ n (X μ), w ≠ Y μ ∧ cub μ w = cub μ (Y μ) := by
  let a := fun p : ℂ × ℂ => (p.1 / lam) * p.2
  have ha : Continuous a := by unfold a; fun_prop
  have he : a (lam, z) = z := by simp [a, hl]
  have h1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (lam, z), a p ∈ cell p.1 n (X p.1) := by
    have hh : ContinuousAt (fun p : ℂ × ℂ => (p.1, X p.1, a p)) (lam, z) :=
      continuousAt_fst.prodMk ((hX.comp continuousAt_fst).prodMk ha.continuousAt)
    have ht : Tendsto (fun p : ℂ × ℂ => (p.1, X p.1, a p)) (𝓝 (lam, z))
        (𝓝 (lam, X lam, z)) := by simpa only [he] using hh.tendsto
    exact ht.eventually (eventually_mem_cell hw)
  have h2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (lam, z), a p ≠ Y p.1 :=
    (ha.continuousAt.prodMk (hY.comp continuousAt_fst)).eventually
      (isClosed_diagonal.isOpen_compl.mem_nhds (by simpa [he] using hne))
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.1 (h1.and h2)
  have ht : Tendsto (fun μ => cub lam ((lam / μ) * Y μ)) (𝓝 lam) (𝓝 (cub lam z)) := by
    have h3 := (continuous_cub lam).continuousAt.comp
      (((continuousAt_const.div continuousAt_id hl).mul hY) :
        ContinuousAt (fun μ => (lam / μ) * Y μ) lam)
    simpa [hl, hz, ContinuousAt, Function.comp_def] using h3
  filter_upwards [hU, isOpen_ne.mem_nhds hl,
    ht.eventually ((isOpenMap_cub lam).image_mem_nhds hW)] with μ hμ hμ0 hμ'
  obtain ⟨w, hw, hwe⟩ := hμ'
  have hp := hUW (show (μ, w) ∈ U ×ˢ W from ⟨hμ, hw⟩)
  refine ⟨a (μ, w), hp.1, hp.2, ?_⟩
  change cub μ (μ / lam * w) = cub μ (Y μ)
  unfold cub at hwe ⊢
  linear_combination (norm := (field_simp; ring)) (μ / lam) ^ 3 * hwe

theorem eventually_notMem_cell (hl : 0 < lam.re) (hb : ‖lam‖ < 4) (n : ℕ)
    (hcr : crit lam ∈ room lam n) (hX : ContinuousAt X lam) (hY : ContinuousAt Y lam)
    (hx : X lam ∈ room lam n) (hy : Y lam ∈ room lam n) (hd : Y lam ∉ cell lam n (X lam)) :
    ∀ᶠ μ in 𝓝 lam, Y μ ∉ cell μ n (X μ) := by
  have he : ∀ᶠ μ : ℂ in 𝓝 lam, 0 < μ.re := isOpen_rhp.mem_nhds hl
  induction n generalizing X Y with
  | zero =>
    rw [cell_zero hl hx] at hd; exact absurd hy hd
  | succ n ih =>
    have hX' : ContinuousAt (fun μ => cub μ (X μ)) lam :=
      continuous_uncurry_cub.continuousAt.comp (continuousAt_id.prodMk hX)
    have hY' : ContinuousAt (fun μ => cub μ (Y μ)) lam :=
      continuous_uncurry_cub.continuousAt.comp (continuousAt_id.prodMk hY)
    have hi {Y : ℂ → ℂ} := ih (Y := Y) (room_anti lam (Nat.le_succ n) hcr) hX'
    by_cases hs : cub lam (Y lam) ∈ cell lam n (cub lam (X lam))
    swap
    · filter_upwards [hi hY' (cub_mem_room hx) (cub_mem_room hy) hs] with μ hμ h
      exact hμ (cub_mem_cell h)
    by_cases hv : critVal lam ∈ cell lam n (cub lam (X lam))
    · have hv' : critVal lam ∈ cell lam n (cub lam (Y lam)) := by rwa [← cell_eq hs]
      have h1 := crit_or_third_mem_cell hx hv
      have h2 := crit_or_third_mem_cell hy hv'
      have hc : ContinuousAt crit lam := continuous_crit.continuousAt
      have ht : ContinuousAt (fun μ : ℂ => μ / 3) lam := by fun_prop
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (cell_trans h1 (cell_symm h2)) hd
      · filter_upwards [he, eventually_mem_cell_of_continuousAt hX hc h1,
          eventually_mem_cell_of_continuousAt hY ht h2] with μ hμ h1' h2' h
        exact not_same_cell_crit hμ n (cell_trans (cell_symm h1') (cell_trans h h2'))
      · filter_upwards [he, eventually_mem_cell_of_continuousAt hX ht h1,
          eventually_mem_cell_of_continuousAt hY hc h2] with μ hμ h1' h2' h
        exact not_same_cell_crit hμ n (cell_trans (cell_symm h2') (cell_trans (cell_symm h) h1'))
      · exact absurd (cell_trans h1 (cell_symm h2)) hd
    have hv' := hi (Y := critVal) differentiable_critVal.continuous.continuousAt
      (cub_mem_room hx) (cub_mem_room hcr) hv
    obtain ⟨w, hw, hwe⟩ := (image_cell hx).ge hs
    have hwne : w ≠ Y lam := fun e => hd (e ▸ hw)
    have hw' := eventually_root_in_cell (ne_zero_of_re_pos hl) hX hY hw hwe hwne
    filter_upwards [he, hv', hw', continuous_norm.continuousAt.eventually (gt_mem_nhds hb)]
      with μ hμ hvμ hwμ hbμ h
    obtain ⟨v, hv, hvn, hve⟩ := hwμ
    have hcμ : crit μ ∉ cell μ (n + 1) (X μ) := fun hh => hvμ (cub_mem_cell hh)
    exact hvn (cub_injOn_cell hμ hbμ.le (cell_left h) hcμ hv h hve)

theorem cell_iff_on {P : Set ℂ} (hP : IsPreconnected P) (n : ℕ)
    (hpos : ∀ μ ∈ P, 0 < μ.re) (hb : ∀ μ ∈ P, ‖μ‖ < 4)
    (hcr : ∀ μ ∈ P, crit μ ∈ room μ n)
    (hX : ∀ μ ∈ P, ContinuousAt X μ) (hY : ∀ μ ∈ P, ContinuousAt Y μ)
    (hx : ∀ μ ∈ P, X μ ∈ room μ n) (hy : ∀ μ ∈ P, Y μ ∈ room μ n)
    {a b : ℂ} (ha : a ∈ P) (hb' : b ∈ P) : Y a ∈ cell a n (X a) ↔ Y b ∈ cell b n (X b) := by
  refine hP.induction₂ (fun a b => Y a ∈ cell a n (X a) ↔ Y b ∈ cell b n (X b))
    ?_ (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) ha hb'
  intro u hu
  by_cases h : Y u ∈ cell u n (X u)
  · filter_upwards [nhdsWithin_le_nhds (eventually_mem_cell_of_continuousAt (hX u hu) (hY u hu) h)]
      with v hv using iff_of_true h hv
  · filter_upwards [nhdsWithin_le_nhds (eventually_notMem_cell (hpos u hu) (hb u hu) n
      (hcr u hu) (hX u hu) (hY u hu) (hx u hu) (hy u hu) h)] with v hv using iff_of_false h hv

end

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## A binary itinerary on the critical circle
-/

section

open Set Metric Filter Topology Real

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

noncomputable section

variable {x y z : ℂ}

def phase (x : ℂ) : ℝ := if 0 < x.im then x.arg else x.arg + 2 * π

def digit (x : ℂ) : Bool := decide (0 < x.im)

def code (z : ℂ) (k : ℕ) : Bool := digit (z ^ 2 ^ k)

theorem digit_iff : digit x = true ↔ 0 < x.im := by simp [digit]

theorem digit_false : digit x = false ↔ x.im ≤ 0 := by simp [digit]

theorem eventually_digit (hx : x.im ≠ 0) : ∀ᶠ y in 𝓝 x, digit y = digit x := by
  rcases hx.lt_or_gt with h | h
  · filter_upwards [Complex.continuous_im.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact (digit_false.2 hy.le).trans (digit_false.2 h.le).symm
  · filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds h)] with y hy
    exact (digit_iff.2 hy).trans (digit_iff.2 h).symm

theorem phase_upper (hx : x.im ≠ 0) (h : digit x = true) : phase x ∈ Ioo 0 π := by
  have hi := digit_iff.1 h
  rw [phase, ite_eq_left hi]
  exact ⟨(Complex.arg_nonneg_iff.2 hi.le).lt_of_ne
    (fun h => hx (Complex.arg_eq_zero_iff.1 h.symm).2), Complex.arg_lt_pi_iff.2 (Or.inr hx)⟩

theorem phase_lower (hx : x.im ≠ 0) (h : digit x = false) : phase x ∈ Ioo π (2 * π) := by
  have hi := digit_false.1 h
  rw [phase, ite_eq_right (not_lt.2 hi)]
  have hneg : x.arg < 0 := lt_of_not_ge fun h => hx (hi.antisymm (Complex.arg_nonneg_iff.1 h))
  constructor <;> linarith [Complex.neg_pi_lt_arg x]

theorem phase_mem (hx : x.im ≠ 0) : phase x ∈ Ioo 0 (2 * π) := by
  cases hd : digit x with
  | true => obtain ⟨h1, h2⟩ := phase_upper hx hd; exact ⟨h1, by linarith [pi_pos]⟩
  | false => obtain ⟨h1, h2⟩ := phase_lower hx hd; exact ⟨by linarith [pi_pos], h2⟩

theorem mul_cis_phase (x : ℂ) : (‖x‖ : ℂ) * cis (phase x) = x := by
  have h : cis (2 * π) = 1 := by unfold cis; push_cast; exact Complex.exp_two_pi_mul_I
  unfold phase
  split
  · exact Complex.norm_mul_exp_arg_mul_I x
  · rw [cis_add, h, mul_one]; exact Complex.norm_mul_exp_arg_mul_I x

theorem cis_phase (hx : ‖x‖ = 1) : cis (phase x) = x := by
  have := mul_cis_phase x
  rwa [hx, Complex.ofReal_one, one_mul] at this

private theorem cis_inj : InjOn cis (Ioo 0 (2 * π)) := by
  have e : ∀ a ∈ Ioo 0 (2 * π), (cis (a + -π)).arg = a + -π := by
    intro a ha
    rw [cis, Complex.arg_exp_mul_I, toIocMod_eq_self two_pi_pos]
    constructor <;> linarith [ha.1, ha.2]
  intro a ha b hb he
  have h := e a ha
  rw [cis_add, he, ← cis_add, e b hb] at h
  linarith

theorem phase_sq (h : ‖x‖ = 1) (hx : x.im ≠ 0) (hx' : (x ^ 2).im ≠ 0) :
    phase (x ^ 2) = 2 * phase x - (if digit x then 0 else 2 * π) := by
  apply cis_inj (phase_mem hx')
  · cases hd : digit x with
    | true =>
      obtain ⟨h1, h2⟩ := phase_upper hx hd
      simp only [ite_true, sub_zero, mem_Ioo]; constructor <;> linarith
    | false =>
      obtain ⟨h1, h2⟩ := phase_lower hx hd
      simp only [Bool.false_eq_true, ite_false, mem_Ioo]; constructor <;> linarith
  · have h2 : cis (2 * π) = 1 := by unfold cis; push_cast; exact Complex.exp_two_pi_mul_I
    rw [cis_phase (by simp [norm_pow, h]), sub_eq_add_neg, cis_add, cis_neg, cis_two_mul,
      cis_phase h]
    split <;> simp [h2, show cis 0 = 1 by simp [cis]]

theorem ne_real_of_nondyadic (hz : ‖z‖ = 1) (hd : ∀ k : ℕ, z ^ 2 ^ k ≠ 1) (n : ℕ) :
    (z ^ 2 ^ n).im ≠ 0 := by
  intro he
  have h1 := Complex.sq_norm (z ^ 2 ^ n)
  rw [norm_pow, hz, one_pow, Complex.normSq_apply, he] at h1
  apply hd (n + 1)
  rw [pow_succ, pow_mul, sq]
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im,
    he, Complex.one_re, Complex.one_im]
    <;> nlinarith

theorem eq_of_code_eq (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hx' : ∀ k : ℕ, (x ^ 2 ^ k).im ≠ 0) (hy' : ∀ k : ℕ, (y ^ 2 ^ k).im ≠ 0)
    (hs : ∀ k, code x k = code y k) : x = y := by
  have he : ∀ k : ℕ, phase (x ^ 2 ^ k) - phase (y ^ 2 ^ k) = 2 ^ k * (phase x - phase y) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hn := hx' (k + 1)
      have hn' := hy' (k + 1)
      rw [pow_succ, pow_mul] at hn hn'
      rw [pow_succ (2 : ℕ), pow_mul, pow_mul,
        phase_sq (by simp [norm_pow, hx]) (hx' k) hn,
        phase_sq (by simp [norm_pow, hy]) (hy' k) hn']
      have h := hs k
      unfold code at h
      rw [h, pow_succ]
      linear_combination 2 * ih
  have hp : phase x = phase y := by
    by_contra hne
    have hpos := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt
      (2 * π / |phase x - phase y|) (one_lt_two : (1 : ℝ) < 2)
    have h := congrArg abs (he k)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)] at h
    have hi := (div_lt_iff₀ hpos).1 hk
    rw [← h] at hi
    obtain ⟨h1, h2⟩ := phase_mem (hx' k)
    obtain ⟨h3, h4⟩ := phase_mem (hy' k)
    exact hi.not_ge (abs_le.2 ⟨by linarith, by linarith⟩)
  exact (cis_phase hx).symm.trans ((congrArg cis hp).trans (cis_phase hy))

theorem code_not_periodic (hz : ‖z‖ = 1) (hd : ∀ k : ℕ, z ^ 2 ^ k ≠ 1)
    (hp : ∀ p : ℕ, 0 < p → z ^ 2 ^ p ≠ z) (p : ℕ) (hp' : 0 < p) :
    ∃ n, code z (n + p) ≠ code z n := by
  by_contra! hs
  apply hp p hp'
  refine eq_of_code_eq (by simp [norm_pow, hz]) hz ?_ (ne_real_of_nondyadic hz hd) ?_
  · intro n; rw [← pow_mul, ← pow_add]; exact ne_real_of_nondyadic hz hd _
  · intro n; unfold code; rw [← pow_mul, ← pow_add, add_comm]; exact hs n

theorem re_neg_of_change (hx' : (x ^ 2).im ≠ 0)
    (h : digit x ≠ digit (x ^ 2)) : x.re < 0 := by
  have he : (x ^ 2).im = 2 * x.re * x.im := by rw [sq, Complex.mul_im]; ring
  by_contra! hn
  rcases hn.eq_or_lt with h0 | hp
  · exact hx' (by rw [he, ← h0]; ring)
  apply h
  simp only [digit, he, mul_pos_iff_of_pos_left (by positivity : 0 < 2 * x.re)]

theorem code_not_eventually_const (hz : ‖z‖ = 1) (hd : ∀ k : ℕ, z ^ 2 ^ k ≠ 1) (n : ℕ) :
    ∃ m, n ≤ m ∧ code z m ≠ code z (m + 1) := by
  by_contra! hs
  apply hd n
  refine eq_one_of_re_doubling_nonneg (by simp [norm_pow, hz]) ?_
  intro j
  rw [← pow_mul, ← pow_add]
  generalize hk : n + j = k
  have h := hs k (by omega)
  have hi := ne_real_of_nondyadic hz hd k
  unfold code digit at h
  rw [pow_succ (2 : ℕ), pow_mul, sq (z ^ 2 ^ k), Complex.mul_im] at h
  have he : (0 < (z ^ 2 ^ k).im) ↔ 0 < (z ^ 2 ^ k).re * (z ^ 2 ^ k).im +
      (z ^ 2 ^ k).im * (z ^ 2 ^ k).re := by simpa [digit] using h
  by_contra! hneg
  rcases hi.lt_or_gt with hlt | hgt
  · exact hlt.not_ge (he.mpr (by nlinarith [mul_pos_of_neg_of_neg hneg hlt])).le
  · exact (he.mp hgt).not_ge (by nlinarith [mul_neg_of_neg_of_pos hneg hgt])

theorem not_summable_changes (hz : ‖z‖ = 1) (hd : ∀ k : ℕ, z ^ 2 ^ k ≠ 1)
    (hp : ∀ p : ℕ, 0 < p → z ^ 2 ^ p ≠ z) :
    ¬ Summable fun N => if code z N ≠ code z (N + 1) then
      ((1 : ℝ) / 2) ^ borderCount (code z) N else 0 :=
  not_summable_blockEnds (code_not_periodic hz hd hp) (code_not_eventually_const hz hd)

end

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## Critical returns to pullback components and borders
-/

section

open Set Metric Filter Topology Real

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

variable {U : Set ℂ} {Ψ Θ : ℂ → ℂ} {lam ζ x y : ℂ}

theorem mem_rhp_of_notMem_slit (hl : 0 < lam.re) (hx : x ≠ 0) (h : x ∉ slit lam)
    (hx' : ‖x‖ < outR lam) (hf : ‖cub lam x‖ < outR lam) : x ∈ rhp := by
  have h1 : 0 ≤ x.re :=
    le_of_not_gt fun h' => h (gate_subset_slit lam ⟨h', mem_ball_zero_iff.2 hx'⟩)
  refine h1.lt_of_ne fun he => ?_
  have hi : x.im ≠ 0 := fun h' => hx (Complex.ext he.symm h')
  have hneg : (cub lam x).re < 0 := by
    simp only [cub, Complex.add_re, Complex.mul_re, pow_succ, pow_zero, one_mul,
      Complex.mul_im, ← he]
    nlinarith [mul_pos hl (sq_pos_of_ne_zero hi)]
  exact h (mem_slit_of_cub (gate_subset_slit lam ⟨hneg, mem_ball_zero_iff.2 hf⟩))

theorem IsParam.crit_mem_room (h : IsParam U Ψ Θ) (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hw : lam ∈ clusterAt Ψ ζ) (hl : 0 < lam.re) (hd : ∀ k : ℕ, (ζ ^ 2) ^ 2 ^ k ≠ 1) (n : ℕ) :
    CubicParameterJordanBoundary.crit lam ∈ room lam n := by
  by_contra hno
  have hfr := h.clusterAt_subset_frontier hζ hw
  have hb : ∀ i, ‖critIter i lam‖ < outR lam := fun i =>
    lt_of_not_ge (h.comp.critIter_notMem_outer (frontier_subset_closure hfr) i)
  have hp : ∀ i ≥ n, critIter i lam ∈ rhp := by
    intro i hi
    have hn : critIter i lam ∉ slit lam := fun hm => hno (room_anti lam hi hm)
    have h0 : critIter i lam ≠ 0 := fun he => h.comp.critIter_notMem_basin hfr i
      (by rw [he]; exact zero_mem_basin lam)
    exact mem_rhp_of_notMem_slit hl h0 hn (hb i) (by rw [← critIter_succ]; exact hb _)
  apply hd (n + 1)
  refine eq_one_of_re_doubling_nonneg (by simp [norm_pow, mem_sphere_zero_iff_norm.1 hζ]) ?_
  intro k
  rw [← pow_mul, ← pow_add, show n + 1 + k = n + k + 1 by omega]
  exact h.re_nonneg_of_iter_mem_rhp hζ hw hl (n + k) (hp _ (by omega)) (hp _ (by omega))

private theorem digit_mem_cell_aux (hl : 0 < lam.re) (hx : x ∈ ball (0 : ℂ) (rad lam))
    (hy : y ∈ ball (0 : ℂ) (rad lam)) (hxi : x.im ≠ 0) (hyi : y.im ≠ 0)
    (h1 : digit x = true) (h2 : digit y = false)
      (hm : psi lam y ∈ cell lam 1 (psi lam x)) : False := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 fun h => hxi (by simp [h])
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 fun h => hyi (by simp [h])
  have hA := phase_upper hxi h1
  have hB := phase_lower hyi h2
  have hπ : cis (2 ^ (1 : ℕ) * π) = 1 := by
    rw [pow_one, cis_two_mul, show cis π = -1 from Complex.exp_pi_mul_I]; norm_num
  have hpc := (isOpen_cell lam 1 (psi lam x)).isConnected_iff_isPathConnected.1
    (isConnected_connectedComponentIn_iff.2 (cell_left hm))
  refine not_joinedIn_of_dyadic hl hx0 (mem_ball_zero_iff.1 hx) hy0 (mem_ball_zero_iff.1 hy)
    hA.1 hA.2 hB.1 hB.2 hπ ?_
  rw [mul_cis_phase, mul_cis_phase]
  exact (hpc.joinedIn _ (cell_self (cell_left hm)) _ hm).mono fun _ hz =>
    slit_subset hl (cell_subset _ _ _ hz)

theorem digit_eq_of_mem_cell (hl : 0 < lam.re) (hx : x ∈ ball (0 : ℂ) (rad lam))
    (hy : y ∈ ball (0 : ℂ) (rad lam)) (hxi : x.im ≠ 0) (hyi : y.im ≠ 0)
    (hm : psi lam y ∈ cell lam 1 (psi lam x)) : digit x = digit y := by
  cases h1 : digit x <;> cases h2 : digit y
  · rfl
  · exact (digit_mem_cell_aux hl hy hx hyi hxi h2 h1 (cell_symm hm)).elim
  · exact (digit_mem_cell_aux hl hx hy hxi hyi h1 h2 hm).elim
  · rfl

theorem IsParam.exists_rep_in_cell (h : IsParam U Ψ Θ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hw0 : w ≠ 0) (j : ℕ) (hj : critIter j (Ψ w) ∈ room (Ψ w) 1)
    (hi : ((w ^ 2) ^ 2 ^ j).im ≠ 0) :
    ∃ u ∈ ball (0 : ℂ) (rad (Ψ w)), u.im ≠ 0 ∧ digit u = code (w ^ 2) j ∧
      psi (Ψ w) u ∈ cell (Ψ w) 1 (critIter j (Ψ w)) := by
  cases j with
  | succ j =>
    obtain ⟨hu, he⟩ := h.critIter_eq_psi hw hw0 j
    exact ⟨_, hu, hi, rfl, by rw [← he]; exact cell_self hj⟩
  | zero =>
    simp only [pow_zero, pow_one] at hi
    have hne := rad_pos (h.ne_zero hw hw0)
    have hc : w ^ 2 ∈ closure (ball (0 : ℂ) (rad (Ψ w))) := by
      rw [closure_ball _ hne.ne', mem_closedBall_zero_iff, norm_pow, h.rad_eq w hw hw0]
    have hnb := mem_closure_iff_nhdsWithin_neBot.1 hc
    have h2 : ∀ᶠ u in 𝓝 (w ^ 2), u.im ≠ 0 :=
      (isOpen_ne.preimage Complex.continuous_im).mem_nhds hi
    have h3 : ∀ᶠ u in 𝓝[ball 0 (rad (Ψ w))] (w ^ 2),
        psi (Ψ w) u ∈ cell (Ψ w) 1 (critIter 0 (Ψ w)) :=
      (h.crit w hw hw0).eventually ((isOpen_cell _ _ _).mem_nhds (cell_self hj))
    obtain ⟨u, hu, hiu, hd⟩ := (Eventually.and self_mem_nhdsWithin
      (((h2.and (eventually_digit hi)).filter_mono nhdsWithin_le_nhds).and h3) :
        ∀ᶠ u in 𝓝[ball 0 (rad (Ψ w))] (w ^ 2), u ∈ ball 0 (rad (Ψ w)) ∧
          (u.im ≠ 0 ∧ digit u = digit (w ^ 2)) ∧
            psi (Ψ w) u ∈ cell (Ψ w) 1 (critIter 0 (Ψ w))).exists
    exact ⟨u, hu, hiu.1, by simpa [code] using hiu.2, hd⟩

theorem IsParam.digit_eq_of_critIter_mem_cell (h : IsParam U Ψ Θ)
    (hw : lam ∈ clusterAt Ψ ζ) (hl : 0 < lam.re) {j k : ℕ}
    (hj : ((ζ ^ 2) ^ 2 ^ j).im ≠ 0) (hk : ((ζ ^ 2) ^ 2 ^ k).im ≠ 0)
    (hm : critIter k lam ∈ cell lam 1 (critIter j lam)) : code (ζ ^ 2) j = code (ζ ^ 2) k := by
  have hζ : ζ ≠ 0 := by rintro rfl; simp at hj
  have ev : ∀ᶠ μ in 𝓝 lam, 0 < μ.re ∧ critIter k μ ∈ cell μ 1 (critIter j μ) :=
    Eventually.and (isOpen_rhp.mem_nhds hl) (eventually_mem_cell_of_continuousAt
      (differentiable_critIter _).continuous.continuousAt
      (differentiable_critIter _).continuous.continuousAt hm)
  have hev : ∀ n : ℕ, ((ζ ^ 2) ^ 2 ^ n).im ≠ 0 → ∀ᶠ w in 𝓝 ζ,
      ((w ^ 2) ^ 2 ^ n).im ≠ 0 ∧ code (w ^ 2) n = code (ζ ^ 2) n := fun n hn => by
    have hc : Continuous fun w : ℂ => (w ^ 2) ^ 2 ^ n := by fun_prop
    exact hc.continuousAt.eventually (Eventually.and
      ((isOpen_ne.preimage Complex.continuous_im).mem_nhds hn) (eventually_digit hn))
  obtain ⟨w, hw1, ⟨hw0, ⟨hij, hdj⟩, hik, hdk⟩, hl', hm'⟩ := exists_in_cluster_neighbourhood hw
    (Eventually.and (isOpen_ne.mem_nhds hζ) ((hev j hj).and (hev k hk))) ev
  obtain ⟨u, hu, hui, hud, hum⟩ := h.exists_rep_in_cell hw1 hw0 j (cell_left hm') hij
  obtain ⟨v, hv, hvi, hvd, hvm⟩ := h.exists_rep_in_cell hw1 hw0 k (cell_subset _ _ _ hm') hik
  rw [← hdj, ← hdk, ← hud, ← hvd]
  exact digit_eq_of_mem_cell hl' hu hv hui hvi (cell_trans (cell_symm hum) (cell_trans hm' hvm))

theorem IsParam.occ_of_crit_mem_cell (h : IsParam U Ψ Θ) (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hw : lam ∈ clusterAt Ψ ζ) (hl : 0 < lam.re) (hd : ∀ k : ℕ, (ζ ^ 2) ^ 2 ^ k ≠ 1)
    {m n : ℕ} (hm : CubicParameterJordanBoundary.crit lam ∈ cell lam n (critIter m lam)) :
      Occ (code (ζ ^ 2)) m n := by
  have hi := ne_real_of_nondyadic (by rw [norm_pow, mem_sphere_zero_iff_norm.1 hζ, one_pow]) hd
  intro i hi'
  have hs : ∀ j ≤ i, critIter j lam ∈ cell lam (n - j) (critIter (m + j) lam) := by
    intro j
    induction j with
    | zero => intro _; simpa [critIter] using hm
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      rw [show n - j = n - (j + 1) + 1 by omega] at h1
      rw [critIter_succ, ← Nat.add_assoc, critIter_succ (m + j)]
      exact cub_mem_cell h1
  exact h.digit_eq_of_critIter_mem_cell hw hl (hi _) (hi _)
    (cell_anti _ _ (by omega : 1 ≤ n - i) (hs i le_rfl))

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end
