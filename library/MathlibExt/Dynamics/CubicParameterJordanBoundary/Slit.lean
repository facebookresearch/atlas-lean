/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.CubicParameterJordanBoundary.Angular
public import MathlibExt.Dynamics.CubicParameterJordanBoundary.EscapeCoordinate
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic
import Mathlib.Topology.Connected.LocallyPathConnected
import MathlibExt.Dynamics.CubicParameterJordanBoundary.Degree

/-!
# The slit domain and univalent pullbacks
-/

@[expose] public section

/-!
## The open set of orbits entering the left half-disc
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

noncomputable section

variable {lam z : ℂ}

def gate (lam : ℂ) : Set ℂ := {z : ℂ | z.re < 0} ∩ ball 0 (outR lam)

def slit (lam : ℂ) : Set ℂ := ⋃ n : ℕ, (cub lam)^[n] ⁻¹' gate lam

theorem mem_slit_iff : z ∈ slit lam ↔ ∃ n : ℕ, (cub lam)^[n] z ∈ gate lam := mem_iUnion

theorem gate_subset_slit (lam : ℂ) : gate lam ⊆ slit lam := fun _ hz =>
  mem_slit_iff.2 ⟨0, hz⟩

theorem mem_slit_of_cub (h : cub lam z ∈ slit lam) : z ∈ slit lam := by
  obtain ⟨n, hn⟩ := mem_slit_iff.1 h
  exact mem_slit_iff.2 ⟨n + 1, by rw [Function.iterate_succ_apply]; exact hn⟩

theorem isOpen_gate (lam : ℂ) : IsOpen (gate lam) :=
  (isOpen_lt Complex.continuous_re continuous_const).inter isOpen_ball

theorem isOpen_slit (lam : ℂ) : IsOpen (slit lam) :=
  isOpen_iUnion fun n => (isOpen_gate lam).preimage ((continuous_cub lam).iterate n)

theorem isOpen_slit_pairs : IsOpen {q : ℂ × ℂ | q.2 ∈ slit q.1} := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  obtain ⟨n, hn⟩ := mem_slit_iff.1 hq
  have hR : Continuous fun x : ℂ × ℂ => outR x.1 := by unfold outR; fun_prop
  have h1 := (isOpen_lt (Complex.continuous_re.comp (differentiable_uncurry_iterate n).continuous)
    continuous_const).mem_nhds (x := q) (show ((cub q.1)^[n] q.2).re < 0 from hn.1)
  have h2 := (isOpen_lt (differentiable_uncurry_iterate n).continuous.norm hR).mem_nhds (x := q)
    (mem_ball_zero_iff.1 hn.2)
  filter_upwards [h1, h2] with x hx hy using mem_slit_iff.2 ⟨n, hx, mem_ball_zero_iff.2 hy⟩

theorem slit_subset (hl : 0 < lam.re) : slit lam ⊆ (cut lam)ᶜ := by
  intro z hz hcut
  obtain ⟨n, hn⟩ := mem_slit_iff.1 hz
  have hc : (cub lam)^[n] z ∈ cut lam := preCut_mono hl (Nat.zero_le n) hcut
  have hneg : ((cub lam)^[n] z).re < 0 := hn.1
  rcases hc with h | h | h
  · rw [h, Complex.zero_re] at hneg; exact lt_irrefl _ hneg
  · exact hneg.not_ge (show 0 < ((cub lam)^[n] z).re from arc_subset_rhp hl h).le
  · exact (mem_ball_zero_iff.1 hn.2).not_ge h

theorem norm_lt_outR_of_mem_slit (hl : 0 < lam.re) (hz : z ∈ slit lam) : ‖z‖ < outR lam :=
  lt_of_not_ge fun h => slit_subset hl hz (outer_subset_cut h)

theorem isProperMap_cub (lam : ℂ) : IsProperMap (cub lam) := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_cub lam, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine isCompact_iff_isClosed_bounded.2 ⟨hK.isClosed.preimage (continuous_cub lam),
    isBounded_iff_forall_norm_le.2 ⟨‖lam‖ + R + 1, fun z hz => ?_⟩⟩
  exact (norm_le_of_cub_eq (lam := lam) (z := z) rfl).trans (by linarith [hR _ hz])

theorem component_closure_inter {V : Set ℂ} (ho : IsOpen V) {x : ℂ} :
    closure (connectedComponentIn V x) ∩ V ⊆ connectedComponentIn V x := by
  rintro y ⟨hy, hyV⟩
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.1 hy _
    (ho.connectedComponentIn.mem_nhds (mem_connectedComponentIn hyV))
  rw [connectedComponentIn_eq hz', ← connectedComponentIn_eq hz]; exact mem_connectedComponentIn hyV

theorem image_component_cub {V : Set ℂ} (ho : IsOpen V) (hc : IsPreconnected V)
    (hz : cub lam z ∈ V) : cub lam '' connectedComponentIn (cub lam ⁻¹' V) z = V := by
  have hpre := ho.preimage (continuous_cub lam)
  have hm : z ∈ cub lam ⁻¹' V := hz
  refine Subset.antisymm (image_subset_iff.2 (connectedComponentIn_subset _ _))
    (hc.subset_of_closure_inter_subset (isOpenMap_cub lam _ hpre.connectedComponentIn)
      ⟨_, hz, z, mem_connectedComponentIn hm, rfl⟩ ?_)
  rintro w ⟨hw, hw'⟩
  obtain ⟨x, hx, rfl⟩ := (isProperMap_cub lam).isClosedMap.closure_image_subset _ hw
  exact ⟨x, component_closure_inter hpre ⟨hx, hw'⟩, rfl⟩

theorem isConnected_gate (lam : ℂ) : IsConnected (gate lam) := by
  refine ((convex_halfSpace_re_lt 0).inter (convex_ball _ _)).isConnected ⟨-1, ?_, ?_⟩
  · simp
  · rw [mem_ball_zero_iff, norm_neg, norm_one]; unfold outR; linarith [norm_nonneg lam]

private theorem cub_axis_ne (hl : 0 < lam.re) {x y : ℂ} (hx : 0 < x.re) (hy : y.re = 0)
    (hs : 0 ≤ x.im * y.im) : cub lam x ≠ cub lam y := by
  intro he
  have hn : x - y ≠ 0 := sub_ne_zero.2 fun h => by rw [h, hy] at hx; exact lt_irrefl _ hx
  have hd : x + y ≠ 0 := ne_zero_of_re_pos (by simp [hy, hx])
  have h : lam = -(x + y) + x * y / (x + y) := by
    have h1 : lam * (x + y) + (x + y) ^ 2 - x * y = 0 := by
      apply mul_left_cancel₀ hn
      unfold cub at he; linear_combination he
    field_simp; linear_combination h1
  have e := congrArg Complex.re h
  rw [Complex.add_re, Complex.neg_re, Complex.div_re, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, hy] at e
  have hp := Complex.normSq_pos.2 hd
  have h2 : y.im ^ 2 < Complex.normSq (x + y) := by
    rw [Complex.normSq_apply, Complex.add_re, Complex.add_im, hy]
    nlinarith [sq_pos_of_pos hx]
  field_simp at e
  nlinarith [mul_pos hl hp, mul_lt_mul_of_pos_left h2 hx]

private theorem gate_axis (hl : 0 < lam.re) {y : ℂ} (hy : y.re = 0) (hi : y.im ≠ 0)
    (hn : ‖y‖ = 1) : cub lam y ∈ gate lam := by
  constructor
  · change (cub lam y).re < 0
    simp only [cub, Complex.add_re, Complex.mul_re, pow_succ, pow_zero, one_mul, Complex.mul_im, hy]
    nlinarith [mul_pos hl (sq_pos_of_ne_zero hi)]
  · rw [mem_ball_zero_iff]
    refine (norm_add_le (lam * y ^ 2) (y ^ 3)).trans_lt ?_
    rw [norm_mul, norm_pow, norm_pow, hn, one_pow, one_pow, mul_one]; unfold outR; linarith

private theorem gate_preimage_meets_gate (hl : 0 < lam.re) (hz : cub lam z ∈ gate lam) :
    (connectedComponentIn (cub lam ⁻¹' gate lam) z ∩ gate lam).Nonempty := by
  let C := connectedComponentIn (cub lam ⁻¹' gate lam) z
  have ho : IsOpen C := ((isOpen_gate lam).preimage (continuous_cub lam)).connectedComponentIn
  have hc : IsPreconnected C := isPreconnected_connectedComponentIn
  have hzC : z ∈ C := mem_connectedComponentIn (show z ∈ cub lam ⁻¹' gate lam from hz)
  have hC : C ⊆ cub lam ⁻¹' gate lam := connectedComponentIn_subset _ _
  by_contra hno
  have hn : ∀ x ∈ C, 0 ≤ x.re := by
    intro x hx
    by_contra! hneg
    refine hno ⟨x, hx, hneg, mem_ball_zero_iff.2 ?_⟩
    exact norm_lt_outR_of_mem_slit hl (mem_slit_of_cub (gate_subset_slit lam (hC hx)))
  have hp : ∀ x ∈ C, 0 < x.re := by
    intro x hx
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 ho x hx
    have hm : x - ((r / 2 : ℝ) : ℂ) ∈ C := by
      apply hb
      rw [mem_ball, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have h := hn _ hm
    rw [Complex.sub_re, Complex.ofReal_re] at h; linarith
  have him : ∀ x ∈ C, x.im ≠ 0 := by
    intro x hx he
    have hf : (cub lam x).re < 0 := (hC hx).1
    simp only [cub, Complex.add_re, Complex.mul_re, pow_succ, pow_zero, one_mul,
      Complex.mul_im, he, zero_mul, mul_zero, add_zero, sub_zero] at hf
    have := hp x hx;
    exact (by positivity : 0 < lam.re * (x.re * x.re) + x.re * (x.re * x.re)).not_ge
      (by nlinarith)
  have hsur : cub lam '' C = gate lam :=
    image_component_cub (isOpen_gate lam) (isConnected_gate lam).isPreconnected hz
  obtain ⟨x, hx, he⟩ := show cub lam Complex.I ∈ cub lam '' C by
    rw [hsur]; exact gate_axis hl (by simp) (by simp) (by simp)
  obtain ⟨y, hy, he'⟩ := show cub lam (-Complex.I) ∈ cub lam '' C by
    rw [hsur]; exact gate_axis hl (by simp) (by simp) (by simp)
  have hx' : x.im ≤ 0 := by
    by_contra! hpos; exact cub_axis_ne hl (hp x hx) (by simp) (by simpa using hpos.le) he
  have hy' : 0 ≤ y.im := by
    by_contra! hneg; exact cub_axis_ne hl (hp y hy) (by simp) (by simpa using hneg.le) he'
  obtain ⟨w, hw, hwe⟩ := hc.intermediate_value hx hy Complex.continuous_im.continuousOn ⟨hx', hy'⟩
  exact him _ hw hwe

private theorem isConnected_gate_union (hl : 0 < lam.re) {V : Set ℂ} (ho : IsOpen V)
    (hc : IsConnected V) (hs : gate lam ⊆ V) : IsConnected (gate lam ∪ cub lam ⁻¹' V) := by
  let W := gate lam ∪ cub lam ⁻¹' V
  obtain ⟨x, hx⟩ := (isConnected_gate lam).nonempty
  have hxW : x ∈ W := Or.inl hx
  have hG : gate lam ⊆ connectedComponentIn W x :=
    (isConnected_gate lam).isPreconnected.subset_connectedComponentIn hx subset_union_left
  have heq : W = connectedComponentIn W x := by
    refine Subset.antisymm ?_ (connectedComponentIn_subset _ _)
    rintro z (hz | hz)
    · exact hG hz
    have hi := image_component_cub ho hc.isPreconnected (show cub lam z ∈ V from hz)
    obtain ⟨y, hy, hyx⟩ := hi.ge (hs hx)
    have hy' : cub lam y ∈ gate lam := hyx.symm ▸ hx
    obtain ⟨w, hw, hwg⟩ := gate_preimage_meets_gate hl hy'
    have hw' : w ∈ connectedComponentIn (cub lam ⁻¹' V) z := by
      rw [connectedComponentIn_eq hy]
      exact connectedComponentIn_mono _ (preimage_mono hs) hw
    rw [connectedComponentIn_eq (hG hwg), ← connectedComponentIn_eq
      (connectedComponentIn_mono z (show cub lam ⁻¹' V ⊆ W from subset_union_right) hw')]
    exact mem_connectedComponentIn (Or.inr hz)
  change IsConnected W
  rw [heq]
  exact isConnected_connectedComponentIn_iff.2 hxW

def slitLevel (lam : ℂ) : ℕ → Set ℂ
  | 0 => gate lam
  | n + 1 => gate lam ∪ cub lam ⁻¹' slitLevel lam n

theorem slitLevel_mono (lam : ℂ) : Monotone (slitLevel lam) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => exact subset_union_left
  | succ n ih => exact union_subset_union_right _ (preimage_mono ih)

theorem slit_eq_iUnion (lam : ℂ) : slit lam = ⋃ n, slitLevel lam n := by
  ext z
  rw [mem_slit_iff, mem_iUnion]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    induction n generalizing z with
    | zero => exact hn
    | succ n ih => rw [Function.iterate_succ_apply] at hn; exact Or.inr (ih _ hn)
  · rintro ⟨n, hn⟩
    induction n generalizing z with
    | zero => exact ⟨0, hn⟩
    | succ n ih =>
      rcases hn with h | h
      · exact ⟨0, h⟩
      obtain ⟨k, hk⟩ := ih (z := cub lam z) h
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

theorem isOpen_slitLevel (lam : ℂ) (n : ℕ) : IsOpen (slitLevel lam n) := by
  induction n with
  | zero => exact isOpen_gate lam
  | succ n ih => exact (isOpen_gate lam).union (ih.preimage (continuous_cub lam))

theorem isConnected_slit (hl : 0 < lam.re) : IsConnected (slit lam) := by
  rw [slit_eq_iUnion]
  have hc : ∀ n, IsConnected (slitLevel lam n) := by
    intro n
    induction n with
    | zero => exact isConnected_gate lam
    | succ n ih =>
      exact isConnected_gate_union hl (isOpen_slitLevel lam n) ih
        (slitLevel_mono lam (Nat.zero_le n))
  refine IsConnected.iUnion_of_chain hc fun n => ?_
  obtain ⟨z, hz⟩ := (hc n).nonempty
  exact ⟨z, hz, slitLevel_mono lam (Nat.le_succ n) hz⟩

end

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## Connected complements of dynamical pieces
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

variable {lam z : ℂ} {V W K : Set ℂ}

theorem NoIslands.pullback (h : NoIslands V) (ho : IsOpen V)
    (hsub : cub lam ⁻¹' V ⊆ W)
    (hsep : ∀ K : Set ℂ, IsCompact K → K ⊆ Wᶜ → IsOpen (W ∪ K) →
      ∃ O : Set ℂ, IsOpen O ∧ K ⊆ O ∧ O ∩ W ⊆ cub lam ⁻¹' V) : NoIslands W := by
  intro K hc hn hs hk
  obtain ⟨O, hO, hKO, hOW⟩ := hsep K hc hs hk
  refine h _ (hc.image (continuous_cub lam)) (hn.image _) ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩ hv
    exact hs hw (hsub hv)
  · have he : V ∪ cub lam '' K = V ∪ cub lam '' (O ∩ (W ∪ K)) := by
      refine Subset.antisymm (union_subset_union_right _ (image_mono (fun w hw =>
        ⟨hKO hw, Or.inr hw⟩))) ?_
      rintro w (hv | ⟨x, ⟨hx, hw | hw⟩, rfl⟩)
      · exact Or.inl hv
      · exact Or.inl (hOW ⟨hx, hw⟩)
      · exact Or.inr ⟨x, hw, rfl⟩
    rw [he]; exact ho.union (isOpenMap_cub lam _ (hO.inter hk))

theorem NoIslands.preimage_cub (h : NoIslands V) (ho : IsOpen V) (lam : ℂ) :
    NoIslands (cub lam ⁻¹' V) := h.pullback ho subset_rfl
  (fun _ _ _ _ => ⟨univ, isOpen_univ, subset_univ _, inter_subset_right⟩)

theorem NoIslands.component (h : NoIslands V) (ho : IsOpen V) (x : ℂ) :
    NoIslands (connectedComponentIn V x) := by
  intro K hc hn hs hk
  have hsub := connectedComponentIn_subset V x
  have hKV : K ⊆ V := by
    intro y hy
    by_contra hy'
    refine h _ (hc.diff ho) ⟨y, hy, hy'⟩ (fun _ hw => hw.2) ?_
    have he : V ∪ K \ V = V ∪ (connectedComponentIn V x ∪ K) := by
      ext z
      simp only [mem_union, Set.mem_sdiff]
      have him : z ∈ connectedComponentIn V x → z ∈ V := fun hz => hsub hz
      tauto
    rw [he]; exact ho.union hk
  have hKo : IsOpen K := by
    have he : K = (connectedComponentIn V x ∪ K) ∩ (closure (connectedComponentIn V x))ᶜ := by
      ext y
      constructor
      · exact fun hy => ⟨Or.inr hy, fun hy' => hs hy (component_closure_inter ho ⟨hy', hKV hy⟩)⟩
      · rintro ⟨hy | hy, hy'⟩
        · exact absurd (subset_closure hy) hy'
        · exact hy
    rw [he]; exact hk.inter isClosed_closure.isOpen_compl
  exact noncompact_univ ℂ ((IsClopen.eq_univ ⟨hc.isClosed, hKo⟩ hn) ▸ hc)

theorem NoIslands.iUnion {S : ℕ → Set ℂ} (hS : Monotone S) (ho : ∀ n, IsOpen (S n))
    (h : ∀ n, NoIslands (S n)) : NoIslands (⋃ n, S n) := by
  intro K hc hn hs hk
  obtain ⟨O, hO, hKO, hOU, hOc⟩ :=
    exists_open_between_and_isCompact_closure hc hk subset_union_right
  have hfr : closure O \ O ⊆ ⋃ n, S n := fun x hx =>
    (hOU hx.1).resolve_right fun hx' => hx.2 (hKO hx')
  obtain ⟨m, hm⟩ := (hOc.diff hO).elim_directed_cover _ ho hfr hS.directed_le
  obtain ⟨x, hx⟩ := hn
  refine h m _ (hOc.diff (ho m)) ⟨x, subset_closure (hKO hx),
    fun hm' => hs hx (mem_iUnion.2 ⟨m, hm'⟩)⟩ (fun _ hw => hw.2) ?_
  have he : S m ∪ (closure O \ S m) = S m ∪ O := by
    refine Subset.antisymm ?_ ?_
    · rintro y (hy | hy)
      · exact Or.inl hy
      · exact Or.inr (by_contra fun hy' => hy.2 (hm ⟨hy.1, hy'⟩))
    · rintro y (hy | hy)
      · exact Or.inl hy
      exact or_iff_not_imp_left.2 fun hy' => ⟨subset_closure hy, hy'⟩
  rw [he]; exact (ho m).union hO

private theorem notMem_island (hc : IsCompact K) (hk : IsOpen (V ∪ K))
    {A : Set ℂ} (hA : IsPreconnected A) (hAb : ¬ Bornology.IsBounded A) (hAV : A ⊆ Vᶜ)
    (hz : z ∈ A) : z ∉ K := by
  intro hzK
  have h1 := isPreconnected_iff_subset_of_disjoint.1 hA (V ∪ K) Kᶜ hk hc.isClosed.isOpen_compl
    (fun y _ => (em (y ∈ K)).imp_left Or.inr) (by
      rw [eq_empty_iff_forall_notMem]
      rintro y ⟨hy, hV | hK, hK'⟩
      · exact hAV hy hV
      · exact hK' hK)
  have h2 := h1.resolve_right (fun h => h hz hzK)
  exact hAb (hc.isBounded.subset fun y hy => (h2 hy).resolve_left (hAV hy))

private theorem noIslands_gate (lam : ℂ) : NoIslands (gate lam) := by
  intro K hc hn hs hk
  obtain ⟨x, hx⟩ := hn
  by_cases h : x ∈ outer lam
  · exact notMem_island hc hk (isConnected_outer lam).isPreconnected (not_isBounded_outer lam)
      (fun y hy hy' => (mem_ball_zero_iff.1 hy'.2).not_ge hy) h hx
  have hre : 0 ≤ x.re := le_of_not_gt fun hx' => hs hx ⟨hx', mem_ball_zero_iff.2 (not_le.1 h)⟩
  refine notMem_island hc hk (convex_halfSpace_re_ge 0).isPreconnected ?_
    (fun y hy hy' => (not_lt.2 (show 0 ≤ y.re from hy)) hy'.1) hre hx
  intro hb
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  have hpos : 0 < |M| + 1 := by positivity
  have h2 := hM ((|M| + 1 : ℝ) : ℂ) (by simpa using hpos.le)
  rw [Complex.norm_of_nonneg hpos.le] at h2
  linarith [le_abs_self M]

private theorem cub_norm_eq (lam z : ℂ) : ‖cub lam z‖ = ‖z‖ ^ 2 * ‖lam + z‖ := by
  rw [show cub lam z = z ^ 2 * (lam + z) by unfold cub; ring, norm_mul, norm_pow]

private theorem ray_outer (hb : ‖lam‖ ≤ 4) (ho : cub lam z ∈ outer lam) {r : ℝ} (hr : 1 ≤ r) :
    cub lam (r * z) ∈ outer lam := by
  have hn : outR lam ≤ ‖cub lam z‖ := ho
  rw [cub_norm_eq] at hn
  have h8 : 8 ≤ ‖z‖ := by
    by_contra! h
    have hle : ‖z‖ ^ 2 * ‖lam + z‖ ≤ 8 ^ 2 * 12 := by
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h.le _) (by linarith [norm_add_le lam z])
        (norm_nonneg _) (by norm_num)
    unfold outR at hn; linarith [norm_nonneg lam]
  have hll : ‖lam‖ ≤ ‖lam + z‖ := by
    have h := norm_sub_norm_le z (-lam)
    rw [norm_neg, sub_neg_eq_add, add_comm] at h; linarith
  change outR lam ≤ _
  rw [cub_norm_eq, norm_mul, Complex.norm_of_nonneg (by linarith : 0 ≤ r)]
  refine hn.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _)
    (le_mul_of_one_le_left (norm_nonneg _) hr) _) ?_ (norm_nonneg _) (by positivity))
  have he : lam + r * z = (r : ℂ) * (lam + z) - ((r - 1 : ℝ) : ℂ) * lam := by push_cast; ring
  rw [he]
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg (sub_nonneg.2 hr),
    Complex.norm_of_nonneg (by linarith : 0 ≤ r)]
  nlinarith [mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 hll)]

private theorem island_subset_rhp (hl : 0 < lam.re) (hb : ‖lam‖ ≤ 4) {n : ℕ}
    (hc : IsCompact K) (hs : K ⊆ (slitLevel lam (n + 1))ᶜ)
    (hk : IsOpen (slitLevel lam (n + 1) ∪ K)) : K ⊆ rhp := by
  have hsub : slitLevel lam (n + 1) ⊆ slit lam := by
    rw [slit_eq_iUnion]; exact subset_iUnion _ _
  have hcut : cut lam ⊆ (slitLevel lam (n + 1))ᶜ := fun _ hx hy => slit_subset hl (hsub hy) hx
  have hnb : ¬ Bornology.IsBounded (cut lam) := fun h => not_isBounded_outer lam
    (h.subset outer_subset_cut)
  intro x hx
  have hxc : x ∉ cut lam := fun h => notMem_island hc hk
    (isConnected_cut hl).isPreconnected hnb hcut h hx
  have h0 : x ≠ 0 := fun h => hxc (Or.inl h)
  have hxr : ‖x‖ < outR lam := lt_of_not_ge fun h => hxc (outer_subset_cut h)
  have hxn : 0 ≤ x.re := le_of_not_gt fun h => hs hx (Or.inl ⟨h, mem_ball_zero_iff.2 hxr⟩)
  refine hxn.lt_of_ne fun he => ?_
  have hxi : x.im ≠ 0 := fun h => h0 (Complex.ext he.symm h)
  have hneg : (cub lam x).re < 0 := by
    simp only [cub, Complex.add_re, Complex.mul_re, pow_succ, pow_zero, one_mul,
      Complex.mul_im, ← he]
    nlinarith [mul_pos hl (sq_pos_of_ne_zero hxi)]
  have hout : cub lam x ∈ outer lam := by
    by_contra hno
    exact hs hx (Or.inr (slitLevel_mono lam (Nat.zero_le n)
      (show cub lam x ∈ gate lam from ⟨hneg, mem_ball_zero_iff.2 (not_le.1 hno)⟩)))
  have hp : IsPreconnected ((fun r : ℝ => (r : ℂ) * x) '' Ici 1) :=
    isPreconnected_Ici.image _ (by fun_prop)
  refine notMem_island hc hk hp ?_ ?_ ⟨1, le_rfl, by simp⟩ hx
  · intro hb'
    obtain ⟨M, hM⟩ := hb'.exists_norm_le
    have hx0 := norm_pos_iff.2 h0
    obtain ⟨r, hr⟩ := exists_gt (max 1 (M / ‖x‖))
    have hr1 := (le_max_left _ _).trans_lt hr
    have hr2 := (div_lt_iff₀ hx0).1 ((le_max_right _ _).trans_lt hr)
    have h1 := hM _ ⟨r, hr1.le, rfl⟩
    rw [norm_mul, Complex.norm_of_nonneg (by linarith : 0 ≤ r)] at h1
    exact hr2.not_ge h1
  · rintro _ ⟨r, hr, rfl⟩ (h | h)
    · have h' : ((r : ℂ) * x).re < 0 := h.1
      rw [Complex.re_ofReal_mul, ← he, mul_zero] at h'; exact lt_irrefl _ h'
    · refine slit_subset hl (hsub (slitLevel_mono lam (Nat.le_succ n) h)) ?_
      exact outer_subset_cut (ray_outer hb hout hr)

theorem noIslands_slit (hl : 0 < lam.re) (hb : ‖lam‖ ≤ 4) : NoIslands (slit lam) := by
  rw [slit_eq_iUnion]
  refine NoIslands.iUnion (slitLevel_mono lam) (isOpen_slitLevel lam) ?_
  intro n
  induction n with
  | zero => exact noIslands_gate lam
  | succ n ih =>
    refine ih.pullback (lam := lam) (isOpen_slitLevel lam n)
      subset_union_right (fun K hc hs hk => ⟨rhp, isOpen_rhp, island_subset_rhp hl hb hc hs hk, ?_⟩)
    rintro z ⟨hz, hg | hg⟩
    · exact absurd hg.1 (not_lt.2 (show 0 < z.re from hz).le)
    · exact hg

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## Univalent pullbacks of a domain avoiding the critical values
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

variable {V : Set ℂ} {lam z : ℂ}

private theorem exists_root_at (h : NoIslands V) (ho : IsOpen V) (hc : IsPreconnected V)
    {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f V) (hf : ∀ y ∈ V, f y ≠ 0) {n : ℕ} (hn : 0 < n)
    {y a : ℂ} (hy : y ∈ V) (ha : a ^ n = f y) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g V ∧ g y = a ∧ ∀ x ∈ V, g x ^ n = f x := by
  obtain ⟨L, hL, hLe⟩ := exists_log ho hc (h.isConnected_compl ho) hd hf
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨fun x => a * Complex.exp ((L x - L y) / n),
    ((hL.sub (differentiableOn_const _)).div_const _).cexp.const_mul _, by simp, fun x hx => ?_⟩
  rw [mul_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hn', Complex.exp_sub, ha,
    hLe y hy, hLe x hx, mul_div_cancel₀ _ (Complex.exp_ne_zero _)]

private theorem cardano_identity {u v a : ℂ} (huv : u * v = a ^ 2) :
    cub (3 * a) (u + v - a) = u ^ 3 + v ^ 3 + 2 * a ^ 3 := by
  unfold cub
  linear_combination 3 * (u + v) * huv

private theorem cardano_seed (a z : ℂ) : ∃ u v : ℂ, u + v - a = z ∧ u * v = a ^ 2 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((z + a) ^ 2 - 4 * a ^ 2) (show 0 < 2 by decide)
  exact ⟨(z + a + w) / 2, (z + a - w) / 2, by ring, by linear_combination -hw / 4⟩

private theorem exists_right_inverse (h : NoIslands V) (ho : IsOpen V) (hc : IsPreconnected V)
    (hl : lam ≠ 0) (hzero : 0 ∉ V) (hval : critVal lam ∉ V) (hz : cub lam z ∈ V) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g V ∧ g (cub lam z) = z ∧ ∀ t ∈ V, cub lam (g t) = t := by
  let a := lam / 3
  have he : lam = 3 * a := by dsimp [a]; ring
  have ha : a ≠ 0 := div_ne_zero hl (by norm_num)
  have hcrit : critVal lam = 4 * a ^ 3 := by rw [critVal_eq, he]; ring
  obtain ⟨u, v, huv, hp⟩ := cardano_seed a z
  have hu : u ≠ 0 := fun hu => pow_ne_zero 2 ha (by rw [← hp, hu, zero_mul])
  have hsum : cub lam z = u ^ 3 + v ^ 3 + 2 * a ^ 3 := by
    rw [he, ← huv]; exact cardano_identity hp
  let D := fun t : ℂ => t * (t - 4 * a ^ 3)
  have hD : DifferentiableOn ℂ D V := by unfold D; fun_prop
  have hdn : ∀ t ∈ V, D t ≠ 0 := fun t ht => mul_ne_zero (fun e => hzero (e ▸ ht))
    (sub_ne_zero.2 fun e => hval (by rw [hcrit, ← e]; exact ht))
  have hinit : (u ^ 3 - v ^ 3) ^ 2 = D (cub lam z) := by
    unfold D
    rw [hsum]
    have h' := congrArg (fun x : ℂ => x ^ 3) hp
    linear_combination -4 * h'
  obtain ⟨d, hd, hdz, hd2⟩ := exists_root_at h ho hc hD hdn (by decide : 0 < 2) hz hinit
  let b := fun t : ℂ => (t - 2 * a ^ 3 + d t) / 2
  let c := fun t : ℂ => (t - 2 * a ^ 3 - d t) / 2
  have hb : DifferentiableOn ℂ b V := by unfold b; fun_prop
  have hbc : ∀ t ∈ V, b t * c t = (a ^ 2) ^ 3 := by
    intro t ht
    have H := hd2 t ht
    unfold D at H
    unfold b c; linear_combination -H / 4
  have hbn : ∀ t ∈ V, b t ≠ 0 := fun t ht he' => pow_ne_zero 3 (pow_ne_zero 2 ha)
    (by rw [← hbc t ht, he', zero_mul])
  have hbz : u ^ 3 = b (cub lam z) := by
    unfold b; rw [hdz, hsum]; ring
  obtain ⟨p, hpd, hpz, hp3⟩ := exists_root_at h ho hc hb hbn (by decide : 0 < 3) hz hbz
  have hpn : ∀ t ∈ V, p t ≠ 0 := fun t ht he' => hbn t ht (by rw [← hp3 t ht, he']; norm_num)
  let q := fun t : ℂ => a ^ 2 / p t
  have hqd : DifferentiableOn ℂ q V := (differentiableOn_const _).div hpd hpn
  have hpq : ∀ t ∈ V, p t * q t = a ^ 2 := fun t ht => mul_div_cancel₀ _ (hpn t ht)
  refine ⟨fun t => p t + q t - a, (hpd.add hqd).sub (differentiableOn_const _), ?_, ?_⟩
  · have hqz : q (cub lam z) = v := by
      apply mul_left_cancel₀ hu
      rw [hp, ← hpz, hpq _ hz]
    change p (cub lam z) + q (cub lam z) - a = z
    rw [hpz, hqz, huv]
  intro t ht
  have hq3 : q t ^ 3 = c t := by
    apply mul_left_cancel₀ (hbn t ht)
    rw [hbc t ht, ← hp3 t ht, ← mul_pow, hpq t ht]
  rw [he, cardano_identity (hpq t ht), hp3 t ht, hq3]
  unfold b c; ring

theorem cub_not_critical_of_avoids (hzero : 0 ∉ V) (hval : critVal lam ∉ V)
    (hz : cub lam z ∈ V) : z * (3 * z + 2 * lam) ≠ 0 := by
  intro h
  rcases mul_eq_zero.1 h with h | h
  · rw [h, cub_zero] at hz; exact hzero hz
  · have he : z = crit lam := by unfold crit; linear_combination h / 3
    rw [he] at hz; exact hval hz

theorem cub_injOn_component (h : NoIslands V) (ho : IsOpen V) (hc : IsPreconnected V)
    (hl : lam ≠ 0) (hzero : 0 ∉ V) (hval : critVal lam ∉ V) (hz : cub lam z ∈ V) :
    InjOn (cub lam) (connectedComponentIn (cub lam ⁻¹' V) z) := by
  obtain ⟨g, hg, hg0, hge⟩ := exists_right_inverse h ho hc hl hzero hval hz
  let W := cub lam ⁻¹' V
  have hW : IsOpen W := ho.preimage (continuous_cub lam)
  have hzW : z ∈ W := hz
  let F := g ∘ cub lam
  have hF : DifferentiableOn ℂ F W := hg.comp (differentiable_cub lam).differentiableOn
    (fun _ hx => hx)
  have hez : F z = z := hg0
  let d := fun x : ℂ => lam * (F x + x) + F x ^ 2 + F x * x + x ^ 2
  have hd : ContinuousAt d z := by
    have := (hF.differentiableAt (hW.mem_nhds hzW)).continuousAt
    unfold d; fun_prop
  have hdn : d z ≠ 0 := by
    have he : d z = z * (3 * z + 2 * lam) := by dsimp only [d]; rw [hez]; ring
    rw [he]; exact cub_not_critical_of_avoids hzero hval hz
  have hev : F =ᶠ[𝓝 z] id := by
    filter_upwards [hW.mem_nhds hzW, hd.eventually (isOpen_ne.mem_nhds hdn)] with x hx hd'
    have he : cub lam (F x) = cub lam x := hge _ hx
    have h1 : (F x - x) * d x = 0 := by
      unfold d; unfold cub at he; linear_combination he
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hd')
  have hInv : EqOn F id (connectedComponentIn W z) :=
    ((hF.analyticOnNhd hW).mono
      (connectedComponentIn_subset _ _)).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_id isPreconnected_connectedComponentIn (mem_connectedComponentIn hzW) hev
  intro x hx y hy he
  exact (hInv hx).symm.trans ((congrArg g he).trans (hInv hy))

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## Degree bounds for one pullback
-/

section

open Set Metric Filter Topology Real

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

variable {V : Set ℂ} {lam x y z : ℂ}

theorem not_connected_preimage_slit (hl : 0 < lam.re) : ¬ IsConnected (cub lam ⁻¹' slit lam) := by
  intro hc
  have hn := ne_zero_of_re_pos hl
  have hψ := isInvCoord_psi hn
  obtain ⟨r, hr, hr'⟩ := exists_between (rad_pos hn)
  have hr2 : r ^ 2 < rad lam := by nlinarith [rad_pos hn, rad_le_one hn]
  have hr4 : (r ^ 2) ^ 2 < rad lam := by nlinarith [rad_pos hn, rad_le_one hn, sq_nonneg r]
  have hnr : 0 < r ^ 2 := by positivity
  have hm := neg_ofReal_mem_ball hnr.le hr2
  have hneg : (psi lam (-((r ^ 2 : ℝ) : ℂ))).re < 0 := by
    refine lt_of_le_of_ne (le_of_not_gt (psi_neg_notMem_rhp hl hnr hr2)) ?_
    intro he
    apply cub_notMem_rhp_of_re_eq_zero hl.le he
    rw [hψ.conj _ hm, neg_sq, ← Complex.ofReal_pow]
    exact psi_mem_rhp hl (by positivity) hr4
  have hg : psi lam (-((r ^ 2 : ℝ) : ℂ)) ∈ gate lam := by
    have h1 := basin_subset_ball _ (hψ.mem_basin (rad_le_one hn) (rad_pos hn) hm)
    exact ⟨hneg, ball_subset_ball (by unfold outR; linarith) h1⟩
  have hi : cis (π / 2) = Complex.I := by
    unfold cis; push_cast; exact Complex.exp_pi_div_two_mul_I
  have hj : cis (π + π / 2) = -Complex.I := by
    rw [cis_add, hi, show cis π = -1 from Complex.exp_pi_mul_I, neg_one_mul]
  have hmem : ∀ s, cis s ^ 2 = -1 → psi lam (r * cis s) ∈ cub lam ⁻¹' slit lam := by
    intro s hs
    rw [mem_preimage, hψ.conj _ (mul_cis_mem_ball hr.le hr' _), mul_pow, hs,
      mul_neg_one, ← Complex.ofReal_pow]
    exact gate_subset_slit lam hg
  have hp := ((isOpen_slit lam).preimage (continuous_cub lam)).isConnected_iff_isPathConnected.1 hc
  have hp' := hp.joinedIn _ (hmem (π / 2) (by rw [hi, Complex.I_sq]))
    _ (hmem (π + π / 2) (by rw [hj, neg_sq, Complex.I_sq]))
  have hπ : cis (2 ^ (1 : ℕ) * π) = 1 := by
    rw [pow_one, cis_two_mul, show cis π = -1 from Complex.exp_pi_mul_I]; norm_num
  refine not_joinedIn_of_dyadic hl hr hr' hr hr' (by positivity) (by linarith [pi_pos])
    (by linarith [pi_pos]) (by linarith [pi_pos]) hπ (hp'.mono ?_)
  exact fun _ hz => slit_subset hl hz

theorem exists_outside_component (hl : 0 < lam.re) (hz : cub lam z ∈ slit lam) (hy : y ∈ slit lam) :
    ∃ x, x ∉ connectedComponentIn (cub lam ⁻¹' slit lam) z ∧ cub lam x = y := by
  let W := cub lam ⁻¹' slit lam
  have hne : ¬ W ⊆ connectedComponentIn W z := by
    intro hs
    have he := hs.antisymm (connectedComponentIn_subset _ _)
    apply not_connected_preimage_slit hl
    change IsConnected W
    rw [he]; exact isConnected_connectedComponentIn_iff.2 hz
  obtain ⟨u, hu, hu'⟩ := not_subset.1 hne
  have hs := image_component_cub (isOpen_slit lam) (isConnected_slit hl).isPreconnected
    (show cub lam u ∈ slit lam from hu)
  obtain ⟨w, hw, hwe⟩ := hs.ge hy
  refine ⟨w, fun h => hu' ?_, hwe⟩
  rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hw]; exact mem_connectedComponentIn hu

theorem crit_separation (hl : 0 < lam.re) :
    lam / 3 ∉ connectedComponentIn (cub lam ⁻¹' slit lam) (crit lam) := by
  intro h
  have hc : crit lam ∈ cub lam ⁻¹' slit lam := by
    by_contra hno
    rw [connectedComponentIn_eq_empty hno] at h; exact h
  obtain ⟨x, hx, he⟩ := exists_outside_component hl (show cub lam (crit lam) ∈ slit lam from hc) hc
  have hxne : x ≠ crit lam := fun heq => hx (heq.symm ▸ mem_connectedComponentIn hc)
  exact hx (by rw [fiber_critVal he hxne]; exact h)

theorem encard_cub_le_two (hl : 0 < lam.re) (hs : V ⊆ slit lam) (hz : cub lam z ∈ V) (y : ℂ) :
    (connectedComponentIn (cub lam ⁻¹' V) z ∩ cub lam ⁻¹' {y}).encard ≤ 2 := by
  let W := connectedComponentIn (cub lam ⁻¹' V) z
  let F := W ∩ cub lam ⁻¹' {y}
  change F.encard ≤ 2
  by_cases h : F.Subsingleton
  · exact (encard_le_one_iff_subsingleton.2 h).trans (by norm_num)
  obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.1 h
  have hay : cub lam a = y := ha.2
  have hby : cub lam b = y := hb.2
  have hy : y ∈ slit lam := by
    rw [← hay]; exact hs (connectedComponentIn_subset (cub lam ⁻¹' V) z ha.1)
  obtain ⟨w, hw, hwe⟩ := exists_outside_component hl (hs hz) hy
  have hw' : w ∉ W := fun h => hw (connectedComponentIn_mono _ (preimage_mono hs) h)
  have hsub : F ⊆ {a, b} := by
    intro u hu
    have h1 := eq_of_three_roots hay hby hwe hab (fun h => hw' (h ▸ ha.1))
      (fun h => hw' (h ▸ hb.1)) (show cub lam u = y from hu.2)
    rcases h1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (h ▸ hu.1) hw'
  refine (encard_mono hsub).trans ?_
  rw [encard_insert_of_notMem (by simpa using hab), encard_singleton]; norm_num

private theorem cub_injOn_component_of_val_mem (hl : 0 < lam.re) (ho : IsOpen V)
    (hc : IsPreconnected V) (hs : V ⊆ slit lam) (hval : critVal lam ∈ V)
    (hcrit : crit lam ∉ connectedComponentIn (cub lam ⁻¹' V) z) :
    InjOn (cub lam) (connectedComponentIn (cub lam ⁻¹' V) z) := by
  let W := connectedComponentIn (cub lam ⁻¹' V) z
  have hpre := ho.preimage (continuous_cub lam)
  have hW : IsOpen W := hpre.connectedComponentIn
  have hsub : W ⊆ cub lam ⁻¹' V := connectedComponentIn_subset _ _
  have hbound : Bornology.IsBounded W := by
    refine isBounded_iff_forall_norm_le.2 ⟨outR lam, fun w hw => ?_⟩
    exact (norm_lt_outR_of_mem_slit hl (mem_slit_of_cub (hs (hsub hw)))).le
  let M := {t : ℂ | ∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ cub lam a = t ∧ cub lam b = t}
  have hopen : IsOpen M := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨a, ha, b, hb, hne, rfl, he⟩
    obtain ⟨U, U', hU, hU', haU, hbU, hd⟩ := t2_separation hne
    have h1 := (isOpenMap_cub lam).image_mem_nhds ((hU.inter hW).mem_nhds ⟨haU, ha⟩)
    have h2 := (isOpenMap_cub lam).image_mem_nhds ((hU'.inter hW).mem_nhds ⟨hbU, hb⟩)
    rw [he] at h2
    filter_upwards [h1, h2] with t ht ht'
    obtain ⟨p, hp, he⟩ := ht
    obtain ⟨q, hq, he'⟩ := ht'
    exact ⟨p, hp.2, q, hq.2, fun h => disjoint_left.1 hd hp.1 (h ▸ hq.1), he, he'⟩
  have hclosed : closure M ∩ V ⊆ M := by
    let d := fun p : ℂ × ℂ => lam * (p.1 + p.2) + p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2
    let K := (closure W ×ˢ closure W) ∩ {p | d p = 0}
    have hK : IsCompact K := (hbound.isCompact_closure.prod hbound.isCompact_closure).inter_right
      (isClosed_eq (by unfold d; fun_prop) continuous_const)
    have hM : M ⊆ (cub lam ∘ Prod.fst) '' K := by
      rintro _ ⟨a, ha, b, hb, hne, rfl, he⟩
      refine ⟨(a, b), ⟨⟨subset_closure ha, subset_closure hb⟩, ?_⟩, rfl⟩
      change lam * (a + b) + a ^ 2 + a * b + b ^ 2 = 0
      apply mul_left_cancel₀ (sub_ne_zero.2 hne)
      unfold cub at he; linear_combination -he
    rintro t ⟨hm, ht⟩
    obtain ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hd⟩, he⟩ := closure_minimal hM
      (hK.image ((continuous_cub lam).comp continuous_fst)).isClosed hm
    change cub lam a = t at he
    change lam * (a + b) + a ^ 2 + a * b + b ^ 2 = 0 at hd
    have he' : cub lam b = t := by
      rw [← he]; unfold cub; linear_combination (b - a) * hd
    have haW : a ∈ W := component_closure_inter hpre ⟨ha, show cub lam a ∈ V by rwa [he]⟩
    have hbW : b ∈ W := component_closure_inter hpre ⟨hb, show cub lam b ∈ V by rwa [he']⟩
    refine ⟨a, haW, b, hbW, ?_, he, he'⟩
    rintro rfl
    have hzero : a * (3 * a + 2 * lam) = 0 := by linear_combination hd
    rcases mul_eq_zero.1 hzero with h0 | h0
    · rw [h0, cub_zero] at he
      exact slit_subset hl (hs ht) (Or.inl he.symm)
    · have heq : a = crit lam := by unfold crit; linear_combination h0 / 3
      exact hcrit (heq ▸ haW)
  intro a ha b hb he
  by_contra hne
  have hm : cub lam a ∈ M := ⟨a, ha, b, hb, hne, rfl, he.symm⟩
  have hMV : V ⊆ M := hc.subset_of_closure_inter_subset hopen ⟨_, hsub ha, hm⟩ hclosed
  obtain ⟨p, hp, q, hq, hne', he1, he2⟩ := hMV hval
  have hp' := fiber_critVal he1 (fun he => hcrit (he ▸ hp))
  have hq' := fiber_critVal he2 (fun he => hcrit (he ▸ hq))
  exact hne' (hp'.trans hq'.symm)

theorem cub_injOn_of_notMem_component (hl : 0 < lam.re) (ho : IsOpen V)
    (hc : IsPreconnected V) (hs : V ⊆ slit lam) (h : NoIslands V) (hz : cub lam z ∈ V)
    (hcrit : crit lam ∉ connectedComponentIn (cub lam ⁻¹' V) z) :
    InjOn (cub lam) (connectedComponentIn (cub lam ⁻¹' V) z) := by
  by_cases hv : critVal lam ∈ V
  · exact cub_injOn_component_of_val_mem hl ho hc hs hv hcrit
  · exact cub_injOn_component h ho hc (ne_zero_of_re_pos hl)
      (fun hv => slit_subset hl (hs hv) (Or.inl rfl)) hv hz

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end
