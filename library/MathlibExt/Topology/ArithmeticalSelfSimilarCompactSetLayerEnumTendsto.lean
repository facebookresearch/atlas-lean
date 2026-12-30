/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ArithmeticalSelfSimilarCompactSet
import
  MathlibExt.Topology.ArithmeticalSelfSimilarCompactSetIsArithmeticalCompactSetDerivedSetIterate
import MathlibExt.Topology.ArithmeticalSelfSimilarCompactSetUnionLayers
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Limits between consecutive layers of a self-similar compact set

The block infima of the enumeration of one layer form the enumeration of the
next layer: `isSelfSimilarCompactSet_layer_enum_tendsto` shows that, for a
self-similar compact set, the values of a layer enumeration along a block
$\omega \alpha + n$ tend to the corresponding point of the next layer.

For a self-similar compact set of module $\mu$ and ratio $\rho$ admitting strictly decreasing
enumerations of all layers by the ordinals below $\omega^\omega$, those enumerations force
$\mu > 0$. For each such ordinal $\alpha$, the block $\omega \alpha + n$ in layer $\mu-1$ tends
to the corresponding point of layer zero divided by $\rho$. To identify the limit, scale the
enumeration of layer $\mu$ and use uniqueness of decreasing enumerations of a fixed range.

## References

* J. Arias de Reyna, *Arithmetical Self-Similar Compact Sets*, INTEGERS 24 (2024), Article A21,
  pp. 1–22, Proposition 2 (proof of (2), p. 3) and Proposition 4 (last displayed limit, pp. 4–5).
  https://doi.org/10.5281/zenodo.10680405
-/

namespace MetaMathlibExt

open Ordinal Filter Topology Set

namespace isSelfSimilarCompactSet_layer_enum_tendsto

/-- A nonempty well-founded subset of the reals has a greatest element. -/
private theorem exists_isMax {X : Set ℝ} (hX : X.WellFoundedOn (· > ·))
    (hne : X.Nonempty) : ∃ m ∈ X, ∀ w ∈ X, w ≤ m := by
  obtain ⟨m, hm⟩ := WellFoundedOn.exists_maximal hX hne
  refine ⟨m, hm.1, fun w hw => ?_⟩
  by_contra hlt
  exact (lt_irrefl m) (lt_of_lt_of_le (not_le.mp hlt) (hm.2 hw (not_le.mp hlt).le))

/-- An accumulation point `y` of a set `X` of reals that is well-founded for `>` is approached
from above: for every `b > y` there is a point of `X` strictly between `y` and `b`. -/
private theorem exists_gt_of_mem_derivedSet {X : Set ℝ} (hX : X.WellFoundedOn (· > ·))
    {y b : ℝ} (hy : y ∈ derivedSet X) (hb : y < b) : ∃ z ∈ X, y < z ∧ z < b := by
  obtain ⟨m, hmy, hm⟩ : ∃ m < y, ∀ w ∈ X, w < y → w ≤ m := by
    rcases (X ∩ Iio y).eq_empty_or_nonempty with h | h
    · exact ⟨y - 1, sub_one_lt y, fun w hw hwy => (h.subset ⟨hw, hwy⟩).elim⟩
    · obtain ⟨m, hm, hmax⟩ := exists_isMax (hX.subset inter_subset_left) h
      exact ⟨m, hm.2, fun w hw hwy => hmax w ⟨hw, hwy⟩⟩
  obtain ⟨w, ⟨⟨hmw, hwb⟩, hwX⟩, hne⟩ := accPt_iff_nhds.mp hy _ (Ioo_mem_nhds hmy hb)
  exact ⟨w, hwX, hne.lt_or_gt.resolve_left fun h => (hm w hwX h).not_gt hmw, hwb⟩

/-- The infimum of one block of the enumeration. -/
private noncomputable def blockInf (s : Ordinal.{0} → ℝ) (α : Ordinal.{0}) : ℝ :=
  sInf (Set.range fun n : ℕ => s (ω * α + n))

section

variable {K : Set ℝ} {μ : ℕ} {ρ : ℝ} {u : ℕ} {s : Ordinal.{0} → ℝ} {α β : Ordinal.{0}} {z : ℝ}
  (hK : IsSelfSimilarCompactSet K μ ρ) (hs : StrictAntiOn s (Set.Iio (ω ^ ω)))
  (hsK : s '' Set.Iio (ω ^ ω) = selfSimilarLayer K u)

/-- If `α < β`, then every index `ω * α + n` of the block `α` is below `ω * β`. -/
private theorem block_lt_mul (h : α < β) (n : ℕ) : ω * α + n < ω * β := by
  simpa using opow_mul_add_lt_opow_mul (b := ω) (u := 1) (by simp) h

/-- If `α < ω ^ ω`, then every index `ω * α + n` of the block `α` is below `ω ^ ω`. -/
private theorem block_lt (hα : α < ω ^ ω) (n : ℕ) : ω * α + n < ω ^ ω := by
  simpa only [← opow_one_add, one_add_omega0] using block_lt_mul hα n

include hs in
private theorem strictAnti_block (hα : α < ω ^ ω) : StrictAnti fun n : ℕ => s (ω * α + n) :=
  fun m n h => hs (block_lt hα m) (block_lt hα n) (by gcongr)

include hK in
private theorem X_subset_K : derivedSet^[u] K ⊆ K :=
  Monotone.antitone_iterate_of_map_le (fun _ _ => derivedSet_mono _ _)
    ((isClosed_iff_derivedSet_subset K).mp (hK.isCompact_iterate_derivedSet 0).isClosed) u.zero_le

include hK in
private theorem X_wf : (derivedSet^[u] K).WellFoundedOn (· > ·) :=
  hK.2.2.2.2.1.subset (X_subset_K hK)

include hsK

private theorem s_mem_X (hβ : β < ω ^ ω) : s β ∈ derivedSet^[u] K :=
  (hsK.subset (mem_image_of_mem s hβ)).1

private theorem s_not_mem_derived (hβ : β < ω ^ ω) : s β ∉ derivedSet (derivedSet^[u] K) := by
  rw [← Function.iterate_succ_apply' derivedSet u K]
  exact (hsK.subset (mem_image_of_mem s hβ)).2

include hK

private theorem bddBelow_block (hα : α < ω ^ ω) :
    BddBelow (Set.range fun n : ℕ => s (ω * α + n)) :=
  ⟨0, forall_mem_range.mpr fun n => hK.2.2.2.1 (X_subset_K hK (s_mem_X hsK (block_lt hα n)))⟩

private theorem blockInf_le (hα : α < ω ^ ω) (n : ℕ) : blockInf s α ≤ s (ω * α + n) :=
  ciInf_le (bddBelow_block hK hsK hα) n

/-- If `K` is a self-similar compact set and `s` maps the ordinals below `ω ^ ω` onto its layer
of index `u`, then every point `z` of the derived set of `derivedSet^[u] K` is approached from
above by that layer: for every `b > z` some `s β` with `β < ω ^ ω` lies strictly between `z`
and `b`. -/
private theorem exists_layer_between (hz : z ∈ derivedSet (derivedSet^[u] K)) {b : ℝ}
    (hb : z < b) : ∃ β < ω ^ ω, z < s β ∧ s β < b := by
  obtain ⟨m, ⟨hmX, hm⟩, hmax⟩ := exists_isMax ((X_wf hK).subset inter_subset_left)
    (show (derivedSet^[u] K ∩ Ioo z b).Nonempty from exists_gt_of_mem_derivedSet (X_wf hK) hz hb)
  obtain ⟨β, hβ, rfl⟩ : m ∈ s '' Iio (ω ^ ω) := by
    rw [hsK, selfSimilarLayer, Function.iterate_succ_apply']
    refine ⟨hmX, fun h => ?_⟩
    obtain ⟨p, hpX, hmp, hpb⟩ := exists_gt_of_mem_derivedSet (X_wf hK) h hm.2
    exact (hmax p ⟨hpX, hm.1.trans hmp, hpb⟩).not_gt hmp
  exact ⟨β, hβ, hm⟩

include hs

private theorem block_tendsto (hα : α < ω ^ ω) :
    Tendsto (fun n : ℕ => s (ω * α + n)) atTop (𝓝 (blockInf s α)) :=
  tendsto_atTop_ciInf (strictAnti_block hs hα).antitone (bddBelow_block hK hsK hα)

private theorem blockInf_lt (hα : α < ω ^ ω) (n : ℕ) : blockInf s α < s (ω * α + n) :=
  (blockInf_le hK hsK hα (n + 1)).trans_lt (strictAnti_block hs hα n.lt_succ_self)

private theorem blockInf_mem_derived (hα : α < ω ^ ω) :
    blockInf s α ∈ derivedSet (derivedSet^[u] K) :=
  accPt_iff_frequently.mpr <| (block_tendsto hK hs hsK hα).frequently <| .of_forall fun n =>
    ⟨(blockInf_lt hK hs hsK hα n).ne', s_mem_X hsK (block_lt hα n)⟩

private theorem blockInf_strictAnti : StrictAntiOn (blockInf s) (Set.Iio (ω ^ ω)) := by
  intro α hα β hβ h
  refine (blockInf_le hK hsK hβ 0).trans_lt ((le_ciInf fun n => ?_).lt_of_ne fun heq => ?_)
  · exact hs.antitoneOn (block_lt hα n) (block_lt hβ 0)
      ((block_lt_mul h n).le.trans le_self_add)
  · exact s_not_mem_derived hsK (block_lt hβ 0) (heq ▸ blockInf_mem_derived hK hs hsK hα)

/-- Let `K` be a self-similar compact set and let `s` be strictly decreasing on the ordinals below
`ω ^ ω`, with image the layer of `K` of index `u`. If `α < ω ^ ω` and a point `z` of the derived
set of `derivedSet^[u] K` lies below the first point `s (ω * α)` of the block `α`, then `z` is at
most the infimum of that block. -/
private theorem le_blockInf_of_lt (hα : α < ω ^ ω) (hz : z ∈ derivedSet (derivedSet^[u] K))
    (h : z < s (ω * α)) : z ≤ blockInf s α := by
  refine le_ciInf fun n => le_of_lt ?_
  induction n with
  | zero => simpa using h
  | succ n ih =>
    obtain ⟨γ, hγ, hzγ, hγn⟩ := exists_layer_between hK hsK hz ih
    refine hzγ.trans_le (hs.antitoneOn (block_lt hα (n + 1)) hγ ?_)
    rw [Nat.cast_succ, ← add_assoc]
    exact Order.add_one_le_of_lt ((hs.lt_iff_gt hγ (block_lt hα n)).mp hγn)

/-- Let `K` be a self-similar compact set and let `s` be strictly decreasing on the ordinals below
`ω ^ ω`, with image the layer of `K` of index `u`. Every point `z` of the derived set of
`derivedSet^[u] K` that is not an accumulation point of that derived set is the infimum of the
block `α` for some `α < ω ^ ω`. -/
private theorem exists_block_eq (hzB : z ∈ derivedSet (derivedSet^[u] K))
    (hzD : z ∉ derivedSet (derivedSet (derivedSet^[u] K))) :
    ∃ α : Ordinal.{0}, α < ω ^ ω ∧ blockInf s α = z := by
  rw [mem_derivedSet, accPt_iff_nhds] at hzD
  push Not at hzD
  obtain ⟨U, hU, hUz⟩ := hzD
  obtain ⟨l, b, ⟨hl, hb⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  obtain ⟨β, hβ, hzβ, hβb⟩ := exists_layer_between hK hsK hzB hb
  have hα : β / ω < ω ^ ω := ((le_mul_right _ omega0_pos).trans (mul_div_le β ω)).trans_lt hβ
  have hle : z ≤ blockInf s (β / ω) := le_blockInf_of_lt hK hs hsK hα hzB <|
    hzβ.trans_le (hs.antitoneOn ((mul_div_le β ω).trans_lt hβ) hβ (mul_div_le β ω))
  obtain ⟨n, hn⟩ := lt_omega0.mp (mod_lt β omega0_ne_zero)
  have hge := blockInf_le hK hsK hα n
  rw [← hn, div_add_mod] at hge
  exact ⟨β / ω, hα, hUz _
    ⟨hsub ⟨hl.trans_le hle, hge.trans_lt hβb⟩, blockInf_mem_derived hK hs hsK hα⟩⟩

/-- Let `K` be a self-similar compact set and let `s` be strictly decreasing on the ordinals below
`ω ^ ω`, with image the layer of `K` of index `u`. For `α < ω ^ ω`, the infimum of the block `α`
is not an accumulation point of the derived set of `derivedSet^[u] K`. -/
private theorem blockInf_not_mem_derivedSet (hα : α < ω ^ ω) :
    blockInf s α ∉ derivedSet (derivedSet (derivedSet^[u] K)) := by
  intro hder
  rw [← Function.iterate_succ_apply' derivedSet u K] at hder
  obtain ⟨w, hw, hlt, hws⟩ :=
    exists_gt_of_mem_derivedSet (X_wf hK) hder (blockInf_lt hK hs hsK hα 0)
  rw [Function.iterate_succ_apply'] at hw
  exact (le_blockInf_of_lt hK hs hsK hα hw (by simpa using hws)).not_gt hlt

end

/-- Two functions that are strictly decreasing on the ordinals below `o` and have the same
image of `Set.Iio o` agree at every ordinal below `o`. -/
private theorem eq_of_strictAntiOn_image_eq {f g : Ordinal.{0} → ℝ} {o : Ordinal.{0}}
    (hf : StrictAntiOn f (Set.Iio o)) (hg : StrictAntiOn g (Set.Iio o))
    (h : f '' Set.Iio o = g '' Set.Iio o) {a : Ordinal.{0}} (ha : a < o) : f a = g a := by
  let A : Set.Iio o → ℝᵒᵈ := fun b => OrderDual.toDual (f b)
  let B : Set.Iio o → ℝᵒᵈ := fun b => OrderDual.toDual (g b)
  have hA : StrictMono A := fun b c hbc => hf b.2 c.2 hbc
  have hB : StrictMono B := fun b c hbc => hg b.2 c.2 hbc
  have hrange : Set.range A = Set.range B := by
    have h' := congrArg (Set.image OrderDual.toDual) h
    rw [image_image, image_image] at h'
    simpa only [image_eq_range, A, B] using h'
  exact congrArg OrderDual.ofDual (congrFun ((hA.range_inj_of_wellFoundedLT hB).mp hrange) ⟨a, ha⟩)

end isSelfSimilarCompactSet_layer_enum_tendsto

open isSelfSimilarCompactSet_layer_enum_tendsto in
/-- **Limits between consecutive layers of a self-similar compact set.** Let $K$ be a
self-similar compact set of module $\mu$ and ratio $\rho$, with layers
$T_u = K^{(u)} \setminus K^{(u+1)}$ for $u \ge 0$, where $K^{(u)}$ is the $u$-th derived set of
$K$. Suppose that for every $u$, $\alpha \mapsto T_u[\alpha]$ is a strictly decreasing map from
the ordinals $\alpha < \omega^\omega$ onto $T_u$. Then for every $u \ge 0$ and every ordinal
$\alpha < \omega^\omega$, $T_u[\omega \alpha + n] \to T_{u+1}[\alpha]$ as $n \to \infty$ through
the natural numbers (ordinal arithmetic in the index).

Source: J. Arias de Reyna, *Arithmetical Self-Similar Compact Sets*, INTEGERS 24
(2024), Article A21, Proposition 4. -/
public theorem isSelfSimilarCompactSet_layer_enum_tendsto {K : Set ℝ} {μ : ℕ} {ρ : ℝ}
    (hK : IsSelfSimilarCompactSet K μ ρ) {t : ℕ → Ordinal.{0} → ℝ}
    (ht : ∀ u, StrictAntiOn (t u) (Set.Iio (ω ^ ω)))
    (htK : ∀ u, t u '' Set.Iio (ω ^ ω) = selfSimilarLayer K u)
    (u : ℕ) {α : Ordinal.{0}} (hα : α < ω ^ ω) :
    Tendsto (fun n : ℕ => t u (ω * α + n)) atTop (𝓝 (t (u + 1) α)) := by
  have hrange1 : blockInf (t u) '' Set.Iio (ω ^ ω) = selfSimilarLayer K (u + 1) := by
    simp only [selfSimilarLayer, Function.iterate_succ_apply']
    apply Set.Subset.antisymm
    · rintro _ ⟨β, hβ, rfl⟩
      exact ⟨blockInf_mem_derived hK (ht u) (htK u) hβ,
        blockInf_not_mem_derivedSet hK (ht u) (htK u) hβ⟩
    · rintro y ⟨hy1, hy2⟩
      exact exists_block_eq hK (ht u) (htK u) hy1 hy2
  have hEq : blockInf (t u) α = t (u + 1) α :=
    eq_of_strictAntiOn_image_eq (blockInf_strictAnti hK (ht u) (htK u)) (ht (u + 1))
      (by rw [hrange1, htK (u + 1)]) hα
  rw [← hEq]
  exact block_tendsto hK (ht u) (htK u) hα

open isSelfSimilarCompactSet_layer_enum_tendsto in
/-- **Limits across the last layer of a self-similar compact set.** Let $K$ be a self-similar
compact set of module $\mu$ and ratio $\rho$, with layers $T_u = K^{(u)} \setminus K^{(u+1)}$
for $u \ge 0$, where $K^{(u)}$ is the $u$-th derived set of $K$. Suppose that for every $u$,
$\alpha \mapsto T_u[\alpha]$ is a strictly decreasing map from the ordinals $\alpha < \omega^\omega$
onto $T_u$. Then for every ordinal $\alpha < \omega^\omega$,
$T_{\mu-1}[\omega \alpha + n] \to T_0[\alpha] / \rho$ as $n \to \infty$ through the natural numbers
(ordinal arithmetic in the index).

These hypotheses force $\mu \ge 1$, so $\mu - 1$ is a genuine index.

Source: J. Arias de Reyna, *Arithmetical Self-Similar Compact Sets*, INTEGERS 24
(2024), Article A21, Proposition 4. -/
public theorem isSelfSimilarCompactSet_layer_enum_tendsto_last {K : Set ℝ} {μ : ℕ}
    {ρ : ℝ} (hK : IsSelfSimilarCompactSet K μ ρ) {t : ℕ → Ordinal.{0} → ℝ}
    (ht : ∀ u, StrictAntiOn (t u) (Set.Iio (ω ^ ω)))
    (htK : ∀ u, t u '' Set.Iio (ω ^ ω) = selfSimilarLayer K u)
    {α : Ordinal.{0}} (hα : α < ω ^ ω) :
    Tendsto (fun n : ℕ => t (μ - 1) (ω * α + n)) atTop (𝓝 (t 0 α / ρ)) := by
  have hμ : 0 < μ := by
    by_contra! hμ
    have hK0 : K = {0} := by
      simpa [Nat.eq_zero_of_le_zero hμ] using isSelfSimilarCompactSet_eq_union_layers hK
    have hzero (β : Ordinal.{0}) (hβ : β < ω ^ ω) : t 0 β = 0 := by
      have hm : t 0 β ∈ selfSimilarLayer K 0 := by
        rw [← htK 0]
        exact mem_image_of_mem _ hβ
      rw [selfSimilarLayer_zero, hK0] at hm
      exact mem_singleton_iff.mp hm.1
    have h0 : (0 : Ordinal.{0}) < ω ^ ω := opow_pos ω omega0_pos
    have h1 := one_lt_omega0.trans_le (left_le_opow ω omega0_pos)
    have hlt := ht 0 h0 h1 zero_lt_one
    rw [hzero 0 h0, hzero 1 h1] at hlt
    exact lt_irrefl _ hlt
  have hρ := zero_lt_one.trans (isSelfSimilarCompactSet_iff.mp hK).1
  have hscale : (fun x => ρ * x) '' selfSimilarLayer K μ = selfSimilarLayer K 0 := by
    simpa only [pow_one, one_mul, zero_add] using hK.layer_image_mul_pow 0 1
  have himage : (fun a => ρ * t μ a) '' Set.Iio (ω ^ ω) = t 0 '' Set.Iio (ω ^ ω) := by
    rw [← image_image, htK μ, hscale, htK 0]
  have heq : ρ * t μ α = t 0 α :=
    eq_of_strictAntiOn_image_eq (f := fun a => ρ * t μ a)
      (fun a ha b hb hab => mul_lt_mul_of_pos_left (ht μ ha hb hab) hρ) (ht 0) himage hα
  have hvalue : t μ α = t 0 α / ρ := (eq_div_iff hρ.ne').mpr (by simpa [mul_comm] using heq)
  simpa only [Nat.sub_add_cancel (Nat.succ_le_of_lt hμ), hvalue] using
    isSelfSimilarCompactSet_layer_enum_tendsto hK ht htK (μ - 1) hα

end MetaMathlibExt
