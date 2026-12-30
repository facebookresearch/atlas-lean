/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Algebra.OpenSubgroup
import MathlibExt.Topology.Algebra.PeterWeyl
import MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal.HaarAveraging

/-!
# Quotients without small subgroups

A connected locally compact group has, in every neighbourhood of `1`, a compact normal subgroup
whose quotient has no small subgroups. This is a theorem of A. M. Gleason and H. Yamabe. In a
locally compact group without small subgroups, the `n`-th power of a symmetric set that contains `1`
is small as soon as the first `n` powers of its elements are.
-/

public section

open MeasureTheory Filter Topology
open scoped Pointwise

namespace MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal

/-- Some neighbourhood of `1` contains no nontrivial subgroup. -/
class NoSmallSubgroups (G : Type) [Group G] [TopologicalSpace G] : Prop where
  /-- A neighbourhood of `1` without nontrivial subgroups. -/
  exists_nhds : ∃ V ∈ 𝓝 (1 : G), ∀ A : Subgroup G, (A : Set G) ⊆ V → A = ⊥

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] {ι : Type}

private lemma pow_two_mul_subset {C O : Set G} (hC : IsCompact C) (hO : O ∈ 𝓝 (1 : G)) :
    ∃ U ∈ 𝓝 (1 : G), ∀ S : Set G, 1 ∈ S → (∀ s ∈ S, s⁻¹ ∈ S) → ∀ n : ℕ,
      (∀ s ∈ S, ∀ k ≤ n + 1, s ^ k ∈ U) → S ^ n ⊆ C → S ^ (2 * n) ⊆ S ^ n * O := by
  borelize G
  obtain ⟨E, hE1, hE, hEO⟩ : ∃ E ∈ 𝓝 (1 : G), IsCompact E ∧ E * E⁻¹ ⊆ O := by
    obtain ⟨A, hA, -, hAi, hAO⟩ := exists_closed_nhds_one_inv_eq_mul_subset hO
    obtain ⟨E, hE, hE1, hEA⟩ := exists_compact_subset isOpen_interior
      (mem_interior_iff_mem_nhds.mpr hA)
    have hEA' := hEA.trans interior_subset
    exact ⟨E, mem_interior_iff_mem_nhds.mp hE1, hE, (Set.mul_subset_mul hEA'
      (by rw [← hAi]; exact Set.inv_subset_inv.mpr hEA')).trans hAO⟩
  obtain ⟨D, hD, hD1, hDE⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr hE1)
  replace hDE := hDE.trans interior_subset
  let μ := Measure.haarMeasure (⟨⟨D, hD⟩, 1, hD1⟩ : TopologicalSpace.PositiveCompacts G)
  have hμ : μ D = 1 := Measure.haarMeasure_self
  obtain ⟨W, U, hDW, hW, hW1, hU, hWU⟩ := exists_near μ hD hμ
    (hE.mul (hC.mul (hE.mul hE.inv))) (show (0 : ℝ) < 1 / 13 by norm_num)
  refine ⟨U ∩ E, inter_mem hU hE1, fun S h1 hi n hu hn => ?_⟩
  rcases n.eq_zero_or_pos with rfl | hpos
  · simpa using mem_of_mem_nhds hO
  have hDE' : E * D⁻¹ ⊆ E * E⁻¹ := Set.mul_subset_mul_left (Set.inv_subset_inv.mpr hDE)
  have hSC : S * (C * (E * E⁻¹)) ⊆ E * (C * (E * E⁻¹)) := Set.mul_subset_mul_right fun s hs => by
    simpa using (hu s hs 1 (by omega)).2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hpos
  refine (pow_subset_of_near μ (S := S) (R := S) (n := n) (m := n + 1) (C := C * (E * E⁻¹))
    hD (by simp [Measure.real, hμ]) hDE hW hW1 hDW hW hW1 hDW (Nat.succ_pos n)
    (by push_cast; linarith) (by norm_num) h1 hi (Set.mul_subset_mul hn hDE') ?_ ?_
    (by push_cast; linarith)).trans (Set.mul_subset_mul_left (hDE'.trans hEO))
  · exact fun t ht s hs j hj => hWU _ (hu s hs j hj.le).1 t (hSC ht)
  · exact fun s hs => ⟨1, h1, s, hs, by simp, fun t ht => by
      simpa using hWU _ (hu s hs (n + 1) le_rfl).1 t (hSC ht)⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
private lemma inv_eq_self {S : Set G} (h : ∀ s ∈ S, s⁻¹ ∈ S) : S⁻¹ = S :=
  Set.Subset.antisymm (fun s hs => by simpa using h _ hs) fun s hs => h s hs

/-- The points all of whose neighbourhoods meet `B i` eventually. -/
private def limitSet (F : Filter ι) (B : ι → Set G) : Set G :=
  {x | ∀ V ∈ 𝓝 x, ∀ᶠ i in F, (B i ∩ V).Nonempty}

private lemma limitSet_mul {F : Filter ι} {S : ι → Set G} {n : ι → ℕ}
    (hs : ∀ U ∈ 𝓝 (1 : G), ∀ᶠ i in F, ∀ s ∈ S i, ∀ j ≤ n i + 1, s ^ j ∈ U)
    (hi : ∀ᶠ i in F, 1 ∈ S i ∧ ∀ s ∈ S i, s⁻¹ ∈ S i) {K : Set G} (hK : IsCompact K)
    (hb : ∀ᶠ i in F, S i ^ n i ⊆ K) {x y : G} (hx : x ∈ limitSet F fun i => S i ^ n i)
    (hy : y ∈ limitSet F fun i => S i ^ n i) : x * y ∈ limitSet F fun i => S i ^ n i := by
  intro V hV
  have hc : Tendsto (fun p : (G × G) × G => p.1.1 * p.1.2 * p.2⁻¹) (𝓝 ((x, y), 1))
      (𝓝 (x * y)) := by
    simpa using (show Continuous fun p : (G × G) × G => p.1.1 * p.1.2 * p.2⁻¹ by
      fun_prop).tendsto ((x, y), 1)
  have hV' := hc hV
  rw [nhds_prod_eq, nhds_prod_eq] at hV'
  obtain ⟨A, hA, O, hO, h⟩ := mem_prod_iff.mp hV'
  obtain ⟨B, hB, C, hC, hBC⟩ := mem_prod_iff.mp hA
  obtain ⟨U, hU, hsh⟩ := pow_two_mul_subset hK hO
  filter_upwards [hx B hB, hy C hC, hi, hb, hs U hU] with i hxi hyi hi hbi hui
  obtain ⟨b, hb₁, hb₂⟩ := hxi
  obtain ⟨c, hc₁, hc₂⟩ := hyi
  obtain ⟨z, hz, u, hu, he⟩ := hsh _ hi.1 hi.2 _ hui hbi (show b * c ∈ S i ^ (2 * n i) by
    rw [two_mul, pow_add]; exact Set.mul_mem_mul hb₁ hc₁)
  have hm : b * c * u⁻¹ ∈ V := h (Set.mk_mem_prod (hBC (Set.mk_mem_prod hb₂ hc₂)) hu)
  change z * u = b * c at he
  rw [← he, mul_inv_cancel_right] at hm
  exact ⟨z, hz, hm⟩

/-- If symmetric sets shrink to `1` with many powers of their elements, but some of their powers
leave `V`, then the limit points up to the exit time form a compact group that leaves `V`. -/
private lemma exists_limit_group {F : Ultrafilter ι} {S : ι → Set G} {n : ι → ℕ}
    (hs : ∀ U ∈ 𝓝 (1 : G), ∀ᶠ i in F, ∀ s ∈ S i, ∀ j ≤ n i, s ^ j ∈ U)
    (hi : ∀ᶠ i in F, 1 ∈ S i ∧ ∀ s ∈ S i, s⁻¹ ∈ S i) {V : Set G} (ho : IsOpen V) (h1 : 1 ∈ V)
    (hc : IsCompact (closure V)) (hb : ∀ᶠ i in F, ¬ S i ^ n i ⊆ V) :
    ∃ m : ι → ℕ, (∀ᶠ i in F, m i < n i) ∧ ∃ L : Subgroup G,
      (L : Set G) = limitSet F (fun i => S i ^ m i) ∧ IsCompact (L : Set G) ∧
        (L : Set G) ⊆ closure V ∧ ¬ (L : Set G) ⊆ V := by
  classical
  have hex (i : ι) (hbi : ¬ S i ^ n i ⊆ V) :
      ∃ m : ℕ, m < n i ∧ S i ^ m ⊆ V ∧ ¬ S i ^ (m + 1) ⊆ V := by
    have hf : ∃ k, ¬ S i ^ k ⊆ V := ⟨_, hbi⟩
    have h0 : Nat.find hf ≠ 0 := fun h => by
      have := Nat.find_spec hf
      rw [h, pow_zero] at this
      exact this (Set.singleton_subset_iff.mpr h1)
    have hle := Nat.find_min' hf hbi
    exact ⟨Nat.find hf - 1, by omega, not_not.mp (Nat.find_min hf (by omega)), by
      rw [Nat.sub_add_cancel (by omega)]; exact Nat.find_spec hf⟩
  choose! m hm using hex
  replace hm := hb.mono fun i hi => hm i hi
  have hs' (U : Set G) (hU : U ∈ 𝓝 (1 : G)) :
      ∀ᶠ i in F, ∀ s ∈ S i, ∀ j ≤ m i + 1, s ^ j ∈ U := by
    filter_upwards [hs U hU, hm] with i h hmi s hsi j hj using h s hsi j (hj.trans hmi.1)
  have hcl : IsClosed (limitSet F fun i => S i ^ m i) := by
    refine isClosed_of_closure_subset fun x hx V hV => ?_
    obtain ⟨y, hyV, hy⟩ := mem_closure_iff_nhds.mp hx _ (interior_mem_nhds.mpr hV)
    exact hy V (mem_interior_iff_mem_nhds.mp hyV)
  have hsub : limitSet F (fun i => S i ^ m i) ⊆ closure V := by
    intro x hx
    by_contra hn
    obtain ⟨i, hi, y, hy, hy'⟩ := (hm.and (hx _ (isClosed_closure.isOpen_compl.mem_nhds hn))).exists
    exact hy' (subset_closure (hi.2.1 hy))
  let L : Subgroup G := {
    carrier := limitSet F fun i => S i ^ m i
    one_mem' := fun V hV => hi.mono fun i hi => ⟨1, Set.one_mem_pow hi.1, mem_of_mem_nhds hV⟩
    mul_mem' := fun hx hy => limitSet_mul hs' hi hc
      (hm.mono fun i hi => hi.2.1.trans subset_closure) hx hy
    inv_mem' := fun {x} hx V hV => by
      filter_upwards [hx _ (continuous_inv.continuousAt.preimage_mem_nhds hV), hi] with i hxi hi
      obtain ⟨y, hy, hyV⟩ := hxi
      exact ⟨y⁻¹, by rw [← inv_eq_self hi.2, inv_pow]; exact Set.inv_mem_inv.mpr hy, hyV⟩ }
  refine ⟨m, hm.mono fun i hi => hi.1, L, rfl, hc.of_isClosed_subset hcl hsub, hsub, fun hLV => ?_⟩
  have hex (i : ι) (h : ¬ S i ^ (m i + 1) ⊆ V) : ∃ b s, b ∈ S i ^ m i ∧ s ∈ S i ∧ b * s ∉ V := by
    obtain ⟨_, ⟨b, hb, s, hs, rfl⟩, hn⟩ := Set.not_subset.mp (by rwa [pow_succ] at h)
    exact ⟨b, s, hb, hs, hn⟩
  choose! b s hp using hex
  replace hp := hm.mono fun i hi => hp i hi.2.2
  obtain ⟨x, -, hx⟩ := hc.ultrafilter_le_nhds' (F.map b)
    ((hm.and hp).mono fun i hi => subset_closure (hi.1.2.1 hi.2.1))
  have hx : Tendsto b F (𝓝 x) := hx
  have hs1 : Tendsto s F (𝓝 1) := tendsto_def.mpr fun U hU => by
    filter_upwards [hs' U hU, hp] with i h hpi using by simpa using h _ hpi.2.1 1 (by omega)
  have hxV : x ∈ V := hLV fun U hU => by
    filter_upwards [hx hU, hp] with i hi hpi using ⟨_, hpi.1, hi⟩
  have h2 := hx.mul hs1
  rw [mul_one] at h2
  obtain ⟨i, hi, hpi⟩ := ((h2.eventually (ho.eventually_mem hxV)).and hp).exists
  exact hpi.2.2 hi

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
private lemma exists_ultrafilter {α : Type} {P : Set G → α → Prop}
    (hmono : ∀ U U' z, U ⊆ U' → P U z → P U' z) (hP : ∀ U ∈ 𝓝 (1 : G), ∃ z, P U z) :
    ∃ F : Ultrafilter α, ∀ U ∈ 𝓝 (1 : G), ∀ᶠ z in F, P U z := by
  have hm : Monotone fun U => {z | P U z} := fun U U' h z => hmono U U' z h
  have : ((𝓝 (1 : G)).lift' fun U => {z | P U z}).NeBot := (lift'_neBot_iff hm).mpr hP
  exact ⟨Ultrafilter.of _, fun U hU => Ultrafilter.of_le _ (mem_lift' hU)⟩

omit [T2Space G] in
private lemma exists_open_nhds {W : Set G} (hW : W ∈ 𝓝 (1 : G)) :
    ∃ V : Set G, IsOpen V ∧ 1 ∈ V ∧ closure V ⊆ W ∧ IsCompact (closure V) := by
  obtain ⟨V, ho, h1, hV, hc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := (1 : G))) isOpen_interior
    (Set.singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hW))
  exact ⟨V, ho, h1 rfl, hV.trans interior_subset, hc⟩

/-- In a locally compact group without small subgroups, the `n`-th power of a symmetric set that
contains `1` is small if the first `n` powers of its elements are. -/
lemma exists_pow_subset [NoSmallSubgroups G] {W : Set G} (hW : W ∈ 𝓝 (1 : G)) :
    ∃ V ∈ 𝓝 (1 : G), ∀ (S : Set G) (n : ℕ), 1 ∈ S → (∀ s ∈ S, s⁻¹ ∈ S) →
      (∀ s ∈ S, ∀ k ≤ n, s ^ k ∈ V) → S ^ n ⊆ W := by
  by_contra! hn
  obtain ⟨V₀, hV₀, hno⟩ := NoSmallSubgroups.exists_nhds (G := G)
  obtain ⟨V, ho, h1, hV, hc⟩ := exists_open_nhds (inter_mem hV₀ hW)
  obtain ⟨F, hF⟩ := exists_ultrafilter (P := fun U (z : Set G × ℕ) =>
    (1 ∈ z.1 ∧ ∀ s ∈ z.1, s⁻¹ ∈ z.1) ∧ (∀ s ∈ z.1, ∀ k ≤ z.2, s ^ k ∈ U) ∧ ¬ z.1 ^ z.2 ⊆ W)
    (fun U U' z h hz => ⟨hz.1, fun s hs k hk => h (hz.2.1 s hs k hk), hz.2.2⟩) fun U hU => by
      obtain ⟨S, n, h1, hi, hs, hS⟩ := hn U hU
      exact ⟨(S, n), ⟨h1, hi⟩, hs, hS⟩
  obtain ⟨m, -, L, -, -, hL, hL'⟩ := exists_limit_group (F := F) (S := Prod.fst) (n := Prod.snd)
    (fun U hU => (hF U hU).mono fun z h => h.2.1) ((hF _ univ_mem).mono fun z h => h.1) ho h1 hc
    ((hF _ univ_mem).mono fun z h h' => h.2.2 fun x hx => (hV (subset_closure (h' hx))).2)
  refine hL' ?_
  rw [hno L (hL.trans (hV.trans Set.inter_subset_left)), Subgroup.coe_bot,
    Set.singleton_subset_iff]
  exact h1

open scoped Matrix.Norms.Operator in
/-- A nontrivial element of a compact group is separated by an open set from a subgroup that
contains all subgroups lying in this set. -/
private lemma exists_gap {K : Subgroup G} (hK : IsCompact (K : Set G)) {x : G} (hx : x ∈ K)
    (hx1 : x ≠ 1) : ∃ (V : Set G) (E : Subgroup G), IsOpen V ∧ (E : Set G) ⊆ V ∧
      IsClosed (E : Set G) ∧ x ∉ closure V ∧ IsCompact (closure V) ∧
      ∀ L : Subgroup G, IsCompact (L : Set G) → L ≤ K → (L : Set G) ⊆ closure V → L ≤ E := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨n, _, ρ, hc, h1, hm, _, hne⟩ :=
    MathlibExt.Topology.Algebra.PeterWeylWanted.peter_weyl_point_separation
      (show (⟨x, hx⟩ : K) ≠ 1 from fun h => hx1 (congrArg Subtype.val h))
  let J : Subgroup K := MonoidHom.ker ⟨⟨ρ, h1⟩, hm⟩
  let D (k : K) := ‖ρ k - 1‖
  have hd : Continuous D := (hc.sub continuous_const).norm
  have hJ : IsCompact ((J.map K.subtype : Subgroup G) : Set G) :=
    (isClosed_eq hc continuous_const).isCompact.image continuous_subtype_val
  obtain ⟨W, ho, hw⟩ := isOpen_induced_iff.mp (isOpen_lt hd (continuous_const (y := (1 / 2 : ℝ))))
  have hW {k : K} : (k : G) ∈ W ↔ D k < 1 / 2 := Set.ext_iff.mp hw k
  have hJW : ((J.map K.subtype : Subgroup G) : Set G) ⊆ W ∩ ({x} : Set G)ᶜ := by
    rintro _ ⟨y, hy, rfl⟩
    have hy : ρ y = 1 := hy
    refine ⟨hW.mpr ?_, fun h => hne ?_⟩
    · change ‖ρ y - 1‖ < 1 / 2
      rw [hy, sub_self, norm_zero]
      norm_num
    · rw [show (⟨x, hx⟩ : K) = y from Subtype.ext (Eq.symm h), hy, h1]
  obtain ⟨V, hV, hJV, hVW, hVc⟩ := exists_open_between_and_isCompact_closure hJ
    (ho.inter isClosed_singleton.isOpen_compl) hJW
  refine ⟨V, J.map K.subtype, hV, hJV, hJ.isClosed, fun h => (hVW h).2 rfl, hVc,
    fun L hL hLK hLV => ?_⟩
  obtain ⟨z, hz, hmax⟩ := (hL.preimage_continuous (continuous_subtype_val (p := (· ∈ K))) :
    IsCompact ((L.comap K.subtype : Subgroup K) : Set K)).exists_isMaxOn
      ⟨1, (L.comap K.subtype).one_mem⟩ hd.continuousOn
  have hsq : D (z * z) ≤ D z := hmax ((L.comap K.subtype).mul_mem hz hz)
  have hsmall : D z < 1 / 2 := hW.mp (hVW (hLV hz)).1
  have hz0 : D z ≤ 0 := by
    have he : (ρ z - 1) + (ρ z - 1) = (ρ (z * z) - 1) - (ρ z - 1) * (ρ z - 1) := by
      rw [hm]; noncomm_ring
    have hle := norm_sub_le (ρ (z * z) - 1) ((ρ z - 1) * (ρ z - 1))
    rw [← he, ← two_smul ℝ (ρ z - 1), norm_smul, Real.norm_of_nonneg zero_le_two] at hle
    have := norm_mul_le (ρ z - 1) (ρ z - 1)
    dsimp only [D] at *
    nlinarith [norm_nonneg (ρ z - 1)]
  intro y hy
  exact ⟨⟨y, hLK hy⟩, sub_eq_zero.mp (norm_le_zero_iff.mp
    ((hmax (show (⟨y, hLK hy⟩ : K) ∈ L.comap K.subtype from hy)).trans hz0)), rfl⟩

private lemma pow_subset_of_small {V : Set G} (ho : IsOpen V) (h1 : 1 ∈ V)
    (hc : IsCompact (closure V)) : ∃ U ∈ 𝓝 (1 : G), ∀ S ⊆ U, 1 ∈ S →
      (∀ s ∈ S, ∀ i : ℤ, s ^ i ∈ S) → ∀ m : ℕ, S ^ m ⊆ V := by
  by_contra! hn
  obtain ⟨F, hF⟩ := exists_ultrafilter (P := fun U (z : Set G × ℕ) => z.1 ⊆ U ∧
    1 ∈ z.1 ∧ (∀ s ∈ z.1, ∀ i : ℤ, s ^ i ∈ z.1) ∧ ¬ z.1 ^ z.2 ⊆ V)
    (fun U U' z h hz => ⟨hz.1.trans h, hz.2⟩) fun U hU => by
      obtain ⟨S, hS, h1, hi, m, hm⟩ := hn U hU
      exact ⟨(S, m), hS, h1, hi, hm⟩
  have hs (m : Set G × ℕ → ℕ) (U : Set G) (hU : U ∈ 𝓝 (1 : G)) :
      ∀ᶠ z : Set G × ℕ in F, ∀ s ∈ z.1, ∀ j ≤ m z, s ^ j ∈ U :=
    (hF U hU).mono fun z h s hs j _ => h.1 (by simpa using h.2.2.1 s hs j)
  have hi : ∀ᶠ z : Set G × ℕ in F, 1 ∈ z.1 ∧ ∀ s ∈ z.1, s⁻¹ ∈ z.1 :=
    (hF _ univ_mem).mono fun z h => ⟨h.2.1, fun s hs => by simpa using h.2.2.1 s hs (-1)⟩
  obtain ⟨m, -, L, hL, hLc, -, hLV⟩ := exists_limit_group (F := F) (S := Prod.fst) (hs Prod.snd) hi
    ho h1 hc ((hF _ univ_mem).mono fun z h => h.2.2.2)
  obtain ⟨x, hxL, hxV⟩ := Set.not_subset.mp hLV
  obtain ⟨W, E, hW, hEW, -, hxW, hWc, hgap⟩ := exists_gap hLc hxL fun h => hxV (h ▸ h1)
  obtain ⟨m', hm', L', hL', hLc', hLW, hLW'⟩ := exists_limit_group (F := F) (S := Prod.fst)
    (hs m) hi hW (hEW E.one_mem) hWc (by
      have hx : x ∈ limitSet F fun z : Set G × ℕ => z.1 ^ m z := hL ▸ hxL
      filter_upwards [hx _ (isClosed_closure.isOpen_compl.mem_nhds hxW)] with z hz h
      obtain ⟨y, hy, hy'⟩ := hz
      exact hy' (subset_closure (h hy)))
  refine hLW' (Set.Subset.trans (hgap L' hLc' (fun y hy => ?_) hLW) hEW)
  rw [← SetLike.mem_coe, hL'] at hy
  rw [← SetLike.mem_coe, hL]
  intro A hA
  filter_upwards [hy A hA, hm', hi] with z hz hmz h1
  exact hz.mono (Set.inter_subset_inter_left _ (Set.pow_subset_pow_right h1.1 hmz.le))

private lemma exists_container : ∃ (K : Subgroup G) (U : Set G), IsCompact (K : Set G) ∧
    U ∈ 𝓝 1 ∧ ∀ A : Subgroup G, (A : Set G) ⊆ U → A ≤ K := by
  obtain ⟨V, ho, h1, -, hc⟩ := exists_open_nhds (univ_mem (f := 𝓝 (1 : G)))
  obtain ⟨U, hU, hsh⟩ := pow_subset_of_small ho h1 hc
  let S := {g : G | ∃ A : Subgroup G, (A : Set G) ⊆ U ∧ g ∈ A}
  have hSi : S⁻¹ = S := inv_eq_self fun s ⟨A, hA, h⟩ => ⟨A, hA, A.inv_mem h⟩
  have hS := hsh S (fun _ ⟨A, hA, h⟩ => hA h)
    ⟨⊥, by simpa using mem_of_mem_nhds hU, Subgroup.one_mem _⟩
    fun _ ⟨A, hA, h⟩ i => ⟨A, hA, A.zpow_mem h i⟩
  have hV : (Subgroup.closure S : Set G) ⊆ V := by
    intro x hx
    suffices ∃ m : ℕ, x ∈ S ^ m by obtain ⟨m, hm⟩ := this; exact hS m hm
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact ⟨1, by simpa using hx⟩
    | one => exact ⟨0, by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨m, hm⟩ := hx
      obtain ⟨k, hk⟩ := hy
      exact ⟨m + k, by rw [pow_add]; exact Set.mul_mem_mul hm hk⟩
    | inv x _ hx =>
      obtain ⟨m, hm⟩ := hx
      exact ⟨m, by rw [← hSi, inv_pow]; exact Set.inv_mem_inv.mpr hm⟩
  exact ⟨(Subgroup.closure S).topologicalClosure, U, hc.of_isClosed_subset
    (Subgroup.isClosed_topologicalClosure _) (closure_mono hV), hU, fun A hA x hx =>
      Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨A, hA, hx⟩)⟩

private lemma exists_maximal {W : Set G} (hW : W ∈ 𝓝 (1 : G)) :
    ∃ (E : Subgroup G) (V : Set G), IsCompact (E : Set G) ∧ (E : Set G) ⊆ W ∧ IsOpen V ∧
      (E : Set G) ⊆ V ∧ ∀ L : Subgroup G, (L : Set G) ⊆ V → L ≤ E := by
  obtain ⟨K, U, hK, hU, hKU⟩ := exists_container (G := G)
  obtain ⟨O, ho, h1, hO, -⟩ := exists_open_nhds (inter_mem hW hU)
  choose! V E hV hEV hEc hxV hVc hgap using fun x (hx : x ∈ (K : Set G) \ O) =>
    exists_gap hK hx.1 fun h => hx.2 (h ▸ h1)
  obtain ⟨t, ht, hcov⟩ := (hK.diff ho).elim_nhds_subcover (fun x => (closure (V x))ᶜ)
    fun x hx => isClosed_closure.isOpen_compl.mem_nhds (hxV x hx)
  let E₀ : Subgroup G := K ⊓ ⨅ x ∈ t, E x
  have hE₀ {y : G} (hy : y ∈ E₀) : y ∈ K ∧ ∀ x ∈ t, y ∈ E x := by
    simpa [E₀] using hy
  have hEO : (E₀ : Set G) ⊆ O := by
    intro y hy
    by_contra hn
    obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.mp (hcov ⟨(hE₀ hy).1, hn⟩)
    exact hxy (subset_closure (hEV x (ht x hx) ((hE₀ hy).2 x hx)))
  refine ⟨E₀, O ∩ ⋂ x ∈ t, V x, hK.of_isClosed_subset ?_ fun y hy => (hE₀ hy).1,
    fun y hy => (hO (subset_closure (hEO hy))).1,
    ho.inter (isOpen_biInter_finset fun x hx => hV x (ht x hx)),
    fun y hy => ⟨hEO hy, Set.mem_iInter₂.mpr fun x hx => hEV x (ht x hx) ((hE₀ hy).2 x hx)⟩,
    fun L hL => ?_⟩
  · have : (E₀ : Set G) = (K : Set G) ∩ ⋂ x ∈ t, (E x : Set G) := by ext y; simp [E₀]
    rw [this]
    exact hK.isClosed.inter (isClosed_biInter fun x hx => hEc x (ht x hx))
  · have hLK : L.topologicalClosure ≤ K := hKU _ fun x hx =>
      (hO (closure_mono (hL.trans Set.inter_subset_left) hx)).2
    have hLc : IsCompact (L.topologicalClosure : Set G) :=
      hK.of_isClosed_subset L.isClosed_topologicalClosure hLK
    refine L.le_topologicalClosure.trans (le_inf hLK (le_iInf₂ fun x hx =>
      hgap x (ht x hx) _ hLc hLK (closure_mono fun y hy => ?_)))
    exact Set.mem_iInter₂.mp (hL hy).2 x hx

/-- A connected locally compact group has arbitrarily small compact normal subgroups whose
quotients have no small subgroups. -/
theorem exists_compact_normal [ConnectedSpace G] {W : Set G} (hW : W ∈ 𝓝 (1 : G)) :
    ∃ (E : Subgroup G) (_ : E.Normal), IsCompact (E : Set G) ∧ (E : Set G) ⊆ W ∧
      NoSmallSubgroups (G ⧸ E) := by
  obtain ⟨E, V, hE, hEW, ho, hEV, hmax⟩ := exists_maximal hW
  have ht : ∀ᶠ g : G in 𝓝 1, ∀ q ∈ (E : Set G), g * q * g⁻¹ ∈ V :=
    hE.eventually_forall_of_forall_eventually fun q hq =>
      (ho.preimage (f := fun z : G × G => z.1 * z.2 * z.1⁻¹) (by fun_prop)).mem_nhds
        (by simpa using hEV hq)
  have hconj : ∀ᶠ g : G in 𝓝 1, ∀ q ∈ E, g * q * g⁻¹ ∈ E := by
    filter_upwards [ht] with g hg q hq
    have h : E.map (MulAut.conj g).toMonoidHom ≤ E := hmax _ (by
      rintro _ ⟨q, hq, rfl⟩; exact hg q hq)
    exact h ⟨q, hq, rfl⟩
  have hopen : IsOpen (Subgroup.normalizer (E : Set G) : Set G) := by
    apply Subgroup.isOpen_of_mem_nhds (g := 1)
    have hi : Tendsto (fun g : G => g⁻¹) (𝓝 1) (𝓝 1) := by
      simpa using continuous_inv.tendsto (1 : G)
    filter_upwards [hconj, hi.eventually hconj] with g hg hg' q
    exact ⟨hg q, fun h => by simpa [mul_assoc] using hg' _ h⟩
  have hn : E.Normal := Subgroup.normalizer_eq_top_iff.mp (SetLike.ext'
    (IsClopen.eq_univ ⟨Subgroup.isClosed_of_isOpen _ hopen, hopen⟩ ⟨1, Subgroup.one_mem _⟩))
  refine ⟨E, hn, hE, hEW, ⟨_, QuotientGroup.isOpenMap_coe.image_mem_nhds
    (show {g : G | ∀ x ∈ (E : Set G), g * x ∈ V} ∈ 𝓝 1 from
      hE.eventually_forall_of_forall_eventually fun x hx =>
        (ho.preimage continuous_mul).mem_nhds (by simpa using hEV hx)), fun A hA => ?_⟩⟩
  have hsub : A.comap (QuotientGroup.mk' E) ≤ E := hmax _ fun y hy => by
    obtain ⟨x, hx, hxy⟩ := hA hy
    simpa using hx _ (QuotientGroup.eq.mp hxy)
  rw [eq_bot_iff]
  intro z hz
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective E z
  exact (QuotientGroup.eq_one_iff y).mpr (hsub hz)

end MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal
