/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.Nat.Pairing
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Topology.Instances.CantorSet

/-!
# A Menger set of reals that is not Hurewicz

This module proves that there is a Menger subset of the real line without the Hurewicz property.

## Main result

* `existsMengerNotHurewicz_holds` exhibits such a subset of the Cantor set.

## Attribution
# A Menger set of reals that is not Hurewicz (Tsaban, Milestone Problem 5.1)

B. Tsaban, Selection principles in mathematics: A milestone of open problems, Problem 5.1
(Hurewicz's problem; Just, Miller, Scheepers and Szeptycki, Problem 3; Bukovský and Haleš, Problem
1): does there exist (in ZFC) a set of reals `X` which has the Menger property `U_fin(O, O)` but not
the Hurewicz property `U_fin(O, Γ)`?

Sets of reals are subsets of `ℝ` with the subspace topology. An open cover of `X` is taken as a
family of open subsets of `ℝ` whose union contains `X`; every relatively open cover of `X` is the
trace of such a family. The Menger and Hurewicz properties are stated in Hurewicz's classical form,
as in Machura, Shelah and Tsaban, Trans. Amer. Math. Soc. 362 (2010), Definition 2, and Tsaban and
Zdomskyy's Section 2; for sets of reals they are the source's `U_fin(O, O)` and `U_fin(O, Γ)`.


## Attribution
Source: B. Tsaban, Selection principles in mathematics: A milestone of open problems, Note di
Matematica 22 (2003/2004), arXiv:math/0312182, Problem 5.1. UnsolvedMath record UM-00800630
(`AMR-134-0002`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Topology.MengerNotHurewiczSetOfRealsAMR134Problem0002Wanted

open Filter

/-- The Menger property `U_fin(O, O)` of a set of reals `X`, in Hurewicz's form: for every
sequence `(𝒰ₙ)` of families of open subsets of `ℝ` covering `X` there are finite `𝓕ₙ ⊆ 𝒰ₙ` such
that `⋃ₙ ⋃ 𝓕ₙ` covers `X`. -/
def IsMenger (X : Set ℝ) : Prop :=
  ∀ 𝒰 : ℕ → Set (Set ℝ), (∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ X ⊆ ⋃₀ 𝒰 n) →
    ∃ 𝓕 : ℕ → Finset (Set ℝ), (∀ n, (𝓕 n : Set (Set ℝ)) ⊆ 𝒰 n) ∧
      X ⊆ ⋃ n, ⋃₀ (𝓕 n : Set (Set ℝ))

/-- The Hurewicz property `U_fin(O, Γ)` of a set of reals `X`: for every sequence `(𝒰ₙ)` of
families of open subsets of `ℝ` covering `X` there are finite `𝓕ₙ ⊆ 𝒰ₙ` such that every point of
`X` lies in `⋃ 𝓕ₙ` for all but finitely many `n`. -/
def IsHurewicz (X : Set ℝ) : Prop :=
  ∀ 𝒰 : ℕ → Set (Set ℝ), (∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ X ⊆ ⋃₀ 𝒰 n) →
    ∃ 𝓕 : ℕ → Finset (Set ℝ), (∀ n, (𝓕 n : Set (Set ℝ)) ⊆ 𝒰 n) ∧
      ∀ x ∈ X, ∀ᶠ n in atTop, x ∈ ⋃₀ (𝓕 n : Set (Set ℝ))

/-- Tsaban, Milestone Problem 5.1 (Hurewicz's problem): there is a set of reals with the Menger
property but without the Hurewicz property. -/
def existsMengerNotHurewicz : Prop :=
  ∃ X : Set ℝ, IsMenger X ∧ ¬ IsHurewicz X

open Set Cardinal _root_.Topology

private abbrev CodeSpace := ℕ → Bool

private noncomputable def embedCode : CodeSpace → ℝ :=
  Subtype.val ∘ cantorSetHomeomorphNatToBool.symm

private theorem embedCode_isEmbedding : IsEmbedding embedCode :=
  IsEmbedding.subtypeVal.comp cantorSetHomeomorphNatToBool.symm.isEmbedding

private def Dom {ι : Type} (f : ι → ℕ → ℕ) : Prop :=
  ∀ g : ℕ → ℕ, ∃ i, g ≤ᶠ[atTop] f i

private def MinimalDom (κ : Cardinal) : Prop :=
  ∀ {ι : Type} (f : ι → ℕ → ℕ), #ι < κ → ¬ Dom f

private theorem dominating_family_of_minimal_size :
    ∃ (κ : Cardinal) (f : κ.ord.ToType → ℕ → ℕ), Dom f ∧ MinimalDom κ := by
  let S : Set Cardinal := {κ | ∃ (I : Type) (f : I → ℕ → ℕ), #I = κ ∧ Dom f}
  have hS : S.Nonempty := by
    refine ⟨#(ℕ → ℕ), ℕ → ℕ, id, rfl, ?_⟩
    intro g
    exact ⟨g, Eventually.of_forall fun _ => le_rfl⟩
  obtain ⟨κ, ⟨I, f, hcard, hdom⟩, hleast⟩ :=
    WellFounded.has_min wellFounded_lt S hS
  let e : κ.ord.ToType ≃ I := Classical.choice
    (Cardinal.eq.mp ((mk_ord_toType κ).trans hcard.symm))
  refine ⟨κ, f ∘ e, ?_, ?_⟩
  · rintro g
    rcases hdom g with ⟨i, hi⟩
    exact ⟨e.symm i, by simpa using hi⟩
  · intro J u hJ hu
    apply hleast (#J) ⟨J, u, rfl, hu⟩ hJ

private theorem size_below_rank {κ : Cardinal} (i : κ.ord.ToType) : #(Iio i) < κ := by
  have h := mk_Iio_lt i (by rw [mk_ord_toType, Ordinal.type_toType])
  simpa only [mk_ord_toType, Ordinal.type_toType] using h

private theorem menger_of_card_lt_dom {κ : Cardinal} (hκ : MinimalDom κ)
    {X : Set ℝ} (hX : #X < κ) : IsMenger X := by
  classical
  intro 𝒰 h𝒰
  by_cases he : X.Nonempty
  · have hc (n : ℕ) : ∃ V : ℕ → Set ℝ, (∀ k, V k ∈ 𝒰 n) ∧
        X ⊆ ⋃ k, V k := by
      rcases TopologicalSpace.isOpen_sUnion_countable _ (h𝒰 n).1 with
        ⟨T, hTcount, hTin, hTcover⟩
      have hTX : X ⊆ ⋃₀ T := hTcover ▸ (h𝒰 n).2
      rcases he with ⟨x, hx⟩
      rcases mem_sUnion.mp (hTX hx) with ⟨V, hV, -⟩
      rcases hTcount.exists_eq_range ⟨V, hV⟩ with ⟨v, rfl⟩
      exact ⟨v, fun k => hTin (mem_range_self k), by simpa only [sUnion_range] using hTX⟩
    choose V hV hcover using hc
    have ha (x : X) (n : ℕ) : ∃ k, (x : ℝ) ∈ V n k := mem_iUnion.mp (hcover n x.2)
    choose a ha_mem using ha
    have hsmall := hκ a hX
    have hn : ¬ (∀ g : ℕ → ℕ, ∃ x : X, g ≤ᶠ[atTop] a x) := hsmall
    push Not at hn
    rcases hn with ⟨g, hg⟩
    refine ⟨fun n => (Finset.range (g n)).image (V n), ?_, ?_⟩
    · intro n W hW
      rcases Finset.mem_image.mp hW with ⟨k, -, rfl⟩
      exact hV n k
    · intro x hx
      have hnot : ¬ ∀ᶠ n in atTop, g n ≤ a ⟨x, hx⟩ n := hg ⟨x, hx⟩
      push Not at hnot
      rcases hnot.exists with ⟨n, hn⟩
      apply mem_iUnion.mpr
      refine ⟨n, mem_sUnion.mpr ⟨V n (a ⟨x, hx⟩ n), ?_, ha_mem ⟨x, hx⟩ n⟩⟩
      exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hn, rfl⟩
  · refine ⟨fun _ => ∅, ?_, ?_⟩
    · simp
    · intro x hx
      exact (he ⟨x, hx⟩).elim

private def Window (r : ℕ → ℕ → ℕ) (bit : Bool) (n k : ℕ) : Set CodeSpace :=
  {z | ∃ j : Fin (k + 1), z (r n j) = bit}

private theorem window_isOpen (r : ℕ → ℕ → ℕ) (bit : Bool) (n k : ℕ) :
    IsOpen (Window r bit n k) := by
  have h : Window r bit n k =
      ⋃ j : Fin (k + 1), (fun z : CodeSpace => z (r n j)) ⁻¹' {bit} := by
    ext z
    simp [Window]
  rw [h]
  exact isOpen_iUnion fun j => (isOpen_discrete {bit}).preimage (continuous_apply (r n j))

private theorem window_le (r : ℕ → ℕ → ℕ) (bit : Bool) (n : ℕ) {k l : ℕ}
    (h : k ≤ l) : Window r bit n k ⊆ Window r bit n l := by
  rintro z ⟨j, hj⟩
  refine ⟨⟨j, Nat.lt_succ_of_le (Nat.le_of_lt_succ j.isLt |>.trans h)⟩, hj⟩

private theorem eventually_window_of_hurewicz (S : Set CodeSpace)
    (r : ℕ → ℕ → ℕ) (bit : Bool)
    (hc : ∀ z ∈ S, ∀ n, ∃ k, z ∈ Window r bit n k)
    (h : IsHurewicz (embedCode '' S)) :
    ∃ g : ℕ → ℕ, ∀ z ∈ S, ∀ᶠ n in atTop, z ∈ Window r bit n (g n) := by
  classical
  have hreal (n k : ℕ) : ∃ U : Set ℝ, IsOpen U ∧
      embedCode ⁻¹' U = Window r bit n k :=
    embedCode_isEmbedding.isInducing.isOpen_iff.mp (window_isOpen r bit n k)
  choose U hU hu using hreal
  have hcover (n : ℕ) :
      (∀ A ∈ Set.range (U n), IsOpen A) ∧ embedCode '' S ⊆ ⋃₀ Set.range (U n) := by
    constructor
    · rintro A ⟨k, rfl⟩
      exact hU n k
    · rintro y ⟨z, hz, rfl⟩
      rcases hc z hz n with ⟨k, hk⟩
      apply mem_sUnion.mpr
      refine ⟨U n k, mem_range_self k, ?_⟩
      change z ∈ embedCode ⁻¹' U n k
      rw [hu]
      exact hk
  obtain ⟨F, hF, hFcover⟩ := h (fun n => Set.range (U n)) hcover
  have hchosen (n : ℕ) (A : Set ℝ) (ha : A ∈ F n) : ∃ k, U n k = A := hF n ha
  choose pick hpick using hchosen
  refine ⟨fun n => (F n).attach.sup (fun A => pick n A A.2), ?_⟩
  intro z hz
  filter_upwards [hFcover (embedCode z) (mem_image_of_mem embedCode hz)] with n hn
  rcases mem_sUnion.mp hn with ⟨A, hA, hzA⟩
  change A ∈ F n at hA
  have hzw : z ∈ Window r bit n (pick n A hA) := by
    rw [← hu, hpick]
    exact hzA
  exact window_le r bit n (Finset.le_sup (Finset.mem_attach _ ⟨A, hA⟩)) hzw

private def spikeCode (f : ℕ → ℕ) (m : ℕ) : Bool :=
  decide (m.unpair.2 = f m.unpair.1)

private theorem spike_window (f : ℕ → ℕ) (n k : ℕ) :
    spikeCode f ∈ Window Nat.pair true n k ↔ f n ≤ k := by
  constructor
  · rintro ⟨j, hj⟩
    have heq : (j : ℕ) = f n := by simpa [spikeCode] using hj
    exact heq ▸ Nat.le_of_lt_succ j.isLt
  · intro hk
    refine ⟨⟨f n, Nat.lt_succ_of_le hk⟩, ?_⟩
    simp [spikeCode]

private theorem witness_from_small_unbounded {κ : Cardinal} (hκ : MinimalDom κ)
    {ι : Type} (f : ι → ℕ → ℕ) (hι : #ι < κ)
    (hunbounded : ¬ ∃ g : ℕ → ℕ, ∀ i, f i ≤ᶠ[atTop] g) :
    existsMengerNotHurewicz := by
  let S : Set CodeSpace := Set.range (fun i => spikeCode (f i))
  have hcard : #(embedCode '' S) < κ := by
    calc
      #(embedCode '' S) ≤ #S := mk_image_le
      _ ≤ #ι := mk_range_le
      _ < κ := hι
  refine ⟨embedCode '' S, menger_of_card_lt_dom hκ hcard, ?_⟩
  intro hH
  have hc : ∀ z ∈ S, ∀ n, ∃ k, z ∈ Window Nat.pair true n k := by
    rintro z ⟨i, rfl⟩ n
    exact ⟨f i n, (spike_window (f i) n _).mpr le_rfl⟩
  rcases eventually_window_of_hurewicz S Nat.pair true hc hH with ⟨g, hg⟩
  apply hunbounded
  refine ⟨g, ?_⟩
  intro i
  filter_upwards [hg (spikeCode (f i)) (mem_range_self i)] with n hn
  exact (spike_window (f i) n (g n)).mp hn

private theorem not_finitely_supported {z : CodeSpace}
    (hz : ¬ ∃ F : Finset ℕ, z = fun j => decide (j ∈ F)) (n : ℕ) :
    ∃ j ≥ n, z j = true := by
  classical
  by_contra h
  push Not at h
  apply hz
  refine ⟨(Finset.range n).filter (fun j => z j = true), ?_⟩
  funext j
  by_cases hj : j < n
  · simp [Finset.mem_range, hj]
  · have hfalse : z j = false := Bool.eq_false_of_not_eq_true (h j (Nat.le_of_not_gt hj))
    simp [Finset.mem_range, hj, hfalse]

private theorem supported_code_has_false (F : Finset ℕ) (n : ℕ) :
    ∃ k, (fun j => decide (j ∈ F)) ∈ Window max false n k := by
  let k := max n (F.sup id + 1)
  refine ⟨k, ⟨k, Nat.lt_succ_self _⟩, ?_⟩
  have hn : n ≤ k := le_max_left _ _
  have hk : k ∉ F := by
    intro h
    have hle := Finset.le_sup (f := id) h
    have hlt : F.sup id < k := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    exact (not_lt_of_ge hle) hlt
  simpa only [max_eq_right hn] using decide_eq_false hk

private def endpoint (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => max (endpoint s i) (s (endpoint s i)) + 1

private theorem endpoint_mono (s : ℕ → ℕ) : StrictMono (endpoint s) := by
  apply strictMono_nat_of_lt_succ
  intro i
  exact Nat.lt_succ_of_le (le_max_left _ _)

private theorem endpoint_index_le (s : ℕ → ℕ) (i : ℕ) : i ≤ endpoint s i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i hi =>
    exact (Nat.succ_le_succ hi).trans (Nat.succ_le_succ (le_max_left _ _))

private noncomputable def alternatingCode (s : ℕ → ℕ) (j : ℕ) : Bool :=
  open scoped Classical in
  decide (∃ i : ℕ, endpoint s (2 * i) ≤ j ∧ j < endpoint s (2 * i + 1))

private theorem alternating_even {s : ℕ → ℕ} {i j : ℕ}
    (hlo : endpoint s (2 * i) ≤ j) (hhi : j < endpoint s (2 * i + 1)) :
    alternatingCode s j = true := by
  classical
  exact decide_eq_true ⟨i, hlo, hhi⟩

private theorem alternating_odd {s : ℕ → ℕ} {i j : ℕ}
    (hlo : endpoint s (2 * i + 1) ≤ j) (hhi : j < endpoint s (2 * i + 2)) :
    alternatingCode s j = false := by
  classical
  apply decide_eq_false
  rintro ⟨m, hmlo, hmhi⟩
  by_cases hmi : m ≤ i
  · exact hmhi.not_ge (((endpoint_mono s).monotone (by omega)).trans hlo)
  · exact hhi.not_ge (((endpoint_mono s).monotone (by omega)).trans hmlo)

private theorem alternating_has_bit (s : ℕ → ℕ) (bit : Bool) (n : ℕ) :
    ∃ k, alternatingCode s ∈ Window max bit n k := by
  cases bit
  · let j := endpoint s (2 * n + 1)
    have hj : n ≤ j := (by omega : n ≤ 2 * n + 1).trans (endpoint_index_le s _)
    refine ⟨j, ⟨j, Nat.lt_succ_self _⟩, ?_⟩
    rw [max_eq_right hj]
    exact alternating_odd (i := n) le_rfl (endpoint_mono s (by omega))
  · let j := endpoint s (2 * n)
    have hj : n ≤ j := (by omega : n ≤ 2 * n).trans (endpoint_index_le s _)
    refine ⟨j, ⟨j, Nat.lt_succ_self _⟩, ?_⟩
    rw [max_eq_right hj]
    exact alternating_even (i := n) le_rfl (endpoint_mono s (by omega))

private theorem alternating_avoids_eventual_window {s g : ℕ → ℕ}
    (hsg : g ≤ᶠ[atTop] s) (bit : Bool) :
    ¬ ∀ᶠ n in atTop, alternatingCode s ∈ Window max bit n (g n) := by
  intro he
  rcases eventually_atTop.mp (hsg.and he) with ⟨N, hN⟩
  let m := 2 * N + if bit then 1 else 0
  let n := endpoint s m
  have hNn : N ≤ n := (by dsimp [m]; split <;> omega : N ≤ m).trans
    (endpoint_index_le s m)
  obtain ⟨hgle, ⟨j, hj⟩⟩ := hN n hNn
  have hjlo : n ≤ max n (j : ℕ) := le_max_left _ _
  have hjhi : max n (j : ℕ) < endpoint s (m + 1) := by
    apply max_lt
    · exact endpoint_mono s (Nat.lt_succ_self m)
    · have : (j : ℕ) ≤ g n := Nat.le_of_lt_succ j.isLt
      exact lt_of_le_of_lt (this.trans hgle) (Nat.lt_succ_of_le (le_max_right _ _))
  cases bit
  · exact Bool.noConfusion ((alternating_even (i := N) hjlo hjhi).symm.trans hj)
  · exact Bool.noConfusion ((alternating_odd (i := N) hjlo hjhi).symm.trans hj)

private theorem menger_of_alternating_family {κ : Cardinal} (hκ : MinimalDom κ)
    (s : κ.ord.ToType → ℕ → ℕ)
    (hs : ∀ g : ℕ → ℕ, ∃ i, ∀ j ≥ i, g ≤ᶠ[atTop] s j) :
    IsMenger (embedCode ''
      (Set.range (fun F : Finset ℕ => fun j => decide (j ∈ F)) ∪
        Set.range (fun i => alternatingCode (s i)))) := by
  classical
  let E : Set CodeSpace := Set.range (fun F : Finset ℕ => fun j => decide (j ∈ F))
  let S : Set CodeSpace := E ∪ Set.range (fun i => alternatingCode (s i))
  let X : Set ℝ := embedCode '' S
  change IsMenger X
  intro 𝒰 hc
  have hcount : (embedCode '' E).Countable := (countable_range _).image _
  have hnonempty : (embedCode '' E).Nonempty := (range_nonempty _).image _
  obtain ⟨q, hq⟩ := hcount.exists_eq_range hnonempty
  have hqX (n : ℕ) : q n ∈ X := by
    have hqe : q n ∈ embedCode '' E := hq.symm ▸ mem_range_self n
    exact Set.image_mono subset_union_left hqe
  have hpick (n : ℕ) : ∃ V ∈ 𝒰 n, q n ∈ V := mem_sUnion.mp ((hc n).2 (hqX n))
  choose V hV hqV using hpick
  let O : Set ℝ := ⋃ n, V n
  have hopen : IsOpen O := isOpen_iUnion fun n => (hc n).1 (V n) (hV n)
  have hEsub : embedCode '' E ⊆ O := by
    rw [hq]
    rintro y ⟨n, rfl⟩
    exact mem_iUnion.mpr ⟨n, hqV n⟩
  let K : Set CodeSpace := (embedCode ⁻¹' O)ᶜ
  have hcompact : IsCompact K :=
    (hopen.preimage embedCode_isEmbedding.continuous).isClosed_compl.isCompact
  have hfinite (n : ℕ) : ∃ k, K ⊆ Window max true n k := by
    have hcoverK : K ⊆ ⋃ k, Window max true n k := by
      intro z hz
      have hnot : ¬ ∃ F : Finset ℕ, z = fun j => decide (j ∈ F) := by
        rintro ⟨F, rfl⟩
        exact hz (hEsub (mem_image_of_mem embedCode (mem_range_self F)))
      rcases not_finitely_supported hnot n with ⟨j, hjlo, hjbit⟩
      apply mem_iUnion.mpr
      refine ⟨j, ⟨j, Nat.lt_succ_self _⟩, ?_⟩
      simpa only [max_eq_right hjlo] using hjbit
    obtain ⟨T, hT⟩ := hcompact.elim_finite_subcover _ (window_isOpen max true n) hcoverK
    refine ⟨T.sup id, ?_⟩
    intro z hz
    obtain ⟨k, hk, hzw⟩ := mem_iUnion₂.mp (hT hz)
    exact window_le max true n (Finset.le_sup (f := id) hk) hzw
  choose g hg using hfinite
  obtain ⟨i, hi⟩ := hs g
  have hleftover : X \ O ⊆
      (fun j : κ.ord.ToType => embedCode (alternatingCode (s j))) '' Iio i := by
    intro y hy
    obtain ⟨⟨z, hz, rfl⟩, hyO⟩ := hy
    rcases hz with hze | ⟨j, rfl⟩
    · exact (hyO (hEsub (mem_image_of_mem embedCode hze))).elim
    · refine ⟨j, ?_, rfl⟩
      change j < i
      by_contra hj
      have hzK : alternatingCode (s j) ∈ K := hyO
      have hforall : ∀ᶠ n in atTop, alternatingCode (s j) ∈ Window max true n (g n) :=
        Eventually.of_forall fun n => hg n hzK
      exact alternating_avoids_eventual_window (hi j (le_of_not_gt hj)) true hforall
  have hsize : #(↥(X \ O)) < κ :=
    ((mk_le_mk_of_subset hleftover).trans mk_image_le).trans_lt (size_below_rank i)
  obtain ⟨F, hF, hFX⟩ := (menger_of_card_lt_dom hκ hsize) 𝒰
    (fun n => ⟨(hc n).1, sdiff_subset.trans (hc n).2⟩)
  refine ⟨fun n => insert (V n) (F n), ?_, ?_⟩
  · intro n W hW
    rcases Finset.mem_insert.mp hW with rfl | hWF
    · exact hV n
    · exact hF n hWF
  · intro y hy
    by_cases hyO : y ∈ O
    · rcases mem_iUnion.mp hyO with ⟨n, hyn⟩
      exact mem_iUnion.mpr ⟨n, mem_sUnion.mpr
        ⟨V n, Finset.mem_insert_self _ _, hyn⟩⟩
    · rcases mem_iUnion.mp (hFX ⟨hy, hyO⟩) with ⟨n, hyn⟩
      rcases mem_sUnion.mp hyn with ⟨W, hWF, hyW⟩
      exact mem_iUnion.mpr ⟨n, mem_sUnion.mpr
        ⟨W, Finset.mem_insert_of_mem hWF, hyW⟩⟩

/--
Resolved true: in ZFC there is a set of reals with the Menger property and without the Hurewicz
property. Chaber and Pol proved it on a dichotomic basis, Tsaban and Zdomskyy constructed a concrete
example, and the problem list's Notes added in proof record the answer 'Yes'. Source: B. Tsaban,
Selection principles in mathematics: A milestone of open problems, Note di Matematica 22
(2003/2004), arXiv:math/0312182, Problem 5.1; resolution: B. Tsaban and L. Zdomskyy, Scales, fields,
and a problem of Hurewicz, J. Eur. Math. Soc. 10 (2008), 837-866, arXiv:math/0507043, Abstract and
Section 1: a theorem of Chaber and Pol gives, in ZFC, a set of reals without the Hurewicz property
all of whose finite powers have the Menger property, and Section 3 constructs a concrete set of
reals with Menger's but not Hurewicz's property; the problem list's Notes added in proof record the
answer 'Yes' for Problem 5.1, https://arxiv.org/abs/math/0507043.
-/
public theorem existsMengerNotHurewicz_holds : existsMengerNotHurewicz := by
  classical
  obtain ⟨κ, d, hdom, hκ⟩ := dominating_family_of_minimal_size
  by_cases hsmaller : ∃ (I : Type) (f : I → ℕ → ℕ), #I < κ ∧
      ¬ ∃ g : ℕ → ℕ, ∀ i, f i ≤ᶠ[atTop] g
  · rcases hsmaller with ⟨I, f, hI, hf⟩
    exact witness_from_small_unbounded hκ f hI hf
  · have hbound (i : κ.ord.ToType) :
        ∃ g : ℕ → ℕ, ∀ j : Iio i, d j ≤ᶠ[atTop] g := by
      by_contra h
      exact hsmaller ⟨Iio i, fun j => d j, size_below_rank i, h⟩
    choose t ht using hbound
    let s (i : κ.ord.ToType) (n : ℕ) := max (d i n) (t i n)
    have htail (g : ℕ → ℕ) : ∃ i, ∀ j ≥ i, g ≤ᶠ[atTop] s j := by
      rcases hdom g with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      intro j hj
      rcases hj.eq_or_lt with rfl | hlt
      · exact hi.mono fun n hn => hn.trans (le_max_left _ _)
      · filter_upwards [hi, ht j ⟨i, hlt⟩] with n hgi hdi
        exact hgi.trans (hdi.trans (le_max_right _ _))
    let E : Set CodeSpace := Set.range (fun F : Finset ℕ => fun j => decide (j ∈ F))
    let S : Set CodeSpace := E ∪ Set.range (fun i => alternatingCode (s i))
    refine ⟨embedCode '' S, menger_of_alternating_family hκ s htail, ?_⟩
    intro hH
    have hc : ∀ z ∈ S, ∀ n, ∃ k, z ∈ Window max false n k := by
      intro z hz n
      rcases hz with ⟨F, rfl⟩ | ⟨i, rfl⟩
      · exact supported_code_has_false F n
      · exact alternating_has_bit (s i) false n
    obtain ⟨g, hg⟩ := eventually_window_of_hurewicz S max false hc hH
    rcases htail g with ⟨i, hi⟩
    exact alternating_avoids_eventual_window (hi i le_rfl) false
      (hg (alternatingCode (s i)) (Or.inr (mem_range_self i)))

end MathlibExt.Topology.MengerNotHurewiczSetOfRealsAMR134Problem0002Wanted
