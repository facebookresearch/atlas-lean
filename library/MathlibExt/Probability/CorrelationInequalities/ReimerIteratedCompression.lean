/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.CorrelationInequalities.ReimerDownCompressionPairs
public import Mathlib.Combinatorics.SetFamily.HarrisKleitman

@[expose] public section

/-!
# Iterated down-compression to a lower set

Iterating Mathlib's down-compression over a list of coordinates turns any family into a lower set
(a down-closed family) of the same size, and along the way the (weighted) number of disjoint pairs
does not decrease.

## Main definitions

* `StatMech.iterDownComp cs 𝒜`: down-compression at the coordinates of `cs`, applied in turn.
* `StatMech.cmap i 𝒜`: the map realizing `Down.compression i 𝒜` as an image of `𝒜`.
* `StatMech.totalSize 𝒜 = ∑ S ∈ 𝒜, #S`, which strictly decreases under a nontrivial compression.

## Main results

* `StatMech.dpairsCount_iterDownComp_mono`, `StatMech.wdpairs_iterDownComp_mono`: monotonicity
  of the (weighted) disjoint-pair count along iterated compression.
* `StatMech.isLowerSet_iff_forall_downComp_eq_self`: a family is a lower set iff every
  down-compression fixes it.
* `StatMech.exists_iterDownComp_isLowerSet`: some iterated compression of `𝒜` is a lower set.
-/

open Finset
open scoped FinsetFamily

namespace StatMech

variable {α : Type*} [DecidableEq α]

theorem erase_mem_of_isLowerSet {𝒜 : Finset (Finset α)}
    (h : IsLowerSet (𝒜 : Set (Finset α))) {s : Finset α} (hs : s ∈ 𝒜) (i : α) :
    s.erase i ∈ 𝒜 := by
  have : (s.erase i : Finset α) ≤ s := Finset.erase_subset _ _
  exact h this hs

theorem downComp_eq_self_iff (i : α) (𝒜 : Finset (Finset α)) :
    Down.compression i 𝒜 = 𝒜 ↔ ∀ s ∈ 𝒜, s.erase i ∈ 𝒜 := by
  constructor
  · intro h s hs
    rw [← h] at hs ⊢
    exact Down.erase_mem_compression_of_mem_compression hs
  · intro h
    ext s
    rw [Down.mem_compression]
    constructor
    · rintro (⟨hs, _⟩ | ⟨_, hins⟩)
      · exact hs
      · have herase := h _ hins
        by_cases hi : i ∈ s
        · rwa [insert_eq_of_mem hi] at hins
        · rwa [erase_insert hi] at herase
    · intro hs
      exact Or.inl ⟨hs, h s hs⟩

theorem downComp_eq_self_of_isLowerSet {𝒜 : Finset (Finset α)}
    (h : IsLowerSet (𝒜 : Set (Finset α))) (i : α) :
    Down.compression i 𝒜 = 𝒜 :=
  (downComp_eq_self_iff i 𝒜).2 fun _ hs => erase_mem_of_isLowerSet h hs i

/-- Down-compression at each coordinate of `cs` in turn (the head of `cs` is applied last). -/
def iterDownComp (cs : List α) (𝒜 : Finset (Finset α)) : Finset (Finset α) :=
  cs.foldr Down.compression 𝒜

@[simp] theorem iterDownComp_nil (𝒜 : Finset (Finset α)) : iterDownComp [] 𝒜 = 𝒜 := rfl

@[simp] theorem iterDownComp_cons (i : α) (cs : List α) (𝒜 : Finset (Finset α)) :
    iterDownComp (i :: cs) 𝒜 = Down.compression i (iterDownComp cs 𝒜) := rfl

theorem iterDownComp_card (cs : List α) (𝒜 : Finset (Finset α)) :
    (iterDownComp cs 𝒜).card = 𝒜.card := by
  induction cs with
  | nil => rfl
  | cons i cs ih => rw [iterDownComp_cons, Down.card_compression, ih]

/-- For coordinates with decidable equality and a preorder-valued function `F` on pairs of
finite families, suppose compressing both families at any `i ∈ cs` never decreases `F` for any
pair. Then applying `iterDownComp cs` to both families does not decrease `F`. -/
private theorem le_iterDownComp_of_le_downComp {β : Type*} [Preorder β]
    (F : Finset (Finset α) → Finset (Finset α) → β) (cs : List α)
    (hstep : ∀ i ∈ cs, ∀ 𝒜 ℬ, F 𝒜 ℬ ≤ F (Down.compression i 𝒜) (Down.compression i ℬ))
    (𝒜 ℬ : Finset (Finset α)) :
    F 𝒜 ℬ ≤ F (iterDownComp cs 𝒜) (iterDownComp cs ℬ) := by
  unfold iterDownComp
  exact List.foldr_rel (l := cs) (f := Down.compression) (g := Down.compression)
    (a := 𝒜) (b := ℬ) (r := fun 𝒜' ℬ' => F 𝒜 ℬ ≤ F 𝒜' ℬ') le_rfl
    (fun i hi 𝒜' ℬ' h => le_trans h (hstep i hi 𝒜' ℬ'))

theorem dpairsCount_iterDownComp_mono (cs : List α) (𝒜 ℬ : Finset (Finset α)) :
    dpairsCount 𝒜 ℬ ≤ dpairsCount (iterDownComp cs 𝒜) (iterDownComp cs ℬ) :=
  le_iterDownComp_of_le_downComp dpairsCount cs
    (fun i _ 𝒜 ℬ => dpairsCount_downDown_mono 𝒜 ℬ i) 𝒜 ℬ

section Weighted

variable [Fintype α]

theorem wdpairs_iterDownComp_mono {w : α → Bool → ℝ} (hw : ∀ x b, 0 ≤ w x b) (cs : List α)
    (hdom : ∀ i ∈ cs, w i true ≤ w i false) (𝒜 ℬ : Finset (Finset α)) :
    wdpairs w 𝒜 ℬ ≤ wdpairs w (iterDownComp cs 𝒜) (iterDownComp cs ℬ) :=
  le_iterDownComp_of_le_downComp (wdpairs w) cs
    (fun i hi 𝒜 ℬ => wdpairs_downDown_mono hw i (hdom i hi) 𝒜 ℬ) 𝒜 ℬ

theorem wdpairs_symm_iterDownComp_mono {w : α → Bool → ℝ} (hsym : ∀ x, w x false = w x true)
    (cs : List α) (𝒜 ℬ : Finset (Finset α)) :
    wdpairs w 𝒜 ℬ ≤ wdpairs w (iterDownComp cs 𝒜) (iterDownComp cs ℬ) :=
  le_iterDownComp_of_le_downComp (wdpairs w) cs
    (fun i _ 𝒜 ℬ => wdpairs_symm_downDown_mono hsym i 𝒜 ℬ) 𝒜 ℬ

end Weighted

theorem dpairsCount_member_le_nonMember_of_isLowerSet {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : IsLowerSet (𝒜 : Set (Finset α))) (hℬ : IsLowerSet (ℬ : Set (Finset α))) (i : α) :
    dpairsCount (𝒜.memberSubfamily i) (ℬ.memberSubfamily i)
      ≤ dpairsCount (𝒜.nonMemberSubfamily i) (ℬ.nonMemberSubfamily i) :=
  le_trans
    (dpairsCount_mono_left _ h𝒜.memberSubfamily_subset_nonMemberSubfamily)
    (dpairsCount_mono_right _ hℬ.memberSubfamily_subset_nonMemberSubfamily)

section Weighted

variable [Fintype α]

theorem wdpairs'_member_le_nonMember_of_isLowerSet {w : α → Bool → ℝ} (hw : ∀ x b, 0 ≤ w x b)
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : IsLowerSet (𝒜 : Set (Finset α)))
    (hℬ : IsLowerSet (ℬ : Set (Finset α))) (i : α) :
    wdpairs' w i (𝒜.memberSubfamily i) (ℬ.memberSubfamily i)
      ≤ wdpairs' w i (𝒜.nonMemberSubfamily i) (ℬ.nonMemberSubfamily i) :=
  le_trans
    (wdpairs'_mono_left hw i _ h𝒜.memberSubfamily_subset_nonMemberSubfamily)
    (wdpairs'_mono_right hw i _ hℬ.memberSubfamily_subset_nonMemberSubfamily)

theorem fmarg'_mono {w : α → Bool → ℝ} (hw : ∀ x b, 0 ≤ w x b) (i : α)
    {𝒜 𝒜' : Finset (Finset α)} (h : 𝒜 ⊆ 𝒜') : fmarg' w i 𝒜 ≤ fmarg' w i 𝒜' := by
  unfold fmarg'
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun S _ _ => fwt'_nonneg hw i S)

theorem fmarg'_modular (w : α → Bool → ℝ) (i : α) (𝒜 ℬ : Finset (Finset α)) :
    fmarg' w i (𝒜 ∪ ℬ) + fmarg' w i (𝒜 ∩ ℬ) = fmarg' w i 𝒜 + fmarg' w i ℬ := by
  unfold fmarg'; exact Finset.sum_union_inter

theorem fmarg_le_downComp {w : α → Bool → ℝ} (hw : ∀ x b, 0 ≤ w x b) (i : α)
    (hdom : w i true ≤ w i false) (𝒜 : Finset (Finset α)) :
    fmarg w 𝒜 ≤ fmarg w (Down.compression i 𝒜) := by
  have hA := fmarg_split w 𝒜 i
  have hDA := fmarg_split w (Down.compression i 𝒜) i
  rw [downComp_memberSubfamily i 𝒜, downComp_nonMemberSubfamily i 𝒜] at hDA
  have hmod := fmarg'_modular w i (𝒜.memberSubfamily i) (𝒜.nonMemberSubfamily i)
  have hD : fmarg' w i (𝒜.nonMemberSubfamily i)
      ≤ fmarg' w i (𝒜.memberSubfamily i ∪ 𝒜.nonMemberSubfamily i) :=
    fmarg'_mono hw i Finset.subset_union_right
  have hw0 : 0 ≤ w i false := hw i false
  set w0 := w i false
  set w1 := w i true
  set Am := fmarg' w i (𝒜.memberSubfamily i)
  set An := fmarg' w i (𝒜.nonMemberSubfamily i)
  set DUc := fmarg' w i (𝒜.memberSubfamily i ∩ 𝒜.nonMemberSubfamily i)
  set Dcc := fmarg' w i (𝒜.memberSubfamily i ∪ 𝒜.nonMemberSubfamily i)
  have key : fmarg w (Down.compression i 𝒜) - fmarg w 𝒜 = (w0 - w1) * (Dcc - An) := by
    rw [hA, hDA]; linear_combination w1 * hmod
  nlinarith [key, mul_nonneg (sub_nonneg.mpr hdom) (sub_nonneg.mpr hD)]

theorem fmarg_le_iterDownComp {w : α → Bool → ℝ} (hw : ∀ x b, 0 ≤ w x b) (cs : List α)
    (hdom : ∀ i ∈ cs, w i true ≤ w i false) (𝒜 : Finset (Finset α)) :
    fmarg w 𝒜 ≤ fmarg w (iterDownComp cs 𝒜) :=
  le_iterDownComp_of_le_downComp (fun 𝒜 _ => fmarg w 𝒜) cs
    (fun i hi 𝒜 _ => fmarg_le_downComp hw i (hdom i hi) 𝒜) 𝒜 𝒜

end Weighted

theorem iterDownComp_eq_self_of_isLowerSet {𝒜 : Finset (Finset α)}
    (h : IsLowerSet (𝒜 : Set (Finset α))) (cs : List α) :
    iterDownComp cs 𝒜 = 𝒜 := by
  induction cs with
  | nil => rfl
  | cons i cs ih =>
      rw [iterDownComp_cons, ih, downComp_eq_self_of_isLowerSet h i]

theorem isLowerSet_of_erase_closed {𝒜 : Finset (Finset α)}
    (h : ∀ s ∈ 𝒜, ∀ i, s.erase i ∈ 𝒜) : IsLowerSet (𝒜 : Set (Finset α)) := by
  have key : ∀ (n : ℕ) (s t : Finset α), (s \ t).card = n → t ⊆ s → s ∈ 𝒜 → t ∈ 𝒜 := by
    intro n
    induction n with
    | zero =>
        intro s t hcard hts hs
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hcard
        rwa [Finset.Subset.antisymm hcard hts] at hs
    | succ n ih =>
        intro s t hcard hts hs
        have hne : (s \ t).Nonempty := by rw [← Finset.card_pos, hcard]; omega
        obtain ⟨a, ha⟩ := hne
        rw [Finset.mem_sdiff] at ha
        have hsa : s.erase a ∈ 𝒜 := h s hs a
        have hts' : t ⊆ s.erase a := by
          intro x hx
          rw [Finset.mem_erase]
          exact ⟨fun hxa => ha.2 (hxa ▸ hx), hts hx⟩
        have hdiff : s.erase a \ t = (s \ t).erase a := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
        have hcard' : (s.erase a \ t).card = n := by
          rw [hdiff, Finset.card_erase_of_mem (by rw [Finset.mem_sdiff]; exact ha), hcard]
          omega
        exact ih (s.erase a) t hcard' hts' hsa
  intro s t hts hs
  rw [mem_coe] at hs ⊢
  exact key _ s t rfl hts hs

theorem isLowerSet_iff_forall_downComp_eq_self (𝒜 : Finset (Finset α)) :
    IsLowerSet (𝒜 : Set (Finset α)) ↔ ∀ i, Down.compression i 𝒜 = 𝒜 := by
  constructor
  · intro h i; exact downComp_eq_self_of_isLowerSet h i
  · intro h
    refine isLowerSet_of_erase_closed (fun s hs i => ?_)
    exact (downComp_eq_self_iff i 𝒜).1 (h i) s hs

theorem dpairsCount_le_endpoint (cs : List α) (𝒜 ℬ : Finset (Finset α))
    (h𝒜 : IsLowerSet ((iterDownComp cs 𝒜) : Set (Finset α)))
    (hℬ : IsLowerSet ((iterDownComp cs ℬ) : Set (Finset α))) :
    dpairsCount 𝒜 ℬ ≤ dpairsCount (iterDownComp cs 𝒜) (iterDownComp cs ℬ)
      ∧ (∀ i, Down.compression i (iterDownComp cs 𝒜) = iterDownComp cs 𝒜)
      ∧ (∀ i, Down.compression i (iterDownComp cs ℬ) = iterDownComp cs ℬ) :=
  ⟨dpairsCount_iterDownComp_mono cs 𝒜 ℬ,
   fun i => downComp_eq_self_of_isLowerSet h𝒜 i,
   fun i => downComp_eq_self_of_isLowerSet hℬ i⟩

section Weighted

variable [Fintype α]

theorem wdpairs_le_endpoint {w : α → Bool → ℝ} (hw : ∀ x b, 0 ≤ w x b) (cs : List α)
    (hdom : ∀ i ∈ cs, w i true ≤ w i false) (𝒜 ℬ : Finset (Finset α))
    (h𝒜 : IsLowerSet ((iterDownComp cs 𝒜) : Set (Finset α)))
    (hℬ : IsLowerSet ((iterDownComp cs ℬ) : Set (Finset α))) :
    wdpairs w 𝒜 ℬ ≤ wdpairs w (iterDownComp cs 𝒜) (iterDownComp cs ℬ)
      ∧ ∀ i, wdpairs' w i ((iterDownComp cs 𝒜).memberSubfamily i)
                ((iterDownComp cs ℬ).memberSubfamily i)
              ≤ wdpairs' w i ((iterDownComp cs 𝒜).nonMemberSubfamily i)
                  ((iterDownComp cs ℬ).nonMemberSubfamily i) :=
  ⟨wdpairs_iterDownComp_mono hw cs hdom 𝒜 ℬ,
   fun i => wdpairs'_member_le_nonMember_of_isLowerSet hw h𝒜 hℬ i⟩

end Weighted

/-- The compression map: erase `i` from `s` when `s` contains `i` and `s.erase i ∉ 𝒜`. -/
noncomputable def cmap (i : α) (𝒜 : Finset (Finset α)) (s : Finset α) : Finset α :=
  if i ∈ s ∧ s.erase i ∉ 𝒜 then s.erase i else s

theorem downComp_eq_image_cmap (i : α) (𝒜 : Finset (Finset α)) :
    Down.compression i 𝒜 = 𝒜.image (cmap i 𝒜) := by
  ext s
  rw [Down.mem_compression, mem_image]
  constructor
  · rintro (⟨hs, herase⟩ | ⟨hns, hins⟩)
    · refine ⟨s, hs, ?_⟩
      unfold cmap; rw [ite_eq_right]; rintro ⟨_, hc⟩; exact hc herase
    · have hi : i ∉ s := fun hi => hns (by rwa [insert_eq_of_mem hi] at hins)
      refine ⟨insert i s, hins, ?_⟩
      unfold cmap
      rw [ite_eq_left ⟨mem_insert_self _ _, by rw [erase_insert hi]; exact hns⟩, erase_insert hi]
  · rintro ⟨t, ht, rfl⟩
    unfold cmap
    by_cases hcond : i ∈ t ∧ t.erase i ∉ 𝒜
    · rw [ite_eq_left hcond]
      exact Or.inr ⟨hcond.2, by rw [insert_erase hcond.1]; exact ht⟩
    · rw [ite_eq_right hcond]
      refine Or.inl ⟨ht, ?_⟩
      by_cases hi : i ∈ t
      · by_contra hc; exact hcond ⟨hi, hc⟩
      · rw [erase_eq_of_notMem hi]; exact ht

theorem cmap_injOn (i : α) (𝒜 : Finset (Finset α)) :
    Set.InjOn (cmap i 𝒜) (𝒜 : Set (Finset α)) := by
  intro s hs t ht heq
  rw [Finset.mem_coe] at hs ht
  unfold cmap at heq
  by_cases hcs : i ∈ s ∧ s.erase i ∉ 𝒜 <;> by_cases hct : i ∈ t ∧ t.erase i ∉ 𝒜
  · rw [ite_eq_left hcs, ite_eq_left hct] at heq
    rw [← insert_erase hcs.1, ← insert_erase hct.1, heq]
  · rw [ite_eq_left hcs, ite_eq_right hct] at heq; exact absurd (heq ▸ ht) hcs.2
  · rw [ite_eq_right hcs, ite_eq_left hct] at heq; exact absurd (heq ▸ hs) hct.2
  · rw [ite_eq_right hcs, ite_eq_right hct] at heq; exact heq

theorem cmap_card_le (i : α) (𝒜 : Finset (Finset α)) (s : Finset α) :
    (cmap i 𝒜 s).card ≤ s.card := by
  unfold cmap; split
  · exact card_erase_le
  · exact le_refl _

/-- The total size `∑ S ∈ 𝒜, #S` of a family. -/
noncomputable def totalSize (𝒜 : Finset (Finset α)) : ℕ := ∑ S ∈ 𝒜, S.card

theorem totalSize_downComp_le (i : α) (𝒜 : Finset (Finset α)) :
    totalSize (Down.compression i 𝒜) ≤ totalSize 𝒜 := by
  unfold totalSize
  rw [downComp_eq_image_cmap, Finset.sum_image (fun s hs t ht => cmap_injOn i 𝒜 hs ht)]
  exact Finset.sum_le_sum (fun s _ => cmap_card_le i 𝒜 s)

theorem totalSize_downComp_lt (i : α) (𝒜 : Finset (Finset α))
    (hne : Down.compression i 𝒜 ≠ 𝒜) :
    totalSize (Down.compression i 𝒜) < totalSize 𝒜 := by
  have hexists : ∃ s ∈ 𝒜, i ∈ s ∧ s.erase i ∉ 𝒜 := by
    by_contra hc
    refine hne ((downComp_eq_self_iff i 𝒜).2 (fun s hs => ?_))
    by_cases hi : i ∈ s
    · by_contra hcerase
      exact hc ⟨s, hs, hi, hcerase⟩
    · rwa [erase_eq_of_notMem hi]
  obtain ⟨s, hs, hisin, herasenot⟩ := hexists
  unfold totalSize
  rw [downComp_eq_image_cmap, Finset.sum_image (fun a ha b hb => cmap_injOn i 𝒜 ha hb)]
  refine Finset.sum_lt_sum (fun a _ => cmap_card_le i 𝒜 a) ⟨s, hs, ?_⟩
  unfold cmap
  rw [ite_eq_left ⟨hisin, herasenot⟩]
  exact card_erase_lt_of_mem hisin

/-- Some iterated down-compression of `𝒜` is a lower set. -/
theorem exists_iterDownComp_isLowerSet (𝒜 : Finset (Finset α)) :
    ∃ cs : List α, IsLowerSet ((iterDownComp cs 𝒜) : Set (Finset α)) := by
  generalize hM : totalSize 𝒜 = M
  induction M using Nat.strong_induction_on generalizing 𝒜 with
  | _ M ih =>
    by_cases hLow : IsLowerSet (𝒜 : Set (Finset α))
    · exact ⟨[], hLow⟩
    · rw [isLowerSet_iff_forall_downComp_eq_self] at hLow
      rw [not_forall] at hLow
      obtain ⟨i, hi⟩ := hLow
      have hlt : totalSize (Down.compression i 𝒜) < M := hM ▸ totalSize_downComp_lt i 𝒜 hi
      obtain ⟨cs, hcs⟩ :=
        ih (totalSize (Down.compression i 𝒜)) hlt (Down.compression i 𝒜) rfl
      refine ⟨cs ++ [i], ?_⟩
      have hfold : iterDownComp (cs ++ [i]) 𝒜 = iterDownComp cs (Down.compression i 𝒜) := by
        unfold iterDownComp; rw [List.foldr_append]; rfl
      rw [hfold]; exact hcs

theorem exists_dpairsCount_le_endpoint (𝒜 : Finset (Finset α)) :
    ∃ cs : List α, IsLowerSet ((iterDownComp cs 𝒜) : Set (Finset α))
      ∧ dpairsCount 𝒜 𝒜 ≤ dpairsCount (iterDownComp cs 𝒜) (iterDownComp cs 𝒜) := by
  obtain ⟨cs, hcs⟩ := exists_iterDownComp_isLowerSet 𝒜
  exact ⟨cs, hcs, dpairsCount_iterDownComp_mono cs 𝒜 𝒜⟩

end StatMech
