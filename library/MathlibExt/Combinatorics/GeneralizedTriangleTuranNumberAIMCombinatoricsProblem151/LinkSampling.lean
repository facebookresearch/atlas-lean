/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.CongrExclamation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto
public import MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151.CleanCloning
public import MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151.TransversalDeficit
import MathlibExt.Data.Fintype.PrescribedFunctions

/-!
# Sampling representatives of the eleven classes

For independent uniform representatives, any prescribed partial transversal has probability
one over the product of its part sizes. In a sample inducing the design with active pairs,
the eligible link of a vertex has disjoint three-faces. At thirty blocks it is the whole
star of the unique inactive color.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151Wanted

namespace FiveTriangle

open Finset

open scoped BigOperators

section

variable {α : Type*} {A : Fin 11 → Finset α} {φ : α → Fin 11}

open scoped Classical in
/-- Fraction of transversals satisfying `P`, or zero if there are no transversals. -/
private noncomputable def chance (A : Fin 11 → Finset α) (P : (Fin 11 → α) → Prop) : ℝ :=
  𝔼 x ∈ Fintype.piFinset A, if P x then (1 : ℝ) else 0

/-- A transversal event has nonnegative chance by `Finset.expect_nonneg`. -/
private lemma chance_nonneg (P : (Fin 11 → α) → Prop) : 0 ≤ chance A P :=
  expect_nonneg fun _ _ => by split <;> norm_num

private lemma chance_card (P : (Fin 11 → α) → Prop) [DecidablePred P] :
    chance A P = (((Fintype.piFinset A).filter P).card : ℝ) / (Fintype.piFinset A).card := by
  classical
  rw [chance, expect_eq_sum_div_card, ← sum_boole]
  congr!

private lemma chance_expect (P : (Fin 11 → α) → Prop) [DecidablePred P] :
    chance A P = 𝔼 x ∈ Fintype.piFinset A, if P x then (1 : ℝ) else 0 := by
  unfold chance
  congr!

private lemma chance_mono {P Q : (Fin 11 → α) → Prop}
    (h : ∀ x ∈ Fintype.piFinset A, P x → Q x) : chance A P ≤ chance A Q := by
  classical
  rw [chance_card, chance_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hx, hp⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx, h x hx hp⟩

private lemma union_bound {ι : Type*} (s : Finset ι) (Q : ι → (Fin 11 → α) → Prop)
    {P : (Fin 11 → α) → Prop} (h : ∀ x ∈ Fintype.piFinset A, P x → ∃ i ∈ s, Q i x) :
    chance A P ≤ ∑ i ∈ s, chance A (Q i) := by
  classical
  unfold chance
  rw [← expect_sum_comm]
  apply expect_le_expect
  intro x hx
  split
  · next hp =>
      obtain ⟨i, hi, hq⟩ := h x hx hp
      apply le_trans _ (single_le_sum (f := fun i => if Q i x then (1 : ℝ) else 0)
        (fun _ _ => by split <;> norm_num) hi)
      simp [hq]
  · exact sum_nonneg fun _ _ => by split <;> norm_num

private lemma chance_or (P Q : (Fin 11 → α) → Prop) :
    chance A (fun x => P x ∨ Q x) ≤ chance A P + chance A Q := by
  classical
  unfold chance
  rw [← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  by_cases hp : P x <;> by_cases hq : Q x <;> norm_num [hp, hq]

private lemma chance_not (hn : ∀ i, (A i).Nonempty) (P : (Fin 11 → α) → Prop) :
    chance A (fun x => ¬ P x) = 1 - chance A P := by
  classical
  rw [eq_sub_iff_add_eq, chance, chance, ← expect_add_distrib]
  convert expect_const (Fintype.piFinset_nonempty.mpr hn) (1 : ℝ) using 1
  apply expect_congr rfl
  intro x hx
  by_cases hp : P x <;> simp [hp]

-- Prescribing a partial transversal fixes one entry in each of its colors.
private lemma hit_pattern (hn : ∀ i, (A i).Nonempty) (S : Finset (Fin 11))
    (f : Fin 11 → α) (hf : ∀ i ∈ S, f i ∈ A i) :
    chance A (fun x => ∀ i ∈ S, x i = f i) * (∏ i ∈ S, ((A i).card : ℝ)) = 1 := by
  classical
  have he : ((Fintype.piFinset A).filter (fun x => ∀ i ∈ S, x i = f i)).card =
      ∏ i ∈ univ \ S, (A i).card := by
    convert Fintype.card_filter_piFinset_eqOn_of_mem A S (fun i => f i.val)
      (fun i => hf _ i.property) using 2
    ext x
    simp [Subtype.forall]
  have hp := card_pos.mpr (Fintype.piFinset_nonempty.mpr hn)
  rw [chance_card, he, div_mul_eq_mul_div, div_eq_iff (by positivity), one_mul,
    Fintype.card_piFinset, ← Nat.cast_prod, ← Nat.cast_mul, prod_sdiff (subset_univ S)]

/-- The classes are disjoint, nonempty, and indexed by their colors. -/
private structure Pool (A : Fin 11 → Finset α) (φ : α → Fin 11) : Prop where
  nonempty : ∀ i, (A i).Nonempty
  color : ∀ i, ∀ v ∈ A i, φ v = i

/-- Vertices selected by a transversal. -/
private def picked [DecidableEq α] (x : Fin 11 → α) := univ.image x

private lemma Pool.left (h : Pool A φ) {x : Fin 11 → α} (hx : x ∈ Fintype.piFinset A) :
    Function.LeftInverse φ x := fun i => h.color i _ (Fintype.mem_piFinset.mp hx i)

variable [DecidableEq α]

private lemma Pool.hit (h : Pool A φ) (T : Finset α) (ht : ∀ v ∈ T, v ∈ A (φ v))
    (hi : Set.InjOn φ ↑T) :
    chance A (fun x => T ⊆ picked x) * (∏ v ∈ T, ((A (φ v)).card : ℝ)) = 1 := by
  let S := T.image φ
  have hselect (i : Fin 11) : ∃ v ∈ A i, i ∈ S → v ∈ T := by
    by_cases hs : i ∈ S
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hs
      exact ⟨v, ht _ hv, fun _ => hv⟩
    · obtain ⟨v, hv⟩ := h.nonempty i
      exact ⟨v, hv, fun hi => (hs hi).elim⟩
  choose f hf hf' using hselect
  have he (x) (hx : x ∈ Fintype.piFinset A) : T ⊆ picked x ↔ ∀ i ∈ S, x i = f i := by
    constructor
    · intro hs i hsi
      obtain ⟨j, _, hj⟩ := mem_image.mp (hs (hf' i hsi))
      have hji := (h.left hx j).symm.trans ((congrArg φ hj).trans (h.color _ _ (hf i)))
      exact hji ▸ hj
    · intro hs v hv
      have hφ := mem_image_of_mem φ hv
      refine mem_image.mpr ⟨φ v, mem_univ _, (hs _ hφ).trans ?_⟩
      exact hi (hf' _ hφ) hv (h.color _ _ (hf _))
  have hc : chance A (fun x => T ⊆ picked x) = chance A (fun x => ∀ i ∈ S, x i = f i) :=
    le_antisymm (chance_mono fun x hx => (he x hx).mp) (chance_mono fun x hx => (he x hx).mpr)
  rw [hc, ← prod_image (f := fun i => ((A i).card : ℝ)) hi]
  exact hit_pattern h.nonempty S f fun i _ => hf i

/-- Restrict a uniform family to a transversal and record the colors. -/
private def sample (F : Finset (Finset α)) (k : ℕ) (x : Fin 11 → α) :=
  (univ.powersetCard k).filter fun S => S.image x ∈ F

private lemma sample_eq {F : Finset (Finset α)} {k : ℕ} (hu : SetFamily.IsUniform F k)
    (h : Pool A φ) {x : Fin 11 → α} (hx : x ∈ Fintype.piFinset A) :
    sample F k x = (F.filter (· ⊆ picked x)).image (fun T => T.image φ) := by
  have hl := h.left hx
  ext S
  constructor
  · intro hs
    obtain ⟨hs, ht⟩ := mem_filter.mp hs
    refine mem_image.mpr ⟨_, mem_filter.mpr ⟨ht, image_subset_image (subset_univ S)⟩, ?_⟩
    simp [image_image, hl.comp_eq_id]
  · intro hs
    obtain ⟨T, ht, rfl⟩ := mem_image.mp hs
    obtain ⟨ht, hsub⟩ := mem_filter.mp ht
    have he : (T.image φ).image x = T := by
      rw [image_image]
      convert image_congr (s := T) (f := x ∘ φ) (g := id) ?_ using 1
      · simp
      · intro v hv
        obtain ⟨i, _, rfl⟩ := mem_image.mp (hsub hv)
        simp [hl i]
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, by rwa [he]⟩
    exact (card_image_of_injective _ hl.injective).symm.trans ((congrArg card he).trans (hu _ ht))

private lemma sample_weight {F : Finset (Finset α)} {k : ℕ} (hu : SetFamily.IsUniform F k)
    (h : Pool A φ) (hs : ∀ T ∈ F, ∀ v ∈ T, v ∈ A (φ v)) (hi : ∀ T ∈ F, Set.InjOn φ ↑T) :
    (𝔼 x ∈ Fintype.piFinset A, weight (sample F k x) (fun i => (A i).card)) = (F.card : ℝ) := by
  let w := fun T : Finset α => ∏ v ∈ T, ((A (φ v)).card : ℝ)
  have hw (x) (hx : x ∈ Fintype.piFinset A) :
      weight (sample F k x) (fun i => (A i).card) =
        ∑ T ∈ F, (if T ⊆ picked x then (1 : ℝ) else 0) * w T := by
    rw [sample_eq hu h hx, weight, sum_image]
    · simp only [ite_mul, one_mul, zero_mul]
      rw [← sum_filter]
      exact sum_congr rfl fun T ht => prod_image (hi T (mem_filter.mp ht).1)
    · intro T ht U hu he
      have hinv (V : Finset α) (hv : V ⊆ picked x) : (V.image φ).image x = V := by
        rw [image_image]
        conv_rhs => rw [← image_id (s := V)]
        apply image_congr
        intro v hvt
        obtain ⟨i, _, rfl⟩ := mem_image.mp (hv hvt)
        simp [h.left hx i]
      exact (hinv T (mem_filter.mp ht).2).symm.trans
        ((congrArg (image x) he).trans (hinv U (mem_filter.mp hu).2))
  rw [expect_congr rfl hw, expect_sum_comm]
  calc
    _ = ∑ _T ∈ F, (1 : ℝ) := by
      refine sum_congr rfl fun T ht => ?_
      rw [← expect_mul]
      have he := h.hit T (hs T ht) (hi T ht)
      unfold chance at he
      convert he using 1
      congr!
    _ = _ := by simp

end

section

variable {n : ℕ} {G : Finset (Finset (Fin n))}

-- The analogous link lemmas in `ClusterFreeErdosKoRadoOWR1386Problem011` are private.
/-- The link of a vertex, with the vertex itself removed. -/
private def link {α : Type*} [DecidableEq α] (G : Finset (Finset α)) (v : α) :=
  (G.filter (v ∈ ·)).image fun B => B.erase v

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {v : α} {T : Finset α}

private lemma mem_link : T ∈ link F v ↔ v ∉ T ∧ insert v T ∈ F := by
  constructor
  · intro ht
    obtain ⟨B, hb, rfl⟩ := mem_image.mp ht
    obtain ⟨hb, hv⟩ := mem_filter.mp hb
    exact ⟨notMem_erase _ _, by rwa [insert_erase hv]⟩
  · rintro ⟨hv, hb⟩
    exact mem_image.mpr ⟨insert v T, mem_filter.mpr ⟨hb, mem_insert_self ..⟩, erase_insert hv⟩

private lemma card_link (F : Finset (Finset α)) (v : α) :
    (link F v).card = (F.filter (v ∈ ·)).card := by
  apply card_image_of_injOn
  intro B hb C hc he
  have h := congrArg (insert v) he
  simpa only [insert_erase (mem_filter.mp hb).2, insert_erase (mem_filter.mp hc).2] using h

private lemma link_uniform {k : ℕ} (h : SetFamily.IsUniform F (k + 1)) (v : α) :
    SetFamily.IsUniform (link F v) k := by
  intro T ht
  obtain ⟨hv, hb⟩ := mem_link.mp ht
  have := h _ hb
  rw [card_insert_of_notMem hv] at this
  exact Nat.succ.inj this

private lemma star_card {D : Finset (Finset (Fin 11))} (hd : IsSteinerSystem 4 5 11 D)
    (i : Fin 11) : (link D i).card = 30 := by
  rw [card_link]
  have h := incidence hd {i} (by simp)
  norm_num [Nat.choose] at h
  omega

private lemma pack_link (L : Finset (Finset (Fin 11))) (A : Finset (Fin 11))
    (h : ∀ B ∈ L, B ⊆ A ∧ B.card = 4)
    (hp : ∀ B ∈ L, ∀ C ∈ L, ∀ T : Finset (Fin 11), T.card = 3 → T ⊆ B → T ⊆ C → B = C) :
    L.card * 4 ≤ A.card.choose 3 := by
  have hd : (L : Set (Finset (Fin 11))).PairwiseDisjoint (powersetCard 3) := by
    intro B hb C hc hn
    refine disjoint_left.mpr fun T ht ht' => hn ?_
    exact hp B hb C hc T (mem_powersetCard.mp ht).2 (mem_powersetCard.mp ht).1
      (mem_powersetCard.mp ht').1
  have hsub : L.biUnion (powersetCard 3) ⊆ A.powersetCard 3 := by
    intro U hu
    obtain ⟨B, hb, hU⟩ := mem_biUnion.mp hu
    exact powersetCard_mono (h B hb).1 hU
  have he := card_le_card hsub
  rw [card_biUnion hd, card_powersetCard] at he
  have heq : ∀ B ∈ L, (B.powersetCard 3).card = 4 := by
    intro B hb
    rw [card_powersetCard, (h B hb).2]
    decide
  rwa [sum_congr rfl heq, sum_const, smul_eq_mul] at he

private lemma classify {D L : Finset (Finset (Fin 11))} (hd : IsSteinerSystem 4 5 11 D)
    (A : Finset (Fin 11)) (h : ∀ B ∈ L, B ⊆ A ∧ B.card = 4)
    (hp : ∀ B ∈ L, ∀ C ∈ L, ∀ T : Finset (Fin 11), T.card = 3 → T ⊆ B → T ⊆ C → B = C)
    (he : ∀ B ∈ L, ∃ i ∉ A, B ∈ link D i) :
    L.card ≤ 30 ∧ (L.card = 30 → ∃ i, Aᶜ = {i} ∧ L = link D i) := by
  by_cases ha : A = univ
  · have hem : L = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun B hb => ?_
      obtain ⟨i, hi, _⟩ := he B hb
      exact hi (ha.symm ▸ mem_univ i)
    simp [hem]
  have hcard := card_le_univ A
  rw [Fintype.card_fin] at hcard
  have hne : A.card ≠ 11 := by simpa [← card_eq_iff_eq_univ] using ha
  have hle := (pack_link L A h hp).trans (Nat.choose_le_choose 3 (show A.card ≤ 10 by omega))
  norm_num [Nat.choose] at hle
  refine ⟨by omega, fun hl => ?_⟩
  have heq : A.card = 10 := by
    by_contra hno
    have hq := (pack_link L A h hp).trans (Nat.choose_le_choose 3 (show A.card ≤ 9 by omega))
    norm_num [Nat.choose, hl] at hq
  obtain ⟨i, hi⟩ := card_eq_one.mp (show Aᶜ.card = 1 by rw [card_compl, Fintype.card_fin, heq])
  refine ⟨i, hi, eq_of_subset_of_card_le ?_ (by rw [star_card hd, hl])⟩
  intro B hb
  obtain ⟨j, hj, hj'⟩ := he B hb
  have : j = i := mem_singleton.mp (hi ▸ mem_compl.mpr hj : j ∈ ({i} : Finset (Fin 11)))
  rwa [← this]

end

section

variable {α : Type*} {A : Fin 11 → Finset α}

open scoped Classical in
/-- Filtering one class restricts the corresponding coordinate of a transversal, by
`Fintype.piFinset_update_eq_filter_piFinset_mem`. -/
private lemma coord_update (i : Fin 11) (P : α → Prop) :
    Fintype.piFinset (Function.update A i ((A i).filter P)) =
      (Fintype.piFinset A).filter fun x => P (x i) := by
  rw [Fintype.piFinset_update_eq_filter_piFinset_mem _ _ (filter_subset P (A i))]
  ext x
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, Fintype.mem_piFinset.mp h.1 i, h.2⟩⟩

open scoped Classical in
private lemma coord_count (i : Fin 11) (P : α → Prop) :
    ((Fintype.piFinset A).filter fun x => P (x i)).card =
      ((A i).filter P).card * ∏ j ∈ univ.erase i, (A j).card := by
  rw [← coord_update, Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ i),
    Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

open scoped Classical in
private lemma coord_prob (hn : ∀ i, (A i).Nonempty) (i : Fin 11) (P : α → Prop) :
    chance A (fun x => P (x i)) = ((A i).filter P).card / ((A i).card : ℝ) := by
  have hp := card_pos.mpr (hn i)
  have hq := card_pos.mpr (Fintype.piFinset_nonempty.mpr hn)
  rw [chance_card, div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast (show ((Fintype.piFinset A).filter fun x => P (x i)).card * (A i).card =
      ((A i).filter P).card * (Fintype.piFinset A).card by
    rw [coord_count, Fintype.card_piFinset, mul_assoc, prod_erase_mul _ _ (mem_univ i)])

private lemma independent (hn : ∀ i, (A i).Nonempty) {i j : Fin 11}
    (hij : j ≠ i) (P Q : α → Prop) :
    chance A (fun x => P (x i)) * chance A (fun x => Q (x j)) =
      chance A (fun x => P (x i) ∧ Q (x j)) := by
  classical
  let B := Function.update A i ((A i).filter P)
  have he : Fintype.piFinset B = (Fintype.piFinset A).filter fun x => P (x i) :=
    coord_update i P
  have hj : B j = A j := Function.update_of_ne hij ..
  rw [coord_prob hn j, chance_card, chance_card, ← filter_filter, ← he, ← hj]
  have hq := card_pos.mpr (show (B j).Nonempty by rw [hj]; exact hn j)
  rw [coord_count, Fintype.card_piFinset B, ← prod_erase_mul _ (fun t => (B t).card) (mem_univ j)]
  have heq (a b c d : ℕ) (hb : 0 < b) :
      ((a * b : ℕ) : ℝ) / d * (c / (b : ℝ)) = ((c * a : ℕ) : ℝ) / d := by
    push_cast
    rw [div_mul_eq_mul_div, mul_assoc, mul_div_cancel₀ _ (by positivity : (b : ℝ) ≠ 0), mul_comm]
  exact heq _ _ _ _ hq

private lemma one_color (hn : ∀ i, (A i).Nonempty)
    (P : α → Prop) (good : (Fin 11 → α) → Prop)
    (hun : ∀ x ∈ Fintype.piFinset A, good x → ∃! i, P (x i))
    (he : chance A (fun x => ¬ good x) ≤ 1 / 10 ^ 20) :
    ∃ i, chance A (fun x => ¬ (good x ∧ P (x i))) ≤ 1 / 10 ^ 17 := by
  classical
  let f := fun i : Fin 11 => chance A (fun x => P (x i))
  have hsum : chance A good ≤ ∑ i, f i :=
    union_bound univ (fun i x => P (x i)) fun x hx hg =>
      let ⟨i, hi, _⟩ := hun x hx hg
      ⟨i, mem_univ _, hi⟩
  obtain ⟨i, _, hi⟩ := exists_max_image univ f univ_nonempty
  have hm := hsum.trans (sum_le_card_nsmul _ _ _ hi)
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at hm
  have hgi := chance_not hn good
  have hfi : 1 / 12 ≤ f i := by norm_num at hm; linarith
  have hsmall (j : Fin 11) (hj : j ∈ univ.erase i) : f j ≤ 12 / 10 ^ 20 := by
    have hmul : f i * f j ≤ chance A (fun x => ¬ good x) := by
      unfold f
      rw [independent hn (mem_erase.mp hj).1]
      exact chance_mono fun x hx hh hg => (mem_erase.mp hj).1 ((hun x hx hg).unique hh.2 hh.1)
    have hp : 0 ≤ f j := chance_nonneg _
    linarith [mul_le_mul_of_nonneg_right hfi hp]
  refine ⟨i, ?_⟩
  let Q := fun x : Fin 11 → α => ∃ j ∈ univ.erase i, P (x j)
  have hq : chance A Q ≤ 10 * (12 / 10 ^ 20) := by
    apply (union_bound (univ.erase i) (fun j x => P (x j)) (P := Q) (A := A) (fun _ _ h => h)).trans
    simpa using sum_le_card_nsmul _ _ _ hsmall
  have hsub : chance A (fun x => ¬ (good x ∧ P (x i))) ≤
      chance A (fun x => ¬ good x ∨ Q x) := by
    refine chance_mono fun x hx h => or_iff_not_imp_left.mpr fun hg => ?_
    obtain ⟨j, hj, _⟩ := hun x hx (not_not.mp hg)
    exact ⟨j, mem_erase.mpr ⟨by rintro rfl; exact h ⟨not_not.mp hg, hj⟩, mem_univ _⟩, hj⟩
  exact hsub.trans ((chance_or _ _).trans (by linarith))

end

section

variable {n : ℕ} {G : Finset (Finset (Fin n))} {D : Finset (Finset (Fin 11))}

/-- The two links are disjoint. In a five-uniform family their elements are four-sets. -/
private def Active (G : Finset (Finset (Fin n))) (u v : Fin n) := Disjoint (link G u) (link G v)

open scoped Classical in
private lemma active_pair {A : Fin 11 → Finset (Fin n)} {φ : Fin n → Fin 11} (h : Pool A φ)
    {x : Fin 11 → Fin n} (hx : x ∈ Fintype.piFinset A)
    (hd : IsSteinerSystem 4 5 11 D) (hg : ∀ B ∈ D, B.image x ∈ G)
    (hc : ∀ B ∈ D, ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Active G (x i) (x j))
    (v : Fin n) (L : Finset (Finset (Fin 11))) (hl : SetFamily.IsUniform L 4)
    (he : ∀ T ∈ L, T.image x ∈ link G v) (hv : ∀ T ∈ L, ∀ i ∈ T, Active G v (x i)) :
    L.card ≤ 30 ∧ (L.card = 30 → ∃ i, (univ.filter fun j => ¬ Active G v (x j)) = {i} ∧
      L = link D i) := by
  let S := univ.filter fun i => Active G v (x i)
  have hsub : ∀ T ∈ L, T ⊆ S ∧ T.card = 4 :=
    fun T ht => ⟨fun i hi => mem_filter.mpr ⟨mem_univ _, hv T ht i hi⟩, hl T ht⟩
  have hact (i j : Fin 11) (hij : i ≠ j) : Active G (x i) (x j) := by
    obtain ⟨T, hT, _, ht⟩ := exists_subsuperset_card_eq (subset_univ ({i, j} : Finset (Fin 11)))
      (show ({i, j} : Finset (Fin 11)).card ≤ 4 by simp [hij]) (by simp)
    obtain ⟨B, ⟨hb, htB⟩, _⟩ := hd.2 T ht
    exact hc B hb i (htB (hT (by simp))) j (htB (hT (by simp))) hij
  have hinj := (h.left hx).injective
  have pack : ∀ B ∈ L, ∀ C ∈ L, ∀ T : Finset (Fin 11), T.card = 3 → T ⊆ B → T ⊆ C → B = C := by
    intro B hb C hc T ht htb htc
    obtain ⟨i, hi, rfl⟩ := exists_eq_insert_iff.mpr ⟨htb, by rw [ht, hl B hb]⟩
    obtain ⟨j, hj, rfl⟩ := exists_eq_insert_iff.mpr ⟨htc, by rw [ht, hl C hc]⟩
    by_cases hij : i = j
    · rw [hij]
    have hmem (k : Fin 11) (hk : k ∉ T) (he' : insert k T ∈ L) :
        insert v (T.image x) ∈ link G (x k) := by
      have hlink := mem_link.mp (he _ he')
      rw [image_insert] at hlink
      refine mem_link.mpr ⟨?_, ?_⟩
      · simp only [mem_insert] at hlink ⊢
        exact fun e => e.elim (fun e' => hlink.1 (.inl e'.symm))
          (fun e' => by
            obtain ⟨t, ht, htk⟩ := mem_image.mp e'
            exact hk (hinj htk ▸ ht))
      · rw [insert_comm]
        exact hlink.2
    exact False.elim (disjoint_left.mp (hact i j hij) (hmem i hi hb) (hmem j hj hc))
  have comp : ∀ B ∈ L, ∃ i ∉ S, B ∈ link D i := by
    intro B hb
    obtain ⟨C, ⟨hc, hbc⟩, _⟩ := hd.2 B (hl B hb)
    obtain ⟨i, hi, rfl⟩ := exists_eq_insert_iff.mpr ⟨hbc, by rw [hl _ hb, hd.1 _ hc]⟩
    refine ⟨i, fun hs => ?_, mem_link.mpr ⟨hi, hc⟩⟩
    apply disjoint_left.mp (mem_filter.mp hs).2 (he B hb)
    refine mem_link.mpr ⟨?_, by rw [← image_insert]; exact hg _ hc⟩
    intro hi'
    obtain ⟨t, ht, hti⟩ := mem_image.mp hi'
    exact hi (hinj hti ▸ ht)
  have heq : (univ.filter fun j => ¬ Active G v (x j)) = Sᶜ := by ext; simp [S]
  rw [heq]
  exact classify hd S hsub pack comp

private lemma full_links {α : Type*} {A : Fin 11 → Finset α} (hn : ∀ i, (A i).Nonempty)
    (P : α → Prop) [DecidablePred P]
    (L : (Fin 11 → α) → Finset (Finset (Fin 11))) (ok : (Fin 11 → α) → Prop)
    (hok : chance A (fun x => ¬ ok x) ≤ 1 / 10 ^ 24)
    (hsize : ∀ x ∈ Fintype.piFinset A, (L x).card ≤ 330)
    (hgood : ∀ x ∈ Fintype.piFinset A, ok x → (L x).card ≤ 30 ∧
      ((L x).card = 30 → ∃ i, (univ.filter fun j => P (x j)) = {i} ∧ L x = link D i))
    (he : 30 - 1 / 10 ^ 24 ≤ 𝔼 x ∈ Fintype.piFinset A, ((L x).card : ℝ)) :
    ∃ i, chance A (fun x => L x ≠ link D i) ≤ 1 / 10 ^ 17 := by
  classical
  let full := fun x => ok x ∧ (L x).card = 30
  have hu (x) (hx : x ∈ Fintype.piFinset A) :
      ((L x).card : ℝ) + (if ¬ full x then (1 : ℝ) else 0) ≤
        30 + 331 * (if ¬ ok x then (1 : ℝ) else 0) := by
    by_cases hg : ok x
    · have h := (hgood x hx hg).1
      simp only [full, hg, true_and, not_true_eq_false, ite_false, mul_zero, add_zero]
      split <;> norm_cast
      omega
    · have h := hsize x hx
      simp only [full, hg, false_and, not_false_eq_true, ite_true]
      norm_cast
      omega
  have hf : chance A (fun x => ¬ full x) ≤ 1 / 10 ^ 20 := by
    have h := expect_le_expect hu
    rw [expect_add_distrib, expect_add_distrib, expect_const (Fintype.piFinset_nonempty.mpr hn),
      ← mul_expect] at h
    rw [chance_expect] at hok ⊢
    linarith
  have huniq (x) (hx : x ∈ Fintype.piFinset A) (h : full x) : ∃! i, P (x i) := by
    obtain ⟨i, hi, _⟩ := (hgood x hx h.1).2 h.2
    have hu j : P (x j) ↔ j = i := by
      simpa using (show j ∈ univ.filter (fun k => P (x k)) ↔ j ∈ ({i} : Finset (Fin 11)) by rw [hi])
    exact ⟨i, (hu i).mpr rfl, fun j hj => (hu j).mp hj⟩
  obtain ⟨i, hi⟩ := one_color hn P full huniq hf
  refine ⟨i, le_trans (chance_mono ?_) hi⟩
  rintro x hx hn ⟨hf, hp⟩
  obtain ⟨j, hj, hL⟩ := (hgood x hx hf.1).2 hf.2
  have he : i = j := mem_singleton.mp (hj ▸ mem_filter.mpr ⟨mem_univ i, hp⟩ :
    i ∈ ({j} : Finset (Fin 11)))
  exact hn (he.symm ▸ hL)

end

section

variable {α : Type*} [DecidableEq α] {A : Fin 11 → Finset α} {φ : α → Fin 11}
  {F : Finset (Finset α)} {k : ℕ}

private lemma sample_mem {B : Finset (Fin 11)} {x : Fin 11 → α} :
    B ∈ sample F k x ↔ B.card = k ∧ B.image x ∈ F := by simp [sample]

private lemma sample_symm (F H : Finset (Finset α)) (k : ℕ) (x : Fin 11 → α) :
    sample (symmDiff F H) k x = symmDiff (sample F k x) (sample H k x) := by
  ext B
  simp only [mem_symmDiff, sample_mem]
  tauto

private lemma uniform_symm {H : Finset (Finset α)} (hf : SetFamily.IsUniform F k)
    (hh : SetFamily.IsUniform H k) : SetFamily.IsUniform (symmDiff F H) k := by
  intro B hb
  exact (mem_symmDiff.mp hb).elim (fun h => hf _ h.1) (fun h => hh _ h.1)

private lemma sample_uniform (F : Finset (Finset α)) (k : ℕ) (x : Fin 11 → α) :
    SetFamily.IsUniform (sample F k x) k := fun _ hb => (sample_mem.mp hb).1

private lemma sample_size (F : Finset (Finset α)) (k : ℕ) (x : Fin 11 → α) :
    (sample F k x).card ≤ Nat.choose 11 k := by
  exact (card_filter_le _ _).trans (by rw [card_powersetCard, card_univ, Fintype.card_fin])

private lemma sample_lower (h : Pool A φ) (hu : SetFamily.IsUniform F k)
    (hs : ∀ T ∈ F, ∀ v ∈ T, v ∈ A (φ v)) (hi : ∀ T ∈ F, Set.InjOn φ ↑T)
    {b : ℝ} (hb : ∀ i, ((A i).card : ℝ) ≤ b) :
    (F.card : ℝ) ≤ (𝔼 x ∈ Fintype.piFinset A, ((sample F k x).card : ℝ)) * b ^ k := by
  rw [← sample_weight hu h hs hi, expect_mul]
  refine expect_le_expect fun x hx => ?_
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun T ht => ?_
  rw [← (sample_mem.mp ht).1, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => by positivity) fun i _ => hb i

private lemma sample_upper (h : Pool A φ) (hu : SetFamily.IsUniform F k)
    {a : ℝ} (ha : 0 ≤ a) (hl : ∀ i, a ≤ ((A i).card : ℝ)) :
    (𝔼 x ∈ Fintype.piFinset A, ((sample F k x).card : ℝ)) * a ^ k ≤ F.card := by
  let H : Finset (Finset α) := F.filter fun T : Finset α =>
    (∀ v ∈ T, v ∈ A (φ v)) ∧ Set.InjOn φ ↑T
  have hs (x) (hx : x ∈ Fintype.piFinset A) : sample F k x = sample H k x := by
    ext B
    rw [sample_mem, sample_mem]
    refine and_congr_right fun _ => ⟨fun hb => mem_filter.mpr ⟨hb, ?_, ?_⟩,
      fun hb => (mem_filter.mp hb).1⟩
    · intro v hv
      obtain ⟨i, _, rfl⟩ := mem_image.mp hv
      rw [h.left hx i]
      exact Fintype.mem_piFinset.mp hx i
    · intro u hu v hv huv
      obtain ⟨i, _, rfl⟩ := mem_image.mp hu
      obtain ⟨j, _, rfl⟩ := mem_image.mp hv
      rw [h.left hx i, h.left hx j] at huv
      exact congrArg x huv
  have hH : SetFamily.IsUniform H k := fun T ht => hu _ (mem_filter.mp ht).1
  apply le_trans _ (Nat.cast_le.mpr (show H.card ≤ F.card from card_filter_le ..))
  rw [← sample_weight hH h (fun T ht => (mem_filter.mp ht).2.1)
    (fun T ht => (mem_filter.mp ht).2.2), expect_mul]
  refine expect_le_expect fun x hx => ?_
  rw [hs x hx, ← nsmul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun T ht => ?_
  rw [← (sample_mem.mp ht).1, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => ha) fun i _ => hl i

private lemma sample_error (h : Pool A φ) {H : Finset (Finset α)}
    (hu : SetFamily.IsUniform F k) (hh : SetFamily.IsUniform H k)
    {a : ℝ} (ha : 0 ≤ a) (hl : ∀ i, a ≤ ((A i).card : ℝ)) :
    chance A (fun x => sample F k x ≠ sample H k x) * a ^ k ≤ (symmDiff F H).card := by
  classical
  apply le_trans _ (sample_upper h (uniform_symm hu hh) ha hl)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine expect_le_expect fun x hx => ?_
  rw [sample_symm]
  split
  · next hne => exact_mod_cast card_pos.mpr (symmDiff_nonempty.mpr hne)
  · positivity

private lemma sample_wrong (h : Pool A φ) {H : Finset (Finset α)}
    (hu : SetFamily.IsUniform F k) (hh : SetFamily.IsUniform H k)
    (hs : ∀ T ∈ symmDiff F H, ∀ v ∈ T, v ∈ A (φ v))
    (hi : ∀ T ∈ symmDiff F H, Set.InjOn φ ↑T)
    {b : ℝ} (hb : ∀ i, ((A i).card : ℝ) ≤ b) (hp : 0 ≤ b) :
    ((symmDiff F H).card : ℝ) ≤ chance A (fun x => sample F k x ≠ sample H k x) *
      (Nat.choose 11 k : ℝ) * b ^ k := by
  classical
  apply le_trans (sample_lower h (uniform_symm hu hh) hs hi hb)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [chance, expect_mul]
  refine expect_le_expect fun x hx => ?_
  split
  · rw [one_mul]
    exact_mod_cast sample_size (symmDiff F H) k x
  · next he =>
      rw [sample_symm, not_not.mp he]
      simp

end

section

variable {n : ℕ} {G : Finset (Finset (Fin n))}

/-- Edges through both specified vertices. -/
private def through (G : Finset (Finset (Fin n))) (u v : Fin n) := G.filter fun B => u ∈ B ∧ v ∈ B

private lemma touch_bound {k : ℕ} (hu : SetFamily.IsUniform G (k + 1)) (T : Finset (Fin n)) :
    (G.filter fun B => ¬ Disjoint B T).card ≤ T.card * n ^ k := by
  have hsub : G.filter (fun B => ¬ Disjoint B T) ⊆ T.biUnion fun v => G.filter (v ∈ ·) := by
    intro B hb
    obtain ⟨hb, ht⟩ := mem_filter.mp hb
    rw [disjoint_left] at ht
    push Not at ht
    obtain ⟨v, hv, hv'⟩ := ht
    exact mem_biUnion.mpr ⟨v, hv', mem_filter.mpr ⟨hb, hv⟩⟩
  apply (card_le_card hsub).trans
  apply card_biUnion_le_card_mul
  intro v hv
  rw [← card_link]
  have hl : link G v ⊆ univ.powersetCard k := fun B hb =>
    mem_powersetCard.mpr ⟨subset_univ _, link_uniform hu v B hb⟩
  apply (card_le_card hl).trans
  rw [card_powersetCard, card_univ, Fintype.card_fin]
  exact Nat.choose_le_pow n k

private lemma shared_link (hu : SetFamily.IsUniform G 5) (hf : ¬ ContainsGeneralizedTriangle 5 G)
    {u v : Fin n} (hne : u ≠ v) {B : Finset (Fin n)} (hb : B ∈ G) (hub : u ∈ B) (hvb : v ∈ B)
    {T : Finset (Fin n)} (htu : T ∈ link G u) (htv : T ∈ link G v) : ¬ Disjoint B T := by
  have ht := link_uniform hu _ _ htu
  obtain ⟨hu, hu'⟩ := mem_link.mp htu
  obtain ⟨hv, hv'⟩ := mem_link.mp htv
  have he : insert u T ∩ insert v T = T := by
    rw [insert_inter_of_notMem (by simp [hne, hu]), inter_insert_of_notMem hv, inter_self]
  intro hd
  refine hf ⟨_, hu', _, hv', B, hb, by rw [he, ht], ?_, by rwa [he]⟩
  intro j hj
  simp only [mem_symmDiff, mem_insert] at hj
  rcases hj with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact h.elim (fun he => he.symm ▸ hub) (fun hj => (h' (.inr hj)).elim)
  · exact h.elim (fun he => he.symm ▸ hvb) (fun hj => (h' (.inr hj)).elim)

private lemma inactive_bound (hu : SetFamily.IsUniform G 5) (hf : ¬ ContainsGeneralizedTriangle 5 G)
    {u v : Fin n} (hne : u ≠ v) (ha : ¬ Active G u v) : (through G u v).card ≤ 4 * n ^ 2 := by
  classical
  rw [Active, disjoint_left] at ha
  push Not at ha
  obtain ⟨T, htu, htv⟩ := ha
  have hf4 := link_uniform hu u
  have hp := touch_bound (link_uniform hf4 v) T
  rw [link_uniform hu u _ htu] at hp
  apply le_trans _ hp
  apply card_le_card_of_injOn (fun B => (B.erase u).erase v)
  · intro B hb
    obtain ⟨hb, huB, hvB⟩ := mem_filter.mp hb
    have hv' := mem_erase.mpr ⟨hne.symm, hvB⟩
    refine mem_filter.mpr ⟨mem_link.mpr ⟨notMem_erase _ _, ?_⟩, ?_⟩
    · rw [insert_erase hv']
      exact mem_link.mpr ⟨notMem_erase _ _, by rwa [insert_erase huB]⟩
    · intro hd
      apply shared_link hu hf hne hb huB hvB htu htv
      refine disjoint_left.mpr fun j hj ht => disjoint_left.mp hd ?_ ht
      exact mem_erase.mpr ⟨fun e => (mem_link.mp htv).1 (e ▸ ht),
        mem_erase.mpr ⟨fun e => (mem_link.mp htu).1 (e ▸ ht), hj⟩⟩
  · intro B hb C hc he
    obtain ⟨_, huB, hvB⟩ := mem_filter.mp hb
    obtain ⟨_, huC, hvC⟩ := mem_filter.mp hc
    have he' := congrArg (fun U => insert u (insert v U)) he
    simpa only [insert_erase (mem_erase.mpr ⟨hne.symm, hvB⟩),
      insert_erase (mem_erase.mpr ⟨hne.symm, hvC⟩), insert_erase huB, insert_erase huC] using he'

open scoped Classical in
/-- Retain an edge precisely when every distinct pair in it has disjoint links in the
original family. -/
private noncomputable def core (G : Finset (Finset (Fin n))) := G.filter fun B =>
  ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Active G i j

private lemma core_loss (hu : SetFamily.IsUniform G 5) (hf : ¬ ContainsGeneralizedTriangle 5 G) :
    (G \ core G).card ≤ 4 * n ^ 4 := by
  classical
  let P := (univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2 ∧ ¬ Active G p.1 p.2
  have hs : G \ core G ⊆ P.biUnion fun p => through G p.1 p.2 := by
    intro B hb
    obtain ⟨hB, h⟩ := mem_sdiff.mp hb
    simp only [core, mem_filter, hB, true_and] at h
    push Not at h
    obtain ⟨u, hu, v, hv, hne, hn⟩ := h
    exact mem_biUnion.mpr ⟨(u, v), mem_filter.mpr ⟨mem_univ _, hne, hn⟩,
      mem_filter.mpr ⟨hB, hu, hv⟩⟩
  apply (card_le_card hs).trans
  apply (card_biUnion_le_card_mul _ _ (4 * n ^ 2) fun p hp =>
    inactive_bound hu hf (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2).trans
  have hP : P.card ≤ n * n := (card_filter_le _ _).trans (by simp)
  exact (Nat.mul_le_mul_right _ hP).trans (by ring_nf; exact le_rfl)

/-- In a five-uniform family avoiding the generalized triangle, removing at most `4 * n ^ 4`
edges leaves a clean subfamily. -/
lemma clean_subfamily (hu : SetFamily.IsUniform G 5) (hf : ¬ ContainsGeneralizedTriangle 5 G) :
    ∃ H ⊆ G, Clean H ∧ (G \ H).card ≤ 4 * n ^ 4 := by
  classical
  refine ⟨core G, filter_subset _ _, ?_, core_loss hu hf⟩
  apply clean_of_insert (fun B hb => hu _ (mem_filter.mp hb).1)
  intro T ht i hi j hj hij ha hb C hc hci hcj
  have hact := (mem_filter.mp hc).2 i hci j hcj hij
  exact disjoint_left.mp hact (mem_link.mpr ⟨hi, (mem_filter.mp ha).1⟩)
    (mem_link.mpr ⟨hj, (mem_filter.mp hb).1⟩)

end

section

variable {n : ℕ} {G : Finset (Finset (Fin n))} {D : Finset (Finset (Fin 11))}
  {φ : Fin n → Fin 11} {A : Fin 11 → Finset (Fin n)}

private lemma blow_uniform {k : ℕ} (D : Finset (Finset (Fin 11))) (φ : Fin n → Fin 11) :
    SetFamily.IsUniform (blowUp D k φ) k := fun _ hb =>
  (mem_powersetCard.mp (mem_filter.mp hb).1).2

private lemma mem_blow {k : ℕ} {T : Finset (Fin n)} :
    T ∈ blowUp D k φ ↔ T.card = k ∧ Set.InjOn φ ↑T ∧ T.image φ ∈ D := by
  simp only [blowUp, mem_filter, mem_powersetCard, subset_univ, true_and]
  apply and_congr_right
  intro he
  rw [← he, card_image_iff]

private lemma sample_blow {k : ℕ} (hd : SetFamily.IsUniform D k)
    (h : Pool A φ) {x : Fin 11 → Fin n} (hx : x ∈ Fintype.piFinset A) :
    sample (blowUp D k φ) k x = D := by
  have hl := h.left hx
  ext T
  rw [sample_mem, mem_blow, image_image, hl.comp_eq_id, image_id,
    card_image_of_injective _ hl.injective]
  refine ⟨fun ht => ht.2.2.2, fun ht => ⟨hd T ht, hd T ht, ?_, ht⟩⟩
  intro i hi j hj he
  obtain ⟨a, _, rfl⟩ := mem_image.mp hi
  obtain ⟨b, _, rfl⟩ := mem_image.mp hj
  rw [hl a, hl b] at he
  exact congrArg x he

private lemma link_blow (D : Finset (Finset (Fin 11))) (φ : Fin n → Fin 11) (v : Fin n) :
    link (blowUp D 5 φ) v = blowUp (link D (φ v)) 4 φ := by
  ext T
  simp only [mem_link, blowUp, mem_filter, mem_powersetCard, subset_univ, true_and, image_insert]
  constructor
  · rintro ⟨hv, h5, him, hb⟩
    rw [card_insert_of_notMem hv] at h5
    have hnot : φ v ∉ T.image φ := by
      intro hm
      rw [insert_eq_of_mem hm] at him
      have := card_image_le (s := T) (f := φ)
      omega
    rw [card_insert_of_notMem hnot] at him
    exact ⟨by omega, by omega, hnot, hb⟩
  · rintro ⟨ht, him, hnot, hb⟩
    have hv : v ∉ T := fun hv => hnot (mem_image_of_mem _ hv)
    exact ⟨hv, by rw [card_insert_of_notMem hv, ht], by rw [card_insert_of_notMem hnot, him], hb⟩

private lemma symm_triangle {β : Type*} [DecidableEq β] (X Y Z : Finset β) :
    (symmDiff X Z).card ≤ (symmDiff X Y).card + (symmDiff Y Z).card :=
  (card_le_card (show symmDiff X Z ⊆ symmDiff X Y ∪ symmDiff Y Z from
    symmDiff_triangle X Y Z)).trans (card_union_le _ _)

private lemma sum_edits (hu : SetFamily.IsUniform G 5) (D : Finset (Finset (Fin 11)))
    (φ : Fin n → Fin 11) :
    ∑ v, (symmDiff (link G v) (blowUp (link D (φ v)) 4 φ)).card =
      5 * (symmDiff G (blowUp D 5 φ)).card := by
  let H := symmDiff G (blowUp D 5 φ)
  have hH : SetFamily.IsUniform H 5 := uniform_symm hu (blow_uniform D φ)
  have he (v : Fin n) : symmDiff (link G v) (blowUp (link D (φ v)) 4 φ) = link H v := by
    rw [← link_blow]
    ext T
    simp only [H, mem_symmDiff, mem_link]
    tauto
  simp_rw [he, card_link, card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _B ∈ H, 5 := by
      refine sum_congr rfl fun B hb => ?_
      simp [hH B hb]
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma same_color_free (hu : SetFamily.IsUniform G 5)
    (hf : ¬ ContainsGeneralizedTriangle 5 G)
    {u v : Fin n} (hne : u ≠ v) {B : Finset (Fin n)} (hb : B ∈ G) (hub : u ∈ B) (hvb : v ∈ B)
    (L : Finset (Finset (Fin n))) (hl : SetFamily.IsUniform L 4) :
    L.card ≤ (symmDiff (link G u) L).card + (symmDiff (link G v) L).card + 5 * n ^ 3 := by
  have hsub : L ⊆ symmDiff (link G u) L ∪ symmDiff (link G v) L ∪
      L.filter (fun T => ¬ Disjoint T B) := by
    intro T ht
    by_cases hu' : T ∈ link G u
    · by_cases hv' : T ∈ link G v
      · exact mem_union_right _ (mem_filter.mpr ⟨ht, fun hdis =>
          shared_link hu hf hne hb hub hvb hu' hv' hdis.symm⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_symmDiff.mpr (.inr ⟨ht, hv'⟩)))
    · exact mem_union_left _ (mem_union_left _ (mem_symmDiff.mpr (.inr ⟨ht, hu'⟩)))
  have htouch := touch_bound hl B
  rw [hu B hb] at htouch
  exact (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) htouch))

end

section

variable {n : ℕ} {G : Finset (Finset (Fin n))} {D : Finset (Finset (Fin 11))}
  {φ : Fin n → Fin 11}

private def fiber (φ : Fin n → Fin 11) (U : Finset (Fin n)) (i : Fin 11) :=
  U.filter fun u => φ u = i

private def edits (G : Finset (Finset (Fin n))) (D : Finset (Finset (Fin 11)))
    (φ : Fin n → Fin 11) (v : Fin n) (i : Fin 11) :=
  (symmDiff (link G v) (blowUp (link D i) 4 φ)).card

private def restrictTo (G : Finset (Finset (Fin n))) (U : Finset (Fin n)) := G.filter (· ⊆ U)

private lemma restrict_sample {U : Finset (Fin n)} {x : Fin 11 → Fin n}
    (hx : x ∈ Fintype.piFinset (fiber φ U)) (F : Finset (Finset (Fin n))) (k : ℕ) :
    sample (restrictTo F U) k x = sample F k x := by
  ext T
  have hsub : T.image x ⊆ U := image_subset_iff.mpr fun i _ =>
    (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1
  simp only [sample_mem, restrictTo, mem_filter, hsub, and_true]

private lemma restrict_loss {k : ℕ} (hu : SetFamily.IsUniform G (k + 1)) (U : Finset (Fin n)) :
    (G \ restrictTo G U).card ≤ Uᶜ.card * n ^ k := by
  apply le_trans _ (touch_bound hu Uᶜ)
  apply card_le_card
  intro B hb
  obtain ⟨hb, hn⟩ := mem_sdiff.mp hb
  refine mem_filter.mpr ⟨hb, fun hdis => hn (mem_filter.mpr ⟨hb, ?_⟩)⟩
  intro v hv
  exact not_not.mp (fun h => disjoint_left.mp hdis hv (mem_compl.mpr h))

private lemma star_lower (hd : IsSteinerSystem 4 5 11 D) (φ : Fin n → Fin 11) (i : Fin 11)
    {a : ℝ} (ha : 0 ≤ a) (hs : ∀ j, a ≤ (sizes φ j : ℝ)) :
    30 * a ^ 4 ≤ ((blowUp (link D i) 4 φ).card : ℝ) := by
  have h := link_uniform hd.1 i
  rw [card_blowUp h, count, Nat.cast_sum,
    show (30 : ℝ) = (link D i).card by rw [star_card hd]; norm_num, ← nsmul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun B hb => ?_
  rw [Nat.cast_prod, ← h B hb, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => ha) fun j _ => hs j

private lemma no_repetition (hu : SetFamily.IsUniform G 5) (hf : ¬ ContainsGeneralizedTriangle 5 G)
    (hd : IsSteinerSystem 4 5 11 D) {U : Finset (Fin n)} {r : ℝ}
    (hr : (n : ℝ) = 11 * r) (hn : 10 ^ 40 ≤ r)
    (hs : ∀ i, r / 2 ≤ (sizes φ i : ℝ))
    (hl : ∀ v ∈ U, (edits G D φ v (φ v) : ℝ) ≤ r ^ 4 / 10 ^ 10)
    (B : Finset (Fin n)) (hb : B ∈ G) : Set.InjOn φ ↑(B ∩ U) := by
  intro u hbu v hbv he
  obtain ⟨hub, huu⟩ := mem_inter.mp hbu
  obtain ⟨hvb, hvu⟩ := mem_inter.mp hbv
  by_contra hne
  have hl' := star_lower hd φ (φ v) (by linarith : 0 ≤ r / 2) hs
  have ht := same_color_free hu hf hne hb hub hvb _ (blow_uniform (link D (φ v)) φ)
  have ht' := Nat.cast_le (α := ℝ) |>.mpr ht
  push_cast at ht'
  have hu' := hl u huu
  have hv' := hl v hvu
  rw [he] at hu'
  unfold edits at hu' hv'
  rw [hr] at ht'
  have hpos : 0 < r := by linarith
  have hp : 0 < r ^ 3 := by positivity
  linarith [mul_le_mul_of_nonneg_right hn hp.le]

open scoped Classical in
private noncomputable def eligible (G : Finset (Finset (Fin n))) (v : Fin n)
    (U : Finset (Fin n)) := (restrictTo (link G v) U).filter fun T => ∀ i ∈ T, Active G v i

private lemma eligible_loss (hu : SetFamily.IsUniform G 5) (hf : ¬ ContainsGeneralizedTriangle 5 G)
    (U : Finset (Fin n)) (v : Fin n) :
    (link G v \ eligible G v U).card ≤ Uᶜ.card * n ^ 3 + 4 * n ^ 3 := by
  classical
  let F := link G v
  let S := univ.filter fun j : Fin n => v ≠ j ∧ ¬ Active G v j
  have hl : F \ eligible G v U ⊆ (F \ restrictTo F U) ∪
      S.biUnion (fun j => (through G v j).image (fun B => B.erase v)) := by
    intro T ht
    obtain ⟨ht, hn⟩ := mem_sdiff.mp ht
    by_cases hs : T ∈ restrictTo F U
    · have h' : ¬ ∀ i ∈ T, Active G v i := fun h => hn (mem_filter.mpr ⟨hs, h⟩)
      push Not at h'
      obtain ⟨i, hi, ha⟩ := h'
      obtain ⟨hv, hb⟩ := mem_link.mp ht
      refine mem_union_right _ (mem_biUnion.mpr ⟨i, mem_filter.mpr
        ⟨mem_univ _, fun e => hv (e.symm ▸ hi), ha⟩, ?_⟩)
      exact mem_image.mpr ⟨insert v T, mem_filter.mpr
        ⟨hb, mem_insert_self .., mem_insert_of_mem hi⟩, erase_insert hv⟩
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ht, hs⟩)
  apply (card_le_card hl).trans
  apply (card_union_le _ _).trans
  refine Nat.add_le_add (restrict_loss (link_uniform hu v) U) ?_
  apply (card_biUnion_le_card_mul _ _ (4 * n ^ 2) fun j hj => card_image_le.trans
    (inactive_bound hu hf (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2)).trans
  have hS : S.card ≤ n := (card_filter_le _ _).trans (by simp)
  exact (Nat.mul_le_mul_right _ hS).trans (by ring_nf; exact le_rfl)

end

section

variable {n : ℕ} {G : Finset (Finset (Fin n))} {D : Finset (Finset (Fin 11))}
  {φ : Fin n → Fin 11} {U : Finset (Fin n)} {r : ℝ}

set_option maxHeartbeats 1500000 in
-- Combine the probability, edge-count and symmetric-difference estimates for a link.
private lemma infer (hu : SetFamily.IsUniform G 5) (hf : ¬ ContainsGeneralizedTriangle 5 G)
    (hd : IsSteinerSystem 4 5 11 D) (hr : (n : ℝ) = 11 * r) (hn : 10 ^ 40 ≤ r)
    (hsize : ∀ i, r - r / 10 ^ 28 ≤ ((fiber φ U i).card : ℝ) ∧
      ((fiber φ U i).card : ℝ) ≤ r + r / 10 ^ 28)
    (hs : (Uᶜ.card : ℝ) ≤ r / 10 ^ 29)
    (herr : ((symmDiff G (blowUp D 5 φ)).card : ℝ) ≤ r ^ 5 / 10 ^ 60)
    (hrain : ∀ B ∈ G, Set.InjOn φ ↑(B ∩ U)) (v : Fin n)
    (hv : (30 - 1 / 10 ^ 30) * r ^ 4 ≤ (link G v).card) :
    ∃ i, (edits G D φ v i : ℝ) ≤ r ^ 4 / 10 ^ 14 := by
  classical
  let A := fiber φ U
  let F := eligible G v U
  let L := sample F 4
  let ok := fun x => sample (core G) 5 x = sample (blowUp D 5 φ) 5 x
  have hr0 : 0 < r := by linarith
  have hr3 : 0 < r ^ 3 := by positivity
  have hr4 : 0 < r ^ 4 := by positivity
  have hpool : Pool A φ := by
    refine ⟨fun i => card_pos.mp ?_, fun i w hw => (mem_filter.mp hw).2⟩
    exact Nat.cast_pos.mp (show (0 : ℝ) < (A i).card by unfold A; linarith [(hsize i).1])
  have ha (i) : r / 2 ≤ ((A i).card : ℝ) := by unfold A; linarith [(hsize i).1]
  have hb (i) : ((A i).card : ℝ) ≤ r + r / 10 ^ 28 := (hsize i).2
  have hcore : SetFamily.IsUniform (core G) 5 := fun B hb => hu _ (mem_filter.mp hb).1
  have hok : chance A (fun x => ¬ ok x) ≤ 1 / 10 ^ 24 := by
    have hl := sample_error hpool hcore (blow_uniform D φ) (by positivity : 0 ≤ r / 2) ha
    have hsub : core G ⊆ G := filter_subset _ _
    have hdiff := symm_triangle (core G) G (blowUp D 5 φ)
    rw [symmDiff_of_le hsub] at hdiff
    have ht := hdiff.trans (Nat.add_le_add_right (core_loss hu hf) _)
    have ht' := Nat.cast_le (α := ℝ) |>.mpr ht
    push_cast at ht'
    rw [hr] at ht'
    apply le_of_mul_le_mul_right _ (show 0 < (r / 2) ^ 5 by positivity)
    exact hl.trans (by linarith only [ht', herr, mul_le_mul_of_nonneg_right hn hr4.le])
  have hF (T) (ht : T ∈ F) : T ∈ link G v ∧ T ⊆ U ∧ ∀ u ∈ T, Active G v u := by
    obtain ⟨h, h'⟩ := mem_filter.mp ht
    exact ⟨(mem_filter.mp h).1, (mem_filter.mp h).2, h'⟩
  have hFu : SetFamily.IsUniform F 4 := fun T ht => link_uniform hu v _ (hF T ht).1
  have hFi (T) (ht : T ∈ F) : Set.InjOn φ ↑T := by
    have ht' := (hF T ht).1
    exact (hrain _ (mem_link.mp ht').2).mono (show T ⊆ insert v T ∩ U from
      subset_inter (subset_insert _ _) (hF T ht).2.1)
  have hFs (T) (ht : T ∈ F) (w) (hw : w ∈ T) : w ∈ A (φ w) :=
    mem_filter.mpr ⟨(hF T ht).2.1 hw, rfl⟩
  have hq (x) (hx : x ∈ Fintype.piFinset A) (hx' : ok x) :
      (L x).card ≤ 30 ∧ ((L x).card = 30 →
        ∃ i, (univ.filter fun j => ¬ Active G v (x j)) = {i} ∧ L x = link D i) := by
    have hgood := hx'.trans (sample_blow hd.1 hpool hx)
    have hc (B) (hb : B ∈ D) : B.image x ∈ core G :=
      (sample_mem.mp (hgood.symm ▸ hb : B ∈ sample (core G) 5 x)).2
    refine active_pair hpool hx hd (fun B hb => (mem_filter.mp (hc B hb)).1) ?_ v
      (L x) (sample_uniform F 4 x) (fun T ht => (hF _ (sample_mem.mp ht).2).1) ?_
    · intro B hb i hi j hj hij
      exact (mem_filter.mp (hc B hb)).2 _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj)
        (fun e => hij ((hpool.left hx).injective e))
    · intro T ht i hi
      exact (hF _ (sample_mem.mp ht).2).2.2 _ (mem_image_of_mem _ hi)
  have hloss := eligible_loss hu hf U v
  have hl' : ((link G v \ F).card : ℝ) ≤ r ^ 4 / 10 ^ 25 := by
    have h := Nat.cast_le (α := ℝ) |>.mpr hloss
    push_cast at h
    rw [hr] at h
    apply h.trans
    linarith only [mul_le_mul_of_nonneg_right hs hr3.le, mul_le_mul_of_nonneg_right hn hr3.le, hr4]
  have he : 30 - 1 / 10 ^ 24 ≤ 𝔼 x ∈ Fintype.piFinset A, ((L x).card : ℝ) := by
    have hcard : ((link G v).card : ℝ) ≤ ((link G v \ F).card : ℝ) + F.card := by
      exact_mod_cast (card_le_card_sdiff_add_card (s := link G v) (t := F))
    apply le_of_mul_le_mul_right _ (show 0 < (r + r / 10 ^ 28) ^ 4 by positivity)
    apply le_trans _ (sample_lower hpool hFu hFs hFi hb)
    linarith only [hcard, hv, hl', hr4]
  obtain ⟨i, hi⟩ := full_links (D := D) hpool.nonempty (fun w => ¬ Active G v w)
    L ok hok (fun x _ => (sample_size F 4 x).trans (by decide)) hq he
  let W := blowUp (link D i) 4 φ
  let H := restrictTo W U
  have hw : SetFamily.IsUniform W 4 := blow_uniform _ _
  have hhu : SetFamily.IsUniform H 4 := fun T ht => hw _ (mem_filter.mp ht).1
  have hm : chance A (fun x => sample F 4 x ≠ sample H 4 x) ≤ 1 / 10 ^ 17 := by
    apply le_trans (chance_mono ?_) hi
    intro x hx hne
    rw [show H = restrictTo W U from rfl, restrict_sample hx,
      sample_blow (link_uniform hd.1 i) hpool hx] at hne
    exact hne
  have hedit : ((symmDiff F H).card : ℝ) ≤ r ^ 4 / 10 ^ 14 - 2 * (r ^ 4 / 10 ^ 25) := by
    have hss (T) (ht : T ∈ symmDiff F H) (w) (hw : w ∈ T) : w ∈ A (φ w) := by
      rcases mem_symmDiff.mp ht with h | h
      · exact hFs T h.1 w hw
      · exact mem_filter.mpr ⟨(mem_filter.mp h.1).2 hw, rfl⟩
    have hii (T) (ht : T ∈ symmDiff F H) : Set.InjOn φ ↑T := by
      rcases mem_symmDiff.mp ht with h | h
      · exact hFi T h.1
      · exact (mem_blow.mp (mem_filter.mp h.1).1).2.1
    apply (sample_wrong hpool hFu hhu hss hii hb (by positivity)).trans
    rw [show Nat.choose 11 4 = 330 by decide, Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (r + r / 10 ^ 28) ^ 4), hr4]
  have hlw : ((W \ H).card : ℝ) ≤ r ^ 4 / 10 ^ 25 := by
    have h := Nat.cast_le (α := ℝ) |>.mpr (restrict_loss hw U)
    push_cast at h
    rw [hr] at h
    apply h.trans
    linarith only [mul_le_mul_of_nonneg_right hs hr3.le, hr4]
  have hsub : F ⊆ link G v := fun T ht => (hF T ht).1
  have hsub' : H ⊆ W := filter_subset _ _
  have hh := (symm_triangle (link G v) F W).trans
    (Nat.add_le_add_left (symm_triangle F H W) _)
  rw [symmDiff_comm (link G v) F, symmDiff_of_le hsub, symmDiff_of_le hsub'] at hh
  have ht := Nat.cast_le (α := ℝ) |>.mpr hh
  push_cast at ht
  exact ⟨i, ht.trans (by linarith only [hl', hedit, hlw])⟩

end

section

variable {n : ℕ} {G : Finset (Finset (Fin n))} {D : Finset (Finset (Fin 11))}
  {φ : Fin n → Fin 11} {U : Finset (Fin n)} {r : ℝ}

private lemma fiber_bounds {ψ : Fin n → Fin 11} {V : Finset (Fin n)}
    (h : ∀ v ∈ U, φ v = ψ v) (i : Fin 11) :
    sizes φ i ≤ (fiber ψ V i).card + Uᶜ.card + Vᶜ.card ∧
      (fiber ψ V i).card ≤ sizes φ i + Uᶜ.card := by
  have sub : univ.filter (fun v => φ v = i) ⊆ fiber ψ V i ∪ Uᶜ ∪ Vᶜ := by
    intro v hv
    by_cases hv' : v ∈ V
    · apply mem_union_left
      by_cases hu : v ∈ U
      · exact mem_union_left _ (mem_filter.mpr ⟨hv', (h v hu).symm.trans (mem_filter.mp hv).2⟩)
      · exact mem_union_right _ (mem_compl.mpr hu)
    · exact mem_union_right _ (mem_compl.mpr hv')
  have sub' : fiber ψ V i ⊆ univ.filter (fun v => φ v = i) ∪ Uᶜ := by
    intro v hv
    by_cases hu : v ∈ U
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (h v hu).trans (mem_filter.mp hv).2⟩)
    · exact mem_union_right _ (mem_compl.mpr hu)
  exact ⟨(card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _)), (card_le_card sub').trans (card_union_le _ _)⟩

private lemma changed_star {ψ : Fin n → Fin 11} (h : ∀ v ∈ U, φ v = ψ v)
    (D : Finset (Finset (Fin 11))) (i : Fin 11) :
    (symmDiff (blowUp (link D i) 4 φ) (blowUp (link D i) 4 ψ)).card ≤ Uᶜ.card * n ^ 3 := by
  let L := symmDiff (blowUp (link D i) 4 φ) (blowUp (link D i) 4 ψ)
  have hu : SetFamily.IsUniform L 4 := uniform_symm (blow_uniform _ _) (blow_uniform _ _)
  apply le_trans _ (touch_bound hu Uᶜ)
  apply card_le_card
  intro T ht
  refine mem_filter.mpr ⟨ht, fun hdis => ?_⟩
  have he : T.image φ = T.image ψ := image_congr fun v hv => h v
    (not_not.mp fun hn => disjoint_left.mp hdis hv (mem_compl.mpr hn))
  simp only [mem_symmDiff, blowUp, mem_filter, he] at ht
  tauto

set_option maxHeartbeats 1400000 in
-- The two changes of partition require several large real inequalities.
private lemma recolor (hu : SetFamily.IsUniform G 5) (hf : ¬ ContainsGeneralizedTriangle 5 G)
    (hd : IsSteinerSystem 4 5 11 D) (hr : (n : ℝ) = 11 * r) (hn : 10 ^ 40 ≤ r)
    (hsize : ∀ i, |(sizes φ i : ℝ) - r| ≤ r / 10 ^ 60)
    (herr : ((symmDiff G (blowUp D 5 φ)).card : ℝ) ≤ r ^ 5 / 10 ^ 60)
    (V : Finset (Fin n)) (hlow : (Vᶜ.card : ℝ) ≤ r / 10 ^ 29)
    (hhigh : ∀ v ∈ V, (30 - 1 / 10 ^ 30) * r ^ 4 ≤ (link G v).card) :
    ∃ ψ : Fin n → Fin 11, (∀ i, |(sizes ψ i : ℝ) - r| ≤ r / 10 ^ 27) ∧
      (∀ i, |((fiber ψ V i).card : ℝ) - r| ≤ r / 10 ^ 27) ∧
      (∀ v ∈ V, (edits G D ψ v (ψ v) : ℝ) ≤ r ^ 4 / 10 ^ 13) ∧
      ∀ B ∈ G, Set.InjOn ψ ↑(B ∩ V) := by
  have hp : 0 < r := by linarith
  have hp4 : 0 < r ^ 4 := by positivity
  let U := univ.filter fun v => (edits G D φ v (φ v) : ℝ) ≤ r ^ 4 / 10 ^ 30
  have hs : (Uᶜ.card : ℝ) ≤ r / 10 ^ 29 := by
    have hx : (Uᶜ.card : ℝ) * (r ^ 4 / 10 ^ 30) ≤
        ∑ v, (edits G D φ v (φ v) : ℝ) := by
      rw [← nsmul_eq_mul]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ Uᶜ)
        (fun _ _ _ => by positivity))
      apply card_nsmul_le_sum
      intro v hv
      exact le_of_not_ge (fun h => mem_compl.mp hv (mem_filter.mpr ⟨mem_univ _, h⟩))
    unfold edits at hx
    rw [← Nat.cast_sum, sum_edits hu, Nat.cast_mul, Nat.cast_ofNat] at hx
    apply le_of_mul_le_mul_right _ hp4
    linarith only [hx, herr, show 0 < r ^ 5 by positivity]
  have hgood (v) (hv : v ∈ U) : (edits G D φ v (φ v) : ℝ) ≤ r ^ 4 / 10 ^ 30 := (mem_filter.mp hv).2
  have hsz (i) : r - r / 10 ^ 28 ≤ ((fiber φ U i).card : ℝ) ∧
      ((fiber φ U i).card : ℝ) ≤ r + r / 10 ^ 28 := by
    have he := fiber_bounds (V := U) (φ := φ) (ψ := φ) (U := U) (fun _ _ => rfl) i
    obtain ⟨h1, h2⟩ := he
    have hl := Nat.cast_le (α := ℝ) |>.mpr h1
    have hu := Nat.cast_le (α := ℝ) |>.mpr h2
    push_cast at hl hu
    constructor <;> linarith [(abs_le.mp (hsize i)).1, (abs_le.mp (hsize i)).2]
  have hrain := no_repetition hu hf hd (φ := φ) (U := U) hr hn
    (fun i => by linarith [(abs_le.mp (hsize i)).1]) (fun v hv => by linarith [hgood v hv])
  have hex (v) : ∃ i, (v ∈ U → φ v = i) ∧ (v ∈ V → (edits G D φ v i : ℝ) ≤ r ^ 4 / 10 ^ 14) := by
    by_cases hv : v ∈ U
    · exact ⟨φ v, fun _ => rfl, fun _ => by linarith [hgood v hv]⟩
    by_cases hv' : v ∈ V
    · obtain ⟨i, hi⟩ := infer hu hf hd hr hn hsz hs herr hrain v (hhigh v hv')
      exact ⟨i, fun h => (hv h).elim, fun _ => hi⟩
    · exact ⟨φ v, fun _ => rfl, fun h => (hv' h).elim⟩
  choose ψ hψ he using hex
  have hsize' (W : Finset (Fin n)) (hw : (Wᶜ.card : ℝ) ≤ r / 10 ^ 29) (i) :
      |((fiber ψ W i).card : ℝ) - r| ≤ r / 10 ^ 27 := by
    obtain ⟨h1, h2⟩ := fiber_bounds (V := W) hψ i
    have hl := Nat.cast_le (α := ℝ) |>.mpr h1
    have hu := Nat.cast_le (α := ℝ) |>.mpr h2
    push_cast at hl hu
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (hsize i)).1, (abs_le.mp (hsize i)).2]
  have hsz' : ∀ i, |(sizes ψ i : ℝ) - r| ≤ r / 10 ^ 27 :=
    hsize' univ (by rw [compl_univ, card_empty, Nat.cast_zero]; positivity)
  have he' (v) (hv : v ∈ V) : (edits G D ψ v (ψ v) : ℝ) ≤ r ^ 4 / 10 ^ 13 := by
    have h := symm_triangle (link G v) (blowUp (link D (ψ v)) 4 φ) (blowUp (link D (ψ v)) 4 ψ)
    have ht := Nat.cast_le (α := ℝ) |>.mpr
      (h.trans (Nat.add_le_add_left (changed_star hψ D (ψ v)) _))
    push_cast at ht
    have h0 := he v hv
    unfold edits at h0 ⊢
    rw [hr] at ht
    linarith only [h0, ht, mul_le_mul_of_nonneg_right hs (show 0 ≤ r ^ 3 by positivity), hp4]
  exact ⟨ψ, hsz', hsize' V hlow, he', no_repetition hu hf hd hr hn
    (fun i => by linarith [(abs_le.mp (hsz' i)).1]) (fun v hv => by linarith [he' v hv])⟩

end

section

variable {n : ℕ} {G : Finset (Finset (Fin n))} {D : Finset (Finset (Fin 11))}
  {φ : Fin n → Fin 11} {A : Fin 11 → Finset (Fin n)} {r : ℝ}

private lemma sample_packing (h : Pool A φ) {x : Fin 11 → Fin n} (hx : x ∈ Fintype.piFinset A)
    (ha : ∀ u ∈ picked x, ∀ v ∈ picked x, u ≠ v → Active G u v) :
    Packing univ (sample G 5 x) := by
  refine ⟨fun B hb => ⟨subset_univ _, (sample_mem.mp hb).1⟩, ?_⟩
  intro B hb C hc T ht htb htc
  obtain ⟨i, hi, rfl⟩ := exists_eq_insert_iff.mpr ⟨htb, by rw [ht, (sample_mem.mp hb).1]⟩
  obtain ⟨j, hj, rfl⟩ := exists_eq_insert_iff.mpr ⟨htc, by rw [ht, (sample_mem.mp hc).1]⟩
  by_cases hij : i = j
  · rw [hij]
  have hinj := (h.left hx).injective
  have hmem (k) (hk : k ∉ T) (he' : insert k T ∈ sample G 5 x) : T.image x ∈ link G (x k) := by
    refine mem_link.mpr ⟨?_, by rw [← image_insert]; exact (sample_mem.mp he').2⟩
    intro h'
    obtain ⟨t, ht, htk⟩ := mem_image.mp h'
    exact hk (hinj htk ▸ ht)
  have hp (k) : x k ∈ picked x := mem_image_of_mem _ (mem_univ k)
  exact False.elim (disjoint_left.mp (ha _ (hp i) _ (hp j) fun he => hij (hinj he))
    (hmem i hi hb) (hmem j hj hc))

private lemma pin_extension (h : Pool A φ) (ha : ∀ i, r / 2 ≤ ((A i).card : ℝ)) (hr : 2 ≤ r)
    (p T : Finset (Fin n)) {k : ℕ} (hk : k ≤ (T \ p).card) :
    chance A (fun x => p ⊆ picked x ∧ T ⊆ picked x) * (r / 2) ^ k ≤
      chance A (fun x => p ⊆ picked x) := by
  by_cases hex : ∃ x ∈ Fintype.piFinset A, p ⊆ picked x ∧ T ⊆ picked x
  · obtain ⟨x, hx, hp, ht⟩ := hex
    let f := fun v => ((A (φ v)).card : ℝ)
    have hpin (S : Finset (Fin n)) (hs : S ⊆ picked x) :
        chance A (fun y => S ⊆ picked y) * (∏ v ∈ S, f v) = 1 := by
      refine h.hit S ?_ ?_
      · intro v hv
        obtain ⟨i, _, rfl⟩ := mem_image.mp (hs hv)
        rw [h.left hx i]
        exact Fintype.mem_piFinset.mp hx i
      · intro u hu v hv he
        obtain ⟨i, _, rfl⟩ := mem_image.mp (hs hu)
        obtain ⟨j, _, rfl⟩ := mem_image.mp (hs hv)
        rw [h.left hx i, h.left hx j] at he
        rw [he]
    have hpos : 0 < ∏ v ∈ p, f v := prod_pos fun v _ =>
      Nat.cast_pos.mpr (card_pos.mpr (h.nonempty _))
    have hle : (r / 2) ^ k ≤ ∏ v ∈ (p ∪ T) \ p, f v := by
      have e : (p ∪ T) \ p = T \ p := by ext; simp
      rw [e]
      apply (pow_le_pow_right₀ (by linarith : 1 ≤ r / 2) hk).trans
      rw [← prod_const]
      exact prod_le_prod₀ (fun _ _ => by linarith) fun v _ => ha _
    apply le_of_mul_le_mul_right _ hpos
    rw [hpin p hp, ← hpin _ (union_subset hp ht), ← prod_sdiff (subset_union_left (s₂ := T)),
      ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hpos.le
    exact mul_le_mul (chance_mono fun _ _ h => union_subset h.1 h.2) hle
      (by have : 0 ≤ r / 2 := by linarith
          positivity) (chance_nonneg _)
  · have hz : chance A (fun x => p ⊆ picked x ∧ T ⊆ picked x) = 0 := by
      apply expect_eq_zero
      intro x hx
      split
      · next h => exact (hex ⟨x, hx, h⟩).elim
      · rfl
    rw [hz, zero_mul]
    exact chance_nonneg _

private lemma pin_union (h : Pool A φ) (ha : ∀ i, r / 2 ≤ ((A i).card : ℝ)) (hr : 2 ≤ r)
    (p : Finset (Fin n)) (H : Finset (Finset (Fin n))) {k : ℕ}
    (hk : ∀ T ∈ H, k ≤ (T \ p).card) (hs : (H.card : ℝ) ≤ (r / 2) ^ k / 10 ^ 7) :
    chance A (fun x => p ⊆ picked x ∧ ∃ T ∈ H, T ⊆ picked x) ≤
      chance A (fun x => p ⊆ picked x) / 10 ^ 7 := by
  let P := fun x => p ⊆ picked x
  let Q := fun T x => P x ∧ T ⊆ picked x
  apply le_trans (union_bound H Q ?_)
  · have hp : 0 < r / 2 := by linarith
    apply le_of_mul_le_mul_right _ (pow_pos hp k)
    rw [sum_mul]
    apply (sum_le_card_nsmul _ _ (chance A P) fun T ht => pin_extension h ha hr p T (hk T ht)).trans
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hs (chance_nonneg P)).trans (by ring_nf; exact le_rfl)
  · rintro x hx ⟨hp, T, ht, he⟩
    exact ⟨T, ht, hp, he⟩

end

section

variable {n : ℕ} {G : Finset (Finset (Fin n))} {D : Finset (Finset (Fin 11))}
  {φ : Fin n → Fin 11} {A : Fin 11 → Finset (Fin n)} {r : ℝ} {V : Finset (Fin n)}

private lemma total_edits (hu : SetFamily.IsUniform G 5) (hr : (n : ℝ) = 11 * r)
    (he : ∀ v ∈ V, (edits G D φ v (φ v) : ℝ) ≤ r ^ 4 / 10 ^ 13) :
    ((restrictTo (symmDiff G (blowUp D 5 φ)) V).card : ℝ) ≤ r ^ 5 / 10 ^ 12 := by
  let F := restrictTo (symmDiff G (blowUp D 5 φ)) V
  have hF : SetFamily.IsUniform F 5 := fun _ ht =>
    uniform_symm hu (blow_uniform _ _) _ (mem_filter.mp ht).1
  have hsum : ∑ v, (F.filter (v ∈ ·)).card = 5 * F.card := by
    simp_rw [card_filter]
    rw [sum_comm]
    calc
      _ = ∑ _B ∈ F, 5 := by
        refine sum_congr rfl fun B hb => ?_
        simp [hF B hb]
      _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
  have hle (v : Fin n) : ((F.filter (v ∈ ·)).card : ℝ) ≤ r ^ 4 / 10 ^ 13 := by
    by_cases hv : v ∈ V
    · apply le_trans _ (he v hv)
      rw [← card_link]
      apply Nat.cast_le.mpr
      unfold edits
      rw [← link_blow]
      refine card_le_card fun T ht => ?_
      obtain ⟨hv', hb⟩ := mem_link.mp ht
      have ht' := (mem_filter.mp hb).1
      simp only [mem_symmDiff, mem_link, hv', not_false_eq_true, true_and]
      exact mem_symmDiff.mp ht'
    · have hh : F.filter (v ∈ ·) = ∅ := eq_empty_iff_forall_notMem.mpr fun B hb =>
        hv ((mem_filter.mp (mem_filter.mp hb).1).2 (mem_filter.mp hb).2)
      rw [hh, card_empty, Nat.cast_zero]
      positivity
  have hl := sum_le_card_nsmul univ _ _ (fun v _ => hle v)
  rw [← Nat.cast_sum, hsum, Nat.cast_mul, Nat.cast_ofNat, card_univ, Fintype.card_fin,
    nsmul_eq_mul, hr] at hl
  have hr0 : 0 ≤ r := by linarith [show (0 : ℝ) ≤ n by positivity]
  change (F.card : ℝ) ≤ _
  linarith only [hl, show 0 ≤ r ^ 5 by positivity]

private lemma hit_heavy (h : Pool (fiber φ V) φ) (hd : IsSteinerSystem 4 5 11 D)
    {x : Fin 11 → Fin n} (hx : x ∈ Fintype.piFinset (fiber φ V))
    {u v : Fin n} (hne : u ≠ v) (hu : u ∈ picked x) (hv : v ∈ picked x)
    (hc : 66 ≤ (sample G 5 x).card) :
    (∃ T ∈ restrictTo (symmDiff G (blowUp D 5 φ)) V, T ⊆ picked x ∧ T ∈ G) ∨
    ∃ T ∈ through G u v, T ⊆ picked x := by
  by_cases he : sample G 5 x ⊆ D
  · have he' := eq_of_subset_of_card_le he (by rwa [card_design hd])
    obtain ⟨i, _, hi⟩ := mem_image.mp hu
    obtain ⟨j, _, hj⟩ := mem_image.mp hv
    have hij : i ≠ j := by rintro rfl; exact hne (hi.symm.trans hj)
    obtain ⟨T, ht, _, ht'⟩ := exists_subsuperset_card_eq (subset_univ ({i, j} : Finset (Fin 11)))
      (show ({i, j} : Finset (Fin 11)).card ≤ 4 by simp [hij]) (by simp)
    obtain ⟨B, ⟨hb, htb⟩, _⟩ := hd.2 T ht'
    have hb' := (sample_mem.mp (he'.symm ▸ hb : B ∈ sample G 5 x)).2
    exact Or.inr ⟨B.image x, mem_filter.mpr ⟨hb', mem_image.mpr ⟨i, htb (ht (by simp)), hi⟩,
      mem_image.mpr ⟨j, htb (ht (by simp)), hj⟩⟩, image_subset_image (subset_univ _)⟩
  · obtain ⟨B, hb, hn⟩ := not_subset.mp he
    obtain ⟨hb, hg⟩ := sample_mem.mp hb
    have hno : B.image x ∉ blowUp D 5 φ := by
      intro he'
      apply hn
      rw [← sample_blow hd.1 h hx]
      exact sample_mem.mpr ⟨hb, he'⟩
    have hsub : B.image x ⊆ V := image_subset_iff.mpr fun i _ =>
      (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1
    exact Or.inl ⟨_, mem_filter.mpr ⟨mem_symmDiff.mpr (.inl ⟨hg, hno⟩), hsub⟩,
      image_subset_image (subset_univ _), hg⟩

set_option maxHeartbeats 1000000 in
-- Track four exceptional families with different numbers of prescribed vertices.
private lemma pinned_heavy (hu : SetFamily.IsUniform G 5) (hf : ¬ ContainsGeneralizedTriangle 5 G)
    (hd : IsSteinerSystem 4 5 11 D) (h : Pool (fiber φ V) φ) (hr : (n : ℝ) = 11 * r)
    (hn : 10 ^ 40 ≤ r) (ha : ∀ i, r / 2 ≤ ((fiber φ V i).card : ℝ))
    (he : ∀ v ∈ V, (edits G D φ v (φ v) : ℝ) ≤ r ^ 4 / 10 ^ 13)
    {p : Finset (Fin n)} (hp : p ∈ V.powersetCard 2)
    (hin : ∃ u ∈ p, ∃ v ∈ p, u ≠ v ∧ ¬ Active G u v) :
    chance (fiber φ V) (fun x => p ⊆ picked x ∧ 66 ≤ (sample G 5 x).card) ≤
      chance (fiber φ V) (fun x => p ⊆ picked x) / 10 ^ 6 := by
  obtain ⟨u, hu', v, hv', hne, hbad⟩ := hin
  obtain ⟨hpV, hp2⟩ := mem_powersetCard.mp hp
  have heq : p = {u, v} := (eq_of_subset_of_card_le (insert_subset_iff.mpr
    ⟨hu', singleton_subset_iff.mpr hv'⟩) (by simp [hp2, hne])).symm
  let A := fiber φ V
  let F := restrictTo (symmDiff G (blowUp D 5 φ)) V
  let H := F.filter fun T => Disjoint T p
  let J := fun i => F.filter fun T => i ∈ T ∧ ¬ p ⊆ T
  let E := fun (K : Finset (Finset (Fin n))) (x : Fin 11 → Fin n) =>
    p ⊆ picked x ∧ ∃ T ∈ K, T ⊆ picked x
  let c := chance A (fun x => p ⊆ picked x)
  have hr2 : 2 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hF : SetFamily.IsUniform F 5 := fun _ ht =>
    uniform_symm hu (blow_uniform _ _) _ (mem_filter.mp ht).1
  have hH : chance A (E H) ≤ c / 10 ^ 7 := by
    apply pin_union h ha hr2 p H (k := 5)
    · intro T ht
      obtain ⟨ht, ht'⟩ := mem_filter.mp ht
      rw [sdiff_eq_self_of_disjoint ht', hF T ht]
    · have hs : (H.card : ℝ) ≤ F.card := Nat.cast_le.mpr (card_filter_le ..)
      exact hs.trans ((total_edits hu hr he).trans (by linarith [show 0 ≤ r ^ 5 by positivity]))
  have hJ (i) (hi : i ∈ p) : chance A (E (J i)) ≤ c / 10 ^ 7 := by
    apply pin_union h ha hr2 p (J i) (k := 4)
    · intro T ht
      obtain ⟨ht, _, hs⟩ := mem_filter.mp ht
      have hlt := card_lt_card (show T ∩ p ⊂ p from
        ⟨inter_subset_right, fun e => hs (e.trans inter_subset_left)⟩)
      have h' := card_sdiff_add_card_inter T p
      rw [hF _ ht] at h'
      omega
    · have hj : (J i).card ≤ edits G D φ i (φ i) := by
        unfold edits
        rw [← link_blow]
        apply card_le_card_of_injOn (fun T : Finset (Fin n) => T.erase i)
        · intro T ht
          obtain ⟨ht, hi', _⟩ := mem_filter.mp ht
          have ht' := (mem_filter.mp ht).1
          simp only [mem_coe, mem_symmDiff, mem_link, notMem_erase, not_false_eq_true, true_and,
            insert_erase hi']
          exact mem_symmDiff.mp ht'
        · intro B hb C hc e
          have hiB := (mem_filter.mp hb).2.1
          have hiC := (mem_filter.mp hc).2.1
          simpa only [insert_erase hiB, insert_erase hiC] using congrArg (insert i) e
      exact (Nat.cast_le.mpr hj).trans ((he i (hpV hi)).trans
        (by linarith [show 0 ≤ r ^ 4 by positivity]))
  have hK : chance A (E (through G u v)) ≤ c / 10 ^ 7 := by
    apply pin_union h ha hr2 p _ (k := 3)
    · intro T ht
      obtain ⟨ht, htu, htv⟩ := mem_filter.mp ht
      have hsub : p ⊆ T := by
        rw [heq]
        exact insert_subset_iff.mpr ⟨htu, singleton_subset_iff.mpr htv⟩
      rw [card_sdiff_of_subset hsub, hu T ht, hp2]
    · have ht := Nat.cast_le (α := ℝ) |>.mpr (inactive_bound hu hf hne hbad)
      push_cast at ht
      rw [hr] at ht
      linarith only [ht, mul_le_mul_of_nonneg_right hn (sq_nonneg r), sq_nonneg r]
  apply le_trans (b := chance A (fun x => E H x ∨ E (J u) x ∨ E (J v) x ∨ E (through G u v) x))
  · refine chance_mono fun x hx ⟨hpx, hcard⟩ => ?_
    rcases hit_heavy (G := G) h hd hx hne (hpx hu') (hpx hv') hcard with ⟨T, ht, hs, hg⟩ | hh
    · by_cases hpT : p ⊆ T
      · exact .inr (.inr (.inr ⟨hpx, T, mem_filter.mpr ⟨hg, hpT hu', hpT hv'⟩, hs⟩))
      by_cases hut : u ∈ T
      · exact .inr (.inl ⟨hpx, T, mem_filter.mpr ⟨ht, hut, hpT⟩, hs⟩)
      by_cases hvt : v ∈ T
      · exact .inr (.inr (.inl ⟨hpx, T, mem_filter.mpr ⟨ht, hvt, hpT⟩, hs⟩))
      exact .inl ⟨hpx, T, mem_filter.mpr ⟨ht, by simp [heq, hut, hvt]⟩, hs⟩
    · exact .inr (.inr (.inr ⟨hpx, hh⟩))
  · apply (chance_or _ _).trans
    apply le_trans (add_le_add hH (chance_or _ _))
    apply le_trans (add_le_add le_rfl (add_le_add (hJ u hu') (chance_or _ _)))
    apply le_trans (add_le_add le_rfl (add_le_add le_rfl (add_le_add (hJ v hv') hK)))
    change c / 10 ^ 7 + (c / 10 ^ 7 + (c / 10 ^ 7 + c / 10 ^ 7)) ≤ c / 10 ^ 6
    have hc : 0 ≤ c := chance_nonneg _
    linarith

end

section

variable {n : ℕ} {G : Finset (Finset (Fin n))} {D : Finset (Finset (Fin 11))}
  {φ : Fin n → Fin 11} {A : Fin 11 → Finset (Fin n)} {r : ℝ} {V : Finset (Fin n)}

set_option maxHeartbeats 800000 in
-- Count every pinned pair in one of the 55 slots of a transversal.
private lemma exceptional (hu : SetFamily.IsUniform G 5) (hf : ¬ ContainsGeneralizedTriangle 5 G)
    (hd : IsSteinerSystem 4 5 11 D) (h : Pool (fiber φ V) φ) (hr : (n : ℝ) = 11 * r)
    (hn : 10 ^ 40 ≤ r) (ha : ∀ i, r / 2 ≤ ((fiber φ V i).card : ℝ))
    (he : ∀ v ∈ V, (edits G D φ v (φ v) : ℝ) ≤ r ^ 4 / 10 ^ 13) :
    let bad := fun x => ¬ IsSteinerSystem 4 5 11 (sample G 5 x)
    chance (fiber φ V) (fun x => bad x ∧ 66 ≤ (sample G 5 x).card) ≤
      chance (fiber φ V) bad / 10000 := by
  classical
  intro bad
  let A := fiber φ V
  let P := (V.powersetCard 2).filter fun p => ∃ u ∈ p, ∃ v ∈ p, u ≠ v ∧ ¬ Active G u v
  let hit := fun (p : Finset (Fin n)) (x : Fin 11 → Fin n) => p ⊆ picked x
  let exc := fun p x => hit p x ∧ 66 ≤ (sample G 5 x).card
  let low := fun x => (sample G 5 x).card < 66
  have hexc (p) (hp : p ∈ P) : chance A (exc p) ≤ chance A (fun x => hit p x ∧ low x) / 999999 := by
    have h0 : chance A (exc p) ≤ chance A (hit p) / 10 ^ 6 :=
      pinned_heavy hu hf hd h hr hn ha he (mem_filter.mp hp).1 (mem_filter.mp hp).2
    have hs : chance A (hit p) ≤ chance A (exc p) + chance A (fun x => hit p x ∧ low x) := by
      refine le_trans (chance_mono ?_) (chance_or _ _)
      intro x _ hx
      exact (le_or_gt 66 (sample G 5 x).card).imp (fun e => ⟨hx, e⟩) (fun e => ⟨hx, e⟩)
    linarith
  have hsub : chance A (fun x => bad x ∧ 66 ≤ (sample G 5 x).card) ≤ ∑ p ∈ P, chance A (exc p) := by
    refine union_bound P exc fun x hx ⟨hbad, hcard⟩ => ?_
    have hn' : ¬ ∀ u ∈ picked x, ∀ v ∈ picked x, u ≠ v → Active G u v :=
      fun e => hbad (pack_full (sample_packing h hx e) hcard)
    push Not at hn'
    obtain ⟨u, hu, v, hv, hne, ha⟩ := hn'
    have hpx : picked x ⊆ V := image_subset_iff.mpr fun i _ =>
      (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1
    have hs : ({u, v} : Finset (Fin n)) ⊆ picked x := insert_subset_iff.mpr
      ⟨hu, singleton_subset_iff.mpr hv⟩
    exact ⟨{u, v}, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs.trans hpx, by simp [hne]⟩,
      u, by simp, v, by simp, hne, ha⟩, hs, hcard⟩
  have hsum : (∑ p ∈ P, chance A (fun x => hit p x ∧ low x)) ≤ 55 * chance A bad := by
    unfold chance
    rw [← expect_sum_comm, mul_expect]
    refine expect_le_expect fun x hx => ?_
    have hcard : (∑ p ∈ P, if hit p x ∧ low x then (1 : ℝ) else 0) =
        ((P.filter (fun p => hit p x ∧ low x)).card : ℝ) := sum_boole _ _
    refine le_trans (b := ((P.filter (fun p => hit p x ∧ low x)).card : ℝ)) ?_ ?_
    · apply le_of_eq
      convert hcard using 1
      congr!
    by_cases hl : low x
    · have hb : bad x := fun h => (Nat.ne_of_lt hl) (card_design h)
      rw [ite_eq_left hb, mul_one]
      have hsub : P.filter (fun p => hit p x ∧ low x) ⊆ (picked x).powersetCard 2 := by
        intro p hp
        obtain ⟨hp, hh, _⟩ := mem_filter.mp hp
        exact mem_powersetCard.mpr ⟨hh, (mem_powersetCard.mp (mem_filter.mp hp).1).2⟩
      have hle : (P.filter (fun p => hit p x ∧ low x)).card ≤ Nat.choose 11 2 := by
        apply (card_le_card hsub).trans
        rw [card_powersetCard]
        apply Nat.choose_le_choose
        exact card_image_le.trans (by rw [card_univ, Fintype.card_fin])
      exact_mod_cast hle.trans (show Nat.choose 11 2 ≤ 55 by decide)
    · have hzero : P.filter (fun p => hit p x ∧ low x) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun p hp => hl (mem_filter.mp hp).2.2
      rw [hzero, card_empty, Nat.cast_zero]
      split <;> norm_num
  apply hsub.trans
  apply (sum_le_sum hexc).trans
  rw [← sum_div]
  have hpos : 0 ≤ chance A bad := chance_nonneg _
  change _ ≤ chance A bad / 10000
  linarith

end

section

variable {n : ℕ} {G : Finset (Finset (Fin n))} {D : Finset (Finset (Fin 11))}
  {φ : Fin n → Fin 11} {A : Fin 11 → Finset (Fin n)} {r : ℝ} {V : Finset (Fin n)}

private lemma coupling_prob (G : Finset (Finset (Fin n)))
    (hm : chance A (fun x => sample G 5 x ≠ D) ≤ 1 / 2) (hn : ∀ i, (A i).Nonempty) :
    chance A (fun x => sample G 5 x ≠ D) ≤
      24 * chance A (fun x => ¬ IsSteinerSystem 4 5 11 (sample G 5 x)) := by
  classical
  have hpos := card_pos.mpr (Fintype.piFinset_nonempty.mpr hn)
  have hd : (Fintype.piFinset A).card ≤
      2 * ((Fintype.piFinset A).filter (fun x => sample G 5 x = D)).card := by
    have he := chance_not hn (fun x => sample G 5 x = D)
    have hge : 1 / 2 ≤ chance A (fun x => sample G 5 x = D) := by
      change chance A (fun x => ¬ sample G 5 x = D) ≤ 1 / 2 at hm
      linarith
    rw [chance_card, le_div_iff₀ (by positivity)] at hge
    exact_mod_cast (show (((Fintype.piFinset A).card : ℝ)) ≤
      2 * ((Fintype.piFinset A).filter (fun x => sample G 5 x = D)).card by linarith)
  have hc := coupling A (sample G 5) D (by
    intro x y i hxy B hi
    rw [sample_mem, sample_mem, image_congr (s := B) (f := x) (g := y)
      (fun j hj => hxy j (fun e => hi (e ▸ hj)))]) hd
  rw [chance_card, chance_card, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hc

private lemma near_weight {x : Fin 11 → ℝ} (hr : 0 < r)
    (hx : ∀ i, |x i - r| ≤ r / 10 ^ 27) (hu : SetFamily.IsUniform D 5) :
    (D.card : ℝ) * (1 - 1 / 10 ^ 6) * r ^ 5 ≤ weight D x ∧
      weight D x ≤ (D.card : ℝ) * (1 + 1 / 10 ^ 6) * r ^ 5 := by
  have hl (i) : r - r / 10 ^ 27 ≤ x i := by linarith [(abs_le.mp (hx i)).1]
  have hh (i) : x i ≤ r + r / 10 ^ 27 := by linarith [(abs_le.mp (hx i)).2]
  have h5 : 0 < r ^ 5 := by positivity
  rw [mul_assoc, mul_assoc (D.card : ℝ), ← nsmul_eq_mul, ← nsmul_eq_mul]
  constructor
  · refine card_nsmul_le_sum _ _ _ fun B hb => ?_
    apply le_trans (b := (r - r / 10 ^ 27) ^ 5) (by linarith only [h5])
    rw [← hu B hb, ← prod_const]
    exact prod_le_prod₀ (fun _ _ => by linarith) fun i _ => hl i
  · refine sum_le_card_nsmul _ _ _ fun B hb => ?_
    apply le_trans (b := (r + r / 10 ^ 27) ^ 5) _ (by linarith only [h5])
    rw [← hu B hb, ← prod_const]
    exact prod_le_prod₀ (fun i _ => by linarith [hl i]) fun i _ => hh i

open scoped Classical in
private lemma pointwise_loss (hd : IsSteinerSystem 4 5 11 D) (hr : 0 < r)
    {w : Fin 11 → ℝ} (hw : ∀ i, |w i - r| ≤ r / 10 ^ 27)
    (H : Finset (Finset (Fin 11))) (hu : SetFamily.IsUniform H 5) (hc : H.card ≤ 462) :
    let bad := ¬ IsSteinerSystem 4 5 11 H
    weight H w ≤ weight D w +
      ((500 * (if bad ∧ 66 ≤ H.card then (1 : ℝ) else 0) +
        1 / 1000 * (if H ≠ D then 1 else 0)) - (if bad then 1 else 0)) * r ^ 5 := by
  intro bad
  by_cases he : H = D
  · subst H
    simp [bad, hd]
  have h5 : 0 < r ^ 5 := by positivity
  have hlo := (near_weight hr hw hd.1).1
  rw [card_design hd, Nat.cast_ofNat] at hlo
  have hup := (near_weight hr hw hu).2
  rw [ite_eq_left he]
  by_cases hb : bad
  · simp only [hb, true_and, ite_true]
    split
    · have h' : (H.card : ℝ) ≤ 462 := by exact_mod_cast hc
      linarith only [h5, hlo, hup, mul_le_mul_of_nonneg_right h' h5.le]
    · next h =>
        have h' : (H.card : ℝ) ≤ 65 := by exact_mod_cast (show H.card ≤ 65 by omega)
        linarith only [h5, hlo, hup, mul_le_mul_of_nonneg_right h' h5.le]
  · have hd' : IsSteinerSystem 4 5 11 H := not_not.mp hb
    rw [card_design hd', Nat.cast_ofNat] at hup
    simp only [hb, false_and, ite_false]
    linarith

set_option maxHeartbeats 900000 in
-- Average the deficit before and after restoring the actual part sizes.
private lemma deficit (hu : SetFamily.IsUniform G 5) (hf : ¬ ContainsGeneralizedTriangle 5 G)
    (hd : IsSteinerSystem 4 5 11 D) (hr : (n : ℝ) = 11 * r) (hn : 10 ^ 40 ≤ r)
    (ha : ∀ i, |((fiber φ V i).card : ℝ) - r| ≤ r / 10 ^ 27)
    (he : ∀ v ∈ V, (edits G D φ v (φ v) : ℝ) ≤ r ^ 4 / 10 ^ 13)
    (hinj : ∀ B ∈ G, Set.InjOn φ ↑(B ∩ V)) :
    let F := restrictTo G V
    let W := restrictTo (blowUp D 5 φ) V
    let w := fun i => ((fiber φ V i).card : ℝ)
    (F.card : ℝ) + ((symmDiff F W).card : ℝ) / 1000000 ≤ weight D w := by
  classical
  intro F W w
  let A := fiber φ V
  have hr0 : 0 < r := by linarith
  have hp5 : 0 < r ^ 5 := by positivity
  have hl (i) : r / 2 ≤ ((A i).card : ℝ) := by unfold A; linarith [(abs_le.mp (ha i)).1]
  have hh (i) : ((A i).card : ℝ) ≤ r + r / 10 ^ 27 := by unfold A; linarith [(abs_le.mp (ha i)).2]
  have h : Pool A φ := by
    refine ⟨fun i => card_pos.mp ?_, fun i w hw => (mem_filter.mp hw).2⟩
    exact Nat.cast_pos.mp (show (0 : ℝ) < (A i).card by linarith [hl i])
  have hF : SetFamily.IsUniform F 5 := fun _ ht => hu _ (mem_filter.mp ht).1
  have hW : SetFamily.IsUniform W 5 := fun _ ht => blow_uniform _ _ _ (mem_filter.mp ht).1
  have hs (T) (ht : T ∈ F) (u) (hut : u ∈ T) : u ∈ A (φ u) :=
    mem_filter.mpr ⟨(mem_filter.mp ht).2 hut, rfl⟩
  have hi (T) (ht : T ∈ F) : Set.InjOn φ ↑T := by
    obtain ⟨ht, htv⟩ := mem_filter.mp ht
    simpa only [inter_eq_left.mpr htv] using hinj T ht
  have hm (x) (hx : x ∈ Fintype.piFinset A) :
      sample F 5 x = sample G 5 x ∧ sample W 5 x = D :=
    ⟨restrict_sample hx _ _, (restrict_sample hx _ _).trans (sample_blow hd.1 h hx)⟩
  let bad := fun x => ¬ IsSteinerSystem 4 5 11 (sample G 5 x)
  let miss := fun x => sample G 5 x ≠ D
  let rare := fun x => bad x ∧ 66 ≤ (sample G 5 x).card
  have hmiss : chance A miss ≤ 1 / 2 := by
    have ht := sample_error h hF hW (by positivity : 0 ≤ r / 2) hl
    have heq : symmDiff F W = restrictTo (symmDiff G (blowUp D 5 φ)) V := by
      ext B
      simp only [F, W, restrictTo, mem_filter, mem_symmDiff]
      tauto
    rw [heq] at ht
    have hsub : chance A miss ≤ chance A (fun x => sample F 5 x ≠ sample W 5 x) := by
      refine chance_mono fun x hx hg => ?_
      rw [(hm x hx).1, (hm x hx).2]
      exact hg
    apply hsub.trans
    apply le_of_mul_le_mul_right _ (show 0 < (r / 2) ^ 5 by positivity)
    exact ht.trans ((total_edits hu hr he).trans (by linarith only [hp5]))
  have hrare : chance A rare ≤ chance A bad / 10000 := exceptional hu hf hd h hr hn hl he
  have hcouple : chance A miss ≤ 24 * chance A bad := coupling_prob G hmiss h.nonempty
  have hw : (𝔼 x ∈ Fintype.piFinset A, weight (sample G 5 x) w) = F.card := by
    rw [← sample_weight hF h hs hi]
    exact expect_congr rfl fun x hx => by rw [(hm x hx).1]
  have hsum : (F.card : ℝ) ≤ weight D w +
      (500 * chance A rare + 1 / 1000 * chance A miss - chance A bad) * r ^ 5 := by
    rw [← hw, chance_expect, chance_expect, chance_expect, mul_expect, mul_expect,
      ← expect_add_distrib, ← expect_sub_distrib, expect_mul,
      ← expect_const (Fintype.piFinset_nonempty.mpr h.nonempty) (weight D w), ← expect_add_distrib]
    refine expect_le_expect fun x _ => ?_
    convert pointwise_loss hd hr0 ha (sample G 5 x) (sample_uniform G 5 x)
      ((sample_size G 5 x).trans (show Nat.choose 11 5 ≤ 462 by decide)) using 1
  have hdist : ((symmDiff F W).card : ℝ) ≤ 500 * chance A miss * r ^ 5 := by
    have hss (T) (ht : T ∈ symmDiff F W) (v) (hv : v ∈ T) : v ∈ A (φ v) := by
      rcases mem_symmDiff.mp ht with hh | hh
      · exact hs T hh.1 v hv
      · exact mem_filter.mpr ⟨(mem_filter.mp hh.1).2 hv, rfl⟩
    have hii (T) (ht : T ∈ symmDiff F W) : Set.InjOn φ ↑T := by
      rcases mem_symmDiff.mp ht with hh | hh
      · exact hi T hh.1
      · exact (mem_blow.mp (mem_filter.mp hh.1).1).2.1
    apply (sample_wrong h hF hW hss hii hh (by positivity)).trans
    have hsub : chance A (fun x => sample F 5 x ≠ sample W 5 x) ≤ chance A miss := by
      refine chance_mono fun x hx hne => ?_
      rw [(hm x hx).1, (hm x hx).2] at hne
      exact hne
    rw [show Nat.choose 11 5 = 462 by decide, Nat.cast_ofNat]
    have hpos : 0 ≤ chance A miss := chance_nonneg _
    linarith only [mul_le_mul_of_nonneg_right hsub (by positivity : 0 ≤ (r + r / 10 ^ 27) ^ 5),
      mul_nonneg hpos hp5.le]
  have hnum : 500 * chance A rare + 1 / 1000 * chance A miss - chance A bad +
      500 * chance A miss / 1000000 ≤ 0 := by
    linarith only [hrare, hcouple, chance_nonneg (A := A) bad]
  linarith only [hsum, hdist, mul_nonpos_of_nonpos_of_nonneg hnum hp5.le]

end

variable {n : ℕ} {G : Finset (Finset (Fin n))}

set_option exponentiation.threshold 2101 in
set_option maxHeartbeats 1200000 in
-- The hypotheses and the resulting edit bound use the fixed large and small numerical scales.
lemma sharpen (hn : 10 ^ 2101 ≤ n) (hu : SetFamily.IsUniform G 5) (hc : Clean G)
    (he : Near G) (hp : Close G (1 / 10 ^ 60)) : Close G (1 / (2 * 10 ^ 60)) := by
  let r := (n : ℝ) / 11
  have hr : (n : ℝ) = 11 * r := by unfold r; ring
  have hn' : 10 ^ 1000 ≤ r := by
    unfold r
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (show 10 ^ 1000 * 11 ≤ n by exact le_trans (by norm_num) hn)
  have hr0 : 0 < r := by linarith
  have hr5 : 0 < r ^ 5 := by positivity
  have h40 : 10 ^ 40 ≤ r := by linarith
  obtain ⟨D, hd, φ, hs, he'⟩ := hp
  have hsize (i) : |(sizes φ i : ℝ) - r| ≤ r / 10 ^ 60 := by
    unfold sizes r
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hs i
  have herr : ((symmDiff G (blowUp D 5 φ)).card : ℝ) ≤ r ^ 5 / 10 ^ 60 := by
    unfold r
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using he'
  obtain ⟨V, hlow, hhigh⟩ := few_low hu hc he hr hn'
  have hf := hc.no_triangle
  have hh (v) (hv : v ∈ V) : (30 - 1 / 10 ^ 30) * r ^ 4 ≤ (link G v).card := by
    rw [card_link]; exact hhigh v hv
  obtain ⟨ψ, _, ha, hed, hi⟩ := recolor hu hf hd hr h40 hsize herr V (by linarith) hh
  let F := restrictTo G V
  let W := restrictTo (blowUp D 5 ψ) V
  let w := fun i => ((fiber ψ V i).card : ℝ)
  have hsum : (∑ i, (sizes ψ i : ℝ)) = 11 * r := by rw [← Nat.cast_sum, sum_sizes, ← hr]
  have hle (i) : w i ≤ sizes ψ i := Nat.cast_le.mpr (card_le_card
    (filter_subset_filter (fun j => ψ j = i) (subset_univ V)))
  have hsum' : (∑ i, w i) ≤ 11 * r := (sum_le_sum (fun i _ => hle i)).trans hsum.le
  have hdef : (F.card : ℝ) + ((symmDiff F W).card : ℝ) / 1000000 ≤ weight D w :=
    deficit hu hf hd hr h40 ha hed hi
  have hloss {H : Finset (Finset (Fin n))} (hh : SetFamily.IsUniform H 5) :
      ((H \ restrictTo H V).card : ℝ) ≤ (11 ^ 4 / 10 ^ 300) * r ^ 5 := by
    have ht := Nat.cast_le (α := ℝ) |>.mpr (restrict_loss hh V)
    push_cast at ht
    rw [hr] at ht
    linarith only [ht, mul_le_mul_of_nonneg_right hlow (show 0 ≤ r ^ 4 by positivity)]
  have hnear : (66 - 1 / 10 ^ 240) * r ^ 5 ≤ (F.card : ℝ) := by
    have hgap : (G.card : ℝ) ≤ ((G \ F).card : ℝ) + F.card := by
      exact_mod_cast (card_le_card_sdiff_add_card (s := G) (t := F))
    have hbase : (66 - 1 / 10 ^ 2000) * r ^ 5 ≤ (G.card : ℝ) := he
    have hl : ((G \ F).card : ℝ) ≤ 11 ^ 4 / 10 ^ 300 * r ^ 5 := hloss hu
    linarith only [hgap, hbase, hl, hr5]
  have hw (i) (_ : i ∈ univ) : 0 ≤ w i := Nat.cast_nonneg _
  have hwle := (design_packing hd).weight_bound w hw
  have hwup : weight D w ≤ 66 * r ^ 5 := hwle.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (sum_nonneg hw) (by norm_num)) (by linarith only [hsum']) 5)
    (by norm_num))
  have hdown : (66 - 1 / 10 ^ 240) * r ^ 5 ≤ weight D w :=
    hnear.trans ((le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (by norm_num))).trans hdef)
  obtain ⟨U, _, hU, _, _, _, _, hmin⟩ := (design_packing hd).near_design w hw hr0 hsum' hdown
  have heq : U = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, Fintype.card_fin, hU])
  have hmin' (i) : (1 - 1 / 10 ^ 68) * r ≤ (sizes ψ i : ℝ) :=
    (hmin i (by rw [heq]; exact mem_univ i)).trans (hle i)
  refine ⟨D, hd, ψ, near_sizes hr0 hsum.le hmin', ?_⟩
  have htri := (symm_triangle G F (blowUp D 5 ψ)).trans
    (Nat.add_le_add_left (symm_triangle F W (blowUp D 5 ψ)) _)
  have hsub : F ⊆ G := filter_subset _ _
  have hsub' : W ⊆ blowUp D 5 ψ := filter_subset _ _
  rw [symmDiff_comm G F, symmDiff_of_le hsub, symmDiff_of_le hsub'] at htri
  have ht := Nat.cast_le (α := ℝ) |>.mpr htri
  push_cast at ht
  have h1 : ((G \ F).card : ℝ) ≤ (11 ^ 4 / 10 ^ 300) * r ^ 5 := hloss hu
  have h2 : ((blowUp D 5 ψ \ W).card : ℝ) ≤ (11 ^ 4 / 10 ^ 300) * r ^ 5 :=
    hloss (blow_uniform D ψ)
  apply ht.trans
  change _ ≤ 1 / (2 * 10 ^ 60) * r ^ 5
  linarith only [h1, h2, hwup, hnear, hdef, hr5]

set_option exponentiation.threshold 2101 in
lemma compare (hn : 10 ^ 2101 ≤ n) (hu : SetFamily.IsUniform G 5)
    (hf : ¬ ContainsGeneralizedTriangle 5 G) (hm : High G) (hp : Close G (1 / 10 ^ 60)) :
    ∃ D, IsSteinerSystem 4 5 11 D ∧ ∃ φ : Fin n → Fin 11,
      (∀ i, |((univ.filter fun j => φ j = i).card : ℝ) - n / 11| ≤ (n / 11 : ℝ) / 10 ^ 27) ∧
      G.card ≤ (blowUp D 5 φ).card := by
  let r := (n : ℝ) / 11
  have hr : (n : ℝ) = 11 * r := by unfold r; ring
  have hn' : 10 ^ 40 ≤ r := by
    unfold r
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (show 10 ^ 40 * 11 ≤ n by
      refine le_trans ?_ hn
      apply le_trans (b := 10 ^ 42) (by norm_num)
      exact Nat.pow_le_pow_right (by decide) (by decide))
  obtain ⟨D, hd, φ, hs, he⟩ := hp
  have hsize (i) : |(sizes φ i : ℝ) - r| ≤ r / 10 ^ 60 := by
    unfold sizes r
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hs i
  have herr : ((symmDiff G (blowUp D 5 φ)).card : ℝ) ≤ r ^ 5 / 10 ^ 60 := by
    unfold r
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using he
  have hh (v : Fin n) (_hv : v ∈ univ) : (30 - 1 / 10 ^ 30) * r ^ 4 ≤ (link G v).card := by
    rw [card_link]
    apply le_trans _ (hm v)
    apply mul_le_mul_of_nonneg_right _ (show 0 ≤ r ^ 4 by positivity)
    apply sub_le_sub_left
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide))
  obtain ⟨ψ, hsz, ha, hed, hi⟩ := recolor hu hf hd hr hn' hsize herr univ
    (by rw [compl_univ, card_empty, Nat.cast_zero]; unfold r; positivity) hh
  refine ⟨D, hd, ψ, hsz, ?_⟩
  have h := deficit hu hf hd hr hn' ha hed hi
  dsimp only at h
  have hle := (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 1000000))).trans h
  have hrest : restrictTo G univ = G := filter_true_of_mem fun T _ => subset_univ _
  rw [← Nat.cast_le (α := ℝ), card_blowUp hd.1, count, Nat.cast_sum]
  rw [hrest, weight] at hle
  simpa only [Nat.cast_prod, fiber, sizes] using hle

end FiveTriangle

end MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151Wanted
