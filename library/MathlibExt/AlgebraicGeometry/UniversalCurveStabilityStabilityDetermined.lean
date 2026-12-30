/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.UniversalCurveStability
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Determination of universal stability by small graphs

This module proves `stability_determined`: for every genus and every number of markings, the
one-edge graphs and the two-edge graphs with a rational component carrying a unique marking
determine the entire numerical stability parameter. Agreement is asserted only on graphs of the
actual prescribed genus and marking domain.

Source: Kass--Pagani, The stability space of compactified universal Jacobians, Corollary 3.6,
which is the special case of genus at least two and at least one marking.
https://arxiv.org/abs/1707.02284
-/

namespace WantedExt.AlgebraicGeometry.UniversalCurveStability

open _root_.MathlibExt.AlgebraicGeometry.UniversalCurveStability

section Helpers

open Finset EndpointMapMultigraph

variable {g n : ℕ}

/-! ### Quotient graphs -/

private lemma valence_eq_sum {v e : ℕ} (endpoint : Fin e → Fin 2 → Fin v) (w : Fin v) :
    valence endpoint w =
      ∑ x, ((if endpoint x 0 = w then 1 else 0) + (if endpoint x 1 = w then 1 else 0)) := by
  rw [valence, card_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]

private lemma markingCount_eq_sum {v : ℕ} (mark : Fin n → Fin v) (w : Fin v) :
    markingCount mark w = ∑ i, if mark i = w then 1 else 0 := by
  rw [markingCount, card_filter]

private lemma sum_fiber {α β : Type*} [Fintype β] [DecidableEq β] (s : Finset α) (φ : α → β)
    (F : α → ℕ) : ∑ w, ∑ a ∈ s, (if φ a = w then F a else 0) = ∑ a ∈ s, F a := by
  rw [Finset.sum_comm]
  simp

private noncomputable def qSel (G : StableGraph g n) (f : Fin G.vertices → Fin G.vertices) :
    Finset (Fin G.edges) :=
  univ.filter fun e => f (G.endpoint e 0) = f (G.endpoint e 1)

private noncomputable def qImg (G : StableGraph g n) (f : Fin G.vertices → Fin G.vertices) :
    Finset (Fin G.vertices) :=
  univ.image f

private noncomputable def qMap (G : StableGraph g n) (f : Fin G.vertices → Fin G.vertices)
    (v : Fin G.vertices) : Fin (qImg G f).card :=
  (qImg G f).equivFin ⟨f v, mem_image_of_mem f (mem_univ v)⟩

private lemma qMap_eq_qMap (G : StableGraph g n) (f : Fin G.vertices → Fin G.vertices)
    (u v : Fin G.vertices) : qMap G f u = qMap G f v ↔ f u = f v := by
  simp only [qMap, EmbeddingLike.apply_eq_iff_eq]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

private lemma qMap_surj (G : StableGraph g n) (f : Fin G.vertices → Fin G.vertices)
    (w : Fin (qImg G f).card) : ∃ v, qMap G f v = w := by
  obtain ⟨v, -, hv⟩ := mem_image.mp ((qImg G f).equivFin.symm w).2
  refine ⟨v, ?_⟩
  rw [qMap, ← Equiv.eq_symm_apply, Subtype.ext_iff]
  exact hv

private noncomputable def qEdges (G : StableGraph g n) (f : Fin G.vertices → Fin G.vertices) :
    ℕ :=
  Fintype.card {e // e ∉ qSel G f}

private noncomputable def qEq (G : StableGraph g n) (f : Fin G.vertices → Fin G.vertices) :
    {e // e ∉ qSel G f} ≃ Fin (qEdges G f) :=
  Fintype.equivFin _

private noncomputable def qEnd (G : StableGraph g n) (f : Fin G.vertices → Fin G.vertices)
    (e : Fin (qEdges G f)) (h : Fin 2) : Fin (qImg G f).card :=
  qMap G f (G.endpoint ((qEq G f).symm e).val h)

private noncomputable def qGenus (G : StableGraph g n) (f : Fin G.vertices → Fin G.vertices)
    (w : Fin (qImg G f).card) : ℕ :=
  (∑ v, if qMap G f v = w then G.genus v else 0) +
    ((qSel G f).filter fun e => qMap G f (G.endpoint e 0) = w).card + 1 -
    (univ.filter fun v => qMap G f v = w).card

/-- Every fibre has at most one more vertex than its selected edges. -/
private def QGen (G : StableGraph g n) (f : Fin G.vertices → Fin G.vertices) : Prop :=
  ∀ x, (univ.filter fun v => f v = x).card ≤
    ((qSel G f).filter fun e => f (G.endpoint e 0) = x).card + 1

private lemma qGenus_add (G : StableGraph g n) (f : Fin G.vertices → Fin G.vertices)
    (hq : QGen G f) (w : Fin (qImg G f).card) :
    qGenus G f w + (univ.filter fun v => qMap G f v = w).card =
      (∑ v, if qMap G f v = w then G.genus v else 0) +
        ((qSel G f).filter fun e => qMap G f (G.endpoint e 0) = w).card + 1 := by
  obtain ⟨v, rfl⟩ := qMap_surj G f w
  have h := hq (f v)
  simp only [qMap_eq_qMap] at h ⊢
  unfold qGenus
  simp only [qMap_eq_qMap]
  omega

private lemma qSel_end (G : StableGraph g n) (f : Fin G.vertices → Fin G.vertices)
    {e : Fin G.edges} (he : e ∈ qSel G f) :
    qMap G f (G.endpoint e 1) = qMap G f (G.endpoint e 0) :=
  ((qMap_eq_qMap G f _ _).2 (mem_filter.1 he).2).symm

private lemma qVal (G : StableGraph g n) (f : Fin G.vertices → Fin G.vertices)
    (w : Fin (qImg G f).card) :
    (∑ v ∈ univ.filter (fun v => qMap G f v = w), valence G.endpoint v) =
      valence (qEnd G f) w +
        2 * ((qSel G f).filter fun e => qMap G f (G.endpoint e 0) = w).card := by
  set ind : Fin G.edges → ℕ := fun e =>
    (if qMap G f (G.endpoint e 0) = w then 1 else 0) +
      (if qMap G f (G.endpoint e 1) = w then 1 else 0) with hind
  have hL : (∑ v ∈ univ.filter (fun v => qMap G f v = w), valence G.endpoint v) =
      ∑ e, ind e := by
    simp only [valence_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [Finset.sum_add_distrib, hind]
  have hR : valence (qEnd G f) w = ∑ x : {e // e ∉ qSel G f}, ind x.val := by
    rw [valence_eq_sum]
    exact (qEq G f).symm.sum_comp (fun x => ind x.val)
  have hsplit := Finset.sum_filter_add_sum_filter_not univ (fun e => e ∈ qSel G f) ind
  have hsub : (∑ e ∈ univ.filter (fun e => e ∉ qSel G f), ind e) =
      ∑ x : {e // e ∉ qSel G f}, ind x.val :=
    Finset.sum_subtype _ (by simp) ind
  have hin : (∑ e ∈ univ.filter (fun e => e ∈ qSel G f), ind e) =
      2 * ((qSel G f).filter fun e => qMap G f (G.endpoint e 0) = w).card := by
    rw [card_filter, Finset.mul_sum, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun e he => ?_
    simp only [hind, qSel_end G f he]
    split_ifs <;> rfl
  rw [hL, hR, ← hsplit, hsub, hin]
  ring

private lemma qMark (G : StableGraph g n) (f : Fin G.vertices → Fin G.vertices)
    (w : Fin (qImg G f).card) :
    (∑ v ∈ univ.filter (fun v => qMap G f v = w), markingCount G.marking v) =
      markingCount (fun i => qMap G f (G.marking i)) w := by
  simp only [markingCount_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

private lemma qEdges_eq (G : StableGraph g n) (f : Fin G.vertices → Fin G.vertices) :
    qEdges G f + (qSel G f).card = G.edges := by
  have h1 : (qSel G f).card ≤ G.edges := by
    simpa using card_le_univ (qSel G f)
  have h2 : qEdges G f = G.edges - (qSel G f).card := by
    simp [qEdges, Fintype.card_subtype_compl]
  omega

private noncomputable def qGraph (G : StableGraph g n) (f : Fin G.vertices → Fin G.vertices)
    (hq : QGen G f) : StableGraph g n where
  vertices := (qImg G f).card
  nonempty := by
    obtain ⟨v⟩ : Nonempty (Fin G.vertices) := ⟨⟨0, G.nonempty⟩⟩
    exact card_pos.2 ⟨f v, mem_image_of_mem f (mem_univ v)⟩
  edges := qEdges G f
  endpoint := qEnd G f
  genus := qGenus G f
  marking i := qMap G f (G.marking i)
  connected := by
    intro w1 w2
    obtain ⟨v1, rfl⟩ := qMap_surj G f w1
    obtain ⟨v2, rfl⟩ := qMap_surj G f w2
    refine Relation.ReflTransGen.lift' (qMap G f) ?_ v1 v2 (G.connected v1 v2)
    intro a b hab
    change Relation.ReflTransGen _ (qMap G f a) (qMap G f b)
    unfold AdjacentUsing at hab
    obtain ⟨e, -, he⟩ := hab
    by_cases hS : e ∈ qSel G f
    · have h := qSel_end G f hS
      rcases he with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [← h0, ← h1, h]
      · rw [← h0, ← h1, h]
    · apply Relation.ReflTransGen.single
      unfold AdjacentUsing
      refine ⟨qEq G f ⟨e, hS⟩, mem_univ _, ?_⟩
      simp only [qEnd, Equiv.symm_apply_apply]
      rcases he with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact Or.inl ⟨congrArg (qMap G f) h0, congrArg (qMap G f) h1⟩
      · exact Or.inr ⟨congrArg (qMap G f) h0, congrArg (qMap G f) h1⟩
  totalGenus := by
    have hsum : ∀ w, qGenus G f w + (univ.filter fun v => qMap G f v = w).card =
        (∑ v, if qMap G f v = w then G.genus v else 0) +
          ((qSel G f).filter fun e => qMap G f (G.endpoint e 0) = w).card + 1 :=
      qGenus_add G f hq
    have hT := Finset.sum_congr rfl (fun w (_ : w ∈ univ) => hsum w)
    simp only [Finset.sum_add_distrib, card_filter, Finset.sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] at hT
    have hA := sum_fiber univ (qMap G f) G.genus
    have hB := sum_fiber (qSel G f) (fun e => qMap G f (G.endpoint e 0)) (fun _ => 1)
    have hC := sum_fiber univ (qMap G f) (fun _ => 1)
    simp only [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hB hC
    have hE := qEdges_eq G f
    have hG := G.totalGenus
    rw [hA, hB, hC] at hT
    omega
  stable := by
    intro w
    obtain ⟨v0, hv0⟩ := qMap_surj G f w
    set F := univ.filter fun v => qMap G f v = w with hF
    have hne : F.Nonempty := ⟨v0, by simp [hF, hv0]⟩
    have hpos : 0 < ∑ v ∈ F, (2 * (G.genus v : ℤ) - 2 + valence G.endpoint v +
        markingCount G.marking v) :=
      Finset.sum_pos (fun v _ => G.stable v) hne
    have e1 := qGenus_add G f hq w
    rw [← Finset.sum_filter] at e1
    have e2 := qVal G f w
    have e3 := qMark G f w
    have hcard : (∑ v ∈ F, (2 : ℤ)) = 2 * (F.card : ℤ) := by simp [mul_comm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hpos
    rw [← hF] at e1 e2 e3
    have e1' : (qGenus G f w : ℤ) + F.card = ∑ v ∈ F, (G.genus v : ℤ) +
        ((qSel G f).filter fun e => qMap G f (G.endpoint e 0) = w).card + 1 := by
      exact_mod_cast e1
    have e2' : (∑ v ∈ F, (valence G.endpoint v : ℤ)) = valence (qEnd G f) w +
        2 * (((qSel G f).filter fun e => qMap G f (G.endpoint e 0) = w).card : ℤ) := by
      exact_mod_cast e2
    have e3' : (∑ v ∈ F, (markingCount G.marking v : ℤ)) =
        markingCount (fun i => qMap G f (G.marking i)) w := by
      exact_mod_cast e3
    linarith

private noncomputable def qContr (G : StableGraph g n) (f : Fin G.vertices → Fin G.vertices)
    (hq : QGen G f)
    (hc : ∀ u v, f u = f v →
      Relation.ReflTransGen (AdjacentUsing (G.endpoint · 0) (G.endpoint · 1) (qSel G f)) u v) :
    GraphContraction G (qGraph G f hq) where
  selected := qSel G f
  vertex := qMap G f
  onto := qMap_surj G f
  edge := qEq G f
  branch _ := Equiv.refl _
  surviving e h := by
    exact congrArg (fun x : {e // e ∉ qSel G f} => qMap G f (G.endpoint x.val h))
      ((qEq G f).symm_apply_apply e)
  contracted e he := (qSel_end G f he).symm
  fiberConnected u v h := hc u v ((qMap_eq_qMap G f u v).1 h)
  marking _ := rfl
  genus w := qGenus_add G f hq w

/-! ### Singleton fibres of quotients -/

private lemma qFib_single (G : StableGraph g n) (f : Fin G.vertices → Fin G.vertices)
    (v : Fin G.vertices) (hs : ∀ u, f u = f v → u = v) :
    (univ.filter fun u => qMap G f u = qMap G f v) = {v} := by
  ext u
  simp only [mem_filter, mem_univ, true_and, mem_singleton, qMap_eq_qMap]
  exact ⟨hs u, fun h => h ▸ rfl⟩

private lemma qSelFib_single (G : StableGraph g n) (f : Fin G.vertices → Fin G.vertices)
    (v : Fin G.vertices) (hs : ∀ u, f u = f v → u = v)
    (hl : ∀ e, G.endpoint e 0 = v → G.endpoint e 1 ≠ v) :
    ((qSel G f).filter fun e => qMap G f (G.endpoint e 0) = qMap G f v) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro e he h0
  rw [qMap_eq_qMap] at h0
  have h1 : f (G.endpoint e 0) = f (G.endpoint e 1) := (mem_filter.1 he).2
  exact hl e (hs _ h0) (hs _ (h1 ▸ h0))

private lemma qWeight_single (χ : UniversalStability g n 0) (G : StableGraph g n)
    (f : Fin G.vertices → Fin G.vertices) (hq : QGen G f)
    (hc : ∀ u v, f u = f v →
      Relation.ReflTransGen (AdjacentUsing (G.endpoint · 0) (G.endpoint · 1) (qSel G f)) u v)
    (v : Fin G.vertices) (hs : ∀ u, f u = f v → u = v) :
    χ.weight (qGraph G f hq) (qMap G f v) = χ.weight G v := by
  rw [χ.contraction G _ (qContr G f hq hc) (qMap G f v)]
  change (∑ u, if qMap G f u = qMap G f v then χ.weight G u else 0) = _
  rw [Finset.sum_eq_single v (fun u _ hu => ?_) (by simp)]
  · simp
  · exact ite_eq_right_iff.2 fun h => absurd (hs u ((qMap_eq_qMap G f u v).1 h)) hu

private lemma qGenus_single (G : StableGraph g n) (f : Fin G.vertices → Fin G.vertices)
    (hq : QGen G f) (v : Fin G.vertices) (hs : ∀ u, f u = f v → u = v)
    (hl : ∀ e, G.endpoint e 0 = v → G.endpoint e 1 ≠ v) :
    (qGraph G f hq).genus (qMap G f v) = G.genus v := by
  change qGenus G f (qMap G f v) = _
  have h := qGenus_add G f hq (qMap G f v)
  have hsum : (∑ u, if qMap G f u = qMap G f v then G.genus u else 0) = G.genus v := by
    rw [Finset.sum_eq_single v (fun u _ hu => ?_) (by simp)]
    · simp
    · exact ite_eq_right_iff.2 fun h => absurd (hs u ((qMap_eq_qMap G f u v).1 h)) hu
  rw [qFib_single G f v hs, qSelFib_single G f v hs hl, hsum] at h
  simpa using h

private lemma qVal_single (G : StableGraph g n) (f : Fin G.vertices → Fin G.vertices)
    (hq : QGen G f) (v : Fin G.vertices) (hs : ∀ u, f u = f v → u = v)
    (hl : ∀ e, G.endpoint e 0 = v → G.endpoint e 1 ≠ v) :
    valence (qGraph G f hq).endpoint (qMap G f v) = valence G.endpoint v := by
  have h := qVal G f (qMap G f v)
  rw [qFib_single G f v hs, qSelFib_single G f v hs hl, sum_singleton] at h
  have h' : valence (qEnd G f) (qMap G f v) = valence G.endpoint v := by simpa using h.symm
  exact h'

private lemma qMark_single (G : StableGraph g n) (f : Fin G.vertices → Fin G.vertices)
    (hq : QGen G f) (v : Fin G.vertices) (hs : ∀ u, f u = f v → u = v) (i : Fin n) :
    (qGraph G f hq).marking i = qMap G f v ↔ G.marking i = v := by
  change qMap G f (G.marking i) = qMap G f v ↔ _
  rw [qMap_eq_qMap]
  exact ⟨hs _, fun h => h ▸ rfl⟩

private lemma qGraph_loopless (G : StableGraph g n) (f : Fin G.vertices → Fin G.vertices)
    (hq : QGen G f) (e : Fin (qGraph G f hq).edges) :
    (qGraph G f hq).endpoint e 0 ≠ (qGraph G f hq).endpoint e 1 := by
  intro h
  change qMap G f _ = qMap G f _ at h
  exact ((qEq G f).symm e).2 (mem_filter.2 ⟨mem_univ _, (qMap_eq_qMap G f _ _).1 h⟩)

/-! ### Two-vertex graphs -/

private lemma two_elem {N : ℕ} (h : N = 2) {x y z : Fin N} (hx : x ≠ z) (hy : y ≠ z) :
    x = y := by
  subst h
  rw [Ne, Fin.ext_iff] at hx hy
  ext
  have := x.isLt
  have := y.isLt
  have := z.isLt
  omega

private lemma sum_two {M : Type*} [AddCommMonoid M] {N : ℕ} (h : N = 2) (F : Fin N → M)
    {a b : Fin N} (hab : a ≠ b) : ∑ u, F u = F a + F b := by
  rw [← Finset.sum_pair hab]
  refine (Finset.sum_congr ?_ fun _ _ => rfl).symm
  ext u
  simp only [mem_insert, mem_singleton, mem_univ, iff_true]
  by_cases hu : u = a
  · exact Or.inl hu
  · exact Or.inr (two_elem h hu hab.symm)

private lemma exists_other {N : ℕ} (h : N = 2) (p : Fin N) : ∃ q, q ≠ p := by
  subst h
  by_cases hp : p.val = 0
  · exact ⟨1, fun h' => by rw [← h'] at hp; exact absurd hp (by decide)⟩
  · exact ⟨0, fun h' => hp (by rw [← h']; rfl)⟩

/-- A loopless graph with two vertices. -/
private def TwoV (B : StableGraph g n) : Prop :=
  B.vertices = 2 ∧ ∀ e, B.endpoint e 0 ≠ B.endpoint e 1

private lemma valence_two {B : StableGraph g n} (hB : TwoV B) (v : Fin B.vertices) :
    valence B.endpoint v = B.edges := by
  rw [valence_eq_sum]
  have key : ∀ x, ((if B.endpoint x 0 = v then 1 else 0) +
      (if B.endpoint x 1 = v then 1 else 0)) = 1 := by
    intro x
    by_cases h0 : B.endpoint x 0 = v
    · have h1 : B.endpoint x 1 ≠ v := fun h1 => hB.2 x (h0.trans h1.symm)
      simp [h0, h1]
    · have h1 : B.endpoint x 1 = v :=
        two_elem hB.1 (fun h => hB.2 x h.symm) (fun h => h0 h.symm)
      simp [h0, h1]
  simp [key]

private lemma weight_two (χ : UniversalStability g n 0) {B : StableGraph g n}
    (hB : B.vertices = 2) {p q : Fin B.vertices} (hpq : p ≠ q) :
    χ.weight B p + χ.weight B q = 0 := by
  rw [← sum_two hB _ hpq]
  exact χ.total B

private lemma weight_of_others (χ : UniversalStability g n 0) (G : StableGraph g n)
    (u : Fin G.vertices) (h : ∀ w, w ≠ u → χ.weight G w = 0) : χ.weight G u = 0 := by
  have ht := χ.total G
  rwa [Finset.sum_eq_single u (fun w _ hw => h w hw) (by simp)] at ht

private lemma twoV_iso (χ : UniversalStability g n 0) {B B' : StableGraph g n} (hB : TwoV B)
    (hB' : TwoV B') (hE : B.edges = B'.edges) (v : Fin B.vertices) (v' : Fin B'.vertices)
    (hg : B.genus v = B'.genus v') (hm : ∀ i, B.marking i = v ↔ B'.marking i = v') :
    χ.weight B v = χ.weight B' v' := by
  obtain ⟨hB2, hBl⟩ := hB
  obtain ⟨hB2', hBl'⟩ := hB'
  set c : Fin B.vertices ≃ Fin B'.vertices := finCongr (hB2.trans hB2'.symm) with hc
  set σ : Fin B.vertices ≃ Fin B'.vertices := c.trans (Equiv.swap (c v) v') with hσ
  have hσv : σ v = v' := by simp [hσ]
  have hσo : ∀ u, u ≠ v → σ u ≠ v' := fun u hu h => hu (σ.injective (h.trans hσv.symm))
  set ε : Fin B.edges ≃ Fin B'.edges := finCongr hE with hε
  have key : ∃ iso : GraphIso B B', iso.vertex = σ := by
    refine ⟨{ vertex := σ
              edge := ε
              branch := fun e => if B'.endpoint (ε e) 0 = σ (B.endpoint e 0) then
                Equiv.refl _ else Equiv.swap 0 1
              endpoint := ?_
              genus := ?_
              marking := ?_ }, rfl⟩
    · intro e
      have hl' := hBl' (ε e)
      have hσl : σ (B.endpoint e 0) ≠ σ (B.endpoint e 1) := fun h' => hBl e (σ.injective h')
      by_cases hc0 : B'.endpoint (ε e) 0 = σ (B.endpoint e 0)
      · simp only [hc0, ↓reduceIte, Equiv.refl_apply]
        refine Fin.forall_fin_two.2 ⟨hc0, ?_⟩
        exact two_elem hB2' (fun h => hl' h.symm) (fun h => hσl (h.trans hc0).symm)
      · simp only [hc0, ↓reduceIte]
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · rw [Equiv.swap_apply_left]
          exact two_elem hB2' (fun h => hl' h.symm) (fun h => hc0 h.symm)
        · rw [Equiv.swap_apply_right]
          exact two_elem hB2' hc0 (fun h => hσl h.symm)
    · intro u
      by_cases hu : u = v
      · rw [hu, hσv]
        exact hg.symm
      · have h1 := B.totalGenus
        have h2 := B'.totalGenus
        rw [sum_two hB2 _ (Ne.symm hu)] at h1
        rw [sum_two hB2' _ (Ne.symm (hσo u hu))] at h2
        omega
    · intro i
      by_cases hi : B.marking i = v
      · rw [hi, hσv]
        exact (hm i).1 hi
      · exact two_elem hB2' (fun h => hi ((hm i).2 h)) (hσo _ hi)
  obtain ⟨iso, hiso⟩ := key
  have h := χ.isomorphism B B' iso v
  rw [hiso, hσv] at h
  exact h.symm

/-! ### Merging two adjacent vertices -/

private def mergeF {V : ℕ} (a b : Fin V) (v : Fin V) : Fin V := if v = b then a else v

private lemma mergeF_ne {V : ℕ} {a b : Fin V} (hab : a ≠ b) (v : Fin V) : mergeF a b v ≠ b := by
  unfold mergeF
  split_ifs with h
  · exact hab
  · exact h

private lemma mergeF_single {V : ℕ} {a b w : Fin V} (ha : w ≠ a) (hb : w ≠ b) (u : Fin V)
    (h : mergeF a b u = mergeF a b w) : u = w := by
  have hw : mergeF a b w = w := by simp [mergeF, hb]
  rw [hw] at h
  unfold mergeF at h
  split_ifs at h with hu
  · exact absurd h.symm ha
  · exact h

private lemma merge_card (G : StableGraph g n) {a b : Fin G.vertices} (hab : a ≠ b) :
    (qImg G (mergeF a b)).card = G.vertices - 1 := by
  have h : qImg G (mergeF a b) = univ.erase b := by
    ext x
    simp only [qImg, mem_image, mem_univ, true_and, mem_erase, and_true]
    constructor
    · rintro ⟨v, rfl⟩
      exact mergeF_ne hab v
    · intro hx
      exact ⟨x, by simp [mergeF, hx]⟩
  rw [h, card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin]

private lemma merge_sel (G : StableGraph g n) {a b : Fin G.vertices}
    (hadj : AdjacentUsing (G.endpoint · 0) (G.endpoint · 1) univ a b) :
    ∃ e ∈ qSel G (mergeF a b), mergeF a b (G.endpoint e 0) = a ∧
      ((G.endpoint e 0 = a ∧ G.endpoint e 1 = b) ∨ (G.endpoint e 0 = b ∧ G.endpoint e 1 = a)) := by
  unfold AdjacentUsing at hadj
  obtain ⟨e, -, he⟩ := hadj
  beta_reduce at he
  have hfa : mergeF a b a = a := by simp [mergeF]
  have hfb : mergeF a b b = a := by simp [mergeF]
  refine ⟨e, ?_, ?_, he⟩
  · simp only [qSel, mem_filter, mem_univ, true_and]
    rcases he with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1, hfa, hfb]
    · rw [h0, h1, hfa, hfb]
  · rcases he with ⟨h0, -⟩ | ⟨h0, -⟩
    · rw [h0, hfa]
    · rw [h0, hfb]

private lemma merge_qgen (G : StableGraph g n) {a b : Fin G.vertices}
    (hadj : AdjacentUsing (G.endpoint · 0) (G.endpoint · 1) univ a b) :
    QGen G (mergeF a b) := by
  intro x
  by_cases hx : x = a
  · subst hx
    obtain ⟨e, he, hea, -⟩ := merge_sel G hadj
    have h1 : 1 ≤ ((qSel G (mergeF x b)).filter fun e => mergeF x b (G.endpoint e 0) = x).card :=
      card_pos.2 ⟨e, mem_filter.2 ⟨he, hea⟩⟩
    have h2 : (univ.filter fun v => mergeF x b v = x).card ≤ 2 := by
      calc (univ.filter fun v => mergeF x b v = x).card ≤ ({x, b} : Finset _).card := by
            refine card_le_card fun v hv => ?_
            have hv' := (mem_filter.1 hv).2
            unfold mergeF at hv'
            simp only [mem_insert, mem_singleton]
            split_ifs at hv' with h
            · exact Or.inr h
            · exact Or.inl hv'
        _ ≤ 2 := card_le_two
    omega
  · have h : (univ.filter fun v => mergeF a b v = x).card ≤ 1 := by
      refine card_le_one.2 fun u hu v hv => ?_
      have hu' := (mem_filter.1 hu).2
      have hv' := (mem_filter.1 hv).2
      unfold mergeF at hu' hv'
      split_ifs at hu' hv' <;> simp_all
    omega

private lemma merge_conn (G : StableGraph g n) {a b : Fin G.vertices}
    (hadj : AdjacentUsing (G.endpoint · 0) (G.endpoint · 1) univ a b) (u v : Fin G.vertices)
    (h : mergeF a b u = mergeF a b v) :
    Relation.ReflTransGen
      (AdjacentUsing (G.endpoint · 0) (G.endpoint · 1) (qSel G (mergeF a b))) u v := by
  obtain ⟨e, he, -, hend⟩ := merge_sel G hadj
  have hab' : AdjacentUsing (G.endpoint · 0) (G.endpoint · 1) (qSel G (mergeF a b)) a b := by
    unfold AdjacentUsing
    exact ⟨e, he, hend.imp id id⟩
  have hba := (adjacentUsing_symm _ _ _).1 hab'
  unfold mergeF at h
  split_ifs at h with hu hv hv
  · rw [hu, hv]
  · rw [hu, ← h]
    exact Relation.ReflTransGen.single hba
  · rw [hv, h]
    exact Relation.ReflTransGen.single hab'
  · rw [h]

/-! ### Explicit graphs -/

private lemma adj_single {V E : ℕ} (endpoint : Fin E → Fin 2 → Fin V) (e : Fin E) :
    AdjacentUsing (endpoint · 0) (endpoint · 1) univ (endpoint e 0) (endpoint e 1) := by
  unfold AdjacentUsing
  exact ⟨e, mem_univ _, Or.inl ⟨rfl, rfl⟩⟩

private def twoEnd (t : ℕ) (_ : Fin t) (h : Fin 2) : Fin 2 := h

private lemma twoEnd_val (t : ℕ) (v : Fin 2) : valence (twoEnd t) v = t := by
  rw [valence_eq_sum]
  fin_cases v <;> simp [twoEnd]

/-- A two-vertex graph with `t` parallel edges. -/
private def twoGraph (t : ℕ) (ht : 1 ≤ t) (ga gb : ℕ) (hgen : ga + gb + t = g + 1)
    (m : Fin n → Fin 2) (ha : 0 < 2 * (ga : ℤ) - 2 + t + markingCount m 0)
    (hb : 0 < 2 * (gb : ℤ) - 2 + t + markingCount m 1) : StableGraph g n where
  vertices := 2
  nonempty := by norm_num
  edges := t
  endpoint := twoEnd t
  genus := ![ga, gb]
  marking := m
  connected := by
    have h01 := adj_single (twoEnd t) ⟨0, ht⟩
    have h10 := (adjacentUsing_symm _ _ _).1 h01
    simp only [twoEnd] at h01 h10
    intro v w
    fin_cases v <;> fin_cases w
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single h01
    · exact Relation.ReflTransGen.single h10
    · exact Relation.ReflTransGen.refl
  totalGenus := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  stable := by
    intro v
    rw [twoEnd_val]
    fin_cases v
    · simpa using ha
    · simpa using hb

private lemma twoGraph_twoV (t : ℕ) (ht : 1 ≤ t) (ga gb : ℕ) (hgen : ga + gb + t = g + 1)
    (m : Fin n → Fin 2) (ha : 0 < 2 * (ga : ℤ) - 2 + t + markingCount m 0)
    (hb : 0 < 2 * (gb : ℤ) - 2 + t + markingCount m 1) :
    TwoV (twoGraph t ht ga gb hgen m ha hb) :=
  ⟨rfl, fun _ => by simp [twoGraph, twoEnd]⟩

private def triEnd (s : ℕ) (e : Fin (s + 2)) (h : Fin 2) : Fin 3 :=
  if e.val < s then ![0, 1] h else if e.val = s then ![0, 2] h else ![1, 2] h

private lemma triEnd_ne (s : ℕ) (e : Fin (s + 2)) : triEnd s e 0 ≠ triEnd s e 1 := by
  unfold triEnd
  split_ifs <;> simp

private lemma triVal (s : ℕ) :
    valence (triEnd s) 0 = s + 1 ∧ valence (triEnd s) 1 = s + 1 ∧
      valence (triEnd s) 2 = 2 := by
  simp only [valence_eq_sum, Fin.sum_univ_castSucc, triEnd, Fin.val_castSucc, Fin.is_lt,
    ↓reduceIte, Fin.val_last, lt_self_iff_false]
  simp

private lemma tri_adj01 (s : ℕ) (hs : 1 ≤ s) :
    AdjacentUsing (triEnd s · 0) (triEnd s · 1) univ 0 1 := by
  have h := adj_single (triEnd s) ⟨0, by omega⟩
  simpa [triEnd, show 0 < s by omega] using h

private lemma tri_adj02 (s : ℕ) : AdjacentUsing (triEnd s · 0) (triEnd s · 1) univ 0 2 := by
  have h := adj_single (triEnd s) ⟨s, by omega⟩
  simpa [triEnd] using h

private lemma tri_adj12 (s : ℕ) : AdjacentUsing (triEnd s · 0) (triEnd s · 1) univ 1 2 := by
  have h := adj_single (triEnd s) (Fin.last (s + 1))
  simpa [triEnd] using h

/-- The triangle with `s` edges between vertices `0` and `1` and single edges `0`–`2`, `1`–`2`. -/
private def triGraph (s : ℕ) (gq gb gc : ℕ) (m : Fin n → Fin 3)
    (hgen : gq + gb + gc + s = g)
    (hq : 0 < 2 * (gq : ℤ) + s - 1 + markingCount m 0)
    (hb : 0 < 2 * (gb : ℤ) + s - 1 + markingCount m 1)
    (hc : 0 < 2 * (gc : ℤ) + markingCount m 2) : StableGraph g n where
  vertices := 3
  nonempty := by norm_num
  edges := s + 2
  endpoint := triEnd s
  genus := ![gq, gb, gc]
  marking := m
  connected := by
    have h02 := tri_adj02 s
    have h12 := tri_adj12 s
    have h20 := (adjacentUsing_symm _ _ _).1 h02
    have h21 := (adjacentUsing_symm _ _ _).1 h12
    have from2 : ∀ v : Fin 3, Relation.ReflTransGen
        (AdjacentUsing (triEnd s · 0) (triEnd s · 1) univ) 2 v := by
      intro v
      fin_cases v
      · exact Relation.ReflTransGen.single h20
      · exact Relation.ReflTransGen.single h21
      · exact Relation.ReflTransGen.refl
    have to2 : ∀ v : Fin 3, Relation.ReflTransGen
        (AdjacentUsing (triEnd s · 0) (triEnd s · 1) univ) v 2 := by
      intro v
      fin_cases v
      · exact Relation.ReflTransGen.single h02
      · exact Relation.ReflTransGen.single h12
      · exact Relation.ReflTransGen.refl
    intro v w
    exact (to2 v).trans (from2 w)
  totalGenus := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    omega
  stable := by
    obtain ⟨h0, h1, h2⟩ := triVal s
    intro v
    fin_cases v
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, h0]
      push_cast
      linarith
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, h1]
      push_cast
      linarith
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, h2]
      push_cast
      linarith

/-! ### The triangle relation -/

private lemma markingCount_congr {V V' : ℕ} (m : Fin n → Fin V) (m' : Fin n → Fin V')
    (v : Fin V) (v' : Fin V') (h : ∀ i, m i = v ↔ m' i = v') :
    markingCount m v = markingCount m' v' := by
  unfold markingCount
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, h i]

private lemma markingCount_eq_zero {V : ℕ} (m : Fin n → Fin V) (v : Fin V) :
    markingCount m v = 0 ↔ ∀ i, m i ≠ v := by
  unfold markingCount
  rw [card_eq_zero, filter_eq_empty_iff]
  simp

private lemma tri_quot (χ : UniversalStability g n 0) (T : StableGraph g n)
    (hT3 : T.vertices = 3) (hl : ∀ e, T.endpoint e 0 ≠ T.endpoint e 1)
    (a b w : Fin T.vertices) (hab : a ≠ b) (hwa : w ≠ a) (hwb : w ≠ b)
    (hadj : AdjacentUsing (T.endpoint · 0) (T.endpoint · 1) univ a b) :
    ∃ (X : StableGraph g n) (x : Fin X.vertices), TwoV X ∧
      X.edges = valence T.endpoint w ∧ X.genus x = T.genus w ∧
      (∀ i, X.marking i = x ↔ T.marking i = w) ∧ χ.weight X x = χ.weight T w := by
  have hs : ∀ u, mergeF a b u = mergeF a b w → u = w := mergeF_single hwa hwb
  have hl' : ∀ e, T.endpoint e 0 = w → T.endpoint e 1 ≠ w :=
    fun e h0 h1 => hl e (h0.trans h1.symm)
  have hq := merge_qgen T hadj
  have hX : TwoV (qGraph T (mergeF a b) hq) := by
    refine ⟨?_, qGraph_loopless T _ hq⟩
    change (qImg T (mergeF a b)).card = 2
    rw [merge_card T hab, hT3]
  refine ⟨qGraph T (mergeF a b) hq, qMap T (mergeF a b) w, hX, ?_,
    qGenus_single T _ hq w hs hl', qMark_single T _ hq w hs,
    qWeight_single χ T _ hq (merge_conn T hadj) w hs⟩
  rw [← valence_two hX (qMap T (mergeF a b) w)]
  exact qVal_single T _ hq w hs hl'

private lemma tri_rel (χ : UniversalStability g n 0) {B : StableGraph g n} (hB : TwoV B)
    {s : ℕ} (hs : 1 ≤ s) (hE : B.edges = s + 1) {p q : Fin B.vertices} (hpq : p ≠ q)
    (gb gc : ℕ) (hgp : gb + gc = B.genus p) (m : Fin n → Fin 3)
    (hm0 : ∀ i, m i = 0 ↔ B.marking i = q)
    (hb : 0 < 2 * (gb : ℤ) + s - 1 + markingCount m 1)
    (hc : 0 < 2 * (gc : ℤ) + markingCount m 2) :
    ∃ (X Y : StableGraph g n) (x : Fin X.vertices) (y : Fin Y.vertices),
      TwoV X ∧ X.edges = s + 1 ∧ X.genus x = gb ∧ (∀ i, X.marking i = x ↔ m i = 1) ∧
      TwoV Y ∧ Y.edges = 2 ∧ Y.genus y = gc ∧ (∀ i, Y.marking i = y ↔ m i = 2) ∧
      χ.weight B p = χ.weight X x + χ.weight Y y := by
  have hgen : B.genus q + gb + gc + s = g := by
    have h1 := B.totalGenus
    rw [sum_two hB.1 B.genus hpq, hE] at h1
    have h3 := hB.1
    omega
  have hq' : 0 < 2 * (B.genus q : ℤ) + s - 1 + markingCount m 0 := by
    have h := B.stable q
    rw [valence_two hB q, hE, markingCount_congr B.marking m q 0 (fun i => (hm0 i).symm)] at h
    push_cast at h
    linarith
  set T := triGraph s (B.genus q) gb gc m hgen hq' hb hc with hT
  have hTl : ∀ e, T.endpoint e 0 ≠ T.endpoint e 1 := triEnd_ne s
  obtain ⟨h0, h1, h2⟩ := triVal s
  have d01 : (0 : Fin 3) ≠ 1 := by decide
  have d02 : (0 : Fin 3) ≠ 2 := by decide
  have d12 : (1 : Fin 3) ≠ 2 := by decide
  obtain ⟨X1, x1, hX1, hX1e, hX1g, hX1m, hX1w⟩ :=
    tri_quot χ T rfl hTl (1 : Fin 3) (2 : Fin 3) (0 : Fin 3) d12 d01 d02 (tri_adj12 s)
  obtain ⟨X3, x3, hX3, hX3e, hX3g, hX3m, hX3w⟩ :=
    tri_quot χ T rfl hTl (0 : Fin 3) (2 : Fin 3) (1 : Fin 3) d02 d01.symm d12 (tri_adj02 s)
  obtain ⟨X2, x2, hX2, hX2e, hX2g, hX2m, hX2w⟩ :=
    tri_quot χ T rfl hTl (0 : Fin 3) (1 : Fin 3) (2 : Fin 3) d01 d02.symm d12.symm (tri_adj01 s hs)
  have hiso : χ.weight X1 x1 = χ.weight B q := by
    refine twoV_iso χ hX1 hB ?_ x1 q ?_ ?_
    · rw [hX1e, hE]
      exact h0
    · rw [hX1g]
      rfl
    · intro i
      rw [hX1m]
      exact hm0 i
  have hT3 : χ.weight T (0 : Fin 3) + χ.weight T (1 : Fin 3) + χ.weight T (2 : Fin 3) = 0 :=
    (Fin.sum_univ_three (fun v : Fin 3 => χ.weight T v)).symm.trans (χ.total T)
  have hBpq := weight_two χ hB.1 hpq
  refine ⟨X3, X2, x3, x2, hX3, ?_, ?_, ?_, hX2, ?_, ?_, ?_, ?_⟩
  · rw [hX3e]
    exact h1
  · rw [hX3g]
    rfl
  · intro i
    rw [hX3m]
    rfl
  · rw [hX2e]
    exact h2
  · rw [hX2g]
    rfl
  · intro i
    rw [hX2m]
    rfl
  · rw [hX3w, hX2w]
    linarith

/-! ### Loopless two-vertex graphs -/

private lemma markingCount_const_one : markingCount (fun _ : Fin n => (1 : Fin 2)) 1 = n := by
  simp [markingCount]

private lemma exists_marked {V : ℕ} {m : Fin n → Fin V} {v : Fin V} (h : 1 ≤ markingCount m v) :
    ∃ i, m i = v := by
  unfold markingCount at h
  obtain ⟨i, hi⟩ := card_pos.1 (by omega : 0 < (univ.filter fun i => m i = v).card)
  exact ⟨i, (mem_filter.1 hi).2⟩

private lemma two_edges (χ : UniversalStability g n 0)
    (agree : ∀ G : StableGraph g n, IsDeterminingGraph G → ∀ v, χ.weight G v = 0)
    {B : StableGraph g n} (hB : TwoV B) (hE : B.edges = 2) (p : Fin B.vertices) :
    χ.weight B p = 0 := by
  have claim : ∀ c : ℚ, (∀ (B : StableGraph g n), TwoV B → B.edges = 2 → ∀ p,
      B.genus p = 1 → markingCount B.marking p = 0 → χ.weight B p = c) →
      ∀ N, ∀ (B : StableGraph g n), TwoV B → B.edges = 2 → ∀ p,
        B.genus p + markingCount B.marking p = N →
          χ.weight B p = (B.genus p : ℚ) * c := by
    intro c hc N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro B hB hE p hN
    obtain ⟨q, hqp⟩ := exists_other hB.1 p
    have hpq := hqp.symm
    have hstab := B.stable p
    rw [valence_two hB p, hE] at hstab
    push_cast at hstab
    have hpq_iff : ∀ i, B.marking i ≠ q ↔ B.marking i = p :=
      fun i => ⟨fun h => two_elem hB.1 h hpq, fun h => h ▸ hpq⟩
    by_cases hg0 : B.genus p = 0
    · rw [hg0] at hstab
      push_cast at hstab
      by_cases hm1 : markingCount B.marking p = 1
      · rw [hg0, Nat.cast_zero, zero_mul]
        exact agree B ⟨hB.1, hB.2, Or.inr ⟨hE, p, hg0, hm1⟩⟩ p
      · obtain ⟨i, hi⟩ := exists_marked (m := B.marking) (v := p) (by omega)
        have hiq : B.marking i ≠ q := hi ▸ hpq
        set m : Fin n → Fin 3 := fun j => if B.marking j = q then 0 else if j = i then 2 else 1
          with hm
        have hm0 : ∀ j, m j = 0 ↔ B.marking j = q := by
          intro j
          by_cases hj : B.marking j = q
          · simp [hm, hj]
          · by_cases hji : j = i
            · subst hji
              simp [hm, hj]
            · simp [hm, hj, hji]
        have hc1 : markingCount m 1 = markingCount B.marking p - 1 := by
          unfold markingCount
          have h : (univ.filter fun j => m j = 1) =
              (univ.filter fun j => B.marking j = p).erase i := by
            ext j
            simp only [mem_filter, mem_univ, true_and, mem_erase]
            by_cases hj : B.marking j = q
            · simp [hm, hj, hqp]
            · by_cases hji : j = i
              · subst hji
                simp [hm, hi, hpq]
              · simp [hm, hji, (hpq_iff j).1 hj, hpq]
          rw [h, card_erase_of_mem (by simp [hi])]
        have hc2 : markingCount m 2 = 1 := by
          unfold markingCount
          have h : (univ.filter fun j => m j = 2) = {i} := by
            ext j
            simp only [mem_filter, mem_univ, true_and, mem_singleton]
            by_cases hj : B.marking j = q
            · have : j ≠ i := fun h => hiq (h ▸ hj)
              simp [hm, hj, this]
            · by_cases hji : j = i
              · subst hji
                simp [hm, hj]
              · simp [hm, hj, hji]
          rw [h, card_singleton]
        obtain ⟨X, Y', x, y, hX, hXe, hXg, hXm, hY', hY'e, hY'g, hY'm, hw⟩ :=
          tri_rel χ hB (s := 1) le_rfl hE hpq 0 0 (by rw [hg0]) m hm0
            (by rw [hc1]; push_cast; omega) (by rw [hc2]; norm_num)
        have e1 : χ.weight X x = 0 := by
          have := ih (markingCount m 1) (by omega) X hX hXe x
            (by rw [hXg, markingCount_congr X.marking m x 1 hXm, zero_add])
          rw [this, hXg]
          simp
        have e2 : χ.weight Y' y = 0 := by
          have := ih 1 (by omega) Y' hY' hY'e y
            (by rw [hY'g, markingCount_congr Y'.marking m y 2 hY'm, hc2])
          rw [this, hY'g]
          simp
        rw [hw, e1, e2, hg0]
        simp
    · by_cases h1 : B.genus p = 1 ∧ markingCount B.marking p = 0
      · rw [hc B hB hE p h1.1 h1.2, h1.1]
        simp
      · set m : Fin n → Fin 3 := fun j => if B.marking j = q then 0 else 1 with hm
        have hm0 : ∀ j, m j = 0 ↔ B.marking j = q := by
          intro j
          by_cases hj : B.marking j = q <;> simp [hm, hj]
        have hc1 : markingCount m 1 = markingCount B.marking p := by
          refine markingCount_congr m B.marking 1 p fun j => ?_
          by_cases hj : B.marking j = q
          · simp [hm, hj, hqp]
          · simp [hm, (hpq_iff j).1 hj, hpq]
        have hc2 : markingCount m 2 = 0 := by
          refine (markingCount_eq_zero m 2).2 fun j => ?_
          by_cases hj : B.marking j = q <;> simp [hm, hj]
        have hgp1 : 1 ≤ B.genus p := Nat.one_le_iff_ne_zero.2 hg0
        have hmeas : 2 ≤ N := by
          by_contra hlt
          exact h1 ⟨by omega, by omega⟩
        obtain ⟨X, Y', x, y, hX, hXe, hXg, hXm, hY', hY'e, hY'g, hY'm, hw⟩ :=
          tri_rel χ hB (s := 1) le_rfl hE hpq (B.genus p - 1) 1 (by omega) m hm0
            (by
              rw [hc1]
              have : ((B.genus p - 1 : ℕ) : ℤ) = (B.genus p : ℤ) - 1 := by push_cast [hgp1]; ring
              rw [this]
              push_cast
              omega)
            (by rw [hc2]; norm_num)
        have e1 : χ.weight X x = ((B.genus p - 1 : ℕ) : ℚ) * c := by
          have := ih (B.genus p - 1 + markingCount B.marking p) (by omega) X hX hXe x
            (by rw [hXg, markingCount_congr X.marking m x 1 hXm, hc1])
          rw [this, hXg]
        have e2 : χ.weight Y' y = c := by
          have := ih 1 (by omega) Y' hY' hY'e y
            (by rw [hY'g, markingCount_congr Y'.marking m y 2 hY'm, hc2])
          rw [this, hY'g]
          simp
        rw [hw, e1, e2]
        push_cast [hgp1]
        ring
  by_cases hex : ∃ (B' : StableGraph g n) (p' : Fin B'.vertices), TwoV B' ∧ B'.edges = 2 ∧
      B'.genus p' = 1 ∧ markingCount B'.marking p' = 0
  · obtain ⟨B', p', hB', hE', hg', hm'⟩ := hex
    have hc : ∀ (B : StableGraph g n), TwoV B → B.edges = 2 → ∀ p,
        B.genus p = 1 → markingCount B.marking p = 0 → χ.weight B p = χ.weight B' p' := by
      intro B hB hE p hgp hmp
      have hn1 := (markingCount_eq_zero B.marking p).1 hmp
      have hn2 := (markingCount_eq_zero B'.marking p').1 hm'
      exact twoV_iso χ hB hB' (by rw [hE, hE']) p p' (by rw [hgp, hg'])
        (fun i => ⟨fun h => absurd h (hn1 i), fun h => absurd h (hn2 i)⟩)
    have hγ : χ.weight B' p' = 0 := by
      obtain ⟨q', hq'⟩ := exists_other hB'.1 p'
      have e0 := claim _ hc _ B' hB' hE' p' rfl
      have e1 := claim _ hc _ B' hB' hE' q' rfl
      have hsum := weight_two χ hB'.1 hq'.symm
      rw [e0, e1, hg'] at hsum
      have hpos : (0 : ℚ) < 1 + (B'.genus q' : ℚ) := by positivity
      have : (1 + (B'.genus q' : ℚ)) * χ.weight B' p' = 0 := by
        push_cast at hsum ⊢
        linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
    rw [claim _ hc _ B hB hE p rfl, hγ, mul_zero]
  · have hc : ∀ (B : StableGraph g n), TwoV B → B.edges = 2 → ∀ p,
        B.genus p = 1 → markingCount B.marking p = 0 → χ.weight B p = 0 :=
      fun B hB hE p hgp hmp => absurd ⟨B, p, hB, hE, hgp, hmp⟩ hex
    rw [claim _ hc _ B hB hE p rfl, mul_zero]

private lemma many_edges (χ : UniversalStability g n 0)
    (agree : ∀ G : StableGraph g n, IsDeterminingGraph G → ∀ v, χ.weight G v = 0)
    {B : StableGraph g n} (hB : TwoV B) {s : ℕ} (hE : B.edges = s + 1)
    (p : Fin B.vertices) : χ.weight B p = 0 := by
  obtain rfl | rfl | hs : s = 0 ∨ s = 1 ∨ 2 ≤ s := by omega
  · exact agree B ⟨hB.1, hB.2, Or.inl (by omega)⟩ p
  · exact two_edges χ agree hB (by omega) p
  obtain ⟨q, hqp⟩ := exists_other hB.1 p
  have hsg : s ≤ g := by
    have h1 := B.totalGenus
    rw [sum_two hB.1 B.genus hqp.symm, hE] at h1
    have := hB.1
    omega
  obtain ⟨Z, hZV, hZe, z, hzg, hzm⟩ : ∃ Z : StableGraph g n, TwoV Z ∧ Z.edges = s + 1 ∧
      ∃ z : Fin Z.vertices, Z.genus z = 0 ∧ ∀ i, Z.marking i ≠ z := by
    have ha : 0 < 2 * ((0 : ℕ) : ℤ) - 2 + ((s + 1 : ℕ) : ℤ) +
        markingCount (fun _ : Fin n => (1 : Fin 2)) 0 := by
      push_cast
      have : (0 : ℤ) ≤ markingCount (fun _ : Fin n => (1 : Fin 2)) 0 := by positivity
      omega
    have hb : 0 < 2 * ((g - s : ℕ) : ℤ) - 2 + ((s + 1 : ℕ) : ℤ) +
        markingCount (fun _ : Fin n => (1 : Fin 2)) 1 := by
      have : (0 : ℤ) ≤ markingCount (fun _ : Fin n => (1 : Fin 2)) 1 := by positivity
      push_cast [hsg]
      omega
    exact ⟨twoGraph (s + 1) (by omega) 0 (g - s) (by omega) (fun _ => 1) ha hb,
      twoGraph_twoV _ _ _ _ _ _ _ _, rfl, (0 : Fin 2), rfl, fun _ => by simp [twoGraph]⟩
  have key : ∀ r : Fin B.vertices, χ.weight B r = χ.weight Z z := by
    intro r
    obtain ⟨r', hr'⟩ := exists_other hB.1 r
    have hrr := hr'.symm
    by_cases h0 : B.genus r = 0 ∧ markingCount B.marking r = 0
    · have hnone := (markingCount_eq_zero B.marking r).1 h0.2
      exact twoV_iso χ hB hZV (by rw [hE, hZe]) r z (by rw [h0.1, hzg])
        (fun i => ⟨fun h => absurd h (hnone i), fun h => absurd h (hzm i)⟩)
    · set m : Fin n → Fin 3 := fun j => if B.marking j = r' then 0 else 2 with hm
      have hm0 : ∀ j, m j = 0 ↔ B.marking j = r' := by
        intro j
        by_cases hj : B.marking j = r' <;> simp [hm, hj]
      have hc1 : markingCount m 1 = 0 := by
        refine (markingCount_eq_zero m 1).2 fun j => ?_
        by_cases hj : B.marking j = r' <;> simp [hm, hj]
      have hc2 : markingCount m 2 = markingCount B.marking r := by
        refine markingCount_congr m B.marking 2 r fun j => ?_
        by_cases hj : B.marking j = r'
        · simp [hm, hj, hr']
        · simp [hm, two_elem hB.1 hj hrr, hrr]
      obtain ⟨X, Y, x, y, hX, hXe, hXg, hXm, hY, hYe, -, -, hw⟩ :=
        tri_rel χ hB (by omega) hE hrr 0 (B.genus r) (by simp) m hm0
          (by rw [hc1]; push_cast; omega)
          (by
            rw [hc2]
            by_contra hle
            exact h0 ⟨by omega, by omega⟩)
      rw [hw, two_edges χ agree hY hYe y, add_zero]
      refine twoV_iso χ hX hZV (by rw [hXe, hZe]) x z (by rw [hXg, hzg]) fun i => ?_
      rw [hXm]
      refine ⟨fun h => ?_, fun h => absurd h (hzm i)⟩
      by_cases hj : B.marking i = r' <;> simp [hm, hj] at h
  have hsum := weight_two χ hB.1 hqp.symm
  rw [key p, key q] at hsum
  rw [key p]
  linarith

private lemma twoV_zero (χ : UniversalStability g n 0)
    (agree : ∀ G : StableGraph g n, IsDeterminingGraph G → ∀ v, χ.weight G v = 0)
    {B : StableGraph g n} (hB : TwoV B) (p : Fin B.vertices) : χ.weight B p = 0 := by
  obtain hE | hE | hE | hE : B.edges = 0 ∨ B.edges = 1 ∨ B.edges = 2 ∨ 3 ≤ B.edges := by omega
  · obtain ⟨q, hqp⟩ := exists_other hB.1 p
    exfalso
    rcases (B.connected p q).cases_tail with h' | ⟨c, -, hcq⟩
    · exact hqp h'
    · unfold AdjacentUsing at hcq
      obtain ⟨e, -, -⟩ := hcq
      have := e.isLt
      omega
  · exact agree B ⟨hB.1, hB.2, Or.inl hE⟩ p
  · exact two_edges χ agree hB hE p
  · exact many_edges χ agree hB (s := B.edges - 1) (by omega) p

/-! ### Induction on the number of vertices -/

private lemma exists_step {α : Type*} {R : α → α → Prop} {P : α → Prop} {x y : α}
    (h : Relation.ReflTransGen R x y) (hx : P x) (hy : ¬P y) :
    ∃ u w, R u w ∧ P u ∧ ¬P w := by
  induction h with
  | refl => exact absurd hx hy
  | @tail b c _ hbc ih =>
    by_cases hb : P b
    · exact ⟨b, c, hbc, hb, hy⟩
    · exact ih hb

private lemma merge_zero (χ : UniversalStability g n 0) (G : StableGraph g n)
    (IH : ∀ H : StableGraph g n, H.vertices < G.vertices → ∀ v, χ.weight H v = 0)
    {a b : Fin G.vertices} (hab : a ≠ b)
    (hadj : AdjacentUsing (G.endpoint · 0) (G.endpoint · 1) univ a b)
    (w : Fin G.vertices) (hwa : w ≠ a) (hwb : w ≠ b) : χ.weight G w = 0 := by
  have hq := merge_qgen G hadj
  rw [← qWeight_single χ G _ hq (merge_conn G hadj) w (mergeF_single hwa hwb)]
  refine IH _ ?_ _
  change (qImg G (mergeF a b)).card < G.vertices
  rw [merge_card G hab]
  have := G.nonempty
  omega

private lemma main_zero (χ : UniversalStability g n 0)
    (agree : ∀ G : StableGraph g n, IsDeterminingGraph G → ∀ v, χ.weight G v = 0) :
    ∀ G : StableGraph g n, ∀ v, χ.weight G v = 0 := by
  have key : ∀ N, ∀ G : StableGraph g n, G.vertices = N → ∀ v, χ.weight G v = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro G hGN v
    have IH : ∀ H : StableGraph g n, H.vertices < G.vertices → ∀ v, χ.weight H v = 0 :=
      fun H hH => ih _ (hGN ▸ hH) H rfl
    obtain h1 | h2 | h3 : G.vertices = 1 ∨ G.vertices = 2 ∨ 3 ≤ G.vertices := by
      have := G.nonempty
      omega
    · refine weight_of_others χ G v fun w hw => absurd (Fin.ext ?_) hw
      have := w.isLt
      have := v.isLt
      omega
    · have hq : QGen G id := by
        intro x
        have : (univ.filter fun v => id v = x).card ≤ 1 := by
          refine card_le_one.2 fun u hu w hw => ?_
          exact (mem_filter.1 hu).2.trans (mem_filter.1 hw).2.symm
        omega
      have hc : ∀ u w, id u = id w → Relation.ReflTransGen
          (AdjacentUsing (G.endpoint · 0) (G.endpoint · 1) (qSel G id)) u w := by
        intro u w h
        rw [show u = w from h]
      rw [← qWeight_single χ G id hq hc v fun u h => h]
      refine twoV_zero χ agree ⟨?_, qGraph_loopless G id hq⟩ _
      change (qImg G id).card = 2
      simp [qImg, h2]
    · set x0 : Fin G.vertices := ⟨0, by omega⟩ with hx0
      set x1 : Fin G.vertices := ⟨1, by omega⟩ with hx1
      have hx10 : ¬x1 = x0 := by simp [hx0, hx1, Fin.ext_iff]
      obtain ⟨a, b, hadj, ha, hb⟩ :=
        exists_step (P := fun u => u = x0) (G.connected x0 x1) rfl hx10
      have hab : a ≠ b := fun h => hb (h ▸ ha)
      have hy : ∃ y : Fin G.vertices, y ≠ a ∧ y ≠ b := by
        have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
        by_cases h0 : a.val ≠ 0 ∧ b.val ≠ 0
        · exact ⟨⟨0, by omega⟩, fun h => h0.1 (by rw [← h]), fun h => h0.2 (by rw [← h])⟩
        by_cases h1 : a.val ≠ 1 ∧ b.val ≠ 1
        · exact ⟨⟨1, by omega⟩, fun h => h1.1 (by rw [← h]), fun h => h1.2 (by rw [← h])⟩
        refine ⟨⟨2, by omega⟩, fun h => ?_, fun h => ?_⟩
        · have : a.val = 2 := by rw [← h]
          omega
        · have : b.val = 2 := by rw [← h]
          omega
      obtain ⟨y, hya, hyb⟩ := hy
      obtain ⟨u, w, hadj2, hu, hw⟩ :=
        exists_step (P := fun u => u = a ∨ u = b) (G.connected a y) (Or.inl rfl)
          (fun h => h.elim hya hyb)
      have huw : u ≠ w := fun h => hw (h ▸ hu)
      have hz1 := merge_zero χ G IH hab hadj
      have hz2 := merge_zero χ G IH huw hadj2
      have hall : ∀ x, x ≠ u → χ.weight G x = 0 := by
        intro x hxu
        by_cases hx : x = a ∨ x = b
        · exact hz2 x hxu fun h => hw (h ▸ hx)
        · exact hz1 x (fun h => hx (Or.inl h)) fun h => hx (Or.inr h)
      by_cases hvu : v = u
      · rw [hvu]
        exact weight_of_others χ G u hall
      · exact hall v hvu
  exact fun G => key _ G rfl


end Helpers

/-- **Two-vertex graphs determine universal stability parameters.** Kass–Pagani, Corollary 3.6,
for rational weights, without its restriction to $g \ge 2$ and $n \ge 1$: let $g, n \ge 0$ and
$d \in \mathbb{Q}$, and let $\phi$, $\psi$ be
universal stability parameters of degree $d$ for connected stable $n$-marked graphs of genus $g$
(rational vertex weights summing to $d$ on each graph, invariant under graph isomorphisms, and such
that under a contraction each vertex weighs the sum of the weights of the vertices mapped to it).
If $\phi$ and $\psi$ agree on every graph with two vertices and no loops that has either one edge,
or two edges and a vertex of genus $0$ carrying exactly one marking, then they agree on every
connected stable $n$-marked graph of genus $g$. Kass–Pagani's Corollary 3.6 is the special case
$g \ge 2$, $n \ge 1$. -/
public theorem stability_determined
    (g n : ℕ) (d : ℚ)
    (φ ψ : UniversalStability g n d)
    (agree : ∀ G : StableGraph g n, IsDeterminingGraph G →
      ∀ v, φ.weight G v = ψ.weight G v) :
    ∀ G : StableGraph g n, ∀ v, φ.weight G v = ψ.weight G v := by
  let χ : UniversalStability g n 0 :=
    { weight := fun G v => φ.weight G v - ψ.weight G v
      total := fun G => by rw [Finset.sum_sub_distrib, φ.total, ψ.total, sub_self]
      isomorphism := fun G H e v => by rw [φ.isomorphism G H e v, ψ.isomorphism G H e v]
      contraction := fun G H c w => by
        rw [φ.contraction G H c w, ψ.contraction G H c w, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> simp }
  intro G v
  exact sub_eq_zero.1 (main_zero χ (fun G hG v => sub_eq_zero.2 (agree G hG v)) G v)

end WantedExt.AlgebraicGeometry.UniversalCurveStability
