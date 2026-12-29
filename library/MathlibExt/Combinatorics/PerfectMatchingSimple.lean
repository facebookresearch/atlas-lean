/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PerfectMatchingExchange
public import Mathlib.Analysis.SpecialFunctions.Exp
import MathlibExt.Probability.Combinatorics.LopsidedLocalLemma

/-!
# Simple multigraphs among perfect matchings of half-edges

Let `v : H → V` send each half-edge to its vertex. A perfect matching of `H` gives a multigraph on
`V`; it is simple (`SimplePairing`) if it has no loop and no multiple edge. Let `F` be a union of
pairs of a matching `σ₀` whose pairs outside `F` form no loop and no multiple edge. Under a
numerical condition, a proportion bounded below of the matchings that contain these pairs is simple
(`exp_mul_card_le_card_simple`). The proof applies the lopsided local lemma to the events that two
given half-edges are paired, or four given half-edges in two given pairs: by an exchange of
partners, such an event is negatively dependent on the events with disjoint half-edges.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

open Finset MathlibExt.Probability.Combinatorics

section Matchings

variable {H : Type*} [Fintype H] [DecidableEq H]

-- Switching: if `P` survives the exchange of the partner of `h` for any element of `K`, then
-- fixing the partner of `h` divides the count of `P` by at least `#K`.
private theorem card_mul_le_of_switch {σ₀ : Pairing H} {F : Finset H} (hF : Pairing.Closed σ₀ F)
    (P : Pairing H → Prop) [DecidablePred P] {h h' : H} (hh' : h' ∈ F) {K : Finset H}
    (hKF : K ⊆ F) (hKh : h ∉ K)
    (hP : ∀ σ, P σ → σ.1 h = h' → ∀ k ∈ K, P (σ.conj h' k)) :
    #((Pairing.agree σ₀ F).filter fun σ => σ.1 h = h' ∧ P σ) * #K ≤
      #((Pairing.agree σ₀ F).filter P) := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun p => p.1.conj h' p.2) ?_ ?_
  · intro p hp
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter] at hp ⊢
    exact ⟨Pairing.conj_mem_agree hF hp.1.1 hh' (hKF hp.2), hP _ hp.1.2.2 hp.1.2.1 _ hp.2⟩
  · intro p hp p' hp' he
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter] at hp hp'
    have h1 : ∀ r : Pairing H × H, r.1.1 h = h' → r.2 ∈ K → (r.1.conj h' r.2).1 h = r.2 := by
      intro r hr hr'
      rw [← hr]
      exact Pairing.conj_partner _ fun e => hKh (e ▸ hr')
    simp only at he
    have h2 : p.2 = p'.2 := by
      rw [← h1 p hp.1.2.1 hp.2, he, h1 p' hp'.1.2.1 hp'.2]
    refine Prod.ext ?_ h2
    have h3 := congrArg (fun σ : Pairing H => σ.conj h' p.2) he
    simp only [Pairing.conj_conj] at h3
    rw [h3, h2, Pairing.conj_conj]

-- The two kinds of event to avoid: a prescribed pair, and two prescribed pairs.
private abbrev PairEvent (H : Type*) : Type _ := (H × H) ⊕ (H × H × H × H)

-- Occurrence of a `PairEvent`.
private def PairEvent.Occurs : PairEvent H → Pairing H → Prop
  | .inl e, σ => σ.1 e.1 = e.2
  | .inr e, σ => σ.1 e.1 = e.2.1 ∧ σ.1 e.2.2.1 = e.2.2.2

private instance PairEvent.instDecidablePredOccurs (e : PairEvent H) :
    DecidablePred e.Occurs := fun σ => by
  cases e <;> unfold PairEvent.Occurs <;> infer_instance

-- The half-edges of a `PairEvent`.
private def PairEvent.support : PairEvent H → Finset H
  | .inl e => {e.1, e.2}
  | .inr e => {e.1, e.2.1, e.2.2.1, e.2.2.2}

omit [Fintype H] in
private theorem PairEvent.not_occurs_conj {e : PairEvent H} {σ : Pairing H} {h k : H} (hk : k ≠ h)
    (h1 : h ∉ e.support) (h2 : σ.1 h ∉ e.support) (h3 : ¬ e.Occurs σ) :
    ¬ e.Occurs (σ.conj (σ.1 h) k) := by
  intro h4
  apply h3
  have key : ∀ g g', g ∈ e.support → g' ∈ e.support → (σ.conj (σ.1 h) k).1 g = g' →
      σ.1 g = g' := by
    intro g g' hg hg' hgg
    rw [← hgg]
    refine (Pairing.conj_apply_of_ne σ hk ?_ ?_ ?_ ?_).symm
    · rintro rfl; exact h1 hg
    · rintro rfl; exact h2 hg
    · rw [hgg]; rintro rfl; exact h1 hg'
    · rw [hgg]; rintro rfl; exact h2 hg'
  cases e with
  | inl e => exact key _ _ (by simp [PairEvent.support]) (by simp [PairEvent.support]) h4
  | inr e =>
    exact ⟨key _ _ (by simp [PairEvent.support]) (by simp [PairEvent.support]) h4.1,
      key _ _ (by simp [PairEvent.support]) (by simp [PairEvent.support]) h4.2⟩

-- The weight of a `PairEvent` among the matchings of `X` half-edges.
private noncomputable def PairEvent.weight (X : ℝ) : PairEvent H → ℝ
  | .inl _ => 1 / (X - 1)
  | .inr _ => 1 / ((X - 1) * (X - 3))

-- The events that involve only half-edges of `F`, in the shape used below.
private def PairEvent.Admissible (F : Finset H) : PairEvent H → Prop
  | .inl e => e.1 ∈ F ∧ e.2 ∈ F ∧ e.1 ≠ e.2
  | .inr e => e.1 ∈ F ∧ e.2.1 ∈ F ∧ e.2.2.1 ∈ F ∧ e.2.2.2 ∈ F ∧ e.1 ≠ e.2.2.1 ∧ e.2.1 ≠ e.2.2.1

-- Negative dependence of the pair events.
private theorem PairEvent.card_occurs_le {σ₀ : Pairing H} {F : Finset H} (hF : Pairing.Closed σ₀ F)
    (hX : 3 < #F) (e : PairEvent H) (he : e.Admissible F) (J : Finset (PairEvent H))
    (hJ : ∀ j ∈ J, ¬ ¬ Disjoint e.support j.support) :
    (#(((Pairing.agree σ₀ F).filter fun σ => ∀ j ∈ J, ¬ j.Occurs σ).filter e.Occurs) : ℝ) ≤
      e.weight #F * #((Pairing.agree σ₀ F).filter fun σ => ∀ j ∈ J, ¬ j.Occurs σ) := by
  have hJ' : ∀ j ∈ J, ∀ g ∈ e.support, g ∉ j.support := fun j hj g hg =>
    disjoint_left.1 (not_not.1 (hJ j hj)) hg
  have hX' : (3 : ℝ) < #F := by exact_mod_cast hX
  have hconj : ∀ h h', h ∈ e.support → h' ∈ e.support → ∀ σ : Pairing H,
      (∀ j ∈ J, ¬ j.Occurs σ) → σ.1 h = h' → ∀ k, k ≠ h →
        ∀ j ∈ J, ¬ j.Occurs (σ.conj h' k) := by
    rintro h h' hh hh' σ hσ rfl k hk j hj
    exact PairEvent.not_occurs_conj hk (hJ' j hj _ hh) (hJ' j hj _ hh') (hσ j hj)
  have hone : ∀ h h', h ∈ e.support → h' ∈ e.support → h ∈ F → h' ∈ F →
      (#((Pairing.agree σ₀ F).filter fun σ => σ.1 h = h' ∧ ∀ j ∈ J, ¬ j.Occurs σ) : ℝ) *
        ((#F : ℝ) - 1) ≤ #((Pairing.agree σ₀ F).filter fun σ => ∀ j ∈ J, ¬ j.Occurs σ) := by
    intro h h' hh hh' hhF hhF'
    have h1 := card_mul_le_of_switch hF (fun σ => ∀ j ∈ J, ¬ j.Occurs σ) (h := h) (h' := h') hhF'
      (K := F.erase h) (erase_subset _ _) (notMem_erase _ _)
      (fun σ hσ he k hk => hconj h h' hh hh' σ hσ he k (ne_of_mem_erase hk))
    rw [card_erase_of_mem hhF] at h1
    have h2 : ((#F - 1 : ℕ) : ℝ) = (#F : ℝ) - 1 := Nat.cast_pred (card_pos.2 ⟨h, hhF⟩)
    rw [← h2]
    exact_mod_cast h1
  cases e with
  | inl e =>
    obtain ⟨h, h'⟩ := e
    have h1 := hone h h' (by simp [PairEvent.support]) (by simp [PairEvent.support]) he.1 he.2.1
    have h2 : ((Pairing.agree σ₀ F).filter fun σ => ∀ j ∈ J, ¬ j.Occurs σ).filter
        (PairEvent.Occurs (.inl (h, h'))) =
        (Pairing.agree σ₀ F).filter fun σ => σ.1 h = h' ∧ ∀ j ∈ J, ¬ j.Occurs σ := by
      ext σ
      rw [mem_filter, mem_filter, mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
    rw [h2, PairEvent.weight, one_div, ← div_eq_inv_mul, le_div_iff₀ (by linarith)]
    exact h1
  | inr e =>
    obtain ⟨a, a', b, b'⟩ := e
    obtain ⟨ha, ha', hb, hb', hab, ha'b⟩ := he
    simp only at ha ha' hb hb' hab ha'b
    have h1 := hone b b' (by simp [PairEvent.support]) (by simp [PairEvent.support]) hb hb'
    have h2 := card_mul_le_of_switch hF (fun σ => σ.1 b = b' ∧ ∀ j ∈ J, ¬ j.Occurs σ) (h := a)
      (h' := a') ha' (K := F \ {a, b, b'}) sdiff_subset (by simp) (by
        rintro σ ⟨hσb, hσ⟩ hσa k hk
        simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hk
        refine ⟨?_, hconj a a' (by simp [PairEvent.support]) (by simp [PairEvent.support]) σ hσ
          hσa k hk.2.1⟩
        have h3 : b' ≠ a' := by
          rw [← hσa, ← hσb]; exact fun e => hab (σ.1.injective e.symm)
        rw [Pairing.conj_apply, Equiv.swap_apply_of_ne_of_ne ha'b.symm (Ne.symm hk.2.2.1), hσb,
          Equiv.swap_apply_of_ne_of_ne h3 (Ne.symm hk.2.2.2)])
    have h3 : (#F : ℝ) - 3 ≤ #(F \ {a, b, b'}) := by
      have h4 : #F ≤ #(F \ {a, b, b'}) + #({a, b, b'} : Finset H) :=
        card_le_card_sdiff_add_card
      have h5 : #({a, b, b'} : Finset H) ≤ 3 := card_le_three
      have : #F ≤ #(F \ {a, b, b'}) + 3 := h4.trans (Nat.add_le_add_left h5 _)
      have : (#F : ℝ) ≤ #(F \ {a, b, b'}) + 3 := by exact_mod_cast this
      linarith
    have h4 : ((Pairing.agree σ₀ F).filter fun σ => ∀ j ∈ J, ¬ j.Occurs σ).filter
        (PairEvent.Occurs (.inr (a, a', b, b'))) =
        (Pairing.agree σ₀ F).filter fun σ => σ.1 a = a' ∧ σ.1 b = b' ∧
          ∀ j ∈ J, ¬ j.Occurs σ := by
      ext σ
      rw [mem_filter, mem_filter, mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2.1, h.2.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2.2⟩, h.2.1, h.2.2.1⟩⟩
    rw [h4, PairEvent.weight, one_div, ← div_eq_inv_mul, le_div_iff₀ (by nlinarith)]
    set N := #((Pairing.agree σ₀ F).filter fun σ => σ.1 a = a' ∧ σ.1 b = b' ∧
          ∀ j ∈ J, ¬ j.Occurs σ) with hN
    have h5 : (N : ℝ) * ((#F : ℝ) - 3) ≤
        #((Pairing.agree σ₀ F).filter fun σ => σ.1 b = b' ∧ ∀ j ∈ J, ¬ j.Occurs σ) :=
      (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)).trans (by exact_mod_cast h2)
    calc (N : ℝ) * (((#F : ℝ) - 1) * (#F - 3)) = N * ((#F : ℝ) - 3) * (#F - 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by linarith)
      _ ≤ _ := h1

end Matchings

/-! ### A positive proportion of the matchings is simple -/

section Simple

variable {H V : Type*} [Fintype H] [DecidableEq H] [DecidableEq V] (v : H → V)

/-- The multigraph of the matching `σ`, where `v` sends each half-edge to its vertex, is simple: the
two half-edges of a pair are at different vertices (no loop), and two different half-edges at one
vertex have partners at different vertices (no multiple edge). -/
def SimplePairing (σ : Pairing H) : Prop :=
  (∀ h, v h ≠ v (σ.1 h)) ∧ ∀ h g, h ≠ g → v h = v g → v (σ.1 h) ≠ v (σ.1 g)

/-- Every half-edge outside `F` is at another vertex than its partner in `σ₀`, and two different
half-edges outside `F` at one vertex have partners at different vertices, where `v` sends each
half-edge to its vertex. If `F` is a union of pairs of `σ₀` (`Pairing.Closed`), this says that the
pairs of `σ₀` outside `F` form no loop and no multiple edge. In general some of these partners may
be in `F`. -/
def SimpleOff (σ₀ : Pairing H) (F : Finset H) : Prop :=
  (∀ h, h ∉ F → v h ≠ v (σ₀.1 h)) ∧
    ∀ h g, h ∉ F → g ∉ F → h ≠ g → v h = v g → v (σ₀.1 h) ≠ v (σ₀.1 g)

/-- The ordered pairs of half-edges of `F` at a common vertex, equal half-edges included. -/
def samePairs (F : Finset H) : Finset (H × H) := (F ×ˢ F).filter fun e => v e.1 = v e.2

/-- The ordered pairs `(h, h')` of half-edges of `F` such that some half-edge outside `F` is at the
vertex of `h` and its partner in `σ₀` is at the vertex of `h'`. If `F` is a union of pairs of `σ₀`
(`Pairing.Closed`), this says that a pair of `σ₀` outside `F` joins the vertices of `h` and `h'`. -/
def joinedPairs (σ₀ : Pairing H) (F : Finset H) : Finset (H × H) :=
  (F ×ˢ F).filter fun e => ∃ g, g ∉ F ∧ v g = v e.1 ∧ v (σ₀.1 g) = v e.2

-- The events to avoid: a pair of `F` in `samePairs` or `joinedPairs`, and two pairs with the
-- same ends.
private def simpleEvents (σ₀ : Pairing H) (F : Finset H) : Finset (PairEvent H) :=
  ((samePairs v F ∪ joinedPairs v σ₀ F).filter fun e => e.1 ≠ e.2).disjSum
    ((F ×ˢ F ×ˢ F ×ˢ F).filter fun e =>
      e.1 ≠ e.2.2.1 ∧ e.2.1 ≠ e.2.2.1 ∧ v e.1 = v e.2.2.1 ∧ v e.2.1 = v e.2.2.2)

private theorem simplePairing_of_mem_avoid {σ₀ : Pairing H} {F : Finset H}
    (hF : Pairing.Closed σ₀ F) (h₀ : SimpleOff v σ₀ F) {σ : Pairing H}
    (hσ : σ ∈ (Pairing.agree σ₀ F).filter fun σ => ∀ j ∈ simpleEvents v σ₀ F, ¬ j.Occurs σ) :
    SimplePairing v σ := by
  rw [mem_filter] at hσ
  obtain ⟨hσ, hav⟩ := hσ
  have hag := Pairing.mem_agree.1 hσ
  have hcl := hF.of_agree hσ
  have h1 : ∀ h ∈ F, v h ≠ v (σ.1 h) := by
    intro h hh he
    refine hav (.inl (h, σ.1 h)) ?_ rfl
    rw [simpleEvents, inl_mem_disjSum, mem_filter, mem_union]
    exact ⟨Or.inl (mem_filter.2 ⟨mem_product.2 ⟨hh, hcl h hh⟩, he⟩), (σ.2 h).1.symm⟩
  have h2 : ∀ h ∈ F, ∀ g ∉ F, v h = v g → v (σ.1 h) ≠ v (σ.1 g) := by
    intro h hh g hg he he'
    refine hav (.inl (h, σ.1 h)) ?_ rfl
    rw [simpleEvents, inl_mem_disjSum, mem_filter, mem_union]
    refine ⟨Or.inr (mem_filter.2 ⟨mem_product.2 ⟨hh, hcl h hh⟩, g, hg, he.symm, ?_⟩),
      (σ.2 h).1.symm⟩
    rw [← hag g hg]; exact he'.symm
  refine ⟨fun h => ?_, fun h g hne he he' => ?_⟩
  · by_cases hh : h ∈ F
    · exact h1 h hh
    · rw [hag h hh]; exact h₀.1 h hh
  · by_cases hh : h ∈ F
    · by_cases hg : g ∈ F
      · by_cases hhg : σ.1 h = g
        · exact h1 h hh (by rw [hhg, he])
        · refine hav (.inr (h, σ.1 h, g, σ.1 g)) ?_ ⟨rfl, rfl⟩
          rw [simpleEvents, inr_mem_disjSum, mem_filter]
          exact ⟨mem_product.2 ⟨hh, mem_product.2 ⟨hcl h hh, mem_product.2 ⟨hg, hcl g hg⟩⟩⟩,
            hne, hhg, he, he'⟩
      · exact h2 h hh g hg he he'
    · by_cases hg : g ∈ F
      · exact h2 g hg h hh he.symm he'.symm
      · rw [hag h hh, hag g hg] at he'
        exact h₀.2 h g hh hg hne he he'

omit [Fintype H] in
private theorem card_simpleEvents_inr_le (F : Finset H) :
    #((F ×ˢ F ×ˢ F ×ˢ F).filter fun e : H × H × H × H =>
      e.1 ≠ e.2.2.1 ∧ e.2.1 ≠ e.2.2.1 ∧ v e.1 = v e.2.2.1 ∧ v e.2.1 = v e.2.2.2) ≤
      #(samePairs v F) ^ 2 := by
  rw [sq, ← card_product]
  refine card_le_card_of_injOn (fun e => ((e.1, e.2.2.1), (e.2.1, e.2.2.2))) ?_ ?_
  · intro e he
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq, samePairs, coe_product,
      Set.mem_prod] at he ⊢
    tauto
  · rintro ⟨a, a', b, b'⟩ - ⟨c, c', d, d'⟩ - he
    simp only [Prod.mk.injEq] at he ⊢
    tauto

private theorem card_filter_mul {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P]
    (c : ℝ) : (#(s.filter P) : ℝ) * c = ∑ e ∈ s, if P e then c else 0 := by
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]

private theorem sum_biUnion_le_sum_sum {α γ : Type*} [DecidableEq γ]
    (s : Finset α) (t : α → Finset γ) {f : γ → ℝ} (hf : ∀ c, 0 ≤ f c) :
    ∑ c ∈ s.biUnion t, f c ≤ ∑ a ∈ s, ∑ c ∈ t a, f c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have h1 := sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h2 : 0 ≤ ∑ c ∈ t a ∩ s.biUnion t, f c := sum_nonneg fun c _ => hf c
    linarith

-- The weight of the events that involve a given half-edge.
private theorem sum_weight_mem_le {σ₀ : Pairing H} {F : Finset H} (hX : 3 < #F) {Δ B S : ℝ}
    (hΔ : ∀ i, (#(F.filter fun h => v h = i) : ℝ) ≤ Δ) (hB : (#(joinedPairs v σ₀ F) : ℝ) ≤ B)
    (hS : (#(samePairs v F) : ℝ) ≤ S) (g : H) :
    ∑ e ∈ simpleEvents v σ₀ F with g ∈ e.support, e.weight #F ≤
      2 * (Δ + B) / ((#F : ℝ) - 1) + 4 * (Δ * S) / (((#F : ℝ) - 1) * (#F - 3)) := by
  have hX' : (3 : ℝ) < #F := by exact_mod_cast hX
  have hΔ0 : 0 ≤ Δ := (Nat.cast_nonneg _).trans (hΔ (v g))
  set I₁ := (samePairs v F ∪ joinedPairs v σ₀ F).filter fun e => e.1 ≠ e.2 with hI₁
  set I₂ := (F ×ˢ F ×ˢ F ×ˢ F).filter fun e : H × H × H × H =>
      e.1 ≠ e.2.2.1 ∧ e.2.1 ≠ e.2.2.1 ∧ v e.1 = v e.2.2.1 ∧ v e.2.1 = v e.2.2.2 with hI₂
  have h1 : ∑ e ∈ simpleEvents v σ₀ F with g ∈ e.support, e.weight #F =
      #(I₁.filter fun e => g = e.1 ∨ g = e.2) * (1 / ((#F : ℝ) - 1)) +
        #(I₂.filter fun e => g = e.1 ∨ g = e.2.1 ∨ g = e.2.2.1 ∨ g = e.2.2.2) *
          (1 / (((#F : ℝ) - 1) * (#F - 3))) := by
    rw [sum_filter, simpleEvents, sum_disjSum, card_filter_mul, card_filter_mul]
    congr 1
    · exact sum_congr rfl fun e _ => by simp [PairEvent.support, PairEvent.weight]
    · exact sum_congr rfl fun e _ => by simp [PairEvent.support, PairEvent.weight]
  have h2 : (#(I₁.filter fun e => g = e.1 ∨ g = e.2) : ℝ) ≤ 2 * (Δ + B) := by
    have h3 : I₁.filter (fun e => g = e.1 ∨ g = e.2) ⊆
        (((samePairs v F).filter fun e => g = e.1) ∪ joinedPairs v σ₀ F) ∪
          (((samePairs v F).filter fun e => g = e.2) ∪ joinedPairs v σ₀ F) := by
      intro e he
      simp only [hI₁, mem_filter, mem_union] at he ⊢
      tauto
    have h4 : (#((samePairs v F).filter fun e => g = e.1) : ℝ) ≤ Δ := by
      refine (Nat.cast_le.2 ?_).trans (hΔ (v g))
      refine card_le_card_of_injOn (fun e => e.2) ?_ ?_
      · intro e he
        simp only [samePairs, coe_filter, mem_filter, mem_product, Set.mem_ofPred_eq] at he ⊢
        exact ⟨he.1.1.2, by rw [he.2, he.1.2]⟩
      · intro e he e' he' hee
        simp only [coe_filter, Set.mem_ofPred_eq] at he he'
        exact Prod.ext (he.2.symm.trans he'.2) hee
    have h5 : (#((samePairs v F).filter fun e => g = e.2) : ℝ) ≤ Δ := by
      refine (Nat.cast_le.2 ?_).trans (hΔ (v g))
      refine card_le_card_of_injOn (fun e => e.1) ?_ ?_
      · intro e he
        simp only [samePairs, coe_filter, mem_filter, mem_product, Set.mem_ofPred_eq] at he ⊢
        exact ⟨he.1.1.1, by rw [he.2, he.1.2]⟩
      · intro e he e' he' hee
        simp only [coe_filter, Set.mem_ofPred_eq] at he he'
        exact Prod.ext hee (he.2.symm.trans he'.2)
    have h6 : (#(I₁.filter fun e => g = e.1 ∨ g = e.2) : ℝ) ≤
        (#((samePairs v F).filter fun e => g = e.1) + #(joinedPairs v σ₀ F)) +
          (#((samePairs v F).filter fun e => g = e.2) + #(joinedPairs v σ₀ F)) := by
      exact_mod_cast (card_le_card h3).trans ((card_union_le _ _).trans
        (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
    linarith
  have h7 : (#(I₂.filter fun e => g = e.1 ∨ g = e.2.1 ∨ g = e.2.2.1 ∨ g = e.2.2.2) : ℝ) ≤
      4 * (Δ * S) := by
    set K := (F.filter fun h => v h = v g) ×ˢ samePairs v F with hK
    have hKc : (#K : ℝ) ≤ Δ * S := by
      rw [hK, card_product, Nat.cast_mul]
      exact mul_le_mul (hΔ _) hS (Nat.cast_nonneg _) hΔ0
    have h8 : #(I₂.filter fun e => g = e.1) ≤ #K := by
      refine card_le_card_of_injOn (fun e => (e.2.2.1, (e.2.1, e.2.2.2))) ?_ ?_
      · rintro ⟨a, a', b, b'⟩ he
        simp only [hI₂, hK, samePairs, coe_filter, mem_filter, mem_product, Set.mem_ofPred_eq,
          coe_product, Set.mem_prod] at he ⊢
        obtain ⟨⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩, rfl⟩ := he
        exact ⟨⟨h3, h7.symm⟩, ⟨h2, h4⟩, h8⟩
      · rintro ⟨a, a', b, b'⟩ he ⟨c, c', d, d'⟩ he' hee
        simp only [coe_filter, Set.mem_ofPred_eq] at he he'
        simp only [Prod.mk.injEq] at hee ⊢
        exact ⟨he.2.symm.trans he'.2, hee.2.1, hee.1, hee.2.2⟩
    have h9 : #(I₂.filter fun e => g = e.2.1) ≤ #K := by
      refine card_le_card_of_injOn (fun e => (e.2.2.2, (e.1, e.2.2.1))) ?_ ?_
      · rintro ⟨a, a', b, b'⟩ he
        simp only [hI₂, hK, samePairs, coe_filter, mem_filter, mem_product, Set.mem_ofPred_eq,
          coe_product, Set.mem_prod] at he ⊢
        obtain ⟨⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩, rfl⟩ := he
        exact ⟨⟨h4, h8.symm⟩, ⟨h1, h3⟩, h7⟩
      · rintro ⟨a, a', b, b'⟩ he ⟨c, c', d, d'⟩ he' hee
        simp only [coe_filter, Set.mem_ofPred_eq] at he he'
        simp only [Prod.mk.injEq] at hee ⊢
        exact ⟨hee.2.1, he.2.symm.trans he'.2, hee.2.2, hee.1⟩
    have h10 : #(I₂.filter fun e => g = e.2.2.1) ≤ #K := by
      refine card_le_card_of_injOn (fun e => (e.1, (e.2.1, e.2.2.2))) ?_ ?_
      · rintro ⟨a, a', b, b'⟩ he
        simp only [hI₂, hK, samePairs, coe_filter, mem_filter, mem_product, Set.mem_ofPred_eq,
          coe_product, Set.mem_prod] at he ⊢
        obtain ⟨⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩, rfl⟩ := he
        exact ⟨⟨h1, h7⟩, ⟨h2, h4⟩, h8⟩
      · rintro ⟨a, a', b, b'⟩ he ⟨c, c', d, d'⟩ he' hee
        simp only [coe_filter, Set.mem_ofPred_eq] at he he'
        simp only [Prod.mk.injEq] at hee ⊢
        exact ⟨hee.1, hee.2.1, he.2.symm.trans he'.2, hee.2.2⟩
    have h11 : #(I₂.filter fun e => g = e.2.2.2) ≤ #K := by
      refine card_le_card_of_injOn (fun e => (e.2.1, (e.1, e.2.2.1))) ?_ ?_
      · rintro ⟨a, a', b, b'⟩ he
        simp only [hI₂, hK, samePairs, coe_filter, mem_filter, mem_product, Set.mem_ofPred_eq,
          coe_product, Set.mem_prod] at he ⊢
        obtain ⟨⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩, rfl⟩ := he
        exact ⟨⟨h2, h8⟩, ⟨h1, h3⟩, h7⟩
      · rintro ⟨a, a', b, b'⟩ he ⟨c, c', d, d'⟩ he' hee
        simp only [coe_filter, Set.mem_ofPred_eq] at he he'
        simp only [Prod.mk.injEq] at hee ⊢
        exact ⟨hee.2.1, hee.1, hee.2.2, he.2.symm.trans he'.2⟩
    have h12 : #(I₂.filter fun e => g = e.1 ∨ g = e.2.1 ∨ g = e.2.2.1 ∨ g = e.2.2.2) ≤
        #K + (#K + (#K + #K)) := by
      rw [filter_or, filter_or, filter_or]
      exact (card_union_le _ _).trans (Nat.add_le_add h8 ((card_union_le _ _).trans
        (Nat.add_le_add h9 ((card_union_le _ _).trans (Nat.add_le_add h10 h11)))))
    have h13 : (#(I₂.filter fun e => g = e.1 ∨ g = e.2.1 ∨ g = e.2.2.1 ∨ g = e.2.2.2) : ℝ) ≤
        #K + (#K + (#K + #K)) := by exact_mod_cast h12
    linarith
  rw [h1, mul_one_div, mul_one_div]
  refine add_le_add (div_le_div_of_nonneg_right h2 (by linarith))
    (div_le_div_of_nonneg_right h7 (by nlinarith))

/-- **A proportion of the matchings bounded below is simple.** Let `v : H → V` send the elements of
a finite type `H` (half-edges) to their vertices. Let `σ₀` be a perfect matching of `H` and `F` a
union of its pairs, with more than four elements, such that the pairs of `σ₀` outside `F` form no
loop and no multiple edge. Let `Δ`, `S` and `B` bound the number of elements of `F` at one vertex,
the number of ordered pairs of elements of `F` at a common vertex (`samePairs`), and the number of
ordered pairs of elements of `F` whose vertices are joined by a pair of `σ₀` outside `F`
(`joinedPairs`). If, with `X = #F`,
`2 (Δ + B) / (X - 1) + 4 Δ S / ((X - 1) (X - 3)) ≤ 1 / 16`, then among the perfect matchings that
agree with `σ₀` outside `F`, a proportion at least
`exp (-4 ((S + B) / (X - 1) + S ^ 2 / ((X - 1) (X - 3))))` lies in `G`, for every set `G` that
contains those of them without loops and multiple edges. -/
theorem exp_mul_card_le_card_simple {σ₀ : Pairing H} {F : Finset H} (hF : Pairing.Closed σ₀ F)
    (h₀ : SimpleOff v σ₀ F) (hX : 4 < #F) {Δ B S : ℝ}
    (hΔ : ∀ i, (#(F.filter fun h => v h = i) : ℝ) ≤ Δ) (hB : (#(joinedPairs v σ₀ F) : ℝ) ≤ B)
    (hS : (#(samePairs v F) : ℝ) ≤ S)
    (hsmall : 2 * (Δ + B) / ((#F : ℝ) - 1) + 4 * (Δ * S) / (((#F : ℝ) - 1) * (#F - 3)) ≤ 1 / 16)
    (G : Finset (Pairing H))
    (hG : ∀ σ ∈ Pairing.agree σ₀ F, SimplePairing v σ → σ ∈ G) :
    Real.exp (-4 * ((S + B) / ((#F : ℝ) - 1) + S ^ 2 / (((#F : ℝ) - 1) * (#F - 3)))) *
      #(Pairing.agree σ₀ F) ≤ #((Pairing.agree σ₀ F).filter fun σ => σ ∈ G) := by
  have hX' : (4 : ℝ) < #F := by exact_mod_cast hX
  have hX1 : (0 : ℝ) < (#F : ℝ) - 1 := by linarith
  have hX3 : (0 : ℝ) < ((#F : ℝ) - 1) * (#F - 3) := mul_pos hX1 (by linarith)
  have hw : ∀ e : PairEvent H, 0 ≤ e.weight (#F : ℝ) := by
    intro e
    cases e <;> simp only [PairEvent.weight] <;> positivity
  have hw' : ∀ e : PairEvent H, e.weight (#F : ℝ) ≤ 1 / 4 := by
    intro e
    have hF5 : (5 : ℝ) ≤ #F := by exact_mod_cast hX
    cases e with
    | inl e => exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    | inr e => exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hsupp : ∀ e : PairEvent H, #e.support ≤ 4 := by
    intro e
    cases e with
    | inl e => exact card_le_two.trans (by norm_num)
    | inr e => exact card_le_four
  have hadm : ∀ e ∈ simpleEvents v σ₀ F, e.Admissible F := by
    intro e he
    cases e with
    | inl e =>
      rw [simpleEvents, inl_mem_disjSum, mem_filter, mem_union] at he
      have h1 : e.1 ∈ F ∧ e.2 ∈ F := by
        rcases he.1 with h | h
        · exact mem_product.1 (mem_filter.1 h).1
        · exact mem_product.1 (mem_filter.1 h).1
      exact ⟨h1.1, h1.2, he.2⟩
    | inr e =>
      rw [simpleEvents, inr_mem_disjSum, mem_filter] at he
      simp only [mem_product] at he
      exact ⟨he.1.1, he.1.2.1, he.1.2.2.1, he.1.2.2.2, he.2.1, he.2.2.1⟩
  have hsum : ∀ i ∈ simpleEvents v σ₀ F,
      ∑ j ∈ simpleEvents v σ₀ F with ¬ Disjoint i.support j.support, j.weight (#F : ℝ) ≤
        1 / 4 := by
    intro i _
    have h1 : (simpleEvents v σ₀ F).filter (fun j => ¬ Disjoint i.support j.support) ⊆
        i.support.biUnion fun g => (simpleEvents v σ₀ F).filter fun j => g ∈ j.support := by
      intro j hj
      rw [mem_filter, not_disjoint_iff] at hj
      obtain ⟨hj, g, hg, hg'⟩ := hj
      exact mem_biUnion.2 ⟨g, hg, mem_filter.2 ⟨hj, hg'⟩⟩
    calc ∑ j ∈ simpleEvents v σ₀ F with ¬ Disjoint i.support j.support, j.weight (#F : ℝ)
        ≤ ∑ j ∈ i.support.biUnion fun g => (simpleEvents v σ₀ F).filter fun j => g ∈ j.support,
            j.weight (#F : ℝ) :=
          sum_le_sum_of_subset_of_nonneg h1 fun j _ _ => hw j
      _ ≤ ∑ g ∈ i.support, ∑ j ∈ simpleEvents v σ₀ F with g ∈ j.support, j.weight (#F : ℝ) :=
          sum_biUnion_le_sum_sum _ _ hw
      _ ≤ ∑ _g ∈ i.support, (1 / 16 : ℝ) :=
          sum_le_sum fun g _ => (sum_weight_mem_le v (by omega) hΔ hB hS g).trans hsmall
      _ = #i.support * (1 / 16 : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 4 * (1 / 16 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
          exact_mod_cast hsupp i
      _ = 1 / 4 := by norm_num
  have h1 := exp_mul_card_le_card_forall_not (A := Pairing.agree σ₀ F) (bad := PairEvent.Occurs)
    (C := fun i j => ¬ Disjoint i.support j.support) (q := fun e => e.weight (#F : ℝ))
    (I := simpleEvents v σ₀ F)
    (fun i hi J _ hJ => by
      convert PairEvent.card_occurs_le hF (by omega) i (hadm i hi) J hJ)
    (fun i _ => hw i) (fun i _ => hw' i) hsum
  have h2 : #((Pairing.agree σ₀ F).filter fun σ => ∀ j ∈ simpleEvents v σ₀ F, ¬ j.Occurs σ) ≤
      #((Pairing.agree σ₀ F).filter fun σ => σ ∈ G) := by
    refine card_le_card fun σ hσ => mem_filter.2 ?_
    have h3 := (mem_filter.1 hσ).1
    exact ⟨h3, hG σ h3 (simplePairing_of_mem_avoid v hF h₀ hσ)⟩
  refine le_trans ?_ (h1.trans (by convert Nat.cast_le (α := ℝ).2 h2))
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg _)
  refine mul_le_mul_of_nonpos_left ?_ (by norm_num)
  rw [simpleEvents, sum_disjSum]
  have h4 : ∑ e ∈ (samePairs v F ∪ joinedPairs v σ₀ F).filter fun e => e.1 ≠ e.2,
      PairEvent.weight (#F : ℝ) (.inl e) ≤ (S + B) / ((#F : ℝ) - 1) := by
    simp only [PairEvent.weight, sum_const, nsmul_eq_mul, mul_one_div]
    refine div_le_div_of_nonneg_right ?_ hX1.le
    have h5 : #((samePairs v F ∪ joinedPairs v σ₀ F).filter fun e => e.1 ≠ e.2) ≤
        #(samePairs v F) + #(joinedPairs v σ₀ F) :=
      (card_le_card (filter_subset _ _)).trans (card_union_le _ _)
    have h6 : (#((samePairs v F ∪ joinedPairs v σ₀ F).filter fun e => e.1 ≠ e.2) : ℝ) ≤
        #(samePairs v F) + #(joinedPairs v σ₀ F) := by exact_mod_cast h5
    linarith
  have h7 : ∑ e ∈ (F ×ˢ F ×ˢ F ×ˢ F).filter (fun e : H × H × H × H =>
      e.1 ≠ e.2.2.1 ∧ e.2.1 ≠ e.2.2.1 ∧ v e.1 = v e.2.2.1 ∧ v e.2.1 = v e.2.2.2),
      PairEvent.weight (#F : ℝ) (.inr e) ≤ S ^ 2 / (((#F : ℝ) - 1) * (#F - 3)) := by
    simp only [PairEvent.weight, sum_const, nsmul_eq_mul, mul_one_div]
    refine div_le_div_of_nonneg_right ?_ hX3.le
    have h8 := card_simpleEvents_inr_le v F
    calc _ ≤ ((#(samePairs v F) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h8
      _ = (#(samePairs v F) : ℝ) ^ 2 := by push_cast; ring
      _ ≤ S ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hS 2
  exact add_le_add h4 h7

end Simple

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted
