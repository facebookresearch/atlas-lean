/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellMacroRel
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Encoding sizes of step records

For a well-formed task, `len_forget_step_poly` bounds the encoding of a kind-1 record with twin
names forgotten. It assumes a valid root index, a polynomial bound on table length and explicit
bounds on card suits and values, list lengths, capacities, tags and indices.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal

open List MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding

private theorem len_list_le {β : Type} [BitstringEncoding β] (l : List β) (E : ℕ)
    (h : ∀ x ∈ l, (bitEncode x).length ≤ E) : (bitEncode l).length ≤ l.length * (2 * E + 1) := by
  rw [len_encode_list]
  have := List.sum_le_length_nsmul (l.map fun x => 2 * (bitEncode x).length + 1) (2 * E + 1)
    (by
      simp only [List.mem_map]
      rintro _ ⟨x, hx, rfl⟩
      have := h x hx
      omega)
  simpa only [length_map, smul_eq_mul] using this

private theorem len_nat_le {a K : ℕ} (h : a ≤ K) : (bitEncode a).length ≤ K := by
  rw [BinaryNatEncoding.length_bitEncode]
  exact (Nat.size_le.2 (Nat.lt_two_pow_self)).trans h

private theorem len_forget_card_le {z : Card} {n : ℕ} (hs : z.1 < 4) (hv : z.2 ≤ n) :
    (bitEncode (forgetCard z)).length ≤ n + 5 := by
  rw [BinaryNatEncoding.bitEncode_pair_nat_length]
  have h1 : (z.1 / 2 * 2).size ≤ 2 := Nat.size_le.2 (by omega)
  have h2 : z.2.size ≤ n := (Nat.size_le.2 Nat.lt_two_pow_self).trans hv
  simp only [forgetCard]
  omega

private theorem len_forget_cards_le (l : List Card) (K : ℕ)
    (hc : ∀ z ∈ l, (bitEncode (forgetCard z)).length ≤ K) (hl : l.length ≤ K) :
    (bitEncode (l.map forgetCard)).length ≤ K * (2 * K + 1) := by
  have := len_list_le (l.map forgetCard) K (by
    simp only [List.mem_map]
    rintro _ ⟨z, hz, rfl⟩
    exact hc z hz)
  rw [length_map] at this
  exact this.trans (Nat.mul_le_mul_right _ hl)

private theorem len_forget_state_le (W : State) (K : ℕ)
    (hc : ∀ z ∈ cardsOf W, (bitEncode (forgetCard z)).length ≤ K)
    (hn : (cardsOf W).length ≤ K) (hp : W.1.length ≤ K) :
    (bitEncode ((W.1.map (List.map forgetCard), W.2.map forgetCard) : State)).length ≤
      7 * (K * (2 * K + 1)) + 1 := by
  rw [PolyRaw.length_encode_prod]
  dsimp only
  rw [len_encode_piles, len_encode_cards, ← map_flatten, length_map]
  have hfl : W.1.flatten.length ≤ K := by
    have : (cardsOf W).length = W.1.flatten.length + W.2.length := by
      simp only [cardsOf, length_append]
    omega
  have hcl : W.2.length ≤ K := by
    have : (cardsOf W).length = W.1.flatten.length + W.2.length := by
      simp only [cardsOf, length_append]
    omega
  have hfw : ((W.1.flatten.map forgetCard).map wt).sum ≤ K * (2 * K + 1) := by
    rw [← len_encode_cards]
    exact len_forget_cards_le _ K
      (fun z hz => hc z (by simp only [cardsOf, mem_append]; exact .inl hz)) hfl
  have hcw : ((W.2.map forgetCard).map wt).sum ≤ K * (2 * K + 1) := by
    rw [← len_encode_cards]
    exact len_forget_cards_le _ K
      (fun z hz => hc z (by simp only [cardsOf, mem_append]; exact .inr hz)) hcl
  have : K ≤ K * (2 * K + 1) := Nat.le_mul_of_pos_right K (by omega)
  omega

private theorem len_forget_piles_le (U : List (List Card)) (K : ℕ)
    (hc : ∀ z ∈ U.flatten, (bitEncode (forgetCard z)).length ≤ K)
    (hn : U.flatten.length ≤ K) (hp : U.length ≤ K) :
    (bitEncode (U.map (List.map forgetCard))).length ≤ 3 * (K * (2 * K + 1)) := by
  rw [len_encode_piles, ← map_flatten, length_map]
  have hfw : ((U.flatten.map forgetCard).map wt).sum ≤ K * (2 * K + 1) := by
    rw [← len_encode_cards]
    exact len_forget_cards_le _ K hc hn
  have : K ≤ K * (2 * K + 1) := Nat.le_mul_of_pos_right K (by omega)
  omega

private theorem len_forget_node_le (r : MNode) (K : ℕ) (hK : 5 ≤ K)
    (hc : ∀ z ∈ nodeCards r, (bitEncode (forgetCard z)).length ≤ K)
    (h1 : (ndChunk r).length ≤ K) (h2 : (cardsOf (ndScratch r)).length ≤ K)
    (h3 : (ndScratch r).1.length ≤ K) (h4 : (cardsOf (ndNext r)).length ≤ K)
    (h5 : (ndNext r).1.length ≤ K) (hq : ndWidth r ≤ K) (hcc : ndCells r ≤ K)
    (ht : ndTag r ≤ K) (ha : ndChild r ≤ K) (hd : ndChild' r ≤ K) (hs : ndStation r ≤ K)
    (hx : ndCut r ≤ K) :
    (bitEncode (mapNode forgetCard r)).length ≤ 72 * (K * (2 * K + 1)) := by
  obtain ⟨⟨C, W, q, c⟩, ⟨t, a, d, lp, sp, W'⟩⟩ := r
  simp only [nodeCards, ndChunk, ndScratch, ndNext, mem_append] at hc
  simp only [ndChunk, ndScratch, ndNext, ndWidth, ndCells, ndTag, ndChild, ndChild', ndStation,
    ndCut] at h1 h2 h3 h4 h5 hq hcc ht ha hd hs hx
  simp only [mapNode, ndChunk, ndScratch, ndNext, ndWidth, ndCells, ndTag, ndChild, ndChild',
    ndStation, ndCut, PolyRaw.length_encode_prod]
  have eC := len_forget_cards_le C K (fun z hz => hc z (by simp [hz])) h1
  have eW := len_forget_state_le W K (fun z hz => hc z (by
    simp only [cardsOf, mem_append] at hz; rcases hz with hz | hz <;> simp [hz])) h2 h3
  have eW' := len_forget_state_le W' K (fun z hz => hc z (by
    simp only [cardsOf, mem_append] at hz; rcases hz with hz | hz <;> simp [hz])) h4 h5
  simp only [PolyRaw.length_encode_prod] at eW eW'
  have nq := len_nat_le hq
  have nc := len_nat_le hcc
  have nt := len_nat_le ht
  have na := len_nat_le ha
  have nd := len_nat_le hd
  have nl := len_nat_le hs
  have nx := len_nat_le hx
  have : K ≤ K * (2 * K + 1) := Nat.le_mul_of_pos_right K (by omega)
  omega

private theorem step_arith (K m s k r p q u : ℕ) (hK : 5 ≤ K) (hm : m ≤ K)
    (hs : s ≤ m * (2 * (72 * (K * (2 * K + 1))) + 1)) (hk : k ≤ K) (hr : r ≤ K)
    (hp : p ≤ K * (2 * K + 1)) (hq : q ≤ K * (2 * K + 1)) (hu : u ≤ 3 * (K * (2 * K + 1))) :
    2 * k + 1 + (2 * s + 1 + (2 * r + 1 + (2 * p + 1 + (2 * q + 1 + u)))) ≤ 1000 * K ^ 3 := by
  obtain ⟨A, hA⟩ : ∃ A, A = K * (2 * K + 1) := ⟨_, rfl⟩
  rw [← hA] at hs hp hq hu
  have h4 : K ≤ A := by rw [hA]; exact Nat.le_mul_of_pos_right K (by omega)
  have h6 : 5 ≤ A := by omega
  have h1 : s ≤ K * (145 * A) := hs.trans (Nat.mul_le_mul hm (by omega))
  have h2 : K * (145 * A) = 145 * (K * A) := by ring
  have h3 : K * A ≤ 3 * K ^ 3 := by
    rw [hA]
    calc K * (K * (2 * K + 1)) ≤ K * (K * (3 * K)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = 3 * K ^ 3 := by ring
  have h5 : A ≤ K * A := Nat.le_mul_of_pos_left A (by omega)
  have h7 : 125 ≤ K ^ 3 := (Nat.pow_le_pow_left hK 3).trans' (by norm_num)
  omega

/- For a well-formed task, a kind-1 record with an in-range root, polynomially many nodes and
the stated bounds on cards, lists and numbers has polynomial size after forgetting twins. -/
theorem len_forget_step_poly (D : Polynomial ℕ) : ∃ B : Polynomial ℕ, ∀ (i : FreeCellInstance)
    (e : MStep), WellFormed i → stKind e = 1 → stRoot e < (stNodes e).length →
    (stNodes e).length ≤ D.eval i.1 → (∀ z ∈ stepCards e, z.1 < 4 ∧ z.2 ≤ i.1) →
    (stP e).length ≤ 4 * i.1 → (stQ e).length ≤ 4 * i.1 → (stU e).length ≤ 4 * i.1 →
    (stU e).flatten.length ≤ 4 * i.1 →
    (∀ r ∈ stNodes e, (ndChunk r).length ≤ 4 * i.1 ∧ (cardsOf (ndScratch r)).length ≤ 4 * i.1 ∧
      (ndScratch r).1.length ≤ 4 * i.1 ∧ (cardsOf (ndNext r)).length ≤ 4 * i.1 ∧
      (ndNext r).1.length ≤ 4 * i.1 ∧ ndWidth r ≤ 4 * i.1 ∧ ndCells r ≤ 4 * i.1 ∧
      ndTag r ≤ 3 ∧ ndChild r ≤ (stNodes e).length ∧ ndChild' r ≤ (stNodes e).length ∧
      ndStation r ≤ 4 * i.1 ∧ ndCut r ≤ 4 * i.1) →
    (bitEncode (mapStep forgetCard e)).length ≤ B.eval (bitEncode i).length := by
  refine ⟨1000 * (4 * Polynomial.X + D + 5) ^ 3,
    fun i e hw hk hr hnd hcards hP hQ hU hUf hnodes => ?_⟩
  have hnN : i.1 ≤ (bitEncode i).length := suit_le_encode hw
  have hDN : D.eval i.1 ≤ D.eval (bitEncode i).length := TM2Composition.eval_mono D hnN
  obtain ⟨K, hK⟩ : ∃ K, K = 4 * i.1 + D.eval i.1 + 5 := ⟨_, rfl⟩
  have hK5 : 5 ≤ K := by omega
  have hcard : ∀ z ∈ stepCards e, (bitEncode (forgetCard z)).length ≤ K := fun z hz =>
    (len_forget_card_le (hcards z hz).1 (hcards z hz).2).trans (by omega)
  have hmem : ∀ r ∈ stNodes e, ∀ z ∈ nodeCards r, z ∈ stepCards e := fun r hr z hz => by
    simp only [stepCards, mem_append, mem_flatMap]
    exact .inl (.inl (.inl ⟨r, hr, hz⟩))
  have hnode : ∀ r ∈ stNodes e, (bitEncode (mapNode forgetCard r)).length ≤
      72 * (K * (2 * K + 1)) := by
    intro r hr
    obtain ⟨h1, h2, h3, h4, h5, hq, hc, ht, ha, hd, hs, hx⟩ := hnodes r hr
    exact len_forget_node_le r K hK5 (fun z hz => hcard z (hmem r hr z hz)) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  have hns := len_list_le ((stNodes e).map (mapNode forgetCard)) _ (by
    simp only [List.mem_map]
    rintro _ ⟨r, hr, rfl⟩
    exact hnode r hr)
  rw [length_map] at hns
  have eP := len_forget_cards_le (stP e) K (fun z hz => hcard z (by
    simp only [stepCards, mem_append]; exact .inl (.inl (.inr hz)))) (by omega)
  have eQ := len_forget_cards_le (stQ e) K (fun z hz => hcard z (by
    simp only [stepCards, mem_append]; exact .inl (.inr hz))) (by omega)
  have eU := len_forget_piles_le (stU e) K (fun z hz => hcard z (by
    simp only [stepCards, mem_append]; exact .inr hz)) (by omega) (by omega)
  have nk := len_nat_le (show stKind e ≤ K by omega)
  have nr := len_nat_le (show stRoot e ≤ K by omega)
  have hlen : (stNodes e).length ≤ K := by omega
  have hKN : K ≤ 4 * (bitEncode i).length + D.eval (bitEncode i).length + 5 := by omega
  have hev : (1000 * (4 * Polynomial.X + D + 5) ^ 3 : Polynomial ℕ).eval (bitEncode i).length =
      1000 * (4 * (bitEncode i).length + D.eval (bitEncode i).length + 5) ^ 3 := by simp
  have hexp : (bitEncode (mapStep forgetCard e)).length =
      2 * (bitEncode (stKind e)).length + 1 +
        (2 * (bitEncode ((stNodes e).map (mapNode forgetCard))).length + 1 +
          (2 * (bitEncode (stRoot e)).length + 1 +
            (2 * (bitEncode ((stP e).map forgetCard)).length + 1 +
              (2 * (bitEncode ((stQ e).map forgetCard)).length + 1 +
                (bitEncode ((stU e).map (List.map forgetCard))).length)))) := by
    simp only [mapStep, PolyRaw.length_encode_prod]
  rw [hev, hexp]
  refine (step_arith K (stNodes e).length _ _ _ _ _ _ hK5 hlen hns nk nr eP eQ eU).trans ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hKN 3)

end MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal
