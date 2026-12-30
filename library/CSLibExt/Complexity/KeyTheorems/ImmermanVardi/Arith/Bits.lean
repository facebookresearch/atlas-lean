/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Arith.Binary
public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Arith.Input

/-!
# Immerman-Vardi arithmetic: definability of the machine input

On large ordered graphs, the positions of the machine input (counted from its end) are numbers
below `n ^ 3`, so they are named by triples of vertices. Reading the bit at such a position
splits into the three bits of a triple-encoded symbol of the canonical encoding, which is either
an entry of the edge table (located by reflecting a pair of vertices) or a symbol of the
self-delimiting binary expansion of `n`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Arith

open MetaMathlibExt.BitstringEncoding

theorem tupleVal_three_eq_iff {n : ℕ} (w : Fin 3 → Fin n) (x c : ℕ) (hx : x < n) :
    tupleVal w = x + c * (n * n) ↔ (w 0 : ℕ) = x ∧ (w 1 : ℕ) = 0 ∧ (w 2 : ℕ) = c := by
  rw [tupleVal_three]
  constructor
  · intro h
    have e : (w 0 : ℕ) + n * ((w 1 : ℕ) + n * w 2) = x + n * (0 + n * c) :=
      calc (w 0 : ℕ) + n * ((w 1 : ℕ) + n * w 2) = w 0 + n * w 1 + n ^ 2 * w 2 := by ring
        _ = x + c * (n * n) := h
        _ = x + n * (0 + n * c) := by ring
    obtain ⟨h0, h12⟩ := digit_unique (w 0).isLt hx e
    obtain ⟨h1, h2⟩ := digit_unique (w 1).isLt (by omega : 0 < n) h12
    exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩
    rw [h0, h1, h2]
    ring

private theorem compl_mul_add {n p₀ p₁ : ℕ} (h₀ : p₀ < n) (h₁ : p₁ < n) :
    (n - 1 - p₁) * n + (n - 1 - p₀) = n * n - 1 - (p₀ + n * p₁) := by
  obtain ⟨a, ha⟩ : ∃ a, n = p₁ + a + 1 := ⟨n - 1 - p₁, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, n = p₀ + c + 1 := ⟨n - 1 - p₀, by omega⟩
  have e1 : n - 1 - p₁ = a := by omega
  have e2 : n - 1 - p₀ = c := by omega
  have key : n * n = a * n + c + 1 + (p₀ + n * p₁) :=
    calc n * n = (p₁ + a + 1) * n := by rw [← ha]
      _ = p₁ * n + a * n + n := by ring
      _ = p₁ * n + a * n + (p₀ + c + 1) := by rw [← hc]
      _ = a * n + c + 1 + (p₀ + n * p₁) := by ring
  rw [e1, e2]
  omega

theorem cube_bound {n x : ℕ} (h : 64 ≤ n) (hx : x < n) : x + 9 * (n * n) < n ^ 3 := by
  have h1 : 64 * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right _ h
  have h2 : n ≤ n * n := Nat.le_mul_self n
  rw [show n ^ 3 = n * (n * n) by ring]
  omega

theorem inputWord_congr {G G' : OrderedGraph} (hn : G.1 = G'.1)
    (hT : canonTable G = canonTable G') : inputWord G = inputWord G' := by
  unfold inputWord encodedGraph
  rw [hT, hn]

private theorem encodedGraph_congr {G G' : OrderedGraph} (hn : G.1 = G'.1)
    (hT : canonTable G = canonTable G') : encodedGraph G = encodedGraph G' := by
  unfold encodedGraph
  rw [hT, hn]

private theorem lt_of_reverse_delimit_getElem? {n q : ℕ} {c : Bool}
    (h : (delimit (Computability.encodeNat n)).reverse[q]? = some c) : q < 2 * n.size + 1 := by
  rcases (reverse_delimit_encodeNat_getElem? n q c).1 h with ⟨rfl, -⟩ | ⟨u, hu, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
  all_goals omega

private theorem isDef_delimBit {k : ℕ} (i : Fin k) (c : Bool) :
    IsDef k fun G v => (delimit (Computability.encodeNat G.1)).reverse[(v i : ℕ)]? = some c := by
  have hlt := ((isDef_val_eq_size (0 : Fin (k + 2))).and (isDef_lt (1 : Fin (k + 2)) 0)).exists
  have hodd := (isDef_tupleVal_mul_add (d₁ := 1) (d₂ := 1) 2 1 (fun _ => (0 : Fin (k + 1)))
    (fun _ => i.succ)).and ((isDef_val_eq_size_sub (1 : Fin (k + 2)) 0).and
      ((isDef_testBit (0 : Fin (k + 2))).iff (isDef_const _ (c = true)))).exists
  have heven := (isDef_tupleVal_mul_add (d₁ := 1) (d₂ := 1) 2 2 (fun _ => (0 : Fin (k + 1)))
    (fun _ => i.succ)).and (isDef_const (k + 1) (c = true))
  have h := ((isDef_val_eq_zero i).and (isDef_const k (c = false))).or
    (hlt.and (hodd.or heven)).exists
  refine isDef_of_eventually 64 (tableInvariant_of_vals fun n f =>
    (delimit (Computability.encodeNat n)).reverse[f i]? = some c) h fun G v hn => ?_
  rw [reverse_delimit_encodeNat_getElem?]
  simp only [tupleVal_one, Function.comp_apply, Fin.cons_zero, Fin.cons_succ, Fin.cons_one]
  have hs := size_bound hn
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨u, hu, h⟩
    refine ⟨⟨u, by omega⟩, ⟨⟨G.1.size, by omega⟩, rfl, hu⟩, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, ⟨G.1.size - 1 - u, by omega⟩, rfl, by simp [h2]⟩
    · exact Or.inr ⟨h1.symm, h2⟩
  · rintro ⟨u, ⟨y, hy, hu⟩, h⟩
    rw [Fin.lt_def] at hu
    refine ⟨u, by omega, ?_⟩
    rcases h with ⟨h1, t, ht, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨h1.symm, ?_⟩
      rw [← ht]
      exact Bool.eq_iff_iff.2 h2.symm
    · exact Or.inr ⟨h1.symm, h2⟩

theorem isDef_encBit {k : ℕ} (σ : Fin 3 → Fin k) (c : Bool) :
    IsDef k fun G v => (encodedGraph G).reverse[tupleVal (v ∘ σ)]? = some c := by
  have hedge := ((isDef_val_compl ((Fin.castAdd k 1 : Fin (2 + k)).succ.succ) 1).and
    ((isDef_val_compl ((Fin.castAdd k 0 : Fin (2 + k)).succ.succ) 0).and
      ((isDef_edge (k := 2 + k + 2) 1 0).iff (isDef_const _ (c = true))))).exists.exists
  have htab := isDef_exists_tuple 2
    (((isDef_tupleVal_mul_add 3 0 (Fin.castAdd k) (Fin.natAdd 2 ∘ σ)).and
      (isDef_const _ (c = false))).or
      (((isDef_tupleVal_mul_add 3 1 (Fin.castAdd k) (Fin.natAdd 2 ∘ σ)).and hedge).or
        ((isDef_tupleVal_mul_add 3 2 (Fin.castAdd k) (Fin.natAdd 2 ∘ σ)).and
          (isDef_const _ (c = true)))))
  have hdel := ((isDef_eq (σ 0).succ 0).and ((isDef_val_eq_const (σ 1).succ 0).and
    ((isDef_val_eq_const (σ 2).succ 3).and (isDef_delimBit 0 c)))).exists
  have hinv : TableInvariant fun G v =>
      (encodedGraph G).reverse[tupleVal (v ∘ σ)]? = some c := by
    intro G G' v v' hn hT hv h
    rw [← encodedGraph_congr hn hT, ← tupleVal_congr (v ∘ σ) (v' ∘ σ) hn fun i => hv (σ i)]
    exact h
  refine isDef_of_eventually 64 hinv (htab.or hdel) fun G v hn => ?_
  rw [encodedGraph_reverse_getElem?]
  simp only [Fin.append_comp_castAdd, append_comp_natAdd, Fin.append_left, Fin.cons_zero,
    Fin.cons_succ, Fin.cons_one]
  have hs := size_bound hn
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨p, hp, h⟩
    obtain ⟨w, hw⟩ := exists_tupleVal_eq (n := G.1) (by omega) (d := 2) (N := p)
      (by rw [pow_two]; exact hp)
    refine ⟨w, ?_⟩
    rw [hw]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, h2⟩
    · refine Or.inr (Or.inl ⟨by omega, ⟨G.1 - 1 - w 1, by omega⟩, ⟨G.1 - 1 - w 0, by omega⟩,
        rfl, rfl, ?_⟩)
      unfold ogEdge
      simp only
      rw [compl_mul_add (w 0).isLt (w 1).isLt, ← tupleVal_two, hw, h2]
    · exact Or.inr (Or.inr ⟨by omega, h2⟩)
  · rintro ⟨w, h⟩
    have hw := tupleVal_lt w
    rw [pow_two] at hw
    refine ⟨tupleVal w, hw, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, a, b', ha, hb, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, h2⟩
    · refine Or.inr (Or.inl ⟨by omega, ?_⟩)
      unfold ogEdge at h2
      have hab : (a : ℕ) * G.1 + b' = G.1 * G.1 - 1 - tupleVal w := by
        rw [ha, hb, compl_mul_add (w 0).isLt (w 1).isLt, tupleVal_two]
      rw [hab] at h2
      exact Bool.eq_iff_iff.2 h2.symm
    · exact Or.inr (Or.inr ⟨by omega, h2⟩)
  · rintro ⟨q', hq, h⟩
    have hq' := lt_of_reverse_delimit_getElem? h
    have := (tupleVal_three_eq_iff (v ∘ σ) q' 3 (by omega)).1 (by rw [hq]; ring)
    simp only [Function.comp_apply] at this
    exact ⟨⟨q', by omega⟩, Fin.ext this.1, this.2.1, this.2.2, h⟩
  · rintro ⟨x, h0, h1, h2, h⟩
    refine ⟨x, ?_, h⟩
    have := (tupleVal_three_eq_iff (v ∘ σ) x 3 x.isLt).2 ⟨congrArg Fin.val h0, h1, h2⟩
    rw [this]
    ring

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Arith
