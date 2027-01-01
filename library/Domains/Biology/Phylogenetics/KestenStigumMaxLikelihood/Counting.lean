/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Defs

/-!
# Counting regular phylogenies

The regular phylogenies `𝕐^{(n)}_{f,g}[Δ]` lie in an explicit finite set of unrooted trees of
size at most `(n² (L + 1)²)^{2n}`, where `L` bounds the number of admissible branch lengths.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

open scoped Classical in
/- The rooted binary trees with exactly `m` leaves, labels in `Fin n` and branch lengths in
`Λ`. -/
noncomputable def rtreesWith (n : ℕ) (Λ : Finset ℝ) : ℕ → Finset (RTree (Fin n))
  | 0 => ∅
  | 1 => Finset.univ.image RTree.leaf
  | m + 2 => (Finset.range (m + 1)).attach.biUnion fun i =>
      ((Λ ×ˢ Λ) ×ˢ (rtreesWith n Λ (i.1 + 1) ×ˢ rtreesWith n Λ (m + 1 - i.1))).image
        fun p => RTree.node p.1.1 p.2.1 p.1.2 p.2.2
termination_by m => m
decreasing_by
  · have := Finset.mem_range.mp i.2; omega
  · omega

theorem leaves_length_pos {X : Type*} (t : RTree X) : 0 < t.leaves.length := by
  induction t with
  | leaf _ => simp [RTree.leaves]
  | node a l b r ihl _ => simp [RTree.leaves]; omega

/- Every rooted tree with `m` leaves, labels in `Fin n` and branch lengths in `Λ` lies in
`rtreesWith n Λ m`. -/
theorem mem_rtreesWith {n : ℕ} {Λ : Finset ℝ} :
    ∀ (t : RTree (Fin n)), (∀ w ∈ rtreeEdgeLengths t, w ∈ Λ) →
      t ∈ rtreesWith n Λ t.leaves.length := by
  intro t
  induction t with
  | leaf x => intro _; simp [rtreesWith, RTree.leaves]
  | node a l b r ihl ihr =>
    intro ht
    simp only [rtreeEdgeLengths, List.mem_cons, List.mem_append] at ht
    have hl := ihl fun w hw => ht w (Or.inr (Or.inr (Or.inl hw)))
    have hr := ihr fun w hw => ht w (Or.inr (Or.inr (Or.inr hw)))
    have hpl := leaves_length_pos l
    have hpr := leaves_length_pos r
    have hlen : (RTree.node a l b r).leaves.length =
        (l.leaves.length - 1 + r.leaves.length - 1) + 2 := by
      simp [RTree.leaves]; omega
    rw [hlen, rtreesWith]
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image,
      Finset.mem_product, Subtype.exists, Finset.mem_range]
    refine ⟨l.leaves.length - 1, by omega, ⟨⟨a, b⟩, ⟨l, r⟩⟩, ⟨⟨ht a (Or.inl rfl),
      ht b (Or.inr (Or.inl rfl))⟩, ?_, ?_⟩, rfl⟩
    · rwa [show l.leaves.length - 1 + 1 = l.leaves.length by omega]
    · rwa [show l.leaves.length - 1 + r.leaves.length - 1 + 1 - (l.leaves.length - 1) =
        r.leaves.length by omega]

open scoped Classical in
/- **Size of `rtreesWith`.** With `C m = n m (|Λ| + 1)²`, `rtreesWith n Λ m` has at most
`(C m)^(2m - 1)` elements for `m ≥ 1` and `n ≥ 1`. -/
theorem card_rtreesWith_le {n : ℕ} (hn : 1 ≤ n) (Λ : Finset ℝ) :
    ∀ m, 1 ≤ m → (rtreesWith n Λ m).card ≤ (n * m * (Λ.card + 1) ^ 2) ^ (2 * m - 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    match m, hm with
    | 1, _ =>
      rw [rtreesWith]
      calc (Finset.univ.image RTree.leaf : Finset (RTree (Fin n))).card ≤ n := by
            simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin n)))
        _ ≤ n * 1 * (Λ.card + 1) ^ 2 := by nlinarith [Nat.one_le_pow 2 (Λ.card + 1) (by omega)]
        _ = (n * 1 * (Λ.card + 1) ^ 2) ^ (2 * 1 - 1) := by norm_num
    | m + 2, _ =>
      set C := n * (m + 2) * (Λ.card + 1) ^ 2 with hC
      have hC1 : 1 ≤ C := Nat.mul_pos (Nat.mul_pos hn (by omega)) (by positivity)
      rw [rtreesWith]
      refine (Finset.card_biUnion_le).trans ?_
      have hterm : ∀ i ∈ (Finset.range (m + 1)).attach,
          (((Λ ×ˢ Λ) ×ˢ (rtreesWith n Λ (i.1 + 1) ×ˢ rtreesWith n Λ (m + 1 - i.1))).image
            fun p => RTree.node p.1.1 p.2.1 p.1.2 p.2.2).card ≤ Λ.card ^ 2 * C ^ (2 * m + 2) := by
        intro i _
        have hi := Finset.mem_range.mp i.2
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, Finset.card_product, Finset.card_product]
        have h1 := ih (i.1 + 1) (by omega) (by omega)
        have h2 := ih (m + 1 - i.1) (by omega) (by omega)
        have m1 : n * (i.1 + 1) * (Λ.card + 1) ^ 2 ≤ C := by rw [hC]; gcongr <;> omega
        have m2 : n * (m + 1 - i.1) * (Λ.card + 1) ^ 2 ≤ C := by rw [hC]; gcongr; omega
        calc Λ.card * Λ.card * ((rtreesWith n Λ (i.1 + 1)).card *
              (rtreesWith n Λ (m + 1 - i.1)).card)
            ≤ Λ.card * Λ.card * (C ^ (2 * (i.1 + 1) - 1) * C ^ (2 * (m + 1 - i.1) - 1)) := by
              gcongr
              · exact h1.trans (Nat.pow_le_pow_left m1 _)
              · exact h2.trans (Nat.pow_le_pow_left m2 _)
          _ = Λ.card ^ 2 * C ^ (2 * m + 2) := by
              rw [← pow_add, sq]; congr 2; omega
      calc ∑ i ∈ (Finset.range (m + 1)).attach, _ ≤
            ∑ _i ∈ (Finset.range (m + 1)).attach, Λ.card ^ 2 * C ^ (2 * m + 2) :=
            Finset.sum_le_sum hterm
        _ = (m + 1) * (Λ.card ^ 2 * C ^ (2 * m + 2)) := by simp
        _ ≤ C * C ^ (2 * m + 2) := by
            rw [← mul_assoc]
            gcongr
            rw [hC]
            have : Λ.card ^ 2 ≤ (Λ.card + 1) ^ 2 := by gcongr; omega
            calc (m + 1) * Λ.card ^ 2 ≤ 1 * (m + 2) * (Λ.card + 1) ^ 2 := by
                  rw [one_mul]; gcongr; omega
              _ ≤ n * (m + 2) * (Λ.card + 1) ^ 2 := by gcongr
        _ = C ^ (2 * (m + 2) - 1) := by rw [← pow_succ']; congr 1

open scoped Classical in
/- The admissible branch lengths `m Δ` with `m Δ ≤ g`. -/
noncomputable def lengthSet (g Δ : ℝ) : Finset ℝ :=
  (Finset.range (⌊g / Δ⌋₊ + 1)).image fun m : ℕ => (m : ℝ) * Δ

open scoped Classical in
theorem mem_lengthSet {f g Δ w : ℝ} (hΔ : 0 < Δ) (hw : f ≤ w ∧ w ≤ g ∧ ∃ m : ℕ, w = m * Δ) :
    w ∈ lengthSet g Δ := by
  obtain ⟨-, hwg, m, rfl⟩ := hw
  refine Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), rfl⟩
  exact Nat.le_floor ((le_div_iff₀ hΔ).mpr hwg)

open scoped Classical in
theorem card_lengthSet_le (g Δ : ℝ) : (lengthSet g Δ).card ≤ ⌊g / Δ⌋₊ + 1 :=
  Finset.card_image_le.trans (by simp)

open scoped Classical in
/- The unrooted trees with `n` leaves in all, labels in `Fin n` and branch lengths in `Λ`. -/
noncomputable def utreesWith (n : ℕ) (Λ : Finset ℝ) : Finset (UTree (Fin n)) :=
  (Finset.range n).biUnion fun m =>
    (rtreesWith n Λ m ×ˢ (Λ ×ˢ rtreesWith n Λ (n - m))).image fun p => ⟨p.1, p.2.1, p.2.2⟩

theorem labels_length_eq {n : ℕ} {T : UTree (Fin n)} (hT : IsPhylogeny T) :
    T.labels.length = n := by
  have h1 : T.labels.toFinset = Finset.univ := Finset.eq_univ_of_forall fun a =>
    List.mem_toFinset.mpr (hT.2 a)
  have h2 := List.toFinset_card_of_nodup hT.1
  rw [h1, Finset.card_univ, Fintype.card_fin] at h2
  exact h2.symm

/- Every regular phylogeny lies in `utreesWith n (lengthSet g Δ)`. -/
theorem regPhylo_subset {f g Δ : ℝ} (hΔ : 0 < Δ) {n : ℕ} :
    regPhylo f g Δ n ⊆ (utreesWith n (lengthSet g Δ) : Set (UTree (Fin n))) := by
  classical
  intro T hT
  have hlen := labels_length_eq hT.1
  have hL : ∀ w ∈ utreeEdgeLengths T, w ∈ lengthSet g Δ := fun w hw => mem_lengthSet hΔ (hT.2 w hw)
  simp only [utreeEdgeLengths, List.mem_cons, List.mem_append] at hL
  have hl := mem_rtreesWith T.left fun w hw => hL w (Or.inr (Or.inl hw))
  have hr := mem_rtreesWith T.right fun w hw => hL w (Or.inr (Or.inr hw))
  have hsum : T.left.leaves.length + T.right.leaves.length = n := by
    have := hlen; simp only [UTree.labels, List.length_append, List.length_map] at this; omega
  have hpr := leaves_length_pos T.right
  simp only [utreesWith, Finset.coe_biUnion, Finset.coe_range, Set.mem_iUnion, Set.mem_Iio,
    Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product]
  refine ⟨T.left.leaves.length, by omega, ⟨T.left, T.len, T.right⟩, ⟨hl, hL _ (Or.inl rfl), ?_⟩,
    rfl⟩
  rwa [show n - T.left.leaves.length = T.right.leaves.length by omega]

open scoped Classical in
/- **Number of candidate unrooted trees.** For `n ≥ 1`, `utreesWith n Λ` has at most
`(n² (|Λ| + 1)²)^{2n}` elements. -/
theorem card_utreesWith_le {n : ℕ} (hn : 1 ≤ n) (Λ : Finset ℝ) :
    (utreesWith n Λ).card ≤ (n * n * (Λ.card + 1) ^ 2) ^ (2 * n) := by
  set C := n * n * (Λ.card + 1) ^ 2 with hC
  have hC1 : 1 ≤ C := Nat.mul_pos (Nat.mul_pos hn hn) (by positivity)
  have hterm : ∀ m ∈ Finset.range n,
      ((rtreesWith n Λ m ×ˢ (Λ ×ˢ rtreesWith n Λ (n - m))).image
        (fun p => (⟨p.1, p.2.1, p.2.2⟩ : UTree (Fin n)))).card ≤ Λ.card * C ^ (2 * n - 2) := by
    intro m hm
    have hm' := Finset.mem_range.mp hm
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_product]
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; simp [rtreesWith]
    have h1 := card_rtreesWith_le hn Λ m hpos
    have h2 := card_rtreesWith_le hn Λ (n - m) (by omega)
    have m1 : n * m * (Λ.card + 1) ^ 2 ≤ C := by rw [hC]; gcongr
    have m2 : n * (n - m) * (Λ.card + 1) ^ 2 ≤ C := by rw [hC]; gcongr; omega
    calc (rtreesWith n Λ m).card * (Λ.card * (rtreesWith n Λ (n - m)).card)
        ≤ C ^ (2 * m - 1) * (Λ.card * C ^ (2 * (n - m) - 1)) := by
          gcongr
          · exact h1.trans (Nat.pow_le_pow_left m1 _)
          · exact h2.trans (Nat.pow_le_pow_left m2 _)
      _ = Λ.card * C ^ (2 * n - 2) := by
          rw [mul_left_comm, ← pow_add]; congr 2; omega
  calc (utreesWith n Λ).card ≤ ∑ m ∈ Finset.range n, Λ.card * C ^ (2 * n - 2) :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum hterm)
    _ = n * Λ.card * C ^ (2 * n - 2) := by simp [mul_assoc]
    _ ≤ C ^ 2 * C ^ (2 * n - 2) := by
        gcongr
        rw [hC]
        calc n * Λ.card ≤ (n * n * (Λ.card + 1) ^ 2) * 1 := by
              rw [mul_one]
              have : Λ.card ≤ (Λ.card + 1) ^ 2 := by nlinarith
              calc n * Λ.card ≤ n * (Λ.card + 1) ^ 2 := by gcongr
                _ ≤ n * n * (Λ.card + 1) ^ 2 := by
                    nlinarith [Nat.zero_le ((Λ.card + 1) ^ 2)]
          _ ≤ (n * n * (Λ.card + 1) ^ 2) ^ 2 := by
              rw [mul_one]; exact Nat.le_self_pow (by norm_num) _
    _ = C ^ (2 * n) := by rw [← pow_add]; congr 1; omega

/- **Regular phylogenies are few.** For `n ≥ 1` and `Δ > 0`, the set `𝕐^{(n)}_{f,g}[Δ]` is
finite, contained in a finite set of size at most `(n² (⌊g/Δ⌋ + 2)²)^{2n}`. -/
theorem exists_finset_regPhylo {f g Δ : ℝ} (hΔ : 0 < Δ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ S : Finset (UTree (Fin n)), regPhylo f g Δ n ⊆ S ∧
      S.card ≤ (n * n * (⌊g / Δ⌋₊ + 2) ^ 2) ^ (2 * n) := by
  refine ⟨utreesWith n (lengthSet g Δ), regPhylo_subset hΔ, ?_⟩
  refine (card_utreesWith_le hn _).trans ?_
  have := card_lengthSet_le g Δ
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) _

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
