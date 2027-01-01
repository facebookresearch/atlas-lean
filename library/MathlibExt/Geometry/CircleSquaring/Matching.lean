/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.CircleSquaring.Boundary
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Int.Interval

/-!
# Matching targets with uniform box discrepancy

Thicken a finite subset of one target by a large box of signed words. In each
direction, every exit starts a long strip going back into the thickening. These
strips are disjoint for a fixed direction. Every point of a strip can reach the
target outside the original finite set by a short word. Counting these visits
absorbs the boundary error and yields the finite inequalities for Hall's theorem.
-/

@[expose] public section

noncomputable section

open Finset

namespace MathlibExt.Geometry.CircleSquaring

private def words (r : ℕ) : Finset Word :=
  Fintype.piFinset fun _ => Icc (-(r : ℤ)) (r : ℤ)

/-- Coordinate bounds for the signed box by `Fintype.mem_piFinset` and `Finset.mem_Icc`. -/
private lemma mem_words {r : ℕ} {w : Word} :
    w ∈ words r ↔ ∀ i, -(r : ℤ) ≤ w i ∧ w i ≤ (r : ℤ) := by
  simp only [words, Fintype.mem_piFinset, mem_Icc]

open Classical in
private def expand (g : Axes) (r : ℕ) (S : Finset Torus) : Finset Torus :=
  S.biUnion fun x => (words r).image fun w => x + shift g w

/-- Membership in the thickening by `Finset.mem_biUnion` and `Finset.mem_image`. -/
private lemma mem_expand {g : Axes} {r : ℕ} {S : Finset Torus} {y : Torus} :
    y ∈ expand g r S ↔ ∃ x ∈ S, ∃ w ∈ words r, x + shift g w = y := by
  classical
  simp only [expand, mem_biUnion, mem_image]

private lemma shift_axis (g : Axes) (u : Word) (i : Fin 10) (k : ℤ) :
    shift g (u + Pi.single i k) = shift g u + k • g i := by
  simp only [shift, Pi.add_apply, add_smul, sum_add_distrib]
  congr 1
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private lemma inward {g : Axes} {r : ℕ} {S : Finset Torus} {x : Torus} {i : Fin 10}
    (hx : x ∈ exits (expand g r S) (g i)) {j : ℕ} (hj : j < r) :
    x - j • g i ∈ expand g r S := by
  obtain ⟨h, hout⟩ := mem_filter.mp hx
  obtain ⟨s, hs, w, hw, rfl⟩ := mem_expand.mp h
  have top : w i = r := by
    by_contra hn
    apply hout
    refine mem_expand.mpr ⟨s, hs, w + Pi.single i 1, mem_words.mpr ?_, ?_⟩
    · intro k
      have := mem_words.mp hw k
      by_cases hk : k = i
      · subst k
        simp only [Pi.add_apply, Pi.single_eq_same]
        omega
      · simpa [Pi.single_eq_of_ne hk] using this
    · rw [shift_axis, one_smul, add_assoc]
  refine mem_expand.mpr ⟨s, hs, w + Pi.single i (-(j : ℤ)), mem_words.mpr ?_, ?_⟩
  · intro k
    by_cases hk : k = i
    · subst k
      simp only [Pi.add_apply, Pi.single_eq_same, top]
      omega
    · simpa [Pi.single_eq_of_ne hk] using mem_words.mp hw k
  · rw [shift_axis, neg_smul, Nat.cast_smul_eq_nsmul, ← add_assoc, sub_eq_add_neg]

private lemma no_return {g : Axes} {r L : ℕ} {S : Finset Torus} {x : Torus} {i : Fin 10}
    (hL : L ≤ r) (hx : x ∈ exits (expand g r S) (g i)) {j : ℕ} (hj : j < r)
    (u : Fin 10 → Fin L) : x - j • g i + shift g (word u) ∉ S := by
  intro h
  apply (mem_filter.mp hx).2
  refine mem_expand.mpr ⟨_, h, -word u + Pi.single i (↑j + 1 : ℤ), mem_words.mpr ?_, ?_⟩
  · intro k
    have := (u k).isLt
    simp only [Pi.add_apply, Pi.single_apply, Pi.neg_apply, word]
    split <;> omega
  · have hneg : shift g (-word u) = -shift g (word u) := by
      simp [shift, sum_neg_distrib]
    rw [shift_axis, hneg, add_smul, one_smul, Nat.cast_smul_eq_nsmul]
    abel

private lemma strip_inj {g : Axes} {r : ℕ} {S : Finset Torus} (i : Fin 10) :
    Set.InjOn (fun p : Torus × ℕ => p.1 - p.2 • g i)
      (↑(exits (expand g r S) (g i) ×ˢ range r) : Set (Torus × ℕ)) := by
  have order {x y : Torus} {j k : ℕ} (hx : x ∈ exits (expand g r S) (g i))
      (hy : y ∈ exits (expand g r S) (g i)) (hk : k < r)
      (he : x - j • g i = y - k • g i) : k ≤ j := by
    by_contra! h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ k by omega)
    apply (mem_filter.mp hx).2
    have eq : x + g i = y - m • g i := by
      rw [add_smul, add_smul, one_smul] at he
      rw [show x = _ from (sub_eq_iff_eq_add.mp he)]
      abel
    rw [eq]
    exact inward hy (by omega)
  rintro ⟨x, j⟩ hx ⟨y, k⟩ hy he
  obtain ⟨hx, hj⟩ := mem_product.mp hx
  obtain ⟨hy, hk⟩ := mem_product.mp hy
  have h : j = k := le_antisymm (order hy hx (mem_range.mp hj) he.symm)
    (order hx hy (mem_range.mp hk) he)
  subst k
  exact Prod.ext (sub_left_inj.mp he) rfl


private lemma strip_count (g : Axes) (r L : ℕ) (S : Finset Torus) (A : Set Torus)
    (hr : L ≤ r) (hreach : ∀ x : Torus, ∃ u : Fin 10 → Fin L, x + shift g (word u) ∈ A)
    (i : Fin 10) :
    let U := expand g r S
    ((exits U (g i)).card : ℝ) * r ≤
      (L : ℝ) ^ 10 * ∑ x ∈ U, avg L g (hit (A \ ↑S)) x := by
  classical
  let U := expand g r S
  let J := exits U (g i) ×ˢ range r
  let p := fun y : Torus × ℕ => y.1 - y.2 • g i
  let f := fun x => (L : ℝ) ^ 10 * avg L g (hit (A \ ↑S)) x
  have sub : J.image p ⊆ U := by
    intro x hx
    obtain ⟨⟨z, j⟩, hz, rfl⟩ := mem_image.mp hx
    exact inward (mem_product.mp hz).1 (mem_range.mp (mem_product.mp hz).2)
  have low (x) (hx : x ∈ J.image p) : 1 ≤ f x := by
    obtain ⟨⟨z, j⟩, hz, rfl⟩ := mem_image.mp hx
    obtain ⟨u, hu⟩ := hreach (z - j • g i)
    have hu' : p (z, j) + shift g (word u) ∈ A \ (↑S : Set Torus) :=
      ⟨hu, no_return hr (mem_product.mp hz).1 (mem_range.mp (mem_product.mp hz).2) u⟩
    have hp : 0 < L := (u 0).pos
    unfold f avg
    rw [mul_inv_cancel_left₀ (by positivity)]
    refine le_trans ?_ (single_le_sum (f := fun w : Fin 10 → Fin L =>
      hit (A \ ↑S) (p (z, j) + shift g (word w))) ?_ (mem_univ u))
    · simp [hit, hu']
    · intro w _
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have upper : ∑ x ∈ J.image p, f x ≤ ∑ x ∈ U, f x :=
    sum_le_sum_of_subset_of_nonneg sub fun x _ _ =>
      mul_nonneg (by positivity) (avg_hit_bounds L g _ x).1
  have hcard : #(J.image p) = #(exits U (g i)) * r := by
    rw [card_image_iff.mpr (strip_inj i), card_product, card_range]
  have h := (sum_le_sum low).trans upper
  simp only [sum_const, nsmul_eq_mul, mul_one, hcard, Nat.cast_mul] at h
  dsimp only
  rw [mul_sum]
  exact h

private lemma supply (g : Axes) (L r : ℕ) (S : Finset Torus) (A : Set Torus)
    (hS : ↑S ⊆ A) (hp : 0 < L) (hr : L ≤ r)
    (hreach : ∀ x : Torus, ∃ u : Fin 10 → Fin L, x + shift g (word u) ∈ A) :
    let U := expand g r S
    boundary g U * r ≤ 10 * (L : ℝ) ^ 10 *
      ((∑ x ∈ U, hit A x) - S.card + 2 * L * boundary g U) := by
  classical
  let U := expand g r S
  have hsub : S ⊆ U := by
    intro x hx
    refine mem_expand.mpr ⟨x, hx, 0, mem_words.mpr (fun _ => ?_), ?_⟩
    · simp
    · simp [shift]
  have eq : (∑ x ∈ U, hit (A \ ↑S) x) = (∑ x ∈ U, hit A x) - S.card := by
    have hd (x) : hit (A \ ↑S) x = hit A x - hit (↑S) x := by
      by_cases hx : x ∈ S
      · simp [hit, hx, hS hx]
      · by_cases ha : x ∈ A <;> simp [hit, hx, ha]
    simp_rw [hd, sum_sub_distrib]
    have he : ∑ x ∈ U, hit (↑S) x = S.card := by
      simpa [hit] using sum_indicator_subset (1 : Torus → ℝ) hsub
    rw [he]
  have hf (x) : |hit (A \ ↑S) x| ≤ 1 := by
    by_cases h : x ∈ A \ (↑S : Set Torus) <;> simp [hit, h]
  have hh := (abs_le.mp (avg_move hp g U hf)).2
  rw [eq, mul_one] at hh
  have h := sum_le_sum (s := univ) (fun i _ => strip_count g r L S A hr hreach i)
  simp only [← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith

private lemma hall_count {g : Axes} {A B : Set Torus} (ha : Uniform g A) (hb : Uniform g B) :
    ∃ r : ℕ, ∀ S : Finset Torus, ↑S ⊆ A →
      (S.card : ℝ) ≤ ∑ x ∈ expand g r S, hit B x := by
  obtain ⟨L, hp, hreach⟩ := ha.reaches
  obtain ⟨K, _, hk⟩ := ha.boundary_bound
  obtain ⟨J, _, hj⟩ := hb.boundary_bound
  obtain ⟨n, hn⟩ := exists_nat_ge (10 * (L : ℝ) ^ 10 * (K + J + 2 * L))
  let r := max n L
  refine ⟨r, fun S hS => ?_⟩
  let U := expand g r S
  have h := supply g L r S A hS hp (le_max_right _ _) hreach
  have hr : 10 * (L : ℝ) ^ 10 * (K + J + 2 * L) ≤ (r : ℝ) :=
    hn.trans (Nat.cast_le.mpr (le_max_left _ _))
  have gap : (K + J) * boundary g U ≤ (∑ x ∈ U, hit A x) - S.card := by
    have hh := (mul_le_mul_of_nonneg_left hr (boundary_nonneg g U)).trans h
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 10 * (L : ℝ) ^ 10)
    linarith only [hh]
  change (S.card : ℝ) ≤ ∑ x ∈ U, hit B x
  linarith only [gap, (abs_le.mp (hk U)).2, (abs_le.mp (hj U)).1]


private lemma inject {g : Axes} {A B : Set Torus} (ha : Uniform g A) (hb : Uniform g B) :
    ∃ f : A → B, Function.Injective f ∧ (Set.range fun x => (f x).val - x.val).Finite := by
  classical
  obtain ⟨r, hr⟩ := hall_count ha hb
  let t : A → Finset B := fun x =>
    ((words r).image fun w => x.val + shift g w).subtype (· ∈ B)
  have hall (s : Finset A) : #s ≤ #(s.biUnion t) := by
    let S := s.image (fun x => x.val)
    have hS : ↑S ⊆ A := by
      intro y hy
      obtain ⟨x, _, rfl⟩ := mem_image.mp hy
      exact x.property
    have eq : s.biUnion t = (expand g r S).subtype (· ∈ B) := by
      ext b
      simp only [t, mem_biUnion, mem_subtype, mem_image, mem_expand, S]
      constructor
      · rintro ⟨x, hx, w, hw, he⟩
        exact ⟨_, ⟨x, hx, rfl⟩, w, hw, he⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, w, hw, he⟩
        exact ⟨x, hx, w, hw, he⟩
    have he : (∑ x ∈ expand g r S, hit B x) = ((s.biUnion t).card : ℝ) := by
      rw [eq, card_subtype]
      simp only [hit, Set.indicator, Pi.one_apply, sum_boole]
    have h := (hr S hS).trans_eq he
    have hc : #S = #s := card_image_of_injective s Subtype.val_injective
    rw [hc] at h
    exact_mod_cast h
  obtain ⟨f, hf, ht⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hall
  refine ⟨f, hf, ((words r).finite_toSet.image (shift g)).subset ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨w, hw, he⟩ := mem_image.mp (mem_subtype.mp (ht x))
  exact ⟨w, hw, by dsimp only; rw [← he, add_sub_cancel_left]⟩

/-- Two sets with uniform dyadic discrepancy from `π/64` for the same ten generators
have a bijection with finitely many displacements. We use
`Finset.all_card_le_biUnion_card_iff_exists_injective` in each direction and
`Function.Embedding.schroeder_bernstein_of_rel` to retain the displacement constraint. -/
theorem Uniform.matching {g : Axes} {A B : Set Torus} (ha : Uniform g A) (hb : Uniform g B) :
    ∃ e : A ≃ B, (Set.range fun x => (e x).val - x.val).Finite := by
  obtain ⟨f, hf, hF⟩ := inject ha hb
  obtain ⟨k, hk, hK⟩ := inject hb ha
  let D := (Set.range fun x => (f x).val - x.val) ∪
    Neg.neg '' (Set.range fun y => (k y).val - y.val)
  obtain ⟨e, he, hd⟩ := Function.Embedding.schroeder_bernstein_of_rel hf hk
    (fun x y => y.val - x.val ∈ D)
    (fun x => Or.inl ⟨x, rfl⟩)
    (fun y => Or.inr ⟨_, ⟨y, rfl⟩, neg_sub _ _⟩)
  refine ⟨Equiv.ofBijective e he, (hF.union (hK.image Neg.neg)).subset ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hd x

end MathlibExt.Geometry.CircleSquaring
