/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.HarmonicAnalysis.Carleson.Packets
public import MathlibExt.Analysis.HarmonicAnalysis.Carleson.Selection

/-!
# Energy of a family of upper trees

Interactions at the same level have summable rows. Interactions at distinct levels
are bounded by tails across the two boundaries of the larger time cell's tree.
-/

@[expose] public section

noncomputable section

open Finset

namespace MathlibExt.Analysis.HarmonicAnalysis.Carleson

/-- The part of a tree with the top frequency in the right half. -/
def upper (t : Tile) (U : Finset Tile) : Finset Tile := by
  classical
  exact U.filter fun p => p.right t.b

/-- Linear combination of packets with a common translation in cell units. -/
def combine {D : ℕ} (a : Tile → ℂ) (ν : ℤ) (U : Finset Tile) (x : Point D) : ℂ :=
  ∑ p ∈ U, a p * packet ν p x

private theorem pair_norm {D : ℕ} (f g : Point D → ℂ) :
    ‖pair f g‖ ≤ mass univ (fun x => ‖f x‖ * ‖g x‖) := by
  rw [pair, norm_mul, norm_inv, Complex.norm_natCast, mass, len]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq (by simp)) (by positivity)

private theorem pair_cs {D : ℕ} (f g : Point D → ℂ) :
    ‖pair f g‖ ^ 2 ≤ mass univ (fun x => ‖f x‖ ^ 2) * mass univ (fun x => ‖g x‖ ^ 2) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (pair_norm f g) 2).trans
  unfold mass
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq univ (fun x => ‖f x‖)
    (fun x => ‖g x‖)) (sq_nonneg _)).trans_eq (by ring)

private theorem pair_symm {D : ℕ} (f g : Point D → ℂ) : ‖pair f g‖ = ‖pair g f‖ := by
  rw [← Complex.norm_conj (pair f g)]
  simp [pair, mul_comm]

private theorem kernel_product {D i j : ℕ} (h : i ≤ j) (x y z : Point D) :
    weight j x y ^ 12 * weight i x z ^ 12 ≤ weight i y z ^ 6 * weight j x y ^ 2 := by
  have ha := weight_mem j x y
  have hb := weight_mem i x z
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg ha.1 hb.1) (weight_mul h x y z) 6) (sq_nonneg _))
  rw [mul_pow, mul_right_comm _ (weight i x z ^ 6), ← pow_add]
  exact mul_le_mul (pow_le_pow_of_le_one ha.1 ha.2 (by decide))
    (pow_le_pow_of_le_one hb.1 hb.2 (by decide)) (pow_nonneg hb.1 _) (pow_nonneg ha.1 _)

private theorem packet_mass_le : ∃ C : ℝ, 0 < C ∧ ∀ {B D : ℕ} {τ : ℤ} {p r : Tile},
    p ∈ tiles B D τ → r ∈ tiles B D τ → r.l ≤ p.l →
    mass (D := D) univ (fun x => ‖packet 0 p x‖ * ‖packet 0 r x‖) ≤
      C * Real.sqrt (len p.l / len r.l) * weight r.l (center D p.l p.j) (center D r.l r.j) ^ 6 := by
  obtain ⟨A, ha, hpack⟩ := packet_le
  obtain ⟨C, hc, hm⟩ := mass_weight_le
  refine ⟨A ^ 2 * C, by positivity, ?_⟩
  intro B D τ p r hp hr hl
  obtain ⟨h₁, h₂⟩ := (mem_tiles.mp hp).1
  obtain ⟨h₃, h₄⟩ := (mem_tiles.mp hr).1
  let y := center D p.l p.j
  let z := center D r.l r.j
  let K := A ^ 2 * Real.sqrt (width p.l) * Real.sqrt (width r.l) * weight r.l y z ^ 6
  calc
    _ ≤ K * mass univ (fun x => weight p.l x y ^ 2) := by
      rw [mass, mass, mul_left_comm K]
      apply mul_le_mul_of_nonneg_left _ (by unfold len; positivity)
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      apply (mul_le_mul (hpack 0 p h₁ h₂ x) (hpack 0 r h₃ h₄ x) (norm_nonneg _)
        (by positivity)).trans
      simp only [Int.cast_zero, abs_zero, add_zero, one_pow, mul_one]
      apply le_trans _ (le_of_eq (show A ^ 2 * Real.sqrt (width p.l) * Real.sqrt (width r.l) *
        (weight r.l y z ^ 6 * weight p.l x y ^ 2) = _ by unfold K; ring))
      exact (le_of_eq (by ring : _ = A ^ 2 * Real.sqrt (width p.l) * Real.sqrt (width r.l) *
        (weight p.l x y ^ 12 * weight r.l x z ^ 12))).trans
          (mul_le_mul_of_nonneg_left (kernel_product hl x y z) (by positivity))
    _ ≤ K * (C * len p.l) := mul_le_mul_of_nonneg_left (hm (by omega) y) (by unfold K; positivity)
    _ = _ := by
      have hs : Real.sqrt (len p.l / len r.l) =
          Real.sqrt (width p.l) * Real.sqrt (width r.l) * len p.l := by
        rw [len, len, div_inv_eq_mul, Real.sqrt_mul (by positivity), Real.sqrt_inv]
        have hs := Real.sq_sqrt (show (0 : ℝ) ≤ width p.l by positivity)
        field_simp
        nlinarith
      rw [hs]; unfold K y z; ring

/-- Gram bound for packets at different scales. -/
private theorem pair_packet_le : ∃ C : ℝ, 0 < C ∧ ∀ {B D : ℕ} {τ : ℤ} {p r : Tile},
    p ∈ tiles B D τ → r ∈ tiles B D τ → r.l ≤ p.l →
    ‖pair (D := D) (packet 0 p) (packet 0 r)‖ ≤ C * Real.sqrt (len p.l / len r.l) *
      weight r.l (center D p.l p.j) (center D r.l r.j) ^ 6 := by
  obtain ⟨C, hC, h⟩ := packet_mass_le
  exact ⟨C, hC, fun hp hr hl => (pair_norm _ _).trans (h hp hr hl)⟩

private theorem packet_overlap {B D : ℕ} {τ : ℤ} (h : Fits B D) {p r : Tile}
    (hp : p ∈ tiles B D τ) (hr : r ∈ tiles B D τ) {ν : ℤ}
    (hn : pair (D := D) (packet ν p) (packet ν r) ≠ 0) :
    ∃ n : ℤ, p.contains n ∧ ¬p.right n ∧ r.contains n ∧ ¬r.right n := by
  obtain ⟨⟨hlp, hDp⟩, _, v, hv, he⟩ := mem_tiles.mp hp
  obtain ⟨⟨hlr, hDr⟩, _, w, hw, he'⟩ := mem_tiles.mp hr
  unfold packet at hn
  rw [pair_sum_left _ (fun k x => atom ν p k * wave (p.b + k) x)] at hn
  obtain ⟨i, hi, hn⟩ := exists_ne_zero_of_sum_ne_zero hn
  rw [pair_mul_left, pair_sum_right _ (fun k x => atom ν r k * wave (r.b + k) x)] at hn
  obtain ⟨j, hj, hn'⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hn)
  rw [pair_mul_right] at hn'
  have hi' : mask p.l i ≠ 0 := by
    intro hi'; apply hn; simp [atom, hi']
  have hj' : mask r.l j ≠ 0 := by
    intro hj'; apply hn'; simp [atom, hj']
  have hmi := mask_support hlp hi'
  have hmj := mask_support hlr hj'
  have hg : |p.b + i - (r.b + j)| < width (D + 6) := by
    have h₁ := base_bounds τ p.l v
    have h₂ := base_bounds τ r.l w
    have h₃ : width p.l ≤ width D := Nat.pow_le_pow_right (by decide) hDp
    have h₄ : width r.l ≤ width D := Nat.pow_le_pow_right (by decide) hDr
    have h₅ : width (D + 6) = width D * 64 := pow_add 2 D 6
    have := h.2
    rw [mem_Icc] at hv hw
    exact abs_lt.mpr (by omega)
  rw [pair_wave _ _ _ hg] at hn'
  split_ifs at hn' with heq
  · refine ⟨p.b + i, ?_⟩
    unfold Tile.contains Tile.right; omega
  · simp at hn'

private theorem row_bound : ∃ C : ℝ, 0 < C ∧ ∀ {B D : ℕ} {τ : ℤ} {V : Finset Tile},
    Fits B D → V ⊆ tiles B D τ → ∀ (ν : ℤ) (p : Tile), p ∈ V →
      ∑ r ∈ V with r.l = p.l, ‖pair (D := D) (packet ν p) (packet ν r)‖ ≤ C := by
  obtain ⟨A, hA, hmass⟩ := packet_mass_le
  obtain ⟨C, hC, hcenters⟩ := sum_centers_le
  refine ⟨A * C, by positivity, ?_⟩
  intro B D τ V h hV ν p hp
  let J := V.filter fun r => r.l = p.l
  let S := J.filter fun r => r.b = p.b
  have hl := (mem_tiles.mp (hV hp)).1.2
  have hi : Set.InjOn Tile.j ↑S := by
    intro r hr q hq hqj
    have hb := (mem_filter.mp hr).2.trans (mem_filter.mp hq).2.symm
    have he := (mem_filter.mp (mem_filter.mp hr).1).2.trans
      (mem_filter.mp (mem_filter.mp hq).1).2.symm
    cases r; cases q; simp_all only
  calc
    _ = ∑ r ∈ S, ‖pair (D := D) (packet ν p) (packet ν r)‖ := by
      symm
      refine sum_subset (filter_subset _ J) fun r hr hs => ?_
      rw [norm_eq_zero]
      by_contra hn
      obtain ⟨n, hn₁, _, hn₂, _⟩ := packet_overlap h (hV hp) (hV (mem_filter.mp hr).1) hn
      exact hs (mem_filter.mpr ⟨hr, same_base (hV (mem_filter.mp hr).1) (hV hp)
        (mem_filter.mp hr).2 hn₂ hn₁⟩)
    _ ≤ ∑ j ∈ range (width p.l), A * weight p.l (center D p.l p.j) (center D p.l j) ^ 2 := by
      refine sum_le_sum_of_injOn Tile.j hi ?_ ?_ (fun _ _ _ => by positivity)
      · intro j hj
        obtain ⟨r, hr, rfl⟩ := mem_image.mp hj
        obtain ⟨hr', he⟩ := mem_filter.mp (mem_filter.mp hr).1
        rw [mem_range, ← he]; exact (mem_tiles.mp (hV hr')).2.1
      · intro r hr
        obtain ⟨hr', he⟩ := mem_filter.mp (mem_filter.mp hr).1
        apply (pair_norm _ _).trans
        rw [translated_mass p r he.symm (he ▸ hl) ν]
        have hm := hmass (hV hp) (hV hr') he.le
        rw [he, div_self (by unfold len; positivity), Real.sqrt_one, mul_one] at hm
        have hw := weight_mem p.l (center D p.l p.j) (center D p.l r.j)
        exact hm.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hw.1 hw.2 (by decide : 2 ≤ 6)) hA.le)
    _ ≤ A * C := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hcenters (by omega : p.l ≤ D + 6) _) hA.le

private def cross (D : ℕ) (ν : ℤ) (a : Tile → ℂ) (r p : Tile) : ℝ :=
  if r.l < p.l then ‖a p‖ * ‖a r‖ * ‖pair (D := D) (packet ν p) (packet ν r)‖ else 0

private theorem gram_bound : ∃ C : ℝ, 0 < C ∧ ∀ {B D : ℕ} {τ : ℤ} {V : Finset Tile},
    Fits B D → V ⊆ tiles B D τ → ∀ (a : Tile → ℂ) (ν : ℤ),
    mass (D := D) univ (fun x => ‖combine a ν V x‖ ^ 2) ≤ C * (∑ p ∈ V, ‖a p‖ ^ 2) +
      2 * ∑ r ∈ V, ∑ p ∈ V, cross D ν a r p := by
  obtain ⟨C, hC, hrow⟩ := row_bound
  refine ⟨2 * C, by positivity, ?_⟩
  intro B D τ V h hV a ν
  let d := fun p r : Tile => if r.l = p.l then
    ‖a p‖ ^ 2 * ‖pair (D := D) (packet ν p) (packet ν r)‖ else 0
  have hdiag : ∑ p ∈ V, ∑ r ∈ V, d p r ≤ C * ∑ p ∈ V, ‖a p‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    unfold d
    rw [← sum_filter, ← mul_sum, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hrow h hV ν p hp) (sq_nonneg _)
  have hmass : 0 ≤ mass (D := D) univ (fun x => ‖combine a ν V x‖ ^ 2) := by
    unfold mass len; positivity
  rw [← Real.norm_of_nonneg hmass, ← Complex.norm_real, ← pair_self]
  unfold combine
  rw [pair_sum_left _ (fun p x => a p * packet ν p x)]
  calc
    _ ≤ ∑ p ∈ V, ∑ r ∈ V, (d p r + d r p + cross D ν a r p + cross D ν a p r) := by
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun p _ => ?_
      rw [pair_sum_right _ (fun r x => a r * packet ν r x)]
      refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
      rw [pair_mul_right, pair_mul_left, norm_mul, Complex.norm_conj, norm_mul]
      simp only [cross, d, pair_symm (D := D) (packet ν r) (packet ν p)]
      rcases lt_trichotomy p.l r.l with hlt | he | hgt
      · simp only [hlt, hlt.ne, hlt.ne', hlt.not_gt, ite_true, ite_false]
        exact le_of_eq (by ring)
      · simp only [he, lt_self_iff_false, ite_true, ite_false, add_zero]
        rw [← add_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖a p‖ - ‖a r‖)]) (norm_nonneg _)
      · simp only [hgt, hgt.ne, hgt.ne', hgt.not_gt, ite_true, ite_false]
        exact le_of_eq (by ring)
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun p r => d r p), sum_comm (f := fun p r => cross D ν a r p)]
      linarith

private theorem upper_energy_eq {U : Finset Tile} (a : Tile → ℂ) (t : Tile)
    (ht : ∀ p ∈ U, p.below t) : ∑ p ∈ upper t U, ‖a p‖ ^ 2 = upperEnergy a U t := by
  classical
  unfold upperEnergy upper
  congr 1
  ext p
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1, ht p h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- A translated upper tree in a grid fitting the frequency range has mean square
bounded by an absolute constant times its coefficient energy. -/
theorem upper_combine_le : ∃ C : ℝ, 0 < C ∧ ∀ {B D : ℕ} {τ : ℤ} {U : Finset Tile},
    Fits B D → U ⊆ tiles B D τ → ∀ t : Tile, (∀ p ∈ U, p.below t) →
    ∀ (a : Tile → ℂ) (ν : ℤ), mass (D := D) univ (fun x => ‖combine a ν (upper t U) x‖ ^ 2) ≤
      C * upperEnergy a U t := by
  classical
  obtain ⟨C, hC, hg⟩ := gram_bound
  refine ⟨C, hC, ?_⟩
  intro B D τ U h hU t ht a ν
  have hu : upper t U ⊆ U := filter_subset _ _
  apply (hg h (hu.trans hU) a ν).trans
  have hz (r : Tile) (hr : r ∈ upper t U) (p : Tile) (hp : p ∈ upper t U) :
      cross D ν a r p = 0 := by
    unfold cross; split_ifs with hl
    · have he : pair (D := D) (packet ν p) (packet ν r) = 0 := by
        by_contra hn
        obtain ⟨n, hn₁, hn₂, hn₃, _⟩ := packet_overlap h (hU (hu hp)) (hU (hu hr)) hn
        have hh := nested (hU (hu hr)) (hU (hu hp)) hl hn₃ hn₁ (ht _ (hu hr)).2
        exact hn₂ (hh.2.mp (mem_filter.mp hp).2)
      simp [he]
    · rfl
  rw [sum_eq_zero (fun r hr => sum_eq_zero (hz r hr)), upper_energy_eq a t ht, mul_zero, add_zero]

private def selected (T : Finset Tile) (U : Tile → Finset Tile) : Finset Tile :=
  T.biUnion fun t => upper t (U t)

private theorem selected_mem {T : Finset Tile} {U : Tile → Finset Tile} {p : Tile}
    (h : p ∈ selected T U) : ∃ t ∈ T, p ∈ U t ∧ p.right t.b := by
  classical
  obtain ⟨t, ht, hp⟩ := mem_biUnion.mp h
  exact ⟨t, ht, mem_filter.mp hp⟩

private theorem selected_sub {P R T : Finset Tile} {U : Tile → Finset Tile}
    (h : Partition P R T U) : selected T U ⊆ P := by
  intro p hp
  obtain ⟨t, ht, hu, _⟩ := selected_mem hp
  exact h.subset ht hu

private theorem selected_sum {P R T : Finset Tile} {U : Tile → Finset Tile}
    (h : Partition P R T U) {M : Type} [AddCommMonoid M] (g : Tile → M) :
    ∑ p ∈ selected T U, g p = ∑ t ∈ T, ∑ p ∈ upper t (U t), g p := by
  classical
  apply sum_biUnion
  exact h.separate.mono (fun _ => filter_subset _ _)

private theorem overlap_order {B D : ℕ} {τ : ℤ} (h : Fits B D) {p r : Tile}
    (hp : p ∈ tiles B D τ) (hr : r ∈ tiles B D τ) {a : Tile → ℂ}
    (hne : cross D 0 a r p ≠ 0) : r.l < p.l ∧ p.contains r.b ∧ ¬p.right r.b := by
  unfold cross at hne
  split_ifs at hne with hl
  · obtain ⟨n, hn, hn', hrn, _⟩ := packet_overlap h hp hr
      (fun hz => hne (by rw [hz, norm_zero, mul_zero]))
    have hw : (0 : ℤ) < width r.l := by unfold width; positivity
    have he := nested hr hp hl hrn hn (show r.contains r.b from ⟨le_rfl, by omega⟩)
    exact ⟨hl, he.1, mt he.2.mp hn'⟩
  · contradiction

private theorem cross_disjoint {B D : ℕ} {τ : ℤ} {P R T : Finset Tile}
    {U : Tile → Finset Tile} (h : Fits B D) (hp : P ⊆ tiles B D τ) (hpart : Partition P R T U)
    (hsep : Separated D T U) (a : Tile → ℂ) (r : Tile) (hr : r ∈ selected T U) :
    (↑((selected T U).filter fun p => cross D 0 a r p ≠ 0) : Set Tile).PairwiseDisjoint
      (fun p => cell D p.l p.j) := by
  let S := (selected T U).filter fun p => cross D 0 a r p ≠ 0
  have hv := (selected_sub hpart).trans hp
  have hh (p : Tile) (hp : p ∈ S) := overlap_order h (hv (mem_filter.mp hp).1) (hv hr)
    (mem_filter.mp hp).2
  have hd (p : Tile) (h₁ : p ∈ S) (q : Tile) (h₂ : q ∈ S) (hl : q.l < p.l) :
      Disjoint (cell D p.l p.j) (cell D q.l q.j) := by
    have hpt := hv (mem_filter.mp h₁).1
    have hqt := hv (mem_filter.mp h₂).1
    have hw : (0 : ℤ) < width q.l := by unfold width; positivity
    have he := nested hqt hpt hl (hh q h₂).2.1 (hh p h₁).2.1
      (show q.contains q.b from ⟨le_rfl, by omega⟩)
    obtain ⟨t, ht, hpu, hpt'⟩ := selected_mem (mem_filter.mp h₁).1
    obtain ⟨u, hu, hqu, hqu'⟩ := selected_mem (mem_filter.mp h₂).1
    have hf := hsep t ht u hu p hpu hpt' q hqu hqu' hl he.1 (mt he.2.mp (hh p h₁).2.2)
    have hD := (mem_tiles.mp hqt).1.2
    exact hf.mono_right (cell_subset (by omega) (hpart.below u hu q hqu).1)
  intro p h₁ q h₂ hne
  rcases lt_trichotomy q.l p.l with hlt | hl | hgt
  · exact hd p h₁ q h₂ hlt
  · have hb := same_base (hv (mem_filter.mp h₂).1) (hv (mem_filter.mp h₁).1) hl
      (hh q h₂).2.1 (hh p h₁).2.1
    refine disjoint_left.mpr fun x hx hy => hne ?_
    have hj := (mem_filter.mp hx).2
    have hj' := (mem_filter.mp hy).2
    rw [hl] at hj'
    have := hj.symm.trans hj'
    cases p; cases q; simp_all only
  · exact (hd q h₂ p h₁ hgt).symm

private def outside (D : ℕ) (t r : Tile) : ℝ :=
  mass (cell D t.l t.j)ᶜ (fun x => weight r.l x (center D r.l r.j) ^ 6)

private theorem cross_row : ∃ C : ℝ, 0 < C ∧ ∀ {B D : ℕ} {τ : ℤ} {P R T : Finset Tile}
    {U : Tile → Finset Tile}, Fits B D → P ⊆ tiles B D τ → Partition P R T U →
    Separated D T U → ∀ {s : ℝ} {a : Tile → ℂ}, 0 < s → Size a P s →
    ∀ t ∈ T, ∀ r ∈ upper t (U t),
      ∑ p ∈ selected T U, cross D 0 a r p ≤ C * s ^ 2 * outside D t r := by
  classical
  obtain ⟨C, hC, hpair⟩ := pair_packet_le
  refine ⟨C * 64, by positivity, ?_⟩
  intro B D τ P R T U h hp hpart hsep s a hs ha t ht r hr
  let S := (selected T U).filter fun p => cross D 0 a r p ≠ 0
  let I := fun p : Tile => cell D p.l p.j
  let W := fun x => weight r.l x (center D r.l r.j) ^ 6
  have hv := (selected_sub hpart).trans hp
  have hr' : r ∈ selected T U := mem_biUnion.mpr ⟨t, ht, hr⟩
  have hsub : S.biUnion I ⊆ (I t)ᶜ := by
    intro x hx
    obtain ⟨p, hsp, hxp⟩ := mem_biUnion.mp hx
    obtain ⟨u, hu, huP, hpu⟩ := selected_mem (mem_filter.mp hsp).1
    obtain ⟨hl, hc, hn⟩ := overlap_order h (hv (mem_filter.mp hsp).1) (hv hr') (mem_filter.mp hsp).2
    have hd := hsep u hu t ht p huP hpu r (mem_filter.mp hr).1 (mem_filter.mp hr).2 hl hc hn
    exact mem_compl.mpr (disjoint_left.mp hd hxp)
  have he (p : Tile) (hsp : p ∈ S) : cross D 0 a r p ≤ C * 64 * s ^ 2 * mass (I p) W := by
    have hpt := hv (mem_filter.mp hsp).1
    have hpa := selected_sub hpart (mem_filter.mp hsp).1
    have hl := (overlap_order h hpt (hv hr') (mem_filter.mp hsp).2).1
    obtain ⟨⟨_, hd⟩, hj, _⟩ := mem_tiles.mp hpt
    have hpd : p.l ≤ D + 6 := by omega
    let z := center D p.l p.j
    have hw : len p.l * W z ≤ 64 * mass (I p) W := by
      rw [← vol_cell hpd hj, vol, mass, mass, mul_assoc, sum_mul,
        mul_left_comm (64 : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (by unfold len; positivity)
      rw [mul_sum]
      refine sum_le_sum fun x hx => ?_
      have hgap : gap x z ≤ len r.l := (gap_center_le hpd hx).trans (len_antitone hl.le)
      rw [one_mul]
      exact (pow_le_pow_left₀ (weight_mem _ _ _).1
        (weight_near hgap (center D r.l r.j)) 6).trans_eq (by unfold W; ring)
    rw [cross, ite_eq_left hl]
    apply le_trans (mul_le_mul (mul_le_mul (coeff_le hp hs.le ha hpa)
      (coeff_le hp hs.le ha (selected_sub hpart hr')) (norm_nonneg _) (by positivity))
      (hpair hpt (hv hr') hl.le) (norm_nonneg _) (by positivity))
    have hnr : 0 < len r.l := by unfold len; positivity
    have hnp : 0 < len p.l := by unfold len; positivity
    calc
      _ = C * s ^ 2 * (len p.l * W z) := by
        rw [Real.sqrt_div hnp.le]
        unfold W z
        field_simp
        rw [Real.sq_sqrt hnp.le]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ C * s ^ 2)).trans_eq (by ring)
  calc
    _ = ∑ p ∈ S, cross D 0 a r p := (sum_subset (filter_subset _ _) fun p hp' hne => by
      by_contra hh; exact hne (mem_filter.mpr ⟨hp', hh⟩)).symm
    _ ≤ ∑ p ∈ S, C * 64 * s ^ 2 * mass (I p) W := sum_le_sum he
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold outside mass
      rw [← mul_sum, ← sum_biUnion (cross_disjoint h hp hpart hsep a r hr')]
      apply mul_le_mul_of_nonneg_left _ (by unfold len; positivity)
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold W; positivity)

/-- The sum of squared weights over one level of a tree is at most the sum over all
time cells at that level. -/
theorem tree_centers {B D : ℕ} {τ : ℤ} {V : Finset Tile} (hv : V ⊆ tiles B D τ)
    (t : Tile) (ht : ∀ p ∈ V, p.below t) (l : ℕ) (hl : ∀ p ∈ V, p.l = l)
    (x : Point D) : ∑ p ∈ V, weight l x (center D l p.j) ^ 2 ≤
      ∑ j ∈ range (width l), weight l x (center D l j) ^ 2 := by
  refine sum_le_sum_of_injOn Tile.j ?_ ?_ (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
  · intro p hp r hr hj
    have hh := (hl p hp).trans (hl r hr).symm
    have hb := same_base (hv hp) (hv hr) hh (ht _ hp).2 (ht _ hr).2
    cases p; cases r; simp_all only
  · intro j hj
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
    rw [mem_range, ← hl p hp]; exact (mem_tiles.mp (hv hp)).2.1

private theorem boundary_sum : ∃ C : ℝ, 0 < C ∧ ∀ {B D : ℕ} {τ : ℤ} {V : Finset Tile},
    V ⊆ tiles B D τ → ∀ t : Tile, (∀ p ∈ V, p.below t) →
      ∑ p ∈ V, outside D t p ≤ C * len t.l := by
  obtain ⟨A, hA, hwt⟩ := mass_weight_le
  obtain ⟨C, hC, hgrid⟩ := sum_centers_le
  refine ⟨4 * C * A, by positivity, ?_⟩
  intro B D τ V hV t ht
  rcases V.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · rw [sum_empty]; unfold len; positivity
  have hv := valid_top hV (mem_tops.mpr ⟨p, hp, ht _ hp⟩)
  let L := V.image Tile.l
  let u := center D t.l t.j
  let v := center D t.l (t.j + 1)
  have hlevel (l : ℕ) (hl : l ∈ L) :
      ∑ r ∈ V with r.l = l, outside D t r ≤ 2 * C * A * len l := by
    obtain ⟨p, hp, he⟩ := mem_image.mp hl
    have hdl : l ≤ D + 6 := by have := (mem_tiles.mp (hV hp)).1.2; omega
    let S := V.filter fun r => r.l = l
    have hs : S ⊆ V := filter_subset _ _
    let W := fun (x : Point D) => weight l x u ^ 2 + weight l x v ^ 2
    have hw (x : Point D) : 0 ≤ W x := by unfold W; positivity
    have hpoint (x : Point D) (hx : x ∈ (cell D t.l t.j)ᶜ) :
        ∑ r ∈ S, weight r.l x (center D r.l r.j) ^ 6 ≤ C * W x := by
      have he' := (tree_centers (hs.trans hV) t (fun r hr => ht r (hs hr)) l
        (fun r hr => (mem_filter.mp hr).2) x).trans (hgrid hdl x)
      apply le_trans _ (mul_le_mul_of_nonneg_right he' (hw x))
      rw [sum_mul]
      refine sum_le_sum fun r hr => ?_
      obtain ⟨hrV, hrl⟩ := mem_filter.mp hr
      have hj := (mem_tiles.mp (hV hrV)).2.1
      have hin := cell_subset (show r.l ≤ D + 6 by omega) (ht _ hrV).1
        (center_mem (by omega) hj)
      let z := center D r.l r.j
      have hm := weight_mem l x z
      have hz (w : Point D) (hg : gap x w ≤ gap x z) : weight l x z ≤ weight l x w := by
        rw [weight, weight, inv_le_inv₀ (by unfold gap len; positivity)
          (by unfold gap len; positivity)]
        gcongr
      have hW : weight l x z ^ 2 ≤ W x := by
        rcases boundary_gap hv.1 hv.2 (mem_compl.mp hx) hin with h | h
        · exact (pow_le_pow_left₀ hm.1 (hz u h) 2).trans (le_add_of_nonneg_right (sq_nonneg _))
        · exact (pow_le_pow_left₀ hm.1 (hz v h) 2).trans (le_add_of_nonneg_left (sq_nonneg _))
      rw [show r.l = l from hrl]
      have hx' : weight l x (center D l r.j) ^ 2 ≤ W x := by simpa only [z, hrl] using hW
      have hh := weight_mem l x (center D l r.j)
      apply le_trans _ (mul_le_mul_of_nonneg_left hx' (sq_nonneg _))
      rw [← pow_add]; exact pow_le_pow_of_le_one hh.1 hh.2 (by decide)
    unfold outside mass
    rw [← mul_sum, sum_comm]
    apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum hpoint)
      (show 0 ≤ len (D + 6) by unfold len; positivity))
    rw [← mul_sum, mul_left_comm]
    have h₁ := hwt hdl u
    have h₂ := hwt hdl v
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hw x))
        (by unfold len; positivity : 0 ≤ len (D + 6))) hC.le)
    unfold W
    rw [sum_add_distrib, mul_add]
    exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC.le).trans_eq (by ring)
  rw [← sum_fiberwise_of_maps_to (g := Tile.l) (t := L) (fun p hp => mem_image_of_mem Tile.l hp)]
  refine (sum_le_sum hlevel).trans ?_
  rw [← mul_sum]
  have he := sum_len_le L t.l (by
    intro l hl; obtain ⟨q, hq, rfl⟩ := mem_image.mp hl; exact (ht _ hq).1.1)
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * C * A)).trans_eq (by ring)

/-- The selected upper packets have squared norm bounded by size squared times top length. -/
private theorem separated_combine_le : ∃ C : ℝ, 0 < C ∧ ∀ {B D : ℕ} {τ : ℤ} {P R T : Finset Tile}
    {U : Tile → Finset Tile}, Fits B D → P ⊆ tiles B D τ → Partition P R T U →
    Separated D T U → ∀ {s : ℝ} {a : Tile → ℂ}, 0 < s → Size a P s →
    mass (D := D) univ (fun x => ‖∑ t ∈ T, combine a 0 (upper t (U t)) x‖ ^ 2) ≤
      C * s ^ 2 * ∑ t ∈ T, len t.l := by
  classical
  obtain ⟨A, hA, hg⟩ := gram_bound
  obtain ⟨C, hC, hc⟩ := cross_row
  obtain ⟨E, hE, he⟩ := boundary_sum
  refine ⟨A + 2 * C * E, by positivity, ?_⟩
  intro B D τ P R T U h hP hpart hsep s a hs ha
  have hv := (selected_sub hpart).trans hP
  have hsum (x : Point D) : (∑ t ∈ T, combine a 0 (upper t (U t)) x) =
      combine a 0 (selected T U) x := (selected_sum hpart (fun p => a p * packet 0 p x)).symm
  simp_rw [hsum]
  apply (hg h hv a 0).trans
  have hd : ∑ p ∈ selected T U, ‖a p‖ ^ 2 ≤ s ^ 2 * ∑ t ∈ T, len t.l := by
    rw [selected_sum hpart, mul_sum]
    refine sum_le_sum fun t ht => ?_
    rw [upper_energy_eq a t (hpart.below _ ht)]
    exact (upperEnergy_mono (hpart.subset ht) _ _).trans (ha t)
  have hoff : ∑ r ∈ selected T U, ∑ p ∈ selected T U, cross D 0 a r p ≤
      C * s ^ 2 * (E * ∑ t ∈ T, len t.l) := by
    rw [selected_sum hpart, mul_sum, mul_sum]
    refine sum_le_sum fun t ht => ?_
    apply (sum_le_sum (hc h hP hpart hsep hs ha t ht)).trans
    rw [← mul_sum]
    have hu : upper t (U t) ⊆ U t := filter_subset _ _
    exact mul_le_mul_of_nonneg_left (he (hu.trans ((hpart.subset ht).trans hP)) t
      (fun p hp => hpart.below t ht p (hu hp))) (by positivity)
  exact (add_le_add (mul_le_mul_of_nonneg_left hd hA.le)
    (mul_le_mul_of_nonneg_left hoff zero_le_two)).trans_eq (by ring)

/-- For inputs of normalized norm at most one on a grid fitting the frequency range,
halving a positive size bound `s` costs at most a constant times `1/s²` in top length. -/
theorem size_packing : ∃ C : ℝ, 0 < C ∧ ∀ {B D : ℕ} {τ : ℤ} {P : Finset Tile}
    {f : Point D → ℂ}, Fits B D → P ⊆ tiles B D τ → mass univ (fun x => ‖f x‖ ^ 2) ≤ 1 →
    ∀ s : ℝ, 0 < s → Size (coeff f) P s →
    ∃ R T U, Partition P R T U ∧ Size (coeff f) R (s / 2) ∧ s ^ 2 * ∑ t ∈ T, len t.l ≤ C := by
  obtain ⟨C, hC, hgram⟩ := separated_combine_le
  refine ⟨16 * C, by positivity, ?_⟩
  intro B D τ P f h hP hf s hs hsize
  obtain ⟨R, T, U, hpart, hR, hsep, he⟩ := select_size (coeff f) hP s
  refine ⟨R, T, U, hpart, hR, ?_⟩
  let G := fun x : Point D => ∑ t ∈ T, combine (coeff f) 0 (upper t (U t)) x
  let W := ∑ t ∈ T, len t.l
  have hW : 0 ≤ W := by unfold W len; positivity
  have hG : mass univ (fun x => ‖G x‖ ^ 2) ≤ C * s ^ 2 * W := hgram h hP hpart hsep hs hsize
  have hcs : ‖pair f G‖ ^ 2 ≤ C * s ^ 2 * W := by
    exact (pair_cs _ _).trans ((mul_le_of_le_one_left (by unfold mass len; positivity) hf).trans hG)
  have hpair : pair f G = ↑(∑ t ∈ T, upperEnergy (coeff f) (U t) t) := by
    unfold G
    rw [pair_sum_right _ (fun t => combine (coeff f) 0 (upper t (U t))), Complex.ofReal_sum]
    refine sum_congr rfl fun t ht => ?_
    rw [← upper_energy_eq _ _ (hpart.below t ht), Complex.ofReal_sum]
    unfold combine
    rw [pair_sum_right _ (fun p x => coeff f p * packet 0 p x)]
    refine sum_congr rfl fun p _ => ?_
    rw [pair_mul_right, mul_comm]
    exact (Complex.mul_conj (coeff f p)).trans (by rw [Complex.normSq_eq_norm_sq])
  have hmin : (s / 2) ^ 2 * W ≤ ‖pair f G‖ := by
    rw [hpair, Complex.norm_real, Real.norm_eq_abs]
    apply le_trans _ (le_abs_self _)
    unfold W; rw [mul_sum]
    exact sum_le_sum fun t ht => (he _ ht).le
  have hbd := (pow_le_pow_left₀ (by positivity) hmin 2).trans hcs
  change s ^ 2 * W ≤ 16 * C
  by_cases hw : W = 0
  · rw [hw, mul_zero]; positivity
  apply (mul_le_mul_iff_right₀ (show 0 < s ^ 2 * W from mul_pos (by positivity)
    (lt_of_le_of_ne hW (Ne.symm hw)))).mp
  linarith

end MathlibExt.Analysis.HarmonicAnalysis.Carleson
