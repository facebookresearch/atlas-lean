/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BoundedBurnside.Stage
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Classes of short elements and their axes
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ : ℝ}

-- A class is the centralizer of an element of displacement at most `L` somewhere
-- whose `n`-th power is nontrivial.
def IsClass (d : Γ → Γ → ℝ) (n : ℕ) (L : ℝ) (E : Subgroup Γ) : Prop :=
  ∃ h p : Γ, d p (h * p) ≤ L ∧ h ^ n ≠ 1 ∧ E = Subgroup.centralizer {h}

-- Axis points for elements of `E`, with tolerance 40.
def ax (d : Γ → Γ → ℝ) (E : Subgroup Γ) : Set Γ := {p | ∃ g ∈ E, OnAx d 40 g p}

-- Signed difference of the positions of `y` and `y'` along `(p,q)`.
noncomputable def tw (d : Γ → Γ → ℝ) (p q y y' : Γ) : ℝ := pos d p q y' - pos d p q y

omit [Group Γ] in
theorem tw_eq (p q y y' : Γ) : tw d p q y y' = ((d p y' - d q y') - (d p y - d q y)) / 2 := by
  unfold tw pos; ring

omit [Group Γ] in
theorem tw_add (p q r y y' : Γ) : tw d p r y y' = tw d p q y y' + tw d q r y y' := by
  simp only [tw_eq]; ring

omit [Group Γ] in
theorem tw_self (p y y' : Γ) : tw d p p y y' = 0 := by simp only [tw_eq]; ring

omit [Group Γ] in
theorem tw_swap (p q y y' : Γ) : tw d q p y y' = tw d p q y' y := by simp only [tw_eq]; ring

theorem LHyp.tw_mul {δ : ℝ} (H : LHyp d δ) (g p q y y' : Γ) :
    tw d (g * p) (g * q) (g * y) (g * y') = tw d p q y y' := by
  simp only [tw_eq, H.inv]

theorem LHyp.tw_le {δ : ℝ} (H : LHyp d δ) (p q y y' : Γ) : tw d p q y y' ≤ d p q := by
  rw [tw_eq]
  have t1 := H.hyp.tri p q y'
  have t2 := H.hyp.tri q p y
  have e := H.hyp.symm q p
  linarith

namespace Stage

variable (hS : Stage n L Δ τ d) (hC : Const n L Δ τ) {E E' : Subgroup Γ}
include hS hC

theorem class_commute (hE : IsClass d n L E) {s t : Γ} (hs : s ∈ E) (ht : t ∈ E) :
    Commute s t := by
  obtain ⟨h, p, hp, hh, rfl⟩ := hE
  exact hS.commute_of_commute hC hh hp (Subgroup.mem_centralizer_singleton_iff.1 hs)
    (Subgroup.mem_centralizer_singleton_iff.1 ht)

theorem class_mem (hE : IsClass d n L E) {s t : Γ} (hs : s ∈ E) (hs1 : s ≠ 1)
    (ht : Commute t s) : t ∈ E := by
  obtain ⟨h, p, hp, hh, rfl⟩ := hE
  exact Subgroup.mem_centralizer_singleton_iff.2 (hS.commute_of_commute_ne hC hh hp
    (Subgroup.mem_centralizer_singleton_iff.1 hs) hs1 ht)

theorem class_pow (hE : IsClass d n L E) {s : Γ} (hs : s ∈ E) (hs1 : s ≠ 1) : s ^ n ≠ 1 := by
  obtain ⟨h, p, hp, hh, rfl⟩ := hE
  exact hS.pow_ne_one hC hh (by linarith [hC.L_ge])
    (Subgroup.mem_centralizer_singleton_iff.1 hs) hs1

theorem class_eq (hE : IsClass d n L E) (hE' : IsClass d n L E') {s : Γ} (hs : s ∈ E)
    (hs' : s ∈ E') (hs1 : s ≠ 1) : E = E' :=
  le_antisymm (fun _ ht => hS.class_mem hC hE' hs' hs1 (hS.class_commute hC hE ht hs))
    (fun _ ht => hS.class_mem hC hE hs hs1 (hS.class_commute hC hE' ht hs'))

-- Normalizer of a class.
theorem class_conj (hE : IsClass d n L E) {t : Γ} (ht : ∀ s ∈ E, t * s * t⁻¹ ∈ E) : t ∈ E := by
  obtain ⟨h, p, hp, hh, rfl⟩ := hE
  exact Subgroup.mem_centralizer_singleton_iff.2 (hS.commute_of_conj hC hh hp
    (Subgroup.mem_centralizer_singleton_iff.1
      (ht h (Subgroup.mem_centralizer_singleton_iff.2 (Commute.refl h)))))

theorem class_short (hE : IsClass d n L E) : ∃ h ∈ E, h ^ n ≠ 1 ∧ h ≠ 1 ∧
    ∀ p ∈ ax d E, d p (h * p) ≤ L + 50 := by
  have hE0 := hE
  obtain ⟨h, p, hp, hh, rfl⟩ := hE
  have hmem : h ∈ Subgroup.centralizer {h} :=
    Subgroup.mem_centralizer_singleton_iff.2 (Commute.refl h)
  refine ⟨h, hmem, hh, ?_, ?_⟩
  · rintro rfl; exact hh (one_pow n)
  · rintro q ⟨g, hg, hq⟩
    have := hq.disp_le hS.lhyp (by norm_num) (hS.class_commute hC hE0 hmem hg) p
    linarith

theorem ax_nonempty (hE : IsClass d n L E) : (ax d E).Nonempty := by
  obtain ⟨h, p, hp, hh, rfl⟩ := hE
  obtain ⟨g, p', hgh, -, h1, -⟩ := hS.exists_axis_pt hC hh (p := p) (by linarith [hC.L_ge])
  exact ⟨p', g, Subgroup.mem_centralizer_singleton_iff.2 hgh, h1⟩

omit hC in
theorem ax_mul (hE : ∀ s ∈ E, ∀ t ∈ E, Commute s t) {p s : Γ} (hp : p ∈ ax d E) (hs : s ∈ E) :
    s * p ∈ ax d E := by
  obtain ⟨g, hg, h1⟩ := hp
  exact ⟨g, hg, h1.commute hS.lhyp (hE s hs g hg)⟩

theorem near_ax (hE : IsClass d n L E) {h p : Γ} (hh : h ∈ E) (h1 : h ≠ 1)
    (hp : d p (h * p) ≤ 10 * L) : ∃ p' ∈ ax d E, d p p' ≤ 6 * L := by
  obtain ⟨g, p', hgh, -, h2, h3⟩ := hS.exists_axis_pt hC (hS.class_pow hC hE hh h1) hp
  exact ⟨p', ⟨g, hS.class_mem hC hE hh h1 hgh, h2⟩, h3⟩

-- Axis estimates for a common power at two points.
theorem common_axis (hE : IsClass d n L E) {p q h : Γ} (hp : p ∈ ax d E) (hq : q ∈ ax d E)
    (hh : h ∈ E) (h1 : h ≠ 1) (A : ℝ) : ∃ j : ℕ, OnAx d 164 (h ^ j) p ∧ OnAx d 164 (h ^ j) q ∧
      A ≤ d p (h ^ j * p) := by
  have hn := hS.class_pow hC hE hh h1
  obtain ⟨g, hg, hp⟩ := hp
  obtain ⟨g', hg', hq⟩ := hq
  obtain ⟨j₁, hj₁⟩ := hp.pow_onAx hS.lhyp (hS.class_commute hC hE hh hg) hC.τ_pos
    (hS.lox_of_ne hn p) A
  obtain ⟨j₂, hj₂⟩ := hq.pow_onAx hS.lhyp (hS.class_commute hC hE hh hg') hC.τ_pos
    (hS.lox_of_ne hn q) A
  exact ⟨max j₁ j₂, (hj₁ _ (le_max_left _ _)).1, (hj₂ _ (le_max_right _ _)).1,
    (hj₁ _ (le_max_left _ _)).2⟩

theorem ax_quasiconvex (hE : IsClass d n L E) {p q m : Γ} (hp : p ∈ ax d E) (hq : q ∈ ax d E)
    {e : ℝ} (he : 0 ≤ e) (hm : d p m + d m q ≤ d p q + e) :
    ∃ m' ∈ ax d E, d m m' ≤ 349 + e := by
  obtain ⟨h, hh, -, h1, -⟩ := hS.class_short hC hE
  obtain ⟨j, hp', hq', -⟩ := hS.common_axis hC hE hp hq hh h1 0
  obtain ⟨i, m', h2, h3⟩ := hp'.quasiconvex hS.lhyp hS.geo (by norm_num) hq' he hm
  exact ⟨m', ⟨_, E.pow_mem (E.pow_mem hh j) i, h2⟩, by linarith⟩

theorem class_overlap (hE : IsClass d n L E) (hE' : IsClass d n L E') {x y p q p' q' : Γ}
    (hp : p ∈ ax d E) (hq : q ∈ ax d E) (hp' : p' ∈ ax d E') (hq' : q' ∈ ax d E')
    (h1 : d x p ≤ L) (h2 : d y q ≤ L) (h3 : d x p' ≤ L) (h4 : d y q' ≤ L) (hxy : Δ ≤ d x y) :
    E = E' := by
  have hL := hC.L_ge
  have H := hS.lhyp
  obtain ⟨h, hh, -, hh1, hh2⟩ := hS.class_short hC hE
  obtain ⟨h', hh', -, hh1', hh2'⟩ := hS.class_short hC hE'
  have key : ∀ {x p u : Γ}, d p (u * p) ≤ L + 50 → d x p ≤ L → d x (u * x) ≤ 10 * L := by
    intro x p u a b
    have t1 := H.hyp.tri x p (u * x)
    have t2 := H.hyp.tri p (u * p) (u * x)
    have e1 := H.inv u p x
    have e2 := H.hyp.symm p x
    linarith
  have hc := hS.overlap h h' x y (key (hh2 p hp) h1) (key (hh2 q hq) h2) (key (hh2' p' hp') h3)
    (key (hh2' q' hq') h4) hxy
  exact hS.class_eq hC hE hE' hh (hS.class_mem hC hE' hh' hh1' hc) hh1

-- Passage near an axis.
theorem pass (hE : IsClass d n L E) {p q y y' m : Γ} (hy : y ∈ ax d E) (hy' : y' ∈ ax d E)
    (hm : d p m + d m q ≤ d p q + 1) (h1 : pos d p q y ≤ pos d p q m)
    (h2 : pos d p q m ≤ pos d p q y') (h3 : 1 < tw d p q y y') : ∃ m' ∈ ax d E, d m m' ≤ 357 := by
  have := hS.lhyp.hyp.between hm h1 h2 (by unfold tw at h3; linarith)
  obtain ⟨m', h4, h5⟩ := hS.ax_quasiconvex hC hE hy hy' (m := m) (e := 8) (by norm_num)
    (by linarith)
  exact ⟨m', h4, by linarith⟩

omit hC in
theorem exists_pos (p q : Γ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ d p q) : ∃ m,
    d p m + d m q ≤ d p q + 1 ∧ |d p m - t| ≤ 1 ∧ |pos d p q m - t| ≤ 2 := by
  obtain ⟨m, h2, h3⟩ := hS.geo p q t h0 h1
  refine ⟨m, h3, h2, ?_⟩
  have t1 := hS.lhyp.hyp.tri p m q
  have e1 := hS.lhyp.hyp.symm m q
  rw [abs_le] at h2 ⊢
  unfold pos
  constructor <;> linarith

omit hC in
theorem pos_nonneg (p q y : Γ) : 0 ≤ pos d p q y := by
  have := hS.lhyp.hyp.tri q p y
  have e := hS.lhyp.hyp.symm p q
  unfold pos
  linarith

omit hC in
theorem pos_le (p q y : Γ) : pos d p q y ≤ d p q := by
  have := hS.lhyp.hyp.tri p q y
  unfold pos
  linarith

theorem exists_pass (hE : IsClass d n L E) {p q y y' : Γ} (hy : y ∈ ax d E) (hy' : y' ∈ ax d E)
    {t : ℝ} (h1 : pos d p q y + 2 ≤ t) (h2 : t ≤ pos d p q y' - 2) :
    ∃ m m', d p m + d m q ≤ d p q + 1 ∧ |d p m - t| ≤ 1 ∧ m' ∈ ax d E ∧ d m m' ≤ 357 := by
  obtain ⟨m, a1, a2, a3⟩ := hS.exists_pos p q t (by linarith [hS.pos_nonneg p q y])
    (by linarith [hS.pos_le p q y'])
  rw [abs_le] at a3
  obtain ⟨m', b1, b2⟩ := hS.pass hC hE hy hy' a1 (by linarith) (by linarith)
    (by unfold tw; linarith)
  exact ⟨m, m', a1, a2, b1, b2⟩

-- Bounded projections between distinct classes.
theorem tw_le_of_ne (hE : IsClass d n L E) (hE' : IsClass d n L E') (hne : E ≠ E')
    {y y' z z' : Γ} (hy : y ∈ ax d E) (hy' : y' ∈ ax d E) (hz : z ∈ ax d E') (hz' : z' ∈ ax d E') :
    tw d z z' y y' ≤ 2 * Δ := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have H := hS.lhyp
  by_contra hc
  push Not at hc
  unfold tw at hc
  obtain ⟨m, m', a1, a2, a3, a4⟩ := hS.exists_pass hC hE hy hy' (p := z) (q := z')
    (t := pos d z z' y + 2) le_rfl (by linarith)
  obtain ⟨r, r', b1, b2, b3, b4⟩ := hS.exists_pass hC hE hy hy' (p := z) (q := z')
    (t := pos d z z' y' - 2) (by linarith) le_rfl
  obtain ⟨m'', c1, c2⟩ := hS.ax_quasiconvex hC hE' hz hz' (e := 1) (by norm_num) a1
  obtain ⟨r'', d1, d2⟩ := hS.ax_quasiconvex hC hE' hz hz' (e := 1) (by norm_num) b1
  rw [abs_le] at a2 b2
  have t1 := H.hyp.tri z m r
  exact hne (hS.class_overlap hC hE hE' a3 b3 c1 d1 (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith))

-- Behrstock inequality.
theorem behrstock (hE : IsClass d n L E) (hE' : IsClass d n L E') (hne : E ≠ E')
    {y y' w x x' z q : Γ} (hy : y ∈ ax d E) (hy' : y' ∈ ax d E) (hw : w ∈ ax d E)
    (hx : x ∈ ax d E') (hx' : x' ∈ ax d E') (hz : z ∈ ax d E') (h : 3 * Δ < tw d z q y y') :
    tw d w q x x' ≤ 3 * Δ := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have H := hS.lhyp
  by_contra hc
  push Not at hc
  obtain ⟨m₀, y₀, a1, a2, a3, a4⟩ := hS.exists_pass hC hE hy hy' (p := z) (q := q)
    (t := pos d z q y + 2) le_rfl (by unfold tw at h; linarith)
  obtain ⟨m₁, y₁, b1, b2, b3, b4⟩ := hS.exists_pass hC hE hy hy' (p := z) (q := q)
    (t := pos d z q y' - 2) (by unfold tw at h; linarith) le_rfl
  have h1 := hS.tw_le_of_ne hC hE' hE hne.symm hx hx' hw b3
  rw [tw_add w y₁ q] at hc
  have h2 : Δ < tw d y₁ q x x' := by linarith
  obtain ⟨m₂, x₀, c1, c2, c3, c4⟩ := hS.exists_pass hC hE' hx hx' (p := y₁) (q := q)
    (t := pos d y₁ q x' - 2) (by unfold tw at h2; linarith) le_rfl
  have h3 := hS.tw_le_of_ne hC hE hE' hne a3 b3 hz c3
  rw [tw_eq] at h3
  rw [abs_le] at a2 b2 c2
  unfold tw at h h2
  have p1 := hS.pos_nonneg y₁ q x
  have t1 := H.hyp.tri m₀ m₁ q
  have t2 := H.hyp.tri z m₀ q
  have t3 := H.hyp.tri z m₁ q
  have t4 := H.hyp.tri m₀ m₂ q
  have t5 := H.hyp.tri y₁ m₁ q
  have t6 := H.hyp.tri z m₀ m₁
  have t7 := H.hyp.tri m₀ y₀ m₂
  have t8 := H.hyp.tri y₀ x₀ m₂
  have t9 := H.hyp.tri y₁ m₂ x₀
  have t10 := H.hyp.tri z y₁ m₁
  have t11 := H.hyp.tri z m₀ y₀
  have e1 := H.hyp.symm x₀ m₂
  have e2 := H.hyp.symm y₁ m₁
  have e3 := H.hyp.symm x₀ y₀
  have e4 := H.hyp.symm x₀ y₁
  linarith

-- Finiteness of large projections.
theorem finite_axes (p q : Γ) : {E : Subgroup Γ | IsClass d n L E ∧
    ∃ y ∈ ax d E, ∃ y' ∈ ax d E, 2 * Δ < tw d p q y y'}.Finite := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have H := hS.lhyp
  choose! m hm using fun t : ℝ => fun h : 0 ≤ t ∧ t ≤ d p q => hS.exists_pos p q t h.1 h.2
  set N := ⌈d p q⌉₊ + 1 with hN
  have hfin : (⋃ i ∈ Finset.range N, ⋃ j ∈ Finset.range N, {E : Subgroup Γ | IsClass d n L E ∧
      Δ ≤ d (m i) (m j) ∧ (∃ a ∈ ax d E, d (m i) a ≤ L) ∧ ∃ a ∈ ax d E, d (m j) a ≤ L}).Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun i _ =>
      Set.Finite.biUnion (Finset.finite_toSet _) fun j _ => Set.Subsingleton.finite ?_
    rintro E ⟨hE, h1, ⟨a, ha, ha'⟩, b, hb, hb'⟩ E' ⟨hE', -, ⟨a₂, ha₂, ha₂'⟩, b₂, hb₂, hb₂'⟩
    exact hS.class_overlap hC hE hE' ha hb ha₂ hb₂ ha' hb' ha₂' hb₂' h1
  refine hfin.subset ?_
  rintro E ⟨hE, y, hy, y', hy', h⟩
  have h0 := hS.pos_nonneg p q y
  have h1 := hS.pos_le p q y'
  have hw := h
  unfold tw at h
  -- the integer positions just inside the interval followed by the segment
  obtain ⟨i, hi⟩ : ∃ i : ℕ, i = ⌈pos d p q y + 2⌉₊ := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = ⌊pos d p q y' - 2⌋₊ := ⟨_, rfl⟩
  have i1 : pos d p q y + 2 ≤ i := by rw [hi]; exact Nat.le_ceil _
  have i2 : (i : ℝ) < pos d p q y + 2 + 1 := by rw [hi]; exact Nat.ceil_lt_add_one (by linarith)
  have j1 : (j : ℝ) ≤ pos d p q y' - 2 := by rw [hj]; exact Nat.floor_le (by linarith)
  have j2 : pos d p q y' - 2 < j + 1 := by rw [hj]; exact Nat.lt_floor_add_one _
  have hNr : d p q ≤ N - 1 := by
    rw [hN]; push_cast; linarith [Nat.le_ceil (d p q)]
  have hiN : i < N := by
    have : (i : ℝ) < N := by linarith
    exact_mod_cast this
  have hjN : j < N := by
    have : (j : ℝ) < N := by linarith
    exact_mod_cast this
  obtain ⟨a1, a2, a3⟩ := hm i ⟨by linarith, by linarith⟩
  obtain ⟨b1, b2, b3⟩ := hm j ⟨by linarith, by linarith⟩
  rw [abs_le] at a2 a3 b2 b3
  obtain ⟨a, c1, c2⟩ := hS.pass hC hE hy hy' a1 (by linarith) (by linarith) (by linarith)
  obtain ⟨b, d1, d2⟩ := hS.pass hC hE hy hy' b1 (by linarith) (by linarith) (by linarith)
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
  refine ⟨i, hiN, j, hjN, hE, ?_, ⟨a, c1, by linarith⟩, b, d1, by linarith⟩
  have t := H.hyp.tri p (m i) (m j)
  linarith

end Stage

end MathlibExt.GroupTheory.BoundedBurnside
