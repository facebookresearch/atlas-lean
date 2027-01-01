/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.Internal.EvenPositions
import Mathlib.Tactic

/-!
# Motions in the quotient distance and fixed classes, exponent `2 ^ k`

Fixing a class here only implies membership in `elemOf h` modulo the relators, not commutation.

The stage estimates use `EStageFull` and `ESConst` unless otherwise indicated.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ ρ : ℝ}

/-- `g` moves `x` and `y` by at most `M` in the quotient distance. -/
def EMoves (d : Γ → Γ → ℝ) (n : ℕ) (L ρ M : ℝ) (x y g : Γ) : Prop :=
  edq d n L ρ x (g * x) ≤ M ∧ edq d n L ρ y (g * y) ≤ M

/-- A class is visible at threshold `M` if every element moving both ends by at most `M`
maps it to a crossed class. -/
def EVisibleM {δ : ℝ} (H : LHyp d δ) (ρ M : ℝ) (x y : Γ) (E : EAxisId d n L) : Prop :=
  ∀ g, EMoves d n L ρ M x y g → ECrossed H ρ x y (ecj H g E)

/-- Visibility at the threshold used to control fixed classes. -/
abbrev EVisible {δ : ℝ} (H : LHyp d δ) (ρ : ℝ) (x y : Γ) (E : EAxisId d n L) : Prop :=
  EVisibleM H ρ (1000 * L * ρ) x y E

/-- The change of the coordinate of a class under an element. -/
private noncomputable def edisplacement {δ : ℝ} (H : LHyp d δ) (ρ : ℝ) (x g : Γ)
    (E : EAxisId d n L) : ℝ :=
  ecoord ρ x (ecj H g E) - ecoord ρ x E

namespace EStageFull

variable (hS : EStageFull n L Δ τ d) (hC : ESConst n L Δ τ ρ)
include hS hC

/-- Displacement bounds add up under products. -/
theorem _root_.MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.EMoves.mul
    {x y g h : Γ} {M N : ℝ}
    (hg : EMoves d n L ρ M x y g) (hh : EMoves d n L ρ N x y h) :
    EMoves d n L ρ (M + N) x y (g * h) := by
  have key : ∀ z, edq d n L ρ z (g * z) ≤ M → edq d n L ρ z (h * z) ≤ N →
      edq d n L ρ z (g * h * z) ≤ M + N := by
    intro z h1 h2
    have t := (hS.edq_hyp hC).tri z (g * z) (g * (h * z))
    rw [edq_mul hS.lhyp (by linarith [hC.rho_ge] : 0 ≤ ρ)] at t
    rw [mul_assoc]; linarith
  exact ⟨key x hg.1 hh.1, key y hg.2 hh.2⟩

omit hS hC in
/-- Displacement bounds can be weakened. -/
theorem _root_.MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.EMoves.mono
    {x y g : Γ} {M N : ℝ}
    (hg : EMoves d n L ρ M x y g) (h : M ≤ N) : EMoves d n L ρ N x y g :=
  ⟨hg.1.trans h, hg.2.trans h⟩

omit hS in
/-- The product bound of the scales. -/
theorem _root_.MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.ESConst.prod :
    10000 * ρ ≤ L * ρ := by
  exact mul_le_mul_of_nonneg_right hC.L_ge (by linarith [hC.rho_ge])

/-- A visible class is crossed. -/
private theorem visible_crossed {x y : Γ} {E : EAxisId d n L} (he : EVisible hS.lhyp ρ x y E) :
    ECrossed hS.lhyp ρ x y E := by
  have ht : EMoves d n L ρ (1000 * L * ρ) x y 1 := by
    simp only [EMoves, one_mul, (hS.edq_hyp hC).self]
    constructor <;> linarith [hC.rho_ge, hC.prod]
  simpa only [ecj_one] using he 1 ht

/-- On a lift with `edc ≤ edq + 1`, suppose `E,F` are visible at coordinate distance at least
`5000 * L * ρ`. If `g`, `h` and `g * h` each move both ends by at most `1000 * L * ρ` in the
quotient distance, the shifts of `E` add to within `6`. -/
private theorem shift_add {x y : Γ} (hmin : edc d n L ρ x y ≤ edq d n L ρ x y + 1)
    {E F : EAxisId d n L} (he : EVisible hS.lhyp ρ x y E) (hf : EVisible hS.lhyp ρ x y F)
    (hd : 5000 * L * ρ ≤ |ecoord ρ x E - ecoord ρ x F|) {g h : Γ}
    (hg : EMoves d n L ρ (1000 * L * ρ) x y g) (hh : EMoves d n L ρ (1000 * L * ρ) x y h)
    (hgh : EMoves d n L ρ (1000 * L * ρ) x y (g * h)) :
    |edisplacement hS.lhyp ρ x (g * h) E - edisplacement hS.lhyp ρ x g E -
      edisplacement hS.lhyp ρ x h E| ≤ 6 := by
  have h1 := hS.visible_crossed hC he
  have h2 := hS.visible_crossed hC hf
  have h3 := he _ hgh
  rw [← ecj_ecj] at h3
  have h4 := hS.parallel_shift hC hmin h1 h2 (he _ hg) (hf _ hg)
    (by linarith [hg.1, hC.prod, hC.rho_ge])
  have h5 : 2 * edq d n L ρ x (g * x) < |ecoord ρ x (ecj hS.lhyp h E) - ecoord ρ x F| := by
    have t := abs_sub_le (ecoord ρ x E) (ecoord ρ x (ecj hS.lhyp h E)) (ecoord ρ x F)
    rw [abs_sub_comm (ecoord ρ x E) (ecoord ρ x (ecj hS.lhyp h E))] at t
    linarith only [t, hd, hg.1, hh.1, hS.coord_move hC x h E, hC.prod, hC.rho_ge]
  have h6 := hS.parallel_shift hC hmin (he _ hh) h2 h3 (hf _ hg) h5
  rw [abs_le] at h4 h6 ⊢
  unfold edisplacement
  rw [← ecj_ecj]
  constructor <;> linarith only [h4, h6]

end EStageFull

/-- `g` fixes the class `E` modulo the relators. -/
def EFixes {δ : ℝ} (H : LHyp d δ) (g : Γ) (E : EAxisId d n L) : Prop :=
  ∃ k ∈ rel d n L, ecj H k (ecj H g E) = E

namespace EStageFull

variable (hS : EStageFull n L Δ τ d) (hC : ESConst n L Δ τ ρ)
include hS hC

omit hC in
/-- Fixing a class modulo the relators passes to its conjugates by relators. -/
theorem fixes_cj {g k : Γ} {F : EAxisId d n L} (hf : EFixes hS.lhyp g F)
    (hk : k ∈ rel d n L) : EFixes hS.lhyp g (ecj hS.lhyp k F) := by
  obtain ⟨l, hl, he⟩ := hf
  have hm := (rel_normal (n := n) (L := L) hS.lhyp).conj_mem _ (inv_mem hk) g
  refine ⟨k * l * (g * k⁻¹ * g⁻¹), mul_mem (mul_mem hk hl) hm, ?_⟩
  rw [ecj_ecj, ecj_ecj, show k * l * (g * k⁻¹ * g⁻¹) * g * k = k * (l * g) by group,
    ← ecj_ecj, ← ecj_ecj _ l g, he]

/-- An element fixing a class modulo the relators lies in it modulo the relators. -/
theorem mem_of_fixes {g : Γ} {F : EAxisId d n L} (hf : EFixes hS.lhyp g F) :
    ∃ l ∈ rel d n L, l * g ∈ F.1 := by
  obtain ⟨l, hl, he⟩ := hf
  rw [ecj_ecj] at he
  obtain ⟨h, p, -, hhn, hF⟩ := F.2
  have hlox := hS.toEStage.lox_of_ne hhn
  refine ⟨l, hl, ?_⟩
  have key : ∀ x ∈ F.1, l * g * x * (l * g)⁻¹ ∈ F.1 := by
    intro x hx
    have : l * g * x * (l * g)⁻¹ ∈ (ecj hS.lhyp (l * g) F).1 := by
      change _ ∈ conjS _ _
      rw [mem_conjS, show (l * g)⁻¹ * (l * g * x * (l * g)⁻¹) * (l * g) = x by group]
      exact hx
    rwa [he] at this
  have hhF : h ∈ F.1 := hF ▸ mem_elemOf_self h
  have h1 := key h hhF
  rw [hF] at h1 ⊢
  exact hS.toEStage.mem_elemOf_of_conj hC.pos hC.τ_pos h1

end EStageFull

namespace EStageFull

variable (hS : EStageFull n L Δ τ d) (hC : ESConst n L Δ τ ρ)
include hS hC

/-- Suppose `E` is visible on a lift with `edc ≤ edq + 1` and a second visible class lies at
coordinate distance at least `5000 * L * ρ` from `E`. The commutator of two elements moving both
ends by at most `200 * L * ρ` in the quotient distance fixes `E` modulo the relators. -/
theorem fixed_comm {x y : Γ} (hmin : edc d n L ρ x y ≤ edq d n L ρ x y + 1)
    {E F : EAxisId d n L} (he : EVisible hS.lhyp ρ x y E) (hf : EVisible hS.lhyp ρ x y F)
    (hd : 5000 * L * ρ ≤ |ecoord ρ x E - ecoord ρ x F|) {g h : Γ}
    (hg : EMoves d n L ρ (200 * L * ρ) x y g) (hh : EMoves d n L ρ (200 * L * ρ) x y h) :
    EFixes hS.lhyp ((h * g)⁻¹ * (g * h)) E := by
  have b : 200 * L * ρ + 200 * L * ρ ≤ 1000 * L * ρ := by linarith [hC.rho_ge, hC.prod]
  have b' : 200 * L * ρ ≤ 1000 * L * ρ := by linarith [hC.rho_ge, hC.prod]
  have hgh := (hg.mul hS hC hh).mono b
  have hhg := (hh.mul hS hC hg).mono b
  have a := hS.shift_add hC hmin he hf hd (hg.mono b') (hh.mono b') hgh
  have c := hS.shift_add hC hmin he hf hd (hh.mono b') (hg.mono b') hhg
  rw [abs_le] at a c
  unfold edisplacement at a c
  obtain ⟨k, hk, heq⟩ := hS.same_coord hC hmin (he _ hgh) (he _ hhg)
    (by rw [abs_lt]; constructor <;> linarith only [a, c, hC.rho_ge])
  have hK := (rel_normal (n := n) (L := L) hS.lhyp).conj_mem _ hk (h * g)⁻¹
  refine ⟨_, hK, ?_⟩
  rw [ecj_ecj, show (h * g)⁻¹ * k * (h * g)⁻¹⁻¹ * ((h * g)⁻¹ * (g * h)) =
    (h * g)⁻¹ * (k * (g * h)) by group, ← ecj_ecj, ← ecj_ecj _ k, heq, ecj_ecj, inv_mul_cancel,
    ecj_one]

end EStageFull

namespace EStageFull

variable (hS : EStageFull n L Δ τ d) (hC : ESConst n L Δ τ ρ)
include hS hC

/-- Repeated squares of an element whose `n`-th power is a relator move the ends of a segment
boundedly more. -/
private theorem pow_moves {x y u : Γ} (hu : u ^ n ∈ rel d n L)
    (hm : EMoves d n L ρ (200 * L * ρ) x y u) (i : ℕ) :
    EMoves d n L ρ (200 * L * ρ + i * (10 * ρ)) x y (u ^ (2 ^ i : ℕ)) := by
  have H : LHyp (edq d n L ρ) (10 * ρ) :=
    ⟨hS.edq_hyp hC, edq_mul hS.lhyp (by linarith [hC.rho_ge])⟩
  have key : ∀ (g : Γ), g ^ n ∈ rel d n L → ∀ p,
      edq d n L ρ p (g ^ 2 * p) ≤ edq d n L ρ p (g * p) + 10 * ρ := by
    intro g hg p
    have h := H.hyp.torsion (H.homog g p) hC.pos (by
      simp only [zpow_zero, one_mul, zpow_natCast]
      rw [edq_rel_right hS.lhyp (by linarith [hC.rho_ge]) hg, H.hyp.self])
    simpa only [zpow_zero, one_mul, zpow_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
      zpow_natCast] using h
  induction i with
  | zero => simpa using hm
  | succ i ih =>
    have hk : (u ^ (2 ^ i : ℕ)) ^ n ∈ rel d n L := by
      rw [← pow_mul, mul_comm, pow_mul]; exact pow_mem hu _
    rw [pow_succ, pow_mul, Nat.cast_succ]
    exact ⟨by linarith [ih.1, key _ hk x], by linarith [ih.2, key _ hk y]⟩

/-- Suppose `E` is visible on a lift with `edc ≤ edq + 1` and a second visible class lies at
coordinate distance at least `5000 * L * ρ` from `E`. An element moving both ends by at most
`200 * L * ρ` in the quotient distance whose `n`-th power is a relator fixes `E` modulo the
relators. -/
theorem fixed_torsion {x y : Γ} (hmin : edc d n L ρ x y ≤ edq d n L ρ x y + 1)
    {E F : EAxisId d n L} (he : EVisible hS.lhyp ρ x y E) (hf : EVisible hS.lhyp ρ x y F)
    (hd : 5000 * L * ρ ≤ |ecoord ρ x E - ecoord ρ x F|) {u : Γ}
    (hm : EMoves d n L ρ (200 * L * ρ) x y u) (hu : u ^ n ∈ rel d n L) : EFixes hS.lhyp u E := by
  have hρ := hC.rho_ge
  have hp := hC.prod
  have hL := hC.L_ge
  let I := ⌈L⌉₊
  have hI : L ≤ I := Nat.le_ceil _
  have hI' : (I : ℝ) < L + 1 := Nat.ceil_lt_add_one (by linarith)
  have bound : ∀ i ≤ I, EMoves d n L ρ (1000 * L * ρ) x y (u ^ (2 ^ i : ℕ)) := by
    intro i hi
    apply (hS.pow_moves hC hu hm i).mono
    have h : (i : ℝ) ≤ I := by exact_mod_cast hi
    linarith [mul_le_mul_of_nonneg_right (show (i : ℝ) ≤ L + 1 by linarith)
      (show 0 ≤ ρ by linarith)]
  have hm' : EMoves d n L ρ (1000 * L * ρ) x y u := hm.mono (by linarith)
  suffices |edisplacement hS.lhyp ρ x u E| < ρ from
    hS.same_coord hC hmin (he u hm') (hS.visible_crossed hC he) this
  by_contra! h
  have growth : ∀ i ≤ I, (2 : ℝ) ^ i * (ρ - 6) + 6 ≤
      |edisplacement hS.lhyp ρ x (u ^ (2 ^ i : ℕ)) E| := by
    intro i
    induction i with
    | zero => simpa using fun _ : 0 ≤ I => h
    | succ i ih =>
      intro hi
      have hi' := Nat.le_of_succ_le hi
      specialize ih hi'
      have h2 := bound (i + 1) hi
      rw [pow_succ (2 : ℕ), pow_mul, sq (u ^ (2 ^ i : ℕ))] at h2 ⊢
      have ha := hS.shift_add hC hmin he hf hd (bound _ hi') (bound _ hi') h2
      rw [abs_le] at ha
      rw [pow_succ]
      rcases le_abs.mp ih with h | h
      · exact le_abs.mpr (.inl (by linarith))
      · exact le_abs.mpr (.inr (by linarith))
  have h16 : 16 ≤ I := by exact_mod_cast (show (16 : ℝ) ≤ I by linarith)
  have hg : (2000 : ℝ) * I ≤ (2 : ℝ) ^ I := by
    suffices ∀ j : ℕ, 16 ≤ j → (2000 : ℝ) * j ≤ (2 : ℝ) ^ j from this I h16
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith [show (16 : ℝ) ≤ j by exact_mod_cast hj]
  have h1 := (growth I le_rfl).trans ((hS.coord_move hC x (u ^ (2 ^ I : ℕ)) E).trans
    (bound I le_rfl).1)
  have h2 := mul_le_mul_of_nonneg_right (show 2000 * L ≤ (2 : ℝ) ^ I by linarith)
    (show 0 ≤ ρ - 6 by linarith)
  linarith [mul_le_mul_of_nonneg_right hρ (show 0 ≤ L by linarith)]

end EStageFull

namespace EStageFull

variable (hS : EStageFull n L Δ τ d) (hC : ESConst n L Δ τ ρ)
include hS hC

/-- Positions of the two gates between a segment and an axis. -/
private theorem gate_interval {a b p q : Γ}
    (h1 : d b p + d p a ≤ d b a + 1500) (h2 : d a q + d q p ≤ d a p + 1500)
    (h3 : 20 * Δ ≤ d p q) :
    pos d b a p ≤ d b p ∧ d b p + 19 * Δ ≤ pos d b a q := by
  have H := hS.lhyp.hyp
  have h := H.tri b p a
  have h' := H.tri b q a
  have e := H.symm p a
  have e' := H.symm q a
  have e'' := H.symm q p
  unfold pos
  constructor <;> linarith [hC.L_ge, hC.Δ_ge]

/-- Let `v ∈ F` and let `b` be within `1` of minimising distance from `a` among axis points of
`F`. If the same axis points `y,y'` of a class `G ≠ F` give `tw ≥ 21 * Δ` for both ordered pairs
`(a,b)` and `(v*b,v*a)`, then `v ∈ G`. -/
theorem same_crossing_even {a b v : Γ} {G F : Subgroup Γ} (hG : IsEClass d n L G)
    (hF : IsEClass d n L F) (hne : G ≠ F) (hv : v ∈ F) (hb : b ∈ cax n d F)
    (hm : ∀ w ∈ cax n d F, d a b ≤ d a w + 1) {y y' : Γ} (hy : y ∈ cax n d G)
    (hy' : y' ∈ cax n d G) (h : 21 * Δ ≤ tw d a b y y')
    (h' : 21 * Δ ≤ tw d (v * b) (v * a) y y') : v ∈ G := by
  have H := hS.lhyp
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have axF : ∀ {s : Γ}, s ∈ F → s * b ∈ cax n d F := fun {s} hs => by
    have hc : conjS s F = F := by
      ext x
      rw [mem_conjS]
      constructor
      · intro hx
        have := F.mul_mem (F.mul_mem hs hx) (F.inv_mem hs)
        simpa [mul_assoc] using this
      · intro hx
        exact F.mul_mem (F.mul_mem (F.inv_mem hs) hx) hs
    have := (cax_conjS_iff (n := n) hS.lhyp (E := F) (g := s) (p := b)).2 hb
    rwa [hc] at this
  rw [tw_swap b a] at h
  obtain ⟨p, hp, q, hq, p1, p2, p3, p4⟩ := hS.entry_exit hC hG hy' hy (x := b) (z := a)
    (by linarith)
  obtain ⟨r, hr, s, hs, r1, r2, r3, r4⟩ := hS.entry_exit hC hG hy hy' (x := v * b) (z := v * a)
    (by linarith)
  have inter := hS.gate_interval hC p4 (p2 p hp) (by linarith [p3 y' hy' y hy])
  have inter' := hS.gate_interval hC r4 (r2 r hr) (by linarith [r3 y hy y' hy'])
  have dist : d p r ≤ 3 * Δ := by
    have ht := hS.ctw_le_of_ne hC.toEConst hG hF hne hp hr hb (axF hv)
    rw [tw_eq] at ht
    linarith [p1 r hr, r1 p hp, H.hyp.symm r p]
  have left : d b p ≤ d (v * b) r + 4 * Δ := by
    have c1 := H.hyp.tri a p (v * b)
    have c2 := H.hyp.tri (v * b) r p
    linarith [hm _ (axF hv), H.hyp.symm b a, H.hyp.symm p a, H.hyp.symm p (v * b),
      H.hyp.symm r p]
  have right : d (v * b) r ≤ d b p + 4 * Δ := by
    have c1 := H.hyp.tri (v * a) r b
    have c2 := H.hyp.tri b p r
    have c3 := hm _ (axF (inv_mem hv))
    have e := H.inv v a (v⁻¹ * b)
    rw [mul_inv_cancel_left] at e
    linarith [H.inv v b a, H.hyp.symm b a, H.hyp.symm r (v * a), H.hyp.symm r b]
  have key : ∀ t, d b p + 6 * Δ ≤ t → t ≤ d b p + 12 * Δ →
      ∃ m u w, d b m + d m a ≤ d b a + 1 ∧ |d b m - t| ≤ 1 ∧ u ∈ cax n d G ∧
        w ∈ cax n d (conjS v⁻¹ G) ∧ d m u ≤ 357 ∧ d m w ≤ 357 := by
    intro t ht ht'
    obtain ⟨m, h1, h2, h3⟩ := hS.exists_pos b a t (by linarith [H.hyp.nonneg b p])
      (by linarith [hS.pos_le b a q])
    rw [abs_le] at h3
    obtain ⟨u, hu, hmu⟩ := hS.cpass hC.toEConst hp hq h1 (by linarith) (by linarith)
      (by unfold tw; linarith)
    have he : pos d (v * b) (v * a) (v * m) = pos d b a m := by simp only [pos, H.inv]
    obtain ⟨w, hw, hmw⟩ := hS.cpass hC.toEConst hr hs (p := v * b) (q := v * a) (m := v * m)
      (by simpa only [H.inv] using h1) (by linarith) (by linarith) (by unfold tw; linarith)
    refine ⟨m, u, v⁻¹ * w, h1, h2, hu, (cax_conjS_iff H).2 hw, hmu, ?_⟩
    rwa [← H.inv v m _, mul_inv_cancel_left]
  obtain ⟨m, u, w, -, m1, m2, m3, m4, m5⟩ := key (d b p + 6 * Δ) le_rfl (by linarith)
  obtain ⟨m', u', w', -, t1, t2, t3, t4, t5⟩ := key (d b p + 12 * Δ) (by linarith) le_rfl
  rw [abs_le] at m1 t1
  have eg := hS.cclass_overlap hC.toEConst hG (hG.conjS H v⁻¹) m2 t2 m3 t3
    (by linarith : d m u ≤ L) (by linarith : d m' u' ≤ L) (by linarith) (by linarith)
    (by linarith [H.hyp.tri b m m'])
  obtain ⟨h₀, p₀, -, hh₀, rfl⟩ := hG
  have hx : h₀ ∈ conjS v⁻¹ (elemOf h₀) := eg ▸ mem_elemOf_self h₀
  rw [mem_conjS, inv_inv] at hx
  exact hS.toEStage.mem_elemOf_of_conj hC.pos hC.τ_pos hx

end EStageFull

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent
