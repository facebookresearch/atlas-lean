/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AmalgamSQ.Intervals
public import Mathlib.Data.Int.Init

/-!
# Integer parametrizations of lines in a tree

A path with unit steps is a line if every two-step subpath is geodesic.
A common chord of two lines gives an interval of matching parameters,
in one of the two possible orientations.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AmalgamSQ

variable {V : Type*} {T : Tree V} {x y : ℤ → V} {a b k : ℤ}

/-- An isometric parametrization of a bi-infinite path by integer distance. -/
def Line (T : Tree V) (x : ℤ → V) : Prop :=
  ∀ ⦃i j : ℤ⦄, i ≤ j → (T.dist (x i) (x j) : ℤ) = j - i

/-- A translation or reflection of the integer parameter. -/
def coord (rev : Bool) (c j : ℤ) : ℤ := if rev then c - j else c + j

namespace Line

theorem of_local (h : ∀ j, T.dist (x j) (x (j + 1)) = 1)
    (h' : ∀ j, T.dist (x j) (x (j + 2)) = 2) : Line T x := by
  have aux : ∀ (i : ℤ) (n : ℕ),
      T.On (x i) (x (i + n)) (x (i + n + 1)) ∧ T.dist (x i) (x (i + n)) = n := by
    intro i n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Int.natCast_succ, ← add_assoc]
      have ht : T.On (x (i + n)) (x (i + n + 1)) (x (i + n + 1 + 1)) := by
        rw [Tree.On, h, h, add_assoc _ 1, show (1 : ℤ) + 1 = 2 by rfl, h']
      exact ⟨(ih.1.extend ht (by rw [h]; decide)).2, by rw [ih.1.dist_eq, ih.2, h]⟩
  intro i j hij
  have he := (aux i (j - i).toNat).2
  rw [show i + ((j - i).toNat : ℤ) = j by omega] at he
  omega

theorem dist (h : Line T x) (i j : ℤ) : T.dist (x i) (x j) = (j - i).natAbs := by
  rcases le_total i j with e | e
  · have := h e
    omega
  · rw [T.symm]
    have := h e
    omega

theorem on (h : Line T x) (ha : a ≤ k) (hb : k ≤ b) : T.On (x a) (x k) (x b) := by
  have := h ha
  have := h hb
  have := h (ha.trans hb)
  unfold Tree.On
  omega

theorem convex (h : Line T x) : T.Convex (Set.range x) := by
  have aux : ∀ {a b : ℤ} {v : V}, a ≤ b → T.On (x a) v (x b) → v ∈ Set.range x := by
    intro i j v hij hv
    have := hv.dist_eq
    have := h hij
    have hl : i ≤ i + T.dist (x i) v := by omega
    have hr : i + T.dist (x i) v ≤ j := by omega
    exact ⟨_, (h.on hl hr).unique hv (by have := h hl; omega)⟩
  rintro _ v _ ⟨i, rfl⟩ ⟨j, rfl⟩ hv
  rcases le_total i j with he | he
  · exact aux he hv
  · exact aux he hv.symm

theorem reparam (h : Line T x) (r : Bool) (c : ℤ) : Line T (fun j => x (coord r c j)) := by
  intro i j hij
  dsimp only
  rw [h.dist]
  cases r <;> simp only [coord, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem smul {G : Type*} [Group G] [MulAction G V] (h : Line T x) (e : T.Isometric G) (g : G) :
    Line T (fun i => g • x i) := by
  intro i j hij
  dsimp only
  rw [e]
  exact h hij

/-- Two lines meeting at the same parameters agree on all intervening parameters. -/
theorem between (h : Line T x) (g : Line T y) (ha : x a = y a) (hb : x b = y b)
    (hl : a ≤ k) (hr : k ≤ b) : x k = y k := by
  have ht := h.on hl hr
  rw [ha, hb] at ht
  apply ht.unique (g.on hl hr)
  rw [← ha, h.dist, ha, g.dist]

/-- Overlap of diameter greater than `δ` gives an interval longer than `δ`
on which the parametrizations agree up to translation or reflection. -/
theorem align (h : Line T x) (g : Line T y) {δ : ℕ}
    (hne : ¬T.Thin δ (Set.range x) (Set.range y)) :
    ∃ a b r c, (δ : ℤ) < b - a ∧ ∀ k, a ≤ k → k ≤ b → x k = y (coord r c k) := by
  by_contra hn
  apply hne
  have aux : ∀ {i j s t : ℤ}, i ≤ j → x i = y s → x j = y t → T.dist (x i) (x j) ≤ δ := by
    intro i j s t hij hi hj
    by_contra hd
    have he := h.dist i j
    have hu := g.dist s t
    rw [← hi, ← hj] at hu
    obtain ⟨r, c, hr, hc⟩ : ∃ r c, coord r c i = s ∧ coord r c j = t := by
      rcases le_total s t with e | e
      · exact ⟨false, s - i, by simp [coord], by simp [coord]; omega⟩
      · exact ⟨true, s + i, by simp [coord], by simp [coord]; omega⟩
    refine hn ⟨i, j, r, c, by omega, fun k hk hk' => ?_⟩
    exact h.between (g.reparam r c) (a := i) (b := j)
      (by simpa only [hr]) (by simpa only [hc]) hk hk'
  rintro _ _ ⟨i, rfl⟩ ⟨s, hs⟩ ⟨j, rfl⟩ ⟨t, ht⟩
  rcases le_total i j with he | he
  · exact aux he hs.symm ht.symm
  · rw [T.symm]
    exact aux he ht.symm hs.symm

end Line

variable {G : Type*} [Group G] [MulAction G V] {g : G} {L : ℤ}

/-- Translation by a fixed number of steps in a parametrization. -/
def Shifts (x : ℤ → V) (g : G) (L : ℤ) : Prop := ∀ i : ℤ, g • x i = x (i + L)

theorem Shifts.inv (h : Shifts x g L) : Shifts x g⁻¹ (-L) := by
  intro i
  rw [← eq_inv_smul_iff, inv_inv, h]
  simp

theorem Shifts.power (h : Shifts x g L) (z : ℤ) : Shifts x (g ^ z) (z * L) := by
  induction z using Int.inductionOn' (b := 0) with
  | zero => intro i; simp
  | succ z _ ih =>
    intro i
    rw [zpow_add, zpow_one, mul_smul, h, ih, add_mul, one_mul]
    congr 1
    omega
  | pred z _ ih =>
    intro i
    rw [sub_eq_add_neg, zpow_add, zpow_neg, zpow_one, mul_smul, h.inv, ih, add_mul,
      neg_mul, one_mul]
    congr 1
    omega

theorem Shifts.conj (h : Shifts x g L) (a : G) :
    Shifts (fun i => a • x i) (a * g * a⁻¹) L := by
  intro i
  rw [mul_smul, inv_smul_smul, mul_smul, h]

theorem Shifts.stable (h : Shifts x g L) :
    Set.image (g • ·) (Set.range x) = Set.range x := by
  ext v
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨_, (h i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i - L, rfl⟩, by dsimp only; rw [h, sub_add_cancel]⟩

theorem Shifts.unbounded (h : Shifts x g L) (e : T.Isometric G) (hx : Line T x) (hl : L ≠ 0) :
    ¬T.Bounded g := by
  intro hb
  obtain ⟨b, h'⟩ := hb.orbit e (x 0)
  have hu := h' (b + 1)
  have ht := h.power (↑(b + 1 : ℕ)) 0
  rw [zpow_natCast, zero_add] at ht
  rw [ht, hx.dist, sub_zero, Int.natAbs_mul, Int.natAbs_natCast] at hu
  have := Nat.mul_le_mul_left (b + 1) (Int.natAbs_pos.mpr hl)
  omega

/-- A translation of length at least `8 * δ + 12` gives a point strictly farther
than `4 * δ + 5` from both ends of each displacement interval on the line. -/
theorem Shifts.mark (h : Shifts x g L) (hx : Line T x) {δ : ℕ} (hl : 8 * δ + 12 ≤ L.natAbs)
    (a : V) (ha : a ∈ Set.range x) : ∃ m, T.On a m (g • a) ∧
    4 * δ + 5 < T.dist m a ∧ 4 * δ + 5 < T.dist m (g • a) := by
  obtain ⟨i, rfl⟩ := ha
  have hd : T.dist (x i) (g • x i) = L.natAbs := by rw [h, hx.dist, add_sub_cancel_left]
  obtain ⟨m, hm, ht⟩ := T.cut (x i) (g • x i) (4 * δ + 6) (by omega)
  have := ht.dist_eq
  exact ⟨m, ht, by rw [T.symm]; omega, by omega⟩

end MathlibExt.GroupTheory.AmalgamSQ
