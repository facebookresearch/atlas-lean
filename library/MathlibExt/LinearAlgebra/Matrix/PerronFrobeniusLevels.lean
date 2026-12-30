/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import MathlibExt.LinearAlgebra.Matrix.MMatrix
import MathlibExt.LinearAlgebra.Matrix.PerronFrobenius
import MathlibExt.LinearAlgebra.Matrix.PositiveVectorSpectralBound

/-!
# Perron–Frobenius levels of matrices of natural numbers

The rows and columns of a square matrix `A` of natural numbers fall into levels such that `A` is
block triangular and each diagonal block is irreducible or zero. Each block has positive left and
right eigenvectors for a common eigenvalue, the factor of the level. We prove that these levels
exist, and that the entries of the powers of `A` grow at most polynomially exactly when all factors
are at most one. The spectral radii of the integer matrices of bounded size form a discrete set of
real numbers, and so do the factors of the matrices of natural numbers of bounded size.
-/

open scoped NNReal ENNReal

namespace Matrix

/-- **Perron–Frobenius levels.** Let $A$ be a matrix of natural numbers with rows and columns
indexed by a finite set $X$. Let $r : X \to \mathbb{N}$ be a map, $(p_k)_{k \in \mathbb{N}}$ a
sequence of nonnegative real numbers, and $u$ and $w$ vectors on $X$ with positive real entries. The
level $k$ is the set $X_k = \{x \in X \mid r(x) = k\}$, its factor is $p_k$, and
$A_k = (A_{xy})_{x, y \in X_k}$. The data $(r, p, u, w)$ are Perron–Frobenius levels of $A$ if the
following holds.
* If $A_{xy} \neq 0$, then $r(y) \le r(x)$.
* For every $k$ and every $y \in X_k$, $\sum_{x \in X_k} u_x A_{xy} = p_k u_y$.
* For every $k$ and every $x \in X_k$, $\sum_{y \in X_k} A_{xy} w_y = p_k w_x$.
* If $p_k > 0$, then $A_k$ is irreducible: for all $x, y \in X_k$ there are $m \ge 1$ and
  $x = x_0, x_1, \dots, x_m = y$ in $X_k$ with $A_{x_{i-1} x_i} > 0$ for $i = 1, \dots, m$. -/
public structure PerronFrobeniusLevels {X : Type*} [Fintype X] (A : Matrix X X ℕ) (r : X → ℕ)
    (p : ℕ → ℝ) (u w : X → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ p k
  upos : ∀ x, 0 < u x
  wpos : ∀ x, 0 < w x
  le : ∀ x y, A x y ≠ 0 → r y ≤ r x
  left : ∀ y, ∑ x with r x = r y, u x * A x y = p (r y) * u y
  right : ∀ x, ∑ y with r y = r x, A x y * w y = p (r x) * w x
  irr : ∀ k, 0 < p k → ((A.map (Nat.cast : ℕ → ℝ)).submatrix
    (Subtype.val : {x // r x = k} → X) Subtype.val).IsIrreducible

private theorem perron_pair {Y : Type*} [Fintype Y] [Nonempty Y] (M : Matrix Y Y ℝ)
    (hM : M.IsIrreducible) :
    ∃ (s : ℝ) (u w : Y → ℝ), 0 < s ∧ (∀ i, 0 < u i) ∧ (∀ i, 0 < w i) ∧
      (∀ i, ∑ j, M i j * w j = s * w i) ∧ ∀ j, ∑ i, u i * M i j = s * u j := by
  classical
  obtain ⟨s, w, hs, hw, hsw, _⟩ := hM.perron_frobenius
  obtain ⟨t, u, ht, hu, htu, _⟩ := hM.transpose.perron_frobenius
  have h1 : ∀ i, ∑ j, M i j * w j = s * w i := fun i => congrFun hsw i
  have h2 : ∀ j, ∑ i, u i * M i j = t * u j := fun j => by
    have := congrFun htu j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at this
    simpa [mul_comm] using this
  have hst : s = t := by
    have e1 : ∑ i, ∑ j, u i * M i j * w j = s * ∑ i, u i * w i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_assoc, ← Finset.mul_sum, h1]; ring
    have e2 : ∑ i, ∑ j, u i * M i j * w j = t * ∑ i, u i * w i := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, h2]; ring
    have hpos : 0 < ∑ i, u i * w i :=
      Finset.sum_pos (fun i _ => mul_pos (hu i) (hw i)) Finset.univ_nonempty
    exact mul_right_cancel₀ hpos.ne' (e1.symm.trans e2)
  exact ⟨s, u, w, hs, hu, hw, h1, fun j => by rw [h2, hst]⟩

open Relation in
/-- **Perron–Frobenius levels exist.** Every matrix of natural numbers with rows and columns indexed
by a finite set has Perron–Frobenius levels. -/
public theorem exists_perronFrobeniusLevels {X : Type*} [Fintype X] (A : Matrix X X ℕ) :
    ∃ r p u w, A.PerronFrobeniusLevels r p u w := by
  classical
  let R : X → X → Prop := ReflTransGen fun a b => A a b ≠ 0
  let D (x : X) : Finset X := Finset.univ.filter (R x)
  let st : Setoid X := ⟨fun x y => R x y ∧ R y x, fun x => ⟨.refl, .refl⟩, fun h => ⟨h.2, h.1⟩,
    fun h h' => ⟨h.1.trans h'.1, h'.2.trans h.2⟩⟩
  let N := Fintype.card (Quotient st)
  let e : Quotient st ≃ Fin N := Fintype.equivFin _
  let r (x : X) : ℕ := (D x).card * (N + 1) + e ⟦x⟧
  have hidx : ∀ x : X, (e ⟦x⟧ : ℕ) < N + 1 := fun x => by have := (e ⟦x⟧).isLt; omega
  have hD : ∀ x y, R x y → D y ⊆ D x := fun x y h z hz => by
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact h.trans hz
  have hlt : ∀ x y, R x y → ¬ R y x → r y < r x := by
    intro x y h h'
    have : (D y).card < (D x).card := Finset.card_lt_card ⟨hD x y h, fun hs => h' (by
      have := hs (show x ∈ D x by
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]; exact .refl)
      simpa only [D, Finset.mem_filter, Finset.mem_univ, true_and] using this)⟩
    have := hidx y
    simp only [r]
    nlinarith
  have heq : ∀ x y, r x = r y ↔ R x y ∧ R y x := by
    intro x y
    constructor
    · intro h
      have h1 : (e ⟦x⟧ : ℕ) = e ⟦y⟧ := by
        have := congrArg (· % (N + 1)) h
        simpa [r, Nat.add_mod, Nat.mod_eq_of_lt (hidx _)] using this
      exact Quotient.exact (e.injective (Fin.ext h1))
    · intro h
      have h1 : D x = D y := (hD y x h.2).antisymm (hD x y h.1)
      have h2 : (⟦x⟧ : Quotient st) = ⟦y⟧ := Quotient.sound h
      simp only [r, h1, h2]
  have hle : ∀ x y, A x y ≠ 0 → r y ≤ r x := by
    intro x y h
    by_cases h' : R y x
    · exact ((heq x y).2 ⟨.single h, h'⟩).ge
    · exact (hlt x y (.single h) h').le
  have key : ∀ k : ℕ, ∃ (s : ℝ) (u w : X → ℝ), 0 ≤ s ∧ (∀ x, 0 < u x) ∧ (∀ x, 0 < w x) ∧
      (∀ y, r y = k → ∑ x with r x = k, u x * A x y = s * u y) ∧
      (∀ x, r x = k → ∑ y with r y = k, A x y * w y = s * w x) ∧
      (0 < s → ((A.map (Nat.cast : ℕ → ℝ)).submatrix (Subtype.val : {x // r x = k} → X)
        Subtype.val).IsIrreducible) := by
    intro k
    by_cases hk : ∃ x y, r x = k ∧ r y = k ∧ A x y ≠ 0
    · obtain ⟨a, b, ha, hb, hab⟩ := hk
      let Y := {x : X // r x = k}
      have : Nonempty Y := ⟨⟨a, ha⟩⟩
      let M : Matrix Y Y ℝ := Matrix.of fun x y => (A x.1 y.1 : ℝ)
      let q : Quiver Y := M.toQuiver
      have arrow : ∀ x y : Y, A x.1 y.1 ≠ 0 → Nonempty (@Quiver.Hom Y q x y) := fun x y h =>
        ⟨⟨by change (0 : ℝ) < (A x.1 y.1 : ℝ); exact_mod_cast Nat.pos_of_ne_zero h⟩⟩
      have path : ∀ x y : Y, Nonempty (@Quiver.Path Y q x y) := by
        intro x y
        have hxy := ((heq x.1 y.1).1 (x.2.trans y.2.symm))
        have gen : ∀ z, ReflTransGen (fun a b => A a b ≠ 0) x.1 z → ∀ hz : r z = k,
            Nonempty (@Quiver.Path Y q x ⟨z, hz⟩) := by
          intro z h
          induction h with
          | refl => exact fun _ => ⟨Quiver.Path.nil⟩
          | @tail c d hc hd ih =>
            intro hz
            have hck : r c = k := by
              have h1 : R d x.1 := ((heq d x.1).1 (hz.trans x.2.symm)).1
              have h2 : R c d := .single hd
              exact ((heq c x.1).2 ⟨h2.trans h1, hc⟩).trans x.2
            obtain ⟨p⟩ := ih hck
            obtain ⟨g⟩ := arrow ⟨c, hck⟩ ⟨d, hz⟩ hd
            exact ⟨p.cons g⟩
        exact gen y.1 hxy.1 y.2
      have irr : M.IsIrreducible := by
        refine ⟨fun i j => by simp [M], fun x y => ?_⟩
        obtain ⟨p⟩ := path x ⟨a, ha⟩
        obtain ⟨g⟩ := arrow ⟨a, ha⟩ ⟨b, hb⟩ hab
        obtain ⟨p'⟩ := path ⟨b, hb⟩ y
        refine ⟨(p.cons g).comp p', ?_⟩
        simp [Quiver.Path.length_comp]
      obtain ⟨s, u, w, hs, hu, hw, h1, h2⟩ := perron_pair M irr
      have sumeq : ∀ g : X → ℝ, ∑ x with r x = k, g x = ∑ x : Y, g x.1 := fun g => by
        rw [Finset.sum_subtype (Finset.univ.filter fun x => r x = k) (p := fun x => r x = k)
          (fun x => by simp) g]
      refine ⟨s, fun x => if h : r x = k then u ⟨x, h⟩ else 1,
        fun x => if h : r x = k then w ⟨x, h⟩ else 1, hs.le, ?_, ?_, ?_, ?_, ?_⟩
      · intro x; dsimp only; split_ifs; exacts [hu _, one_pos]
      · intro x; dsimp only; split_ifs; exacts [hw _, one_pos]
      · intro y hy
        rw [sumeq]
        simp only [dite_true, hy]
        refine (Finset.sum_congr rfl fun x _ => ?_).trans (h2 ⟨y, hy⟩)
        rw [dite_eq_left x.2]; rfl
      · intro x hx
        rw [sumeq]
        simp only [dite_true, hx]
        refine (Finset.sum_congr rfl fun y _ => ?_).trans (h1 ⟨x, hx⟩)
        rw [dite_eq_left y.2]; rfl
      · exact fun _ => irr
    · push Not at hk
      refine ⟨0, fun _ => 1, fun _ => 1, le_rfl, fun _ => one_pos, fun _ => one_pos, ?_, ?_,
        fun h => absurd h (lt_irrefl _)⟩
      · intro y hy
        rw [zero_mul]
        exact Finset.sum_eq_zero fun x hx => by
          rw [hk x y (Finset.mem_filter.mp hx).2 hy]; simp
      · intro x hx
        rw [zero_mul]
        exact Finset.sum_eq_zero fun y hy => by
          rw [hk x y hx (Finset.mem_filter.mp hy).2]; simp
  choose p u w hp hu hw h1 h2 h3 using key
  refine ⟨r, p, fun x => u (r x) x, fun x => w (r x) x, hp, fun x => hu _ _, fun x => hw _ _,
    hle, fun y => ?_, fun x => ?_, h3⟩
  · rw [← h1 (r y) y rfl]
    exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
  · rw [← h2 (r x) x rfl]
    exact Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]

section Growth

variable {X : Type*} [Fintype X] {A : Matrix X X ℕ} {r : X → ℕ} {p : ℕ → ℝ} {u w : X → ℝ}

private theorem sum_eq_levels (hA : A.PerronFrobeniusLevels r p u w) (x : X) (f : X → ℝ) :
    ∑ y, (A x y : ℝ) * f y =
      ∑ y with r y = r x, (A x y : ℝ) * f y + ∑ y with r y < r x, (A x y : ℝ) * f y := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => r y = r x)]
  congr 1
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : A x y = 0
  · simp [hy]
  · have := hA.le x y hy
    by_cases h : r y = r x
    · simp [h]
    · simp [h, lt_of_le_of_ne this h]

variable [DecidableEq X]

/- The row sums of the powers are bounded by a polynomial, by induction on the levels. -/
private theorem row_sum_bound (hA : A.PerronFrobeniusLevels r p u w) (h : ∀ x, p (r x) ≤ 1)
    (l : ℕ) : ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ x, r x < l → ∀ m : ℕ,
      ∑ y, ((A ^ m) x y : ℝ) ≤ C * (m + 1) ^ d * w x := by
  induction l with
  | zero => exact ⟨0, 0, le_rfl, fun x hx => absurd hx (Nat.not_lt_zero _)⟩
  | succ l ih =>
    obtain ⟨C, d, hC, hl⟩ := ih
    let K : ℝ := ∑ x, ∑ z, (A x z : ℝ) * w z / w x
    let a : ℝ := ∑ x, (w x)⁻¹
    have hK : ∀ x, ∑ z with r z < r x, (A x z : ℝ) * w z ≤ K * w x := by
      intro x
      have h0 : ∀ x z, 0 ≤ (A x z : ℝ) * w z / w x := fun x z =>
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA.wpos z).le) (hA.wpos x).le
      have h1 : ∑ z, (A x z : ℝ) * w z / w x ≤ K :=
        Finset.single_le_sum (f := fun x => ∑ z, (A x z : ℝ) * w z / w x)
          (fun x _ => Finset.sum_nonneg fun z _ => h0 x z) (Finset.mem_univ x)
      rw [← Finset.sum_div, div_le_iff₀ (hA.wpos x)] at h1
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun z _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (hA.wpos z).le).trans h1
    have ha : ∀ x, 1 ≤ a * w x := by
      intro x
      have h1 : (w x)⁻¹ ≤ a := Finset.single_le_sum (f := fun x => (w x)⁻¹)
        (fun x _ => (inv_pos.mpr (hA.wpos x)).le) (Finset.mem_univ x)
      have h2 := mul_le_mul_of_nonneg_right h1 (hA.wpos x).le
      rwa [inv_mul_cancel₀ (hA.wpos x).ne'] at h2
    have ha0 : 0 ≤ a := Finset.sum_nonneg fun x _ => (inv_pos.mpr (hA.wpos x)).le
    have hK0 : 0 ≤ K := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ =>
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA.wpos z).le) (hA.wpos x).le
    have step : ∀ m : ℕ, ∀ x, r x = l →
        ∑ y, ((A ^ m) x y : ℝ) ≤ (a + K * C * m * (m + 1) ^ d) * w x := by
      intro m
      induction m with
      | zero =>
        intro x _
        rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy.symm]) (by simp)]
        simpa using ha x
      | succ m ihm =>
        intro x hx
        have e : ∑ y, ((A ^ (m + 1)) x y : ℝ) = ∑ z, (A x z : ℝ) * ∑ y, ((A ^ m) z y : ℝ) := by
          simp only [pow_succ', Matrix.mul_apply, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
          exact Finset.sum_comm
        rw [e, sum_eq_levels hA]
        have b1 : ∑ z with r z = r x, (A x z : ℝ) * ∑ y, ((A ^ m) z y : ℝ) ≤
            (a + K * C * m * (m + 1) ^ d) * w x := by
          refine (Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
            (ihm z ((Finset.mem_filter.mp hz).2.trans hx)) (Nat.cast_nonneg _)).trans ?_
          simp only [mul_left_comm (A x _ : ℝ)]
          rw [← Finset.mul_sum, hA.right]
          refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hA.wpos x).le (h x)) ?_
          positivity
        have b2 : ∑ z with r z < r x, (A x z : ℝ) * ∑ y, ((A ^ m) z y : ℝ) ≤
            K * C * (m + 1) ^ d * w x := by
          refine (Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
            (hl z ((Finset.mem_filter.mp hz).2.trans_eq hx) m) (Nat.cast_nonneg _)).trans ?_
          simp only [mul_left_comm (A x _ : ℝ)]
          rw [← Finset.mul_sum]
          refine (mul_le_mul_of_nonneg_left (hK x) (by positivity)).trans (le_of_eq ?_)
          ring
        refine (add_le_add b1 b2).trans ?_
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hA.wpos x).le
        have h3 : 0 ≤ K * C * ((m : ℝ) + 1) := by positivity
        calc _ = a + K * C * (m + 1) * ((m : ℝ) + 1) ^ d := by ring
          _ ≤ a + K * C * (m + 1) * ((m + 1 : ℕ) + 1 : ℝ) ^ d := by
            gcongr
            linarith
          _ = _ := by push_cast; ring
    refine ⟨a + K * C + C, d + 1, by positivity, fun x hx m => ?_⟩
    have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by simp
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | hx
    · refine (hl x hx m).trans (mul_le_mul_of_nonneg_right ?_ (hA.wpos x).le)
      have h2 : C * ((m : ℝ) + 1) ^ d ≤ C * ((m : ℝ) + 1) ^ (d + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (Nat.le_succ d)) hC
      have h3 : 0 ≤ (a + K * C) * ((m : ℝ) + 1) ^ (d + 1) := by positivity
      linarith
    · refine (step m x hx).trans (mul_le_mul_of_nonneg_right ?_ (hA.wpos x).le)
      have h2 : a ≤ a * ((m : ℝ) + 1) ^ (d + 1) := le_mul_of_one_le_right ha0 (one_le_pow₀ h1)
      have h3 : K * C * m * ((m : ℝ) + 1) ^ d ≤ K * C * ((m : ℝ) + 1) ^ (d + 1) := by
        rw [pow_succ', mul_assoc (K * C)]
        gcongr
        linarith
      have h4 : 0 ≤ C * ((m : ℝ) + 1) ^ (d + 1) := by positivity
      linarith

/- On a level of factor `s`, the weighted row sums of the `m`-th power are at least `s ^ m`. -/
private theorem pow_le_row_sum (hA : A.PerronFrobeniusLevels r p u w) (k m : ℕ) :
    ∀ x, r x = k → p k ^ m * w x ≤ ∑ y, ((A ^ m) x y : ℝ) * w y := by
  induction m with
  | zero =>
    intro x _
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy.symm]) (by simp)]
    simp
  | succ m ih =>
    intro x hx
    have e : ∑ y, ((A ^ (m + 1)) x y : ℝ) * w y =
        ∑ z, (A x z : ℝ) * ∑ y, ((A ^ m) z y : ℝ) * w y := by
      simp only [pow_succ', Matrix.mul_apply, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum,
        Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    have h0 : ∀ z, 0 ≤ (A x z : ℝ) * ∑ y, ((A ^ m) z y : ℝ) * w y := fun z =>
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun y _ =>
        mul_nonneg (Nat.cast_nonneg _) (hA.wpos y).le)
    calc p k ^ (m + 1) * w x = p k ^ m * ∑ z with r z = r x, (A x z : ℝ) * w z := by
          rw [hA.right, hx]; ring
      _ = ∑ z with r z = r x, (A x z : ℝ) * (p k ^ m * w z) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ ∑ z with r z = r x, (A x z : ℝ) * ∑ y, ((A ^ m) z y : ℝ) * w y :=
          Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
            (ih z ((Finset.mem_filter.mp hz).2.trans hx)) (Nat.cast_nonneg _)
      _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun z _ _ => h0 z).trans_eq e.symm

/-- **Matrices of natural numbers with powers of polynomial growth.** Let $(r, p, u, w)$ be
Perron–Frobenius levels of a matrix $A$ of natural numbers with rows and columns indexed by a finite
set $X$. There are natural numbers $C$ and $d$ with $(A^m)_{xy} \le C (m + 1)^d$ for all
$m \in \mathbb{N}$ and all $x, y \in X$ if and only if $p_{r(x)} \le 1$ for every $x \in X$. -/
public theorem PerronFrobeniusLevels.exists_pow_apply_le_iff
    (hA : A.PerronFrobeniusLevels r p u w) :
    (∃ C d : ℕ, ∀ (m : ℕ) (x y : X), (A ^ m) x y ≤ C * (m + 1) ^ d) ↔ ∀ x, p (r x) ≤ 1 := by
  constructor
  · rintro ⟨C, d, h⟩ x
    by_contra! ht
    let W := ∑ y, w y
    have hW : 0 < W := Finset.sum_pos (fun y _ => hA.wpos y) ⟨x, Finset.mem_univ x⟩
    have hp0 : 0 < p (r x) := one_pos.trans ht
    have h1 : ∀ m : ℕ, p (r x) ^ m * w x ≤ C * ((m : ℝ) + 1) ^ d * W := fun m => by
      refine (pow_le_row_sum hA (r x) m x rfl).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (hA.wpos y).le
      exact_mod_cast h m x y
    have hs := ((tendsto_pow_const_mul_const_pow_of_lt_one d (r := (p (r x))⁻¹)
      (inv_pos.mpr hp0).le (inv_lt_one_of_one_lt₀ ht)).comp
      (Filter.tendsto_add_atTop_nat 1)).const_mul (C * W * p (r x))
    rw [mul_zero] at hs
    obtain ⟨m, hm⟩ := (hs.eventually (gt_mem_nhds (hA.wpos x))).exists
    refine (h1 m).not_gt ?_
    have h2 := mul_lt_mul_of_pos_left hm (pow_pos hp0 m)
    refine lt_of_eq_of_lt ?_ h2
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, inv_pow, pow_succ (p (r x))]
    field_simp
  · intro h
    obtain ⟨n, hn⟩ := (Set.finite_range r).exists_le
    obtain ⟨C, d, hC, hb⟩ := row_sum_bound hA h (n + 1)
    let W := ∑ y, w y
    refine ⟨⌈C * W⌉₊, d, fun m x y => ?_⟩
    have h1 : ((A ^ m) x y : ℝ) ≤ ∑ y, ((A ^ m) x y : ℝ) :=
      Finset.single_le_sum (f := fun y => ((A ^ m) x y : ℝ)) (fun y _ => Nat.cast_nonneg _)
        (Finset.mem_univ y)
    have h2 := h1.trans (hb x (Nat.lt_succ_of_le (hn _ ⟨x, rfl⟩)) m)
    have h3 : w x ≤ W :=
      Finset.single_le_sum (fun y _ => (hA.wpos y).le) (Finset.mem_univ x)
    have h4 : C * ((m : ℝ) + 1) ^ d * w x ≤ ⌈C * W⌉₊ * ((m : ℝ) + 1) ^ d := by
      calc _ = C * w x * ((m : ℝ) + 1) ^ d := by ring
        _ ≤ C * W * ((m : ℝ) + 1) ^ d := by gcongr
        _ ≤ _ := by gcongr; exact Nat.le_ceil _
    exact_mod_cast h2.trans h4

end Growth

section Discrete

/-- **Spectral radii of integer matrices of bounded size.** For every natural number $N$ and every
real number $t \ge 0$, only finitely many $s \le t$ are the spectral radius of an $n \times n$
matrix with integer entries for some $n \le N$. The spectral radius is the largest absolute value of
a complex eigenvalue, and $0$ for $n = 0$. -/
public theorem finite_setOf_spectralRadius_le (N : ℕ) (t : ℝ≥0) :
    {s : ℝ≥0∞ | s ≤ t ∧ ∃ n ≤ N, ∃ A : Matrix (Fin n) (Fin n) ℤ,
      spectralRadius ℂ (A.map (Int.cast : ℤ → ℂ)) = s}.Finite := by
  let b : ℕ := ⌈max (t : ℝ) 1 ^ N * (N.choose (N / 2) : ℝ)⌉₊
  have hfin := Polynomial.bUnion_roots_finite (Int.castRingHom ℂ) N (Set.finite_Icc (-(b : ℤ)) b)
  refine ((hfin.image fun z : ℂ => (‖z‖₊ : ℝ≥0∞)).insert 0).subset ?_
  rintro _ ⟨hst, n, hN, A, rfl⟩
  let M : Matrix (Fin n) (Fin n) ℂ := A.map (Int.cast : ℤ → ℂ)
  have hq : A.charpoly.map (Int.castRingHom ℂ) = M.charpoly := (Matrix.charpoly_map _ _).symm
  have hS : quasispectrum ℂ M = spectrum ℂ M ∪ {0} := quasispectrum_eq_spectrum_union_zero ..
  have hle : ∀ z ∈ quasispectrum ℂ M, (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ M := fun z hz =>
    le_iSup₂ (f := fun z (_ : z ∈ quasispectrum ℂ M) => (‖z‖₊ : ℝ≥0∞)) z hz
  obtain ⟨z, hz, hmax⟩ := Set.exists_max_image (quasispectrum ℂ M) (fun z => ‖z‖₊)
    (by rw [hS]; exact (Matrix.finite_spectrum M).union (Set.finite_singleton 0))
    ⟨0, by simp [hS]⟩
  have hs : (‖z‖₊ : ℝ≥0∞) = spectralRadius ℂ M :=
    le_antisymm (hle z hz) (iSup₂_le fun y hy => ENNReal.coe_le_coe.mpr (hmax y hy))
  rw [hS] at hz
  rcases hz with hz | rfl
  · refine Or.inr ⟨z, ?_, hs⟩
    simp only [Set.mem_iUnion]
    have hdeg : A.charpoly.natDegree ≤ N := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact hN
    refine ⟨A.charpoly, ⟨hdeg, fun i => ?_⟩, ?_⟩
    · have h := Polynomial.coeff_bdd_of_roots_le (Int.castRingHom ℂ) (p := A.charpoly)
        A.charpoly_monic (IsAlgClosed.splits _) hdeg (B := t) (fun y hy => by
          rw [hq] at hy
          have := (hle y (hS ▸ Or.inl (mem_spectrum_iff_isRoot_charpoly.mpr
            (Polynomial.isRoot_of_mem_roots hy)))).trans hst
          exact_mod_cast this) i
      rw [Polynomial.coeff_map, eq_intCast, Complex.norm_intCast] at h
      have h2 : |(A.charpoly.coeff i : ℝ)| ≤ b := h.trans (Nat.le_ceil _)
      have h3 : |A.charpoly.coeff i| ≤ (b : ℤ) := by exact_mod_cast h2
      exact Set.mem_Icc.mpr (abs_le.mp h3)
    · rw [Finset.mem_coe, Multiset.mem_toFinset, hq,
        Polynomial.mem_roots M.charpoly_monic.ne_zero]
      exact mem_spectrum_iff_isRoot_charpoly.mp hz
  · exact Or.inl (by simpa using hs.symm)

/-- **The factors of Perron–Frobenius levels are discrete.** For every natural number $N$ and every
real number $t$, only finitely many real numbers $s \le t$ have the following property. There are a
set $X$ with at most $N$ elements, a matrix $A$ of natural numbers with rows and columns indexed by
$X$, Perron–Frobenius levels $(r, p, u, w)$ of $A$, and an index $x \in X$ with $p_{r(x)} = s$. -/
public theorem PerronFrobeniusLevels.finite_setOf_factor_le (N : ℕ) (t : ℝ) :
    {s : ℝ | s ≤ t ∧ ∃ (X : Type) (_ : Fintype X) (A : Matrix X X ℕ) (r : X → ℕ) (p : ℕ → ℝ)
      (u w : X → ℝ), Fintype.card X ≤ N ∧ A.PerronFrobeniusLevels r p u w ∧
        ∃ x, p (r x) = s}.Finite := by
  classical
  refine ((finite_setOf_spectralRadius_le N t.toNNReal).image ENNReal.toReal).subset ?_
  rintro s ⟨hst, X, _, A, r, p, u, w, hN, hA, x, hx⟩
  have hs : 0 ≤ s := hx ▸ hA.nonneg _
  refine ⟨ENNReal.ofReal s, ⟨ENNReal.ofReal_le_ofReal hst, ?_⟩, ENNReal.toReal_ofReal hs⟩
  let Y := {y : X // r y = r x}
  have hY : Nonempty (Fin (Fintype.card Y)) :=
    Fin.pos_iff_nonempty.mp (Fintype.card_pos_iff.mpr ⟨⟨x, rfl⟩⟩)
  let e := (Fintype.equivFin Y).symm
  let K : Matrix (Fin (Fintype.card Y)) (Fin (Fintype.card Y)) ℝ :=
    Matrix.of fun i j => (A (e i).1 (e j).1 : ℝ)
  have hK : ∀ i j, 0 ≤ K i j := fun i j => Nat.cast_nonneg _
  let v : Fin (Fintype.card Y) → ℝ := fun i => w (e i).1
  have hv : ∀ i, 0 < v i := fun i => hA.wpos _
  have hKv : K *ᵥ v = s • v := by
    funext i
    have h := hA.right (e i).1
    rw [(e i).2, hx, Finset.sum_subtype (Finset.univ.filter fun z => r z = r x)
      (p := fun z => r z = r x) (fun z => by simp)] at h
    exact (e.sum_comp fun z : Y => (A (e i).1 z.1 : ℝ) * w z.1).trans h
  refine ⟨Fintype.card Y, (Fintype.card_subtype_le _).trans hN,
    Matrix.of fun i j => (A (e i).1 (e j).1 : ℤ), ?_⟩
  have hM : (Matrix.of fun i j => (A (e i).1 (e j).1 : ℤ)).map (Int.cast : ℤ → ℂ) =
      K.map (algebraMap ℝ ℂ) := by
    ext i j; simp [K]
  rw [hM]
  apply le_antisymm
  · exact spectralRadius_le_of_mulVec_le_smul hK hv (β := s.toNNReal)
      (by rw [Real.coe_toNNReal _ hs]; exact hKv.le)
  · exact le_spectralRadius_of_smul_le_mulVec hK (fun i => (hv i).le)
      (fun h0 => (hv (Classical.arbitrary _)).ne' (by simp [h0])) hs hKv.ge

end Discrete

end Matrix
