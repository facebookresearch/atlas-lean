/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Additive.DoublingConst
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Additive.ApproximateSubgroup
import Mathlib.Analysis.Matrix.Normed
import MathlibExt.Topology.Algebra.PeterWeyl

/-!
# The Breuillard–Green–Tao theorem for sets of small doubling

`MetaMathlibExt.breuillard_green_tao_small_doubling` states that a nonempty finite subset `A` of a
group with `|A * A| ≤ K * |A|` is covered by at most `C` left cosets of a subgroup `N` which has a
normal subgroup `D ⊆ (A / A) ^ 4` such that `N ⧸ D` is nilpotent of class at most `C` and generated
by at most `C` elements, where `C > 0` depends only on `K`.

## Main results

* `MetaMathlibExt.breuillard_green_tao_small_doubling`: the structure of sets of small doubling.

## The proof

* An iterated form of a lemma of Sanders covers `A` by boundedly many translates of the first member
  of a chain of symmetric sets `D 0 ⊇ D 1 ⊇ ...` with `D 0 ⊆ (A / A) ^ 4`, `D (n + 1) ^ 2 ⊆ D n`, in
  which conjugation by `D 0` maps `D (n + 1)` into `D n`, with covering numbers depending only on
  `K` and `n`.
* If the theorem failed for such chains, the product of a sequence of counterexamples would carry a
  chain too, defined by a nonprincipal ultrafilter. A Gleason type lemma, proved by averaging a
  truncated weighted word length over a Følner type set, and the Peter–Weyl theorem for the
  Hausdorff quotient of a compact subgroup of this product give a subgroup that contains every
  element all of whose powers stay close to it. So almost all factors carry chains with a uniform
  trapping condition on powers.
* In such a trapped chain the escape norm is controlled by the first and second differences of a
  convolution square, and an argument with a short basis, going back to Gromov, gives the nilpotent
  quotient.

Source: S. Machado, *Topics in Geometric Group Theory* lecture notes, Theorem 1.8; original
E. Breuillard, B. Green, and T. Tao, *The structure of approximate groups*, Publ. Math. IHÉS
116 (2012).
-/

namespace MetaMathlibExt

open scoped Combinatorics.Additive Pointwise Topology

universe u

section Chains

variable {G : Type*} [Group G]

/-- A descending chain of symmetric neighbourhoods of `1`, valid up to index `r`, such that
`D (n + 1) ^ 2 ⊆ D n`, conjugation by `D 0` maps `D (n + 1)` into `D n`, and `D 0` is covered by
`κ n` left translates of `D n`. -/
private structure Chain (κ : ℕ → ℕ) (r : ℕ) (D : ℕ → Set G) : Prop where
  one : ∀ n ≤ r, (1 : G) ∈ D n
  inv : ∀ n ≤ r, ∀ x ∈ D n, x⁻¹ ∈ D n
  mul : ∀ n < r, ∀ x ∈ D (n + 1), ∀ y ∈ D (n + 1), x * y ∈ D n
  conj : ∀ n < r, ∀ a ∈ D 0, ∀ x ∈ D (n + 1), a * x * a⁻¹ ∈ D n
  cov : ∀ n ≤ r, ∃ F : Finset G, F.card ≤ κ n ∧ ∀ x ∈ D 0, ∃ f ∈ F, f⁻¹ * x ∈ D n

namespace Chain

variable {κ : ℕ → ℕ} {r : ℕ} {D : ℕ → Set G}

private lemma mono (h : Chain κ r D) {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ r) : D n ⊆ D m := by
  induction n, hmn using Nat.le_induction with
  | base => exact subset_rfl
  | succ n _ ih =>
    exact fun x hx => ih (by omega) (by simpa using h.mul n (by omega) x hx 1 (h.one _ hn))

private lemma mul' (h : Chain κ r D) {n a b : ℕ} (ha : n < a) (ha' : a ≤ r) (hb : n < b)
    (hb' : b ≤ r) {x y : G} (hx : x ∈ D a) (hy : y ∈ D b) : x * y ∈ D n :=
  h.mul n (by omega) x (h.mono ha ha' hx) y (h.mono hb hb' hy)

private lemma conj' (h : Chain κ r D) {n a : ℕ} (ha : n < a) (ha' : a ≤ r) {g x : G}
    (hg : g ∈ D 0) (hx : x ∈ D a) : g * x * g⁻¹ ∈ D n :=
  h.conj n (by omega) g hg x (h.mono ha ha' hx)

private lemma of_le (h : Chain κ r D) {s : ℕ} (hs : s ≤ r) : Chain κ s D :=
  ⟨fun n hn => h.one n (hn.trans hs), fun n hn => h.inv n (hn.trans hs),
    fun n hn => h.mul n (hn.trans_le hs), fun n hn => h.conj n (hn.trans_le hs),
    fun n hn => h.cov n (hn.trans hs)⟩

private lemma pow_subset (h : Chain κ r D) (k : ℕ) : ∀ n j : ℕ, n + k ≤ r → j ≤ 2 ^ k →
    D (n + k) ^ j ⊆ D n := by
  induction k with
  | zero =>
    intro n j hn hj
    interval_cases j
    · simpa using h.one n hn
    · simp
  | succ k ih =>
    intro n j hn hj
    obtain ⟨a, b, ha, hb, rfl⟩ : ∃ a b, a ≤ 2 ^ k ∧ b ≤ 2 ^ k ∧ j = a + b :=
      ⟨min j (2 ^ k), j - min j (2 ^ k), by omega, by rw [pow_succ] at hj; omega, by omega⟩
    rw [pow_add]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [show n + (k + 1) = n + 1 + k by omega] at hx hy
    exact h.mul n (by omega) x (ih (n + 1) a (by omega) ha hx) y (ih (n + 1) b (by omega) hb hy)

end Chain

/-- The infimum of admissible weights `s ≥ 0` (the least admissible `s` when `1 ∈ A`). -/
private noncomputable def nrm (A : Set G) (g : G) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ ∀ j : ℕ, j * s < 1 → g ^ j ∈ A}

private lemma nrm_nonneg (A : Set G) (g : G) : 0 ≤ nrm A g :=
  Real.sInf_nonneg fun _ h => h.1

private lemma nrm_le {A : Set G} {g : G} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ j : ℕ, j * s < 1 → g ^ j ∈ A) : nrm A g ≤ s :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨hs, h⟩

private lemma pow_mem_of_nrm {A : Set G} (hA : (1 : G) ∈ A) {g : G} {j : ℕ}
    (h : j * nrm A g < 1) : g ^ j ∈ A := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using hA
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hne : {s : ℝ | 0 ≤ s ∧ ∀ j : ℕ, j * s < 1 → g ^ j ∈ A}.Nonempty := by
    refine ⟨1, zero_le_one, fun k hk => ?_⟩
    have : k = 0 := by
      rw [mul_one] at hk
      exact Nat.lt_one_iff.1 (by exact_mod_cast hk)
    simpa [this] using hA
  obtain ⟨s, hs, hs'⟩ := exists_lt_of_csInf_lt hne (show nrm A g < 1 / j by
    rwa [lt_div_iff₀ hj', mul_comm])
  exact hs.2 j (by rwa [lt_div_iff₀ hj', mul_comm] at hs')

private lemma nrm_inv {A : Set G} (hA : ∀ x ∈ A, x⁻¹ ∈ A) (g : G) : nrm A g⁻¹ = nrm A g := by
  have key : ∀ x : G, ∀ s : ℝ, (∀ j : ℕ, j * s < 1 → x ^ j ∈ A) →
      ∀ j : ℕ, j * s < 1 → x⁻¹ ^ j ∈ A := fun x s h j hj => by
    rw [inv_pow]
    exact hA _ (h j hj)
  unfold nrm
  congr 1
  ext s
  exact ⟨fun h => ⟨h.1, by simpa using key _ s h.2⟩, fun h => ⟨h.1, key _ s h.2⟩⟩

/-- The products of finite sequences of elements whose weights `ν` have sum less than `δ`. -/
private def Ball (ν : G → ℝ) (δ : ℝ) : Set G :=
  {x | ∃ l : List G, l.prod = x ∧ (l.map ν).sum < δ}

private lemma one_mem_ball (ν : G → ℝ) {δ : ℝ} (hδ : 0 < δ) : (1 : G) ∈ Ball ν δ :=
  ⟨[], by simp, by simpa⟩

private lemma ball_mono (ν : G → ℝ) {δ ε : ℝ} (h : δ ≤ ε) : Ball ν δ ⊆ Ball ν ε :=
  fun _ ⟨l, h1, h2⟩ => ⟨l, h1, h2.trans_le h⟩

private lemma mul_mem_ball {ν : G → ℝ} {δ ε : ℝ} {x y : G} (hx : x ∈ Ball ν δ)
    (hy : y ∈ Ball ν ε) : x * y ∈ Ball ν (δ + ε) := by
  obtain ⟨l, rfl, h1⟩ := hx
  obtain ⟨m, rfl, h2⟩ := hy
  exact ⟨l ++ m, by simp, by simpa using add_lt_add h1 h2⟩

private lemma inv_mem_ball {ν : G → ℝ} (hν : ∀ g, ν g⁻¹ = ν g) {δ : ℝ} {x : G}
    (hx : x ∈ Ball ν δ) : x⁻¹ ∈ Ball ν δ := by
  obtain ⟨l, rfl, h1⟩ := hx
  refine ⟨(l.map fun g => g⁻¹).reverse, (List.prod_inv_reverse l).symm, ?_⟩
  rw [List.map_reverse, List.sum_reverse, List.map_map]
  simpa [Function.comp_def, hν] using h1

private lemma pow_mem_ball {ν : G → ℝ} {δ : ℝ} {x : G} (hx : x ∈ Ball ν δ) (k : ℕ) :
    x ^ (k + 1) ∈ Ball ν ((k + 1 : ℕ) * δ) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have := mul_mem_ball ih hx
    rw [← pow_succ] at this
    convert this using 2
    push_cast
    ring

private lemma mem_ball_of_lt {ν : G → ℝ} {δ : ℝ} {x : G} (hx : ν x < δ) : x ∈ Ball ν δ :=
  ⟨[x], by simp, by simpa⟩

private lemma ball_scale (ν : G → ℝ) {c : ℝ} (hc : 0 < c) (δ : ℝ) :
    Ball (fun g => ν g / c) δ = Ball ν (δ * c) := by
  have h : ∀ l : List G, (l.map fun g => ν g / c).sum = (l.map ν).sum / c := fun l => by
    simp only [div_eq_mul_inv]
    exact List.sum_map_mul_right ..
  ext x
  change (∃ l : List G, _ ∧ _) ↔ ∃ l : List G, _ ∧ _
  simp only [h, div_lt_iff₀ hc]

/-- One minus the weighted distance from `x` to `O`, cut off at `0`. -/
private noncomputable def bump (ν : G → ℝ) (O : Set G) (x : G) : ℝ :=
  1 - sInf (insert 1 {s | ∃ l : List G, l.prod⁻¹ * x ∈ O ∧ (l.map ν).sum = s})

private lemma sum_nonneg_of_weight {α : Type*} {ν : α → ℝ} (hν : ∀ g, 0 ≤ ν g) (l : List α) :
    0 ≤ (l.map ν).sum :=
  List.sum_nonneg fun x hx => by
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
    exact hν g

section Bump

variable {ν : G → ℝ} (hν : ∀ g, 0 ≤ ν g) {O : Set G}

include hν

private lemma bump_bdd (x : G) :
    BddBelow (insert 1 {s | ∃ l : List G, l.prod⁻¹ * x ∈ O ∧ (l.map ν).sum = s}) := by
  refine ⟨0, ?_⟩
  rintro s (rfl | ⟨l, -, rfl⟩)
  · exact zero_le_one
  · exact sum_nonneg_of_weight hν l

private lemma bump_nonneg (x : G) : 0 ≤ bump ν O x :=
  sub_nonneg.2 (csInf_le (bump_bdd hν x) (Set.mem_insert _ _))

private lemma bump_le_one (x : G) : bump ν O x ≤ 1 := by
  refine sub_le_self _ (Real.sInf_nonneg ?_)
  rintro s (rfl | ⟨l, -, rfl⟩)
  · exact zero_le_one
  · exact sum_nonneg_of_weight hν l

private lemma le_bump {x : G} (l : List G) (h : l.prod⁻¹ * x ∈ O) :
    1 - (l.map ν).sum ≤ bump ν O x :=
  sub_le_sub_left (csInf_le (bump_bdd hν x) (Set.mem_insert_of_mem _ ⟨l, h, rfl⟩)) _

omit hν in
private lemma exists_of_bump_pos {x : G} (h : 0 < bump ν O x) :
    ∃ y ∈ Ball ν 1, y⁻¹ * x ∈ O := by
  obtain ⟨s, hs, hs1⟩ := exists_lt_of_csInf_lt (Set.insert_nonempty _ _) (sub_pos.1 h)
  rcases hs with rfl | ⟨l, hl, rfl⟩
  · exact absurd hs1 (lt_irrefl _)
  · exact ⟨_, ⟨l, rfl, hs1⟩, hl⟩

private lemma bump_sub_le (g x : G) : bump ν O x - bump ν O (g * x) ≤ ν g := by
  unfold bump
  rw [sub_sub_sub_cancel_left, sub_le_iff_le_add', ← sub_le_iff_le_add]
  refine le_csInf (Set.insert_nonempty _ _) ?_
  rintro s (rfl | ⟨l, hl, rfl⟩)
  · rw [sub_le_iff_le_add]
    exact (csInf_le (bump_bdd hν _) (Set.mem_insert _ _)).trans (le_add_of_nonneg_right (hν g))
  · rw [sub_le_iff_le_add]
    refine csInf_le (bump_bdd hν _) (Set.mem_insert_of_mem _ ⟨g :: l, ?_, ?_⟩)
    · simpa [mul_assoc] using hl
    · simp [add_comm]

private lemma abs_bump_sub_le (hinv : ∀ g, ν g⁻¹ = ν g) (g x : G) :
    |bump ν O (g * x) - bump ν O x| ≤ ν g := by
  rw [abs_sub_le_iff]
  refine ⟨?_, bump_sub_le hν g x⟩
  have := bump_sub_le hν (O := O) g⁻¹ (g * x)
  rwa [inv_mul_cancel_left, hinv] at this

end Bump

/-- Unnormalized weighted sum of right translates of `ψ` against `θ`. -/
private noncomputable def avg (ψ θ : G → ℝ) (x : G) : ℝ := ∑' y, ψ (x * y) * θ y

private lemma avg_sub (ψ θ : G → ℝ) (hθ : θ.support.Finite) (g x : G) :
    avg ψ θ (g * x) - avg ψ θ x = ∑' y, (ψ (g * (x * y)) - ψ (x * y)) * θ y := by
  have hs : ∀ F : G → ℝ, Summable fun y => F y * θ y := fun F =>
    summable_of_hasFiniteSupport (hθ.subset fun y hy => right_ne_zero_of_mul hy)
  unfold avg
  rw [← (hs _).tsum_sub (hs _)]
  simp only [sub_mul, mul_assoc]

/-- Second differences of an average are bounded by a first difference of `ψ` and a first difference
of the weights. -/
private lemma abs_second_diff_le {ψ θ : G → ℝ} (hθ : θ.support.Finite) {g h x : G} {a b : ℝ}
    (ha : 0 ≤ a) (hψ : ∀ z, |ψ (g * z) - ψ z| ≤ a)
    (hb : ∑' y, |θ (x⁻¹ * h⁻¹ * x * y) - θ y| ≤ b) :
    |(avg ψ θ (g * (h * x)) - avg ψ θ (h * x)) - (avg ψ θ (g * x) - avg ψ θ x)| ≤ a * b := by
  have hθ' : (fun y => θ (x⁻¹ * h⁻¹ * x * y)).support.Finite := by
    refine (hθ.image fun y => (x⁻¹ * h⁻¹ * x)⁻¹ * y).subset fun y hy => ?_
    exact ⟨_, hy, inv_mul_cancel_left _ _⟩
  have hs : ∀ F : G → ℝ, Summable fun y => F y * θ y := fun F =>
    summable_of_hasFiniteSupport (hθ.subset fun y hy => right_ne_zero_of_mul hy)
  have hs' : ∀ F : G → ℝ, Summable fun y => F y * θ (x⁻¹ * h⁻¹ * x * y) := fun F =>
    summable_of_hasFiniteSupport (hθ'.subset fun y hy => right_ne_zero_of_mul hy)
  have hd : Summable fun y => |θ (x⁻¹ * h⁻¹ * x * y) - θ y| := by
    refine summable_of_hasFiniteSupport ((hθ'.union hθ).subset fun y hy => ?_)
    by_contra hn
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hn
    exact hy (by simp [hn.1, hn.2])
  rw [avg_sub ψ θ hθ, avg_sub ψ θ hθ, ← (Equiv.mulLeft (x⁻¹ * h⁻¹ * x)).tsum_eq
    (fun y => (ψ (g * (h * x * y)) - ψ (h * x * y)) * θ y)]
  have h1 : ∀ y, h * x * (x⁻¹ * h⁻¹ * x * y) = x * y := fun y => by group
  simp only [Equiv.coe_mulLeft, h1]
  rw [← (hs' _).tsum_sub (hs _)]
  simp only [← mul_sub]
  have hbd : ∀ y, |(ψ (g * (x * y)) - ψ (x * y)) * (θ (x⁻¹ * h⁻¹ * x * y) - θ y)| ≤
      a * |θ (x⁻¹ * h⁻¹ * x * y) - θ y| := fun y => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hψ _) (abs_nonneg _)
  have hsum : Summable fun y =>
      |(ψ (g * (x * y)) - ψ (x * y)) * (θ (x⁻¹ * h⁻¹ * x * y) - θ y)| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hbd (hd.mul_left a)
  calc _ ≤ ∑' y, |(ψ (g * (x * y)) - ψ (x * y)) * (θ (x⁻¹ * h⁻¹ * x * y) - θ y)| := by
        have := norm_tsum_le_tsum_norm (f := fun y =>
          (ψ (g * (x * y)) - ψ (x * y)) * (θ (x⁻¹ * h⁻¹ * x * y) - θ y)) hsum
        exact this
    _ ≤ ∑' y, a * |θ (x⁻¹ * h⁻¹ * x * y) - θ y| := hsum.tsum_le_tsum hbd (hd.mul_left a)
    _ = a * ∑' y, |θ (x⁻¹ * h⁻¹ * x * y) - θ y| := tsum_mul_left
    _ ≤ a * b := mul_le_mul_of_nonneg_left hb ha

/-- If the first difference of `f` along `g` hardly changes along the powers of `g`, then `f` grows
linearly along these powers. -/
private lemma abs_pow_diff_le {f : G → ℝ} {g x : G} {e : ℝ} (M : ℕ)
    (h : ∀ j < M, |(f (g * (g ^ j * x)) - f (g ^ j * x)) - (f (g * x) - f x)| ≤ e) :
    |f (g ^ M * x) - f x - M * (f (g * x) - f x)| ≤ M * e := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h1 := ih fun j hj => h j (by omega)
    have h2 := h M (by omega)
    rw [pow_succ', mul_assoc]
    push_cast
    calc _ = |(f (g ^ M * x) - f x - M * (f (g * x) - f x)) +
          ((f (g * (g ^ M * x)) - f (g ^ M * x)) - (f (g * x) - f x))| := by
          congr 1
          ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)

end Chains

section Gleason

/-- Existence of a Følner-type index `m ≥ n + 1` depending only on `κ`, `n`, and `ε` (not on
the group or chain). -/
private lemma exists_folner (κ : ℕ → ℕ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ m, n + 1 ≤ m ∧
    ∀ {G : Type*} [Group G] {D : ℕ → Set G}, Chain κ m D → (D 0).Finite →
      ∃ O : Finset G, O.Nonempty ∧ (O : Set G) ⊆ D n ∧ ∀ h ∈ D m,
        ∑' y, |(O : Set G).indicator (1 : G → ℝ) (h * y) - (O : Set G).indicator 1 y| ≤
          ε * O.card := by
  classical
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (κ (n + 1) : ℝ) (show 1 < 1 + ε / 2 by linarith)
  refine ⟨n + 1 + J, by omega, fun {G} _ {D} hD hfin => ?_⟩
  have hfin' : ∀ k ≤ n + 1 + J, (D k).Finite := fun k hk => hfin.subset (hD.mono (Nat.zero_le _) hk)
  set P : Finset G := (hfin' (n + 1 + J) le_rfl).toFinset
  set Q : Finset G := (hfin' (n + 1) (by omega)).toFinset
  have hPc : (P : Set G) = D (n + 1 + J) := Set.Finite.coe_toFinset _
  have hQc : (Q : Set G) = D (n + 1) := Set.Finite.coe_toFinset _
  have h1P : (1 : G) ∈ P := by
    rw [← Finset.mem_coe, hPc]
    exact hD.one _ le_rfl
  have h1Q : (1 : G) ∈ Q := by
    rw [← Finset.mem_coe, hQc]
    exact hD.one _ (by omega)
  have hsub : ∀ j ≤ J, ((P ^ j * Q : Finset G) : Set G) ⊆ D n := by
    intro j hj
    rw [Finset.coe_mul, Finset.coe_pow, hPc, hQc]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact hD.mul n (by omega) x
      (hD.pow_subset J (n + 1) j le_rfl (hj.trans Nat.lt_two_pow_self.le) hx) y hy
  have hQ0 : (0 : ℝ) < Q.card := by exact_mod_cast Finset.card_pos.2 ⟨1, h1Q⟩
  obtain ⟨j, hj, hjP⟩ : ∃ j < J, ((P ^ (j + 1) * Q).card : ℝ) ≤ (1 + ε / 2) * (P ^ j * Q).card := by
    by_contra! hcon
    have h1 : ∀ j ≤ J, (1 + ε / 2) ^ j * Q.card ≤ (P ^ j * Q).card := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro hj
        rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)).trans (hcon j (by omega)).le
    obtain ⟨F, hF, hcov⟩ := hD.cov (n + 1) (by omega)
    have h2 : P ^ J * Q ⊆ F * Q := fun x hx => by
      obtain ⟨f, hf, h⟩ := hcov x (hD.mono (Nat.zero_le n) (by omega) (hsub J le_rfl hx))
      refine Finset.mem_mul.2 ⟨f, hf, f⁻¹ * x, ?_, mul_inv_cancel_left _ _⟩
      rwa [← Finset.mem_coe, hQc]
    have h3 : ((P ^ J * Q).card : ℝ) ≤ κ (n + 1) * Q.card := by
      exact_mod_cast (Finset.card_le_card h2).trans
        (Finset.card_mul_le.trans (Nat.mul_le_mul_right _ hF))
    have h4 := (h1 J le_rfl).trans h3
    exact absurd (le_of_mul_le_mul_right h4 hQ0) (not_le.2 hJ)
  refine ⟨P ^ j * Q, ⟨1, ?_⟩, hsub j hj.le, fun h hh => ?_⟩
  · simpa using Finset.mul_mem_mul (Finset.pow_mem_pow h1P (n := j)) h1Q
  set O := P ^ j * Q with hO
  have hstep : h⁻¹ • O ∪ O ⊆ P ^ (j + 1) * Q := by
    have hh' : h⁻¹ ∈ P := by
      rw [← Finset.mem_coe, hPc]
      exact hD.inv _ le_rfl _ hh
    rw [pow_succ', mul_assoc]
    refine Finset.union_subset ?_ ?_
    · rw [← Finset.singleton_mul]
      exact Finset.mul_subset_mul_right (Finset.singleton_subset_iff.2 hh')
    · exact fun x hx => Finset.mem_mul.2 ⟨1, h1P, x, hx, one_mul x⟩
  have hc1 : ((h⁻¹ • O \ O).card : ℝ) ≤ ε / 2 * O.card := by
    have h1 := Finset.card_le_card hstep
    rw [← Finset.card_sdiff_add_card] at h1
    have h2 : ((h⁻¹ • O \ O).card : ℝ) + O.card ≤ (P ^ (j + 1) * Q).card := by exact_mod_cast h1
    linarith
  have hc2 : (O \ h⁻¹ • O).card = (h⁻¹ • O \ O).card :=
    Finset.card_sdiff_comm (Finset.card_smul_finset _ _).symm
  have hmem : ∀ y, h * y ∈ (O : Set G) ↔ y ∈ h⁻¹ • O := fun y => by
    rw [Finset.mem_inv_smul_finset_iff, smul_eq_mul, Finset.mem_coe]
  rw [tsum_eq_sum (s := h⁻¹ • O \ O ∪ O \ h⁻¹ • O)]
  · refine (Finset.sum_le_card_nsmul _ _ 1 fun y _ => ?_).trans ?_
    · by_cases h1 : h * y ∈ (O : Set G) <;> by_cases h2 : y ∈ (O : Set G) <;>
        simp [h1, h2]
    · rw [nsmul_eq_mul, mul_one]
      have h3 : ((h⁻¹ • O \ O ∪ O \ h⁻¹ • O).card : ℝ) ≤
          (h⁻¹ • O \ O).card + (O \ h⁻¹ • O).card := by exact_mod_cast Finset.card_union_le _ _
      rw [hc2] at h3
      linarith
  · intro y hy
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff, ← hmem,
      ← Finset.mem_coe (s := O)] at hy
    by_cases h1 : h * y ∈ (O : Set G) <;> by_cases h2 : y ∈ (O : Set G) <;>
      simp_all

/-- **A Gleason type lemma.** Let `ν` be a positive symmetric weight such that products of total
weight less than `1` stay in `D 2`, and such that the powers `g ^ j` with `j * ν g ≤ L` lie deep in
the chain. Then products of total weight less than `R` are products of total weight less than `1`
up to an element of `D n`. -/
private lemma gleason (κ : ℕ → ℕ) (n : ℕ) {R : ℝ} (hR : 1 ≤ R) : ∃ m L : ℕ, n ≤ m ∧
    ∀ {G : Type*} [Group G] {D : ℕ → Set G}, Chain κ m D → (D 0).Finite → ∀ ν : G → ℝ,
      (∀ g, 0 < ν g) → (∀ g, ν g⁻¹ = ν g) → Ball ν 1 ⊆ D 2 →
      (∀ g, ∀ j : ℕ, j * ν g ≤ L → g ^ j ∈ D m) →
      ∀ x ∈ Ball ν R, ∃ y ∈ Ball ν 1, y⁻¹ * x ∈ D n := by
  set ε : ℝ := 1 / (4 * R) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨m, hm, hfol⟩ := exists_folner κ (n + 4) hε0
  obtain ⟨L, hL⟩ := exists_nat_ge (8 * R)
  refine ⟨m + 1, L, by omega, fun {G} _ {D} hD hfin ν hpos hinv hball hpow => ?_⟩
  obtain ⟨O, hO0, hOn, hOm⟩ := hfol (hD.of_le (Nat.le_succ m)) hfin
  have hν : ∀ g, 0 ≤ ν g := fun g => (hpos g).le
  set V : ℝ := (O.card : ℝ) with hV
  have hV0 : 0 < V := Nat.cast_pos.2 hO0.card_pos
  set ψ : G → ℝ := bump ν (D (n + 4)) with hψ
  set θ : G → ℝ := (O : Set G).indicator 1 with hθ
  have hθs : θ.support.Finite := O.finite_toSet.subset Set.support_indicator_subset
  have hφ : ∀ x, avg ψ θ x = ∑ y ∈ O, ψ (x * y) := fun x => by
    unfold avg
    rw [tsum_eq_sum (s := O)]
    · exact Finset.sum_congr rfl fun y hy => by simp [hθ, hy]
    · exact fun y hy => by simp [hθ, hy]
  have hφ0 : ∀ x, 0 ≤ avg ψ θ x := fun x => by
    rw [hφ]
    exact Finset.sum_nonneg fun y _ => bump_nonneg hν _
  have hφ1 : ∀ x, avg ψ θ x ≤ V := fun x => by
    rw [hφ]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun y _ => bump_le_one hν _).trans ?_
    simp [hV]
  have hsupp : ∀ x, avg ψ θ x ≠ 0 → ∃ z ∈ Ball ν 1, z⁻¹ * x ∈ D (n + 3) := fun x hx => by
    rw [hφ] at hx
    obtain ⟨y, hy, hy'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨z, hz, hz'⟩ := exists_of_bump_pos (lt_of_le_of_ne (bump_nonneg hν _) (Ne.symm hy'))
    refine ⟨z, hz, ?_⟩
    have := hD.mul (n + 3) (by omega) _ hz' _ (hD.inv _ (by omega) _ (hOn hy))
    rwa [← mul_assoc, mul_inv_cancel_right] at this
  have hsupp1 : ∀ x, avg ψ θ x ≠ 0 → x ∈ D 1 := fun x hx => by
    obtain ⟨z, hz, hz'⟩ := hsupp x hx
    simpa using hD.mul' (n := 1) (a := 2) (b := n + 3) (by omega) (by omega) (by omega) (by omega)
      (hball hz) hz'
  have hL0 : (0 : ℝ) < L := by linarith
  have hdiff : ∀ g, ν g ≤ R → ∀ x, |avg ψ θ (g * x) - avg ψ θ x| ≤ V / (2 * R) * ν g := by
    intro g hg x
    have hgm : g ∈ D (m + 1) := by simpa using hpow g 1 (by push_cast; linarith)
    have hsec : ∀ h ∈ D (m + 1), |(avg ψ θ (g * (h * x)) - avg ψ θ (h * x)) -
        (avg ψ θ (g * x) - avg ψ θ x)| ≤ ν g * (ε * V) := by
      intro h hh
      by_cases hx : x ∈ D 0
      · refine abs_second_diff_le hθs (hν g) (fun z => abs_bump_sub_le hν hinv g z) (hOm _ ?_)
        have := hD.conj m (by omega) x⁻¹ (hD.inv 0 (by omega) x hx) _ (hD.inv _ le_rfl _ hh)
        rwa [inv_inv] at this
      · have hz : ∀ k ∈ D 1, avg ψ θ (k * x) = 0 := fun k hk => by
          by_contra hne
          have := hD.mul 0 (by omega) _ (hD.inv 1 (by omega) _ hk) _ (hsupp1 _ hne)
          rw [inv_mul_cancel_left] at this
          exact hx this
        have h2 : ∀ k ∈ D (m + 1), k ∈ D 2 := fun k hk => hD.mono (by omega) le_rfl hk
        have hh1 := hz h (hD.mono (by omega) (by omega) (h2 h hh))
        have hg1 := hz g (hD.mono (by omega) (by omega) (h2 g hgm))
        have hgh := hz (g * h) (hD.mul 1 (by omega) _ (h2 g hgm) _ (h2 h hh))
        have h11 := hz 1 (hD.one 1 (by omega))
        rw [one_mul] at h11
        rw [← mul_assoc, hh1, hg1, hgh, h11]
        simp only [sub_self, abs_zero]
        exact mul_nonneg (hν g) (mul_nonneg hε0.le hV0.le)
    set M : ℕ := ⌊(L : ℝ) / ν g⌋₊ with hM
    have hM1 : (M : ℝ) * ν g ≤ L := by
      rw [← le_div_iff₀ (hpos g)]
      exact Nat.floor_le (div_nonneg hL0.le (hν g))
    have hM2 : (L : ℝ) / 2 ≤ M * ν g := by
      have h1 : (L : ℝ) / ν g < M + 1 := Nat.lt_floor_add_one _
      rw [div_lt_iff₀ (hpos g)] at h1
      linarith
    have h1 := abs_pow_diff_le (f := avg ψ θ) (g := g) (x := x) M fun j hj => hsec (g ^ j)
      (hpow g j (le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) (hν g)) hM1))
    have h2 : |avg ψ θ (g ^ M * x) - avg ψ θ x| ≤ V :=
      abs_sub_le_iff.2 ⟨by linarith [hφ1 (g ^ M * x), hφ0 x], by linarith [hφ0 (g ^ M * x), hφ1 x]⟩
    have hM0 : (0 : ℝ) < M := by
      by_contra hneg
      have : (M : ℝ) = 0 := le_antisymm (not_lt.1 hneg) (Nat.cast_nonneg _)
      rw [this] at hM2
      linarith
    have h3 : M * |avg ψ θ (g * x) - avg ψ θ x| ≤ V + M * (ν g * (ε * V)) := by
      rw [← abs_of_pos hM0, ← abs_mul, abs_of_pos hM0]
      have h4 := abs_sub_abs_le_abs_sub ((M : ℝ) * (avg ψ θ (g * x) - avg ψ θ x))
        (avg ψ θ (g ^ M * x) - avg ψ θ x)
      rw [abs_sub_comm ((M : ℝ) * _)] at h4
      linarith
    have h5 : V ≤ M * (V / (4 * R) * ν g) := by
      have h6 : 4 * R ≤ M * ν g := by linarith
      calc V = V / (4 * R) * (4 * R) := by field_simp
        _ ≤ V / (4 * R) * (M * ν g) := by gcongr
        _ = _ := by ring
    have h7 : M * (ν g * (ε * V)) = M * (V / (4 * R) * ν g) := by
      rw [hε]
      ring
    have h8 : V / (2 * R) * ν g = V / (4 * R) * ν g + V / (4 * R) * ν g := by
      field_simp
      ring
    refine le_of_mul_le_mul_left ?_ hM0
    rw [h8, mul_add]
    linarith
  have hlist : ∀ l : List G, (l.map ν).sum ≤ R → ∀ x,
      |avg ψ θ (l.prod * x) - avg ψ θ x| ≤ V / (2 * R) * (l.map ν).sum := by
    intro l
    induction l with
    | nil => simp
    | cons g l ih =>
      intro hl x
      rw [List.map_cons, List.sum_cons] at hl ⊢
      have hs := sum_nonneg_of_weight hν l
      have h1 := ih (by linarith [hν g]) x
      have h2 := hdiff g (by linarith) (l.prod * x)
      rw [List.prod_cons, mul_assoc, mul_add]
      calc _ = |(avg ψ θ (g * (l.prod * x)) - avg ψ θ (l.prod * x)) +
            (avg ψ θ (l.prod * x) - avg ψ θ x)| := by
            congr 1
            ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add h2 h1)
  rintro x ⟨l, rfl, hl⟩
  have h1 : avg ψ θ 1 = V := by
    rw [hφ, Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
    · simp [hV]
    · intro y hy
      refine le_antisymm (bump_le_one hν _) ?_
      simpa using le_bump hν (O := D (n + 4)) (x := 1 * y) [] (by simpa using hOn hy)
  have h2 := hlist l hl.le 1
  rw [mul_one, h1] at h2
  have h3 : V / (2 * R) * (l.map ν).sum ≤ V / 2 := by
    calc _ ≤ V / (2 * R) * R := by gcongr
      _ = V / 2 := by field_simp
  have h4 : avg ψ θ l.prod ≠ 0 := by
    intro h0
    rw [h0, zero_sub, abs_neg, abs_of_pos hV0] at h2
    linarith
  obtain ⟨z, hz, hz'⟩ := hsupp _ h4
  exact ⟨z, hz, hD.mono (by omega) (by omega) hz'⟩

end Gleason

section Smooth

/-- The trapping condition: an element whose first `τ n` powers stay in `B 0` lies in `B n`. -/
private def Trap {G : Type*} [Group G] (τ : ℕ → ℕ) (r : ℕ) (B : ℕ → Set G) : Prop :=
  ∀ n ≤ r, ∀ g, (∀ k ≤ τ n, g ^ k ∈ B 0) → g ∈ B n

/-- In a chain with the trapping condition, products of small total escape norm stay in `B 3`. -/
private lemma ball_nrm_subset (κ τ : ℕ → ℕ) : ∃ r : ℕ, 4 ≤ r ∧ ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
    ∀ {G : Type*} [Group G] {B : ℕ → Set G}, Chain κ r B → (B 0).Finite → Trap τ r B →
      Ball (nrm (B 3)) c ⊆ B 3 := by
  obtain ⟨m, L, hm, hgl⟩ := gleason κ 4 (R := τ 4 + 2) (by
    have : (0 : ℝ) ≤ τ 4 := Nat.cast_nonneg _
    linarith)
  set c : ℝ := 1 / ((L + 1) * (τ m + 1)) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨m, hm, c, hc0, ?_, fun {G} _ {B} hB hfin htrap => ?_⟩
  · rw [hc, div_le_one (by positivity)]
    have h1 : (1 : ℝ) ≤ L + 1 := by simp
    have h2 : (1 : ℝ) ≤ τ m + 1 := by simp
    nlinarith
  have h1 : (1 : G) ∈ B 3 := hB.one 3 (by omega)
  have key : ∀ η : ℝ, 0 < η → ∀ k : ℕ, η * 2 ^ k ≤ c →
      Ball (fun g => nrm (B 3) g + η) (η * 2 ^ k) ⊆ B 3 := by
    intro η hη k
    have hν0 : ∀ g, 0 < nrm (B 3) g + η := fun g => add_pos_of_nonneg_of_pos (nrm_nonneg _ _) hη
    induction k with
    | zero =>
      rintro - x ⟨l, rfl, hl⟩
      cases l with
      | nil => simpa using h1
      | cons g l =>
        have h2 := sum_nonneg_of_weight (fun g => (hν0 g).le) l
        have h3 := nrm_nonneg (B 3) g
        simp only [List.map_cons, List.sum_cons, pow_zero, mul_one] at hl
        linarith
    | succ k ih =>
      intro hk
      set δ : ℝ := η * 2 ^ k with hδ
      have hδ0 : 0 < δ := by positivity
      have hδ2 : η * 2 ^ (k + 1) = 2 * δ := by
        rw [hδ, pow_succ]
        ring
      rw [hδ2] at hk ⊢
      have hδc : δ ≤ c := by linarith
      have hsub := ih hδc
      have hscale : ∀ s, Ball (fun g => (nrm (B 3) g + η) / δ) s =
          Ball (fun g => nrm (B 3) g + η) (s * δ) := ball_scale _ hδ0
      have hG := hgl hB hfin (fun g => (nrm (B 3) g + η) / δ) (fun g => div_pos (hν0 g) hδ0)
        (fun g => by rw [nrm_inv (hB.inv 3 (by omega))])
        (by
          rw [hscale, one_mul]
          exact hsub.trans (hB.mono (by omega) (by omega)))
        (fun g j hj => by
          refine htrap m le_rfl _ fun k hk => ?_
          rw [← pow_mul]
          refine hB.mono (Nat.zero_le 3) (by omega) (pow_mem_of_nrm h1 ?_)
          rw [← mul_div_assoc, div_le_iff₀ hδ0] at hj
          have h2 : (j : ℝ) * nrm (B 3) g ≤ L * c := by
            have h3 : (j : ℝ) * nrm (B 3) g ≤ j * (nrm (B 3) g + η) :=
              mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
            exact h3.trans (hj.trans (mul_le_mul_of_nonneg_left hδc (Nat.cast_nonneg _)))
          have h4 : ((j * k : ℕ) : ℝ) * nrm (B 3) g ≤ L * c * τ m := by
            push_cast
            calc (j : ℝ) * k * nrm (B 3) g = j * nrm (B 3) g * k := by ring
              _ ≤ L * c * τ m := by gcongr
          refine h4.trans_lt ?_
          rw [hc, mul_one_div, div_mul_eq_mul_div, div_lt_one (by positivity)]
          have h5 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
          have h6 : (0 : ℝ) ≤ τ m := Nat.cast_nonneg _
          nlinarith)
      simp only [hscale, one_mul] at hG
      have hτ0 : (0 : ℝ) ≤ τ 4 := Nat.cast_nonneg _
      have hB4 : ∀ y ∈ Ball (fun g => nrm (B 3) g + η) δ, y ∈ B 4 := by
        refine fun y hy => htrap 4 (by omega) y fun k hk => ?_
        rcases k with _ | k
        · simpa using hB.one 0 (by omega)
        have h2 : y ^ (k + 1) ∈ Ball (fun g => nrm (B 3) g + η) ((τ 4 + 2) * δ) := by
          refine ball_mono _ ?_ (pow_mem_ball hy k)
          have : ((k + 1 : ℕ) : ℝ) ≤ τ 4 := by exact_mod_cast hk
          exact mul_le_mul_of_nonneg_right (by linarith) hδ0.le
        obtain ⟨z, hz, hz'⟩ := hG _ h2
        simpa using hB.mul' (n := 0) (a := 3) (b := 4) (by omega) (by omega) (by omega) (by omega)
          (hsub hz) hz'
      intro x hx
      obtain ⟨y, hy, hy'⟩ := hG x (ball_mono _ (mul_le_mul_of_nonneg_right (by linarith) hδ0.le) hx)
      simpa using hB.mul 3 (by omega) _ (hB4 y hy) _ hy'
  rintro x ⟨l, rfl, hl⟩
  set s := (l.map (nrm (B 3))).sum with hs
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
    (show 0 < (c - s) / (c * (l.length + 1)) by
      have := sub_pos.2 hl
      positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
  have h2 : c * (1 / 2) ^ k * 2 ^ k = c := by
    rw [mul_assoc, ← mul_pow]
    norm_num
  refine key (c * (1 / 2) ^ k) (by positivity) k h2.le ⟨l, rfl, ?_⟩
  rw [h2]
  have h3 : ∀ l : List G, (l.map fun g => nrm (B 3) g + c * (1 / 2) ^ k).sum =
      (l.map (nrm (B 3))).sum + l.length * (c * (1 / 2) ^ k) := by
    intro l
    induction l with
    | nil => simp
    | cons g l ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
      push_cast
      ring
  rw [h3, ← hs]
  rw [lt_div_iff₀ (by positivity)] at hk
  have h4 : 0 < c * (1 / 2 : ℝ) ^ k := by positivity
  nlinarith

/-- Conjugation by an element of `B 0` changes the escape norm by a bounded factor. -/
private lemma nrm_conj_le {κ τ : ℕ → ℕ} {r : ℕ} {G : Type*} [Group G] {B : ℕ → Set G}
    (hr : 4 ≤ r) (hB : Chain κ r B) (htrap : Trap τ r B) {x : G} (hx : x ∈ B 0) (h : G) :
    nrm (B 3) (x * h * x⁻¹) ≤ (τ 4 + 1) * nrm (B 3) h := by
  refine nrm_le (mul_nonneg (by positivity) (nrm_nonneg _ _)) fun j hj => ?_
  rw [conj_pow]
  refine hB.conj 3 (by omega) x hx _ (htrap 4 hr _ fun k hk => ?_)
  rw [← pow_mul]
  refine hB.mono (Nat.zero_le 3) (by omega) (pow_mem_of_nrm (hB.one 3 (by omega)) ?_)
  refine lt_of_le_of_lt ?_ hj
  have h1 : (k : ℝ) ≤ τ 4 + 1 := by
    have : (k : ℝ) ≤ τ 4 := by exact_mod_cast hk
    linarith
  push_cast
  calc (j : ℝ) * k * nrm (B 3) h = j * (k * nrm (B 3) h) := by ring
    _ ≤ _ := by
      gcongr
      exact nrm_nonneg _ _

/-- A deep member of the chain consists of elements of small escape norm. -/
private lemma nrm_le_of_mem {κ : ℕ → ℕ} {r : ℕ} {G : Type*} [Group G] {B : ℕ → Set G}
    (hB : Chain κ r B) (k : ℕ) (hk : 3 + k ≤ r) {x : G} (hx : x ∈ B (3 + k)) :
    nrm (B 3) x ≤ (1 / 2) ^ k := by
  refine nrm_le (by positivity) fun j hj => hB.pow_subset k 3 j hk ?_ (Set.pow_mem_pow hx)
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)] at hj
  exact_mod_cast hj.le

/-- A chain with the trapping condition carries a function supported in `B 3` whose first and second
differences are controlled by the escape norm. -/
private lemma exists_smooth (κ τ : ℕ → ℕ) : ∃ r : ℕ, 4 ≤ r ∧ ∃ C : ℝ, 1 ≤ C ∧
    ∀ {G : Type*} [Group G] {B : ℕ → Set G}, Chain κ r B → (B 0).Finite → Trap τ r B →
      ∃ f : G → ℝ, (∀ x, f x ≠ 0 → x ∈ B 3) ∧ 1 ≤ f 1 ∧
        (∀ g x, |f (g * x) - f x| ≤ C * nrm (B 3) g) ∧
        ∀ g ∈ B 3, ∀ h ∈ B 3, ∀ x, |(f (g * (h * x)) - f (h * x)) - (f (g * x) - f x)| ≤
          C * nrm (B 3) g * nrm (B 3) h := by
  classical
  obtain ⟨r, hr, c, hc0, hc1, hball⟩ := ball_nrm_subset κ τ
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < c / 4 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  set s := 3 + k with hs
  set Q : ℝ := ((κ s : ℕ) : ℝ) with hQ
  have hQ0 : 0 ≤ Q := Nat.cast_nonneg _
  set C : ℝ := 1 + 4 * Q * (2 / c) + 4 * Q * (2 * (τ 4 + 1)) * (2 / c) ^ 2 with hC
  have hCa : 0 ≤ 4 * Q * (2 / c) := by positivity
  have hCb : 0 ≤ 4 * Q * (2 * (τ 4 + 1 : ℝ)) * (2 / c) ^ 2 := by positivity
  refine ⟨max r s, hr.trans (le_max_left _ _), C, by linarith, fun {G} _ {B} hB hfin htrap => ?_⟩
  have hB' := hB.of_le (le_max_left r s)
  have htrap' : Trap τ r B := fun n hn => htrap n (hn.trans (le_max_left _ _))
  have hA := hball hB' hfin htrap'
  have h13 : (1 : G) ∈ B 3 := hB'.one 3 (by omega)
  have hinv3 := hB'.inv 3 (by omega)
  have hsub3 : B 3 ⊆ B 0 := hB'.mono (by omega) (by omega)
  set W : ℝ := (hfin.toFinset.card : ℝ) with hW
  have hW0 : 0 < W := Nat.cast_pos.2 (Finset.card_pos.2 ⟨1, hfin.mem_toFinset.2 (hsub3 h13)⟩)
  have hd0 : 0 < c / 2 := by positivity
  set ν : G → ℝ := fun g => nrm (B 3) g / (c / 2) with hνdef
  have hν : ∀ g, 0 ≤ ν g := fun g => div_nonneg (nrm_nonneg _ _) hd0.le
  have hνeq : ∀ g, ν g = 2 / c * nrm (B 3) g := fun g => by
    rw [hνdef]
    field_simp
  have hνinv : ∀ g, ν g⁻¹ = ν g := fun g => by simp only [hνdef, nrm_inv hinv3]
  have hscale : ∀ t, Ball ν t = Ball (nrm (B 3)) (t * (c / 2)) := ball_scale _ hd0
  set ψ : G → ℝ := bump ν {1} with hψ
  have hψ0 : ∀ x, 0 ≤ ψ x := bump_nonneg hν
  have hψ1 : ∀ x, ψ x ≤ 1 := bump_le_one hν
  have hψb : ∀ x, ψ x ≠ 0 → x ∈ Ball ν 1 := fun x hx => by
    obtain ⟨y, hy, hy'⟩ := exists_of_bump_pos (lt_of_le_of_ne (hψ0 x) (Ne.symm hx))
    rwa [← inv_mul_eq_one.1 (Set.mem_singleton_iff.1 hy')]
  have hψ3 : ∀ x, ψ x ≠ 0 → x ∈ B 3 := fun x hx => by
    have := hψb x hx
    rw [hscale] at this
    exact hA (ball_mono _ (by linarith) this)
  have hθs : ψ.support.Finite := hfin.subset fun x hx => hsub3 (hψ3 x hx)
  set A := hfin.toFinset with hAdef
  have hmA : ∀ x, ψ x ≠ 0 → x ∈ A := fun x hx => hfin.mem_toFinset.2 (hsub3 (hψ3 x hx))
  have hsupp : ∀ x, avg ψ ψ x ≠ 0 → x ∈ B 3 := by
    intro x hx
    obtain ⟨y, hy⟩ : ∃ y, ψ (x * y) * ψ y ≠ 0 := by
      by_contra! h
      exact hx (by simp [avg, h])
    have h1 := mul_mem_ball (hψb _ (left_ne_zero_of_mul hy))
      (inv_mem_ball hνinv (hψb _ (right_ne_zero_of_mul hy)))
    rw [mul_inv_cancel_right, hscale] at h1
    exact hA (ball_mono _ (by linarith) h1)
  have hone : W ≤ 4 * Q * avg ψ ψ 1 := by
    have hs' : s ≤ max r s := le_max_right _ _
    set T := (hfin.subset (hB.mono (Nat.zero_le s) hs')).toFinset with hT
    have h1 : W ≤ Q * T.card := by
      obtain ⟨F, hF, hcov⟩ := hB.cov s hs'
      have h2 : A ⊆ F * T := fun x hx => by
        obtain ⟨f, hf, h⟩ := hcov x (hfin.mem_toFinset.1 hx)
        exact Finset.mem_mul.2 ⟨f, hf, f⁻¹ * x, (Set.Finite.mem_toFinset _).2 h,
          mul_inv_cancel_left _ _⟩
      have h3 := (Finset.card_le_card h2).trans
        (Finset.card_mul_le.trans (Nat.mul_le_mul_right _ hF))
      rw [hW, hQ]
      exact_mod_cast h3
    have h4 : (T.card : ℝ) * (1 / 4) ≤ avg ψ ψ 1 := by
      have h5 : avg ψ ψ 1 = ∑ y ∈ A, ψ y * ψ y := by
        unfold avg
        rw [tsum_eq_sum (s := A)]
        · simp
        · intro y hy
          rw [not_imp_comm.1 (hmA y) hy, mul_zero]
      rw [h5, ← nsmul_eq_mul]
      have hTA : T ⊆ A := fun x hx =>
        hfin.mem_toFinset.2 (hB.mono (Nat.zero_le s) hs' ((Set.Finite.mem_toFinset _).1 hx))
      refine (Finset.card_nsmul_le_sum T _ _ fun y hy => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hTA fun y _ _ => mul_self_nonneg _)
      have h6 := nrm_le_of_mem hB k hs' ((Set.Finite.mem_toFinset _).1 hy)
      have h7 : ν y ≤ 1 / 2 := by
        rw [hνdef]
        change nrm (B 3) y / (c / 2) ≤ 1 / 2
        rw [div_le_iff₀ hd0]
        linarith
      have h8 : 1 / 2 ≤ ψ y := by
        have := le_bump hν (O := {1}) (x := y) [y] (by simp)
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
        exact (by linarith : 1 / 2 ≤ 1 - ν y).trans this
      nlinarith
    calc W ≤ Q * T.card := h1
      _ = 4 * Q * (T.card * (1 / 4)) := by ring
      _ ≤ _ := by gcongr
  have hdiff1 : ∀ g x, |avg ψ ψ (g * x) - avg ψ ψ x| ≤ ν g * W := by
    intro g x
    rw [avg_sub ψ ψ hθs, tsum_eq_sum (s := A)]
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (ν g) fun y _ => ?_).trans ?_
      · rw [abs_mul, abs_of_nonneg (hψ0 y)]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hψ1 y)).trans
          (abs_bump_sub_le hν hνinv g _)
      · rw [nsmul_eq_mul, mul_comm]
    · intro y hy
      rw [not_imp_comm.1 (hmA y) hy, mul_zero]
  have hdiff2 : ∀ g ∈ B 3, ∀ h ∈ B 3, ∀ x,
      |(avg ψ ψ (g * (h * x)) - avg ψ ψ (h * x)) - (avg ψ ψ (g * x) - avg ψ ψ x)| ≤
        ν g * (2 * W * ((τ 4 + 1) * ν h)) := by
    intro g hg h hh x
    by_cases hx : x ∈ B 0
    · refine abs_second_diff_le hθs (hν g) (fun z => abs_bump_sub_le hν hνinv g z) ?_
      set u := x⁻¹ * h⁻¹ * x with hu
      have hνu : ν u ≤ (τ 4 + 1) * ν h := by
        have := nrm_conj_le hr hB' htrap' (hB'.inv 0 (by omega) x hx) h⁻¹
        rw [inv_inv, nrm_inv hinv3] at this
        rw [hνeq, hνeq]
        calc _ ≤ 2 / c * ((τ 4 + 1) * nrm (B 3) h) := by gcongr
          _ = _ := by ring
      rw [tsum_eq_sum (s := A ∪ u⁻¹ • A)]
      · refine (Finset.sum_le_card_nsmul _ _ ((τ 4 + 1) * ν h) fun y _ =>
          (abs_bump_sub_le hν hνinv u y).trans hνu).trans ?_
        rw [nsmul_eq_mul]
        have h1 : ((A ∪ u⁻¹ • A).card : ℝ) ≤ 2 * W := by
          have := Finset.card_union_le A (u⁻¹ • A)
          rw [Finset.card_smul_finset] at this
          rw [hW]
          exact_mod_cast this.trans (by omega)
        have h2 : 0 ≤ (τ 4 + 1) * ν h := mul_nonneg (by positivity) (hν h)
        gcongr
      · intro y hy
        rw [Finset.mem_union, not_or, Finset.mem_inv_smul_finset_iff, smul_eq_mul] at hy
        rw [not_imp_comm.1 (hmA y) hy.1, not_imp_comm.1 (hmA _) hy.2]
        simp
    · have hz : ∀ l ∈ B 2, avg ψ ψ (l * x) = 0 := fun l hl => by
        by_contra hne
        have := hB'.mul' (n := 0) (a := 2) (b := 3) (by omega) (by omega) (by omega) (by omega)
          (hB'.inv 2 (by omega) _ hl) (hsupp _ hne)
        rw [inv_mul_cancel_left] at this
        exact hx this
      have h1 := hz h (hB'.mono (by omega) (by omega) hh)
      have h2 := hz g (hB'.mono (by omega) (by omega) hg)
      have h3 := hz (g * h) (hB'.mul 2 (by omega) _ hg _ hh)
      have h4 := hz 1 (hB'.one 2 (by omega))
      rw [one_mul] at h4
      rw [← mul_assoc, h1, h2, h3, h4]
      simp only [sub_self, abs_zero]
      have := hν g
      have := hν h
      positivity
  have hq : 0 ≤ 4 * Q / W := by positivity
  refine ⟨fun x => 4 * Q / W * avg ψ ψ x, fun x hx => hsupp x (right_ne_zero_of_mul hx), ?_,
    fun g x => ?_, fun g hg h hh x => ?_⟩
  · change 1 ≤ 4 * Q / W * avg ψ ψ 1
    rw [div_mul_eq_mul_div, one_le_div hW0]
    exact hone
  · have h0 := nrm_nonneg (B 3) g
    rw [← mul_sub, abs_mul, abs_of_nonneg hq]
    calc _ ≤ 4 * Q / W * (ν g * W) := by gcongr; exact hdiff1 g x
      _ = 4 * Q * (2 / c) * nrm (B 3) g := by
        rw [hνeq]
        field_simp
      _ ≤ C * nrm (B 3) g := by gcongr; linarith
  · have h0 := nrm_nonneg (B 3) g
    have h0' := nrm_nonneg (B 3) h
    rw [← mul_sub, ← mul_sub, ← mul_sub, abs_mul, abs_of_nonneg hq]
    calc _ ≤ 4 * Q / W * (ν g * (2 * W * ((τ 4 + 1) * ν h))) := by gcongr; exact hdiff2 g hg h hh x
      _ = 4 * Q * (2 * (τ 4 + 1)) * (2 / c) ^ 2 * nrm (B 3) g * nrm (B 3) h := by
        rw [hνeq, hνeq]
        field_simp
      _ ≤ C * nrm (B 3) g * nrm (B 3) h := by gcongr; linarith

end Smooth

section ShortBasis

/-- A normal series obtained by adjoining elements which are central modulo the previous step lies
in the upper central series. -/
private lemma series_le_upperCentralSeries {Γ : Type*} [Group Γ] {S : Set Γ}
    (hS : Subgroup.closure S = ⊤) {N : Subgroup Γ} [hN : N.Normal]
    (K : ℕ → Subgroup Γ) (u : ℕ → Γ) (h0 : K 0 = N)
    (hsucc : ∀ j, K (j + 1) = K j ⊔ Subgroup.zpowers (u j))
    (hc : ∀ s ∈ S, ∀ j, s * u j * s⁻¹ * (u j)⁻¹ ∈ K j) (j : ℕ) :
    (K j).Normal ∧
      (K j).map (QuotientGroup.mk' N) ≤ Subgroup.upperCentralSeries (Γ ⧸ N) j := by
  have hcomm : ∀ j, (K j).Normal → ∀ x ∈ K (j + 1), ∀ g, x * g * x⁻¹ * g⁻¹ ∈ K j := by
    intro j hj x hx g
    have h1 : QuotientGroup.mk' (K j) (u j) ∈ Subgroup.center (Γ ⧸ K j) := by
      rw [Subgroup.mem_center_iff]
      intro y
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (K j) y
      have h2 : Subgroup.closure S ≤ (Subgroup.centralizer
          {QuotientGroup.mk' (K j) (u j)}).comap (QuotientGroup.mk' (K j)) := by
        rw [Subgroup.closure_le]
        intro s hs
        rw [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff]
        have h3 := (QuotientGroup.eq_one_iff _).2 (hc s hs j)
        rw [← QuotientGroup.mk'_apply, map_mul, map_inv, map_mul, map_inv, map_mul,
          mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h3
        exact h3
      rw [hS] at h2
      have h4 := h2 (Subgroup.mem_top y)
      rwa [Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff] at h4
    have h5 : K (j + 1) ≤ (Subgroup.center (Γ ⧸ K j)).comap (QuotientGroup.mk' (K j)) := by
      rw [hsucc]
      refine sup_le (fun z hz => ?_) (by rwa [Subgroup.zpowers_le, Subgroup.mem_comap])
      rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff z).2 hz]
      exact Subgroup.one_mem _
    have h6 := Subgroup.mem_center_iff.1 (Subgroup.mem_comap.1 (h5 hx)) (QuotientGroup.mk' (K j) g)
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_mul, map_inv, map_mul, map_inv,
      map_mul, ← h6, mul_inv_cancel_right, mul_inv_cancel]
  induction j with
  | zero =>
    rw [h0]
    refine ⟨hN, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot]
    exact (QuotientGroup.eq_one_iff x).2 hx
  | succ j ih =>
    have hle : K j ≤ K (j + 1) := by
      rw [hsucc]
      exact le_sup_left
    refine ⟨⟨fun x hx g => ?_⟩, ?_⟩
    · have h1 := (K (j + 1)).mul_mem (hle ((K j).inv_mem (hcomm j ih.1 x hx g))) hx
      convert h1 using 1
      group
    · rintro _ ⟨x, hx, rfl⟩
      rw [Subgroup.mem_upperCentralSeries_succ_iff]
      intro y
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N y
      exact ih.2 ⟨_, hcomm j ih.1 x hx y, by
        simp only [map_mul, map_inv, commutatorElement_def]⟩

variable {G : Type*} [Group G] {A : Set G} {f : G → ℝ} {C : ℝ}

private lemma nrm_le_of_diff (h0 : ∀ x, f x ≠ 0 → x ∈ A) (h1 : 1 ≤ f 1) {g : G} {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ x, |f (g * x) - f x| ≤ t) : nrm A g ≤ t := by
  refine nrm_le ht fun j hj => h0 _ fun hz => ?_
  have h2 : ∀ j : ℕ, |f (g ^ j) - f 1| ≤ j * t := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h3 := h (g ^ j)
      rw [← pow_succ'] at h3
      push_cast
      calc _ = |(f (g ^ (j + 1)) - f (g ^ j)) + (f (g ^ j) - f 1)| := by
            congr 1
            ring
        _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have h4 := h2 j
  rw [hz, zero_sub, abs_neg, abs_of_nonneg (by linarith)] at h4
  linarith

private lemma nrm_mul_le (hC : 0 ≤ C) (h0 : ∀ x, f x ≠ 0 → x ∈ A) (h1 : 1 ≤ f 1)
    (h2 : ∀ g x, |f (g * x) - f x| ≤ C * nrm A g) (g h : G) :
    nrm A (g * h) ≤ C * (nrm A g + nrm A h) := by
  refine nrm_le_of_diff h0 h1
    (mul_nonneg hC (add_nonneg (nrm_nonneg _ _) (nrm_nonneg _ _))) fun x => ?_
  rw [mul_assoc]
  calc _ = |(f (g * (h * x)) - f (h * x)) + (f (h * x) - f x)| := by
        congr 1
        ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith [h2 g (h * x), h2 h x])

private lemma nrm_pow_le (hC : 0 ≤ C) (h0 : ∀ x, f x ≠ 0 → x ∈ A) (h1 : 1 ≤ f 1)
    (h2 : ∀ g x, |f (g * x) - f x| ≤ C * nrm A g) (g : G) (n : ℕ) :
    nrm A (g ^ n) ≤ n * (C * nrm A g) := by
  have h3 := mul_nonneg hC (nrm_nonneg A g)
  refine nrm_le_of_diff h0 h1 (by positivity) ?_
  induction n with
  | zero => simp
  | succ n ih =>
    intro x
    rw [pow_succ', mul_assoc]
    push_cast
    calc _ = |(f (g * (g ^ n * x)) - f (g ^ n * x)) + (f (g ^ n * x) - f x)| := by
          congr 1
          ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith [h2 g (g ^ n * x), ih x])

private lemma nrm_commutator_le (hC : 0 ≤ C) (h0 : ∀ x, f x ≠ 0 → x ∈ A) (h1 : 1 ≤ f 1)
    (h3 : ∀ g ∈ A, ∀ h ∈ A, ∀ x, |(f (g * (h * x)) - f (h * x)) - (f (g * x) - f x)| ≤
      C * nrm A g * nrm A h) {g h : G} (hg : g ∈ A) (hh : h ∈ A) :
    nrm A (g * h * g⁻¹ * h⁻¹) ≤ 2 * C * nrm A g * nrm A h := by
  have hg0 := nrm_nonneg A g
  have hh0 := nrm_nonneg A h
  refine nrm_le_of_diff h0 h1 (by positivity) fun x => ?_
  have h4 := h3 g hg h hh (g⁻¹ * (h⁻¹ * x))
  have h5 := h3 h hh g hg (g⁻¹ * (h⁻¹ * x))
  simp only [mul_inv_cancel_left, mul_assoc] at h4 h5 ⊢
  rw [abs_le] at h4 h5 ⊢
  constructor <;> nlinarith

/-- Taking powers is approximately linear for the first differences of `f`. -/
private lemma abs_pow_sub_le (hC : 0 ≤ C) (h0 : ∀ x, f x ≠ 0 → x ∈ A)
    (h1 : 1 ≤ f 1) (h2 : ∀ g x, |f (g * x) - f x| ≤ C * nrm A g)
    (h3 : ∀ g ∈ A, ∀ h ∈ A, ∀ x, |(f (g * (h * x)) - f (h * x)) - (f (g * x) - f x)| ≤
      C * nrm A g * nrm A h) {g : G} {n : ℕ} (hn : ∀ l ≤ n, g ^ l ∈ A) (x : G) :
    |f (g ^ n * x) - f x - n * (f (g * x) - f x)| ≤ (C * (n * nrm A g)) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp
  have hg0 := nrm_nonneg A g
  refine (abs_pow_diff_le (e := C * nrm A g * (n * (C * nrm A g))) n fun j hj => ?_).trans
    (le_of_eq (by ring))
  refine (h3 g (by simpa using hn 1 hn0) _ (hn j hj.le) x).trans ?_
  gcongr
  refine (nrm_pow_le hC h0 h1 h2 g j).trans ?_
  gcongr

/-- If suitable powers of `g` and `h` are close, then `g ^ a * h⁻¹` is shorter than `h`. -/
private lemma nrm_lt_of_close (hC : 1 ≤ C) (hA : (1 : G) ∈ A) (h0 : ∀ x, f x ≠ 0 → x ∈ A)
    (h1 : 1 ≤ f 1) (h2 : ∀ g x, |f (g * x) - f x| ≤ C * nrm A g)
    (h3 : ∀ g ∈ A, ∀ h ∈ A, ∀ x, |(f (g * (h * x)) - f (h * x)) - (f (g * x) - f x)| ≤
      C * nrm A g * nrm A h) {ρ : ℝ} (hρ : 0 < ρ) (hρC : 16 * C ^ 4 * ρ ≤ 1) {g h : G} {a n : ℕ}
    (hn : ρ / 2 < n * nrm A h) (hn' : n * nrm A h ≤ ρ) (ha : (a * n : ℕ) * nrm A g ≤ ρ)
    (hd : nrm A (h ^ n * (g ^ (a * n))⁻¹) ≤ ρ / (8 * C)) : nrm A (g ^ a * h⁻¹) < nrm A h := by
  have hC0 : 0 < C := by linarith
  have hg0 := nrm_nonneg A g
  have hh0 := nrm_nonneg A h
  have hn0 : (0 : ℝ) < n := by
    by_contra hneg
    have : (n : ℝ) = 0 := le_antisymm (not_lt.1 hneg) (Nat.cast_nonneg _)
    rw [this] at hn
    linarith
  have hC4 : 1 ≤ C ^ 4 := one_le_pow₀ hC
  have hρ1 : ρ < 1 := by nlinarith
  have hp : n * nrm A (g ^ a) ≤ C * ρ := by
    calc n * nrm A (g ^ a) ≤ n * (a * (C * nrm A g)) := by
          gcongr
          exact nrm_pow_le hC0.le h0 h1 h2 g a
      _ = C * ((a * n : ℕ) * nrm A g) := by
          push_cast
          ring
      _ ≤ C * ρ := by gcongr
  have e1 := abs_pow_sub_le hC0.le h0 h1 h2 h3 (g := g ^ a) (n := n) (fun l hl => by
    rw [← pow_mul]
    refine pow_mem_of_nrm hA (lt_of_le_of_lt (le_trans ?_ ha) hρ1)
    gcongr)
  have e2 := abs_pow_sub_le hC0.le h0 h1 h2 h3 (g := h) (n := n) (fun l hl =>
    pow_mem_of_nrm hA (lt_of_le_of_lt (le_trans (by gcongr) hn') hρ1))
  have b1 : (C * (n * nrm A (g ^ a))) ^ 2 ≤ C ^ 4 * ρ ^ 2 := by
    calc _ ≤ (C * (C * ρ)) ^ 2 := by
          have := nrm_nonneg A (g ^ a)
          gcongr
      _ = _ := by ring
  have b2 : (C * (n * nrm A h)) ^ 2 ≤ C ^ 4 * ρ ^ 2 := by
    calc _ ≤ (C * ρ) ^ 2 := by gcongr
      _ = C ^ 2 * ρ ^ 2 := by ring
      _ ≤ _ := by
        gcongr
        norm_num
  have b3 : 16 * (C ^ 4 * ρ ^ 2) ≤ ρ := by nlinarith
  have hmain : nrm A (g ^ a * h⁻¹) ≤ ρ / 4 / n := by
    refine nrm_le_of_diff h0 h1 (by positivity) fun x => ?_
    obtain ⟨y, rfl⟩ : ∃ y, x = h * y := ⟨h⁻¹ * x, by simp⟩
    rw [mul_assoc, inv_mul_cancel_left, le_div_iff₀ hn0]
    have c1 := e1 y
    have c2 := e2 y
    have c3 : |f (h ^ n * y) - f (g ^ (a * n) * y)| ≤ ρ / 8 := by
      have h4 := h2 (h ^ n * (g ^ (a * n))⁻¹) (g ^ (a * n) * y)
      rw [mul_assoc, inv_mul_cancel_left] at h4
      refine h4.trans ((mul_le_mul_of_nonneg_left hd hC0.le).trans (le_of_eq ?_))
      field_simp
    rw [← pow_mul] at c1
    rw [← abs_of_pos hn0, ← abs_mul]
    rw [abs_le] at c1 c2 c3 ⊢
    constructor <;> nlinarith
  refine hmain.trans_lt ?_
  rw [div_lt_iff₀ hn0]
  linarith

/-- For `0 < t ≤ ρ` some power of two times `t` lies in `(ρ / 2, ρ]`. -/
private lemma exists_two_pow_mul {t ρ : ℝ} (ht : 0 < t) (htρ : t ≤ ρ) :
    ∃ a : ℕ, ρ / 2 < (2 ^ a : ℕ) * t ∧ (2 ^ a : ℕ) * t ≤ ρ := by
  have hex : ∃ a : ℕ, ρ < 2 ^ (a + 1) * t := by
    obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (ρ / t) (one_lt_two (α := ℝ))
    refine ⟨a, ?_⟩
    rw [div_lt_iff₀ ht] at ha
    refine ha.trans_le ?_
    gcongr
    · norm_num
    · omega
  classical
  refine ⟨Nat.find hex, ?_, ?_⟩
  · have := Nat.find_spec hex
    rw [pow_succ] at this
    push_cast
    linarith
  · push_cast
    rcases h : Nat.find hex with _ | b
    · simpa using htρ
    · exact not_lt.1 (Nat.find_min hex (show b < Nat.find hex by omega))

/-- **Gromov type short basis argument.** If `f` is a function supported in the finite symmetric set
`A` whose differences are controlled by the escape norm, then the group generated by the elements of
escape norm at most `ρ` is nilpotent modulo the elements of escape norm `0`, with step and number of
generators bounded by the number of translates of a small set needed to cover `A`. -/
private lemma short_basis (hC : 1 ≤ C) (hA : (1 : G) ∈ A) (hAinv : ∀ x ∈ A, x⁻¹ ∈ A)
    (hfin : A.Finite) (h0 : ∀ x, f x ≠ 0 → x ∈ A) (h1 : 1 ≤ f 1)
    (h2 : ∀ g x, |f (g * x) - f x| ≤ C * nrm A g)
    (h3 : ∀ g ∈ A, ∀ h ∈ A, ∀ x, |(f (g * (h * x)) - f (h * x)) - (f (g * x) - f x)| ≤
      C * nrm A g * nrm A h) {ρ : ℝ} (hρ : 0 < ρ) (hρC : 16 * C ^ 4 * ρ ≤ 1) {E : Set G}
    (hE : ∀ x ∈ E, ∀ y ∈ E, nrm A (x⁻¹ * y) ≤ ρ / (8 * C)) {F : Finset G}
    (hF : ∀ x ∈ A, ∃ g ∈ F, g⁻¹ * x ∈ E) :
    ∃ (H : Subgroup G) (N : Subgroup H) (_ : N.Normal) (S : Finset (H ⧸ N)),
      Subgroup.upperCentralSeries (H ⧸ N) F.card = ⊤ ∧ S.card ≤ F.card ∧
        Subgroup.closure (S : Set (H ⧸ N)) = ⊤ ∧ ((↑) '' (N : Set H) : Set G) ⊆ A ∧
        ∀ g, nrm A g ≤ ρ → g ∈ H := by
  classical
  have hC0 : 0 < C := by linarith
  have hC4 : 1 ≤ C ^ 4 := one_le_pow₀ hC
  have hC14 : C ≤ C ^ 4 := le_self_pow₀ hC (by norm_num)
  have hρ1 : ρ < 1 := by nlinarith
  have hCρ : 2 * C * ρ < 1 := by nlinarith
  have hmemA : ∀ g, nrm A g ≤ ρ → g ∈ A := fun g hg => by
    simpa using pow_mem_of_nrm hA (j := 1) (g := g) (by push_cast; linarith)
  have hnrm1 : nrm A (1 : G) = 0 :=
    le_antisymm (nrm_le le_rfl fun j _ => by simpa using hA) (nrm_nonneg _ _)
  set H : Subgroup G := Subgroup.closure {g | nrm A g ≤ ρ} with hH
  set S : Set H := {x | nrm A (x : G) ≤ ρ} with hSdef
  have hS : Subgroup.closure S = ⊤ := Subgroup.closure_closure_coe_preimage
  have hSfin : S.Finite := Set.Finite.of_finite_image
    (hfin.subset (by rintro _ ⟨x, hx, rfl⟩; exact hmemA _ hx)) Subtype.val_injective.injOn
  let N : Subgroup H :=
    { carrier := {x | nrm A (x : G) = 0}
      one_mem' := hnrm1
      mul_mem' := fun {x y} hx hy => le_antisymm (by
        have := nrm_mul_le hC0.le h0 h1 h2 (x : G) y
        rwa [show nrm A (x : G) = 0 from hx, show nrm A (y : G) = 0 from hy, add_zero, mul_zero]
          at this) (nrm_nonneg _ _)
      inv_mem' := fun {x} hx => (nrm_inv hAinv (x : G)).trans hx }
  have hN : ∀ x : H, x ∈ N ↔ nrm A (x : G) = 0 := fun x => Iff.rfl
  -- a shortest element of `S` outside a given subgroup
  have hpick : ∀ K : Subgroup H, ∃ u : H, u ∈ S ∧ ((∃ x ∈ S, x ∉ K) → u ∉ K ∧
      ∀ x ∈ S, x ∉ K → nrm A (u : G) ≤ nrm A (x : G)) ∧ ((∀ x ∈ S, x ∈ K) → u = 1) := by
    intro K
    by_cases hK : ∃ x ∈ S, x ∉ K
    · obtain ⟨u, hu, hmin⟩ := Set.exists_min_image (S \ K) (fun x => nrm A (x : G))
        (hSfin.subset Set.sdiff_subset) (by obtain ⟨x, hx, hx'⟩ := hK; exact ⟨x, hx, hx'⟩)
      refine ⟨u, hu.1, fun _ => ⟨hu.2, fun x hx hx' => hmin x ⟨hx, hx'⟩⟩, fun h => ?_⟩
      obtain ⟨x, hx, hx'⟩ := hK
      exact absurd (h x hx) hx'
    · refine ⟨1, ?_, fun h => absurd h hK, fun _ => rfl⟩
      change nrm A ((1 : H) : G) ≤ ρ
      rw [Subgroup.coe_one, hnrm1]
      exact hρ.le
  choose pick hpS hpK hp1 using hpick
  let K : ℕ → Subgroup H := fun n =>
    Nat.rec (motive := fun _ => Subgroup H) N (fun _ L => L ⊔ Subgroup.zpowers (pick L)) n
  set u : ℕ → H := fun n => pick (K n) with hu
  have hK0 : K 0 = N := rfl
  have hKs : ∀ j, K (j + 1) = K j ⊔ Subgroup.zpowers (u j) := fun j => rfl
  have hKmono : Monotone K := monotone_nat_of_le_succ fun j => by
    rw [hKs]
    exact le_sup_left
  have hupos : ∀ j, (∃ x ∈ S, x ∉ K j) → 0 < nrm A (u j : G) := fun j hj => by
    refine lt_of_le_of_ne (nrm_nonneg _ _) fun h => (hpK (K j) hj).1 ?_
    exact hKmono (Nat.zero_le j) ((hN _).2 h.symm)
  have hcom : ∀ s ∈ S, ∀ t ∈ S, nrm A ((s * t * s⁻¹ * t⁻¹ : H) : G) ≤
      2 * C * ρ * nrm A (t : G) := by
    intro s hs t ht
    push_cast
    refine (nrm_commutator_le hC0.le h0 h1 h3 (hmemA _ hs) (hmemA _ ht)).trans ?_
    have := nrm_nonneg A (t : G)
    gcongr
    exact hs
  have hNn : N.Normal := by
    refine ⟨fun n hn g => ?_⟩
    have hle : Subgroup.closure S ≤ Subgroup.normalizer (N : Set H) := by
      rw [Subgroup.closure_le]
      have h4 : ∀ s ∈ S, ∀ n ∈ N, s * n * s⁻¹ ∈ N := by
        intro s hs n hn
        have hnS : n ∈ S := by
          change nrm A (n : G) ≤ ρ
          rw [(hN n).1 hn]
          exact hρ.le
        have h5 := hcom s hs n hnS
        rw [(hN n).1 hn, mul_zero] at h5
        have h6 := N.mul_mem ((hN _).2 (le_antisymm h5 (nrm_nonneg _ _))) hn
        rwa [inv_mul_cancel_right] at h6
      intro s hs
      rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff]
      refine fun n => ⟨h4 s hs n, fun h => ?_⟩
      have hs' : s⁻¹ ∈ S := by
        change nrm A ((s⁻¹ : H) : G) ≤ ρ
        rw [Subgroup.coe_inv, nrm_inv hAinv]
        exact hs
      have h7 := h4 _ hs' _ h
      convert h7 using 1
      group
    rw [hS] at hle
    exact (Subgroup.mem_normalizer_iff.1 (hle (Subgroup.mem_top g)) n).1 hn
  have hcent : ∀ s ∈ S, ∀ j, s * u j * s⁻¹ * (u j)⁻¹ ∈ K j := by
    intro s hs j
    by_cases hj : ∃ x ∈ S, x ∉ K j
    · by_contra hneg
      have h4 := hcom s hs (u j) (hpS _)
      have h5 := hupos j hj
      have h6 : 2 * C * ρ * nrm A (u j : G) < nrm A (u j : G) := by nlinarith
      refine absurd ((hpK (K j) hj).2 _ ?_ hneg) (not_le.2 (h4.trans_lt h6))
      exact (h4.trans h6.le).trans (hpS _)
    · have h4 : u j = 1 := hp1 _ fun x hx => by
        by_contra h
        exact hj ⟨x, hx, h⟩
      rw [h4]
      simp
  have hstop : ∀ x ∈ S, x ∈ K F.card := by
    by_contra! hcon
    have hj : ∀ j ≤ F.card, ∃ x ∈ S, x ∉ K j := fun j hj => by
      obtain ⟨x, hx, hx'⟩ := hcon
      exact ⟨x, hx, fun h => hx' (hKmono hj h)⟩
    have hex : ∀ j : Fin (F.card + 1), ∃ a : ℕ, ρ / 2 < (2 ^ a : ℕ) * nrm A (u j : G) ∧
        (2 ^ a : ℕ) * nrm A (u j : G) ≤ ρ := fun j =>
      exists_two_pow_mul (hupos j (hj j (Nat.lt_succ_iff.1 j.2))) (hpS _)
    choose a ha ha' using hex
    have hv : ∀ j : Fin (F.card + 1), ∃ g ∈ F, g⁻¹ * ((u j : G) ^ (2 ^ a j))⁻¹ ∈ E := fun j =>
      hF _ (hAinv _ (pow_mem_of_nrm hA ((ha' j).trans_lt hρ1)))
    choose b hb hb' using hv
    obtain ⟨i, j, hij, hbij⟩ : ∃ i j : Fin (F.card + 1), i < j ∧ b i = b j := by
      obtain ⟨i, -, j, -, hne, h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (s := (Finset.univ : Finset (Fin (F.card + 1)))) (t := F) (by simp) (f := b)
        (fun i _ => hb i)
      rcases lt_or_gt_of_ne hne with h' | h'
      · exact ⟨i, j, h', h⟩
      · exact ⟨j, i, h', h.symm⟩
    have hjF : (j : ℕ) ≤ F.card := Nat.lt_succ_iff.1 j.2
    have hiF : (i : ℕ) ≤ F.card := Nat.lt_succ_iff.1 i.2
    have hKij : K (i + 1) ≤ K j := hKmono (Nat.succ_le_of_lt hij)
    have huj := hpK (K j) (hj j hjF)
    have hle : nrm A (u i : G) ≤ nrm A (u j : G) := (hpK (K i) (hj i hiF)).2 _ (hpS _)
      fun h => huj.1 (hKmono hij.le h)
    have haij : a j ≤ a i := by
      by_contra! hlt
      have h4 : ((2 ^ (a i + 1) : ℕ) : ℝ) * nrm A (u i : G) ≤ (2 ^ a j : ℕ) * nrm A (u j : G) := by
        have := nrm_nonneg A (u i : G)
        gcongr
        exact hlt
      have h5 := ha i
      have h6 := ha' j
      rw [pow_succ] at h4
      push_cast at h4 h5 h6
      linarith
    have hpow : 2 ^ (a i - a j) * 2 ^ a j = 2 ^ a i := by
      rw [← pow_add, Nat.sub_add_cancel haij]
    have hlt := nrm_lt_of_close hC hA h0 h1 h2 h3 hρ hρC (g := (u i : G)) (h := (u j : G))
      (a := 2 ^ (a i - a j)) (n := 2 ^ a j) (ha j) (ha' j) (by rw [hpow]; exact ha' i) (by
        rw [hpow]
        have h9 := hb' i
        rw [hbij] at h9
        have := hE _ (hb' j) _ h9
        convert this using 2
        group)
    have hw : u i ^ (2 ^ (a i - a j)) * (u j)⁻¹ ∉ K j := fun h => by
      have hui : u i ∈ K j := hKij (by
        rw [hKs]
        exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
      have h4 := (K j).mul_mem ((K j).inv_mem h) ((K j).pow_mem hui (2 ^ (a i - a j)))
      rw [mul_inv_rev, inv_inv, inv_mul_cancel_right] at h4
      exact huj.1 h4
    refine absurd (huj.2 _ ?_ hw) (not_le.2 (by push_cast at hlt ⊢; exact hlt))
    change nrm A _ ≤ ρ
    push_cast at hlt ⊢
    exact hlt.le.trans (hpS _)
  have hKtop : K F.card = ⊤ := top_le_iff.1 (hS ▸ (Subgroup.closure_le _).2 hstop)
  have hser := (series_le_upperCentralSeries hS K u hK0 hKs hcent F.card).2
  have hsurj := QuotientGroup.mk'_surjective N
  refine ⟨H, N, hNn, (Finset.range F.card).image fun j => (QuotientGroup.mk' N (u j)), ?_,
    Finset.card_image_le.trans (by simp), ?_, ?_, fun g hg => Subgroup.subset_closure hg⟩
  · rw [hKtop, Subgroup.map_top_of_surjective _ hsurj] at hser
    exact top_le_iff.1 hser
  · have h4 : ∀ j ≤ F.card, (K j).map (QuotientGroup.mk' N) ≤ Subgroup.closure
        (((Finset.range F.card).image fun j => (QuotientGroup.mk' N (u j)) : Finset (H ⧸ N)) :
          Set (H ⧸ N)) := by
      intro j
      induction j with
      | zero =>
        rintro - _ ⟨x, hx, rfl⟩
        rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 (show x ∈ N from hx)]
        exact Subgroup.one_mem _
      | succ j ih =>
        intro hj
        rw [hKs, Subgroup.map_sup, MonoidHom.map_zpowers]
        refine sup_le (ih (by omega)) (Subgroup.zpowers_le.2 (Subgroup.subset_closure ?_))
        exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))
    have h5 := h4 _ le_rfl
    rw [hKtop, Subgroup.map_top_of_surjective _ hsurj] at h5
    exact top_le_iff.1 h5
  · rintro _ ⟨x, hx, rfl⟩
    exact hmemA _ (((hN x).1 hx).le.trans hρ.le)

end ShortBasis

/-- **Structure of trapped chains.** A finite chain with the trapping condition contains the normal
subgroup `N` of a group `H` such that `H ⧸ N` is nilpotent, with step and number of generators
bounded in terms of `κ` and `τ`, and `H` contains a member of the chain of bounded index. -/
private lemma structure_of_trapped_chain (κ τ : ℕ → ℕ) : ∃ r C : ℕ,
    ∀ {G : Type*} [Group G] {B : ℕ → Set G}, Chain κ r B → (B 0).Finite → Trap τ r B →
      ∃ (H : Subgroup G) (N : Subgroup H) (_ : N.Normal) (S : Finset (H ⧸ N)),
        Subgroup.upperCentralSeries (H ⧸ N) C = ⊤ ∧ S.card ≤ C ∧
          Subgroup.closure (S : Set (H ⧸ N)) = ⊤ ∧ ((↑) '' (N : Set H) : Set G) ⊆ B 0 ∧
          B r ⊆ H := by
  obtain ⟨r, hr, C, hC, hf⟩ := exists_smooth κ τ
  have hC0 : 0 < C := by linarith
  set ρ : ℝ := 1 / (16 * C ^ 4) with hρ
  have hρ0 : 0 < ρ := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < ρ / (8 * C) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨max r (3 + k + 1), κ (3 + k + 1), fun {G} _ {B} hB hfin htrap => ?_⟩
  have hs : 3 + k + 1 ≤ max r (3 + k + 1) := le_max_right _ _
  obtain ⟨f, h0, h1, h2, h3⟩ := hf (hB.of_le (le_max_left _ _)) hfin
    fun n hn => htrap n (hn.trans (le_max_left _ _))
  have h30 : B 3 ⊆ B 0 := hB.mono (by omega) (by omega)
  obtain ⟨F, hF, hcov⟩ := hB.cov (3 + k + 1) hs
  obtain ⟨H, N, hN, S, hS1, hS2, hS3, hS4, hS5⟩ := short_basis hC (hB.one 3 (by omega))
    (hB.inv 3 (by omega)) (hfin.subset h30) h0 h1 h2 h3 hρ0
    (by rw [hρ, mul_one_div_cancel (by positivity)]) (E := B (3 + k + 1))
    (fun x hx y hy => (nrm_le_of_mem hB k (by omega)
      (hB.mul (3 + k) (by omega) _ (hB.inv _ hs _ hx) _ hy)).trans hk.le) (F := F)
    fun x hx => hcov x (h30 hx)
  refine ⟨H, N, hN, S, top_le_iff.1 (hS1.symm.le.trans (Subgroup.upperCentralSeries_mono _ hF)),
    hS2.trans hF, hS3, hS4.trans h30, fun x hx => hS5 x ?_⟩
  refine (nrm_le_of_mem hB k (by omega) (hB.mono (by omega) le_rfl hx)).trans (hk.le.trans ?_)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

section SmallKernel

/-- Some neighbourhood of `1` in the complex matrices contains all powers of no matrix but `1`. -/
private lemma exists_nhds_no_powers (n : ℕ) : ∃ O : Set (Matrix (Fin n) (Fin n) ℂ),
    IsOpen O ∧ 1 ∈ O ∧ ∀ a, (∀ k : ℕ, a ^ k ∈ O) → a = 1 := by
  let instLocalAuto1 : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
  let instLocalAuto2 : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra
  refine ⟨Metric.ball 1 (1 / 2), Metric.isOpen_ball, Metric.mem_ball_self (by norm_num),
    fun a ha => ?_⟩
  have h1 : ∀ k : ℕ, ‖a ^ k - 1‖ < 1 / 2 := fun k => by
    rw [← dist_eq_norm]
    exact ha k
  have h2 : ∀ b : Matrix (Fin n) (Fin n) ℂ, ‖b - 1‖ < 1 / 2 → 3 / 2 * ‖b - 1‖ ≤ ‖b ^ 2 - 1‖ := by
    intro b hb
    have h3 : (2 : ℕ) • (b - 1) = (b ^ 2 - 1) - (b - 1) * (b - 1) := by
      noncomm_ring
    have h4 : ‖(2 : ℕ) • (b - 1)‖ = 2 * ‖b - 1‖ := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul]
      simp
    have h5 := (norm_sub_le (b ^ 2 - 1) ((b - 1) * (b - 1))).trans
      (add_le_add_right (norm_mul_le (b - 1) (b - 1)) _)
    rw [← h3, h4] at h5
    nlinarith [norm_nonneg (b - 1)]
  have h3 : ∀ k : ℕ, (3 / 2 : ℝ) ^ k * ‖a - 1‖ ≤ ‖a ^ 2 ^ k - 1‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h4 := h2 _ (h1 (2 ^ k))
      rw [← pow_mul, ← pow_succ] at h4
      rw [pow_succ', mul_assoc]
      linarith
  by_contra hne
  have h4 : 0 < ‖a - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ‖a - 1‖) (show (1 : ℝ) < 3 / 2 by norm_num)
  rw [div_lt_iff₀ h4] at hk
  linarith [h3 k, h1 (2 ^ k)]

/-- Let `D` be a sequentially complete chain in a group `P` and let `E ⊆ D 0` be a closed subgroup.
Then `E` has a subgroup `L` inside a prescribed member of the chain such that every subgroup of `E`
close to `L` is contained in `L`. -/
private lemma exists_small_kernel {P : Type*} [Group P] {κ : ℕ → ℕ} {D : ℕ → Set P}
    (hD : ∀ r, Chain κ r D)
    (hcomp : ∀ y : ℕ → P, (∀ n, (y n)⁻¹ * y (n + 1) ∈ D (n + 1)) → ∃ x, ∀ n, (y n)⁻¹ * x ∈ D n)
    (E : Subgroup P) (hE : (E : Set P) ⊆ D 0)
    (hcl : ∀ x, (∀ n, ∃ e ∈ E, e⁻¹ * x ∈ D n) → x ∈ E) (q : ℕ) :
    ∃ L : Subgroup P, L ≤ E ∧ (L : Set P) ⊆ D q ∧ ∃ p, ∀ J : Subgroup P, J ≤ E →
      (∀ x ∈ J, ∃ l ∈ L, l⁻¹ * x ∈ D p) → J ≤ L := by
  classical
  have one : ∀ n, (1 : P) ∈ D n := fun n => (hD n).one n le_rfl
  have inv : ∀ n, ∀ x ∈ D n, x⁻¹ ∈ D n := fun n => (hD n).inv n le_rfl
  have mul : ∀ n, ∀ x ∈ D (n + 1), ∀ y ∈ D (n + 1), x * y ∈ D n := fun n =>
    (hD (n + 1)).mul n (Nat.lt_succ_self n)
  have conj : ∀ n, ∀ a ∈ D 0, ∀ x ∈ D (n + 1), a * x * a⁻¹ ∈ D n := fun n =>
    (hD (n + 1)).conj n (Nat.lt_succ_self n)
  have mono : ∀ {m n : ℕ}, m ≤ n → D n ⊆ D m := fun {m n} h => (hD n).mono h le_rfl
  let B : GroupFilterBasis E :=
    { sets := {U | ∃ n, U = {e : E | (e : P) ∈ D n}}
      nonempty := ⟨_, 0, rfl⟩
      inter_sets := by
        rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
        exact ⟨_, ⟨max m n, rfl⟩, fun e he =>
          ⟨mono (le_max_left _ _) he, mono (le_max_right _ _) he⟩⟩
      one' := by
        rintro _ ⟨n, rfl⟩
        exact one n
      mul' := by
        rintro _ ⟨n, rfl⟩
        refine ⟨_, ⟨n + 1, rfl⟩, ?_⟩
        rintro _ ⟨x, hx, y, hy, rfl⟩
        exact mul n _ hx _ hy
      inv' := by
        rintro _ ⟨n, rfl⟩
        exact ⟨_, ⟨n, rfl⟩, fun x hx => inv n _ hx⟩
      conj' := by
        rintro x₀ _ ⟨n, rfl⟩
        exact ⟨_, ⟨n + 1, rfl⟩, fun x hx => conj n _ (hE x₀.2) _ hx⟩ }
  let instLocalAuto3 : TopologicalSpace E := B.topology
  have _ : IsTopologicalGroup E := B.isTopologicalGroup
  have hnhds : ∀ (x : E) (n : ℕ), {e : E | (x : P)⁻¹ * e ∈ D n} ∈ 𝓝 x := by
    intro x n
    have h1 : {e : E | (e : P) ∈ D n} ∈ 𝓝 (1 : E) :=
      B.nhds_one_hasBasis.mem_of_mem ⟨n, rfl⟩
    have h2 : Filter.Tendsto (fun e : E => x⁻¹ * e) (𝓝 x) (𝓝 (1 : E)) := by
      have : Continuous fun e : E => x⁻¹ * e := continuous_const.mul continuous_id
      simpa using this.tendsto x
    exact h2 h1
  have hnhds' : ∀ (x : E), ∀ s ∈ 𝓝 x, ∃ n, ∀ e : E, (x : P)⁻¹ * e ∈ D n → e ∈ s := by
    intro x s hs
    have h2 : Filter.Tendsto (fun e : E => x * e) (𝓝 1) (𝓝 x) := by
      have : Continuous fun e : E => x * e := continuous_const.mul continuous_id
      simpa using this.tendsto 1
    obtain ⟨U, ⟨n, rfl⟩, hU⟩ := B.nhds_one_hasBasis.mem_iff.1 (h2 hs)
    refine ⟨n, fun e he => ?_⟩
    have h3 : x⁻¹ * e ∈ {e : E | (e : P) ∈ D n} := he
    simpa using hU h3
  have _ : CompactSpace E := by
    refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝓕 _ => ?_⟩
    have h1 : ∀ n, ∃ y : E, ∀ᶠ e : E in (𝓕 : Filter E), (y : P)⁻¹ * (e : P) ∈ D (n + 2) := by
      intro n
      obtain ⟨F, -, hF⟩ := (hD (n + 3)).cov (n + 3) le_rfl
      obtain ⟨g, -, hg⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝓕) F.finite_toSet
        (P := fun g e => g⁻¹ * (e : P) ∈ D (n + 3))).1
        (Filter.Eventually.of_forall fun e => hF e (hE e.2))
      obtain ⟨y, hy⟩ := hg.exists
      refine ⟨y, hg.mono fun e he => ?_⟩
      have := mul (n + 2) _ (inv _ _ hy) _ he
      rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
    choose y hy using h1
    obtain ⟨x, hx⟩ := hcomp (fun n => (y n : P)) fun n => by
      obtain ⟨e, he, he'⟩ := ((hy n).and (hy (n + 1))).exists
      have := mul (n + 1) _ he _ (inv _ _ (mono (show n + 2 ≤ n + 1 + 2 by omega) he'))
      rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
    have hxE : x ∈ E := hcl x fun n => ⟨y n, (y n).2, hx n⟩
    refine ⟨⟨x, hxE⟩, Set.mem_univ _, fun s hs => ?_⟩
    obtain ⟨n, hn⟩ := hnhds' _ s hs
    refine (hy (n + 1)).mono fun e he => hn e ?_
    have := mul n _ (inv _ _ (hx (n + 1))) _ (mono (show n + 1 ≤ n + 1 + 2 by omega) he)
    rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
  have _ : CompactSpace (SeparationQuotient E) :=
    SeparationQuotient.surjective_mk.compactSpace SeparationQuotient.continuous_mk
  -- a representation separating each point far from `1`
  have hrep : ∀ e : E, ∃ (n : ℕ) (ρ : E →* Matrix (Fin n) (Fin n) ℂ), Continuous ρ ∧
      ((e : P) ∉ D (q + 1) → ρ e ≠ 1) := by
    intro e
    by_cases he : (e : P) ∈ D (q + 1)
    · exact ⟨0, 1, continuous_const, fun h => absurd he h⟩
    have hne : SeparationQuotient.mk e ≠ (1 : SeparationQuotient E) := by
      rw [← SeparationQuotient.mk_one, Ne, SeparationQuotient.mk_eq_mk]
      intro hins
      have h1 := hnhds 1 (q + 1)
      rw [← hins.nhds_eq] at h1
      have h2 := mem_of_mem_nhds h1
      exact he (by simpa using h2)
    obtain ⟨n, -, ρ, hρc, hρ1, hρm, -, hρ⟩ :=
      MathlibExt.Topology.Algebra.PeterWeylWanted.peter_weyl_point_separation hne
    refine ⟨n, ⟨⟨fun x => ρ (SeparationQuotient.mk x), ?_⟩, fun x y => ?_⟩, ?_, fun _ => ?_⟩
    · change ρ (SeparationQuotient.mk 1) = 1
      rw [SeparationQuotient.mk_one, hρ1]
    · change ρ (SeparationQuotient.mk (x * y)) = _
      rw [SeparationQuotient.mk_mul, hρm]
    · exact hρc.comp SeparationQuotient.continuous_mk
    · change ρ (SeparationQuotient.mk e) ≠ 1
      rwa [hρ1] at hρ
  choose d ρ hρc hρ using hrep
  choose O hOo hO1 hO using exists_nhds_no_powers
  have hcpt : IsCompact (closure {e : E | (e : P) ∉ D q}) := isClosed_closure.isCompact
  obtain ⟨t, -, ht⟩ := hcpt.elim_nhds_subcover (fun e => {x | ρ e x ≠ 1}) fun e he => by
    refine (isOpen_ne_fun (hρc e) continuous_const).mem_nhds (hρ e fun heq => ?_)
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 he _ (hnhds e (q + 1))
    refine hx' ?_
    simpa using mul q _ heq _ hx
  let L : Subgroup E := ⨅ e ∈ t, (ρ e).ker
  have hL : ∀ x : E, x ∈ L ↔ ∀ e ∈ t, ρ e x = 1 := fun x => by
    simp [L, Subgroup.mem_iInf, MonoidHom.mem_ker]
  have hV : (⋂ e ∈ t, ρ e ⁻¹' O (d e)) ∈ 𝓝 (1 : E) := by
    rw [Filter.biInter_finset_mem]
    exact fun e _ => (hρc e).continuousAt.preimage_mem_nhds
      ((hOo _).mem_nhds (by rw [map_one]; exact hO1 _))
  obtain ⟨p, hp⟩ := hnhds' 1 _ hV
  refine ⟨L.map E.subtype, ?_, ?_, p, fun J hJ hJL x hx => ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · rintro _ ⟨x, hx, rfl⟩
    by_contra hneg
    have h1 := ht (subset_closure (show x ∈ {e : E | (e : P) ∉ D q} from hneg))
    rw [Set.mem_iUnion₂] at h1
    obtain ⟨e, he, h2⟩ := h1
    exact h2 ((hL x).1 hx e he)
  · refine ⟨⟨x, hJ hx⟩, (hL _).2 fun e he => hO _ _ fun k => ?_, rfl⟩
    obtain ⟨_, ⟨l, hl, rfl⟩, h1⟩ := hJL (x ^ k) (J.pow_mem hx k)
    have h2 := hp (l⁻¹ * (⟨x, hJ hx⟩ : E) ^ k) (by simpa using h1)
    rw [Set.mem_iInter₂] at h2
    have h3 := h2 e he
    rw [Set.mem_preimage, map_mul, map_pow] at h3
    have h4 : ρ e l⁻¹ = 1 := (hL _).1 (L.inv_mem hl) e he
    rwa [h4, one_mul] at h3

end SmallKernel

section FullChain

variable {P : Type*} [Group P] {κ : ℕ → ℕ} {D : ℕ → Set P} (hD : ∀ r, Chain κ r D)

include hD

private lemma fc_one (n : ℕ) : (1 : P) ∈ D n := (hD n).one n le_rfl

private lemma fc_inv {n : ℕ} {x : P} (hx : x ∈ D n) : x⁻¹ ∈ D n := (hD n).inv n le_rfl x hx

private lemma fc_mono {m n : ℕ} (h : m ≤ n) : D n ⊆ D m := (hD n).mono h le_rfl

private lemma fc_mul {n : ℕ} {x y : P} (hx : x ∈ D (n + 1)) (hy : y ∈ D (n + 1)) : x * y ∈ D n :=
  (hD (n + 1)).mul n (Nat.lt_succ_self n) x hx y hy

private lemma fc_conj {n : ℕ} {a x : P} (ha : a ∈ D 0) (hx : x ∈ D (n + 1)) :
    a * x * a⁻¹ ∈ D n :=
  (hD (n + 1)).conj n (Nat.lt_succ_self n) a ha x hx

/-- If `x` and `y` are close to `z`, then they are close to each other. -/
private lemma fc_trans {n : ℕ} {x y z : P} (h1 : x⁻¹ * z ∈ D (n + 1)) (h2 : z⁻¹ * y ∈ D (n + 1)) :
    x⁻¹ * y ∈ D n := by
  have := fc_mul hD h1 h2
  rwa [mul_assoc, mul_inv_cancel_left] at this

/-- The closure of a symmetric set which is almost closed under multiplication is a closed
subgroup. -/
private lemma exists_closed_subgroup {Z : Set P} (h1 : (1 : P) ∈ Z) (hinv : ∀ x ∈ Z, x⁻¹ ∈ Z)
    (hZ : Z ⊆ D 2) (hmul : ∀ n, ∀ x ∈ Z, ∀ y ∈ Z, ∃ z ∈ Z, z⁻¹ * (x * y) ∈ D n) :
    ∃ E : Subgroup P, Z ⊆ E ∧ (E : Set P) ⊆ D 0 ∧ (∀ x ∈ E, ∀ n, ∃ z ∈ Z, z⁻¹ * x ∈ D n) ∧
      ∀ x, (∀ n, ∃ e ∈ E, e⁻¹ * x ∈ D n) → x ∈ E := by
  have hZ0 : Z ⊆ D 0 := hZ.trans (fc_mono hD (by omega))
  let E : Subgroup P :=
    { carrier := {x | ∀ n, ∃ z ∈ Z, z⁻¹ * x ∈ D n}
      one_mem' := fun n => ⟨1, h1, by simpa using fc_one hD n⟩
      mul_mem' := fun {x y} hx hy n => by
        obtain ⟨z, hz, hz'⟩ := hx (n + 3)
        obtain ⟨w, hw, hw'⟩ := hy (n + 2)
        obtain ⟨v, hv, hv'⟩ := hmul (n + 1) z hz w hw
        refine ⟨v, hv, fc_trans hD hv' ?_⟩
        have h3 := fc_mul hD (fc_conj hD (fc_inv hD (hZ0 hw)) hz') hw'
        convert h3 using 1
        group
      inv_mem' := fun {x} hx n => by
        obtain ⟨z, hz, hz'⟩ := hx (n + 1)
        refine ⟨z⁻¹, hinv z hz, ?_⟩
        have h3 := fc_conj hD (hZ0 hz) (fc_inv hD hz')
        convert h3 using 1
        group }
  have hE : ∀ x, x ∈ E ↔ ∀ n, ∃ z ∈ Z, z⁻¹ * x ∈ D n := fun x => Iff.rfl
  have hZE : Z ⊆ E := fun z hz n => ⟨z, hz, by simpa using fc_one hD n⟩
  refine ⟨E, hZE, fun x hx => ?_, fun x hx => hx, fun x hx => (hE x).2 fun n => ?_⟩
  · obtain ⟨z, hz, hz'⟩ := (hE x).1 hx 1
    simpa using fc_mul hD (fc_mono hD (by omega) (hZ hz)) hz'
  · obtain ⟨e, he, he'⟩ := hx (n + 1)
    obtain ⟨z, hz, hz'⟩ := (hE e).1 he (n + 1)
    exact ⟨z, hz, fc_trans hD hz' he'⟩

omit hD in
/-- The points close to a subgroup `L`. -/
private def Near (D : ℕ → Set P) (L : Subgroup P) (s : ℕ) : Set P := {x | ∃ l ∈ L, l⁻¹ * x ∈ D s}

private lemma near_mono (L : Subgroup P) {s t : ℕ} (h : s ≤ t) : Near D L t ⊆ Near D L s :=
  fun _ ⟨l, hl, hx⟩ => ⟨l, hl, fc_mono hD h hx⟩

private lemma mem_near_of_mem {L : Subgroup P} {l : P} (hl : l ∈ L) (s : ℕ) : l ∈ Near D L s :=
  ⟨l, hl, by simpa using fc_one hD s⟩

private lemma near_subset {L : Subgroup P} {n s : ℕ} (hL : (L : Set P) ⊆ D (n + 1))
    (hs : n + 1 ≤ s) : Near D L s ⊆ D n := by
  rintro x ⟨l, hl, hx⟩
  simpa using fc_mul hD (hL hl) (fc_mono hD hs hx)

private lemma near_inv {L : Subgroup P} (hL : (L : Set P) ⊆ D 0) {s : ℕ} {x : P}
    (hx : x ∈ Near D L (s + 1)) : x⁻¹ ∈ Near D L s := by
  obtain ⟨l, hl, hx⟩ := hx
  refine ⟨l⁻¹, L.inv_mem hl, ?_⟩
  have h3 := fc_conj hD (hL hl) (fc_inv hD hx)
  convert h3 using 1
  group

private lemma near_mul {L : Subgroup P} (hL : (L : Set P) ⊆ D 0) {s : ℕ} {x y : P}
    (hx : x ∈ Near D L (s + 2)) (hy : y ∈ Near D L (s + 2)) : x * y ∈ Near D L s := by
  obtain ⟨l, hl, hx⟩ := hx
  obtain ⟨k, hk, hy⟩ := hy
  refine ⟨l * k, L.mul_mem hl hk, ?_⟩
  have h3 := fc_mul hD (fc_conj hD (hL (L.inv_mem hk)) hx) (fc_mono hD (Nat.le_succ _) hy)
  convert h3 using 1
  group

private lemma near_conj {L : Subgroup P} (hL : (L : Set P) ⊆ D 0) {t s : ℕ}
    (hn : ∀ d ∈ D t, ∀ l ∈ L, d * l * d⁻¹ ∈ L) {a x : P} (ha : a ∈ Near D L t)
    (hx : x ∈ Near D L (s + 2)) : a * x * a⁻¹ ∈ Near D L s := by
  obtain ⟨l, hl, ha⟩ := ha
  obtain ⟨k, hk, hx⟩ := hx
  refine ⟨l * ((l⁻¹ * a) * k * (l⁻¹ * a)⁻¹) * l⁻¹,
    L.mul_mem (L.mul_mem hl (hn _ ha k hk)) (L.inv_mem hl), ?_⟩
  have h3 := fc_conj hD (hL hl) (fc_conj hD (fc_mono hD (Nat.zero_le _) ha) hx)
  convert h3 using 1
  group

end FullChain

section Ultra

open Filter

variable {G : ℕ → Type u} [∀ i, Group (G i)]

/-- The ultraproduct of a sequence of sets, as a set of sequences. -/
private def ustar (S : ∀ i, Set (G i)) : Set (∀ i, G i) := {g | ∀ᶠ i in hyperfilter ℕ, g i ∈ S i}

private lemma exists_seq_of_eventually {X : ℕ → Type*} [∀ i, Nonempty (X i)]
    {p : ∀ i, X i → Prop} (h : ∀ᶠ i in hyperfilter ℕ, ∃ x, p i x) :
    ∃ g : ∀ i, X i, ∀ᶠ i in hyperfilter ℕ, p i (g i) := by
  classical
  refine ⟨fun i => if h : ∃ x, p i x then h.choose else Classical.arbitrary _,
    h.mono fun i hi => ?_⟩
  simp only [dite_eq_left hi]
  exact hi.choose_spec

/-- A property which holds for all sequences holds for all points of almost all factors. -/
private lemma eventually_forall_of_seq {X : ℕ → Type*} [∀ i, Nonempty (X i)]
    {p : ∀ i, X i → Prop} (h : ∀ g : ∀ i, X i, ∀ᶠ i in hyperfilter ℕ, p i (g i)) :
    ∀ᶠ i in hyperfilter ℕ, ∀ x, p i x := by
  by_contra hneg
  rw [← Ultrafilter.eventually_not] at hneg
  obtain ⟨g, hg⟩ := exists_seq_of_eventually (p := fun i x => ¬ p i x)
    (hneg.mono fun i hi => not_forall.1 hi)
  obtain ⟨i, hi, hi'⟩ := ((h g).and hg).exists
  exact hi' hi

private lemma eventually_subset {S T : ∀ i, Set (G i)} (h : ustar S ⊆ ustar T) :
    ∀ᶠ i in hyperfilter ℕ, S i ⊆ T i :=
  eventually_forall_of_seq (p := fun i x => x ∈ S i → x ∈ T i) fun _ =>
    Ultrafilter.eventually_imp.2 fun hg => h hg

private lemma eventually_ge (n : ℕ) : ∀ᶠ i in hyperfilter ℕ, n ≤ i :=
  Nat.hyperfilter_le_atTop (eventually_ge_atTop n)

private lemma eventually_forall_le {p : ℕ → ℕ → Prop} (n : ℕ)
    (h : ∀ j ≤ n, ∀ᶠ i in hyperfilter ℕ, p j i) : ∀ᶠ i in hyperfilter ℕ, ∀ j ≤ n, p j i :=
  (eventually_all_finite (Set.finite_Iic n)).2 h

/-- Countable saturation. -/
private lemma exists_seq_forall {X : ℕ → Type*} [∀ i, Nonempty (X i)] {p : ℕ → ∀ i, X i → Prop}
    (h : ∀ n, ∀ᶠ i in hyperfilter ℕ, ∃ x, ∀ j ≤ n, p j i x) :
    ∃ g : ∀ i, X i, ∀ n, ∀ᶠ i in hyperfilter ℕ, p n i (g i) := by
  classical
  let N : ℕ → ℕ := fun i => Nat.findGreatest (fun n => ∃ x, ∀ j ≤ n, p j i x) i
  refine ⟨fun i => if h : ∃ x, ∀ j ≤ N i, p j i x then h.choose else Classical.arbitrary _,
    fun n => ((h n).and (eventually_ge n)).mono fun i hi => ?_⟩
  have h1 : ∃ x, ∀ j ≤ N i, p j i x :=
    Nat.findGreatest_spec (P := fun n => ∃ x, ∀ j ≤ n, p j i x) hi.2 hi.1
  simp only [dite_eq_left h1]
  exact h1.choose_spec n (Nat.le_findGreatest hi.2 hi.1)

variable {κ : ℕ → ℕ} {D : ∀ i, ℕ → Set (G i)} (hD : ∀ i r, Chain κ r (D i))

include hD

private lemma chain_ustar (r : ℕ) : Chain κ r fun n => ustar fun i => D i n where
  one n _ := Eventually.of_forall fun i => fc_one (hD i) n
  inv n _ x hx := hx.mono fun i hi => fc_inv (hD i) hi
  mul n _ x hx y hy := (hx.and hy).mono fun i hi => fc_mul (hD i) hi.1 hi.2
  conj n _ a ha x hx := (ha.and hx).mono fun i hi => fc_conj (hD i) hi.1 hi.2
  cov n _ := by
    classical
    have h1 : ∀ i, ∃ e : Fin (κ n) → G i, ∀ x ∈ D i 0, ∃ k, (e k)⁻¹ * x ∈ D i n := by
      intro i
      obtain ⟨F, hF, hcov⟩ := (hD i n).cov n le_rfl
      refine ⟨fun k => if h : (k : ℕ) < F.card then (F.equivFin.symm ⟨k, h⟩ : G i) else 1,
        fun x hx => ?_⟩
      obtain ⟨f, hf, hfx⟩ := hcov x hx
      refine ⟨⟨F.equivFin ⟨f, hf⟩, (F.equivFin ⟨f, hf⟩).2.trans_le hF⟩, ?_⟩
      simpa using hfx
    choose e he using h1
    refine ⟨Finset.univ.image fun k i => e i k, Finset.card_image_le.trans (by simp),
      fun x hx => ?_⟩
    obtain ⟨k, hk⟩ := Ultrafilter.eventually_exists_iff.1 (hx.mono fun i hi => he i _ hi)
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ k), hk⟩

private lemma complete_ustar (y : ℕ → ∀ i, G i)
    (hy : ∀ n, (y n)⁻¹ * y (n + 1) ∈ ustar fun i => D i (n + 1)) :
    ∃ x, ∀ n, (y n)⁻¹ * x ∈ ustar fun i => D i n := by
  have hP := chain_ustar hD
  have h1 : ∀ k j, (y j)⁻¹ * y (j + k) ∈ ustar fun i => D i j := by
    intro k
    induction k with
    | zero =>
      intro j
      rw [add_zero, inv_mul_cancel]
      exact fc_one hP j
    | succ k ih =>
      intro j
      have h2 := ih (j + 1)
      rw [show j + 1 + k = j + (k + 1) by omega] at h2
      exact fc_trans hP (hy j) h2
  refine exists_seq_forall (p := fun n i x => (y n i)⁻¹ * x ∈ D i n) fun n => ?_
  refine (eventually_forall_le n fun j hj => ?_).mono fun i hi => ⟨y n i, hi⟩
  have h2 := h1 (n - j) j
  rwa [Nat.add_sub_cancel' hj] at h2

/-- A neighbourhood of a subgroup `L` of the product is approximated by an ultraproduct of sets. -/
private lemma exists_internal {L : Subgroup (∀ i, G i)}
    (hL : (L : Set (∀ i, G i)) ⊆ ustar fun i => D i 0) (s : ℕ) :
    ∃ W : ∀ i, Set (G i), (∀ i, ∀ x ∈ W i, x⁻¹ ∈ W i) ∧
      Near (fun n => ustar fun i => D i n) L (s + 2) ⊆ ustar W ∧
      ustar W ⊆ Near (fun n => ustar fun i => D i n) L s := by
  classical
  have hP := chain_ustar hD
  obtain ⟨F, -, hF⟩ := (hP (s + 2)).cov (s + 2) le_rfl
  let c : (∀ i, G i) → ∀ i, G i := fun f =>
    if h : ∃ l ∈ L, f⁻¹ * l ∈ ustar fun i => D i (s + 2) then h.choose else 1
  have hcL : ∀ f, c f ∈ L := fun f => by
    by_cases h : ∃ l ∈ L, f⁻¹ * l ∈ ustar fun i => D i (s + 2)
    · simp only [c, dite_eq_left h]
      exact h.choose_spec.1
    · simp only [c, dite_eq_right h]
      exact L.one_mem
  have hc : ∀ l ∈ L, ∃ x ∈ F.image c, x⁻¹ * l ∈ ustar fun i => D i (s + 1) := fun l hl => by
    obtain ⟨f, hf, hfl⟩ := hF l (hL hl)
    have h : ∃ l ∈ L, f⁻¹ * l ∈ ustar fun i => D i (s + 2) := ⟨l, hl, hfl⟩
    refine ⟨c f, Finset.mem_image_of_mem _ hf, ?_⟩
    have h1 : f⁻¹ * c f ∈ ustar fun i => D i (s + 2) := by
      simp only [c, dite_eq_left h]
      exact h.choose_spec.2
    have h2 := fc_inv hP h1
    rw [mul_inv_rev, inv_inv] at h2
    exact fc_trans hP h2 hfl
  let V : ∀ i, Set (G i) := fun i => {y | ∃ x ∈ F.image c, (x i)⁻¹ * y ∈ D i s}
  have hV : Near (fun n => ustar fun i => D i n) L (s + 1) ⊆ ustar V := by
    rintro x ⟨l, hl, hx⟩
    obtain ⟨z, hz, hz'⟩ := hc l hl
    exact (fc_trans hP hz' hx).mono fun i hi => ⟨z, hz, hi⟩
  refine ⟨fun i => {x | x ∈ V i ∧ x⁻¹ ∈ V i}, fun i x hx => ⟨hx.2, by simpa using hx.1⟩,
    fun x hx => ?_, fun x hx => ?_⟩
  · exact (hV (near_mono hP L (Nat.le_succ _) hx)).and (hV (near_inv hP hL hx))
  · obtain ⟨z, hz, hz'⟩ := (Ultrafilter.eventually_exists_mem_iff (F.image c).finite_toSet).1
      (hx.mono fun i hi => hi.1)
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    exact ⟨_, hcL f, hz'⟩

/-- A subgroup of the product which contains every element whose powers stay close to it, and which
is normalised by its neighbourhood, gives trapped chains in almost all factors. -/
private lemma trapped_chain_of_subgroup {L : Subgroup (∀ i, G i)} {t : ℕ} (ht : 1 ≤ t)
    (hL : (L : Set (∀ i, G i)) ⊆ ustar fun i => D i 1)
    (hn : ∀ d ∈ ustar fun i => D i t, ∀ l ∈ L, d * l * d⁻¹ ∈ L)
    (htrap : ∀ g, (∀ k : ℕ, g ^ k ∈ Near (fun n => ustar fun i => D i n) L t) → g ∈ L) :
    ∃ κ' τ : ℕ → ℕ, ∀ r, ∀ᶠ i in hyperfilter ℕ, ∃ B : ℕ → Set (G i), Chain κ' r B ∧ Trap τ r B ∧
      B 0 ⊆ D i 0 ∧ ∃ F : Finset (G i), F.card ≤ κ' r ∧ ∀ x ∈ D i 0, ∃ f ∈ F, f⁻¹ * x ∈ B r := by
  have hP := chain_ustar hD
  have hL0 : (L : Set (∀ i, G i)) ⊆ ustar fun i => D i 0 := hL.trans (fc_mono hP (Nat.zero_le 1))
  choose W hWinv hW1 hW2 using fun n => exists_internal hD hL0 (t + 4 * n)
  have hone : ∀ n, ∀ᶠ i in hyperfilter ℕ, (1 : G i) ∈ W n i := fun n =>
    hW1 n (mem_near_of_mem hP L.one_mem _)
  have hmul : ∀ n, ∀ᶠ i in hyperfilter ℕ, ∀ x : G i × G i, x.1 ∈ W (n + 1) i ∧ x.2 ∈ W (n + 1) i →
      x.1 * x.2 ∈ W n i := fun n => eventually_forall_of_seq fun g =>
    Ultrafilter.eventually_imp.2 fun hg => by
      have h1 := hW2 (n + 1)
        (show (fun i => (g i).1) ∈ ustar (W (n + 1)) from hg.mono fun i h => h.1)
      have h2 := hW2 (n + 1)
        (show (fun i => (g i).2) ∈ ustar (W (n + 1)) from hg.mono fun i h => h.2)
      exact hW1 n (near_mul hP hL0 (near_mono hP L (by omega) h1) (near_mono hP L (by omega) h2))
  have hconj : ∀ n, ∀ᶠ i in hyperfilter ℕ, ∀ x : G i × G i, x.1 ∈ W 0 i ∧ x.2 ∈ W (n + 1) i →
      x.1 * x.2 * x.1⁻¹ ∈ W n i := fun n => eventually_forall_of_seq fun g =>
    Ultrafilter.eventually_imp.2 fun hg => by
      have h1 := hW2 0 (show (fun i => (g i).1) ∈ ustar (W 0) from hg.mono fun i h => h.1)
      have h2 := hW2 (n + 1)
        (show (fun i => (g i).2) ∈ ustar (W (n + 1)) from hg.mono fun i h => h.2)
      exact hW1 n (near_conj hP hL0 hn h1 (near_mono hP L (by omega) h2))
  have hsub : ∀ n, ∀ᶠ i in hyperfilter ℕ, D i (t + 4 * n + 2) ⊆ W n i := fun n =>
    eventually_subset fun x hx => hW1 n ⟨1, L.one_mem, by simpa using hx⟩
  have hW0 : ∀ᶠ i in hyperfilter ℕ, W 0 i ⊆ D i 0 :=
    eventually_subset ((hW2 0).trans (near_subset hP hL (by omega)))
  have hτ : ∀ n, ∃ τ : ℕ, ∀ᶠ i in hyperfilter ℕ, ∀ g : G i, (∀ k ≤ τ, g ^ k ∈ W 0 i) →
      g ∈ W n i := by
    intro n
    by_contra! hcon
    have h1 : ∀ m, ∀ᶠ i in hyperfilter ℕ, ∃ g : G i, ∀ j ≤ m, g ^ j ∈ W 0 i ∧ g ∉ W n i := by
      intro m
      refine (hcon m).mono fun i hi => ?_
      obtain ⟨g, hg, hg'⟩ := hi
      exact ⟨g, fun j hj => ⟨hg j hj, hg'⟩⟩
    obtain ⟨g, hg⟩ := exists_seq_forall h1
    have h2 : g ∈ L := htrap g fun k => hW2 0 ((hg k).mono fun i hi => hi.1)
    obtain ⟨i, hi, hi'⟩ := ((hg 0).and (hW1 n (mem_near_of_mem hP h2 _))).exists
    exact hi.2 hi'
  choose τ hτ using hτ
  refine ⟨fun n => κ (t + 4 * n + 2), τ, fun r => ?_⟩
  filter_upwards [eventually_forall_le r fun n _ => hone n,
    eventually_forall_le r fun n _ => hmul n, eventually_forall_le r fun n _ => hconj n,
    eventually_forall_le r fun n _ => hsub n, hW0, eventually_forall_le r fun n _ => hτ n]
    with i h1 h2 h3 h4 h5 h6
  have hcov : ∀ n ≤ r, ∃ F : Finset (G i), F.card ≤ κ (t + 4 * n + 2) ∧
      ∀ x ∈ D i 0, ∃ f ∈ F, f⁻¹ * x ∈ W n i := fun n hn => by
    obtain ⟨F, hF, h⟩ := (hD i _).cov (t + 4 * n + 2) le_rfl
    refine ⟨F, hF, fun x hx => ?_⟩
    obtain ⟨f, hf, hfx⟩ := h x hx
    exact ⟨f, hf, h4 n hn hfx⟩
  refine ⟨fun n => W n i, ⟨h1, fun n _ => hWinv n i,
    fun n hn x hx y hy => h2 n hn.le (x, y) ⟨hx, hy⟩,
    fun n hn a ha x hx => h3 n hn.le (a, x) ⟨ha, hx⟩, fun n hn => ?_⟩, h6, h5,
    hcov r le_rfl⟩
  obtain ⟨F, hF, h⟩ := hcov n hn
  exact ⟨F, hF, fun x hx => h x (h5 hx)⟩

end Ultra

section Escape

/-- If products of total weight less than `s` leave `W`, then this persists after a small
perturbation of the weights. -/
private lemma exists_perturb {G : Type*} [Group G] (ν : G → ℝ) (s : ℝ) (W : Set G) :
    ∃ η : ℝ, 0 < η ∧ (¬ Ball ν s ⊆ W → ¬ Ball (fun g => ν g + η) s ⊆ W) := by
  by_cases h : Ball ν s ⊆ W
  · exact ⟨1, one_pos, fun hn => absurd h hn⟩
  obtain ⟨x, ⟨l, rfl, hl⟩, hx⟩ := Set.not_subset.1 h
  have h1 := sub_pos.2 hl
  refine ⟨(s - (l.map ν).sum) / (l.length + 1), by positivity, fun _ hn => hx (hn ⟨l, rfl, ?_⟩)⟩
  have h2 : ∀ (η : ℝ) (l : List G), (l.map fun g => ν g + η).sum =
      (l.map ν).sum + l.length * η := by
    intro η l
    induction l with
    | nil => simp
    | cons g l ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
      push_cast
      ring
  rw [h2]
  have h3 : l.length * ((s - (l.map ν).sum) / (l.length + 1)) < s - (l.map ν).sum := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- The scale at which products of small total weight leave `W`. -/
private lemma exists_exit {G : Type*} [Group G] {ν : G → ℝ} {η s : ℝ} {W : Set G} (hη : 0 < η)
    (hν : ∀ g, η ≤ ν g) (hW : (1 : G) ∈ W) (h : ¬ Ball ν s ⊆ W) :
    ∃ δ, 0 < δ ∧ δ ≤ s ∧ Ball ν δ ⊆ W ∧ ¬ Ball ν (2 * δ) ⊆ W := by
  classical
  have hex : ∃ k : ℕ, ¬ Ball ν (η * 2 ^ k) ⊆ W := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (s / η) (one_lt_two (α := ℝ))
    rw [div_lt_iff₀ hη] at hk
    exact ⟨k, fun hsub => h ((ball_mono ν (by linarith)).trans hsub)⟩
  have h0 : Ball ν (η * 2 ^ 0) ⊆ W := by
    rintro x ⟨l, rfl, hl⟩
    cases l with
    | nil => simpa using hW
    | cons g l =>
      have h2 := sum_nonneg_of_weight (fun g => hη.le.trans (hν g)) l
      have h3 := hν g
      simp only [List.map_cons, List.sum_cons, pow_zero, mul_one] at hl
      linarith
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h1 => (h1 ▸ Nat.find_spec hex) h0
  have hsub : Ball ν (η * 2 ^ k) ⊆ W := not_not.1 (Nat.find_min hex (by omega))
  refine ⟨η * 2 ^ k, by positivity, ?_, hsub, ?_⟩
  · by_contra hlt
    exact h ((ball_mono ν (not_le.1 hlt).le).trans hsub)
  · have h1 := Nat.find_spec hex
    rw [hk, pow_succ] at h1
    rwa [show 2 * (η * 2 ^ k) = η * (2 ^ k * 2) by ring]

open Filter

variable {G : ℕ → Type u} [∀ i, Group (G i)] {κ : ℕ → ℕ} {D : ∀ i, ℕ → Set (G i)}
  (hD : ∀ i r, Chain κ r (D i))

include hD

/-- The case where, for some `m`, products of small total escape norm from `D m` stay in `D 2`. -/
private lemma trapped_chain_of_ball_subset {m : ℕ}
    (hm : ∀ᶠ i in hyperfilter ℕ, Ball (nrm (D i m)) (1 / (m + 1)) ⊆ D i 2) :
    ∃ κ' τ : ℕ → ℕ, ∀ r, ∀ᶠ i in hyperfilter ℕ, ∃ B : ℕ → Set (G i), Chain κ' r B ∧ Trap τ r B ∧
      B 0 ⊆ D i 0 ∧ ∃ F : Finset (G i), F.card ≤ κ' r ∧ ∀ x ∈ D i 0, ∃ f ∈ F, f⁻¹ * x ∈ B r := by
  have hP := chain_ustar hD
  set M : Set (∀ i, G i) := {g | ∀ k : ℕ, g ^ k ∈ ustar fun i => D i m} with hM
  set Z : Subgroup (∀ i, G i) := Subgroup.closure M with hZ
  have hball : ∀ x ∈ Z, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in hyperfilter ℕ, x i ∈ Ball (nrm (D i m)) ε := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine (eventually_forall_le (N + 1) fun k _ => hx k).mono fun i hi =>
        mem_ball_of_lt (lt_of_le_of_lt (nrm_le (by positivity) fun j hj => hi j ?_) hN)
      rw [mul_one_div, div_lt_one (by positivity)] at hj
      exact_mod_cast hj.le
    | one => exact fun ε hε => Eventually.of_forall fun i => one_mem_ball _ hε
    | mul x y _ _ hx hy =>
      intro ε hε
      refine ((hx (ε / 2) (half_pos hε)).and (hy (ε / 2) (half_pos hε))).mono fun i hi => ?_
      have := mul_mem_ball hi.1 hi.2
      rwa [add_halves] at this
    | inv x _ hx =>
      exact fun ε hε => (hx ε hε).mono fun i hi =>
        inv_mem_ball (nrm_inv fun y hy => fc_inv (hD i) hy) hi
  have hZ2 : (Z : Set (∀ i, G i)) ⊆ ustar fun i => D i 2 := fun x hx =>
    ((hball x hx _ (by positivity)).and hm).mono fun i hi => hi.2 hi.1
  obtain ⟨E, hZE, hE0, -, hEcl⟩ := exists_closed_subgroup hP Z.one_mem (fun x => Z.inv_mem) hZ2
    fun n x hx y hy => ⟨x * y, Z.mul_mem hx hy, by simpa using fc_one hP n⟩
  obtain ⟨L, hLE, hLm, p, hp⟩ := exists_small_kernel hP (complete_ustar hD) E hE0 hEcl (m + 2)
  have hL0 : (L : Set (∀ i, G i)) ⊆ ustar fun i => D i 0 := hLm.trans (fc_mono hP (by omega))
  set q := max p (m + 2) with hq
  have hpq : p ≤ q := le_max_left _ _
  have hmq : m + 2 ≤ q := le_max_right _ _
  have htrap : ∀ g, (∀ k : ℕ, g ^ k ∈ Near (fun n => ustar fun i => D i n) L (q + 1)) → g ∈ L := by
    intro g hg
    have hgM : g ∈ M := fun k =>
      near_subset (n := m) hP (hLm.trans (fc_mono hP (by omega))) (by omega) (hg k)
    have hJ : ∀ x ∈ Subgroup.zpowers g, ∃ l ∈ L, l⁻¹ * x ∈ ustar fun i => D i p := by
      rintro _ ⟨k, rfl⟩
      change _ ∈ Near (fun n => ustar fun i => D i n) L p
      refine near_mono hP L hpq ?_
      obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
      · simpa using near_mono hP L (Nat.le_succ q) (hg n)
      · simpa using near_inv hP hL0 (hg n)
    exact hp _ (Subgroup.zpowers_le.2 (hZE (Subgroup.subset_closure hgM))) hJ
      (Subgroup.mem_zpowers g)
  refine trapped_chain_of_subgroup hD (L := L) (t := q + 3) (by omega)
    (hLm.trans (fc_mono hP (by omega))) (fun d hd l hl => htrap _ fun k => ?_)
    fun g hg => htrap g fun k => near_mono hP L (by omega) (hg k)
  rw [conj_pow]
  refine ⟨l ^ k, L.pow_mem hl k, ?_⟩
  have h1 := fc_conj hP (hL0 (L.inv_mem (L.pow_mem hl k))) hd
  have h2 := fc_mul hP h1 (fc_mono hP (Nat.le_succ _) (fc_inv hP hd))
  convert h2 using 1
  group

/-- The opposite case cannot occur: for some `m`, products of small total escape norm from `D m`
stay in `D 2`. -/
private lemma exists_ball_subset (hfin : ∀ i, (D i 0).Finite) :
    ∃ m : ℕ, ∀ᶠ i in hyperfilter ℕ, Ball (nrm (D i m)) (1 / (m + 1)) ⊆ D i 2 := by
  classical
  by_contra! hcon
  have hcon' : ∀ m : ℕ, ∀ᶠ i in hyperfilter ℕ, ¬ Ball (nrm (D i m)) (1 / (m + 1)) ⊆ D i 2 :=
    fun m => Ultrafilter.eventually_not.2 fun h => by
      obtain ⟨i, hi, hi'⟩ := ((hcon m).and h).exists
      exact hi hi'
  have hP := chain_ustar hD
  -- a diagonal choice of `m`
  let μ : ℕ → ℕ := fun i =>
    Nat.findGreatest (fun m => ¬ Ball (nrm (D i m)) (1 / (m + 1)) ⊆ D i 2) i
  have hμ : ∀ m : ℕ, ∀ᶠ i in hyperfilter ℕ, m ≤ μ i := fun m =>
    ((hcon' m).and (eventually_ge m)).mono fun i hi => Nat.le_findGreatest hi.2 hi.1
  have hμ' : ∀ᶠ i in hyperfilter ℕ, ¬ Ball (nrm (D i (μ i))) (1 / ((μ i : ℕ) + 1)) ⊆ D i 2 :=
    ((hcon' 0).and (eventually_ge 0)).mono fun i hi => Nat.findGreatest_spec
      (P := fun m => ¬ Ball (nrm (D i m)) (1 / (m + 1)) ⊆ D i 2) hi.2 hi.1
  choose η hη hη' using fun i =>
    exists_perturb (nrm (D i (μ i))) (1 / ((μ i : ℕ) + 1)) (D i 2)
  let ν : ∀ i, G i → ℝ := fun i g => nrm (D i (μ i)) g + η i
  have hνη : ∀ i g, η i ≤ ν i g := fun i g => le_add_of_nonneg_left (nrm_nonneg _ _)
  have hν0 : ∀ i g, 0 < ν i g := fun i g => (hη i).trans_le (hνη i g)
  have hνinv : ∀ i g, ν i g⁻¹ = ν i g := fun i g => by
    simp only [ν, nrm_inv fun y hy => fc_inv (hD i) hy]
  have hbad : ∀ᶠ i in hyperfilter ℕ, ¬ Ball (ν i) (1 / ((μ i : ℕ) + 1)) ⊆ D i 2 :=
    hμ'.mono fun i hi => hη' i hi
  -- the exit scale from a set inside `D 2`
  have hexit : ∀ W : ∀ i, Set (G i), (∀ᶠ i in hyperfilter ℕ, 1 ∈ W i) →
      (∀ᶠ i in hyperfilter ℕ, W i ⊆ D i 2) → ∃ δ : ℕ → ℝ, ∀ᶠ i in hyperfilter ℕ, 0 < δ i ∧
        δ i ≤ 1 / ((μ i : ℕ) + 1) ∧ Ball (ν i) (δ i) ⊆ W i ∧ ¬ Ball (ν i) (2 * δ i) ⊆ W i := by
    intro W hW1 hW2
    refine exists_seq_of_eventually (X := fun _ => ℝ) (p := fun i d => 0 < d ∧
      d ≤ 1 / ((μ i : ℕ) + 1) ∧ Ball (ν i) d ⊆ W i ∧ ¬ Ball (ν i) (2 * d) ⊆ W i) ?_
    filter_upwards [hW1, hW2, hbad] with i h1 h2 h3
    exact exists_exit (hη i) (hνη i) h1 fun h => h3 (h.trans h2)
  -- at such a scale the balls are almost closed under multiplication
  have halmost : ∀ δ : ℕ → ℝ, (∀ᶠ i in hyperfilter ℕ, 0 < δ i ∧ δ i ≤ 1 / ((μ i : ℕ) + 1) ∧
      Ball (ν i) (δ i) ⊆ D i 2) → ∀ n, ∀ x ∈ ustar fun i => Ball (ν i) (2 * δ i),
        ∃ z ∈ ustar fun i => Ball (ν i) (δ i), z⁻¹ * x ∈ ustar fun i => D i n := by
    intro δ hδ n x hx
    obtain ⟨m, l, hm, hgl⟩ := gleason κ n (one_le_two (α := ℝ))
    have key : ∀ᶠ i in hyperfilter ℕ, ∃ z, z ∈ Ball (ν i) (δ i) ∧ z⁻¹ * x i ∈ D i n := by
      filter_upwards [hδ, hx, hμ m, hμ l] with i h1 h2 h3 h4
      obtain ⟨h0, h5, h6⟩ := h1
      have hscale : ∀ s, Ball (fun g => ν i g / δ i) s = Ball (ν i) (s * δ i) := ball_scale _ h0
      have hG := hgl (hD i m) (hfin i) (fun g => ν i g / δ i) (fun g => div_pos (hν0 i g) h0)
        (fun g => by rw [hνinv]) (by rwa [hscale, one_mul]) (fun g j hj => by
          refine fc_mono (hD i) h3 (pow_mem_of_nrm (fc_one (hD i) _) ?_)
          rw [← mul_div_assoc, div_le_iff₀ h0] at hj
          have h7 : (j : ℝ) * nrm (D i (μ i)) g ≤ j * ν i g :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hη i).le) (Nat.cast_nonneg _)
          have h8 : (l : ℝ) * δ i ≤ μ i * (1 / ((μ i : ℕ) + 1)) :=
            mul_le_mul (by exact_mod_cast h4) h5 h0.le (Nat.cast_nonneg _)
          refine (h7.trans (hj.trans h8)).trans_lt ?_
          rw [mul_one_div, div_lt_one (by positivity)]
          exact lt_add_one _)
      simp only [hscale, one_mul] at hG
      exact hG _ h2
    obtain ⟨z, hz⟩ := exists_seq_of_eventually key
    exact ⟨z, hz.mono fun i hi => hi.1, hz.mono fun i hi => hi.2⟩
  -- the closure of such a family of balls is a closed subgroup
  have hgroup : ∀ δ : ℕ → ℝ, (∀ᶠ i in hyperfilter ℕ, 0 < δ i ∧ δ i ≤ 1 / ((μ i : ℕ) + 1) ∧
      Ball (ν i) (δ i) ⊆ D i 2) → ∃ E : Subgroup (∀ i, G i),
        (ustar fun i => Ball (ν i) (δ i)) ⊆ E ∧ (E : Set (∀ i, G i)) ⊆ (ustar fun i => D i 0) ∧
        (∀ x ∈ E, ∀ n, ∃ z ∈ ustar fun i => Ball (ν i) (δ i), z⁻¹ * x ∈ ustar fun i => D i n) ∧
        ∀ x, (∀ n, ∃ e ∈ E, e⁻¹ * x ∈ ustar fun i => D i n) → x ∈ E := by
    intro δ hδ
    refine exists_closed_subgroup hP (hδ.mono fun i hi => one_mem_ball _ hi.1)
      (fun x hx => hx.mono fun i hi => inv_mem_ball (hνinv i) hi)
      (fun x hx => (hδ.and hx).mono fun i hi => hi.1.2.2 hi.2) fun n x hx y hy =>
        halmost δ hδ n _ ((Eventually.and hx hy).mono fun i hi => ?_)
    have := mul_mem_ball hi.1 hi.2
    rwa [← two_mul] at this
  obtain ⟨δ, hδ⟩ := hexit (fun i => D i 2) (Eventually.of_forall fun i => fc_one (hD i) 2)
    (Eventually.of_forall fun i => subset_rfl)
  have hδ' : ∀ᶠ i in hyperfilter ℕ, 0 < δ i ∧ δ i ≤ 1 / ((μ i : ℕ) + 1) ∧
      Ball (ν i) (δ i) ⊆ D i 2 := hδ.mono fun i hi => ⟨hi.1, hi.2.1, hi.2.2.1⟩
  obtain ⟨E, hZE, hE0, -, hEcl⟩ := hgroup δ hδ'
  obtain ⟨L, hLE, hL4, p, hp⟩ := exists_small_kernel hP (complete_ustar hD) E hE0 hEcl 4
  have hL0 : (L : Set (∀ i, G i)) ⊆ ustar fun i => D i 0 := hL4.trans (fc_mono hP (by omega))
  set q := max p 4 with hq
  have hpq : p ≤ q := le_max_left _ _
  have h4q : 4 ≤ q := le_max_right _ _
  obtain ⟨W, -, hW1, hW2⟩ := exists_internal hD hL0 (q + 1)
  have hWD : ∀ᶠ i in hyperfilter ℕ, W i ⊆ D i 2 := eventually_subset
    (hW2.trans (near_subset hP (hL4.trans (fc_mono hP (by omega))) (by omega)))
  obtain ⟨ε, hε⟩ := hexit W (hW1 (mem_near_of_mem hP L.one_mem _)) hWD
  have hε' : ∀ᶠ i in hyperfilter ℕ, 0 < ε i ∧ ε i ≤ 1 / ((μ i : ℕ) + 1) ∧
      Ball (ν i) (ε i) ⊆ D i 2 :=
    (hε.and hWD).mono fun i hi => ⟨hi.1.1, hi.1.2.1, hi.1.2.2.1.trans hi.2⟩
  obtain ⟨E', hZE', -, hE'Z, -⟩ := hgroup ε hε'
  have hZZ : (ustar fun i => Ball (ν i) (ε i)) ⊆ E := fun z hz => hEcl z fun n => by
    have h1 : z ∈ ustar fun i => Ball (ν i) (2 * δ i) := by
      filter_upwards [hz, hδ, hε'] with i h1 h2 h3
      refine ball_mono _ (not_lt.1 fun hlt => h2.2.2.2 ?_) h1
      exact (ball_mono _ hlt.le).trans h3.2.2
    obtain ⟨y, hy, hy'⟩ := halmost δ hδ' n z h1
    exact ⟨y, hZE hy, hy'⟩
  have hE'E : E' ≤ E := fun x hx => hEcl x fun n => by
    obtain ⟨z, hz, hz'⟩ := hE'Z x hx n
    exact ⟨z, hZZ hz, hz'⟩
  have hE'L : E' ≤ L := hp E' hE'E fun x hx => by
    obtain ⟨z, hz, hz'⟩ := hE'Z x hx (q + 1)
    obtain ⟨l, hl, hl'⟩ := hW2 ((hz.and hε).mono fun i hi => hi.2.2.2.1 hi.1 : z ∈ ustar W)
    exact ⟨l, hl, fc_mono hP hpq (fc_trans hP hl' hz')⟩
  have hfinal : ∀ᶠ i in hyperfilter ℕ, Ball (ν i) (2 * ε i) ⊆ W i := by
    refine eventually_subset fun x hx => hW1 ?_
    obtain ⟨z, hz, hz'⟩ := halmost ε hε' (q + 1 + 2) x hx
    exact ⟨z, hE'L (hZE' hz), hz'⟩
  obtain ⟨i, hi, hi'⟩ := (hfinal.and hε).exists
  exact hi'.2.2.2 hi

end Escape

/-- The structure sought for a finite set `T`: a subgroup `H` covering `T` by at most `C` left
translates, with a normal subgroup `N ⊆ T` such that `H ⧸ N` is nilpotent of step at most `C` and
generated by at most `C` elements. -/
private def Controlled {G : Type*} [Group G] (C : ℕ) (T : Set G) : Prop :=
  ∃ (H : Subgroup G) (N : Subgroup H) (_ : N.Normal) (S : Finset (H ⧸ N)),
    Subgroup.upperCentralSeries (H ⧸ N) C = ⊤ ∧ S.card ≤ C ∧
      Subgroup.closure (S : Set (H ⧸ N)) = ⊤ ∧ ((↑) '' (N : Set H) : Set G) ⊆ T ∧
      ∃ F : Finset G, F.card ≤ C ∧ ∀ x ∈ T, ∃ f ∈ F, f⁻¹ * x ∈ H

/-- The first member of an infinite chain of finite sets is controlled with a constant depending
only on the covering numbers of the chain. -/
private lemma controlled_of_chain (κ : ℕ → ℕ) : ∃ C : ℕ, ∀ {G : Type u} [Group G] (D : ℕ → Set G),
    (∀ r, Chain κ r D) → (D 0).Finite → Controlled C (D 0) := by
  by_contra! hcon
  choose G hG D hD hfin hbad using hcon
  obtain ⟨m, hm⟩ := exists_ball_subset hD hfin
  obtain ⟨κ', τ, h⟩ := trapped_chain_of_ball_subset hD hm
  obtain ⟨r, C, hC⟩ := structure_of_trapped_chain κ' τ
  obtain ⟨i, ⟨B, hB, hBt, hB0, F, hF, hcov⟩, hi⟩ :=
    ((h r).and (eventually_ge (max C (κ' r)))).exists
  obtain ⟨H, N, hN, S, h1, h2, h3, h4, h5⟩ := hC hB ((hfin i).subset hB0) hBt
  have hCi : C ≤ i := (le_max_left _ _).trans hi
  refine hbad i ⟨H, N, hN, S,
    top_le_iff.1 (h1.symm.le.trans (Subgroup.upperCentralSeries_mono _ hCi)), h2.trans hCi, h3,
    h4.trans hB0, F, hF.trans ((le_max_right _ _).trans hi), fun x hx => ?_⟩
  obtain ⟨f, hf, hfx⟩ := hcov x hx
  exact ⟨f, hf, h5 hfx⟩

section SmallDoubling

variable {G : Type*} [Group G] [DecidableEq G]

/-- The densities used when looking for a subset of `A` whose product set with `A⁻¹` is stable. -/
private noncomputable def density (K : ℝ) (n : ℕ) : ℝ :=
  Nat.rec 1 (fun _ t => t ^ 2 / (4 * K)) n

private lemma density_pos {K : ℝ} (hK : 1 ≤ K) (n : ℕ) : 0 < density K n := by
  induction n with
  | zero => exact one_pos
  | succ n ih =>
    change 0 < density K n ^ 2 / (4 * K)
    positivity

private lemma density_step {K t : ℝ} (hK : 1 ≤ K) (ht : 0 < t) (ht1 : t ≤ 1) :
    t ^ 2 / (4 * K) ≤ t := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Some `X ⊆ A` of density at least `τ` in `A` has the property that `X' * A⁻¹` is almost as
large as `X * A⁻¹`, up to a factor `ρ < 1`, for every not too sparse `X' ⊆ A`. -/
private lemma exists_stable {K ρ : ℝ} (hK : 1 ≤ K) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) : ∃ τ : ℝ, 0 < τ ∧
    ∀ {G : Type u} [Group G] [DecidableEq G] (A : Finset G), A.Nonempty →
      ((A * A⁻¹).card : ℝ) ≤ K ^ 2 * A.card → ∃ t : ℝ, τ ≤ t ∧ t ≤ 1 ∧ ∃ X ⊆ A,
        t * A.card ≤ X.card ∧ ∀ X' ⊆ A, t ^ 2 / (4 * K) * A.card ≤ X'.card →
          ρ * ((X * A⁻¹).card : ℝ) ≤ (X' * A⁻¹).card := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / K ^ 2 by positivity)
    hρ1
  refine ⟨density K n, density_pos hK n, fun {G} _ _ A hA hAA => ?_⟩
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  by_contra! hcon
  have key : ∀ j ≤ n, density K n ≤ density K (n - j) ∧ density K (n - j) ≤ 1 := by
    have h1 : ∀ i, density K i ≤ 1 := by
      intro i
      induction i with
      | zero => exact le_rfl
      | succ i ih => exact (density_step hK (density_pos hK i) ih).trans ih
    have h2 : Antitone (density K) :=
      antitone_nat_of_succ_le fun i => density_step hK (density_pos hK i) (h1 i)
    exact fun j _ => ⟨h2 (Nat.sub_le _ _), h1 _⟩
  have step : ∀ j ≤ n, ∃ X ⊆ A, density K j * A.card ≤ X.card ∧
      ((X * A⁻¹).card : ℝ) ≤ ρ ^ j * (K ^ 2 * A.card) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨A, subset_rfl, by simp [density], by simpa using hAA⟩
    | succ j ih =>
      intro hj
      obtain ⟨X, hXA, hX, hX'⟩ := ih (by omega)
      have hk := key (n - j) (Nat.sub_le _ _)
      rw [Nat.sub_sub_self (by omega)] at hk
      obtain ⟨X', hXA', h1, h2⟩ := hcon _ hk.1 hk.2 X hXA hX
      refine ⟨X', hXA', h1, h2.le.trans ?_⟩
      rw [pow_succ', mul_assoc]
      gcongr
  obtain ⟨X, -, hX, hX'⟩ := step n le_rfl
  have hX0 : X.Nonempty := by
    rw [← Finset.card_pos]
    have := mul_pos (density_pos hK n) hA0
    exact_mod_cast this.trans_le hX
  have h1 : (A.card : ℝ) ≤ (X * A⁻¹).card := by
    have := Finset.card_le_card_mul_left (t := A⁻¹) hX0
    rw [Finset.card_inv] at this
    exact_mod_cast this
  have h2 : ρ ^ n * (K ^ 2 * A.card) < A.card := by
    rw [lt_div_iff₀ (by positivity)] at hn
    nlinarith
  linarith

/-- The number of points of the left translate `g • Y` lying outside `Y` grows at most linearly
along products. -/
private lemma card_smul_sdiff_le {S : Set G} {Y : Finset G} {e : ℝ}
    (hS : ∀ g ∈ S, ((g • Y \ Y).card : ℝ) ≤ e) (n : ℕ) :
    ∀ g ∈ S ^ n, ((g • Y \ Y).card : ℝ) ≤ n * e := by
  induction n with
  | zero =>
    intro g hg
    rw [pow_zero, Set.mem_one] at hg
    simp [hg]
  | succ n ih =>
    rw [pow_succ]
    rintro _ ⟨g, hg, h, hh, rfl⟩
    have hsub : (g * h) • Y \ Y ⊆ g • (h • Y \ Y) ∪ (g • Y \ Y) := by
      intro x hx
      rw [Finset.mem_sdiff, mul_smul, ← Finset.inv_smul_mem_iff] at hx
      rw [Finset.mem_union, Finset.mem_sdiff, ← Finset.inv_smul_mem_iff, Finset.mem_sdiff,
        ← Finset.inv_smul_mem_iff (s := Y) (a := g)]
      tauto
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (g • (h • Y \ Y)) (g • Y \ Y)
    rw [Finset.card_smul_finset] at h2
    have h3 : (((g * h) • Y \ Y).card : ℝ) ≤ (h • Y \ Y).card + (g • Y \ Y).card := by
      exact_mod_cast h1.trans h2
    push_cast
    linarith [ih g hg, hS h hh]

/-- Only few left translates of `Y` meet `Y` in at least half of its points. -/
private lemma card_le_of_half_inter {P Y : Finset G} (hY : Y.Nonempty)
    (hP : ∀ g ∈ P, (Y.card : ℝ) / 2 ≤ (g • Y ∩ Y).card) : (P.card : ℝ) ≤ 2 * Y.card := by
  have h1 : (P.sigma fun g => g • Y ∩ Y).card ≤ (Y ×ˢ Y).card := by
    refine Finset.card_le_card_of_injOn (fun p => (p.2, p.1⁻¹ * p.2)) ?_ ?_
    · rintro ⟨g, y⟩ h
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_inter,
        ← Finset.inv_smul_mem_iff, smul_eq_mul] at h
      simpa using ⟨h.2.2, h.2.1⟩
    · rintro ⟨g, y⟩ - ⟨g', y'⟩ - h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      simpa using h
  rw [Finset.card_sigma, Finset.card_product] at h1
  have h2 : (P.card : ℝ) * (Y.card / 2) ≤ Y.card * Y.card := by
    rw [← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum P _ _ hP).trans ?_
    exact_mod_cast h1
  have hY0 : (0 : ℝ) < Y.card := by exact_mod_cast hY.card_pos
  nlinarith

/-- The arithmetic behind `card_le_of_almost_disjoint`: a second moment bound limits the number `f`
of translates of a set of size `x`. -/
private lemma le_of_second_moment {K t α x f : ℝ} (hK : 0 < K) (ht : 0 < t) (hα : 0 < α)
    (hx : 0 < x) (hf : 0 ≤ f) (hX : t * α ≤ x)
    (h : (f * x) ^ 2 ≤ K * α * (f * (x + f * (t ^ 2 / (4 * K) * α)))) : f ≤ 2 * K / t := by
  rw [le_div_iff₀ ht]
  rcases hf.eq_or_lt with rfl | hf0
  · linarith
  have h2 : K * α * (f * (x + f * (t ^ 2 / (4 * K) * α))) =
      f * (K * α * x + f * (t * α) ^ 2 / 4) := by
    field_simp
  have h3 : (t * α) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hX 2
  have h4 : f * (f * x ^ 2) ≤ f * (K * α * x + f * x ^ 2 / 4) := by
    calc f * (f * x ^ 2) = (f * x) ^ 2 := by ring
      _ ≤ f * (K * α * x + f * (t * α) ^ 2 / 4) := h.trans h2.le
      _ ≤ f * (K * α * x + f * x ^ 2 / 4) := by gcongr
  have h5 : x * (3 / 4 * (f * x)) ≤ x * (K * α) := by
    linarith [le_of_mul_le_mul_left h4 hf0]
  have h6 : 3 / 4 * (f * x) ≤ K * α := le_of_mul_le_mul_left h5 hx
  have h7 : f * (t * α) ≤ f * x := mul_le_mul_of_nonneg_left hX hf
  have h8 : 0 < K * α := mul_pos hK hα
  exact le_of_mul_le_mul_right (by linarith : f * t * α ≤ 2 * K * α) hα

/-- Translates of a dense `X ⊆ A` by elements of `A` with small pairwise intersections are few,
because all of them lie in `A * A`. -/
private lemma card_le_of_almost_disjoint {K t : ℝ} (hK : 1 ≤ K) (ht : 0 < t) {A X F : Finset G}
    (hA : A.Nonempty) (hAA : ((A * A).card : ℝ) ≤ K * A.card) (hXA : X ⊆ A) (hFA : F ⊆ A)
    (hX : t * A.card ≤ X.card)
    (hF : ∀ a ∈ F, ∀ b ∈ F, a ≠ b →
      ((a • X ∩ b • X).card : ℝ) ≤ t ^ 2 / (4 * K) * A.card) :
    (F.card : ℝ) ≤ 2 * K / t := by
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  set x : ℝ := (X.card : ℝ)
  set α : ℝ := (A.card : ℝ)
  set f : ℝ := (F.card : ℝ)
  have hx : 0 < x := (mul_pos ht hA0).trans_le hX
  have hf : 0 ≤ f := Nat.cast_nonneg _
  have hsub : ∀ a ∈ F, a • X ⊆ A * A := fun a ha => by
    rw [← Finset.singleton_mul]
    exact Finset.mul_subset_mul (Finset.singleton_subset_iff.2 (hFA ha)) hXA
  have hsum : ∑ u ∈ A * A, ∑ a ∈ F, (if u ∈ a • X then (1 : ℝ) else 0) = f * x := by
    rw [Finset.sum_comm, Finset.sum_congr rfl (g := fun _ => x), Finset.sum_const, nsmul_eq_mul]
    intro a ha
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hsub a ha),
      Finset.card_smul_finset]
  have hsq : ∑ u ∈ A * A, (∑ a ∈ F, (if u ∈ a • X then (1 : ℝ) else 0)) ^ 2 =
      ∑ a ∈ F, ∑ b ∈ F, ((a • X ∩ b • X).card : ℝ) := by
    simp_rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hite : ∀ u, (if u ∈ a • X then (1 : ℝ) else 0) * (if u ∈ b • X then (1 : ℝ) else 0) =
        if u ∈ a • X ∩ b • X then 1 else 0 := fun u => by
      by_cases h1 : u ∈ a • X <;> by_cases h2 : u ∈ b • X <;> simp [h1, h2]
    simp_rw [hite]
    rw [Finset.sum_boole]
    congr 2
    ext u
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hsub a ha (Finset.mem_inter.1 h).1, h⟩⟩
  have hle : ∑ a ∈ F, ∑ b ∈ F, ((a • X ∩ b • X).card : ℝ) ≤
      f * (x + f * (t ^ 2 / (4 * K) * α)) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun a ha => ?_
    rw [← Finset.add_sum_erase _ _ ha, Finset.inter_self, Finset.card_smul_finset]
    gcongr
    refine (Finset.sum_le_card_nsmul _ _ (t ^ 2 / (4 * K) * α) fun b hb => ?_).trans ?_
    · exact hF a ha b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb).symm
    · rw [nsmul_eq_mul]
      gcongr
      exact Nat.cast_le.2 (Finset.card_le_card (Finset.erase_subset a F))
  have hcs := sq_sum_le_card_mul_sum_sq (s := A * A)
    (f := fun u => ∑ a ∈ F, (if u ∈ a • X then (1 : ℝ) else 0))
  rw [hsum, hsq] at hcs
  have h1 : (f * x) ^ 2 ≤ K * α * (f * (x + f * (t ^ 2 / (4 * K) * α))) :=
    hcs.trans (mul_le_mul hAA hle
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (mul_nonneg (by linarith) hA0.le))
  exact le_of_second_moment (by linarith) ht hA0 hx hf hX h1

/-- **Sanders' lemma**, in a form for sets of small doubling: boundedly many left translates of a
symmetric set `S` with `S ^ m ⊆ (A / A) ^ 2` cover `A`. -/
private lemma exists_small_power {K : ℝ} (hK : 1 ≤ K) {m : ℕ} (hm : 0 < m) : ∃ k : ℝ,
    ∀ {G : Type u} [Group G] [DecidableEq G] (A : Finset G), A.Nonempty →
      ((A * A).card : ℝ) ≤ K * A.card → ∃ S : Set G, (1 : G) ∈ S ∧ S⁻¹ = S ∧
        S ^ m ⊆ ((A : Set G) / A) ^ 2 ∧ CovBySMul G k (A : Set G) S ∧
        ∀ P : Finset G, (P : Set G) ⊆ S ^ m → (P.card : ℝ) ≤ 2 * K ^ 2 * A.card := by
  classical
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hρ0 : 0 ≤ 1 - 1 / (2 * (m : ℝ)) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  obtain ⟨τ, hτ, hstable⟩ := exists_stable.{u} hK hρ0 (sub_lt_self _ (by positivity))
  refine ⟨2 * K / τ, fun {G} _ _ A hA hAA => ?_⟩
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hdiv : ((A * A⁻¹).card : ℝ) ≤ K ^ 2 * A.card := by
    have h := Finset.ruzsa_triangle_inequality_div_mul_mul A A A
    rw [div_eq_mul_inv] at h
    have h' : ((A * A⁻¹).card : ℝ) * A.card ≤ (A * A).card * (A * A).card := by exact_mod_cast h
    have h2 : ((A * A).card : ℝ) * (A * A).card ≤ (K * A.card) * (K * A.card) := by gcongr
    refine le_of_mul_le_mul_right ?_ hA0
    linarith
  obtain ⟨t, hτt, ht1, X, hXA, hX, hst⟩ := hstable A hA hdiv
  have ht : 0 < t := hτ.trans_le hτt
  set s : ℝ := t ^ 2 / (4 * K) with hs
  have hX0 : X.Nonempty := by
    rw [← Finset.card_pos]
    exact_mod_cast (mul_pos ht hA0).trans_le hX
  set Y : Finset G := X * A⁻¹ with hY
  have hY0 : Y.Nonempty := hX0.mul hA.inv
  have hYr : (0 : ℝ) < Y.card := by exact_mod_cast hY0.card_pos
  set S : Set G := {g | s * A.card ≤ (g • X ∩ X).card} with hSdef
  have hone : (1 : G) ∈ S := by
    change s * A.card ≤ (((1 : G) • X ∩ X).card : ℝ)
    rw [one_smul, Finset.inter_self]
    exact (mul_le_mul_of_nonneg_right (density_step hK ht ht1) hA0.le).trans hX
  have hinv : ∀ g ∈ S, g⁻¹ ∈ S := by
    intro g hg
    change s * A.card ≤ ((g⁻¹ • X ∩ X).card : ℝ)
    have : g • (g⁻¹ • X ∩ X) = g • X ∩ X := by
      rw [Finset.smul_finset_inter, smul_inv_smul, Finset.inter_comm]
    rw [← Finset.card_smul_finset g (g⁻¹ • X ∩ X), this]
    exact hg
  have hsplit : ∀ g : G, ((g • Y ∩ Y).card : ℝ) + (g • Y \ Y).card = Y.card := fun g => by
    have := Finset.card_inter_add_card_sdiff (g • Y) Y
    rw [Finset.card_smul_finset] at this
    exact_mod_cast this
  have hshift : ∀ g ∈ S, ((g • Y \ Y).card : ℝ) ≤ Y.card / (2 * m) := by
    intro g hg
    have h1 := hst (g • X ∩ X) (Finset.inter_subset_right.trans hXA) hg
    have h2 : (g • X ∩ X) * A⁻¹ ⊆ g • Y ∩ Y :=
      Finset.subset_inter ((Finset.mul_subset_mul_right Finset.inter_subset_left).trans
        (smul_mul_assoc g X A⁻¹).subset) (Finset.mul_subset_mul_right Finset.inter_subset_right)
    have h3 : (((g • X ∩ X) * A⁻¹).card : ℝ) ≤ (g • Y ∩ Y).card := by
      exact_mod_cast Finset.card_le_card h2
    have h4 : (1 - 1 / (2 * m)) * (Y.card : ℝ) = Y.card - Y.card / (2 * m) := by ring
    linarith [hsplit g]
  have hpow : ∀ g ∈ S ^ m, (Y.card : ℝ) / 2 ≤ (g • Y ∩ Y).card := by
    intro g hg
    have h1 := card_smul_sdiff_le hshift m g hg
    have h2 : (m : ℝ) * (Y.card / (2 * m)) = Y.card / 2 := by field_simp
    linarith [hsplit g]
  have hYY : S ^ m ⊆ ((Y * Y⁻¹ : Finset G) : Set G) := by
    intro g hg
    have h1 : 0 < (g • Y ∩ Y).card := by
      exact_mod_cast (half_pos hYr).trans_le (hpow g hg)
    obtain ⟨z, hz⟩ := Finset.card_pos.1 h1
    rw [Finset.mem_inter, ← Finset.inv_smul_mem_iff, smul_eq_mul] at hz
    exact Finset.mem_coe.2 (Finset.mem_mul.2
      ⟨z, hz.2, (g⁻¹ * z)⁻¹, Finset.inv_mem_inv hz.1, by group⟩)
  -- a maximal family of elements of `A` whose quotients avoid `S`
  obtain ⟨F, hFmem, hFmax⟩ := Finset.exists_max_image
    (A.powerset.filter fun F => ∀ a ∈ F, ∀ b ∈ F, a ≠ b → a⁻¹ * b ∉ S) Finset.card
    ⟨∅, by simp⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hFmem
  have hcover : ∀ a ∈ A, ∃ b ∈ F, b⁻¹ * a ∈ S := by
    intro a ha
    by_contra! hno
    have haF : a ∉ F := fun h => hno a h (by simpa using hone)
    have := hFmax (insert a F) (by
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset ha hFmem.1, fun b hb c hc hbc => ?_⟩
      rcases Finset.mem_insert.1 hb with hb' | hb' <;>
        rcases Finset.mem_insert.1 hc with hc' | hc'
      · exact absurd (hb'.trans hc'.symm) hbc
      · exact fun h => hno c hc' (by simpa [hb'] using hinv _ h)
      · exact hc' ▸ hno b hb'
      · exact hFmem.2 b hb' c hc' hbc)
    rw [Finset.card_insert_of_notMem haF] at this
    omega
  have hFcard : (F.card : ℝ) ≤ 2 * K / t := by
    refine card_le_of_almost_disjoint hK ht hA hAA hXA hFmem.1 hX fun a ha b hb hab => ?_
    have h1 : ¬ s * A.card ≤ (((b⁻¹ * a) • X ∩ X).card : ℝ) := hFmem.2 b hb a ha hab.symm
    have h2 : b • ((b⁻¹ * a) • X ∩ X) = a • X ∩ b • X := by
      rw [Finset.smul_finset_inter, smul_smul, mul_inv_cancel_left]
    rw [← h2, Finset.card_smul_finset]
    exact (not_le.1 h1).le
  have hFτ : (F.card : ℝ) ≤ 2 * K / τ := hFcard.trans (by gcongr)
  refine ⟨S, hone, ?_, hYY.trans ?_, ⟨F, hFcard.trans (by gcongr), fun a ha => ?_⟩, fun P hP => ?_⟩
  · ext g
    rw [Set.mem_inv]
    exact ⟨fun h => by simpa using hinv _ h, hinv g⟩
  · rw [Finset.coe_mul, Finset.coe_inv, hY, Finset.coe_mul, Finset.coe_inv, mul_inv_rev, inv_inv]
    rw [sq, div_eq_mul_inv]
    have hXA' : (X : Set G) ⊆ A := Finset.coe_subset.2 hXA
    exact Set.mul_subset_mul (Set.mul_subset_mul_right hXA')
      (Set.mul_subset_mul_left (Set.inv_subset_inv.2 hXA'))
  · obtain ⟨b, hb, h⟩ := hcover a ha
    exact ⟨b, hb, _, h, by simp⟩
  · refine (card_le_of_half_inter hY0 fun g hg => hpow g (hP hg)).trans ?_
    have : (Y.card : ℝ) ≤ (A * A⁻¹).card := by
      exact_mod_cast Finset.card_le_card (Finset.mul_subset_mul_right hXA)
    linarith

end SmallDoubling

section Iterate

variable {G : Type u} [Group G]

private lemma finite_pow {T : Set G} (hT : T.Finite) (n : ℕ) : (T ^ n).Finite := by
  classical
  obtain ⟨T, rfl⟩ := hT.exists_finset_coe
  rw [← Finset.coe_pow]
  exact Finset.finite_toSet _

/-- A finite set of small doubling is covered by boundedly many left translates of an approximate
subgroup `T` whose fourth power lies in `(A / A) ^ 4`. -/
private lemma exists_base {K : ℝ} (hK : 1 ≤ K) : ∃ L k : ℝ,
    ∀ {G : Type u} [Group G] [DecidableEq G] (A : Finset G), A.Nonempty →
      ((A * A).card : ℝ) ≤ K * A.card → ∃ T : Set G, T.Finite ∧ IsApproximateSubgroup L T ∧
        T ^ 4 ⊆ ((A : Set G) / A) ^ 4 ∧ CovBySMul G k (A : Set G) T := by
  classical
  obtain ⟨k, hk⟩ := exists_small_power.{u} hK (m := 8) (by norm_num)
  refine ⟨(2 * K ^ 2 * k) ^ 3, k, fun {G} _ _ A hA hAA => ?_⟩
  obtain ⟨S, h1, hinv, hpow, hcov, hcard⟩ := hk A hA hAA
  have h12 : S ⊆ S ^ 2 := Set.subset_pow h1 (by norm_num)
  have hdiv : ((A : Set G) / A).Finite := A.finite_toSet.div A.finite_toSet
  have h8 : (S ^ 8).Finite := (finite_pow hdiv 2).subset hpow
  have hfin : S.Finite := h8.subset (Set.subset_pow h1 (by norm_num))
  obtain ⟨S, rfl⟩ := hfin.exists_finset_coe
  have hAS : (A.card : ℝ) ≤ k * S.card := by
    obtain ⟨F, hF, h⟩ := hcov
    have h2 : A ⊆ F * S := by
      rw [← Finset.coe_subset, Finset.coe_mul]
      exact h
    have h3 : (A.card : ℝ) ≤ F.card * S.card := by
      exact_mod_cast (Finset.card_le_card h2).trans Finset.card_mul_le
    exact h3.trans (by gcongr)
  have happ := IsApproximateSubgroup.of_small_tripling (K := 2 * K ^ 2 * k) (A := S)
    (Finset.mem_coe.1 h1) (by exact_mod_cast hinv) (by
      refine (hcard (S ^ 3) ?_).trans ?_
      · rw [Finset.coe_pow]
        exact Set.pow_subset_pow_right h1 (by norm_num)
      · rw [mul_assoc _ k]
        gcongr)
  obtain ⟨a₀, ha₀⟩ := hA
  have hone : (1 : G) ∈ (A : Set G) / A := ⟨a₀, ha₀, a₀, ha₀, div_self' _⟩
  refine ⟨(S : Set G) ^ 2, h8.subset (Set.pow_subset_pow_right h1 (by norm_num)), happ, ?_,
    hcov.subset_right h12⟩
  rw [← pow_mul]
  exact hpow.trans (Set.pow_subset_pow_right hone (by norm_num))

/-- Powers of an approximate subgroup are covered by boundedly many of its translates. -/
private lemma cov_pow {L : ℝ} {T : Set G} (hT : IsApproximateSubgroup L T) (n : ℕ) :
    CovBySMul G (L ^ n) (T ^ (n + 1)) T := by
  classical
  obtain ⟨F, hF, h⟩ := hT.sq_covBySMul
  rw [smul_eq_mul] at h
  refine ⟨F ^ n, ?_, ?_⟩
  · have h1 : ((F ^ n).card : ℝ) ≤ (F.card : ℝ) ^ n := by exact_mod_cast Finset.card_pow_le
    exact h1.trans (by gcongr)
  · rw [smul_eq_mul, Finset.coe_pow]
    exact Set.pow_subset_pow_mul_of_sq_subset_mul h (by omega)

/-- A function on `X` with values in `Q` takes all its values on at most `Q.card` points of `X`. -/
private lemma exists_reps {α β : Type*} (X : Set α) (Q : Finset β) (f : α → β)
    (hf : ∀ x ∈ X, f x ∈ Q) : ∃ E : Finset α, (E : Set α) ⊆ X ∧ E.card ≤ Q.card ∧
      ∀ x ∈ X, ∃ e ∈ E, f e = f x := by
  obtain ⟨u, hu, hb⟩ := Set.exists_subset_bijOn X f
  have hfin : u.Finite := Set.Finite.of_finite_image
    (Q.finite_toSet.subset (by rintro _ ⟨x, hx, rfl⟩; exact hf x (hu hx))) hb.injOn
  obtain ⟨u, rfl⟩ := hfin.exists_finset_coe
  refine ⟨u, hu, Finset.card_le_card_of_injOn f (fun x hx => hf x (hu hx)) hb.injOn,
    fun x hx => ?_⟩
  obtain ⟨e, he, h⟩ := hb.surjOn ⟨x, hx, rfl⟩
  exact ⟨e, he, h⟩

/-- A symmetric set `T` with `T ^ 4 ⊆ T₀ ^ 4` of which `c` left translates cover `T₀`. -/
private structure Large (T₀ : Set G) (c : ℝ) (T : Set G) : Prop where
  one : (1 : G) ∈ T
  inv : T⁻¹ = T
  sub : T ^ 4 ⊆ T₀ ^ 4
  cov : CovBySMul G c T₀ T

/-- One step in the construction of the chain. A smaller set is obtained from
`exists_small_power`, and the elements all of whose conjugates by a finite set of representatives
lie in this smaller set are found by a colouring argument. -/
private lemma exists_large_step (L c : ℝ) : ∃ c' : ℝ,
    ∀ {G : Type u} [Group G] {T₀ T : Set G}, T₀.Finite → IsApproximateSubgroup L T₀ →
      Large T₀ c T → ∃ T', Large T₀ c' T' ∧ T' ^ 8 ⊆ T ^ 4 ∧
        ∀ a ∈ T₀ ^ 4, ∀ x ∈ T' ^ 4, a * x * a⁻¹ ∈ T ^ 4 := by
  classical
  obtain ⟨k, hk⟩ := exists_small_power.{u} (le_max_right (L ^ 3 * c) 1) (m := 16) (by norm_num)
  set N : ℕ := ⌊L ^ 8 * (c * k)⌋₊ with hN
  refine ⟨(((N + 1) ^ (N + 1) : ℕ) : ℝ), fun {G} _ {T₀ T} hfin hT₀ hT => ?_⟩
  have h01 := hT₀.one_mem
  have hTfin : T.Finite :=
    (finite_pow hfin 4).subset ((Set.subset_pow hT.one (by norm_num)).trans hT.sub)
  obtain ⟨A, rfl⟩ := hTfin.exists_finset_coe
  obtain ⟨A₀, rfl⟩ := hfin.exists_finset_coe
  have hL : 1 ≤ L := hT₀.one_le
  have hdoub : ((A * A).card : ℝ) ≤ max (L ^ 3 * c) 1 * A.card := by
    have h1 : A * A ⊆ A₀ ^ 4 := by
      rw [← Finset.coe_subset, Finset.coe_mul, Finset.coe_pow, ← sq]
      exact (Set.pow_subset_pow_right hT.one (by norm_num)).trans hT.sub
    have h2 : (A₀.card : ℝ) ≤ c * A.card := by
      obtain ⟨F, hF, h⟩ := hT.cov
      have h2 : A₀ ⊆ F * A := by
        rw [← Finset.coe_subset, Finset.coe_mul]
        exact h
      have h3 : (A₀.card : ℝ) ≤ F.card * A.card := by
        exact_mod_cast (Finset.card_le_card h2).trans Finset.card_mul_le
      exact h3.trans (by gcongr)
    calc ((A * A).card : ℝ) ≤ (A₀ ^ 4).card := by exact_mod_cast Finset.card_le_card h1
      _ ≤ L ^ 3 * A₀.card := hT₀.card_pow_le (n := 4)
      _ ≤ L ^ 3 * (c * A.card) := by gcongr
      _ = L ^ 3 * c * A.card := by ring
      _ ≤ _ := by
        gcongr
        exact le_max_left _ _
  obtain ⟨S, hS1, hSinv, hS16, hScov, -⟩ := hk A ⟨1, Finset.mem_coe.1 hT.one⟩ hdoub
  have hS16' : S ^ 16 ⊆ (A : Set G) ^ 4 := by
    refine hS16.trans (le_of_eq ?_)
    rw [div_eq_mul_inv, hT.inv, ← sq, ← pow_mul]
  obtain ⟨Q, hQ, hcov⟩ := (cov_pow hT₀ 8).trans (hT.cov.trans hScov)
  have hQN : Q.card ≤ N := Nat.le_floor hQ
  have hcol : ∀ y : G, ∃ q, y ∈ (A₀ : Set G) ^ 9 → q ∈ Q ∧ q⁻¹ * y ∈ S := fun y => by
    by_cases hy : y ∈ (A₀ : Set G) ^ 9
    · obtain ⟨q, hq, s, hs, rfl⟩ := hcov hy
      exact ⟨q, fun _ => ⟨hq, by simpa using hs⟩⟩
    · exact ⟨1, fun h => absurd h hy⟩
  choose col hcolQ hcolS using hcol
  have hsame : ∀ y ∈ (A₀ : Set G) ^ 9, ∀ z ∈ (A₀ : Set G) ^ 9, col y = col z →
      y⁻¹ * z ∈ S ^ 2 := by
    intro y hy z hz h
    have h1 := hcolS y hy
    rw [h, ← Set.inv_mem_inv, hSinv] at h1
    rw [sq]
    refine ⟨_, h1, _, hcolS z hz, ?_⟩
    group
  have h49 : (A₀ : Set G) ^ 4 ⊆ (A₀ : Set G) ^ 9 := Set.pow_subset_pow_right h01 (by norm_num)
  have h4inv : ∀ a ∈ (A₀ : Set G) ^ 4, a⁻¹ ∈ (A₀ : Set G) ^ 4 := fun a ha => by
    rwa [← Set.mem_inv, ← inv_pow, hT₀.inv_eq_self]
  have hS2inv : ∀ x ∈ S ^ 2, x⁻¹ ∈ S ^ 2 := fun a ha => by
    rwa [← Set.mem_inv, ← inv_pow, hSinv]
  obtain ⟨E₁, hE₁, hE₁c, hE₁r⟩ := exists_reps ((A₀ : Set G) ^ 4) Q col fun x hx => hcolQ x (h49 hx)
  set E : Finset G := insert 1 E₁ with hE
  have hE4 : ∀ e ∈ E, e ∈ (A₀ : Set G) ^ 4 := fun e he => by
    rcases Finset.mem_insert.1 he with rfl | he
    · exact Set.one_mem_pow h01
    · exact hE₁ he
  have hEc : E.card ≤ N + 1 := (Finset.card_insert_le _ _).trans (by omega)
  set T' : Set G := {x | ∀ e ∈ E, e⁻¹ * x * e ∈ S ^ 2} with hT'
  have hT'S : T' ⊆ S ^ 2 := fun x hx => by simpa using hx 1 (Finset.mem_insert_self _ _)
  have hT'1 : (1 : G) ∈ T' := fun e _ => by simpa using Set.one_mem_pow (n := 2) hS1
  have hT'8 : T' ^ 8 ⊆ (A : Set G) ^ 4 := by
    refine (Set.pow_subset_pow_left hT'S).trans ?_
    rwa [← pow_mul]
  -- the colours of the conjugates by the elements of `E`
  have hconj9 : ∀ t ∈ (A₀ : Set G), ∀ e ∈ E, e⁻¹ * t * e ∈ (A₀ : Set G) ^ 9 := fun t ht e he => by
    rw [show 9 = 4 + 1 + 4 by norm_num, pow_add, pow_add, pow_one]
    exact Set.mul_mem_mul (Set.mul_mem_mul (h4inv _ (hE4 e he)) ht) (hE4 e he)
  obtain ⟨R, hR, hRc, hRr⟩ := exists_reps (A₀ : Set G) (Fintype.piFinset fun _ : E => Q)
    (fun t e => col ((e : G)⁻¹ * t * e)) fun t ht => Fintype.mem_piFinset.2 fun e =>
      hcolQ _ (hconj9 t ht e e.2)
  refine ⟨T', ⟨hT'1, ?_, ?_, ⟨R, ?_, fun t ht => ?_⟩⟩, hT'8, fun a ha x hx => ?_⟩
  · have h1 : ∀ x ∈ T', x⁻¹ ∈ T' := fun x hx e he => by
      have := hS2inv _ (hx e he)
      convert this using 1
      group
    ext x
    rw [Set.mem_inv]
    exact ⟨fun h => by simpa using h1 _ h, h1 x⟩
  · exact ((Set.pow_subset_pow_right hT'1 (by norm_num)).trans hT'8).trans hT.sub
  · simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe] at hRc
    exact_mod_cast hRc.trans ((Nat.pow_le_pow_left (hQN.trans (Nat.le_succ N)) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos N) hEc))
  · obtain ⟨r, hr, h⟩ := hRr t ht
    refine ⟨r, hr, r⁻¹ * t, fun e he => ?_, by simp⟩
    have h1 := hsame _ (hconj9 r (hR hr) e he) _ (hconj9 t ht e he) (congrFun h ⟨e, he⟩)
    convert h1 using 1
    group
  · obtain ⟨e, he, h⟩ := hE₁r _ (h4inv a ha)
    have hs := hsame e (h49 (hE₁ he)) _ (h49 (h4inv a ha)) h
    have hx' : e⁻¹ * x * e ∈ (S ^ 2) ^ 4 := by
      have h1 : MulAut.conj e⁻¹ '' T' ⊆ S ^ 2 := by
        rintro _ ⟨y, hy, rfl⟩
        simpa using hy e (Finset.mem_insert_of_mem he)
      have h2 := Set.mem_image_of_mem (MulAut.conj e⁻¹) hx
      rw [Set.image_pow] at h2
      simpa using Set.pow_subset_pow_left h1 h2
    refine hS16' (Set.pow_subset_pow_right hS1 (show 2 + 2 * 4 + 2 ≤ 16 by norm_num) ?_)
    rw [pow_add, pow_add, pow_mul]
    refine ⟨_, ⟨_, hS2inv _ hs, _, hx', rfl⟩, _, hs, ?_⟩
    group

/-- The fourth power of a finite approximate subgroup is the first member of an infinite chain whose
covering numbers depend only on the constant of the approximate subgroup. -/
private lemma exists_chain (L : ℝ) : ∃ κ : ℕ → ℕ, ∀ {G : Type u} [Group G] {T₀ : Set G},
    T₀.Finite → IsApproximateSubgroup L T₀ → ∃ D : ℕ → Set G, D 0 = T₀ ^ 4 ∧
      ∀ r, Chain κ r D := by
  choose next hnext using exists_large_step.{u} L
  let c : ℕ → ℝ := fun n => Nat.rec 1 (fun _ x => next x) n
  refine ⟨fun n => ⌊L ^ 3 * c n⌋₊, fun {G} _ {T₀} hfin hT₀ => ?_⟩
  have hstep : ∀ (n : ℕ) (T : {T // Large T₀ (c n) T}), ∃ T' : {T // Large T₀ (c (n + 1)) T},
      T'.1 ^ 8 ⊆ T.1 ^ 4 ∧ ∀ a ∈ T₀ ^ 4, ∀ x ∈ T'.1 ^ 4, a * x * a⁻¹ ∈ T.1 ^ 4 := fun n T => by
    obtain ⟨T', h1, h2, h3⟩ := hnext (c n) hfin hT₀ T.2
    exact ⟨⟨T', h1⟩, h2, h3⟩
  choose nx hnx1 hnx2 using hstep
  let T : ∀ n, {T // Large T₀ (c n) T} := fun n =>
    Nat.rec ⟨T₀, hT₀.one_mem, hT₀.inv_eq_self, subset_rfl, CovBySMul.rfl⟩ (fun n T => nx n T) n
  refine ⟨fun n => (T n).1 ^ 4, rfl, fun r => ⟨fun n _ => Set.one_mem_pow (T n).2.one,
    fun n _ x hx => ?_, fun n _ x hx y hy => ?_, fun n _ a ha x hx => hnx2 n (T n) a ha x hx,
    fun n _ => ?_⟩⟩
  · rwa [← Set.mem_inv, ← inv_pow, (T n).2.inv]
  · refine hnx1 n (T n) ?_
    rw [show 8 = 4 + 4 by norm_num, pow_add]
    exact Set.mul_mem_mul hx hy
  · obtain ⟨F, hF, h⟩ := (cov_pow hT₀ 3).trans (T n).2.cov
    refine ⟨F, Nat.le_floor hF, fun x hx => ?_⟩
    obtain ⟨f, hf, t, ht, rfl⟩ := h hx
    exact ⟨f, hf, by simpa using Set.subset_pow (T n).2.one (by norm_num) ht⟩

end Iterate

@[expose] public section

/-- **Breuillard–Green–Tao theorem (small doubling form).** For every real number $K$ there is a
natural number $C > 0$ with the following property. Let $G$ be a group and let $A$ be a nonempty
finite subset of $G$ such that the product set $A A = \{ab : a, b \in A\}$ satisfies
$|A A| \le K |A|$. Then there are a subgroup $N$ of $G$, a normal subgroup $D$ of $N$ and a finite
subset $S$ of $N / D$ with at most $C$ elements such that $N / D$ is nilpotent of class at most
$C$ (its upper central series reaches $N / D$ at step $C$), $S$ generates $N / D$, every element
of $D$ is a product of four elements of $A A^{-1} = \{ab^{-1} : a, b \in A\}$, and there are
$a_1, \dots, a_C \in G$ such that $A$ is contained in the union of the left cosets
$a_1 N, \dots, a_C N$ of $N$.

Sources: S. Machado, *Topics in Geometric Group Theory* lecture notes,
<https://sites.google.com/view/simonmachado/teaching>, Theorem 1.8;
original B. Breuillard, B. Green, T. Tao, *The structure of approximate
groups*, Publ. Math. IHÉS 116 (2012). -/
public theorem breuillard_green_tao_small_doubling {K : ℝ} :
    ∃ C : ℕ, 0 < C ∧
      ∀ {G : Type*} [Group G] [DecidableEq G] (A : Finset G)
        (_hA_nonempty : A.Nonempty) (_hA : ((σₘ[A] : ℚ≥0) : ℝ) ≤ K),
        ∃ (N : Subgroup G) (D : Subgroup N) (_hD : D.Normal)
          (S : Finset (N ⧸ D)),
          Subgroup.upperCentralSeries (N⧸ D) C = ⊤ ∧
            S.card ≤ C ∧
            Subgroup.closure (↑S : Set (N ⧸ D)) = ⊤ ∧
            ((↑) '' (D : Set N) : Set G) ⊆ ((A / A) ^ 4 : Set G) ∧
            ∃ a : Fin C → G, (A : Set G) ⊆ ⋃ i, a i • (N : Set G)
    := by
  classical
  obtain ⟨L, k, hT⟩ := exists_base (le_max_right K 1)
  obtain ⟨κ, hκ⟩ := exists_chain L
  obtain ⟨C, hC⟩ := controlled_of_chain κ
  refine ⟨max C (⌊k⌋₊ * C) + 1, Nat.succ_pos _, fun {G} _ _ A hA hAK => ?_⟩
  have hAA : ((A * A).card : ℝ) ≤ max K 1 * A.card := by
    have h : ((σₘ[A] : ℚ≥0) : ℝ) * A.card = (A * A).card := by
      exact_mod_cast Finset.mulConst_mul_card A A
    rw [← h]
    gcongr
    exact hAK.trans (le_max_left _ _)
  obtain ⟨T, hTfin, hTapp, hT4, F, hF, hAF⟩ := hT A hA hAA
  obtain ⟨D, hD0, hD⟩ := hκ hTfin hTapp
  obtain ⟨H, N, hN, S, h1, h2, h3, h4, F', h5, h6⟩ := hC D hD (hD0 ▸ finite_pow hTfin 4)
  rw [hD0] at h4 h6
  have hCle : C ≤ max C (⌊k⌋₊ * C) + 1 := (le_max_left _ _).trans (Nat.le_succ _)
  refine ⟨H, N, hN, S, top_le_iff.1 (h1.symm.le.trans (Subgroup.upperCentralSeries_mono _ hCle)),
    h2.trans hCle, h3, h4.trans hT4, ?_⟩
  have hcard : (F * F').card ≤ max C (⌊k⌋₊ * C) + 1 :=
    (Finset.card_mul_le.trans (Nat.mul_le_mul (Nat.le_floor hF) h5)).trans
      ((le_max_right _ _).trans (Nat.le_succ _))
  refine ⟨fun i => if h : (i : ℕ) < (F * F').card then ((F * F').equivFin.symm ⟨i, h⟩ : G) else 1,
    fun a ha => ?_⟩
  obtain ⟨b, hb, t, ht, rfl⟩ := hAF ha
  obtain ⟨d, hd, hdt⟩ := h6 t (Set.subset_pow hTapp.one_mem (by norm_num) ht)
  have hbd : b * d ∈ F * F' := Finset.mul_mem_mul hb hd
  refine Set.mem_iUnion.2 ⟨⟨(F * F').equivFin ⟨b * d, hbd⟩,
    ((F * F').equivFin ⟨b * d, hbd⟩).2.trans_le hcard⟩, ?_⟩
  simp only [Fin.is_lt, dite_true, Fin.eta, Equiv.symm_apply_apply]
  exact ⟨d⁻¹ * t, hdt, by simp [mul_assoc]⟩

end

end MetaMathlibExt
