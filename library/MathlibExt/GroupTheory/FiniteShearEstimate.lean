/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Group.Equiv.Defs
import MathlibExt.Analysis.Fourier.FiniteAbelianUncertainty
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform translation bounds from shears

On a finite group, take the Fourier transform along a two-generator abelian group of
translations. Shears of three different sizes move the characters near the identity into
disjoint sectors. The energies of these shears and of the two generators then bound the
energy of every translation, independently of the orders of the generators.
-/

namespace FiniteShear

open MathlibExt.Analysis.Fourier.FiniteAbelianDFTWanted
open MathlibExt.Analysis.Fourier.FiniteAbelianUncertainty
open Finset

noncomputable section

private theorem pow_error (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) :
    ‖z ^ n - 1‖ ≤ n * ‖z - 1‖ ∧
    ‖z ^ n - 1 - n * (z - 1)‖ ≤ (n : ℝ) ^ 2 * ‖z - 1‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · rw [show z ^ (n + 1) - 1 = z ^ n * (z - 1) + (z ^ n - 1) by ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul, norm_pow, hz, one_pow, one_mul, Nat.cast_succ]
      linarith [ih.1]
    · push_cast
      rw [show z ^ (n + 1) - 1 - ((n : ℂ) + 1) * (z - 1) =
        (z ^ n - 1 - n * (z - 1)) + (z ^ n - 1) * (z - 1) by ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul]
      apply (add_le_add ih.2 (mul_le_mul_of_nonneg_right ih.1 (norm_nonneg _))).trans
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg ‖z - 1‖)]

private theorem wedge (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w - 1‖ ≤ ‖z - 1‖)
    (hs : ‖z - 1‖ ≤ 1 / 1000) (k : ℕ) (hk : k ≤ 12) :
    ((k : ℝ) - 2) * ‖z - 1‖ ≤ ‖z ^ k * w - 1‖ ∧
      ‖z ^ k * w - 1‖ ≤ ((k : ℝ) + 1) * ‖z - 1‖ := by
  have h₁ : ‖(z ^ k * w - 1) - (z ^ k - 1)‖ ≤ ‖z - 1‖ := by
    rw [sub_sub_sub_cancel_right, ← mul_sub_one, norm_mul, norm_pow, hz, one_pow, one_mul]
    exact hw
  obtain ⟨h₂, h₃⟩ := pow_error z hz k
  have h₄ : (k : ℝ) ^ 2 * ‖z - 1‖ ^ 2 ≤ ‖z - 1‖ := by
    have h : (k : ℝ) ≤ 12 := by exact_mod_cast hk
    have h' : (k : ℝ) ^ 2 ≤ 144 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith [mul_le_mul_of_nonneg_right h' (sq_nonneg ‖z - 1‖), norm_nonneg (z - 1)]
  have h₅ := norm_sub_norm_le ((k : ℂ) * (z - 1)) (z ^ k - 1)
  rw [norm_sub_rev _ (z ^ k - 1), norm_mul, Complex.norm_natCast] at h₅
  have h₆ := norm_sub_norm_le (z ^ k - 1) (z ^ k * w - 1)
  rw [norm_sub_rev _ (z ^ k * w - 1)] at h₆
  constructor <;> linarith [norm_sub_norm_le (z ^ k * w - 1) (z ^ k - 1)]

variable {V H : Type} [AddCommGroup V] [Fintype V] [Group H] [Fintype H]

private def mass (T : V → H) (f : H → ℂ) (χ : AddChar V ℂ) : ℝ :=
  ∑ h, ‖dftFun (fun v => f (h * T v)) χ‖ ^ 2

private theorem mass_nonneg (T : V → H) (f : H → ℂ) (χ : AddChar V ℂ) : 0 ≤ mass T f χ :=
  sum_nonneg fun _ _ => sq_nonneg _

private def diff {E : Type} [Sub E] (f : H → E) (g h : H) := f (h * g) - f h

private theorem total (T : V → H) (f : H → ℂ) :
    ∑ χ, mass T f χ = (Fintype.card V : ℝ) ^ 2 * ∑ h, ‖f h‖ ^ 2 := by
  unfold mass
  rw [sum_comm]
  simp_rw [sum_norm_sq_dftFun, ← mul_sum]
  rw [sum_comm]
  have he (v : V) : ∑ h, ‖f (h * T v)‖ ^ 2 = ∑ h, ‖f h‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.mulRight (T v)) _ _ fun _ => rfl
  simp_rw [he]
  simp [sq, mul_assoc]

private theorem translate (T : V → H) (hT : ∀ v w, T (v + w) = T v * T w)
    (f : H → ℂ) (v : V) (χ : AddChar V ℂ) :
    mass T (diff f (T v)) χ = ‖χ v - 1‖ ^ 2 * mass T f χ := by
  unfold mass
  rw [mul_sum]
  apply sum_congr rfl
  intro h _
  have he : dftFun (fun u => diff f (T v) (h * T u)) χ =
      (χ (-v) - 1) * dftFun (fun u => f (h * T u)) χ := by
    rw [sub_mul, one_mul, ← dftFun_translate]
    simp [diff, dftFun, mul_sub, sum_sub_distrib, hT, mul_assoc]
  have hn : ‖χ (-v) - 1‖ = ‖χ v - 1‖ := by
    rw [AddChar.map_neg_eq_conj, ← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj,
      map_one]
  rw [he, norm_mul, hn, mul_pow]

private def dual (A : V ≃+ V) (χ : AddChar V ℂ) := χ.compAddMonoidHom A.toAddMonoidHom

private theorem move (T : V → H) (f : H → ℂ) (g : H) (A : V ≃+ V)
    (hg : ∀ v, g * T v = T (A v) * g) (χ : AddChar V ℂ) :
    mass T f χ ≤ 2 * mass T f (dual A χ) + 2 * mass T (diff f g) χ := by
  let P (h : H) := dftFun (fun v => f (h * T v)) χ
  let Q (h : H) := dftFun (fun v => f (h * T v * g)) χ
  have he : mass T f (dual A χ) = ∑ h, ‖Q h‖ ^ 2 := by
    symm
    apply Fintype.sum_equiv (Equiv.mulRight g)
    intro h
    change ‖Q h‖ ^ 2 = ‖dftFun (fun v => f (h * g * T v)) (dual A χ)‖ ^ 2
    congr 2
    symm
    apply Fintype.sum_equiv A.toEquiv
    intro v
    change χ (A v) * f (h * g * T v) = χ (A v) * f (h * T (A v) * g)
    rw [mul_assoc, hg, mul_assoc]
  rw [he, mass, mass, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro h _
  have hd : dftFun (fun v => diff f g (h * T v)) χ = Q h - P h := by
    simp only [dftFun, diff, Q, P, mul_sub, sum_sub_distrib]
  rw [hd, norm_sub_rev]
  change ‖P h‖ ^ 2 ≤ 2 * ‖Q h‖ ^ 2 + 2 * ‖P h - Q h‖ ^ 2
  have hb := norm_le_norm_sub_add (P h) (Q h)
  nlinarith [sq_nonneg (‖P h - Q h‖ - ‖Q h‖), norm_nonneg (P h)]

private def width (e : Bool → V) (χ : AddChar V ℂ) (b : Bool) := ‖χ (e b) - 1‖

private def axis (e : Bool → V) (χ : AddChar V ℂ) : Bool :=
  if width e χ false ≤ width e χ true then true else false

omit [Fintype V] in
private theorem maximal (e : Bool → V) (χ : AddChar V ℂ) (b : Bool) :
    width e χ b ≤ width e χ (axis e χ) := by
  unfold axis
  split <;> cases b <;> order

private def step (j : Fin 3) : ℕ := 4 * (j.val + 1)

private def near (e : Bool → V) (χ : AddChar V ℂ) :=
  0 < width e χ (axis e χ) ∧ width e χ (axis e χ) ≤ 1 / 1000

private def turn (e : Bool → V) (A : Bool → Fin 3 → V ≃+ V)
    (x : AddChar V ℂ × Fin 3) := dual (A (axis e x.1) x.2) x.1

variable (e : Bool → V) (A : Bool → Fin 3 → V ≃+ V)
    (hA : ∀ b j, A b j (e b) = e b ∧ A b j (e (!b)) = step j • e b + e (!b))

omit [Fintype V] in
include hA in
private theorem turn_bounds [Finite V] {χ : AddChar V ℂ} (hχ : near e χ) (j : Fin 3) :
    let b := axis e χ
    let d := width e (turn e A (χ, j))
    0 < d b ∧ d b < d (!b) ∧ ((step j : ℝ) - 2) * d b ≤ d (!b) ∧
      d (!b) ≤ ((step j : ℝ) + 1) * d b := by
  let b := axis e χ
  have hw := wedge (χ (e b)) (χ (e (!b))) (χ.norm_apply _) (maximal e χ (!b)) hχ.2
    (step j) (by unfold step; omega)
  have h₁ : width e (turn e A (χ, j)) b = width e χ b := by
    change ‖χ (A b j (e b)) - 1‖ = _
    rw [(hA b j).1]; rfl
  have h₂ : width e (turn e A (χ, j)) (!b) = ‖χ (e b) ^ step j * χ (e (!b)) - 1‖ := by
    change ‖χ (A b j (e (!b))) - 1‖ = _
    rw [(hA b j).2, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow]
  dsimp only
  change 0 < width e (turn e A (χ, j)) b ∧ _
  simp only [← show b = axis e χ from rfl, h₁, h₂]
  refine ⟨hχ.1, ?_, hw⟩
  have hk : (4 : ℝ) ≤ step j := by exact_mod_cast (show 4 ≤ step j by unfold step; omega)
  have hp : 0 < ‖χ (e b) - 1‖ := hχ.1
  change ‖χ (e b) - 1‖ < _
  nlinarith [hw.1]

omit [Fintype V] in
include hA in
private theorem turn_inj [Finite V] {χ ψ : AddChar V ℂ} {i j : Fin 3}
    (hc : near e χ) (hp : near e ψ)
    (he : turn e A (χ, i) = turn e A (ψ, j)) : (χ, i) = (ψ, j) := by
  have h := turn_bounds e A hA hc i
  have k := turn_bounds e A hA hp j
  dsimp only at h k
  rw [he] at h
  have hb : axis e χ = axis e ψ := by
    have hh := h.2.1
    have hk := k.2.1
    cases h₁ : axis e χ <;> cases h₂ : axis e ψ <;> simp [h₁, h₂] at hh hk ⊢ <;> linarith
  rw [hb] at h
  have hij : i = j := by
    rcases lt_trichotomy i j with hl | hl | hl
    · have hs : (step i : ℝ) + 4 ≤ step j := by
        exact_mod_cast (show step i + 4 ≤ step j by unfold step; omega)
      nlinarith [h.1, h.2.2.2, k.2.2.1]
    · exact hl
    · have hs : (step j : ℝ) + 4 ≤ step i := by
        exact_mod_cast (show step j + 4 ≤ step i by unfold step; omega)
      nlinarith [h.1, k.2.2.2, h.2.2.1]
  subst j
  simp only [turn, hb, dual] at he
  exact Prod.ext (AddChar.compAddMonoidHom_injective_left _ (A (axis e ψ) i).surjective he) rfl

private def nz (e : Bool → V) : Finset (AddChar V ℂ) :=
  univ.filter fun χ => 0 < width e χ (axis e χ)

private def small (e : Bool → V) : Finset (AddChar V ℂ) := by
  classical
  exact univ.filter (near e)

private theorem small_iff (χ : AddChar V ℂ) : χ ∈ small e ↔ near e χ := by
  classical
  simp [small]

include hA in
private theorem turn_sum (m : AddChar V ℂ → ℝ) (hm : ∀ χ, 0 ≤ m χ) :
    (∑ χ ∈ small e, ∑ j, m (turn e A (χ, j))) ≤ ∑ χ ∈ nz e, m χ := by
  classical
  let s := small e ×ˢ (univ : Finset (Fin 3))
  have hinj : Set.InjOn (turn e A) (s : Set (AddChar V ℂ × Fin 3)) := by
    rintro ⟨χ, i⟩ hi ⟨ψ, j⟩ hj he
    exact turn_inj e A hA ((small_iff e χ).mp (mem_product.mp hi).1)
      ((small_iff e ψ).mp (mem_product.mp hj).1) he
  have hsub : s.image (turn e A) ⊆ nz e := by
    intro χ hχ
    obtain ⟨⟨ψ, j⟩, hj, rfl⟩ := mem_image.mp hχ
    have hp := (turn_bounds e A hA ((small_iff e ψ).mp (mem_product.mp hj).1) j).1
    exact mem_filter.mpr ⟨mem_univ _, hp.trans_le (maximal e _ _)⟩
  have h := sum_le_sum_of_subset_of_nonneg (f := m) hsub (fun i _ _ => hm i)
  rw [sum_image hinj] at h
  unfold s at h
  rw [sum_product] at h
  exact h

private def energy {E : Type} [NormedAddCommGroup E] (f : H → E) (g : H) :=
  ∑ h, ‖diff f g h‖ ^ 2

variable (T : V → H) (hT : ∀ v w, T (v + w) = T v * T w)
    (g : Bool → Fin 3 → H) (hg : ∀ b j v, g b j * T v = T (A b j v) * g b j)

include hA hg in
private theorem small_bound (f : H → ℂ) :
    3 * (∑ χ ∈ small e, mass T f χ) ≤ 2 * (∑ χ ∈ nz e, mass T f χ) +
      2 * (Fintype.card V : ℝ) ^ 2 * ∑ j, ∑ b, energy f (g b j) := by
  let r (j : Fin 3) (b : Bool) := mass T (diff f (g b j))
  have h (χ : AddChar V ℂ) (j : Fin 3) : mass T f χ ≤
      2 * mass T f (turn e A (χ, j)) + 2 * ∑ b, r j b χ := by
    refine (move T f (g (axis e χ) j) _ (hg _ _) χ).trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun b => r j b χ)
      (fun b _ => mass_nonneg _ _ _) (mem_univ _)) (by norm_num)
  have hr : (∑ χ ∈ small e, ∑ j, ∑ b, r j b χ) ≤
      (Fintype.card V : ℝ) ^ 2 * ∑ j, ∑ b, energy f (g b j) := by
    rw [sum_comm, mul_sum]
    apply sum_le_sum
    intro j _
    rw [sum_comm, mul_sum]
    apply sum_le_sum
    intro b _
    exact (sum_le_univ_sum_of_nonneg (mass_nonneg _ _)).trans_eq (total T (diff f (g b j)))
  have hh := sum_le_sum (s := small e) fun χ _ => sum_le_sum (s := univ) fun j _ => h χ j
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    sum_add_distrib, ← mul_sum] at hh
  linarith [turn_sum e A hA (mass T f) (mass_nonneg T f)]

include hT in
private theorem large_bound (f : H → ℂ) :
    (∑ χ ∈ nz e, mass T f χ) ≤ (∑ χ ∈ small e, mass T f χ) +
      1000000 * (Fintype.card V : ℝ) ^ 2 * ∑ b, energy f (T (e b)) := by
  classical
  let r (b : Bool) := mass T (diff f (T (e b)))
  have h (χ : AddChar V ℂ) (hχ : χ ∈ nz e) : mass T f χ ≤
      (if χ ∈ small e then mass T f χ else 0) + 1000000 * ∑ b, r b χ := by
    have hb : r (axis e χ) χ ≤ ∑ b, r b χ := single_le_sum (f := fun b => r b χ)
      (fun b _ => mass_nonneg _ _ _) (mem_univ _)
    split
    · exact le_add_of_nonneg_right (mul_nonneg (by norm_num) ((mass_nonneg _ _ _).trans hb))
    next hn =>
      have hs : 1 / 1000 < width e χ (axis e χ) := lt_of_not_ge fun hs =>
        hn ((small_iff e χ).mpr ⟨(mem_filter.mp hχ).2, hs⟩)
      have hx : 1 ≤ 1000000 * width e χ (axis e χ) ^ 2 := by nlinarith
      rw [zero_add]
      apply le_trans _ (mul_le_mul_of_nonneg_left hb (by norm_num))
      unfold r
      rw [translate T hT, ← mul_assoc]
      exact le_mul_of_one_le_left (mass_nonneg _ _ _) hx
  have hh := sum_le_sum h
  have hs : (nz e).filter (· ∈ small e) = small e := by
    ext χ
    simp only [mem_filter, small_iff, nz, mem_univ, true_and, near, and_self_left]
  rw [sum_add_distrib, ← sum_filter, hs, ← mul_sum, sum_comm] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  rw [mul_assoc, mul_sum (s := univ) (a := (Fintype.card V : ℝ) ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro b _
  exact (sum_le_univ_sum_of_nonneg (mass_nonneg _ _)).trans_eq (total T (diff f (T (e b))))

include hT in
private theorem translation_bound (f : H → ℂ) (v : V)
    (hv : ∃ a b : ℕ, v = a • e false + b • e true) :
    (Fintype.card V : ℝ) ^ 2 * energy f (T v) ≤ 4 * ∑ χ ∈ nz e, mass T f χ := by
  classical
  unfold energy
  rw [← total T, mul_sum]
  have he : ∑ χ, mass T (diff f (T v)) χ = ∑ χ ∈ nz e, mass T (diff f (T v)) χ := by
    symm
    apply sum_subset (subset_univ _)
    intro χ _ hn
    have hx (b : Bool) : χ (e b) = 1 := by
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      exact le_antisymm (le_of_not_gt fun h => hn
        (mem_filter.mpr ⟨mem_univ _, h.trans_le (maximal e χ b)⟩)) (norm_nonneg _)
    obtain ⟨a, b, rfl⟩ := hv
    simp [translate T hT, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow, hx]
  rw [he]
  apply sum_le_sum
  intro χ _
  rw [translate T hT]
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg _ _ _)
  have h : ‖χ v - 1‖ ≤ 2 := by
    simpa [χ.norm_apply, one_add_one_eq_two] using norm_sub_le (χ v) 1
  nlinarith [norm_nonneg (χ v - 1)]

omit [Fintype V] in
include hT hA hg in
private theorem scalar [Finite V] (f : H → ℂ) (v : V)
    (hv : ∃ a b : ℕ, v = a • e false + b • e true) :
    energy f (T v) ≤ 12000000 * (∑ b, energy f (T (e b))) + 8 * ∑ j, ∑ b, energy f (g b j) := by
  let := Fintype.ofFinite V
  have hp : 0 < (Fintype.card V : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2
  apply le_of_mul_le_mul_left _ hp
  linarith only [translation_bound e T hT f v hv, large_bound e T hT f,
    small_bound e A hA T g hg f]

omit [Fintype V] in
include hT hA hg in
private theorem hilbert [Finite V] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : H → E) (v : V) (hv : ∃ a b : ℕ, v = a • e false + b • e true) :
    energy f (T v) ≤ 12000000 * (∑ b, energy f (T (e b))) + 8 * ∑ j, ∑ b, energy f (g b j) := by
  let F := Submodule.span ℝ (Set.range f)
  have : FiniteDimensional ℝ F := FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  let u (h : H) : F := ⟨f h, Submodule.subset_span (Set.mem_range_self _)⟩
  let B := stdOrthonormalBasis ℝ F
  let y (i : Fin (Module.finrank ℝ F)) (h : H) := (inner ℝ (B i) (u h) : ℂ)
  have he (x : H) : ∑ i, energy (y i) x = energy f x := by
    unfold energy
    rw [sum_comm]
    apply sum_congr rfl
    intro h _
    simp only [diff, y, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      ← inner_sub_right, B.sum_sq_inner_right]
    rfl
  have h := sum_le_sum (s := univ) fun i _ => scalar e A hA T hT g hg (y i) v hv
  rw [he, sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm, sum_comm (f := fun i j =>
    ∑ b, energy (y i) (g b j))] at h
  simp_rw [sum_comm (f := fun i b => energy (y i) (g b _)), he] at h
  exact h

omit [Fintype V] in
/-- Suppose `T` maps addition in a finite abelian group to multiplication in a finite group.
For each of two directions `e b`, suppose conjugation by `g b j` acts on the translations by
an additive automorphism fixing `e b` and adding `4(j+1)` copies of it to the other direction,
for `j = 0, 1, 2`. Then the squared displacement summed over the group of any nonnegative
integral combination of the two translations, for any real inner product space map, is bounded
by the corresponding sums for the directions and shears with absolute constants. -/
public theorem energy_le [Finite V] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : Bool → V) (A : Bool → Fin 3 → V ≃+ V)
    (hA : ∀ b j, A b j (e b) = e b ∧ A b j (e (!b)) = (4 * (j.val + 1)) • e b + e (!b))
    (T : V → H) (hT : ∀ v w, T (v + w) = T v * T w)
    (g : Bool → Fin 3 → H) (hg : ∀ b j v, g b j * T v = T (A b j v) * g b j)
    (f : H → E) (v : V) (hv : ∃ a b : ℕ, v = a • e false + b • e true) :
    (∑ h, ‖f (h * T v) - f h‖ ^ 2) ≤
      12000000 * (∑ b, ∑ h, ‖f (h * T (e b)) - f h‖ ^ 2) +
        8 * ∑ j, ∑ b, ∑ h, ‖f (h * g b j) - f h‖ ^ 2 :=
  hilbert e A hA T hT g hg f v hv

end

end FiniteShear
