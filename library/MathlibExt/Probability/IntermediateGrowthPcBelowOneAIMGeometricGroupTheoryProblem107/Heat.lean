/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.IntermediateGrowthPcBelowOneAIMGeometricGroupTheoryProblem107.Bonds
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Log

/-! # The killed lazy walk and the finite-range blocks of its Green matrix -/

noncomputable section

open Matrix Finset Filter Topology SimpleGraph

namespace MathlibExt.Probability.CayleyBonds

variable {G ι : Type} [Group G] [Finite ι] (P : Group.Generators G ι) (Λ : Finset G)

@[expose] public def steps : Finset G := by classical exact (ball P 1).erase 1

public lemma mem_steps {s : G} : s ∈ steps P ↔ s ≠ 1 ∧ P.wordLength s ≤ 1 := by
  classical
  simp [steps]

@[expose] public def degree : ℝ := (steps P).card

public lemma degree_pos [Infinite G] : 0 < degree P := by
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  obtain ⟨w, hw, he⟩ := P.exists_isGeodesic x
  cases w with
  | nil => simp [← he] at hx
  | cons a w =>
    have hn : P.wordProd [a] ≠ 1 := by
      intro h
      have hh := hw.eq
      rw [show a :: w = [a] ++ w from rfl, P.wordProd_append, h, one_mul] at hh
      simp only [List.length_cons, List.length_append, List.length_nil] at hh
      have := P.wordLength_wordProd_le w
      omega
    unfold degree
    exact_mod_cast card_pos.mpr (show (steps P).Nonempty from
      ⟨_, (mem_steps P).mpr ⟨hn, P.wordLength_wordProd_le [a]⟩⟩)

@[expose] public def killed : Matrix Λ Λ ℝ := by
  classical
  exact Matrix.of fun x y => if x = y then 1 / 2 else
    if P.wordLength (x.val⁻¹ * y.val) = 1 then 1 / (2 * degree P) else 0

@[expose] public def energyTerm (f : G → ℝ) : Sym2 G → ℝ :=
  Sym2.lift ⟨fun x y => (f x - f y) ^ 2, fun x y => by ring⟩

open scoped Classical in
private lemma incident (x : G) (hx : x ∈ Λ) (F : Sym2 G → ℝ) :
    ∑ e ∈ edges P Λ with x ∈ e, F e = ∑ s ∈ steps P, F s(x, x * s) := by
  classical
  have he : (edges P Λ).filter (x ∈ ·) = (steps P).image (fun s => s(x, x * s)) := by
    ext e
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨hm, h⟩
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp h
      obtain ⟨hne, hl⟩ := (step_iff P _ _).mp ((mem_edges P).mp hm).1
      exact ⟨x⁻¹ * y, (mem_steps P).mpr ⟨by simpa [inv_mul_eq_one] using hne, hl⟩, by simp⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨mem_biUnion.mpr ⟨x, hx, mem_image.mpr ⟨s, hs, rfl⟩⟩, by simp⟩
  rw [he, sum_image]
  intro a ha b _ hab
  simpa [(mem_steps P).mp ha |>.1] using hab

private lemma edge_sum (f : G → ℝ) (h : ∀ x ∉ Λ, f x = 0) :
    ∑ e ∈ edges P Λ, energyTerm f e = ∑ x ∈ Λ, ∑ s ∈ steps P, f x * (f x - f (x*s)) := by
  classical
  let d (x : G) : Sym2 G → ℝ := Sym2.lift ⟨fun y z => f x * (2 * f x - f y - f z),
    fun y z => by ring⟩
  have aux (e : Sym2 G) (he : e ∈ edges P Λ) :
      energyTerm f e = ∑ x ∈ Λ, if x ∈ e then d x e else 0 := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy := ((mem_edges P).mp he).1.ne
      have hd (z : G) : (if z ∈ s(x,y) then d z s(x,y) else 0) =
          (if z = x then f x * (f x - f y) else 0) +
          (if z = y then f y * (f y - f x) else 0) := by
        by_cases hx : z = x
        · subst z
          simp only [d, Sym2.lift_mk, Sym2.mem_iff, hxy, true_or, ite_true, ite_false]; ring
        by_cases hy : z = y
        · subst z; simp only [d, Sym2.lift_mk, Sym2.mem_iff, hx, or_true, ite_true, ite_false]; ring
        simp [Sym2.mem_iff, hx, hy]
      simp only [hd, sum_add_distrib, sum_ite_eq', energyTerm, Sym2.lift_mk]
      split_ifs with hx hy hy
      · ring
      · rw [h y hy]; ring
      · rw [h x hx]; ring
      · rw [h x hx, h y hy]; ring
  rw [sum_congr rfl aux, sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_filter, incident P Λ x hx]
  exact sum_congr rfl fun s _ => by simp only [d, Sym2.lift_mk]; ring

private def restrict (f : G → ℝ) : Λ → ℝ := fun x => f x

private def extend (f : Λ → ℝ) (x : G) : ℝ := by
  classical
  exact if hx : x ∈ Λ then f ⟨x, hx⟩ else 0

omit [Group G] in
@[simp] private lemma extend_apply (f : Λ → ℝ) (x : Λ) : extend Λ f x = f x := by
  simp [extend]

omit [Group G] in
private lemma extend_zero (f : Λ → ℝ) (x : G) (hx : x ∉ Λ) : extend Λ f x = 0 := by
  simp [extend, hx]

private lemma apply_killed (f : G → ℝ) (h : ∀ x ∉ Λ, f x = 0) (x : Λ) :
    (killed P Λ *ᵥ restrict Λ f) x =
      f x / 2 + (∑ s ∈ steps P, f (x.val * s)) / (2 * degree P) := by
  classical
  have hstep (y : Λ) : killed P Λ x y * f y = (if y = x then f x / 2 else 0) +
      (if x.val⁻¹ * y.val ∈ steps P then f y / (2 * degree P) else 0) := by
    simp only [mem_steps]
    by_cases he : x = y
    · subst y; simp [killed]; ring
    have hne : x.val⁻¹ * y.val ≠ 1 := by simpa [inv_mul_eq_one, Subtype.val_inj] using he
    have hh : P.wordLength (x.val⁻¹ * y.val) ≠ 0 := mt P.wordLength_eq_zero_iff.mp hne
    simp only [killed, of_apply, he, Ne.symm he, ite_false, and_iff_right hne, zero_add,
      show P.wordLength (x.val⁻¹ * y.val) ≤ 1 ↔ P.wordLength (x.val⁻¹ * y.val) = 1 by omega]
    split <;> ring
  change (∑ y : Λ, killed P Λ x y * f y) = _
  simp only [hstep, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  congr 1
  rw [← sum_filter, ← sum_div]
  congr 1
  rw [← sum_filter_of_ne (p := fun s => x.val * s ∈ Λ) (f := fun s => f (x.val * s))
    (s := steps P) (fun s _ hn => by_contra fun hs => hn (h _ hs))]
  apply sum_bij (fun y _ => x.val⁻¹ * y.val)
  · intro y hy; exact mem_filter.mpr ⟨(mem_filter.mp hy).2, by simp⟩
  · intro y _ z _ he; exact Subtype.ext (mul_left_cancel he)
  · intro s hs
    refine ⟨⟨x.val * s, (mem_filter.mp hs).2⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
    simpa only [inv_mul_cancel_left] using (mem_filter.mp hs).1
  · intro y hy; simp

open scoped Classical in
public theorem killed_energy [Infinite G] (f : G → ℝ) (h : ∀ x ∉ Λ, f x = 0) :
    let u : Λ → ℝ := fun x => f x
    u ⬝ᵥ ((1 - killed P Λ) *ᵥ u) = (∑ e ∈ edges P Λ, energyTerm f e) / (2 * degree P) := by
  classical
  change restrict Λ f ⬝ᵥ ((1 - killed P Λ) *ᵥ restrict Λ f) = _
  rw [sub_mulVec, one_mulVec, edge_sum P Λ f h, sum_div,
    sum_subtype Λ (p := fun x => x ∈ Λ) (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro x _
  rw [Pi.sub_apply, apply_killed P Λ f h, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hp := degree_pos P
  unfold restrict degree at *
  field_simp
  ring

private lemma symmetric : (killed P Λ).IsHermitian := by
  classical
  apply isHermitian_iff_isSymm.mpr
  ext x y
  have hv : P.wordLength (y.val⁻¹ * x.val) = P.wordLength (x.val⁻¹ * y.val) := by
    simpa using P.wordLength_inv (x.val⁻¹ * y.val)
  simp only [transpose_apply, killed, of_apply, hv, eq_comm (a := y) (b := x)]

private lemma nonneg (x y : Λ) : 0 ≤ killed P Λ x y := by
  unfold killed degree
  simp only [of_apply]
  split_ifs <;> positivity

private lemma row_sum (x : Λ) : ∑ y, killed P Λ x y ≤ 1 := by
  classical
  let f : G → ℝ := extend Λ (fun _ => 1)
  have h : restrict Λ f = fun _ => 1 := funext fun y => extend_apply Λ (fun _ => 1) y
  have hs := apply_killed P Λ f (extend_zero Λ _) x
  rw [h, mulVec, dotProduct] at hs
  simp only [mul_one] at hs
  rw [hs, show f x = 1 from extend_apply Λ (fun _ => 1) x]
  have hb : (∑ s ∈ steps P, f (x.val * s)) ≤ degree P := by
    simpa [degree] using sum_le_card_nsmul (steps P) (fun s => f (x.val * s)) 1
      (fun s _ => by simp only [f, extend]; split <;> norm_num)
  have hk : 0 ≤ degree P := Nat.cast_nonneg _
  rcases hk.eq_or_lt with he | he
  · rw [← he]; norm_num
  · have ht := (div_le_iff₀ (by positivity : 0 < 2 * degree P)).mpr
      (show (∑ s ∈ steps P, f (x.val*s)) ≤ 1 / 2 * (2 * degree P) by linarith)
    linarith

private lemma mass (f : Λ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x, (killed P Λ *ᵥ f) x ≤ ∑ x, f x := by
  simp only [mulVec, dotProduct]
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  rw [← sum_mul]
  have h := (symmetric P Λ).isSymm
  simp_rw [fun x => h.apply y x]
  exact mul_le_of_le_one_left (hf _) (row_sum P Λ _)

-- Jensen for the non-lazy step makes the lazy step a positive contraction.
private lemma contraction (f : Λ → ℝ) :
    (killed P Λ *ᵥ f) ⬝ᵥ (killed P Λ *ᵥ f) ≤ f ⬝ᵥ (killed P Λ *ᵥ f) := by
  classical
  let B := killed P Λ
  let g := B *ᵥ f
  let q := fun x => (f x)^2
  have aux (x : Λ) : 2 * (g x * g x - f x * g x) ≤ (B *ᵥ q) x - q x := by
    let a := 2 * g x - f x
    have hb (y : Λ) : (if y = x then (1 : ℝ) else 0) * (f y - a)^2 ≤
        2 * B x y * (f y - a)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      by_cases h : y = x
      · subst y; simp [B, killed]
      · rw [ite_eq_right h]; exact mul_nonneg (by norm_num) (nonneg P Λ x y)
    have h := sum_le_sum (s := univ) (fun y _ => hb y)
    have he (y : Λ) : 2 * B x y * (f y - a)^2 =
        2 * (B x y * q y) - 4 * a * (B x y * f y) + 2 * a^2 * B x y := by
      unfold q; ring
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, he, sum_add_distrib,
      sum_sub_distrib, ← mul_sum] at h
    change (f x - a)^2 ≤ 2 * (B *ᵥ q) x - 4 * a * g x + 2 * a^2 * ∑ y, B x y at h
    have hh := mul_le_mul_of_nonneg_left (row_sum P Λ x) (show 0 ≤ 2 * a ^ 2 by positivity)
    change 2 * a^2 * ∑ y, B x y ≤ _ at hh
    unfold a at h hh
    change _ ≤ _ - (f x)^2
    linarith
  have ht := sum_le_sum (s := univ) (fun x _ => aux x)
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib] at ht
  change ∑ x, g x * g x ≤ ∑ x, f x * g x
  have hm : ∑ x, (B *ᵥ q) x ≤ ∑ x, q x := mass P Λ q fun _ => sq_nonneg _
  linarith

private def cost (f : G → ℝ) := ∑ e ∈ edges P Λ, energyTerm f e

private lemma cost_nonneg (f : G → ℝ) : 0 ≤ cost P Λ f := by
  apply sum_nonneg
  intro e _
  induction e using Sym2.inductionOn with
  | _ x y => exact sq_nonneg (f x - f y)

-- Each unoriented bond occurs at most twice in a sum over starts of a fixed step.
private lemma one_jump (f : G → ℝ) (h : ∀ x ∉ Λ, f x = 0) (A : Finset G) (s : G)
    (hs : P.wordLength s ≤ 1) :
    ∑ x ∈ A, (f x - f (x*s)) ^ 2 ≤ 2 * cost P Λ f := by
  classical
  let d (x : G) := (f x - f (x*s)) ^ 2
  let e (x : G) := s(x, x*s)
  let T := A.filter (fun x => d x ≠ 0)
  have hm (x) (hx : x ∈ T) : e x ∈ edges P Λ := by
    have hn := (mem_filter.mp hx).2
    apply (mem_edges P).mpr
    rw [step_iff]
    refine ⟨⟨fun he => hn (by unfold d; rw [← he]; simp), by simpa⟩, ?_⟩
    by_contra! hh
    exact hn (by simp [d, h _ hh.1, h _ hh.2])
  change ∑ x ∈ A, d x ≤ _
  rw [← sum_filter_ne_zero, ← sum_fiberwise_of_maps_to hm d, cost, mul_sum]
  refine sum_le_sum fun b _ => ?_
  have hc : (T.filter (fun x => e x = b)).card ≤ 2 := by
    apply (card_le_card (t := b.toFinset) ?_).trans (by rw [Sym2.card_toFinset]; split <;> simp)
    intro x hx
    rw [← (mem_filter.mp hx).2]
    simp [e]
  have he : 0 ≤ energyTerm f b := by
    induction b using Sym2.inductionOn with
    | _ x y => exact sq_nonneg (f x - f y)
  apply (sum_le_card_nsmul _ _ (energyTerm f b) (fun x hx => ?_)).trans
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) he
  · rw [← (mem_filter.mp hx).2]; exact le_rfl

private lemma jumps (f : G → ℝ) (h : ∀ x ∉ Λ, f x = 0) (A : Finset G) (s : G) :
    ∑ x ∈ A, (f x - f (x*s)) ^ 2 ≤ (P.wordLength s : ℝ) ^ 2 * (2 * cost P Λ f) := by
  classical
  obtain ⟨w, hw, rfl⟩ := P.exists_isGeodesic s
  rw [hw.eq]
  clear hw
  induction w generalizing A with
  | nil => simp
  | cons a w ih =>
    let b := P.wordProd [a]
    let g := P.wordProd w
    let u (x : G) := f x - f (x*b)
    let v (x : G) := f (x*b) - f (x*b*g)
    let n : ℝ := w.length
    let E := 2 * cost P Λ f
    have hu : ∑ x ∈ A, u x ^ 2 ≤ E := one_jump P Λ f h A b (P.wordLength_wordProd_le [a])
    have hv : ∑ x ∈ A, v x ^ 2 ≤ n^2 * E := by
      have hh := ih (A.image (· * b))
      rw [sum_image (mul_left_injective b).injOn] at hh
      exact hh
    have hn : 0 ≤ n := Nat.cast_nonneg _
    have he : 0 ≤ E := mul_nonneg (by norm_num) (cost_nonneg P Λ f)
    have huv := (sum_mul_sq_le_sq_mul_sq A u v).trans
      (mul_le_mul hu hv (sum_nonneg fun _ _ => sq_nonneg _) he)
    have ht : ∑ x ∈ A, u x * v x ≤ n * E := by
      apply le_of_sq_le_sq _ (by positivity)
      exact huv.trans_eq (by ring)
    rw [List.length_cons, Nat.cast_add, Nat.cast_one,
      show a :: w = [a] ++ w from rfl, P.wordProd_append]
    have eq (x : G) : (f x - f (x * (b * g)))^2 = u x ^ 2 + 2 * (u x * v x) + v x ^ 2 := by
      unfold u v; rw [mul_assoc x]; ring
    change (∑ x ∈ A, (f x - f (x * (b * g)))^2) ≤ (n + 1)^2 * E
    simp only [eq, sum_add_distrib, ← mul_sum]
    linarith

open scoped Classical in
private theorem killed_bounds [Infinite G] :
    (killed P Λ).PosSemidef ∧ (1 - killed P Λ).PosDef := by
  classical
  refine ⟨posSemidef_iff_dotProduct_mulVec.mpr ⟨symmetric P Λ, fun f => ?_⟩,
    posDef_iff_dotProduct_mulVec.mpr ⟨isHermitian_one.sub (symmetric P Λ), fun f hf => ?_⟩⟩
  · rw [star_trivial]
    exact (sum_nonneg fun _ _ => mul_self_nonneg _).trans (contraction P Λ f)
  · let g := extend Λ f
    have he : restrict Λ g = f := funext (extend_apply Λ f)
    have hcost := killed_energy P Λ g (extend_zero Λ f)
    change restrict Λ g ⬝ᵥ ((1 - killed P Λ) *ᵥ restrict Λ g) = _ at hcost
    rw [star_trivial, ← he, hcost]
    refine div_pos ?_ (mul_pos (by norm_num) (degree_pos P))
    by_contra! hn
    apply hf
    funext x
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset Λ
    have hh := jumps P Λ g (extend_zero Λ f) {x.val} (x.val⁻¹ * y)
    have hh' := hh.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hn))
    simp only [sum_singleton, mul_inv_cancel_left, g, extend_apply, extend_zero Λ f y hy,
      sub_zero] at hh'
    change f x = 0
    nlinarith only [hh']

-- Average translates over a word ball. Only the correlation term costs mass; all
-- translates together contribute at most the square of the total mass.
private theorem nash [Infinite G] (r : ℕ) (f : Λ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hm : (∑ x, f x) ≤ 1) :
    f ⬝ᵥ f ≤ 2 / (P.growth r : ℝ) + 4 * degree P * (r : ℝ)^2 *
      (f ⬝ᵥ f - (killed P Λ *ᵥ f) ⬝ᵥ (killed P Λ *ᵥ f)) := by
  classical
  let g := extend Λ f
  have hgz := extend_zero Λ f
  have hg (x) : 0 ≤ g x := by
    unfold g extend
    split
    · exact hf _
    · exact le_rfl
  have hsq : (∑ x ∈ Λ, g x ^ 2) = f ⬝ᵥ f := by
    rw [sum_subtype Λ (F := (inferInstance : Fintype Λ)) (fun _ => Iff.rfl)]
    simp only [g, extend_apply, sq, dotProduct]
  have hl : (∑ x ∈ Λ, g x) ≤ 1 := by
    rw [sum_subtype Λ (F := (inferInstance : Fintype Λ)) (fun _ => Iff.rfl)]
    simpa only [g, extend_apply] using hm
  have hc (x : G) : ∑ s ∈ ball P r, g (x*s) ≤ 1 := by
    rw [← sum_image (mul_right_injective x).injOn]
    apply le_trans _ hl
    rw [← sum_filter_of_ne (p := fun y => y ∈ Λ) (fun y _ hy =>
      by_contra fun h => hy (hgz _ h))]
    exact sum_le_sum_of_subset_of_nonneg (fun y hy => (mem_filter.mp hy).2) (fun y _ _ => hg y)
  have hcorr : (∑ s ∈ ball P r, ∑ x ∈ Λ, g x * g (x*s)) ≤ 1 := by
    rw [sum_comm]
    apply le_trans _ hl
    exact sum_le_sum fun x _ => by rw [← mul_sum]; exact mul_le_of_le_one_right (hg x) (hc x)
  let T := (r : ℝ)^2 * (2 * cost P Λ g)
  have hb (s) (hs : s ∈ ball P r) : f ⬝ᵥ f - 2 * (∑ x ∈ Λ, g x * g (x*s)) ≤ T := by
    rw [← hsq, mul_sum, ← sum_sub_distrib]
    apply le_trans _ ((jumps P Λ g hgz Λ s).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr ((mem_ball P).mp hs)) 2) (mul_nonneg (by norm_num) (cost_nonneg P Λ g))))
    exact sum_le_sum fun x _ => by nlinarith [sq_nonneg (g (x*s))]
  have htotal := sum_le_card_nsmul _ _ _ hb
  rw [sum_sub_distrib, sum_const, ← mul_sum, nsmul_eq_mul, nsmul_eq_mul, card_ball] at htotal
  have hv : 0 < (P.growth r : ℝ) := by
    exact_mod_cast P.growth_pos_of_finite P.finite_wordLength_le r
  have hk := degree_pos P
  have he : restrict Λ g = f := funext (extend_apply Λ f)
  have hcost := killed_energy P Λ g hgz
  change restrict Λ g ⬝ᵥ ((1 - killed P Λ) *ᵥ restrict Λ g) = cost P Λ g / _ at hcost
  rw [he, sub_mulVec, one_mulVec, dotProduct_sub, eq_div_iff (by positivity)] at hcost
  calc
    _ ≤ 2 / (P.growth r : ℝ) + T := by
      rw [← sub_le_iff_le_add, le_div_iff₀ hv]
      linarith
    _ ≤ _ := by
      apply add_le_add le_rfl
      unfold T
      rw [← hcost]
      apply le_trans (le_of_eq (show _ = 4 * degree P * (r : ℝ)^2 *
        (f ⬝ᵥ f - f ⬝ᵥ (killed P Λ *ᵥ f)) by ring))
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left (contraction P Λ f) _) (by positivity)

-- On the time interval [T,2T), summing a one-step bound telescopes the energy term.
private lemma decay_step {u : ℕ → ℝ} (ha : Antitone u) (hn : ∀ j, 0 ≤ u j)
    {T : ℕ} (ht : 0 < T) {B : ℝ} (hb : 0 < B) (n : ℕ)
    (h : ∀ j, u j ≤ 1 / (2 * B ^ (n + 1)) + T / (2 * B) * (u j - u (j + 1)))
    (hu : u T ≤ 1 / B ^ n) : u (T * 4) ≤ 1 / B ^ (n + 1) := by
  have hh := sum_le_sum (s := range T) fun j hj =>
    (ha (show T+j ≤ T*4 by have := mem_range.mp hj; omega)).trans (h (T+j))
  rw [sum_const, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul,
    ← mul_sum] at hh
  simp_rw [Nat.add_assoc T _ 1] at hh
  rw [sum_range_sub' (fun j => u (T+j)), add_zero] at hh
  have h' := hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (show u T - u (T+T) ≤ 1 / B^n by linarith [hn (T+T)]) (by positivity)))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (T : ℝ))
  apply h'.trans_eq
  rw [pow_succ]; field_simp; ring

private lemma decay (u : ℕ → ℝ) (ha : Antitone u) (hn : ∀ j, 0 ≤ u j) (h0 : u 0 ≤ 1)
    (L : ℕ) (hl : 0 < L) (h : ∀ n j : ℕ, u j ≤ 1 / (2 * ((4:ℝ)^8)^(n+1)) +
      ((L * 4^n : ℕ) : ℝ) / (2 * 4^8) * (u j - u (j+1))) (j : ℕ) :
    u j ≤ (4 * (L : ℝ))^8 / (j+1 : ℝ)^8 := by
  have hu (n : ℕ) : u (L * 4^n) ≤ 1 / ((4:ℝ)^8)^n := by
    induction n with
    | zero => simpa using (ha (Nat.zero_le L)).trans h0
    | succ n ih =>
      rw [pow_succ 4 n, ← mul_assoc]
      exact decay_step ha hn (by positivity) (by positivity) n (h n) ih
  by_cases hj : j < L
  · apply ((ha (Nat.zero_le _)).trans h0).trans
    rw [one_le_div (by positivity)]
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast (show j+1 ≤ 4 * L by omega)
  let n := Nat.log 4 (j / L)
  have hne : j / L ≠ 0 :=
    Nat.ne_of_gt ((Nat.le_div_iff_mul_le hl).mpr (by simpa using not_lt.mp hj))
  have hlo : L * 4 ^ n ≤ j := (Nat.mul_le_mul_left L (Nat.pow_log_le_self _ hne)).trans
    (Nat.mul_div_le j L)
  have hhi : j < 4 ^ (n+1) * L :=
    (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_pow_succ_log_self (by decide) _)
  apply ((ha hlo).trans (hu n)).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_mul 4 8 n,
    Nat.mul_comm 8 n, pow_mul, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hm : j + 1 ≤ 4 * L * 4^n := by
    simpa [pow_succ, mul_comm, mul_assoc, mul_left_comm] using Nat.succ_le_of_lt hhi
  exact_mod_cast hm

open scoped Classical in
private lemma pow_nonneg' (n : ℕ) (x y : Λ) : 0 ≤ (killed P Λ ^ n) x y := by
  classical
  induction n generalizing x with
  | zero => simp only [pow_zero, Matrix.one_apply]; split <;> simp
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact sum_nonneg fun z _ => mul_nonneg (nonneg P Λ _ _) (ih _)

open scoped Classical in
private theorem heat_bound [Infinite G] (h : ¬ sparse P) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Finset G) (x : D) (j : ℕ),
      (killed P D ^ (2 * j)) x x ≤ C / (j + 1 : ℝ) ^ 8 := by
  classical
  obtain ⟨r, hr⟩ := eventually_atTop.mp (not_frequently.mp h)
  let R := r + 4
  obtain ⟨L, hl⟩ := exists_nat_gt (2 * (4:ℝ)^8 * (4 * degree P * R^2))
  have hk := degree_pos P
  have hl' : 0 < L := by exact_mod_cast (show (0:ℝ) < L from lt_trans (by positivity) hl)
  refine ⟨(4 * (L:ℝ))^8, by positivity, ?_⟩
  intro D x
  let B := killed P D
  let v := fun n : ℕ => (B^n).col x
  let u := fun n => v n ⬝ᵥ v n
  have hv (n : ℕ) : v (n+1) = B *ᵥ v n := by
    ext y
    simp only [v, pow_succ', col_apply, mulVec, dotProduct, Matrix.mul_apply]
  have he (n : ℕ) : (B ^ (2 * n)) x x = u n := by
    rw [two_mul, pow_add, Matrix.mul_apply]
    change (∑ y, (B ^ n) x y * (B ^ n) y x) = ∑ y, (B ^ n) y x * (B ^ n) y x
    exact sum_congr rfl fun y _ => by rw [((symmetric P D).pow n).isSymm.apply y x]
  have hn (n) : 0 ≤ u n := (he n) ▸ pow_nonneg' P D _ _ _
  have ha : Antitone u := by
    apply antitone_nat_of_succ_le
    intro n
    unfold u
    rw [hv]
    apply (contraction P D (v n)).trans
    have hq := (killed_bounds P D).2.posSemidef.dotProduct_mulVec_nonneg (v n)
    rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub] at hq
    exact sub_nonneg.mp hq
  have hm (n) : ∑ y, v n y ≤ 1 := by
    induction n with
    | zero => simp [v, Matrix.one_apply]
    | succ n ih => rw [hv]; exact (mass P D _ (fun y => pow_nonneg' P D n y x)).trans ih
  intro j
  rw [show (killed P D ^ (2*j)) x x = u j from he j]
  refine decay u ha hn (by rw [← he]; simp) L hl' ?_ j
  intro n k
  let m := R * 2^n
  have hx := nash P D m (v k) (fun y => pow_nonneg' P D k y x) (hm k)
  rw [← show v (k+1) = killed P D *ᵥ v k from hv k] at hx
  apply hx.trans
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (ha (Nat.le_succ k))))
  · have hm' : r ≤ m := (show r ≤ R by unfold R; omega).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
    have hg : m^16 ≤ P.growth m := (not_le.mp (hr m hm')).le
    have hv' : 0 < (P.growth m : ℝ) := by
      exact_mod_cast P.growth_pos_of_finite P.finite_wordLength_le m
    rw [div_le_div_iff₀ hv' (by positivity), one_mul]
    have hc : 2 * (2 * ((4:ℕ)^8)^(n+1)) ≤ m^16 := by
      unfold m
      rw [mul_pow, pow_succ ((4:ℕ)^8) n, ← pow_mul 2 n 16, Nat.mul_comm n 16, pow_mul 2 16 n]
      have hR : 4 ≤ R := by unfold R; omega
      have hbase : 2 * (2 * 4^8) ≤ R^16 :=
        le_trans (by decide : 2 * (2 * 4^8) ≤ (4:ℕ)^16) (Nat.pow_le_pow_left hR _)
      rw [show (2:ℕ)^16 = 4^8 by decide]
      calc
        _ = 2 * (2 * 4^8) * (4^8)^n := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hbase
    exact_mod_cast hc.trans hg
  · rw [le_div_iff₀ (by positivity)]
    unfold m
    push_cast
    rw [mul_pow, ← pow_mul 2 n 2, Nat.mul_comm n 2, pow_mul, show (2:ℝ)^2 = 4 by norm_num]
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right hl.le (by positivity : (0:ℝ) ≤ 4^n))

open scoped Classical in
@[expose] public def block (j : ℕ) := killed P Λ ^ (2 * j) * (1 + killed P Λ)

open scoped Classical in
@[expose] public def green := (1 - killed P Λ)⁻¹

open scoped Classical in
public lemma green_inv [Infinite G] : (green P Λ)⁻¹ = 1 - killed P Λ :=
  Matrix.nonsing_inv_nonsing_inv _ (killed_bounds P Λ).2.det_pos.ne'.isUnit

open scoped Classical in
private lemma support_pow (j : ℕ) (x y : Λ) (h : j < P.wordLength (x.val⁻¹ * y.val)) :
    (killed P Λ ^ j) x y = 0 := by
  classical
  induction j generalizing x with
  | zero =>
    have hn : x ≠ y := by rintro rfl; simp at h
    simp [hn]
  | succ j ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine sum_eq_zero fun z _ => ?_
    by_cases hs : P.wordLength (x.val⁻¹ * z.val) ≤ 1
    · have hl := P.wordLength_mul_le (x.val⁻¹ * z.val) (z.val⁻¹ * y.val)
      rw [mul_assoc, mul_inv_cancel_left] at hl
      rw [ih z (by omega), mul_zero]
    · have hn : x ≠ z := by rintro rfl; simp at hs
      simp only [killed, of_apply, hn, ite_false, show P.wordLength (x.val⁻¹ * z.val) ≠ 1 by omega,
        zero_mul]

open scoped Classical in
private lemma split_green [Infinite G] (n : ℕ) :
    (∑ j ∈ range n, block P Λ j) + killed P Λ ^ n * green P Λ * killed P Λ ^ n = green P Λ := by
  classical
  let B := killed P Λ
  let W := green P Λ
  have hu := (killed_bounds P Λ).2.det_pos.ne'.isUnit
  have hl : B * W = W - 1 := by
    have h : (1 - B) * W = 1 := mul_nonsing_inv _ hu
    rw [sub_mul, one_mul] at h
    exact eq_sub_iff_add_eq.mpr (by rw [← h, add_sub_cancel])
  have hr : W * B = W - 1 := by
    have h : W * (1 - B) = 1 := nonsing_inv_mul _ hu
    rw [mul_sub, mul_one] at h
    exact eq_sub_iff_add_eq.mpr (by rw [← h, add_sub_cancel])
  have hrec (i : ℕ) : block P Λ i + B^(i+1) * W * B^(i+1) = B^i * W * B^i := by
    have he : block P Λ i = B^i * (1 + B) * B^i := by
      change B ^ (2*i) * (1 + B) = _
      rw [two_mul, pow_add, mul_assoc, mul_assoc]
      exact congrArg (B^i * ·) (((Commute.one_right B).add_right (Commute.refl B)).pow_left i).eq
    rw [he, pow_succ, show B^i * B * W * (B^i * B) = B^i * (B * W * B) * B^i by
      simp only [mul_assoc]
      rw [((Commute.refl B).pow_left i).eq]]
    rw [← add_mul, ← mul_add, hl, sub_mul, one_mul, hr, show 1 + B + (W - 1 - B) = W by abel]
  change _ + B ^ n * W * B ^ n = W
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, add_assoc, hrec, ih]

open scoped Classical in
private lemma pow_zero_limit {C : ℝ}
    (h : ∀ x : Λ, ∀ j : ℕ, (killed P Λ ^ (2*j)) x x ≤ C / (j + 1 : ℝ)^8) (x y : Λ) :
    Tendsto (fun n : ℕ => (killed P Λ ^ n) x y) atTop (𝓝 0) := by
  classical
  let B := killed P Λ
  have ht : Tendsto (fun n : ℕ => C / (n + 1 : ℝ)^8) atTop (𝓝 0) := by
    have hs := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 8))
    simpa only [Nat.cast_add, Nat.cast_one, ← mul_div_assoc, mul_one] using
      (hs.mul_left C).tendsto_atTop_zero
  have hb := ht.sqrt
  rw [Real.sqrt_zero] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun n => pow_nonneg' P Λ n x y)
  intro n
  apply Real.le_sqrt_of_sq_le
  have he := h x n
  rw [two_mul, pow_add, Matrix.mul_apply] at he
  have hh := single_le_sum (f := fun z => (B^n) x z * (B^n) z x)
    (fun z _ => mul_nonneg (pow_nonneg' P Λ n x z) (pow_nonneg' P Λ n z x)) (mem_univ y)
  have hxy : (B^n) y x = (B^n) x y := ((symmetric P Λ).pow n).isSymm.apply x y
  rw [hxy] at hh
  rw [sq]
  exact hh.trans he

public theorem green_bounds [Infinite G] (h : ¬ sparse P) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ D : Finset G,
      (green P D).PosDef ∧ (∀ x, green P D x x ≤ M) ∧
      (∀ j, (block P D j).PosSemidef ∧ (∀ x y, 0 ≤ block P D j x y) ∧
        (∀ x y : D, 2 * j + 1 < P.wordLength (x.val⁻¹ * y.val) → block P D j x y = 0) ∧
        (∀ x, block P D j x x ≤ C / (j + 1 : ℝ) ^ 8)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∃ R : Matrix D D ℝ, R.PosSemidef ∧ (∀ x, R x x ≤ ε) ∧
        (∑ j ∈ range N, block P D j) + R = green P D := by
  classical
  obtain ⟨C, hc, hh⟩ := heat_bound P h
  let f := fun j : ℕ => 2*C / (j + 1 : ℝ)^8
  have hf : Summable f := by
    have ht := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 8))
    simpa only [f, Nat.cast_add, Nat.cast_one, ← mul_div_assoc, mul_one] using ht.mul_left (2*C)
  have hn (j) : 0 ≤ f j := by unfold f; positivity
  have hsum : 0 ≤ ∑' j, f j := tsum_nonneg hn
  refine ⟨2*C, (∑' j, f j) + 1, by positivity, by linarith, ?_⟩
  intro D
  let B := killed P D
  let W := green P D
  obtain ⟨hp, hd⟩ := killed_bounds P D
  have hw : W.PosDef := hd.inv
  let rem := fun n : ℕ => B^n * W * B^n
  have hr (ε : ℝ) (he : 0 < ε) : ∃ n, ∀ x : D, rem n x x ≤ ε := by
    suffices ∀ᶠ n in atTop, ∀ x : D, rem n x x ≤ ε from this.exists
    apply eventually_all.mpr
    intro x
    have ht : Tendsto (fun n : ℕ => rem n x x) atTop (𝓝 0) := by
      have hz := pow_zero_limit P D (hh D)
      have ht (y : D) : Tendsto (fun n : ℕ => (B^n * W) x y) atTop (𝓝 0) := by
        simp only [Matrix.mul_apply]
        simpa using tendsto_finsetSum univ (fun z _ => (hz x z).mul_const (W z y))
      have hg := tendsto_finsetSum univ (fun z _ => (ht z).mul (hz z x))
      simpa only [rem, Matrix.mul_apply, zero_mul, sum_const_zero, B] using hg
    exact (ht.eventually (gt_mem_nhds he)).mono fun n h' => h'.le
  have hb (j : ℕ) : block P D j = B^(2*j) + B^(2*j+1) := by rw [block, mul_add, mul_one, pow_succ]
  have hdiag (j : ℕ) (x : D) : block P D j x x ≤ f j := by
    have hq := hd.posSemidef.mul_mul_conjTranspose_same (B^j)
    rw [(hp.isHermitian.pow j).eq] at hq
    have hid : B^j * (1-B) * B^j = B^(2*j) - B^(2*j+1) := by
      rw [mul_sub, mul_one, sub_mul, mul_assoc (B^j) B, ← pow_succ', ← pow_add, ← pow_add,
        two_mul, Nat.add_assoc]
    rw [hid] at hq
    have ht : 0 ≤ (B^(2*j)) x x - (B^(2*j+1)) x x := hq.diag_nonneg
    rw [hb, Matrix.add_apply]
    have hu : (B^(2*j)) x x ≤ C / (j + 1 : ℝ)^8 := hh D x j
    unfold f
    rw [mul_div_assoc]
    linarith
  refine ⟨hw, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨n, hn'⟩ := hr 1 zero_lt_one
    have ht : (∑ j ∈ range n, block P D j x x) + rem n x x = green P D x x := by
      simpa only [Matrix.add_apply, Matrix.sum_apply, rem, W, B] using
        congrArg (fun M : Matrix D D ℝ => M x x) (split_green P D n)
    rw [← ht]
    exact add_le_add ((sum_le_sum fun j _ => hdiag j x).trans
      (hf.sum_le_tsum _ (fun j _ => hn j))) (hn' x)
  · intro j
    refine ⟨?_, ?_, ?_, hdiag j⟩
    · rw [hb]; exact (hp.pow _).add (hp.pow _)
    · intro x y; rw [hb, Matrix.add_apply]
      exact add_nonneg (pow_nonneg' P D _ _ _) (pow_nonneg' P D _ _ _)
    · intro x y hy
      rw [hb, Matrix.add_apply, show (B^(2*j)) x y = 0 from support_pow P D _ x y (by omega),
        show (B^(2*j+1)) x y = 0 from support_pow P D _ x y hy, add_zero]
  · intro ε he
    obtain ⟨n, hn'⟩ := hr ε he
    refine ⟨n, rem n, ?_, hn', split_green P D n⟩
    have hq := hw.posSemidef.mul_mul_conjTranspose_same (B^n)
    rw [(hp.isHermitian.pow n).eq] at hq
    exact hq

end MathlibExt.Probability.CayleyBonds
