/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.ReluLinearRegions
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Exponential-in-depth lower bound on ReLU linear regions

For positive input dimension and at least one hidden ReLU layer, each at least as wide as
the input, `exists_relu_linear_regions_ge` gives a lower bound on the number of maximal
connected open regions of constant hidden activation pattern attainable with an affine
scalar readout.

In the construction, each intermediate layer folds each decoded coordinate separately.
A linear map of its outputs recovers the whole open unit cube on each branch. The final
layer uses the lower coefficients of monic polynomials as coordinates: evaluating at fixed
points gives affine tests, and placing roots between successive points prescribes the
changes of sign.
-/

namespace Cslib.MachineLearning.DepthSeparationPieces

open Cslib.MachineLearning.Backpropagation
open Finset Filter Topology

private abbrev Vec (n : ℕ) := Fin n → ℝ
private abbrev Cube (n : ℕ) := {z : Vec n // ∀ i, z i ∈ Set.Ioo (0 : ℝ) 1}

section LastLayer

open Polynomial

variable {m : ℕ}

/-- The monic polynomial with one factor `X - (i + 3/2)` for each `i ∈ s`, multiplied by
`X ^ (n - s.card)` with truncated subtraction. For `s.card ≤ n` this pads the degree to `n`
without adding any root between positive evaluation points. -/
private noncomputable def samplePoly (n : ℕ) (s : Finset (Fin m)) : ℝ[X] :=
  (∏ i ∈ s, (X - C ((i.val : ℝ) + 3 / 2))) * X ^ (n - s.card)

private theorem samplePoly_sign (n : ℕ) (s : Finset (Fin m)) (j : Fin m) :
    let p := samplePoly n s
    let x := (j.val : ℝ) + 1
    (j ∈ s → p.eval x * p.eval (x + 1) < 0) ∧
    (j ∉ s → 0 < p.eval x * p.eval (x + 1)) := by
  intro p x
  let f (i : Fin m) := (x - ((i.val : ℝ) + 3 / 2)) * (x + 1 - ((i.val : ℝ) + 3 / 2))
  have hf (i : Fin m) (hi : i ≠ j) : 0 < f i := by
    unfold f x
    rcases lt_or_gt_of_ne hi with h | h
    · have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
      exact mul_pos (by linarith) (by linarith)
    · have h' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (show j.val + 1 ≤ i.val from h)
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hj : f j < 0 := by
    unfold f x
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have e : p.eval x * p.eval (x + 1) =
      (∏ i ∈ s, f i) * (x ^ (n - s.card) * (x + 1) ^ (n - s.card)) := by
    simp only [p, samplePoly, eval_mul, eval_prod, eval_sub, eval_X, eval_C, eval_pow,
      f, prod_mul_distrib]
    ring
  have hx : 0 < x := by unfold x; positivity
  rw [e]
  constructor
  · intro h
    rw [← mul_prod_erase s f h]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hj
      (prod_pos fun i hi => hf i (mem_erase.mp hi).1)) (by positivity)
  · intro h
    exact mul_pos (prod_pos fun i hi => hf i (by rintro rfl; contradiction)) (by positivity)

private theorem samplePoly_ne_zero (n : ℕ) (s : Finset (Fin m)) (j : Fin m) :
    (samplePoly n s).eval (j.val + 1 : ℝ) ≠ 0 := by
  obtain ⟨ha, hb⟩ := samplePoly_sign n s j
  intro he
  by_cases h : j ∈ s
  · simpa [he] using ha h
  · simpa [he] using hb h

-- One extra sign, at m + 1, is always positive and needs no neuron.
private theorem samplePoly_injective (n : ℕ) {s t : Finset (Fin m)}
    (h : ∀ j : Fin m, 0 < (samplePoly n s).eval (j.val + 1 : ℝ) ↔
      0 < (samplePoly n t).eval (j.val + 1 : ℝ)) : s = t := by
  have last (u : Finset (Fin m)) : 0 < (samplePoly n u).eval (m + 1 : ℝ) := by
    simp only [samplePoly, eval_mul, eval_prod, eval_sub, eval_X, eval_C, eval_pow]
    refine mul_pos (prod_pos fun i _ => ?_) (by positivity)
    have hi : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
    linarith
  ext j
  have hn : 0 < (samplePoly n s).eval ((j.val : ℝ) + 1 + 1) ↔
      0 < (samplePoly n t).eval ((j.val : ℝ) + 1 + 1) := by
    by_cases hj : j.val + 1 < m
    · simpa using h ⟨j.val + 1, hj⟩
    · have he : (j.val : ℝ) + 1 = m := by exact_mod_cast (show j.val + 1 = m by omega)
      rw [he]
      exact iff_of_true (last s) (last t)
  obtain ⟨hs, hs'⟩ := samplePoly_sign n s j
  obtain ⟨ht, ht'⟩ := samplePoly_sign n t j
  have he := h j
  have incompatible {a b c d : ℝ} (hac : 0 < a ↔ 0 < c) (hbd : 0 < b ↔ 0 < d)
      (hab : a * b < 0) (hcd : 0 < c * d) : False := by
    rcases mul_neg_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      rcases mul_pos_iff.mp hcd with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · exact hb.not_gt (hbd.mpr hd)
    · exact hc.not_gt (hac.mp ha)
    · exact ha.not_gt (hac.mpr hc)
    · exact hd.not_gt (hbd.mp hb)
  constructor
  · intro hjs
    by_contra hjt
    exact incompatible he hn (hs hjs) (ht' hjt)
  · intro hjt
    by_contra hjs
    exact incompatible he.symm hn.symm (ht hjt) (hs' hjs)

-- Translate and scale the coefficient vectors of this finite family into the open cube.
private theorem final_tests (n m : ℕ) :
    ∃ (q : Fin m → Vec n →ₗ[ℝ] ℝ) (b : Vec m)
      (z : Fin (∑ j ∈ range (n + 1), m.choose j) → Cube n),
      (∀ i j, q j (z i).val + b j ≠ 0) ∧
      ∀ i k, (∀ j, 0 < q j (z i).val + b j ↔ 0 < q j (z k).val + b j) → i = k := by
  let T := (range (n + 1)).biUnion fun j => powersetCard j (univ : Finset (Fin m))
  have hT : Fintype.card T = ∑ j ∈ range (n + 1), m.choose j := by
    unfold T
    rw [Fintype.card_coe, card_biUnion
      ((univ : Finset (Fin m)).pairwise_disjoint_powersetCard.set_pairwise _)]
    simp [card_powersetCard]
  let e := (Fintype.equivFinOfCardEq hT).symm
  let c (s : T) (i : Fin n) := (samplePoly n s.val).coeff i.val
  let A := ‖c‖ + 1
  have ha : 0 < A := by unfold A; positivity
  let z (s : T) : Cube n := ⟨fun i => (c s i + A) / (2 * A), by
    intro i
    have hi := (norm_le_pi_norm (c s) i).trans (norm_le_pi_norm c s)
    rw [Real.norm_eq_abs] at hi
    obtain ⟨hl, hu⟩ := abs_le.mp hi
    exact ⟨div_pos (by unfold A; linarith) (by positivity),
      (div_lt_one (by positivity)).mpr (by unfold A; linarith)⟩⟩
  let x (j : Fin m) : ℝ := j.val + 1
  let q (j : Fin m) : Vec n →ₗ[ℝ] ℝ :=
    ∑ i : Fin n, (2 * A * x j ^ i.val) • (LinearMap.proj i : Vec n →ₗ[ℝ] ℝ)
  let b (j : Fin m) := x j ^ n - ∑ i : Fin n, A * x j ^ i.val
  have ev (s : T) (j : Fin m) : q j (z s).val + b j = (samplePoly n s.val).eval (x j) := by
    obtain ⟨k, hk, hsk⟩ := mem_biUnion.mp s.property
    have hs : s.val.card ≤ n := (mem_powersetCard.mp hsk).2.trans_le
      (Nat.lt_succ_iff.mp (mem_range.mp hk))
    have hm := monic_prod_X_sub_C (fun i : Fin m => (i.val : ℝ) + 3 / 2) s.val
    have hd : (samplePoly n s.val).natDegree = n := by
      rw [samplePoly, natDegree_mul_X_pow _ hm.ne_zero, natDegree_finsetProd_X_sub_C_eq_card,
        Nat.add_sub_of_le hs]
    have hm' : (samplePoly n s.val).Monic := hm.mul (monic_X_pow _)
    have hc := hm'.coeff_natDegree
    rw [hd] at hc
    rw [eval_eq_sum_range, hd, sum_range_succ, hc, one_mul,
      ← Fin.sum_univ_eq_sum_range]
    simp only [b, q, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    rw [← add_sub_assoc, add_sub_right_comm, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    change 2 * A * x j ^ i.val * ((c s i + A) / (2 * A)) - A * x j ^ i.val = c s i * x j ^ i.val
    field_simp
    ring
  refine ⟨q, b, z ∘ e, fun i j => ?_, fun i k hik => ?_⟩
  · rw [Function.comp_apply, ev]
    exact samplePoly_ne_zero _ _ _
  · apply e.injective
    apply Subtype.ext
    apply samplePoly_injective n
    simpa only [Function.comp_apply, ev, x] using hik

end LastLayer

section Folding

/-- Linear decoder for `p` hinges. It is zero for `p = 0`, reads the sole entry for `p = 1`,
and otherwise subtracts both the second entry and the decoded tail from the first entry.
On inputs `(t - j)⁺` with `p ≥ 2` and `t > 1`, the first two entries differ by one, so this
reflects the wave on the tail. -/
private noncomputable def wave : (p : ℕ) → Vec p →ₗ[ℝ] ℝ
  | 0 => 0
  | 1 => LinearMap.proj 0
  | p + 2 => (LinearMap.proj 0 : Vec (p + 2) →ₗ[ℝ] ℝ) - LinearMap.proj 1 -
      (wave (p + 1)).comp (LinearMap.funLeft ℝ ℝ Fin.succ)

private theorem wave_branch (p : ℕ) (a : Fin p) (y : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ t : ℝ, a.val < t ∧ t < a.val + 1 ∧ wave p (fun j => (t - j.val)⁺) = y := by
  induction p generalizing y with
  | zero => exact Fin.elim0 a
  | succ p ih =>
    obtain ⟨hy₀, hy₁⟩ := hy
    cases p with
    | zero =>
      have ha : a = 0 := Fin.ext (by simp)
      subst a
      exact ⟨y, by simpa, by simpa, by simp [wave, posPart_eq_self.mpr hy₀.le]⟩
    | succ p =>
      cases a using Fin.cases with
      | zero =>
        refine ⟨y, by simpa, by simpa, ?_⟩
        have hz : (fun i : Fin (p + 1) => (y - i.succ.val)⁺) = (0 : Vec (p + 1)) := by
          funext i
          apply posPart_eq_zero.mpr
          simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
          linarith [Nat.cast_nonneg (α := ℝ) i.val]
        rw [wave]
        change (y - (0 : Fin (p + 2)).val)⁺ - (y - (1 : Fin (p + 2)).val)⁺ -
          wave (p + 1) (fun i => (y - i.succ.val)⁺) = y
        rw [hz, map_zero]
        simp [posPart_eq_self.mpr hy₀.le, posPart_eq_zero.mpr (sub_nonpos.mpr hy₁.le)]
      | succ a =>
        obtain ⟨t, ht, hu, he⟩ := ih a (1 - y) ⟨by linarith, by linarith⟩
        have ht₀ := (Nat.cast_nonneg (α := ℝ) a.val).trans ht.le
        refine ⟨t + 1, by simpa, by simpa using add_lt_add_left hu 1, ?_⟩
        have hs : (fun i : Fin (p + 1) => (t + 1 - i.succ.val)⁺) =
            fun i => (t - i.val)⁺ := by
          funext i
          simp
        rw [wave]
        change (t + 1 - (0 : Fin (p + 2)).val)⁺ - (t + 1 - (1 : Fin (p + 2)).val)⁺ -
          wave (p + 1) (fun i => (t + 1 - i.succ.val)⁺) = y
        rw [hs, he]
        simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, sub_zero,
          add_sub_cancel_right, posPart_eq_self.mpr ht₀,
          posPart_eq_self.mpr (by linarith : 0 ≤ t + 1)]
        ring

-- Allocate p hinges per coordinate and pad unused neurons with constant preactivation -1.
private theorem fold_tests (n m p : ℕ) (hp : 0 < p) (hm : n * p ≤ m) :
    ∃ (q : Fin m → Vec n →ₗ[ℝ] ℝ) (b : Vec m) (D : Vec m →ₗ[ℝ] Vec n)
      (z : (Fin n → Fin p) → Cube n → Cube n),
      (∀ a y j, q j (z a y).val + b j ≠ 0) ∧
      (∀ a y, D (fun j => (q j (z a y).val + b j)⁺) = y.val) ∧
      ∀ a c y w, (∀ j, 0 < q j (z a y).val + b j ↔ 0 < q j (z c w).val + b j) → a = c := by
  obtain ⟨e⟩ : Nonempty ((Fin n × Fin p) ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  let q := Function.extend e (fun ij => (p : ℝ) •
    (LinearMap.proj ij.1 : Vec n →ₗ[ℝ] ℝ)) (fun _ => 0)
  let b := Function.extend e (fun ij => -(ij.2.val : ℝ)) (fun _ => -1)
  let D : Vec m →ₗ[ℝ] Vec n := LinearMap.pi fun i =>
    wave p ∘ₗ LinearMap.funLeft ℝ ℝ (fun j => e (i, j))
  choose t hl hu hw using fun (a : Fin n → Fin p) (y : Cube n) (i : Fin n) =>
    wave_branch p (a i) (y.val i) (y.property i)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  let z (a : Fin n → Fin p) (y : Cube n) : Cube n := ⟨fun i => t a y i / p, by
    intro i
    have hi : ((a i).val : ℝ) + 1 ≤ p := by exact_mod_cast (a i).isLt
    exact ⟨div_pos ((Nat.cast_nonneg _).trans_lt (hl a y i)) hp',
      (div_lt_one hp').mpr ((hu a y i).trans_le hi)⟩⟩
  have he (a y i j) : q (e (i, j)) (z a y).val + b (e (i, j)) = t a y i - j.val := by
    unfold q b
    rw [e.injective.extend_apply, e.injective.extend_apply]
    change (p : ℝ) * (t a y i / p) + - (j.val : ℝ) = _
    rw [mul_div_cancel₀ _ hp'.ne', sub_eq_add_neg]
  have hs (a y i j) : 0 < q (e (i, j)) (z a y).val + b (e (i, j)) ↔ j ≤ a i := by
    rw [he, sub_pos]
    constructor
    · intro h
      by_contra! hj
      have hj' : ((a i).val : ℝ) + 1 ≤ j.val := by exact_mod_cast hj
      exact not_lt.mpr hj' (h.trans (hu a y i))
    · intro h
      exact (Nat.cast_le.mpr h).trans_lt (hl a y i)
  refine ⟨q, b, D, z, ?_, ?_, ?_⟩
  · intro a y k
    by_cases hk : ∃ ij, e ij = k
    · obtain ⟨⟨i, j⟩, rfl⟩ := hk
      rw [he]
      rcases le_or_gt j (a i) with h | h
      · exact (sub_pos.mpr ((Nat.cast_le.mpr h).trans_lt (hl a y i))).ne'
      · have h' : ((a i).val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
        exact (sub_neg.mpr ((hu a y i).trans_le h')).ne
    · unfold q b
      rw [Function.extend_apply' _ _ _ hk, Function.extend_apply' _ _ _ hk]
      simp
  · intro a y
    funext i
    change wave p (fun j => (q (e (i, j)) (z a y).val + b (e (i, j)))⁺) = y.val i
    simp only [he, hw]
  · intro a c y w h
    funext i
    have h' (j) := (hs a y i j).symm.trans ((h (e (i, j))).trans (hs c w i j))
    exact le_antisymm ((h' _).mp le_rfl) ((h' _).mpr le_rfl)

end Folding

section Patterns

variable {d : ℕ → ℕ} {k : ℕ}

private abbrev Input (d : ℕ → ℕ) := EuclideanSpace ℝ (Fin (d 0))

/-- At inputs `x` and `y` the same neurons have positive output in the first `k` layers of `N`. -/
private def Same (N : Net d) (k : ℕ) (x y : Input d) : Prop :=
  ∀ l < k, ∀ j, 0 < N.forward (l + 1) x j ↔ 0 < N.forward (l + 1) y j

/-- The pattern of positive outputs in the first `k` layers of `N` is locally constant at `x`. -/
private def Stable (N : Net d) (k : ℕ) (x : Input d) : Prop :=
  ∀ᶠ y in 𝓝 x, Same N k y x

-- The connected component of the interior of a pattern class is a region. This direction
-- does not require any convexity of the class.
private theorem region_of_stable {N : Net d} {x : Input d} (hx : Stable N k x) :
    ∃ S, IsLinearRegion d N k S ∧ x ∈ S := by
  let U := interior {y | Same N k y x}
  have h : x ∈ U := mem_interior_iff_mem_nhds.mpr hx
  have hx' := mem_connectedComponentIn h
  refine ⟨connectedComponentIn U x, ⟨isOpen_interior.connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr h, ?_, ?_⟩, hx'⟩
  · have hs : ∀ y ∈ connectedComponentIn U x, Same N k y x :=
      fun y hy => interior_subset (connectedComponentIn_subset U x hy)
    intro y hy z hz l hl j
    exact (hs _ hy l hl j).trans (hs _ hz l hl j).symm
  · intro T hT hc hsub hpat
    exact hc.isPreconnected.subset_connectedComponentIn (hsub hx')
      (interior_maximal (fun y hy => hpat y hy x (hsub hx')) hT)

private theorem count_patterns {N : Net d} (hN : IsReluNetUpTo d N k)
    {ι : Type} [inst : Fintype ι] (x : ι → Input d) (hs : ∀ i, Stable N k (x i))
    (h : ∀ i j, Same N k (x i) (x j) → i = j) :
    Fintype.card ι ≤ {S | IsLinearRegion d N k S}.ncard := by
  choose S hS hx using fun i => region_of_stable (hs i)
  have hinj : Function.Injective S := by
    intro i j he
    exact h i j ((hS j).2.2.1 _ (he ▸ hx i) _ (hx j))
  simpa using Set.ncard_le_ncard_of_injOn (s := Set.univ) S (fun i _ => hS i)
    hinj.injOn (linearRegions_finite_and_ncard_le d N k hN).1

-- Appending a layer preserves all earlier tests. Strict new tests at a stable input
-- stay on the same side of zero in a neighbourhood, by continuity of the forward pass.
private theorem append_layer {N : Net d} (hN : IsReluNetUpTo d N k)
    (q : Fin (d (k + 1)) → Vec (d k) →ₗ[ℝ] ℝ) (b : Vec (d (k + 1))) :
    ∃ M : Net d, IsReluNetUpTo d M (k + 1) ∧
      (∀ x j, M.forward (k + 1) x j = (q j (N.forward k x).ofLp + b j)⁺) ∧
      (∀ x, Stable N k x → (∀ j, q j (N.forward k x).ofLp + b j ≠ 0) → Stable M (k + 1) x) ∧
      ∀ x y, Same M (k + 1) x y → Same N k x y := by
  let M : Net d := ⟨Function.update N.layer k fun v =>
    WithLp.toLp 2 fun j => (q j v.ofLp + b j)⁺⟩
  have prev (l : ℕ) (hl : l < k) : M.layer l = N.layer l :=
    Function.update_of_ne hl.ne _ _
  have eq (l : ℕ) (hl : l ≤ k) (x : Input d) : M.forward l x = N.forward l x := by
    induction l with
    | zero => rfl
    | succ l ih => rw [Net.forward, prev l hl, ih (by omega), Net.forward]
  have he (x : Input d) (j : Fin (d (k + 1))) :
      M.forward (k + 1) x j = (q j (N.forward k x).ofLp + b j)⁺ := by
    rw [Net.forward, eq k le_rfl]
    simp [M]
  have cont (l : ℕ) (hl : l ≤ k) : Continuous fun x => (N.forward l x).ofLp := by
    induction l with
    | zero => exact (WithLp.linearEquiv 2 ℝ (Vec (d 0))).toLinearMap.continuous_of_finiteDimensional
    | succ l ih =>
      obtain ⟨W, c, hw⟩ := hN l hl
      apply continuous_pi
      intro j
      change Continuous fun x => N.layer l (N.forward l x) j
      simp_rw [hw]
      exact continuous_posPart.comp ((continuous_finsetSum _ fun i _ =>
        continuous_const.mul ((continuous_apply i).comp (ih (by omega)))).add continuous_const)
  refine ⟨M, ?_, he, ?_, ?_⟩
  · intro l hl
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
    · rw [prev l hl]
      exact hN l hl
    · refine ⟨fun j i => q j fun a => if i = a then 1 else 0, b, fun v j => ?_⟩
      simp only [M, Function.update_self, WithLp.ofLp_toLp]
      rw [LinearMap.pi_apply_eq_sum_univ (q j)]
      simp [mul_comm]
  · intro x hx hn
    have strict (j) : ∀ᶠ y in 𝓝 x, 0 < q j (N.forward k y).ofLp + b j ↔
        0 < q j (N.forward k x).ofLp + b j := by
      have hc : Continuous fun y => q j (N.forward k y).ofLp + b j :=
        ((q j).continuous_of_finiteDimensional.comp (cont k le_rfl)).add continuous_const
      rcases lt_or_gt_of_ne (hn j) with hj | hj
      · exact ((isOpen_lt hc continuous_const).eventually_mem hj).mono fun y hy =>
          iff_of_false (not_lt.mpr (le_of_lt hy)) (not_lt.mpr hj.le)
      · exact ((isOpen_lt continuous_const hc).eventually_mem hj).mono fun y hy =>
          iff_of_true hy hj
    unfold Stable at *
    filter_upwards [hx, eventually_all.mpr strict] with y hy hs
    intro l hl j
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
    · rw [eq _ hl, eq _ hl]
      exact hy l hl j
    · rw [he, he, posPart_pos_iff, posPart_pos_iff]
      exact hs j
  · intro x y h l hl j
    rw [← eq _ hl, ← eq _ hl]
    exact h l (by omega) j

end Patterns

section Construction

variable {d : ℕ → ℕ} {k : ℕ}

/-- Some network of widths `d` with `k` ReLU layers has a linear decoder shared by `B` branches.
For each point of the open unit cube in dimension `d 0` and each branch there is a stable
input decoding to that point. Different branches cannot share an activation pattern, even
for different points of the cube. -/
private def Covers (d : ℕ → ℕ) (k B : ℕ) : Prop :=
  ∃ (N : Net d) (A : Vec (d k) →ₗ[ℝ] Vec (d 0)) (x : Fin B → Cube (d 0) → Input d),
    IsReluNetUpTo d N k ∧ (∀ i y, Stable N k (x i y)) ∧
    (∀ i y, A (N.forward k (x i y)).ofLp = y.val) ∧
    ∀ i j y z, Same N k (x i y) (x j z) → i = j

private theorem covers_step {B p : ℕ} (h : Covers d k B) (hp : 0 < p)
    (hm : d 0 * p ≤ d (k + 1)) : Covers d (k + 1) (B * p ^ d 0) := by
  obtain ⟨N, A, x, hN, hs, hx, hi⟩ := h
  obtain ⟨q, b, D, z, hn, hd, hz⟩ := fold_tests _ _ _ hp hm
  obtain ⟨M, hM, he, hst, hprev⟩ := append_layer hN (fun j => (q j).comp A) b
  let e : Fin (B * p ^ d 0) ≃ Fin B × (Fin (d 0) → Fin p) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  have eval (i a y j) : M.forward (k + 1) (x i (z a y)) j = (q j (z a y).val + b j)⁺ := by
    rw [he, LinearMap.comp_apply, hx]
  refine ⟨M, D, fun i y => x (e i).1 (z (e i).2 y), hM, ?_, ?_, ?_⟩
  · intro i y
    refine hst _ (hs _ _) fun j => ?_
    rw [LinearMap.comp_apply, hx]
    exact hn _ _ _
  · intro i y
    refine Eq.trans (congrArg D ?_) (hd (e i).2 y)
    exact funext fun j => eval _ _ _ j
  · intro i j y w hij
    refine e.injective (Prod.ext (hi _ _ _ _ (hprev _ _ hij)) (hz _ _ y w ?_))
    intro r
    have hr := hij k (Nat.lt_succ_self _) r
    rwa [eval, eval, posPart_pos_iff, posPart_pos_iff] at hr

private theorem covers_layers (h0 : 1 ≤ d 0) (hw : ∀ l ∈ Icc 1 k, d 0 ≤ d l) :
    Covers d k (∏ l ∈ Ico 1 (k + 1), (d l / d 0) ^ d 0) := by
  induction k with
  | zero =>
    rw [Ico_self, prod_empty]
    refine ⟨⟨fun _ _ => 0⟩, LinearMap.id, fun _ y => WithLp.toLp 2 y.val,
      fun l hl => (Nat.not_lt_zero l hl).elim, ?_, fun _ _ => rfl, ?_⟩
    · exact fun _ _ => Eventually.of_forall fun _ l hl => (Nat.not_lt_zero l hl).elim
    · exact fun i j _ _ _ => Subsingleton.elim i j
  | succ k ih =>
    rw [prod_Ico_succ_top (by omega : 1 ≤ k + 1)]
    refine covers_step (ih fun l hl => hw l (Icc_subset_Icc le_rfl (Nat.le_succ _) hl))
      (Nat.div_pos (hw _ (mem_Icc.mpr ⟨by omega, le_rfl⟩)) h0) ?_
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _

private theorem finish_layers {B : ℕ} (h : Covers d k B) :
    ∃ N : Net d, IsReluNetUpTo d N (k + 1) ∧
      B * (∑ j ∈ range (d 0 + 1), (d (k + 1)).choose j) ≤
        {S | IsLinearRegion d N (k + 1) S}.ncard := by
  obtain ⟨N, A, x, hN, hs, hx, hi⟩ := h
  obtain ⟨q, b, z, hn, hz⟩ := final_tests (d 0) (d (k + 1))
  obtain ⟨M, hM, he, hst, hprev⟩ := append_layer hN (fun j => (q j).comp A) b
  let r := ∑ j ∈ range (d 0 + 1), (d (k + 1)).choose j
  let f (i : Fin B × Fin r) := x i.1 (z i.2)
  have st (i) : Stable M (k + 1) (f i) := by
    refine hst _ (hs _ _) fun j => ?_
    rw [LinearMap.comp_apply, hx]
    exact hn _ _
  have inj (i j) (hij : Same M (k + 1) (f i) (f j)) : i = j := by
    refine Prod.ext (hi _ _ _ _ (hprev _ _ hij)) (hz _ _ ?_)
    intro a
    have ha := hij k (Nat.lt_succ_self _) a
    simpa only [f, he, LinearMap.comp_apply, hx, posPart_pos_iff] using ha
  exact ⟨M, hM, by simpa [r] using count_patterns hM f st inj⟩

end Construction

/-- **Exponential-in-depth lower bound on ReLU linear regions.** Let `n₀ = d 0 ≥ 1` be the input
dimension and `L ≥ 1` the number of hidden layers, with `nₗ = d l ≥ n₀` neurons in each hidden
layer `1 ≤ l ≤ L`. There are weights and biases for these ReLU layers and an affine scalar
readout such that the set of linear regions is finite and its cardinality is at least

$$B = \left(\prod_{\ell=1}^{L-1}\lfloor n_\ell/n_0\rfloor^{n_0}\right)
\sum_{j=0}^{n_0}\binom{n_L}{j}.$$

The product is `1` for `L = 1`. Regions are maximal connected open sets of inputs with
constant hidden activation pattern (positive output means active); the readout does not
enter the count.

If all hidden widths are at least `2 * n₀`, then `B ≥ 2 ^ ((L - 1) * n₀)`. For a common
width `n ≥ 2 * n₀` the product reduces to `⌊n / n₀⌋ ^ ((L - 1) * n₀)`; if `n₀ ∣ n`, real
division gives the same bound. By contrast, for the same input dimension, any one hidden
ReLU layer of width `m` has at most `∑ j ≤ n₀, m.choose j` regions. This last expression is
`O(m ^ n₀)` as `m → ∞`. The polynomial construction and the comparisons are derived here.

Source: ATLAS, *Exponential-in-depth lower bound on ReLU linear regions*, statement and
constant-width comparison. The page credits G. Montúfar, R. Pascanu, K. Cho and Y. Bengio,
*On the number of linear regions of deep neural networks*, NeurIPS 2014, Theorem 5 and
Corollary 6 (not read; unverified). -/
public theorem exists_relu_linear_regions_ge (d : ℕ → ℕ) (L : ℕ) (h0 : 1 ≤ d 0) (hL : 1 ≤ L)
    (hw : ∀ l ∈ Icc 1 L, d 0 ≤ d l) :
    let B := (∏ l ∈ Ico 1 L, (d l / d 0) ^ d 0) *
      ∑ j ∈ range (d 0 + 1), (d L).choose j
    (∃ (N : Net d) (f : EuclideanSpace ℝ (Fin (d 0)) → ℝ) (a : Fin (d L) → ℝ) (b : ℝ),
      IsReluNetUpTo d N L ∧ (∀ x, f x = (∑ j, a j * N.forward L x j) + b) ∧
      {S | IsLinearRegion d N L S}.Finite ∧ B ≤ {S | IsLinearRegion d N L S}.ncard) ∧
    ((∀ l ∈ Icc 1 L, 2 * d 0 ≤ d l) → 2 ^ ((L - 1) * d 0) ≤ B) ∧
    (∀ n : ℕ, 2 * d 0 ≤ n → (∀ l ∈ Icc 1 L, d l = n) →
      B = (n / d 0) ^ ((L - 1) * d 0) * (∑ j ∈ range (d 0 + 1), n.choose j) ∧
      (d 0 ∣ n → (B : ℝ) = ((n : ℝ) / d 0) ^ ((L - 1) * d 0) *
        ↑(∑ j ∈ range (d 0 + 1), n.choose j))) ∧
    (∀ (w : ℕ → ℕ) (M : Net w), w 0 = d 0 → IsReluNetUpTo w M 1 →
      {S | IsLinearRegion w M 1 S}.ncard ≤ ∑ j ∈ range (d 0 + 1), (w 1).choose j) ∧
    (fun m : ℕ => ((∑ j ∈ range (d 0 + 1), m.choose j : ℕ) : ℝ))
      =O[atTop] (fun m : ℕ => (m : ℝ) ^ d 0) := by
  intro B
  obtain ⟨N, hN, hb⟩ : ∃ N : Net d, IsReluNetUpTo d N L ∧
      B ≤ {S | IsLinearRegion d N L S}.ncard := by
    cases L with
    | zero => omega
    | succ k =>
      exact finish_layers (covers_layers h0 fun l hl => hw l
        (Icc_subset_Icc le_rfl (Nat.le_succ k) hl))
  refine ⟨⟨N, fun x => ∑ j, N.forward L x j, fun _ => 1, 0, hN, fun _ => by simp,
    (linearRegions_finite_and_ncard_le d N L hN).1, hb⟩, ?_, ?_, ?_, ?_⟩
  · intro h
    have hs : 1 ≤ ∑ j ∈ range (d 0 + 1), (d L).choose j := by
      simpa using single_le_sum (f := fun j => (d L).choose j) (fun _ _ => Nat.zero_le _)
        (show 0 ∈ range (d 0 + 1) by simp)
    calc
      2 ^ ((L - 1) * d 0) = ∏ _l ∈ Ico 1 L, (2 : ℕ) ^ d 0 := by
        rw [prod_const, Nat.card_Ico, ← pow_mul, mul_comm (d 0)]
      _ ≤ ∏ l ∈ Ico 1 L, (d l / d 0) ^ d 0 := by
        refine prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun l hl => Nat.pow_le_pow_left ?_ _
        exact (Nat.le_div_iff_mul_le h0).mpr (h l (Ico_subset_Icc_self hl))
      _ ≤ B := Nat.le_mul_of_pos_right _ hs
  · intro n _ hn
    have he : B = (n / d 0) ^ ((L - 1) * d 0) * (∑ j ∈ range (d 0 + 1), n.choose j) := by
      unfold B
      rw [prod_eq_pow_card (b := (n / d 0) ^ d 0) (fun l hl => by rw [hn l
        (Ico_subset_Icc_self hl)]), Nat.card_Ico, ← pow_mul, mul_comm (d 0),
        hn L (mem_Icc.mpr ⟨hL, le_rfl⟩)]
    refine ⟨he, fun hd => ?_⟩
    rw [he, Nat.cast_mul, Nat.cast_pow, Nat.cast_div hd (by positivity)]
  · intro w M hw0 hM
    have hu := (linearRegions_finite_and_ncard_le w M 1 hM).2
    have hd : bottleneckDim w 1 = w 0 := by
      simp [bottleneckDim, range_one]
      rfl
    simpa [hd, hw0] using hu
  · have h1 : IsReluNetUpTo d N 1 := fun k hk => hN k (hk.trans_le hL)
    simpa using (relu_linear_regions_le d N 1 h1).2.2

end Cslib.MachineLearning.DepthSeparationPieces
