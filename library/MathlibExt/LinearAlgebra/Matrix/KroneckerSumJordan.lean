/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import MathlibExt.LinearAlgebra.Matrix.JordanBlock
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import MathlibExt.LinearAlgebra.Matrix.KroneckerRank
import Mathlib.Tactic.Ring

/-!
# The Jordan partition for the Kronecker sum of two Jordan blocks

Subtracting the common diagonal leaves the sum of two grid shifts. An alternating vector on
each of the first antidiagonals is killed by this sum. A weighted reverse shift extends these
vectors into lowering chains of the required lengths. The successive normalization factors are
nonzero because the field has characteristic zero. Counting the chain entries in the kernels
and ranges of powers then gives the block partition without any choice of Jordan normal form.
-/

open Module LinearMap Matrix
open scoped Kronecker
open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

namespace RectangularGrid

variable {k : ℕ}

private def nextIdx (i : Fin (k + 1)) : Fin (k + 1) :=
  if h : i.val < k then ⟨i.val + 1, by omega⟩ else i

private def prevIdx (i : Fin (k + 1)) : Fin (k + 1) :=
  ⟨i.val - 1, by omega⟩

variable (K : Type*) [CommRing K]

private def stepCoeff (i : Fin (k + 1)) : K := if i.val < k then 1 else 0

private def lowerCoeff (i : Fin (k + 1)) : K := (i.val : K) * ((k : K) + 1 - i.val)

/-- A forward step followed by a weighted backward step, including the upper endpoint. -/
private lemma next_prev (i : Fin (k + 1)) (f : Fin (k + 1) → K) :
    stepCoeff K i * (lowerCoeff K (nextIdx i) * f (prevIdx (nextIdx i))) =
      ((i.val : K) + 1) * ((k : K) - i.val) * f i := by
  by_cases hi : i.val < k
  · have he : prevIdx (nextIdx i) = i := by
      apply Fin.ext
      simp [prevIdx, nextIdx, hi]
    rw [he]
    simp [stepCoeff, nextIdx, hi, lowerCoeff]
  · have he : i.val = k := by omega
    simp [stepCoeff, he]

/-- A weighted backward step followed by a forward step, including the lower endpoint. -/
private lemma prev_next (i : Fin (k + 1)) (f : Fin (k + 1) → K) :
    lowerCoeff K i * (stepCoeff K (prevIdx i) * f (nextIdx (prevIdx i))) =
      lowerCoeff K i * f i := by
  by_cases hi : i.val = 0
  · simp [lowerCoeff, hi]
  · have hp : (prevIdx i).val < k := by change i.val - 1 < k; omega
    have he : nextIdx (prevIdx i) = i := by
      apply Fin.ext
      simp only [nextIdx, hp, ↓reduceDIte]
      change i.val - 1 + 1 = i.val
      omega
    simp [stepCoeff, hp, he]

private abbrev Grid (m n : ℕ) := Fin (m + 1) × Fin (n + 1) → K

private def lower (m n : ℕ) : Module.End K (Grid K m n) where
  toFun x p := lowerCoeff K p.1 * x (prevIdx p.1, p.2) +
    lowerCoeff K p.2 * x (p.1, prevIdx p.2)
  map_add' x y := by funext p; simp [mul_add]; ring
  map_smul' a x := by funext p; simp; ring

private def weight (m n : ℕ) : Module.End K (Grid K m n) where
  toFun x p := ((m : K) + n - 2 * ((p.1.val : K) + p.2.val)) * x p
  map_add' x y := by funext p; simp [mul_add]
  map_smul' a x := by funext p; simp; ring

/-- The sum of the two forward shifts admits a weighted backward shift `U` whose
commutator with `D` is the diagonal weight operator of the rectangular grid. -/
private theorem exists_sl2_of_forward_shifts (m n : ℕ)
    (D : Module.End K (Fin (m + 1) × Fin (n + 1) → K))
    (hD : ∀ x (i : Fin (m + 1)) (j : Fin (n + 1)),
      D x (i, j) = (if hi : i.val < m then x (⟨i.val + 1, by omega⟩, j) else 0) +
        (if hj : j.val < n then x (i, ⟨j.val + 1, by omega⟩) else 0)) :
    ∃ U H : Module.End K (Fin (m + 1) × Fin (n + 1) → K),
      D * U - U * D = H ∧ H * U - U * H = (-2 : K) • U ∧
        ∀ x (i : Fin (m + 1)) (j : Fin (n + 1)),
          H x (i, j) = ((m : K) + n - 2 * ((i.val : K) + j.val)) * x (i, j) := by
  have hstep (x : Grid K m n) (i : Fin (m + 1)) (j : Fin (n + 1)) :
      D x (i, j) = stepCoeff K i * x (nextIdx i, j) + stepCoeff K j * x (i, nextIdx j) := by
    rw [hD]
    by_cases hi : i.val < m <;> by_cases hj : j.val < n <;> simp [hi, hj, nextIdx, stepCoeff]
  refine ⟨lower K m n, weight K m n, ?_, ?_, fun _ _ _ => rfl⟩
  · apply LinearMap.ext
    intro x
    funext ⟨i, j⟩
    change D (lower K m n x) (i, j) - lower K m n (D x) (i, j) = weight K m n x (i, j)
    rw [hstep]
    simp only [lower, weight, LinearMap.coe_mk, AddHom.coe_mk, hstep]
    calc
      _ = (stepCoeff K i * (lowerCoeff K (nextIdx i) * x (prevIdx (nextIdx i), j)) -
            lowerCoeff K i * (stepCoeff K (prevIdx i) * x (nextIdx (prevIdx i), j))) +
          (stepCoeff K j * (lowerCoeff K (nextIdx j) * x (i, prevIdx (nextIdx j))) -
            lowerCoeff K j * (stepCoeff K (prevIdx j) * x (i, nextIdx (prevIdx j)))) := by ring
      _ = _ := by
        rw [next_prev K i (fun t => x (t, j)), prev_next K i (fun t => x (t, j)),
          next_prev K j (fun t => x (i, t)), prev_next K j (fun t => x (i, t))]
        unfold lowerCoeff
        ring
  · apply LinearMap.ext
    intro x
    funext ⟨i, j⟩
    change weight K m n (lower K m n x) (i, j) - lower K m n (weight K m n x) (i, j) =
      (-2 : K) * lower K m n x (i, j)
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    all_goals simp (disch := omega) [weight, lower, lowerCoeff, prevIdx, hi, hj, Nat.cast_sub]
    all_goals ring

end RectangularGrid

namespace Module.End

/-- The powers of `U` on a weight-`w` vector killed by `D` can be normalized so
that `D` takes each vector to its predecessor. -/
private theorem exists_normalized_ladder {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (D U H : Module.End K V)
    (hDU : D * U - U * D = H) (hHU : H * U - U * H = (-2 : K) • U)
    (z : V) (w : ℕ) (hDz : D z = 0) (hHz : H z = (w : K) • z) :
    ∃ x : Fin (w + 1) → V, x 0 = z ∧ ∀ i : Fin w, D (x i.succ) = x i.castSucc := by
  have du (y : V) : D (U y) = H y + U (D y) :=
    sub_eq_iff_eq_add.mp (DFunLike.congr_fun hDU y)
  have hu (y : V) : H (U y) = (-2 : K) • U y + U (H y) :=
    sub_eq_iff_eq_add.mp (DFunLike.congr_fun hHU y)
  let v (n : ℕ) := (U ^ n) z
  have v_zero : v 0 = z := by simp [v]
  have v_succ (n : ℕ) : v (n + 1) = U (v n) := by simp [v, pow_succ']
  have weight (n : ℕ) : H (v n) = ((w : K) - 2 * n) • v n := by
    induction n with
    | zero => simpa [v_zero] using hHz
    | succ n ih =>
      rw [v_succ, hu, ih, map_smul, ← add_smul, Nat.cast_succ]
      congr 1
      ring
  let c (n : ℕ) : K := (n + 1) * ((w : K) - n)
  have lower (n : ℕ) : D (v (n + 1)) = c n • v n := by
    induction n with
    | zero => simp [v_succ, du, v_zero, hDz, hHz, c]
    | succ n ih =>
      rw [v_succ (n + 1), du, weight, ih, map_smul, ← v_succ, ← add_smul]
      congr 1
      simp only [c, Nat.cast_succ]
      ring
  let a (n : ℕ) : K := ∏ j ∈ Finset.range n, (c j)⁻¹
  refine ⟨fun i ↦ a i.val • v i.val, ?_, ?_⟩
  · change a 0 • v 0 = z
    simp [a, v_zero]
  · intro i
    have hc : c i.val ≠ 0 :=
      mul_ne_zero (Nat.cast_add_one_ne_zero i.val)
        (sub_ne_zero.mpr fun h ↦ i.isLt.ne' (Nat.cast_inj.mp h))
    change D (a (i.val + 1) • v (i.val + 1)) = a i.val • v i.val
    rw [map_smul, lower, smul_smul]
    simp only [a, Finset.prod_range_succ, mul_assoc, inv_mul_cancel₀ hc, mul_one]

end Module.End

namespace LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {ι : Type*} [Fintype ι] {w : ι → ℕ}
variable (D : Module.End K V) (x : (d : ι) → Fin (w d + 1) → V)
variable (h0 : ∀ d, D (x d 0) = 0)
variable (hs : ∀ d (i : Fin (w d)), D (x d i.succ) = x d i.castSucc)

omit [Fintype ι] in
include h0 hs in
private theorem pow_apply_chainEntry (d : ι) (t : ℕ) (i : Fin (w d + 1)) :
    (D ^ t) (x d i) = if t ≤ i.val then x d ⟨i.val - t, by omega⟩ else 0 := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [pow_succ, mul_apply_eq_comp, h0]
    · simpa only [pow_succ, mul_apply_eq_comp, hs, Fin.val_succ, Fin.val_castSucc,
        Nat.add_one_le_add_one_iff, Nat.add_sub_add_right] using ih j.castSucc

omit [Fintype ι] in
include h0 hs in
/-- A finite family of lowering chains is linearly independent if its heads are. -/
private theorem linearIndependent_of_chainHeads [Finite ι]
    (hi : LinearIndependent K (fun d ↦ x d 0)) :
    LinearIndependent K (fun p : (d : ι) × Fin (w d + 1) ↦ x p.1 p.2) := by
  classical
  let _ := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro a ha p
  by_contra hp
  let s := Finset.univ.filter (fun q ↦ a q ≠ 0)
  have hm {q} : q ∈ s ↔ a q ≠ 0 := by simp [s]
  obtain ⟨q, hq, hmax⟩ := s.exists_max_image (fun r ↦ r.2.val) ⟨p, hm.mpr hp⟩
  let m := q.2.val
  let c (d : ι) := if h : m < w d + 1 then a ⟨d, ⟨m, h⟩⟩ else 0
  have hcoeff (d : ι) (j : Fin (w d + 1)) (hj : j.val ≠ m) :
      a ⟨d, j⟩ • (D ^ m) (x d j) = 0 := by
    by_cases h : m ≤ j.val
    · have hz : a ⟨d, j⟩ = 0 := by
        by_contra hn
        have := hmax ⟨d, j⟩ (hm.mpr hn)
        change j.val ≤ m at this
        omega
      simp [hz]
    · simp [pow_apply_chainEntry D x h0 hs, h]
  have hsum (d : ι) : ∑ j, a ⟨d, j⟩ • (D ^ m) (x d j) = c d • x d 0 := by
    by_cases h : m < w d + 1
    · let j : Fin (w d + 1) := ⟨m, h⟩
      rw [Finset.sum_eq_single j]
      · simp only [c, dite_eq_left h]
        simp [j, pow_apply_chainEntry D x h0 hs]
      · intro b _ hb
        exact hcoeff d b (fun he ↦ hb (Fin.ext he))
      · simp
    · rw [Finset.sum_eq_zero]
      · simp only [c, dite_eq_right h, zero_smul]
      · intro j _
        exact hcoeff d j (by omega)
  have hc : ∑ d, c d • x d 0 = 0 := calc
    _ = ∑ d, ∑ j, a ⟨d, j⟩ • (D ^ m) (x d j) := by simp_rw [hsum]
    _ = (D ^ m) (∑ p, a p • x p.1 p.2) := by simp [Fintype.sum_sigma]
    _ = 0 := by rw [ha, map_zero]
  have hz := (Fintype.linearIndependent_iff.mp hi c hc) q.1
  apply hm.mp hq
  simpa only [c, m, dite_eq_left q.2.isLt] using hz

private theorem sum_le_finrank_of_chainPrefix [FiniteDimensional K V]
    (hx : LinearIndependent K (fun p : (d : ι) × Fin (w d + 1) ↦ x p.1 p.2))
    (S : Submodule K V) (b : ι → ℕ) (hb : ∀ d, b d ≤ w d + 1)
    (hmem : ∀ d (j : Fin (b d)), x d (j.castLE (hb d)) ∈ S) :
    ∑ d, b d ≤ finrank K S := by
  let e (p : (d : ι) × Fin (b d)) : (d : ι) × Fin (w d + 1) :=
    ⟨p.1, p.2.castLE (hb p.1)⟩
  have he : Function.Injective e := by
    rintro ⟨d, i⟩ ⟨d', j⟩ h
    obtain rfl := congrArg Sigma.fst h
    have hij : i.castLE (hb d) = j.castLE (hb d) := eq_of_heq (Sigma.mk.inj h).2
    have : i = j := Fin.ext (congrArg (Fin.val (n := w d + 1)) hij)
    cases this
    rfl
  let v (p : (d : ι) × Fin (b d)) : S := ⟨_, hmem p.1 p.2⟩
  have hv : LinearIndependent K v := LinearIndependent.of_comp S.subtype (hx.comp e he)
  simpa [Fintype.card_sigma] using hv.fintype_card_le_finrank

include h0 hs in
/-- The nullity of the `t`-th power counts the first `t` entries of each chain,
provided the heads are independent and the chain lengths add up to the dimension. -/
private theorem finrank_ker_pow_of_chainHeads [FiniteDimensional K V]
    (hi : LinearIndependent K (fun d ↦ x d 0))
    (hcard : (∑ d, (w d + 1)) = finrank K V) (t : ℕ) :
    finrank K (ker (D ^ t)) = ∑ d, min t (w d + 1) := by
  have hx := linearIndependent_of_chainHeads D x h0 hs hi
  have hk : ∑ d, min t (w d + 1) ≤ finrank K (ker (D ^ t)) := by
    apply sum_le_finrank_of_chainPrefix x hx _ _ (fun d ↦ min_le_right _ _)
    intro d j
    rw [mem_ker, pow_apply_chainEntry D x h0 hs]
    have hj := j.isLt
    simp [show ¬ t ≤ j.val by omega]
  have hr : ∑ d, (w d + 1 - t) ≤ finrank K (range (D ^ t)) := by
    apply sum_le_finrank_of_chainPrefix x hx _ _ (fun d ↦ Nat.sub_le _ _)
    intro d j
    let i : Fin (w d + 1) := ⟨j.val + t, by have := j.isLt; omega⟩
    exact ⟨x d i, by simp [pow_apply_chainEntry D x h0 hs, i, Fin.castLE]⟩
  have hsum : (∑ d, (w d + 1 - t)) + (∑ d, min t (w d + 1)) = finrank K V := by
    rw [← Finset.sum_add_distrib, ← hcard]
    exact Finset.sum_congr rfl fun d _ ↦ by omega
  have := (D ^ t).finrank_range_add_finrank_ker
  omega

end LinearMap

namespace Matrix

/-- The alternating anti-diagonals of degrees `0` through `min m n` are independent
primitive vectors of weights `m + n - 2 * d`. -/
private theorem exists_linearIndependent_jordanGrid_primitive (K : Type*) [Field K]
    (m n : ℕ) (D H : Module.End K (Fin (m + 1) × Fin (n + 1) → K))
    (hD : ∀ x i j, D x (i, j) =
      (if hi : i.val < m then x (⟨i.val + 1, by omega⟩, j) else 0) +
      (if hj : j.val < n then x (i, ⟨j.val + 1, by omega⟩) else 0))
    (hH : ∀ x i j, H x (i, j) =
      ((m : K) + (n : K) - 2 * ((i.val : K) + (j.val : K))) * x (i, j)) :
    ∃ z : Fin (min m n + 1) → Fin (m + 1) × Fin (n + 1) → K,
      LinearIndependent K z ∧ (∀ d, D (z d) = 0) ∧
        ∀ d, H (z d) = ((m + n - 2 * d.val : ℕ) : K) • z d := by
  let z (d : Fin (min m n + 1)) (p : Fin (m + 1) × Fin (n + 1)) : K :=
    if p.1.val + p.2.val = d.val then (-1 : K) ^ p.1.val else 0
  refine ⟨z, ?_, ?_, ?_⟩
  · -- At `(0, d)`, only the coefficient of degree `d` survives.
    apply Fintype.linearIndependent_iff.mpr
    intro c hc d
    let j : Fin (n + 1) := ⟨d.val, by omega⟩
    have he := congrFun hc (0, j)
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, z, j, Fin.val_inj, mul_ite] using he
  · intro d
    funext ⟨i, j⟩
    rw [hD]
    by_cases h : i.val + j.val + 1 = d.val
    · -- Both successors exist on the preceding anti-diagonal, and their signs cancel.
      have hi : i.val < m := by omega
      have hj : j.val < n := by omega
      have h₁ : i.val + 1 + j.val = d.val := by omega
      have h₂ : i.val + (j.val + 1) = d.val := by omega
      simp [hi, hj, z, h₁, h₂, pow_succ]
    · have h₁ : i.val + 1 + j.val ≠ d.val := by omega
      have h₂ : i.val + (j.val + 1) ≠ d.val := by omega
      simp [z, h₁, h₂]
  · intro d
    funext ⟨i, j⟩
    rw [hH, Pi.smul_apply, smul_eq_mul]
    by_cases h : i.val + j.val = d.val
    · have hw : (i.val : K) + (j.val : K) = (d.val : K) := by rw [← Nat.cast_add, h]
      have hb : 2 * d.val ≤ m + n := by omega
      simp [z, h, hw, Nat.cast_sub hb]
    · simp [z, h]

variable {K : Type*} [Field K]

private theorem jordan_mulVec_succ (m : ℕ) (a : K) (x : Fin (m + 1) → K) (i : Fin (m + 1)) :
    (jordanBlock (m + 1) a *ᵥ x) i =
      a * x i + if h : i.val < m then x ⟨i.val + 1, by omega⟩ else 0 := by
  have row : jordanBlock (m + 1) a i = Pi.single i a +
      if h : i.val < m then Pi.single (⟨i.val + 1, by omega⟩ : Fin (m + 1)) 1 else 0 := by
    funext j
    by_cases h : i.val < m <;> simp [jordanBlock_apply, Pi.single_apply, h, Fin.ext_iff] <;> grind
  change jordanBlock (m + 1) a i ⬝ᵥ x = _
  rw [row, add_dotProduct, single_dotProduct]
  split <;> simp [single_dotProduct]

private theorem kronsum_shift_apply (m n : ℕ) (a b : K)
    (x : Fin (m + 1) × Fin (n + 1) → K) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (((jordanBlock (m + 1) a ⊗ₖ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K)) +
      ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) ⊗ₖ jordanBlock (n + 1) b)).mulVecLin -
        (a + b) • 1) x (i, j) =
      (if hi : i.val < m then x (⟨i.val + 1, by omega⟩, j) else 0) +
      (if hj : j.val < n then x (i, ⟨j.val + 1, by omega⟩) else 0) := by
  let A := jordanBlock (m + 1) a
  let B := jordanBlock (n + 1) b
  have hB : (((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) ⊗ₖ B) *ᵥ x) (i, j) =
      (B *ᵥ fun v => x (i, v)) j := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro q _ hq; simp [hq.symm]
    · simp
  change (((A ⊗ₖ 1) + (1 ⊗ₖ B)) *ᵥ x) (i, j) - (a + b) * x (i, j) = _
  rw [Matrix.add_mulVec, Pi.add_apply, congrFun (Matrix.kronecker_one_project A x j) i, hB]
  rw [jordan_mulVec_succ, jordan_mulVec_succ]; ring

private theorem card_kronsum_chains (m n : ℕ) :
    (∑ d : Fin (min m n + 1), (m + n - 2 * d.val + 1)) = (m + 1) * (n + 1) := by
  induction m generalizing n with
  | zero =>
    rw [Nat.zero_min, Fin.sum_univ_one]; simp
  | succ m ih =>
    cases n with
    | zero =>
      rw [Nat.min_zero, Fin.sum_univ_one]; simp
    | succ n =>
      rw [show min (m + 1) (n + 1) = min m n + 1 by omega, Fin.sum_univ_succ]
      have h : (∑ i : Fin (min m n + 1), (m + 1 + (n + 1) - 2 * i.succ.val + 1)) =
          ∑ i : Fin (min m n + 1), (m + n - 2 * i.val + 1) := by
        apply Finset.sum_congr rfl; intro i _; rw [Fin.val_succ]; omega
      rw [h, ih]; simp [Nat.succ_mul, Nat.mul_succ]; omega

/-- **Jordan block sizes of a Kronecker sum in characteristic zero.**
Let $T=J_r(a)\otimes I_s+I_r\otimes J_s(b)$ over a field of characteristic zero. If both sizes
are positive, the blocks of $T$ have eigenvalue $a+b$ and sizes $r+s-1,r+s-3,\ldots,|r-s|+1$,
with each size occurring once. The statement records this partition by all its power nullities:
for $D=T-(a + b)I$, a block of size $l$ contributes $\min(t,l)$ to $\dim\ker D^t$. If either
index set is empty, the sum is empty and every nullity is zero.

Source: T. Harima and J. Watanabe, *The Finite Free Extension of Artinian $K$-Algebras with the
Strong Lefschetz Property*, Rend. Sem. Mat. Univ. Padova 110 (2003), 119–146,
[Proposition 8(1)–(2), pp. 127–128](https://www.numdam.org/item/RSMUP_2003__110__119_0.pdf#page=9),
for the nilpotent Kronecker sum; the field has characteristic zero (p. 122). The scalar shift,
explicit power-nullity formula and empty sizes are derived here. -/
public theorem finrank_ker_pow_kroneckerSum_jordanBlock [CharZero K] (r s : ℕ) (a b : K) (t : ℕ) :
    let T := ((jordanBlock r a ⊗ₖ (1 : Matrix (Fin s) (Fin s) K)) +
      ((1 : Matrix (Fin r) (Fin r) K) ⊗ₖ jordanBlock s b)).mulVecLin
    finrank K (ker ((T - (a + b) • 1) ^ t)) =
      ∑ d : Fin (min r s), min t (r + s - 1 - 2 * d.val) := by
  classical
  cases r with
  | zero => simp [Module.finrank_zero_of_subsingleton]
  | succ m =>
    cases s with
    | zero => simp [Module.finrank_zero_of_subsingleton]
    | succ n =>
      intro T
      let D := T - (a + b) • 1
      obtain ⟨U, H, hDU, hHU, hH⟩ := RectangularGrid.exists_sl2_of_forward_shifts K m n D
        (kronsum_shift_apply m n a b)
      obtain ⟨z, hli, hDz, hHz⟩ := exists_linearIndependent_jordanGrid_primitive K m n D H
        (kronsum_shift_apply m n a b) hH
      let w (d : Fin (min m n + 1)) := m + n - 2 * d.val
      choose x hx hx' using fun d => Module.End.exists_normalized_ladder D U H hDU hHU (z d) (w d)
        (hDz d) (hHz d)
      have h0 (d) : D (x d 0) = 0 := (congrArg D (hx d)).trans (hDz d)
      have hi : LinearIndependent K (fun d => x d 0) := by simpa only [hx] using hli
      have hcard : ∑ d, (w d + 1) = finrank K (Fin (m + 1) × Fin (n + 1) → K) := by
        simpa using card_kronsum_chains m n
      refine (LinearMap.finrank_ker_pow_of_chainHeads D x h0 hx' hi hcard t).trans ?_
      rw [show min (m + 1) (n + 1) = min m n + 1 by omega]
      apply Finset.sum_congr rfl; intro d _
      congr 1; dsimp [w]; have := d.isLt; omega

end Matrix
