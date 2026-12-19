/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import MathlibExt.LinearAlgebra.Matrix.JordanBlock
import MathlibExt.LinearAlgebra.Matrix.JordanNormalForm
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Nat

/-!
# Dimension of a homogeneous Sylvester equation

Suppose `V` and `W` are finite dimensional over `K` and the characteristic polynomials of
`A : End K V` and `B : End K W` both split over `K`. Fix Jordan bases. An element of
`intertwinerSpace A B` is determined by its values on the last vectors of the Jordan chains
of `B`. A source chain of size `s` at `β`
contributes one arbitrary vector in `ker ((A - β • 1) ^ s)`. Computing that kernel on the
individual blocks of `A` gives the block-pair sum. Telescoping the nullity increments gives
an equivalent formula that takes no Jordan basis as input.
-/

open Module LinearMap Matrix
open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

namespace Matrix

variable {K : Type*} [Field K]

private lemma jordanBlock_shift_apply (m : ℕ) (a : K) (x : Fin m → K) (i : Fin m) :
    (((jordanBlock m a).mulVecLin - a • 1) x) i =
      if h : i.val + 1 < m then x ⟨i.val + 1, h⟩ else 0 := by
  classical
  change jordanBlock m a i ⬝ᵥ x - a * x i = _
  have row : jordanBlock m a i = Pi.single i a +
      (if h : i.val + 1 < m then Pi.single ⟨i.val + 1, h⟩ 1 else 0) := by
    funext j
    by_cases h : i.val + 1 < m <;>
      simp [jordanBlock_apply, Pi.single_apply, h, Fin.ext_iff] <;> grind
  rw [row, add_dotProduct, single_dotProduct]
  split <;> simp [single_dotProduct]

private lemma jordanBlock_shift_pow_apply (m : ℕ) (a : K) (k : ℕ) (x : Fin m → K) (i : Fin m) :
    (((jordanBlock m a).mulVecLin - a • 1) ^ k) x i =
      if h : i.val + k < m then x ⟨i.val + k, h⟩ else 0 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, jordanBlock_shift_apply]
    split_ifs with h₁ h₂ h₂
    · simp [ih, Nat.add_assoc, Nat.add_comm 1 k, h₂]
    · simp [ih, Nat.add_assoc, Nat.add_comm 1 k, h₂]
    · omega
    · rfl

private lemma ker_jordanBlock_shift_pow (m : ℕ) (a : K) (k : ℕ) :
    LinearMap.ker (((jordanBlock m a).mulVecLin - a • 1) ^ k) =
      Pi.spanSubset K {i : Fin m | i.val < min m k} := by
  ext x
  rw [LinearMap.mem_ker, Pi.mem_spanSubset_iff, funext_iff]
  simp only [jordanBlock_shift_pow_apply, Pi.zero_apply, Set.mem_ofPred_eq, not_lt]
  constructor
  · intro hx j hj
    have hjk : j.val - k + k = j.val := by omega
    simpa [hjk, j.isLt] using hx ⟨j.val - k, by omega⟩
  · intro hx i
    split <;> rename_i h
    · exact hx _ (by change min m k ≤ i.val + k; omega)
    · rfl

private lemma finrank_ker_jordanBlock_sub_smul_pow [DecidableEq K] (m : ℕ) (a u : K) (k : ℕ) :
    finrank K (LinearMap.ker (((jordanBlock m a).mulVecLin - u • 1) ^ k)) =
      if a = u then min m k else 0 := by
  by_cases h : a = u
  · subst u
    rw [ite_eq_left rfl, ker_jordanBlock_shift_pow, Pi.dim_spanSubset,
      ← Fin.range_castLE (min_le_left m k), Set.ncard_range_of_injective (Fin.castLE_injective _)]
    simp
  · let f : End K (Fin m → K) := (jordanBlock m a).mulVecLin
    have htop : f.genEigenspace a (m : ℕ∞) = ⊤ := by
      rw [End.genEigenspace_nat, eq_top_iff]
      intro x _
      rw [LinearMap.mem_ker]
      ext i
      simp [f, jordanBlock_shift_pow_apply]
    have hd := (f.disjoint_genEigenspace h (m : ℕ∞) (k : ℕ∞)).eq_bot
    rw [htop, top_inf_eq, End.genEigenspace_nat] at hd
    rw [hd, ite_eq_right h]
    simp

end Matrix

namespace Module.End

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- **The solution space of the homogeneous Sylvester equation.**
These are the linear maps $X$ from the space of $B$ to the space of $A$ such that $AX=XB$.

Source: S. P. Glasby and C. E. Praeger, *On the parameters of intertwining codes*,
Ars Math. Contemp. 16 (2019), 49–58, [DOI](https://doi.org/10.26493/1855-3974.1547.454),
§1, pp. 49–50, for the rectangular matrix space; the coordinate-free formulation is derived here. -/
@[expose] public def intertwinerSpace (A : End K V) (B : End K W) : Submodule K (W →ₗ[K] V) :=
  LinearMap.ker (LinearMap.compRight K A - LinearMap.lcomp K V B)

@[simp] public theorem mem_intertwinerSpace_iff (A : End K V) (B : End K W) (f : W →ₗ[K] V) :
    f ∈ intertwinerSpace A B ↔ A.comp f = f.comp B := by
  change A.comp f - f.comp B = 0 ↔ _
  exact sub_eq_zero

/-- Top evaluation identifies intertwiners with a free choice of vectors killed by the
corresponding powers of `A - β j • 1`. -/
private noncomputable def sylvChainEquiv (A : End K V) (B : End K W) {l : ℕ}
    (s : Fin l → ℕ) (β : Fin l → K) (b : Basis (Σ j : Fin l, Fin (s j + 1)) K W)
    (hzero : ∀ j, B (b ⟨j, 0⟩) = β j • b ⟨j, 0⟩)
    (hsucc : ∀ j (u : Fin (s j)),
      B (b ⟨j, u.succ⟩) = β j • b ⟨j, u.succ⟩ + b ⟨j, u.castSucc⟩) :
    intertwinerSpace A B ≃ₗ[K] ((j : Fin l) → LinearMap.ker ((A - β j • 1) ^ (s j + 1))) := by
  let D (j : Fin l) : End K V := A - β j • 1
  let v (j : Fin l) (i : Fin (s j + 1)) := b ⟨j, i⟩
  let top (f : W →ₗ[K] V) (j : Fin l) := f (v j (Fin.last (s j)))
  -- It suffices to check the intertwining equation on the given basis.
  have chain_iff (f : W →ₗ[K] V) : f ∈ intertwinerSpace A B ↔
      (∀ j, D j (f (v j 0)) = 0) ∧
      (∀ j (u : Fin (s j)), D j (f (v j u.succ)) = f (v j u.castSucc)) := by
    rw [mem_intertwinerSpace_iff]
    constructor
    · intro h
      constructor
      · intro j
        change A (f _) - β j • f _ = 0
        apply sub_eq_zero.mpr
        simpa only [v, LinearMap.comp_apply, hzero, map_smul] using
          LinearMap.congr_fun h (b ⟨j, 0⟩)
      · intro j u
        change A (f _) - β j • f _ = _
        apply sub_eq_iff_eq_add'.mpr
        simpa only [v, LinearMap.comp_apply, hsucc, map_add, map_smul] using
          LinearMap.congr_fun h (b ⟨j, u.succ⟩)
    · rintro ⟨h₀, hₛ⟩
      apply b.ext
      rintro ⟨j, i⟩
      induction i using Fin.cases with
      | zero =>
        have h : A (f (v j 0)) - β j • f (v j 0) = 0 := h₀ j
        simpa only [v, LinearMap.comp_apply, hzero, map_smul] using sub_eq_zero.mp h
      | succ u =>
        have h : A (f (v j u.succ)) - β j • f (v j u.succ) = f (v j u.castSucc) := hₛ j u
        simpa only [v, LinearMap.comp_apply, hsucc, map_add, map_smul] using sub_eq_iff_eq_add'.mp h
  have step (j : Fin l) (u : Fin (s j)) (x : V) :
      D j (((D j) ^ (s j - u.succ.val)) x) = ((D j) ^ (s j - u.castSucc.val)) x := by
    have e : s j - u.castSucc.val = (s j - u.succ.val) + 1 := by
      change s j - u.val = (s j - (u.val + 1)) + 1
      have := u.isLt
      omega
    rw [e, pow_succ', mul_apply_eq_comp]
  -- Descending the chain recovers every value from its top.
  have descend (f : intertwinerSpace A B) (j : Fin l) (i : Fin (s j + 1)) :
      ((D j) ^ (s j - i.val)) (top f.val j) = f.val (v j i) := by
    induction i using Fin.reverseInduction with
    | last => simp [top]
    | cast u ih => rw [← step, ih, ((chain_iff _).mp f.property).2]
  let evalTop (f : intertwinerSpace A B) (j : Fin l) : LinearMap.ker ((D j) ^ (s j + 1)) :=
    ⟨top f.val j, by
      change ((D j) ^ (s j + 1)) (top f.val j) = 0
      have h := descend f j 0
      simp only [Fin.val_zero, Nat.sub_zero] at h
      rw [pow_succ', mul_apply_eq_comp, h, ((chain_iff _).mp f.property).1]⟩
  let rebuild (x : (j : Fin l) → LinearMap.ker ((D j) ^ (s j + 1))) : W →ₗ[K] V :=
    b.constr K fun p => ((D p.1) ^ (s p.1 - p.2.val)) (x p.1).val
  have rebuild_apply (x) (j : Fin l) (i : Fin (s j + 1)) :
      rebuild x (v j i) = ((D j) ^ (s j - i.val)) (x j).val :=
    b.constr_basis K _ ⟨j, i⟩
  have rebuild_mem (x) : rebuild x ∈ intertwinerSpace A B := by
    apply (chain_iff _).mpr
    constructor
    · intro j
      rw [rebuild_apply, Fin.val_zero, Nat.sub_zero, ← mul_apply_eq_comp, ← pow_succ']
      exact (x j).property
    · intro j u
      rw [rebuild_apply, rebuild_apply, step]
  exact
    { toFun := evalTop
      invFun := fun x => ⟨rebuild x, rebuild_mem x⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => Subtype.ext (b.ext fun ⟨j, i⟩ =>
        (rebuild_apply (evalTop f) j i).trans (descend f j i))
      right_inv := by
        intro x
        funext j
        apply Subtype.ext
        change rebuild x (v j (Fin.last (s j))) = (x j).val
        simp [rebuild_apply] }

private theorem finrank_sylv_chain [FiniteDimensional K V]
    (A : End K V) (B : End K W) {l : ℕ} (s : Fin l → ℕ) (β : Fin l → K)
    (b : Basis (Σ j : Fin l, Fin (s j + 1)) K W)
    (hzero : ∀ j, B (b ⟨j, 0⟩) = β j • b ⟨j, 0⟩)
    (hsucc : ∀ j (u : Fin (s j)),
      B (b ⟨j, u.succ⟩) = β j • b ⟨j, u.succ⟩ + b ⟨j, u.castSucc⟩) :
    finrank K (intertwinerSpace A B) = ∑ j, finrank K (LinearMap.ker ((A - β j • 1) ^ (s j + 1))) :=
  (sylvChainEquiv A B s β b hzero hsucc).finrank_eq.trans (Module.finrank_pi_fintype K)

private theorem apply_block_row {l : ℕ} {s : Fin l → ℕ}
    (M : ∀ i, Matrix (Fin (s i)) (Fin (s i)) K) (x : (Σ i, Fin (s i)) → K) (i : Fin l) :
    (fun u => (blockDiagonal' M *ᵥ x) ⟨i, u⟩) = (M i).mulVecLin (fun j => x ⟨i, j⟩) := by
  funext u
  change (∑ j, blockDiagonal' M ⟨i, u⟩ j * x j) = ∑ j, (M i) u j * x ⟨i, j⟩
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hij; simp [blockDiagonal'_apply_ne _ _ _ hij.symm]
  · simp

private theorem nullity_blocks (A : End K V) {l : ℕ} (s : Fin l → ℕ)
    (b : Basis (Σ i, Fin (s i)) K V) (M : ∀ i, Matrix (Fin (s i)) (Fin (s i)) K)
    (hM : toMatrix b b A = blockDiagonal' M) (u : K) (k : ℕ) :
    finrank K (ker ((A - u • 1) ^ k)) =
      ∑ i, finrank K (ker (((M i).mulVecLin - u • 1) ^ k)) := by
  let row (i : Fin l) (x : V) := fun (j : Fin (s i)) => b.equivFun x ⟨i, j⟩
  let T := A - u • 1
  let D i := (M i).mulVecLin - u • 1
  have hrow (x : V) (i : Fin l) : row i (A x) = (M i).mulVecLin (row i x) := by
    have h := LinearMap.toMatrix_mulVec_repr b b A x
    rw [hM] at h
    exact (congrArg (fun y : (Σ i, Fin (s i)) → K => fun j : Fin (s i) => y ⟨i, j⟩) h.symm).trans
      (apply_block_row M _ i)
  have hpow (t : ℕ) (x : V) (i : Fin l) : row i ((T ^ t) x) = (D i ^ t) (row i x) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', pow_succ' (D i), mul_apply_eq_comp, mul_apply_eq_comp]
      have h := hrow ((T ^ t) x) i
      funext j
      change b.equivFun (A ((T ^ t) x) - u • ((T ^ t) x)) ⟨i, j⟩ = _
      rw [map_sub, map_smul]
      change row i (A _) j - u * row i ((T ^ t) x) j = _
      rw [h, ih]; rfl
  let E := ker (T ^ k)
  let F i := ker (D i ^ k)
  have hy (y : ∀ i, F i) (i) :
      row i (b.equivFun.symm (fun ⟨i, j⟩ => (y i).val j)) = (y i).val := by
    simp only [row, LinearEquiv.apply_symm_apply]
  let e : E ≃ₗ[K] (∀ i, F i) :=
    { toFun x i := ⟨row i x, by
        rw [mem_ker, ← hpow, mem_ker.mp x.property]
        funext j; change b.equivFun 0 _ = _; rw [map_zero]; rfl⟩
      invFun y := ⟨b.equivFun.symm (fun ⟨i, j⟩ => (y i).val j), by
        apply mem_ker.mpr
        apply b.equivFun.injective; rw [map_zero]; funext ⟨i, j⟩
        exact congrFun ((hpow k _ i).trans ((hy y i) ▸ mem_ker.mp (y i).property)) j⟩
      left_inv x := Subtype.ext (b.equivFun.symm_apply_apply x.val)
      right_inv y := funext fun i => Subtype.ext (hy y i)
      map_add' x y := by funext i; apply Subtype.ext; funext j; simp [row]
      map_smul' c x := by funext i; apply Subtype.ext; funext j; simp [row] }
  exact e.finrank_eq.trans (Module.finrank_pi_fintype K)

section Combinatorics
open Finset
variable {L I J : Type*} [DecidableEq L] [Fintype I] [Fintype J]

/-- Kernel profile at `x` and exponent `k`, computed from block labels and sizes. -/
private def blockProfile (a : I → L) (r : I → ℕ) (x : L) (k : ℕ) : ℕ :=
  ∑ i, if a i = x then min (r i) k else 0

private theorem blockProfile_succ (a : I → L) (r : I → ℕ) (x : L) (k : ℕ) :
    blockProfile a r x (k + 1) = blockProfile a r x k +
      ∑ i, if a i = x ∧ k < r i then 1 else 0 := by
  unfold blockProfile
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases h : a i = x
  · simp only [h, ite_true, true_and]
    split <;> omega
  · simp [h]

/-- The block-pair sum is the sum of products of successive kernel-profile increments.
Only the right-hand blocks need to be covered by `S` and bounded by `N`. -/
private theorem blockPairSum_eq_sum_kernelIncrements (a : I → L) (b : J → L) (r : I → ℕ) (s : J → ℕ)
    (S : Finset L) (N : ℕ) (hb : ∀ j, b j ∈ S) (hs : ∀ j, s j ≤ N) :
    (∑ j, ∑ i, if a i = b j then min (r i) (s j) else 0) =
      ∑ x ∈ S, ∑ k ∈ range N,
        (blockProfile a r x (k + 1) - blockProfile a r x k) *
        (blockProfile b s x (k + 1) - blockProfile b s x k) := by
  let d (x : L) (k : ℕ) := blockProfile a r x (k + 1) - blockProfile a r x k
  have hcol (x : L) (j : J) :
      (∑ k ∈ range N, d x k * (if b j = x ∧ k < s j then 1 else 0)) =
        if b j = x then blockProfile a r x (s j) else 0 := by
    by_cases h : b j = x
    · simp only [h, true_and, ite_true, mul_ite, mul_one, mul_zero, ← sum_filter]
      have hr : (range N).filter (fun k ↦ k < s j) = range (s j) := by
        ext k
        simp only [mem_filter, mem_range]
        have := hs j
        omega
      have hm : Monotone (blockProfile a r x) := monotone_nat_of_le_succ fun k ↦ by
        rw [blockProfile_succ]
        exact Nat.le_add_right ..
      rw [hr, sum_range_tsub hm]
      simp [blockProfile]
    · simp [h]
  symm
  calc
    _ = ∑ x ∈ S, ∑ j, ∑ k ∈ range N, d x k * (if b j = x ∧ k < s j then 1 else 0) := by
      refine sum_congr rfl fun x _ ↦ ?_
      change (∑ k ∈ range N, d x k * (_ - _)) = _
      simp_rw [blockProfile_succ b s, Nat.add_sub_cancel_left, mul_sum]
      exact sum_comm
    _ = ∑ j, ∑ x ∈ S, if b j = x then blockProfile a r x (s j) else 0 := by
      simp_rw [hcol]
      exact sum_comm
    _ = _ := by
      refine sum_congr rfl fun j _ ↦ ?_
      rw [sum_ite_eq, ite_eq_left (hb j)]
      rfl

end Combinatorics

private theorem chain_of_matrix (B : End K W) {n : ℕ} (s : Fin n → ℕ) (β : Fin n → K)
    (w : Basis (Σ j, Fin (s j + 1)) K W) (hB : toMatrix w w B = blockDiagonal' fun j =>
      jordanBlock (s j + 1) (β j)) :
    (∀ j, B (w ⟨j, 0⟩) = β j • w ⟨j, 0⟩) ∧ ∀ j (u : Fin (s j)),
      B (w ⟨j, u.succ⟩) = β j • w ⟨j, u.succ⟩ + w ⟨j, u.castSucc⟩ := by
  classical
  let image (j : Fin n) (t : Fin (s j + 1)) : W := Fin.cases (β j • w ⟨j, 0⟩)
    (fun u => β j • w ⟨j, u.succ⟩ + w ⟨j, u.castSucc⟩) t
  let F := w.constr K fun ⟨j, t⟩ => image j t
  have h₀ (j) : F (w ⟨j, 0⟩) = β j • w ⟨j, 0⟩ := by simp [F, image]
  have h₁ (j) (u : Fin (s j)) : F (w ⟨j, u.succ⟩) = β j • w ⟨j, u.succ⟩ + w ⟨j, u.castSucc⟩ := by
    simp [F, image]
  have eqn : B = F := (toMatrix w w).injective <| hB.trans
    (LinearMap.toMatrix_eq_blockDiagonal_jordanBlock s w F β h₀ h₁).symm
  rw [eqn]; exact ⟨h₀, h₁⟩

private theorem shifted_nullity_eq_profile [DecidableEq K] (A : End K V) {m : ℕ}
    (r : Fin m → ℕ) (α : Fin m → K)
    (v : Basis (Σ i, Fin (r i + 1)) K V) (hA : toMatrix v v A = blockDiagonal' fun i =>
      jordanBlock (r i + 1) (α i)) (x : K) (t : ℕ) :
    finrank K (ker ((A - x • 1) ^ t)) = ∑ i, if α i = x then min (r i + 1) t else 0 := by
  rw [nullity_blocks A (fun i => r i + 1) v _ hA]
  exact Finset.sum_congr rfl fun i _ => Matrix.finrank_ker_jordanBlock_sub_smul_pow ..

/-- **Dimension of the intertwiner space from two Jordan bases.**
A block of $A$ of size $r$ and a block of $B$ of size $s$ contribute $\min(r,s)$ to the dimension
of the maps $X$ satisfying $AX=XB$ if their eigenvalues agree, and zero otherwise. Sum over all
pairs of blocks, counting repeated blocks separately. The two ambient dimensions may differ.

Source: S. P. Glasby and C. E. Praeger, *On the parameters of intertwining codes*,
Ars Math. Contemp. 16 (2019), 49–58, Theorems 2.8–2.9, p. 52,
[DOI](https://doi.org/10.26493/1855-3974.1547.454);
[arXiv:1711.04104v2, pp. 4–5](https://arxiv.org/pdf/1711.04104v2#page=4).
This is the split case of their rectangular matrix formula, stated in arbitrary Jordan bases. -/
public theorem finrank_intertwinerSpace_of_jordanBases [DecidableEq K]
    (A : End K V) (B : End K W) {m n : ℕ}
    (r : Fin m → ℕ) (s : Fin n → ℕ) (α : Fin m → K) (β : Fin n → K)
    (v : Basis (Σ i, Fin (r i + 1)) K V) (w : Basis (Σ j, Fin (s j + 1)) K W)
    (hA : toMatrix v v A = blockDiagonal' fun i => jordanBlock (r i + 1) (α i))
    (hB : toMatrix w w B = blockDiagonal' fun j => jordanBlock (s j + 1) (β j)) :
    finrank K (intertwinerSpace A B) =
      ∑ j, ∑ i, if α i = β j then min (r i + 1) (s j + 1) else 0 := by
  let _ := Module.Finite.of_basis v
  obtain ⟨h₀, h₁⟩ := chain_of_matrix B s β w hB
  rw [finrank_sylv_chain A B s β w h₀ h₁]
  exact Finset.sum_congr rfl fun j _ => shifted_nullity_eq_profile A r α v hA _ _

variable [FiniteDimensional K V] [FiniteDimensional K W]

/-- **Dimension of a Sylvester solution space from successive nullities.**
Let $A$ and $B$ be endomorphisms of finite-dimensional spaces $V$ and $W$ over the same field,
and suppose the characteristic polynomials of $A$ and $B$ both split over that field. For each
distinct root $x$ of the characteristic polynomial of $B$, counted once whatever its
multiplicity, and each $k$ from zero to one less than the dimension of $W$, multiply the
increments in nullity from exponent $k$ to $k+1$ for $A-xI$ and $B-xI$. The sum of these
products is the dimension of the space of linear maps $X:W\to V$ satisfying $AX=XB$. No Jordan
bases are inputs.

Source: S. P. Glasby and C. E. Praeger, *On the parameters of intertwining codes*,
Ars Math. Contemp. 16 (2019), 49–58, Theorems 2.8–2.9, p. 52, and Theorem 3.1, p. 54,
[DOI](https://doi.org/10.26493/1855-3974.1547.454);
[arXiv:1711.04104v2, pp. 4–6](https://arxiv.org/pdf/1711.04104v2#page=4).
They give the split block-pair count and the equivalent sum for conjugate partitions at each
common eigenvalue. The formulation in terms of kernels of the two original maps is derived here. -/
public theorem finrank_intertwinerSpace_eq_sum_nullity_increments [DecidableEq K]
    (A : End K V) (B : End K W)
    (hA : A.charpoly.Splits) (hB : B.charpoly.Splits) :
    let νA (x : K) (k : ℕ) := finrank K (ker ((A - x • 1) ^ k))
    let νB (x : K) (k : ℕ) := finrank K (ker ((B - x • 1) ^ k))
    finrank K (intertwinerSpace A B) = ∑ x ∈ B.charpoly.roots.toFinset,
      ∑ k ∈ Finset.range (finrank K W), (νA x (k + 1) - νA x k) * (νB x (k + 1) - νB x k) := by
  intro νA νB
  obtain ⟨m, r, α, v, _, _, hmat⟩ := A.exists_jordanBasis_of_charpoly_splits hA
  obtain ⟨n, s, β, w, h₀, _, hmat'⟩ := B.exists_jordanBasis_of_charpoly_splits hB
  have hroot (j) : β j ∈ B.charpoly.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots B.charpoly_monic.ne_zero,
      ← B.hasEigenvalue_iff_isRoot_charpoly]
    exact hasEigenvalue_of_hasEigenvector (x := w ⟨j, 0⟩)
      ⟨mem_eigenspace_iff.mpr (h₀ j), w.ne_zero _⟩
  have hsize (j) : s j + 1 ≤ finrank K W := by
    rw [finrank_eq_card_basis w, Fintype.card_sigma]
    simpa only [Fintype.card_fin] using
      (Finset.single_le_sum (f := fun i => Fintype.card (Fin (s i + 1)))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  rw [finrank_intertwinerSpace_of_jordanBases A B r s α β v w hmat hmat']
  have ha (x k) : νA x k = blockProfile α (fun i => r i + 1) x k :=
    shifted_nullity_eq_profile A r α v hmat x k
  have hb (x k) : νB x k = blockProfile β (fun j => s j + 1) x k :=
    shifted_nullity_eq_profile B s β w hmat' x k
  simp_rw [ha, hb]
  exact blockPairSum_eq_sum_kernelIncrements α β _ _ _ _ hroot hsize

/-- **Dimension of the centralizer of a split endomorphism.**
Let $A$ be an endomorphism of a finite-dimensional space $V$ whose characteristic polynomial
splits over the field. For each distinct eigenvalue $x$ and each $k$ from zero to one less than
the dimension of $V$, square the difference between the nullities of $(A-xI)^{k+1}$ and
$(A-xI)^k$.
The sum of these squares is the dimension of the centralizer algebra of $A$.
Repeated eigenvalues and arbitrary Jordan blocks are allowed.

Source: S. P. Glasby and C. E. Praeger, *On the parameters of intertwining codes*,
Ars Math. Contemp. 16 (2019), 49–58, Theorems 2.8 and 3.1, pp. 52, 54,
[DOI](https://doi.org/10.26493/1855-3974.1547.454);
[arXiv:1711.04104v2, pp. 4–6](https://arxiv.org/pdf/1711.04104v2#page=4).
The nullity formula is derived here by taking the same operator on both sides. -/
public theorem finrank_centralizer_singleton_eq_sum_nullity_increments [DecidableEq K] (A : End K V)
    (hA : A.charpoly.Splits) :
    let ν (x : K) (k : ℕ) := finrank K (ker ((A - x • 1) ^ k))
    finrank K (Subalgebra.centralizer K {A}) = ∑ x ∈ A.charpoly.roots.toFinset,
      ∑ k ∈ Finset.range (finrank K V), (ν x (k + 1) - ν x k) ^ 2 := by
  intro ν
  have hspace : (Subalgebra.centralizer K {A}).toSubmodule = intertwinerSpace A A := by
    ext X
    rw [mem_intertwinerSpace_iff]
    change X ∈ Subalgebra.centralizer K {A} ↔ A * X = X * A
    simp [Subalgebra.mem_centralizer_iff]
  change finrank K (Subalgebra.centralizer K {A}).toSubmodule = _
  rw [hspace]
  simpa only [sq] using finrank_intertwinerSpace_eq_sum_nullity_increments A A hA hA

end Module.End
