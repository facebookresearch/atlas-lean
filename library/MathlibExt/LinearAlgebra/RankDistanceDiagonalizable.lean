/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import MathlibExt.Analysis.Control.PolePlacement
import MathlibExt.LinearAlgebra.Matrix.JordanNormalForm

/-!
# Minimum rank of a perturbation to a diagonalizable operator

A nontrivial Jordan block means a block of size at least two. The obstruction at an eigenvalue
is the number of nontrivial chains at that eigenvalue. For the upper bound, put nontrivial
blocks in groups with distinct eigenvalues in each group. Each such group is cyclic. Over an
infinite field $K$, pole placement gives it a simple split spectrum by a perturbation of rank
at most one. Size-one blocks can be left unchanged.
-/

open Module LinearMap
open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted
namespace DiagonalizationDistance
private abbrev JB {K : Type*} [Field K] (s : ℕ) (u : K) := (jordanBlock s u).mulVecLin
private abbrev Diag {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (D : End K V) :=
  ∃ (b : Basis (Fin (finrank K V)) K V) (c : Fin (finrank K V) → K), ∀ j, D (b j) = c j • b j
private abbrev Near {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (A : End K V) (k : ℕ) :=
  ∃ D : End K V, Diag D ∧ finrank K (range (A - D)) ≤ k
end DiagonalizationDistance

open Polynomial

namespace DiagonalizationDistance

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- For a scalar `u`, if the kernel and the range of `D - u • 1` are complementary, then the
dimension of the intersection of the range and the kernel of `A - u • 1` is at most the rank
of `A - D`. -/
private theorem lowerBound_of_isCompl (A D : End K V) (u : K)
    (hEF : IsCompl (ker (D - u • 1)) (range (D - u • 1))) :
    finrank K (range (A - u • 1) ⊓ ker (A - u • 1) : Submodule K V) ≤
      finrank K (range (A - D)) := by
  let T := D - u • 1
  let S := A - u • 1
  let X := range S ⊓ ker S
  let C := range (A - D)
  let F := range T
  have hsum (x : V) : S x = (A - D) x + T x := by
    simp [S, T]
  -- This is containment of the images modulo F, written without choosing a projection.
  have hsup : X ⊔ F ≤ C ⊔ F := by
    refine sup_le ?_ le_sup_right
    intro x hx
    obtain ⟨y, hy⟩ := hx.1
    rw [← hy, hsum]
    exact Submodule.add_mem_sup ⟨y, rfl⟩ ⟨y, rfl⟩
  -- On X ∩ F, T agrees with -(A-D), so its image is in C ∩ F.
  let L : (X ⊓ F : Submodule K V) →ₗ[K] (C ⊓ F : Submodule K V) :=
    (T.domRestrict (X ⊓ F)).codRestrict (C ⊓ F) fun x ↦ by
      have hx : S x = 0 := x.property.1.2
      have h : T x = -((A - D) x) := by rw [hsum] at hx; exact eq_neg_of_add_eq_zero_right hx
      exact ⟨h ▸ C.neg_mem (show (A - D) x ∈ C from ⟨x, rfl⟩), ⟨x, rfl⟩⟩
  have hL : Function.Injective L := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hTx : T x = 0 := congrArg Subtype.val hx
    apply Subtype.ext
    exact Submodule.disjoint_def.mp hEF.disjoint (x : V) (mem_ker.mpr hTx) x.property.2
  have h₁ := Submodule.finrank_mono hsup
  have h₂ := LinearMap.finrank_le_finrank_of_injective hL
  have hX := Submodule.finrank_sup_add_finrank_inf_eq X F
  have hC := Submodule.finrank_sup_add_finrank_inf_eq C F
  change finrank K X ≤ finrank K C
  omega

/-- An eigenbasis splits the kernel and the range of every scalar shift. -/
private theorem isCompl_ker_range_of_diag {D : End K V} (hD : Diag D) (u : K) :
    IsCompl (ker (D - u • 1)) (range (D - u • 1)) := by
  obtain ⟨b, c, hb⟩ := hD
  let T := D - u • 1
  have hT (i) : T (b i) = (c i - u) • b i := by simp [T, sub_smul, hb]
  have htop : ker T ⊔ range T = ⊤ := by
    apply (Submodule.eq_top_iff_forall_basis_mem b).mpr
    intro i
    by_cases h : c i = u
    · exact Submodule.mem_sup_left (mem_ker.mpr (by simp [hT, h]) : b i ∈ ker T)
    · apply Submodule.mem_sup_right
      refine ⟨(c i - u)⁻¹ • b i, ?_⟩
      simp [hT, smul_smul, sub_ne_zero.mpr h]
  refine ⟨disjoint_iff.mpr (Submodule.finrank_eq_zero.mp ?_), codisjoint_iff.mpr htop⟩
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (ker T) (range T)
  rw [htop, finrank_top] at hdim
  have hrank := T.finrank_range_add_finrank_ker
  change finrank K (ker T ⊓ range T : Submodule K V) = 0
  omega

/-- The defect at any scalar bounds the rank distance to every diagonalizable endomorphism. -/
private theorem lowerBound_of_diag (A D : End K V) (hD : Diag D) (u : K) :
    finrank K (range (A - u • 1) ⊓ ker (A - u • 1) : Submodule K V) ≤
      finrank K (range (A - D)) :=
  lowerBound_of_isCompl A D u (isCompl_ker_range_of_diag hD u)

end DiagonalizationDistance

namespace DiagonalizationDistance

variable {K I : Type*} [Field K]

/-- Local Taylor coefficients, ordered from highest to lowest in each block. -/
private noncomputable def jetMap (d : I → ℕ) (a : I → K) :
    K[X] →ₗ[K] ((i : I) → Fin (d i + 1) → K) :=
  LinearMap.pi fun i ↦ LinearMap.pi fun j ↦ (lcoeff K (d i - j.val)).comp (taylor (a i))

private theorem jb_coeff (d : ℕ) (u : K) (p : K[X]) :
    JB (d + 1) u (fun j ↦ p.coeff (d - j.val)) =
      fun j ↦ ((X + C u) * p).coeff (d - j.val) := by
  classical
  funext j
  change (∑ k, jordanBlock (d + 1) u j k * p.coeff (d - k.val)) = _
  refine Fin.lastCases ?_ (fun r ↦ ?_) j
  · have h (k : Fin (d + 1)) : jordanBlock (d + 1) u (Fin.last d) k =
        if k = Fin.last d then u else 0 := by
      have hk : ¬ d + 1 = k.val := by omega
      simp [jordanBlock, hk, eq_comm]
    simp [h, ite_mul, add_mul]
  · have h (k : Fin (d + 1)) : jordanBlock (d + 1) u r.castSucc k =
        (if k = r.succ then 1 else 0) + (if k = r.castSucc then u else 0) := by
      have hs : r.val + 1 = k.val ↔ k = r.succ := by simp [Fin.ext_iff, eq_comm]
      by_cases he : k = r.succ
      · subst k
        simp [jordanBlock, Fin.ext_iff]
      · simp [jordanBlock, hs, he, eq_comm]
    have hd : d - r.val = (d - r.succ.val) + 1 := by simp only [Fin.val_succ]; omega
    simp only [h, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.val_castSucc, coeff_add, coeff_C_mul]
    rw [hd, coeff_X_mul]

private theorem jetMap_X_pow (d : I → ℕ) (a : I → K) (n : ℕ) :
    jetMap d a (X ^ n) = ((piMap fun i ↦ JB (d i + 1) (a i)) ^ n) (jetMap d a 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' _ n, pow_succ' _ n, mul_apply_eq_comp, ← ih]
    funext i
    change (fun j : Fin (d i + 1) ↦ (taylor (a i) (X * X ^ n)).coeff (d i - j.val)) = _
    rw [taylor_mul, taylor_X, ← jb_coeff]
    rfl

private theorem dvd_of_jetMap_eq_zero (d : I → ℕ) (a : I → K) {p : K[X]}
    (hp : jetMap d a p = 0) (i : I) : (X - C (a i)) ^ (d i + 1) ∣ p := by
  have ht : X ^ (d i + 1) ∣ taylor (a i) p := by
    apply X_pow_dvd_iff.mpr
    intro m hm
    let j : Fin (d i + 1) := ⟨d i - m, by omega⟩
    have h := congrFun (congrFun hp i) j
    change (taylor (a i) p).coeff (d i - (d i - m)) = 0 at h
    rwa [show d i - (d i - m) = m by omega] at h
  obtain ⟨q, hq⟩ := ht
  refine ⟨taylor (-(a i)) q, (taylor_injective (a i)) ?_⟩
  simpa only [taylor_mul, taylor_pow, taylor_X_sub_C, taylor_taylor, add_neg_cancel,
    taylor_zero] using hq

/-- For a finite family of Jordan blocks with distinct eigenvalues, the first `finrank` powers
of the block map applied to the tuple of last basis vectors span the product, even for an empty
family. -/
private theorem span_pow_piMap_JB [Finite I] (d : I → ℕ) (a : I → K) (ha : Function.Injective a) :
    Submodule.span K (Set.range (fun j : Fin (finrank K ((i : I) → Fin (d i + 1) → K)) ↦
      ((piMap fun i ↦ JB (d i + 1) (a i)) ^ j.val)
        (fun i ↦ Pi.single (Fin.last (d i)) 1))) = ⊤ := by
  classical
  let _ := Fintype.ofFinite I
  let n := finrank K ((i : I) → Fin (d i + 1) → K)
  have hone : jetMap d a 1 = fun i ↦ Pi.single (Fin.last (d i)) 1 := by
    funext i j
    change (taylor (a i) 1).coeff (d i - j.val) = _
    by_cases hj : j = Fin.last (d i)
    · subst j
      simp
    · have hne : d i - j.val ≠ 0 := by
        have hv : j.val ≠ d i := fun h ↦ hj (Fin.ext h)
        omega
      simp only [taylor_one, coeff_C, ite_eq_right hne, Pi.single_eq_of_ne hj]
  rw [← hone]
  apply LinearIndependent.span_eq_top_of_card_eq_finrank' _ (Fintype.card_fin n)
  simp_rw [← jetMap_X_pow]
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let p : K[X] := ∑ k : Fin n, c k • X ^ k.val
  have hp : jetMap d a p = 0 := by simpa [p] using hc
  let f : I → K[X] := fun i ↦ (X - C (a i)) ^ (d i + 1)
  have hdiv : (∏ i, f i) ∣ p := by
    refine Fintype.prod_dvd_of_coprime (fun i j hij ↦ ?_) (dvd_of_jetMap_eq_zero d a hp)
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (ha.ne hij)).isUnit).pow
  have hdeg : (∏ i, f i).natDegree = n := by
    rw [natDegree_prod_of_monic Finset.univ f (fun i _ ↦ (monic_X_sub_C (a i)).pow _)]
    simp [f, n, Module.finrank_pi_fintype]
  have hzero : p = 0 := by
    by_contra hne
    have hle := natDegree_le_of_dvd hdiv hne
    rw [hdeg] at hle
    apply leadingCoeff_ne_zero.mpr hne
    let m := p.natDegree
    change (∑ k : Fin n, c k • (X : K[X]) ^ k.val).coeff m = 0
    rw [finsetSum_coeff]
    exact Finset.sum_eq_zero fun k _ ↦ by
      have hmk : m ≠ k.val := (k.isLt.trans_le hle).ne'
      simp [coeff_X_pow, hmk]
  intro j
  have he := congrArg (fun q : K[X] ↦ q.coeff j.val) hzero
  simpa [p, finsetSum_coeff, coeff_X_pow, ← Fin.ext_iff] using he

/-- A product of a finite family of Jordan blocks with distinct eigenvalues is cyclic. -/
private theorem exists_cyclic_piMap_JB [Finite I] (d : I → ℕ) (a : I → K)
    (ha : Function.Injective a) :
    ∃ v, Submodule.span K (Set.range (fun j : Fin (finrank K ((i : I) → Fin (d i + 1) → K)) ↦
      ((piMap fun i ↦ JB (d i + 1) (a i)) ^ j.val) v)) = ⊤ :=
  ⟨_, span_pow_piMap_JB d a ha⟩

end DiagonalizationDistance

namespace DiagonalizationDistance

/-- A cyclic endomorphism of a finite-dimensional space over an infinite field differs from one
with an eigenbasis by an endomorphism of rank at most one. -/
private theorem near_one_of_cyclic {K V : Type*} [Field K] [Infinite K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (A : End K V) (b : V)
    (hb : Submodule.span K (Set.range fun j : Fin (finrank K V) => (A ^ j.val) b) = ⊤) :
    Near A 1 := by
  classical
  let μ : Fin (finrank K V) → K := fun i => Infinite.natEmbedding K i.val
  have hμ : Function.Injective μ := (Infinite.natEmbedding K).injective.comp Fin.val_injective
  let P : K[X] := ∏ i, (X - C (μ i))
  obtain ⟨f, hf⟩ := MathlibExt.Analysis.Control.exists_charpoly_add_smulRight_eq A b hb P
    (monic_prod_X_sub_C μ Finset.univ) (by simp [P])
  let D := A + f.smulRight b
  refine ⟨D, ?_, ?_⟩
  · have he (i : Fin (finrank K V)) : D.HasEigenvalue (μ i) := by
      apply (D.hasEigenvalue_iff_isRoot_charpoly (μ i)).2
      change (A + f.smulRight b).charpoly.IsRoot (μ i)
      rw [hf]
      exact (isRoot_prod _ _ _).2 ⟨i, Finset.mem_univ i, by simp⟩
    choose v hv using fun i => (he i).exists_hasEigenvector
    have hli := D.eigenvectors_linearIndependent' μ hμ v hv
    refine ⟨basisOfLinearIndependentOfCardEqFinrank' v hli (by simp), μ, fun i => ?_⟩
    simpa only [coe_basisOfLinearIndependentOfCardEqFinrank'] using (hv i).apply_eq_smul
  · have hsub : range (A - D) ≤ Submodule.span K {b} := by
      rintro _ ⟨x, rfl⟩
      simpa [D] using (Submodule.span K {b}).neg_mem
        ((Submodule.span K {b}).smul_mem (f x) (Submodule.subset_span (Set.mem_singleton b)))
    apply (Submodule.finrank_mono hsub).trans
    simpa using (finrank_span_le_card (R := K) ({b} : Set V))

end DiagonalizationDistance

namespace DiagonalizationDistance

variable {K : Type*} [Field K]

private theorem diag_of_eigenbasis {V I : Type*} [AddCommGroup V] [Module K V] [Finite I]
    {D : End K V} (b : Basis I K V) (c : I → K) (h : ∀ i, D (b i) = c i • b i) : Diag D := by
  let _ := Fintype.ofFinite I
  let e := Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm
  exact ⟨b.reindex e, fun i => c (e.symm i), fun i => by
    simpa only [Basis.reindex_apply] using h (e.symm i)⟩

/-- Independent diagonal approximations glue over a finite product, with additive rank budget. -/
private theorem near_pi {J : Type*} [Fintype J] {V : J → Type*} [∀ j, AddCommGroup (V j)]
    [∀ j, Module K (V j)] [∀ j, FiniteDimensional K (V j)] (A : ∀ j, End K (V j))
    (k : J → ℕ) (h : ∀ j, Near (A j) (k j)) : Near (piMap A) (∑ j, k j) := by
  classical
  choose D hD hr using h
  choose b c hb using hD
  refine ⟨piMap D, ?_, ?_⟩
  · apply diag_of_eigenbasis (Pi.basis b) (fun q => c q.1 q.2)
    rintro ⟨j, i⟩
    rw [Pi.basis_apply]
    funext l
    change D l (Pi.single j (b j i) l) = c j i • Pi.single j (b j i) l
    by_cases hl : l = j
    · subst l
      simpa using hb j i
    · simp [Pi.single_eq_of_ne hl]
  · let F j := A j - D j
    let inc := piMap (fun j => (range (F j)).subtype)
    let res := piMap (fun j => (F j).rangeRestrict)
    have factor : piMap A - piMap D = inc.comp res := rfl
    have onto : Function.Surjective res := by
      intro y
      choose x hx using fun j => (y j).property
      exact ⟨x, funext fun j => Subtype.ext (hx j)⟩
    have inj : Function.Injective inc := by
      intro x y he
      exact funext fun j => Subtype.ext (congrFun he j)
    rw [factor, range_comp_of_range_eq_top _ (range_eq_top.mpr onto), finrank_range_of_inj inj,
      finrank_pi_fintype]
    exact Finset.sum_le_sum fun j _ => hr j

/-- Pull an approximation back through a linear equivalence intertwining the endomorphisms. -/
private theorem near_pull {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) {A : End K V} {B : End K W} {t : ℕ}
    (h : ∀ x, e (A x) = B (e x)) (ht : Near B t) : Near A t := by
  obtain ⟨D, ⟨b, c, hb⟩, hr⟩ := ht
  refine ⟨e.symm.conj D, ?_, ?_⟩
  · apply diag_of_eigenbasis (b.map e.symm) c
    intro i
    simp [hb]
  · have hA : A = e.symm.conj B := by
      ext x
      apply e.injective
      simpa using h x
    rw [hA, ← map_sub, LinearEquiv.symm_conj_apply, LinearEquiv.range_comp, range_comp,
      LinearEquiv.finrank_map_eq]
    exact hr

end DiagonalizationDistance

namespace DiagonalizationDistance

universe u

/-- Use a common enumeration for each eigenvalue, not a separate enumeration for each block. -/
private theorem exists_block_colors {K : Type*} {m t : ℕ} (d : Fin m → ℕ) (a : Fin m → K)
    (ht : ∀ i, Nat.card {j : Fin m // a j = a i ∧ 1 ≤ d j} ≤ t) :
    ∃ col : Fin m → Fin t ⊕ {j : Fin m // d j = 0},
      (∀ q : Fin t, Function.Injective (fun i : {j // col j = .inl q} => a i.1)) ∧
      (∀ z : {j : Fin m // d j = 0}, ∀ i, col i = .inr z → i = z.1) := by
  classical
  let F (x : K) := {j : Fin m // a j = x ∧ 1 ≤ d j}
  let slot (x : K) (i : F x) : Fin t :=
    ((Finite.equivFin (F x)) i).castLE (by simpa only [← i.2.1] using ht i.1)
  have inj (x : K) : Function.Injective (slot x) := by
    intro i j h
    apply (Finite.equivFin (F x)).injective
    exact Fin.ext (congrArg (fun v : Fin t => v.val) h)
  let col (i : Fin m) : Fin t ⊕ {j : Fin m // d j = 0} :=
    if h : 1 ≤ d i then .inl (slot (a i) ⟨i, rfl, h⟩) else .inr ⟨i, by omega⟩
  have col_slot (x : K) (i : F x) : col i.1 = .inl (slot x i) := by
    rcases i with ⟨i, hi, hd⟩
    subst x
    simp [col, hd]
  refine ⟨col, ?_, ?_⟩
  · intro q
    have pos (i : {j // col j = .inl q}) : 1 ≤ d i.1 := by
      by_contra h
      have hi := i.2
      simp [col, h] at hi
    intro i j hij
    let p : F (a j.1) := ⟨i.1, hij, pos i⟩
    let r : F (a j.1) := ⟨j.1, rfl, pos j⟩
    have hpr : slot _ p = slot _ r := Sum.inl.inj <|
      (col_slot _ p).symm.trans (i.2.trans (j.2.symm.trans (col_slot _ r)))
    exact Subtype.ext (congrArg (fun v : F (a j.1) => v.val) (inj _ hpr))
  · rintro ⟨z, hz⟩ i hi
    by_cases h : 1 ≤ d i
    · simp [col, h] at hi
    · simpa [col, h] using hi

/-- Unpack the product over the color fibers by evaluating each index at its own color. -/
private def unpackColors {K I C : Type*} [Field K] (col : I → C) (V : I → Type*)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] :
    ((c : C) → (i : {j // col j = c}) → V i.1) ≃ₗ[K] ((i : I) → V i) where
  toFun f i := f (col i) ⟨i, rfl⟩
  invFun f _ i := f i.1
  left_inv f := by funext c ⟨i, hi⟩; subst c; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem jb_scalar_of_zero {K : Type*} [Field K] {n : ℕ} (hn : n = 0) (x : K)
    (v : Fin (n + 1) → K) : JB (n + 1) x v = x • v := by
  subst n
  funext i
  have hi : i = 0 := Fin.ext (by omega)
  simp [hi, JB, Matrix.mulVec, dotProduct, jordanBlock]

/-- Over an infinite field, a product of Jordan blocks differs from an endomorphism with an
eigenbasis by an endomorphism whose rank is at most the largest number of blocks of size at
least two sharing one eigenvalue. The empty family gives zero. -/
private theorem near_piMap_jordanBlocks {K : Type u} [Field K] [Infinite K] {m : ℕ}
    (d : Fin m → ℕ) (a : Fin m → K) :
    Near (piMap fun i => JB (d i + 1) (a i))
      (Finset.univ.sup fun i : Fin m => Nat.card {j : Fin m // a j = a i ∧ 1 ≤ d j}) := by
  classical
  let t := Finset.univ.sup fun i : Fin m => Nat.card {j : Fin m // a j = a i ∧ 1 ≤ d j}
  obtain ⟨col, hinj, hsingle⟩ := exists_block_colors (t := t) d a
    (fun i => Finset.le_sup (f := fun q => Nat.card {j : Fin m // a j = a q ∧ 1 ≤ d j})
      (Finset.mem_univ i))
  let C := Fin t ⊕ {j : Fin m // d j = 0}
  let F (c : C) := {i // col i = c}
  let V (i : Fin m) := Fin (d i + 1) → K
  let W (c : C) := (i : F c) → V i.1
  let A (c : C) : End K (W c) := piMap fun i : F c => JB (d i.1 + 1) (a i.1)
  let k : C → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)
  have hk (c : C) : Near (A c) (k c) := by
    cases c with
    | inl q =>
      obtain ⟨v, hv⟩ := exists_cyclic_piMap_JB (fun i : F (.inl q) => d i.1)
        (fun i => a i.1) (hinj q)
      exact near_one_of_cyclic (A (.inl q)) v hv
    | inr z =>
      let b := Module.finBasis K (W (.inr z))
      refine ⟨A (.inr z), ⟨b, fun _ => a z.1, ?_⟩, ?_⟩
      · intro j
        funext i
        have hi := hsingle z i.1 i.2
        change JB (d i.1 + 1) (a i.1) (b j i) = a z.1 • (b j i)
        rw [← hi]
        exact jb_scalar_of_zero (hi.symm ▸ z.2) _ _
      · change finrank K (range (A (.inr z) - A (.inr z))) ≤ 0
        simp
  have hn := near_pi A k hk
  have hsum : (∑ c : C, k c) = t := by simp [C, k, Fintype.sum_sum_type]
  rw [hsum] at hn
  exact near_pull (unpackColors (K := K) col V).symm (fun _ => rfl) hn

end DiagonalizationDistance

namespace DiagonalizationDistance
open Module LinearMap
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Let `b` be a basis of Jordan chains for `A`, with chain `i` of length `d i + 1` and
eigenvalue `a i`. For every scalar `u`, the number of chains of length at least two with
eigenvalue `u` is at most the dimension of the intersection of the range and the kernel of
`A - u • 1`. -/
private theorem count_le_finrank_inf (A : End K V) {k : ℕ} (d : Fin k → ℕ) (a : Fin k → K)
    (b : Basis (Σ i, Fin (d i + 1)) K V) (hz : ∀ i, A (b ⟨i, 0⟩) = a i • b ⟨i, 0⟩)
    (hs : ∀ i (j : Fin (d i)), A (b ⟨i, j.succ⟩) = a i • b ⟨i, j.succ⟩ + b ⟨i, j.castSucc⟩)
    (u : K) : Nat.card {j : Fin k // a j = u ∧ 1 ≤ d j} ≤
      finrank K (range (A - u • 1) ⊓ ker (A - u • 1) : Submodule K V) := by
  classical
  let _ := Module.Finite.of_basis b
  let I := {j : Fin k // a j = u ∧ 1 ≤ d j}
  let head (j : I) : Σ i, Fin (d i + 1) := ⟨j.val, 0⟩
  have hi : Function.Injective head := fun _ _ h => Subtype.ext (congrArg Sigma.fst h)
  have hle : Submodule.span K (Set.range (b ∘ head)) ≤ range (A - u • 1) ⊓ ker (A - u • 1) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    let l : Fin (d j.val) := ⟨0, j.property.2⟩
    have hcast : l.castSucc = 0 := Fin.ext rfl
    refine ⟨⟨b ⟨j.val, l.succ⟩, ?_⟩, ?_⟩
    · change A (b ⟨j.val, l.succ⟩) - u • b ⟨j.val, l.succ⟩ = b ⟨j.val, 0⟩
      rw [hs, j.property.1, hcast, add_sub_cancel_left]
    · change A (b ⟨j.val, 0⟩) - u • b ⟨j.val, 0⟩ = 0
      rw [hz, j.property.1, sub_self]
  have h := Submodule.finrank_mono hle
  rw [finrank_span_eq_card (b.linearIndependent.comp head hi)] at h
  exact Nat.card_eq_fintype_card (α := I) ▸ h

private theorem coordinates (A : End K V) {k : ℕ} (d : Fin k → ℕ) (a : Fin k → K)
    (b : Basis (Σ i, Fin (d i + 1)) K V) (hz : ∀ i, A (b ⟨i, 0⟩) = a i • b ⟨i, 0⟩)
    (hs : ∀ i (j : Fin (d i)), A (b ⟨i, j.succ⟩) = a i • b ⟨i, j.succ⟩ + b ⟨i, j.castSucc⟩) :
    ∃ e : V ≃ₗ[K] ((i : Fin k) → Fin (d i + 1) → K),
      ∀ x, e (A x) = piMap (fun i => JB (d i + 1) (a i)) (e x) := by
  let e := b.equivFun.trans (LinearEquiv.piCurry K fun i (_ : Fin (d i + 1)) => K)
  refine ⟨e, fun x => ?_⟩
  have h := A.toMatrix_mulVec_repr b b x
  rw [LinearMap.toMatrix_eq_blockDiagonal_jordanBlock d b A a hz hs] at h
  funext i j
  change b.repr (A x) ⟨i, j⟩ = _
  rw [← congrFun h ⟨i, j⟩]
  change (∑ q : Σ l, Fin (d l + 1),
    Matrix.blockDiagonal' (fun l => jordanBlock (d l + 1) (a l)) ⟨i, j⟩ q * b.repr x q) =
    ∑ r, jordanBlock (d i + 1) (a i) j r * b.repr x ⟨i, r⟩
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp
  · intro l _ hl; simp [Matrix.blockDiagonal'_apply_ne _ _ _ hl.symm]
  · simp

end DiagonalizationDistance

namespace Module.End
open LinearMap DiagonalizationDistance
variable {K V : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]

/-- **Rank distance to diagonalizability in a Jordan basis over an infinite field.**
Let $A$ act on a finite-dimensional space over an infinite field $K$, with a Jordan basis over
$K$. The least rank of $A-D$ among all operators $D$ diagonalizable over $K$ is the maximum,
over the eigenvalues $a_i$ of the given Jordan chains, of the number of Jordan blocks of size
at least two at that eigenvalue.
Each block is counted once regardless of its length, and the maximum for an empty family is zero.

Source: L. Glebsky and L. M. Rivera, *On low rank perturbations of complex matrices and some
discrete metric spaces*, Electron. J. Linear Algebra 18 (2009), 302–316,
[DOI](https://doi.org/10.13001/1081-3810.1315),
[Theorem 2.3, pp. 304–305](https://journals.uwyo.edu/index.php/ela/article/download/631/631#page=3),
recall the rank-one interlacing theorem over any field, citing R. C. Thompson (1980), which
was not read. The distance formula for an operator with a Jordan basis over an infinite field
and its attainment are derived here, not stated in that theorem. -/
public theorem isLeast_rank_sub_diagonalizable_of_jordanBasis (A : End K V) {m : ℕ}
    (d : Fin m → ℕ) (a : Fin m → K) (b : Basis (Σ i, Fin (d i + 1)) K V)
    (h0 : ∀ i, A (b ⟨i, 0⟩) = a i • b ⟨i, 0⟩)
    (hs : ∀ i (j : Fin (d i)), A (b ⟨i, j.succ⟩) = a i • b ⟨i, j.succ⟩ + b ⟨i, j.castSucc⟩) :
    IsLeast {r : ℕ | ∃ D : End K V, (∃ (v : Basis (Fin (finrank K V)) K V)
      (c : Fin (finrank K V) → K), ∀ j, D (v j) = c j • v j) ∧ finrank K (range (A - D)) = r}
      (Finset.univ.sup fun i : Fin m => Nat.card {j : Fin m // a j = a i ∧ 1 ≤ d j}) := by
  classical
  let _ := Module.Finite.of_basis b
  let t := Finset.univ.sup fun i : Fin m => Nat.card {j : Fin m // a j = a i ∧ 1 ≤ d j}
  have lower (D : End K V) (hD : Diag D) : t ≤ finrank K (range (A - D)) := by
    apply Finset.sup_le
    intro i _
    exact (count_le_finrank_inf A d a b h0 hs (a i)).trans (lowerBound_of_diag A D hD (a i))
  obtain ⟨e, he⟩ := coordinates A d a b h0 hs
  obtain ⟨D, hD, hr⟩ := near_pull e he (near_piMap_jordanBlocks d a)
  refine ⟨⟨D, hD, le_antisymm hr (lower D hD)⟩, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  exact lower S hS

/-- **Rank distance to diagonalizability for split operators over an infinite field.**
Let $A$ act on a finite-dimensional vector space over an infinite field $K$ and suppose its
characteristic polynomial splits over $K$. Among maps $D$ with an eigenbasis over $K$, the
minimum of $\operatorname{rank}(A-D)$ is the supremum over $u\in K$ of
$\dim(\operatorname{im}(A-uI)\cap\ker(A-uI))$.

Source: L. Glebsky and L. M. Rivera, *On low rank perturbations of complex matrices and some
discrete metric spaces*, Electron. J. Linear Algebra 18 (2009), 302–316,
[DOI](https://doi.org/10.13001/1081-3810.1315),
[Theorem 2.3, pp. 304–305](https://journals.uwyo.edu/index.php/ela/article/download/631/631#page=3),
for rank-one interlacing, attributed there to R. C. Thompson (1980), which was not read. The
split infinite-field minimum in terms of the shifted kernels and images is derived here. -/
public theorem isLeast_rank_sub_diagonalizable_of_splits [FiniteDimensional K V]
    (A : End K V) (hA : A.charpoly.Splits) :
    IsLeast {r : ℕ | ∃ D : End K V, (∃ (v : Basis (Fin (finrank K V)) K V)
      (c : Fin (finrank K V) → K), ∀ j, D (v j) = c j • v j) ∧ finrank K (range (A - D)) = r}
      (⨆ u : K, finrank K (range (A - u • 1) ⊓ ker (A - u • 1) : Submodule K V)) := by
  classical
  obtain ⟨m, d, a, b, hz, hs, _⟩ := A.exists_jordanBasis_of_charpoly_splits hA
  obtain ⟨⟨D, hD, hr⟩, _⟩ := A.isLeast_rank_sub_diagonalizable_of_jordanBasis d a b hz hs
  let f (u : K) := finrank K (range (A - u • 1) ⊓ ker (A - u • 1) : Submodule K V)
  have hb : BddAbove (Set.range f) :=
    ⟨finrank K V, by rintro _ ⟨u, rfl⟩; exact Submodule.finrank_le _⟩
  have heq : finrank K (range (A - D)) = ⨆ u, f u := by
    apply le_antisymm
    · rw [hr]; apply Finset.sup_le; intro i _
      exact (count_le_finrank_inf A d a b hz hs (a i)).trans (le_ciSup hb (a i))
    · exact ciSup_le fun u => lowerBound_of_diag A D hD u
  refine ⟨⟨D, hD, heq⟩, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  exact ciSup_le fun u => lowerBound_of_diag A S hS u

end Module.End
