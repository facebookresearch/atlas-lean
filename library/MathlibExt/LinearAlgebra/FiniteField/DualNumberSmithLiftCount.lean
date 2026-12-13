/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.DualNumber
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.Linarith

/-!
# Smith types of the lifts of a fixed matrix to the dual numbers

The linear coefficient of a lift induces a map from the kernel to the cokernel of its
residue. Reducing the residue to a unit block and eliminating the pivot rows and columns
gives a Smith form. Over a finite field, with the residue fixed, the cardinality of the
lifted image identifies the number of infinitesimal pivots. Counting fibers of the induced-map
construction gives the fixed-residue count.
-/

namespace Matrix

/-- **Dual-number matrices of Smith type $(a,b)$.** Invertible row and column changes put the
matrix in the rectangular diagonal form with $a$ unit entries, then $b$ copies of
$\varepsilon$, then zeros. The sum indices label the three blocks; the reverse matrices witness
two-sided invertibility.

Source: C. Feng, R. W. Nóbrega, F. R. Kschischang and D. Silva, *Communication over
Finite-Chain-Ring Matrix Channels*, IEEE Transactions on Information Theory 60 (2014),
no. 10, 5899–5917, [DOI](https://doi.org/10.1109/TIT.2014.2346079), read in
[arXiv:1304.2523v2, §III-C, pp. 8–9](https://arxiv.org/pdf/1304.2523v2#page=8), where this
Smith form corresponds to shape $(a,a+b)$. The block-indexed formulation is defined here. -/
@[expose] public def HasDualNumberSmithType {K : Type*} [Field K] {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) (DualNumber K)) (a b : ℕ) : Prop :=
  let I := Fin a ⊕ (Fin b ⊕ Fin (m - a - b))
  let J := Fin a ⊕ (Fin b ⊕ Fin (n - a - b))
  let R := DualNumber K
  ∃ (P : Matrix I (Fin m) R) (P' : Matrix (Fin m) I R)
    (Q : Matrix (Fin n) J R) (Q' : Matrix J (Fin n) R),
    P * P' = 1 ∧ P' * P = 1 ∧ Q * Q' = 1 ∧ Q' * Q = 1 ∧
      P * X * Q = fromBlocks 1 0 0 (fromBlocks (diagonal (fun _ : Fin b => DualNumber.eps)) 0 0 0)

end Matrix

namespace Matrix.DualSmith

open scoped DualNumber

private structure Chg (R : Type*) [Semiring R] (i j : Type*) [Fintype i] [Fintype j]
    [DecidableEq i] [DecidableEq j] where
  hom : Matrix j i R
  inv : Matrix i j R
  hi : hom * inv = 1
  ih : inv * hom = 1

private abbrev Rel {R i j k l : Type*} [Semiring R] [Fintype i] [Fintype j] [Fintype k] [Fintype l]
    [DecidableEq i] [DecidableEq j] [DecidableEq k] [DecidableEq l]
    (X : Matrix i j R) (Y : Matrix k l R) :=
  ∃ (P : Chg R i k) (Q : Chg R l j), P.hom * X * Q.hom = Y

private abbrev liftM {K i j : Type*} (A B : Matrix i j K) : Matrix i j (DualNumber K) :=
  Matrix.of (fun i j => (A i j, B i j))

private abbrev J (K : Type*) [Semiring K] (a c d : ℕ) : Matrix (Fin a ⊕ Fin c) (Fin a ⊕ Fin d) K :=
  fromBlocks 1 0 0 0

private abbrev normal (K : Type*) [Field K] (a b c d : ℕ) :
    Matrix (Fin a ⊕ (Fin b ⊕ Fin c)) (Fin a ⊕ (Fin b ⊕ Fin d)) (DualNumber K) :=
  fromBlocks 1 0 0 (liftM 0 (J K b c d))

section Changes

variable {R i j k l i' j' : Type*} [Semiring R]
    [Fintype i] [Fintype j] [Fintype k] [Fintype l] [Fintype i'] [Fintype j']
    [DecidableEq i] [DecidableEq j] [DecidableEq k] [DecidableEq l]
    [DecidableEq i'] [DecidableEq j']

private def chain (p : Chg R i j) (u : Chg R j k) : Chg R i k where
  hom := u.hom * p.hom
  inv := p.inv * u.inv
  hi := calc
    _ = u.hom * (p.hom * p.inv) * u.inv := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [p.hi, Matrix.mul_one, u.hi]
  ih := calc
    _ = p.inv * (u.inv * u.hom) * p.hom := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [u.ih, Matrix.mul_one, p.ih]

private theorem rel_trans {X : Matrix i j R} {Y : Matrix k l R} {Z : Matrix i' j' R}
    (h : Rel X Y) (g : Rel Y Z) : Rel X Z := by
  obtain ⟨P, Q, h⟩ := h
  obtain ⟨S, T, g⟩ := g
  refine ⟨chain P S, chain T Q, ?_⟩
  calc
    _ = S.hom * (P.hom * X * Q.hom) * T.hom := by simp only [chain, Matrix.mul_assoc]
    _ = _ := by rw [h, g]

private theorem normal_explicit (K : Type*) [Field K] (a b c d : ℕ) :
    normal K a b c d = fromBlocks 1 0 0
      (fromBlocks (diagonal (fun _ : Fin b => (DualNumber.eps : DualNumber K))) 0 0 0) := by
  apply congrArg (fromBlocks (1 : Matrix (Fin a) (Fin a) (DualNumber K)) 0 0)
  funext i j
  rcases i with i | i <;> rcases j with j | j
  · change ((0 : K), if i = j then (1 : K) else 0) = if i = j then DualNumber.eps else 0
    split <;> rfl
  all_goals rfl

private theorem hasSmith_iff_rel {K : Type*} [Field K] {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) (DualNumber K)) (a b : ℕ) :
    X.HasDualNumberSmithType a b ↔ Rel X (normal K a b (m - a - b) (n - a - b)) := by
  rw [normal_explicit]
  constructor
  · rintro ⟨P, P', Q, Q', h₁, h₂, h₃, h₄, h⟩
    exact ⟨⟨P, P', h₁, h₂⟩, ⟨Q, Q', h₃, h₄⟩, h⟩
  · rintro ⟨P, Q, h⟩
    exact ⟨P.hom, P.inv, Q.hom, Q.inv, P.hi, P.ih, Q.hi, Q.ih, h⟩

end Changes

private noncomputable def coordChg {K i j : Type*} [Field K] [Fintype i] [Fintype j]
    [DecidableEq i] [DecidableEq j] (e : (i → K) ≃ₗ[K] (j → K)) : Chg K i j where
  hom := LinearMap.toMatrix' e.toLinearMap
  inv := LinearMap.toMatrix' e.symm.toLinearMap
  hi := by rw [← LinearMap.toMatrix'_comp]; simp
  ih := by rw [← LinearMap.toMatrix'_comp]; simp

private theorem rel_of_coords {K i j k l : Type*} [Field K]
    [Fintype i] [Fintype j] [Fintype k] [Fintype l]
    [DecidableEq i] [DecidableEq j] [DecidableEq k] [DecidableEq l]
    (X : Matrix i j K) (Y : Matrix k l K)
    (p : (i → K) ≃ₗ[K] (k → K)) (q : (j → K) ≃ₗ[K] (l → K))
    (h : ∀ x, p (X.toLin' x) = Y.toLin' (q x)) : Rel X Y := by
  refine ⟨coordChg p, coordChg q.symm, Matrix.toLin'.injective ?_⟩
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := q.surjective x
  simpa only [Matrix.toLin'_mul_apply, coordChg, Matrix.toLin'_toMatrix',
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using h x

/-- Independent row and column changes put a rectangular matrix over a field into
an identity block of size its rank, with all remaining blocks zero. -/
private theorem field_normal {K : Type*} [Field K] {m n a : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (ha : A.rank = a) : Rel A (J K a (m - a) (n - a)) := by
  classical
  let f := A.toLin'
  obtain ⟨U, hU⟩ := (LinearMap.ker f).exists_isCompl
  obtain ⟨V, hV⟩ := (LinearMap.range f).exists_isCompl
  -- In this splitting of the source, the first component of x is f(x) in the range.
  let s := LinearMap.equivProdOfSurjectiveOfIsCompl f.rangeRestrict
    ((LinearMap.ker f).projectionOnto U hU) f.range_rangeRestrict
    (Submodule.range_projectionOnto hU) (by simpa using hU)
  let t := (LinearMap.range f).prodEquivOfIsCompl V hV
  have hr : Module.finrank K (LinearMap.range f) = a := ha
  have hn := f.finrank_range_add_finrank_ker
  have hm := Submodule.finrank_add_eq_of_isCompl hV
  rw [hr, Module.finrank_fin_fun] at hn hm
  let r : LinearMap.range f ≃ₗ[K] (Fin a → K) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hr])
  let u : LinearMap.ker f ≃ₗ[K] (Fin (n - a) → K) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun]; omega)
  let v : V ≃ₗ[K] (Fin (m - a) → K) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun]; omega)
  let split (b : ℕ) := LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin b) K K
  let p := t.symm.trans ((r.prodCongr v).trans (split (m - a)).symm)
  let q := s.trans ((r.prodCongr u).trans (split (n - a)).symm)
  apply rel_of_coords A _ p q
  intro x
  have ht : t.symm (f x) = (f.rangeRestrict x, 0) :=
    Submodule.prodEquivOfIsCompl_symm_apply_left _ V hV (f.rangeRestrict x)
  change p (f x) = (J K a (m - a) (n - a)).toLin' (q x)
  rw [Matrix.toLin'_apply (J K a (m - a) (n - a)), Matrix.fromBlocks_mulVec]
  simp only [one_mulVec, zero_mulVec, add_zero]
  funext i
  cases i <;> simp [p, q, LinearEquiv.trans_apply, ht, split, s]

/-- Multiply rectangular matrices by keeping the constant and linear coefficients of ε. -/
private theorem lift_mul {K i j k : Type*} [Semiring K] [Fintype j]
    (A B : Matrix i j K) (C D : Matrix j k K) :
    liftM A B * liftM C D = liftM (A * C) (A * D + B * C) := by
  apply Matrix.ext
  intro r s
  apply TrivSqZeroExt.ext
  · simp only [Matrix.mul_apply, TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul]
    rfl
  · simp only [Matrix.mul_apply, TrivSqZeroExt.snd_sum, DualNumber.snd_mul, Finset.sum_add_distrib]
    rfl

/-- Invertible row and column operations remove precisely the perturbation blocks
meeting the identity pivot, leaving the complementary rectangular block unchanged. -/
private theorem eliminate_pivot {K : Type*} [Field K] {a c d : ℕ}
    (B : Matrix (Fin a ⊕ Fin c) (Fin a ⊕ Fin d) K) :
    Rel (liftM (J K a c d) B)
      (fromBlocks (1 : Matrix (Fin a) (Fin a) (DualNumber K)) 0 0 (liftM 0 B.toBlocks₂₂)) := by
  have hOne {n : Type} [DecidableEq n] :
      liftM (1 : Matrix n n K) 0 = 1 := by
    apply Matrix.ext
    intro i j
    change (((1 : Matrix n n K) i j, (0 : K)) : DualNumber K) = _
    by_cases h : i = j <;> simp [Matrix.one_apply, h] <;> rfl
  let shear {n : Type} [Fintype n] [DecidableEq n] (T : Matrix n n K) :
      Chg (DualNumber K) n n := {
    hom := liftM 1 T
    inv := liftM 1 (-T)
    hi := by rw [lift_mul]; simpa using hOne
    ih := by rw [lift_mul]; simpa using hOne }
  let X : Matrix (Fin a ⊕ Fin c) (Fin a ⊕ Fin c) K :=
    fromBlocks (-B.toBlocks₁₁) 0 (-B.toBlocks₂₁) 0
  let Y : Matrix (Fin a ⊕ Fin d) (Fin a ⊕ Fin d) K :=
    fromBlocks 0 (-B.toBlocks₁₂) 0 0
  refine ⟨shear X, shear Y, ?_⟩
  change liftM 1 X * liftM (J K a c d) B * liftM 1 Y = _
  rw [lift_mul, lift_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]
  have hcoeff : J K a c d * Y + (B + X * J K a c d) = fromBlocks 0 0 0 B.toBlocks₂₂ := by
    calc
      _ = J K a c d * Y + (fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂ +
          X * J K a c d) := by rw [fromBlocks_toBlocks]
      _ = _ := by simp [X, Y, J, fromBlocks_multiply, fromBlocks_add]
  rw [hcoeff]
  exact ext_iff_blocks.mpr ⟨hOne, rfl, rfl, rfl⟩

section LiftChanges

variable {K i j k l : Type*} [Semiring K]

private theorem inl_mul_lift [Fintype i] (M : Matrix k i K) (A B : Matrix i j K) :
    M.map (TrivSqZeroExt.inlHom K K) * liftM A B = liftM (M * A) (M * B) := by
  apply Matrix.ext
  intro x y
  apply TrivSqZeroExt.ext <;>
    simp [Matrix.mul_apply, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum] <;> rfl

private theorem lift_mul_inl [Fintype j] (A B : Matrix i j K) (N : Matrix j l K) :
    liftM A B * N.map (TrivSqZeroExt.inlHom K K) = liftM (A * N) (B * N) := by
  apply Matrix.ext
  intro x y
  apply TrivSqZeroExt.ext <;>
    simp [Matrix.mul_apply, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum] <;> rfl

variable [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]

private def inlChange (P : Chg K i j) : Chg (DualNumber K) i j where
  hom := P.hom.map (TrivSqZeroExt.inlHom K K)
  inv := P.inv.map (TrivSqZeroExt.inlHom K K)
  hi := by
    rw [← Matrix.map_mul, P.hi]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  ih := by
    rw [← Matrix.map_mul, P.ih]
    exact Matrix.map_one _ (map_zero _) (map_one _)

private def extendId (a : ℕ) (P : Chg K i j) : Chg K (Fin a ⊕ i) (Fin a ⊕ j) where
  hom := fromBlocks 1 0 0 P.hom
  inv := fromBlocks 1 0 0 P.inv
  hi := by simp [fromBlocks_multiply, P.hi]
  ih := by simp [fromBlocks_multiply, P.ih]

variable [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l]

/-- A change with zero infinitesimal part acts on both coefficients by the same matrices. -/
private theorem lift_change (P : Chg K i k) (Q : Chg K l j) (A B : Matrix i j K) :
    Rel (liftM A B) (liftM (P.hom * A * Q.hom) (P.hom * B * Q.hom)) := by
  refine ⟨inlChange P, inlChange Q, ?_⟩
  change P.hom.map _ * liftM A B * Q.hom.map _ = _
  rw [inl_mul_lift, lift_mul_inl]

/-- A change on the infinitesimal block extends by the identity on the common summand. -/
private theorem eps_block_change {D : Matrix i j K} {E : Matrix k l K} (a : ℕ) (h : Rel D E) :
    Rel (fromBlocks (1 : Matrix (Fin a) (Fin a) (DualNumber K)) 0 0 (liftM 0 D))
        (fromBlocks (1 : Matrix (Fin a) (Fin a) (DualNumber K)) 0 0 (liftM 0 E)) := by
  obtain ⟨P, Q, hPQ⟩ := h
  have hε : Rel (liftM 0 D) (liftM 0 E) := by
    simpa only [Matrix.mul_zero, Matrix.zero_mul, hPQ] using lift_change P Q 0 D
  obtain ⟨P', Q', h'⟩ := hε
  refine ⟨extendId a P', extendId a Q', ?_⟩
  simp [extendId, fromBlocks_multiply, h']

end LiftChanges

open scoped DualNumber

/-- An invertible rectangular change of coordinates acts bijectively on vectors. -/
private def Chg.vecEquiv {R i j : Type*} [Semiring R] [Fintype i] [Fintype j]
    [DecidableEq i] [DecidableEq j] (P : Chg R i j) : (i → R) ≃ (j → R) where
  toFun := P.hom.mulVec
  invFun := P.inv.mulVec
  left_inv x := by simp only [mulVec_mulVec, P.ih, one_mulVec]
  right_inv x := by simp only [mulVec_mulVec, P.hi, one_mulVec]

/-- Invertible changes on both sides preserve the cardinality of the image. -/
private theorem rel_card {R i j k l : Type*} [Semiring R]
    [Fintype i] [Fintype j] [Fintype k] [Fintype l]
    [DecidableEq i] [DecidableEq j] [DecidableEq k] [DecidableEq l]
    {X : Matrix i j R} {Y : Matrix k l R} (h : Rel X Y) :
    Nat.card (Set.range X.mulVec) = Nat.card (Set.range Y.mulVec) := by
  obtain ⟨P, Q, rfl⟩ := h
  have hmul : (P.hom * X * Q.hom).mulVec = (P.vecEquiv ∘ X.mulVec) ∘ Q.vecEquiv := by
    funext x
    simp only [Function.comp_apply, Chg.vecEquiv, Equiv.coe_fn_mk, ← mulVec_mulVec]
  rw [hmul, Q.vecEquiv.surjective.range_comp, Set.range_comp]
  exact Nat.card_congr (P.vecEquiv.image _)

/-- The three row blocks of the canonical diagonal return the input, its constant
coefficient times ε, and zero, respectively. -/
private theorem normal_mulVec (K : Type*) [Field K] (a b c d : ℕ)
    (x : Fin a ⊕ (Fin b ⊕ Fin d) → DualNumber K) :
    (normal K a b c d).mulVec x = Sum.elim (x ∘ Sum.inl)
      (Sum.elim (fun i => (0, (x (.inr (.inl i))).fst)) (fun _ => 0)) := by
  rw [normal_explicit]
  simp only [fromBlocks_mulVec, one_mulVec, zero_mulVec, add_zero, zero_add]
  funext i
  rcases i with i | (i | i)
  · rfl
  · simp only [Sum.elim_inr, Sum.elim_inl, mulVec_diagonal, Function.comp_apply]
    apply TrivSqZeroExt.ext <;> simp <;> rfl
  · rfl

/-- Coordinates for the image: one free dual number per unit diagonal entry and
one free field element per ε entry. -/
private def normalRangeEquiv (K : Type*) [Field K] (a b c d : ℕ) :
    Set.range (normal K a b c d).mulVec ≃ ((Fin a → DualNumber K) × (Fin b → K)) where
  toFun y := (fun i => y.val (.inl i), fun i => (y.val (.inr (.inl i))).snd)
  invFun p := ⟨Sum.elim p.1 (Sum.elim (fun i => (0, p.2 i)) (fun _ => 0)),
    Sum.elim p.1 (Sum.elim (fun i => (p.2 i, 0)) (fun _ => 0)), by
      rw [normal_mulVec]; rfl⟩
  left_inv := by
    rintro ⟨_, x, rfl⟩
    apply Subtype.ext
    dsimp only
    rw [normal_mulVec]
    rfl
  right_inv _ := rfl

/-- Image size of the canonical Smith diagonal over the dual numbers of a finite field. -/
private theorem normal_card (K : Type*) [Field K] (a b c d : ℕ) :
    Nat.card (Set.range (normal K a b c d).mulVec) = (Nat.card K) ^ (2 * a + b) := by
  rw [Nat.card_congr (normalRangeEquiv K a b c d), Nat.card_prod, Nat.card_fun, Nat.card_fun]
  change Nat.card (K × K) ^ Nat.card (Fin a) * Nat.card K ^ Nat.card (Fin b) = _
  simp only [Nat.card_prod, Nat.card_fin, pow_add, pow_mul, pow_two]

open Module

variable {K : Type*} [Field K]

/-- The first-order term on the kernel of the constant term, modulo its image. -/
private noncomputable abbrev residueMap {m n : ℕ} (A B : Matrix (Fin m) (Fin n) K) :=
  A.toLin'.range.mkQ.comp (B.toLin'.comp A.toLin'.ker.subtype)

section Linear

variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Multiplication by a first-order lift, in constant and linear coordinates. -/
private def doubledMap (a b : V →ₗ[K] W) : V × V →ₗ[K] W × W :=
  (a.comp (LinearMap.fst K V V)).prod
    (b.comp (LinearMap.fst K V V) + a.comp (LinearMap.snd K V V))

/-- Rank of the doubled map; only the domain needs to be finite-dimensional. -/
private theorem finrank_range_doubledMap [FiniteDimensional K V] (a b : V →ₗ[K] W) :
    finrank K (doubledMap a b).range = 2 * finrank K a.range +
      finrank K (a.range.mkQ.comp (b.comp a.ker.subtype)).range := by
  let d := doubledMap a b
  let r := a.range.mkQ.comp (b.comp a.ker.subtype)
  -- A vector in the doubled kernel projects onto a vector annihilated by the residual.
  let p : d.ker →ₗ[K] a.ker :=
    ((LinearMap.fst K V V).comp d.ker.subtype).codRestrict a.ker fun z =>
      congrArg Prod.fst (LinearMap.mem_ker.mp z.property)
  have hp : p.range = r.ker := by
    ext x
    change (∃ z : d.ker, p z = x) ↔ a.range.mkQ (b x.val) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨z, rfl⟩
      have hz : b z.val.1 + a z.val.2 = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp z.property)
      exact ⟨-z.val.2, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hz).symm⟩
    · rintro ⟨y, hy⟩
      refine ⟨⟨(x.val, -y), Prod.ext (LinearMap.mem_ker.mp x.property) ?_⟩, Subtype.ext rfl⟩
      change b x.val + a (-y) = 0
      simp [hy]
  -- The remaining freedom is exactly a kernel vector in the second coordinate.
  let i : a.ker →ₗ[K] d.ker :=
    ((LinearMap.inr K V V).comp a.ker.subtype).codRestrict d.ker fun y => by
      change (a 0, b 0 + a y.val) = (0, 0)
      simp [LinearMap.mem_ker.mp y.property]
  have hinj : Function.Injective i := fun x y h =>
    Subtype.ext (congrArg (fun z : d.ker => z.val.2) h)
  have hi : i.range = p.ker := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact Subtype.ext rfl
    · intro hz
      have h0 : z.val.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hz)
      have h1 : b z.val.1 + a z.val.2 = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp z.property)
      refine ⟨⟨z.val.2, by simpa [h0] using h1⟩, Subtype.ext (Prod.ext h0.symm rfl)⟩
  have h := p.finrank_range_add_finrank_ker
  rw [hp, ← hi, ← (LinearEquiv.ofInjective i hinj).finrank_eq] at h
  have hd := d.finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at hd
  have ha := a.finrank_range_add_finrank_ker
  have hr := r.finrank_range_add_finrank_ker
  change finrank K d.range = 2 * finrank K a.range + finrank K r.range
  omega

end Linear

private def dualCoords (ι K : Type*) : (ι → DualNumber K) ≃ (ι → K) × (ι → K) where
  toFun v := (fun j => (v j).fst, fun j => (v j).snd)
  invFun v := fun j => (v.1 j, v.2 j)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem dualCoords_mulVec {m n : ℕ} (A B : Matrix (Fin m) (Fin n) K)
    (v : Fin n → DualNumber K) : dualCoords _ _ ((liftM A B).mulVec v) =
      doubledMap A.toLin' B.toLin' (dualCoords _ _ v) := by
  apply Prod.ext <;> funext i
  · change (∑ j, (liftM A B i j * v j)).fst = ∑ j, A i j * (v j).fst
    simp only [TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul]
    rfl
  · change (∑ j, (liftM A B i j * v j)).snd = (∑ j, B i j * (v j).fst) + ∑ j, A i j * (v j).snd
    simp only [TrivSqZeroExt.snd_sum, DualNumber.snd_mul, Finset.sum_add_distrib]
    exact add_comm _ _

/-- The image cardinality of a rectangular first-order lift over a finite field. -/
private theorem lift_image_card [Finite K] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) K) :
    Nat.card (Set.range (liftM A B).mulVec) = (Nat.card K) ^
      (2 * A.rank + finrank K (residueMap A B).range) := by
  let d := doubledMap A.toLin' B.toLin'
  have e : Set.range (liftM A B).mulVec ≃ d.range :=
    (dualCoords _ _).subtypeEquiv fun w => by
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨dualCoords _ _ v, (dualCoords_mulVec A B v).symm⟩
      · rintro ⟨z, hz⟩
        refine ⟨(dualCoords _ _).symm z, (dualCoords _ _).injective ?_⟩
        rw [dualCoords_mulVec, Equiv.apply_symm_apply]
        exact hz
  let _ := Fintype.ofFinite K
  calc
    Nat.card (Set.range (liftM A B).mulVec) = Nat.card d.range := Nat.card_congr e
    _ = Nat.card (Fin (finrank K d.range) → K) :=
      Nat.card_congr (Module.finBasis K d.range).equivFun.toEquiv
    _ = (Nat.card K) ^ finrank K d.range := by simp [Nat.card_eq_fintype_card]
    _ = _ := congrArg ((Nat.card K) ^ ·) (finrank_range_doubledMap A.toLin' B.toLin')

noncomputable section

open Module

/-- Each fiber of a surjective linear map is a translate of its kernel. -/
private theorem card_preimage {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (hf : Function.Surjective f) (P : W → Prop) :
    Nat.card {x : V // P (f x)} = Nat.card f.ker * Nat.card {y : W // P y} := by
  classical
  choose s hs using hf
  let e : {x : V // P (f x)} ≃ f.ker × {y : W // P y} := {
    toFun := fun x ↦ (⟨x.val - s (f x.val), by simp [LinearMap.mem_ker, hs]⟩, ⟨f x.val, x.property⟩)
    invFun := fun z ↦ ⟨z.1.val + s z.2.val, by
      simpa [hs, LinearMap.mem_ker.mp z.1.property] using z.2.property⟩
    left_inv := fun x ↦ Subtype.ext (sub_add_cancel _ _)
    right_inv := fun ⟨k, y⟩ ↦ by
      apply Prod.ext <;> apply Subtype.ext <;> simp [hs, LinearMap.mem_ker.mp k.property] }
  rw [Nat.card_congr e, Nat.card_prod]

private theorem kernel_dim_arith {m n a d : ℕ} (hm : a ≤ m) (hn : a ≤ n)
    (h : (n - a) * (m - a) + d = m * n) : d = a * (m + n - a) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have he : a + i + (a + j) - a = a + i + j := by omega
  rw [he]
  simp at h
  nlinarith only [h]

/-- Count matrices inducing a prescribed rank from the kernel of `A` to its cokernel. -/
private theorem count_residue_rank {K : Type*} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (a b : ℕ) (ha : A.rank = a) :
    Nat.card {B : Matrix (Fin m) (Fin n) K // finrank K (residueMap A B).range = b} =
      (Nat.card K) ^ (a * (m + n - a)) *
        Nat.card {D : Matrix (Fin (m - a)) (Fin (n - a)) K // D.rank = b} := by
  classical
  let S := A.toLin'.ker
  let T := A.toLin'.range
  let L : Matrix (Fin m) (Fin n) K →ₗ[K] (S →ₗ[K] ((Fin m → K) ⧸ T)) := {
    toFun := residueMap A
    map_add' := fun B C ↦ by ext x; simp [residueMap]
    map_smul' := fun c B ↦ by ext x; simp [residueMap] }
  have hL : Function.Surjective L := by
    obtain ⟨r, hr⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
    obtain ⟨s, hs⟩ := T.mkQ.exists_rightInverse_of_surjective T.range_mkQ
    intro g
    refine ⟨(s.comp (g.comp r)).toMatrix', ?_⟩
    change T.mkQ.comp ((Matrix.toLin' _).comp S.subtype) = g
    simp only [Matrix.toLin'_toMatrix', LinearMap.comp_assoc, hr, LinearMap.comp_id]
    rw [← LinearMap.comp_assoc, hs, LinearMap.id_comp]
  have hT : finrank K T = a := ha
  have h₁ := A.toLin'.finrank_range_add_finrank_ker
  change finrank K T + finrank K S = _ at h₁
  have h₂ := T.finrank_quotient_add_finrank
  rw [hT, Module.finrank_fin_fun] at h₁ h₂
  have hS : finrank K S = n - a := by omega
  have hQ : finrank K ((Fin m → K) ⧸ T) = m - a := by omega
  have hker : finrank K L.ker = a * (m + n - a) := by
    apply kernel_dim_arith (by omega : a ≤ m) (by omega : a ≤ n)
    have h := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hL, finrank_top, Module.finrank_linearMap, hS, hQ] at h
    simpa [Module.finrank_matrix] using h
  let u := Module.finBasisOfFinrankEq K S hS
  let v := Module.finBasisOfFinrankEq K ((Fin m → K) ⧸ T) hQ
  change Nat.card {B : Matrix (Fin m) (Fin n) K // finrank K (L B).range = b} = _
  rw [card_preimage L hL (fun g ↦ finrank K g.range = b),
    Module.natCard_eq_pow_finrank (K := K), hker]
  congr 1
  apply Nat.card_congr
  refine (LinearMap.toMatrix u v).toEquiv.subtypeEquiv (fun g ↦ ?_)
  change (finrank K g.range = b) ↔ (LinearMap.toMatrix u v g).rank = b
  rw [Matrix.rank_eq_finrank_range_toLin _ v u, Matrix.toLin_toMatrix]

end

private theorem exists_smith {K : Type*} [Field K] {m n a : ℕ}
    (A B : Matrix (Fin m) (Fin n) K) (ha : A.rank = a) :
    ∃ b, Rel (liftM A B) (normal K a b (m - a - b) (n - a - b)) := by
  obtain ⟨P, Q, hA⟩ := field_normal A ha
  let B' := P.hom * B * Q.hom
  have h₁ := lift_change P Q A B
  rw [hA] at h₁
  let D := B'.toBlocks₂₂
  exact ⟨D.rank, rel_trans (rel_trans h₁ (eliminate_pivot B'))
    (eps_block_change a (field_normal D rfl))⟩

private theorem smith_iff_rank {K : Type*} [Field K] [Finite K] {m n a : ℕ}
    (A B : Matrix (Fin m) (Fin n) K) (ha : A.rank = a) (b : ℕ) :
    (liftM A B).HasDualNumberSmithType a b ↔ Module.finrank K (residueMap A B).range = b := by
  have readRank (s : ℕ) (hs : Rel (liftM A B) (normal K a s (m - a - s) (n - a - s))) :
      Module.finrank K (residueMap A B).range = s := by
    have hc := rel_card hs
    rw [lift_image_card, normal_card, ha] at hc
    have he := Nat.pow_right_injective (show 2 ≤ Nat.card K from Finite.one_lt_card) hc
    omega
  rw [hasSmith_iff_rel]
  refine ⟨readRank b, fun hb => ?_⟩
  obtain ⟨s, hs⟩ := exists_smith A B ha
  have hsb : s = b := (readRank s hs).symm.trans hb
  exact hsb ▸ hs

private def fixedLiftEquiv {K : Type*} [Field K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (a b : ℕ) :
    {X : Matrix (Fin m) (Fin n) (DualNumber K) //
      X.map TrivSqZeroExt.fst = A ∧ X.HasDualNumberSmithType a b} ≃
      {B : Matrix (Fin m) (Fin n) K // (liftM A B).HasDualNumberSmithType a b} := by
  have recover (X : Matrix (Fin m) (Fin n) (DualNumber K)) (hX : X.map TrivSqZeroExt.fst = A) :
      liftM A (X.map TrivSqZeroExt.snd) = X := by
    subst A
    rfl
  exact {
    toFun := fun X => ⟨X.val.map TrivSqZeroExt.snd, (recover X.val X.prop.1).symm ▸ X.prop.2⟩
    invFun := fun B => ⟨liftM A B.val, rfl, B.prop⟩
    left_inv := fun X => Subtype.ext (recover X.val X.prop.1)
    right_inv := fun _ => rfl }

end Matrix.DualSmith

namespace Matrix

open Module DualSmith

/-- **Lifts of a fixed matrix to the dual numbers with prescribed Smith form.** Fix an
$m\times n$ matrix $A$ of rank $a$ over a finite field of order $q$. Write a lift over
$K[\varepsilon]/(\varepsilon^2)$ as $A+\varepsilon B$ and define
$\delta_B:\ker A\to\operatorname{coker} A$ by $x\mapsto Bx\bmod\operatorname{im} A$.
Its Smith diagonal has $a$ copies of $1$ and $b$ copies of $\varepsilon$, with all other
entries zero, exactly when $\operatorname{rank}\delta_B=b$. The number of such lifts is

$$q^{a(m+n-a)}R_q(m-a,n-a,b),$$

where $R_q(u,v,b)$ is the number of rank-$b$ matrices of size $u\times v$ over $K$.
The count is for one prescribed $A$, not for all residue matrices of rank $a$.

Source: C. Feng, R. W. Nóbrega, F. R. Kschischang and D. Silva, *Communication over
Finite-Chain-Ring Matrix Channels*, IEEE Transactions on Information Theory 60 (2014),
no. 10, 5899–5917, [DOI](https://doi.org/10.1109/TIT.2014.2346079), read in
[arXiv:1304.2523v2](https://arxiv.org/pdf/1304.2523v2), §III-C, pp. 8–9, and §V-C,
Theorem 2, (11), p. 17. Their shape is $(a,a+b)$ at chain length two and their count is for
the entire shape class. The fixed-residue formula and kernel-to-cokernel criterion are
derived here. -/
public theorem natCard_dualNumber_smith_lifts {K : Type*} [Field K] [Finite K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (a b : ℕ) (ha : A.rank = a) :
    (∀ B : Matrix (Fin m) (Fin n) K,
      (Matrix.of fun i j => (⟨A i j, B i j⟩ : DualNumber K)).HasDualNumberSmithType a b ↔
        finrank K (A.toLin'.range.mkQ.comp (B.toLin'.comp A.toLin'.ker.subtype)).range = b) ∧
      Nat.card {X : Matrix (Fin m) (Fin n) (DualNumber K) //
        X.map TrivSqZeroExt.fst = A ∧ X.HasDualNumberSmithType a b} =
          (Nat.card K) ^ (a * (m + n - a)) *
            Nat.card {D : Matrix (Fin (m - a)) (Fin (n - a)) K // D.rank = b} := by
  refine ⟨fun B => smith_iff_rank A B ha b, ?_⟩
  refine (Nat.card_congr (fixedLiftEquiv A a b)).trans ?_
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun B => smith_iff_rank A B ha b)).trans
    (count_residue_rank A a b ha)

end Matrix
