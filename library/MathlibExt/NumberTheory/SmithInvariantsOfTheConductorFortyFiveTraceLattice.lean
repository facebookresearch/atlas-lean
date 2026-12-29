/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic

/-!
# Smith invariants of the trace lattice at conductor forty-five
-/

namespace FortyFiveTrace
open Module Matrix Finset IsCyclotomicExtension NumberField
open scoped nonZeroDivisors Kronecker Pointwise
private abbrev I :=
  Fin 6 × Fin 4

private def c9 (k : ℕ) (i : Fin 6) : ℤ :=
  if k % 9 < 6 then if i.val = k % 9 then 1 else 0
  else if i.val + 3 = k % 9 ∨ i.val + 6 = k % 9 then -1 else 0

private def c5 (k : ℕ) (i : Fin 4) : ℤ :=
  if k % 5 = 4 then -1 else if i.val = k % 5 then 1 else 0

private def elt {A : Type*} [CommRing A] (x y : A) (i : I) : A :=
  x ^ i.1.val * y ^ i.2.val

private lemma period {A : Type*} [CommRing A] {x : A} {d : ℕ} (h : x ^ d = 1) (k : ℕ) :
    x ^ k = x ^ (k % d) := by
  nth_rw 1 [← Nat.mod_add_div k d]
  rw [pow_add, pow_mul, h, one_pow, mul_one]

private lemma nine {A : Type*} [CommRing A] {x : A} (h : x ^ 9 = 1)
    (r : x ^ 6 + x ^ 3 + 1 = 0) (k : ℕ) : x ^ k = ∑ i : Fin 6, (c9 k i : A) * x ^ i.val := by
  have f (t : Fin 9) : x ^ t.val = ∑ i : Fin 6, (c9 t.val i : A) * x ^ i.val := by
    fin_cases t <;> norm_num [c9, Fin.sum_univ_succ] <;>
      first
      | linear_combination r
      | linear_combination x * r
      | linear_combination x ^ 2 * r
  rw [period h k]; convert f ⟨k % 9, Nat.mod_lt _ (by decide)⟩ using 1; simp [c9]

private lemma five {A : Type*} [CommRing A] {y : A} (h : y ^ 5 = 1)
    (r : y ^ 4 + y ^ 3 + y ^ 2 + y + 1 = 0) (k : ℕ) :
    y ^ k = ∑ i : Fin 4, (c5 k i : A) * y ^ i.val := by
  have f (t : Fin 5) : y ^ t.val = ∑ i : Fin 4, (c5 t.val i : A) * y ^ i.val := by
    fin_cases t <;> norm_num [c5, Fin.sum_univ_succ]; linear_combination r
  rw [period h k]; convert f ⟨k % 5, Nat.mod_lt _ (by decide)⟩ using 1; simp [c5]

private lemma expand {A : Type*} [CommRing A] {x y : A} (h9 : x ^ 9 = 1)
    (r9 : x ^ 6 + x ^ 3 + 1 = 0) (h5 : y ^ 5 = 1) (r5 : y ^ 4 + y ^ 3 + y ^ 2 + y + 1 = 0)
    (a b : ℕ) : x ^ a * y ^ b = ∑ i : I, (c9 a i.1 * c5 b i.2) • elt x y i := by
  rw [nine h9 r9 a, five h5 r5 b, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl
  intro j _; simp only [zsmul_eq_mul, Int.cast_mul, elt]; ring

private lemma roots {A : Type*} [CommRing A] [IsDomain A] {z : A}
    (h : IsPrimitiveRoot z 45) :
    let x := z ^ 5
    let y := z ^ 9
    x ^ 9 = 1 ∧
      x ^ 6 + x ^ 3 + 1 = 0 ∧
        y ^ 5 = 1 ∧ y ^ 4 + y ^ 3 + y ^ 2 + y + 1 = 0 ∧ z = x ^ 2 * y ^ 4 := by
  intro x y
  have p : x ^ 9 = 1 := by change (z ^ 5) ^ 9 = 1; rw [← pow_mul]; exact h.pow_eq_one
  have q : y ^ 5 = 1 := by change (z ^ 9) ^ 5 = 1; rw [← pow_mul]; exact h.pow_eq_one
  have n : x ^ 3 - 1 ≠ 0 := by
    intro e
    have bad : 45 ∣ 15 :=
      h.dvd_of_pow_eq_one 15
        (by change z ^ (5 * 3) = 1; rw [pow_mul]; exact sub_eq_zero.mp e)
    exact (by decide : ¬45 ∣ 15) bad
  have m : y - 1 ≠ 0 := by
    intro e
    exact (by decide : ¬45 ∣ 9) (h.dvd_of_pow_eq_one _ (sub_eq_zero.mp e))
  refine
    ⟨p,
      (mul_eq_zero.mp
            (show (x ^ 3 - 1) * (x ^ 6 + x ^ 3 + 1) = 0 by
              linear_combination p)).resolve_left
        n,
      q,
      (mul_eq_zero.mp
            (show (y - 1) * (y ^ 4 + y ^ 3 + y ^ 2 + y + 1) = 0 by
              linear_combination q)).resolve_left
        m,
      ?_⟩
  dsimp [x, y]
  rw [← pow_mul, ← pow_mul, ← pow_add, show 5 * 2 + 9 * 4 = 45 + 1 by decide, pow_succ,
    h.pow_eq_one, one_mul]

private lemma basisExists (K : Type*) [Field K] [CharZero K]
    [IsCyclotomicExtension { 45 } ℚ K] {z : K} (h : IsPrimitiveRoot z 45) :
    ∃ b : Basis I ℤ (𝓞 K), ∀ i, b i = elt (h.toInteger ^ 5) (h.toInteger ^ 9) i := by
  let w := h.toInteger; let x := w ^ 5; let y := w ^ 9; let v := elt x y
  obtain ⟨p, r, q, s, e⟩ := roots h.toInteger_isPrimitiveRoot
  let pb := h.integralPowerBasis; let M := Submodule.span ℤ (Set.range v)
  have pm (i : Fin pb.dim) : pb.basis i ∈ M := by
    rw [pb.basis_eq_pow, h.integralPowerBasis_gen]; change w ^ i.val ∈ M
    rw [show w = x ^ 2 * y ^ 4 from e, mul_pow, ← pow_mul x, ← pow_mul y, expand p r q s]
    exact
      Submodule.sum_mem _
        (fun j _ => Submodule.smul_mem M _ (Submodule.subset_span ⟨j, rfl⟩))
  have sp : ⊤ ≤ M := by
    intro a _; rw [← pb.basis.sum_repr a]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem M _ (pm i))
  have dim : Fintype.card I = Module.finrank ℤ (𝓞 K) := by
    rw [pb.finrank, h.integralPowerBasis_dim]; decide
  exact ⟨basisOfTopLeSpanOfCardEqFinrank v sp dim, fun i => by simp [v, x, y, w]⟩

private def g9 : Matrix (Fin 6) (Fin 6) ℤ := fun i j =>
  ∑ a : Fin 6, c9 (i.val + j.val + a.val) a

private def g5 : Matrix (Fin 4) (Fin 4) ℤ := fun i j =>
  ∑ a : Fin 4, c5 (i.val + j.val + a.val) a

private def gram : Matrix I I ℤ := fun i j => g9 i.1 j.1 * g5 i.2 j.2

private lemma gramValues {A : Type*} [CommRing A] {x y : A} (h9 : x ^ 9 = 1)
    (r9 : x ^ 6 + x ^ 3 + 1 = 0) (h5 : y ^ 5 = 1) (r5 : y ^ 4 + y ^ 3 + y ^ 2 + y + 1 = 0)
    (b : Basis I ℤ A) (B : ∀ i, b i = elt x y i) (i j : I) :
    Algebra.trace ℤ A (b i * b j) = gram i j := by
  have product (a : I) :
    (b i * b j) * b a =
      ∑ t : I,
        (c9 (i.1.val + j.1.val + a.1.val) t.1 * c5 (i.2.val + j.2.val + a.2.val) t.2) •
          b t := by
    simp only [B]
    convert
      expand h9 r9 h5 r5 (i.1.val + j.1.val + a.1.val) (i.2.val + j.2.val + a.2.val) using
      1
    simp only [elt, pow_add]; ring
  rw [Algebra.trace_eq_matrix_trace b]
  simp only [Matrix.trace, Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, product,
    map_sum, map_smul, Finset.sum_apply', Finsupp.smul_apply, Basis.repr_self,
    Finsupp.single_apply]
  change (∑ a : I, ∑ t : I, (c9 _ t.1 * c5 _ t.2) • (if t = a then (1 : ℤ) else 0)) = _
  simp only [smul_ite, smul_zero, Int.smul_one_eq_cast, Int.cast_id, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type]; simp only [gram, g9, g5, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

private def leftNine : Matrix (Fin 6) (Fin 6) ℤ :=
  !![-1, 0, 0, 0, 0, 0;
    0, -1, 0, 0, 0, 0;
    0, 0, -1, 0, 0, 0;
    1, 0, 0, -1, 0, 0;
    0, -1, 0, 0, 1, 0;
    0, 0, -1, 0, 0, 1]

private def backNine : Matrix (Fin 6) (Fin 6) ℤ :=
  !![-1, 0, 0, 0, 0, 0;
    0, -1, 0, 0, 0, 0;
    0, 0, -1, 0, 0, 0;
    -1, 0, 0, -1, 0, 0;
    0, -1, 0, 0, 1, 0;
    0, 0, -1, 0, 0, 1]

private def rightNine : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 0, 0, 1, 0, 0;
    0, 0, 1, 0, 0, -1;
    0, 1, 0, 0, -1, 0;
    1, 0, 0, 2, 0, 0;
    0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 1, 0]

private def undoNine : Matrix (Fin 6) (Fin 6) ℤ :=
  !![-2, 0, 0, 1, 0, 0;
    0, 0, 1, 0, 0, 1;
    0, 1, 0, 0, 1, 0;
    1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 1, 0]

private def dNine (i : Fin 6) : ℕ :=
  if i.val < 3 then 3 else 9

private lemma certNine :
    leftNine * backNine = 1 ∧
      backNine * leftNine = 1 ∧
        rightNine * undoNine = 1 ∧
          undoNine * rightNine = 1 ∧
            leftNine * g9 * rightNine = diagonal (fun i => (dNine i : ℤ)) :=
  by decide +kernel

private def leftFive : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-1, 0, 0, 0; 1, -1, 0, 0; 0, -1, 1, 0; 0, -1, 0, 1]

private def backFive : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-1, 0, 0, 0; -1, -1, 0, 0; -1, -1, 1, 0; -1, -1, 0, 1]

private def rightFive : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 0, 0; 1, 4, -1, -1; 0, 0, 0, 1; 0, 0, 1, 0]

private def undoFive : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-4, 1, 1, 1; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

private def dFive (i : Fin 4) : ℕ :=
  if i.val = 0 then 1 else 5

private lemma certFive :
    leftFive * backFive = 1 ∧
      backFive * leftFive = 1 ∧
        rightFive * undoFive = 1 ∧
          undoFive * rightFive = 1 ∧
            leftFive * g5 * rightFive = diagonal (fun i => (dFive i : ℤ)) :=
  by decide +kernel

private def a (i : I) : ℕ :=
  dNine i.1

private def b (i : I) : ℕ :=
  dFive i.2

private def raw (i : I) : ℕ :=
  a i * b i

private def aligned (i : I) : ℕ :=
  if i.1.val < 3 then if i.2.val < 2 then 3 else 15 else 45

private def shuffle (i : I) : I :=
  if h : i.1.val < 3 ∧ i.2.val = 1 then (⟨i.1.val + 3, by omega⟩, 0)
  else if h : i.1.val ≥ 3 ∧ i.2.val = 0 then (⟨i.1.val - 3, by omega⟩, 1) else i

private def perm : I ≃ I :=
  { toFun := shuffle, invFun := shuffle, left_inv := by decide +kernel,
    right_inv := by decide +kernel }

private noncomputable def separate (a b : I → ℕ) (h : ∀ i, (a i).Coprime (b i)) :
    ((i : I) → ZMod (a i * b i)) ≃ₗ[ℤ]
      (((i : I) → ZMod (a i)) × ((i : I) → ZMod (b i))) := by
  let e (i : I) := ZMod.chineseRemainder (h i)
  apply AddEquiv.toIntLinearEquiv
  exact
    { toFun := fun f => (fun i => (e i (f i)).1, fun i => (e i (f i)).2),
      invFun := fun ⟨x, y⟩ i => (e i).symm (x i, y i),
      left_inv := by intro f; funext i; exact (e i).symm_apply_apply _,
      right_inv := by rintro ⟨x, y⟩; apply Prod.ext <;> funext i <;> simp,
      map_add' := by intro x y; apply Prod.ext <;> funext i <;> simp }

private noncomputable def align :
    ((i : I) → ZMod (raw i)) ≃ₗ[ℤ] ((i : I) → ZMod (aligned i)) := by
  let s := separate a b (by decide +kernel)
  let t := separate a (fun i => b (perm i)) (by decide +kernel)
  let f := LinearEquiv.piCongrLeft ℤ (fun i : I => ZMod (b i)) perm
  have h : (fun i => a i * b (perm i)) = aligned := by decide +kernel
  rw [← h]; exact (s.trans ((LinearEquiv.refl ℤ _).prodCongr f.symm)).trans t.symm

private abbrev V :=
  I → ℤ

private lemma tensorSmith :
    ∃ L B R S : Matrix I I ℤ,
      L * B = 1 ∧
        B * L = 1 ∧
          R * S = 1 ∧ S * R = 1 ∧ L * gram * R = diagonal (fun i => (raw i : ℤ)) := by
  obtain ⟨l, n, r, t, g⟩ := certNine; obtain ⟨l', n', r', t', g'⟩ := certFive
  refine
    ⟨leftNine ⊗ₖ leftFive, backNine ⊗ₖ backFive, rightNine ⊗ₖ rightFive,
      undoNine ⊗ₖ undoFive, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← mul_kronecker_mul, l, l', one_kronecker_one]
  · rw [← mul_kronecker_mul, n, n', one_kronecker_one]
  · rw [← mul_kronecker_mul, r, r', one_kronecker_one]
  · rw [← mul_kronecker_mul, t, t', one_kronecker_one]
  · rw [show gram = g9 ⊗ₖ g5 from rfl, ← mul_kronecker_mul, ← mul_kronecker_mul, g, g',
      diagonal_kronecker_diagonal]
    congr 1

private def red (n : I → ℕ) : V →ₗ[ℤ] ((i : I) → ZMod (n i))
    where
  toFun x i := (x i : ZMod (n i))
  map_add' _ _ := by funext i; simp
  map_smul' c x := by funext i; simp [zsmul_eq_mul]

private lemma matrixCoker :
    Nonempty ((V ⧸ (Matrix.toLin' gram).range) ≃ₗ[ℤ] ((i : I) → ZMod (aligned i))) := by
  obtain ⟨L, B, R, S, lb, bl, rs, _, smith⟩ := tensorSmith
  let f : V →ₗ[ℤ] ((i : I) → ZMod (raw i)) := (red raw).comp (Matrix.toLin' L)
  have sur : Function.Surjective f := by
    intro v
    choose u hu using fun i => ZMod.intCast_surjective (v i); refine ⟨B *ᵥ u, ?_⟩
    funext i; change (((L *ᵥ B *ᵥ u) i : ℤ) : ZMod (raw i)) = v i
    rw [mulVec_mulVec, lb, one_mulVec, hu]
  have diag (x : V) (i : I) : (diagonal (fun j => (raw j : ℤ)) *ᵥ x) i = raw i * x i := by
    simp [mulVec, dotProduct, diagonal_apply]
  have ker : f.ker = (Matrix.toLin' gram).range := by
    ext z; constructor
    · intro hz
      have dvd (i : I) : (raw i : ℤ) ∣ (L *ᵥ z) i :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun (show f z = 0 from hz) i)
      choose u hu using dvd
      have e : L *ᵥ z = (L * gram * R) *ᵥ u := by rw [smith]; funext i; rw [diag, hu]
      refine ⟨R *ᵥ u, ?_⟩; change gram *ᵥ R *ᵥ u = z
      have eq := congrArg (fun t : V => B *ᵥ t) e
      simp only [mulVec_mulVec, bl, one_mulVec, ← Matrix.mul_assoc, one_mul] at eq
      simpa only [mulVec_mulVec] using eq.symm
    · rintro ⟨x, rfl⟩; apply LinearMap.mem_ker.mpr; funext i
      change (((L *ᵥ gram *ᵥ x) i : ℤ) : ZMod (raw i)) = 0
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr; refine ⟨(S *ᵥ x) i, ?_⟩
      rw [← diag, ← smith]; simp only [mulVec_mulVec, Matrix.mul_assoc, rs, mul_one]
  exact
    ⟨((Submodule.quotEquivOfEq _ _ ker.symm).trans (f.quotKerEquivOfSurjective sur)).trans
        align⟩

private abbrev ringLattice (K : Type*) [Field K] [NumberField K] : Submodule ℤ K :=
  (1 : Submodule (𝓞 K) K).restrictScalars ℤ

private noncomputable abbrev dualLattice (K : Type*) [Field K] [NumberField K] :
    Submodule ℤ K :=
  (Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 K) K)).restrictScalars ℤ

private lemma dualQuot (K : Type*) [Field K] [NumberField K] (b : Basis I ℤ (𝓞 K))
    (bg : ∀ i j, Algebra.trace ℤ (𝓞 K) (b i * b j) = gram i j) :
    Nonempty
      ((dualLattice K ⧸ (ringLattice K).comap (dualLattice K).subtype) ≃ₗ[ℤ]
        ((i : I) → ZMod (aligned i))) := by
  let O := ringLattice K; let D := dualLattice K
  let q := b.localizationLocalization ℚ (nonZeroDivisors ℤ) K
  have oq : O = Submodule.span ℤ (Set.range q) := by
    rw [b.localizationLocalization_span ℚ (nonZeroDivisors ℤ) K]; ext x
    exact Submodule.mem_one
  have dq : D = Submodule.span ℤ (Set.range q.traceDual) :=
    Submodule.traceDual_span_of_basis ℤ (1 : Submodule (𝓞 K) K) q oq
  let tr := LinearEquiv.ofEq D _ dq; let B := q.traceDual.restrictScalars ℤ
  let T := tr.trans B.equivFun
  have eval (x : D) (i : I) : ((T x i : ℤ) : ℚ) = Algebra.trace ℚ K (x.val * (b i : K)) := by
    change algebraMap ℤ ℚ (B.repr (tr x) i) = _
    rw [Module.Basis.restrictScalars_repr_apply, Module.Basis.traceDual_repr_apply,
      Algebra.traceForm_apply]
    simp [q, tr]
  have mem (y : 𝓞 K) : (y : K) ∈ D :=
    Submodule.one_le_traceDual_one (Submodule.mem_one.mpr ⟨y, rfl⟩)
  let emb : 𝓞 K →ₗ[ℤ] D :=
    (IsScalarTower.toAlgHom ℤ (𝓞 K) K).toLinearMap.codRestrict D mem
  have comp : T.toLinearMap.comp emb = (Matrix.toLin' gram).comp b.equivFun.toLinearMap := by
    apply b.ext; intro j; funext i
    change T (emb (b j)) i = (gram *ᵥ b.equivFun (b j)) i
    rw [show (gram *ᵥ b.equivFun (b j)) i = gram i j by
        simp [Matrix.mulVec, dotProduct, Basis.equivFun_self]]
    apply Int.cast_injective (α := ℚ); rw [eval, ← bg]
    change Algebra.trace ℚ K ((b j : K) * (b i : K)) = _
    rw [mul_comm, ← map_mul (algebraMap (𝓞 K) K), Algebra.coe_trace_int]
  have range :
    Submodule.map T.toLinearMap (O.comap D.subtype) = (Matrix.toLin' gram).range := by
    ext v; constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy⟩ :=
        Submodule.mem_one.mp (show x.val ∈ (1 : Submodule (𝓞 K) K) from hx)
      have xy : emb y = x := Subtype.ext hy; refine ⟨b.equivFun y, ?_⟩; rw [← xy]
      exact (LinearMap.congr_fun comp y).symm
    · rintro ⟨u, rfl⟩; let y := b.equivFun.symm u
      refine ⟨emb y, Submodule.mem_one.mpr ⟨y, rfl⟩, ?_⟩; change T (emb y) = _
      rw [show T (emb y) = _ from LinearMap.congr_fun comp y]
      change Matrix.toLin' gram (b.equivFun (b.equivFun.symm u)) = _
      rw [b.equivFun.apply_symm_apply]
  obtain ⟨e⟩ := matrixCoker
  exact ⟨(Submodule.Quotient.equiv (O.comap D.subtype) _ T range).trans e⟩

private def sortedSize (i : Fin 24) : ℕ :=
  if i.val < 6 then 3 else if i.val < 12 then 15 else 45

private def sortIndex : I ≃ Fin 24
    where
  toFun
    p :=
    ⟨if p.1.val < 3 then 2 * p.1.val + p.2.val % 2 + 6 * (p.2.val / 2)
      else 4 * p.1.val + p.2.val,
      by split <;> omega⟩
  invFun
    n :=
    if h : n.val < 12 then
      (⟨n.val % 6 / 2, by omega⟩, ⟨n.val % 2 + 2 * (n.val / 6), by omega⟩)
    else (⟨n.val / 4, by omega⟩, ⟨n.val % 4, by omega⟩)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private noncomputable def sortedEquiv :
    ((i : I) → ZMod (aligned i)) ≃ₗ[ℤ] ((j : Fin 24) → ZMod (sortedSize j)) := by
  have h : aligned = (fun i => sortedSize (sortIndex i)) := by decide +kernel
  rw [h]; exact LinearEquiv.piCongrLeft ℤ (fun j => ZMod (sortedSize j)) sortIndex

/-- **The Smith invariants of the conductor forty-five trace lattice.**
In the field of forty-fifth roots of unity, take a primitive root, its fifth
power of order nine, and its ninth power of order five. The products of the
first six powers of the order-nine root and the first four powers of the
order-five root form an integral basis, starting both exponent ranges at zero.

Use the bilinear pairing given by the trace of a product, with no complex
conjugation. The two factor matrices have integral Smith entries
$3,3,3,9,9,9$ and $1,5,5,5$. Their tensor product is the Gram matrix in the
product basis. The quotient of the trace-dual lattice by the ring of integers
has six cyclic factors of order three, six of order fifteen and twelve of
order forty-five. The signed field discriminant is $3^{36}5^{18}$.

Source: Robert B. Ash, [*A Course in Algebraic Number Theory*](https://faculty.math.illinois.edu/~r-ash/Ant/AntChapter7.pdf#page=4),
§7.1, problems 1–3, and §§7.2.4–7, pp. 4–7; see also §2.2, problems 6–9,
pp. 7–8, on dual bases (not read; unverified). The size and structure of the trace-dual quotient
at conductor forty-five are derived here. -/
public theorem smith_invariants_of_the_conductor_forty_five_trace_lattice (K : Type*)
    [Field K] [NumberField K] [IsCyclotomicExtension { 45 } ℚ K] {z : K}
    (hz : IsPrimitiveRoot z 45) :
    let N : Matrix (Fin 6) (Fin 6) ℤ := fun i j =>
      if (i.val + j.val) % 9 = 0 then 6 else if (i.val + j.val) % 3 = 0 then -3 else 0
    let M : Matrix (Fin 4) (Fin 4) ℤ := fun i j =>
      if (i.val + j.val) % 5 = 0 then 4 else -1
    let O : Submodule ℤ K := (1 : Submodule (𝓞 K) K).restrictScalars ℤ
    let D : Submodule ℤ K :=
      (Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 K) K)).restrictScalars ℤ
    (∃ b : Basis (Fin 6 × Fin 4) ℤ (𝓞 K),
        (∀ i, b i = (hz.toInteger ^ 5) ^ i.1.val * (hz.toInteger ^ 9) ^ i.2.val) ∧
          ∀ i j, Algebra.trace ℤ (𝓞 K) (b i * b j) = N i.1 j.1 * M i.2 j.2) ∧
      (∃ U V : Matrix (Fin 6) (Fin 6) ℤ,
          IsUnit U ∧
            IsUnit V ∧ U * N * V = diagonal (fun i => if i.val < 3 then 3 else 9)) ∧
        (∃ U V : Matrix (Fin 4) (Fin 4) ℤ,
            IsUnit U ∧
              IsUnit V ∧ U * M * V = diagonal (fun i => if i.val = 0 then 1 else 5)) ∧
          Nonempty
              ((D ⧸ O.comap D.subtype) ≃ₗ[ℤ]
                ((i : Fin 24) →
                  ZMod (if i.val < 6 then 3 else if i.val < 12 then 15 else 45))) ∧
            NumberField.discr K = 3 ^ 36 * 5 ^ 18 := by
  intro N M O D
  have n : g9 = N := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have m : g5 = M := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  obtain ⟨b, bb⟩ := basisExists K hz
  obtain ⟨p, r, q, s, _⟩ := roots hz.toInteger_isPrimitiveRoot
  have bg := gramValues p r q s b bb; obtain ⟨u⟩ := dualQuot K b bg
  obtain ⟨l₁, l₂, r₁, r₂, g⟩ := certNine; obtain ⟨f₁, f₂, v₁, v₂, h⟩ := certFive
  refine
    ⟨⟨b, bb, fun i j => by rw [bg]; change g9 _ _ * g5 _ _ = _; rw [n, m]⟩,
      ⟨leftNine, rightNine, ⟨⟨_, _, l₁, l₂⟩, rfl⟩, ⟨⟨_, _, r₁, r₂⟩, rfl⟩, ?_⟩,
      ⟨leftFive, rightFive, ⟨⟨_, _, f₁, f₂⟩, rfl⟩, ⟨⟨_, _, v₁, v₂⟩, rfl⟩, ?_⟩,
      ⟨u.trans sortedEquiv⟩, ?_⟩
  · rw [← n, g]; congr 1; decide +kernel
  · rw [← m, h]; congr 1; decide +kernel
  · rw [IsCyclotomicExtension.Rat.discr 45 K]; decide +kernel


end FortyFiveTrace
