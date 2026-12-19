/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.OrderOfElement

/-!
# Right ideals of index $p^2$ in $M_2(\mathbb Z_p)$

Modulo the scalar prime ideal, a right ideal is determined by the common subspace allowed
for the columns of its matrices. The nonzero proper subspaces of a plane are its lines.

## References

* J. Voight, *Quaternion Algebras*, v1.0.7u, Exercise 13.9, p. 208,
  <https://jvoight.github.io/quat-book.pdf>.
-/

namespace MathlibExt.NumberTheory

open Matrix Module
open scoped LinearAlgebra.Projectivization

private abbrev Mat (K : Type*) := Matrix (Fin 2) (Fin 2) K
private abbrev Vec (K : Type*) := Fin 2 → K
private abbrev rightClosed {S : Type*} [Ring S] (J : AddSubgroup S) :=
  ∀ A ∈ J, ∀ B : S, A*B ∈ J

private def cols {K} [Field K] (S : Submodule K (Vec K)) : AddSubgroup (Mat K) where
  carrier := {A | ∀ j, (fun i ↦ A i j) ∈ S}
  zero_mem' _ := S.zero_mem
  add_mem' hx hy j := S.add_mem (hx j) (hy j)
  neg_mem' hx j := S.neg_mem (hx j)

private lemma closed_cols {K} [Field K] (S : Submodule K (Vec K)) : rightClosed (cols S) := by
  intro A hA B j
  have h := S.add_mem (S.smul_mem (B 0 j) (hA 0)) (S.smul_mem (B 1 j) (hA 1))
  convert h using 1; ext i; simp [Matrix.mul_apply,Fin.sum_univ_succ,mul_comm]

private def singleCol {K} [Zero K] (v : Vec K) : Mat K := Matrix.of fun i ↦ ![v i,0]

private lemma mem_single {K} [Field K] (S : Submodule K (Vec K)) (v : Vec K) :
    singleCol v ∈ cols S ↔ v ∈ S := by
  constructor
  · intro h; exact h 0
  · intro h j; fin_cases j
    · exact h
    · exact S.zero_mem

private lemma cols_inj {K} [Field K] : Function.Injective (cols (K := K)) := by
  intro S T h; ext v; rw [← mem_single, ← mem_single T,h]

private lemma field_cols {K} [Field K] (J : AddSubgroup (Mat K)) (hj : rightClosed J) :
    ∃ S : Submodule K (Vec K), cols S = J := by
  let S : Submodule K (Vec K) := {
    carrier := {v | singleCol v ∈ J}
    zero_mem' := by
      change singleCol (0 : Vec K) ∈ J; convert J.zero_mem using 1
      ext i j; fin_cases j <;> rfl
    add_mem' := by
      intro x y hx hy; change singleCol _ ∈ J
      convert J.add_mem hx hy using 1; ext i j; fin_cases j <;> simp [singleCol]
    smul_mem' := by
      intro r x hx; change singleCol _ ∈ J
      convert hj (singleCol x) hx !![r,0;0,0] using 1
      ext i j; fin_cases j <;> simp [singleCol,Matrix.mul_apply,Fin.sum_univ_succ,mul_comm] }
  refine ⟨S,?_⟩; ext A; constructor
  · intro h
    have h0 := h 0; have h1 := hj _ (h 1 : singleCol _ ∈ J) !![0,1;0,0]
    convert J.add_mem (show singleCol (fun i ↦ A i 0) ∈ J from h0) h1 using 1
    ext i j; fin_cases j <;> simp [singleCol,Matrix.mul_apply,Fin.sum_univ_succ]
  · intro h j; change singleCol (fun i ↦ A i j) ∈ J
    convert hj A h (Matrix.single j 0 1) using 1
    ext i k; fin_cases k <;> simp [singleCol,Matrix.mul_apply,Matrix.single]

private lemma cols_bot {K} [Field K] : cols (⊥ : Submodule K (Vec K)) = ⊥ := by
  ext A; change (∀ j, (fun i ↦ A i j) = 0) ↔ A = 0
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ congrFun (h j) i, fun h _ ↦ h ▸ rfl⟩

private lemma cols_top {K} [Field K] : cols (⊤ : Submodule K (Vec K)) = ⊤ := by
  ext; simp [cols]

private lemma cols_card {K} [Field K] (S : Submodule K (Vec K)) (h : finrank K S = 1) :
    Nat.card (cols S) = (Nat.card K)^2 := by
  let e : cols S ≃ (Fin 2 → S) := {
    toFun := fun A j ↦ ⟨fun i ↦ A.val i j,A.property j⟩
    invFun := fun v ↦ ⟨Matrix.of fun i j ↦ (v j).val i, fun j ↦ (v j).property⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }
  let E : S ≃ₗ[K] K := LinearEquiv.ofFinrankEq _ _ (by simpa using h)
  simp [Nat.card_congr e,Nat.card_fun,Nat.card_congr E.toEquiv]

/-- **The right ideals of index $p^2$ in $M_2(\mathbb Z_p)$.**
Let $p$ be prime, $R=M_2(\mathbb Z_p)$, and $D$ the kernel of entrywise reduction
$A\mapsto\bar A$ from $R$ to $M_2(\mathbb F_p)$; then $D=pR$. A right ideal of $R$ (an additive
subgroup closed under right multiplication by $R$) has additive index $p^2$ in $R$ if and only if
it lies strictly between $D$ and $R$. These right ideals correspond bijectively to the lines $L$
in $\mathbb F_p^2$: the ideal attached to $L$ consists of the matrices $A$ such that
$\bar A v\in L$ for every $v\in\mathbb F_p^2$. There are $p+1$ of them.

Source: posed as an exercise in J. Voight, *Quaternion Algebras*, v1.0.7u, Exercise 13.9, p. 208,
<https://jvoight.github.io/quat-book.pdf>; the description by lines is (26.4.4) with $e=1$,
p. 427 (not read; unverified), the count is Lemma 26.4.1(b), p. 426 (not read; unverified), and
the index is (16.4.10), p. 256 (not read; unverified). -/
public theorem padic_matrix_prime_right_ideals (p : ℕ) [Fact p.Prime] :
    let Φ : Matrix (Fin 2) (Fin 2) ℤ_[p] →+* Matrix (Fin 2) (Fin 2) (ZMod p) :=
      PadicInt.toZMod.mapMatrix
    let D := Φ.toAddMonoidHom.ker
    let T := {J : AddSubgroup (Matrix (Fin 2) (Fin 2) ℤ_[p]) // D < J ∧ J < ⊤ ∧
      ∀ A ∈ J, ∀ B, A*B ∈ J}
    (∀ A, A ∈ D ↔ ∃ B : Matrix (Fin 2) (Fin 2) ℤ_[p], A = (p : ℤ_[p]) • B) ∧
    (∃ e : ℙ (ZMod p) (Fin 2 → ZMod p) ≃ T, ∀ L A,
      A ∈ (e L).val ↔ ∀ j, (fun i ↦ Φ A i j) ∈ L.submodule) ∧
      Nat.card T = p+1 ∧ (∀ J : T, J.val.index = p^2) ∧
      ∀ J : AddSubgroup (Matrix (Fin 2) (Fin 2) ℤ_[p]), (∀ A ∈ J, ∀ B, A*B ∈ J) →
        (J.index = p^2 ↔ D < J ∧ J < ⊤) := by
  classical
  intro Φ D T
  have hD : ∀ A, A ∈ D ↔ ∃ B : Matrix (Fin 2) (Fin 2) ℤ_[p], A = (p : ℤ_[p]) • B := by
    intro A; change Φ A = 0 ↔ _
    have entry (x : ℤ_[p]) : PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
      rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
        Ideal.mem_span_singleton]
    constructor
    · intro h; have he (i j) := (entry (A i j)).mp (congrArg (fun B : Mat (ZMod p) ↦ B i j) h)
      choose C hC using he; exact ⟨Matrix.of C,Matrix.ext hC⟩
    · rintro ⟨B,rfl⟩; ext i j; apply (entry _).mpr; exact dvd_mul_right ..
  refine ⟨hD, ?_⟩
  have hs : Function.Surjective Φ := by
    intro A; exact ⟨Matrix.of fun i j ↦ ((A i j).val : ℤ_[p]),by ext i j; simp [Φ]⟩
  let f := Φ.toAddMonoidHom
  have hs' : Function.Surjective f := hs
  have hmc (J : AddSubgroup (Mat (ZMod p))) : (J.comap f).map f = J :=
    AddSubgroup.map_comap_eq_self_of_surjective hs' J
  have hi (S T : Submodule (ZMod p) (Vec (ZMod p))) (h : (cols S).comap f = (cols T).comap f) :
      S = T := cols_inj (by simpa only [hmc] using congrArg (AddSubgroup.map f) h)
  have dim2 : finrank (ZMod p) (Vec (ZMod p)) = 2 := by simp [Vec]
  let make (L : ℙ (ZMod p) (Vec (ZMod p))) : T := ⟨(cols L.submodule).comap f,by
    have h1 : finrank (ZMod p) L.submodule = 1 := L.finrank_submodule
    refine ⟨lt_of_le_of_ne (AddSubgroup.ker_le_comap ..) ?_,lt_top_iff_ne_top.mpr ?_,?_⟩
    · intro h
      have hh : L.submodule = ⊥ := hi _ _ (by rw [cols_bot]; exact h.symm)
      rw [hh,finrank_bot] at h1; contradiction
    · intro h
      have hh : L.submodule = ⊤ := hi _ _ (by rw [cols_top]; exact h)
      rw [hh,finrank_top,dim2] at h1; contradiction
    · intro A ha B; change Φ (A*B) ∈ cols _; rw [map_mul]; exact closed_cols _ _ ha _⟩
  have inj : Function.Injective make := fun _ _ he ↦ Projectivization.submodule_injective
    (hi _ _ (congrArg Subtype.val he))
  have sur : Function.Surjective make := by
    rintro ⟨J,hlo,hhi,hclose⟩
    have hcm : (J.map f).comap f = J := AddSubgroup.comap_map_eq_self hlo.le
    obtain ⟨S,hS⟩ := field_cols (J.map f) (by
      rintro _ ⟨A,hA,rfl⟩ B; obtain ⟨B,rfl⟩ := hs B
      exact ⟨A*B,hclose A hA B,Φ.map_mul ..⟩)
    have hc : (cols S).comap f = J := by rw [hS,hcm]
    have hbot : S ≠ ⊥ := by rintro rfl; exact hlo.ne (by simpa [cols_bot,D,f] using hc)
    have htop : S ≠ ⊤ := by rintro rfl; exact hhi.ne (by simpa [cols_top] using hc.symm)
    have hdim : finrank (ZMod p) S = 1 := by
      have ha : finrank (ZMod p) S ≠ 0 := mt Submodule.finrank_eq_zero.mp hbot
      have hb := Submodule.finrank_lt htop
      omega
    exact ⟨Projectivization.mk'' S hdim,Subtype.ext (by simpa [make] using hc)⟩
  let e := Equiv.ofBijective make ⟨inj,sur⟩
  have hmat : Nat.card (Mat (ZMod p)) = p^2 * p^2 := by
    change Nat.card (Fin 2 → Fin 2 → ZMod p) = _
    simp [pow_two]
  have hidx : ∀ J : T, J.val.index = p^2 := by
    intro J; obtain ⟨L,rfl⟩ := sur J; change ((cols L.submodule).comap f).index = _
    rw [AddSubgroup.index_comap_of_surjective _ hs']
    have hh := (cols L.submodule).card_mul_index
    rw [hmat,cols_card _ L.finrank_submodule, show Nat.card (ZMod p) = p by simp] at hh
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos 2) hh
  refine ⟨⟨e,fun _ _ ↦ Iff.rfl⟩, ?_, hidx, ?_⟩
  · rw [← Nat.card_congr e,Projectivization.card_of_finrank_two _ _ dim2]; simp
  intro J hJ
  refine ⟨fun hJi ↦ ?_, fun h ↦ hidx ⟨J, h.1, h.2, hJ⟩⟩
  -- The columns allowed by `J` form an additive subgroup `M` of `ℤ_[p]²`, and `J` is `M × M`.
  let M : AddSubgroup (Vec ℤ_[p]) := {
    carrier := {v | singleCol v ∈ J}
    zero_mem' := by
      change singleCol (0 : Vec ℤ_[p]) ∈ J; convert J.zero_mem using 1
      ext i j; fin_cases j <;> rfl
    add_mem' := by
      intro x y hx hy; change singleCol _ ∈ J
      convert J.add_mem hx hy using 1; ext i j; fin_cases j <;> simp [singleCol]
    neg_mem' := by
      intro x hx; change singleCol _ ∈ J
      convert J.neg_mem hx using 1; ext i j; fin_cases j <;> simp [singleCol] }
  have hmem (A : Mat ℤ_[p]) : A ∈ J ↔ ∀ j, (fun i ↦ A i j) ∈ M := by
    constructor
    · intro h j; change singleCol (fun i ↦ A i j) ∈ J
      convert hJ A h (Matrix.single j 0 1) using 1
      ext i k; fin_cases k <;> simp [singleCol, Matrix.mul_apply, Matrix.single]
    · intro h
      have h0 := h 0; have h1 := hJ _ (h 1 : singleCol _ ∈ J) !![0, 1; 0, 0]
      convert J.add_mem (show singleCol (fun i ↦ A i 0) ∈ J from h0) h1 using 1
      ext i j; fin_cases j <;> simp [singleCol, Matrix.mul_apply, Fin.sum_univ_succ]
  let φ : Mat ℤ_[p] →+ Vec ℤ_[p] × Vec ℤ_[p] :=
    { toFun := fun A ↦ (fun i ↦ A i 0, fun i ↦ A i 1)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hφ : Function.Surjective φ := fun v ↦
    ⟨Matrix.of fun i j ↦ ![v.1 i, v.2 i] j, by ext i <;> rfl⟩
  have hJM : J = (M.prod M).comap φ := by
    ext A; rw [hmem, Fin.forall_fin_two]; exact Iff.rfl
  have hM : M.index = p := by
    rw [hJM, AddSubgroup.index_comap_of_surjective _ hφ, AddSubgroup.index_prod] at hJi
    exact Nat.mul_self_inj.mp (by rw [hJi]; ring)
  have hDJ : D ≤ J := by
    intro A hA; obtain ⟨B, rfl⟩ := (hD A).mp hA
    rw [hmem]; intro j
    have h := M.nsmul_index_mem (fun i ↦ B i j)
    rw [hM] at h
    convert h using 1; ext i; simp
  have hDi : D.index = p^2 * p^2 := by
    change f.ker.index = _
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hs', ← hmat]
    exact Nat.card_congr (Equiv.Set.univ _)
  have hp := (Fact.out : p.Prime).one_lt
  refine ⟨lt_of_le_of_ne hDJ ?_, lt_top_iff_ne_top.mpr ?_⟩
  · rintro rfl; rw [hDi] at hJi
    have : p^2 * p^2 > 1 * p^2 := Nat.mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
    omega
  · rintro rfl; rw [AddSubgroup.index_top] at hJi
    have : p^2 > 1 := by nlinarith
    omega

end MathlibExt.NumberTheory
