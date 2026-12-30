/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic

/-! # Trace of the square on two-by-two invertible matrices -/

namespace MetaMathlibExt
open Matrix Finset
open scoped BigOperators
private noncomputable def cnt {α : Type*} [Fintype α] (p : α → Prop) : ℤ := by
  classical exact ∑ x, if p x then 1 else 0

private lemma cntEq {α : Type*} [Fintype α] (p : α → Prop) : cnt p = ({x | p x}.ncard : ℤ) := by
  classical rw [cnt, sum_boole]; congr 1; rw [Set.ncard_eq_toFinset_card]; congr 1; ext; simp

private lemma cntProd {α β : Type*} [Fintype α] [Fintype β] (p : α × β → Prop) :
    cnt p = ∑ x, cnt (fun y ↦ p (x, y)) := by classical simp only [cnt, Fintype.sum_prod_type]

private lemma cntEquiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (p : β → Prop) :
    cnt (p ∘ e) = cnt p := by classical apply Fintype.sum_equiv e; intro _; rfl

private lemma cntSplit {α : Type*} [Fintype α] (p s : α → Prop) :
    cnt p = cnt (fun x ↦ p x ∧ s x) + cnt (fun x ↦ p x ∧ ¬s x) := by
  classical simp only [cnt, ← sum_add_distrib]; apply sum_congr rfl; intro x _;
  by_cases h : p x <;> by_cases d : s x <;> simp [h, d]

private abbrev pair (F : Type*) :=
  F × F

private abbrev quad (F : Type*) :=
  pair F × pair F

private abbrev mat (F : Type*) :=
  Matrix (Fin 2) (Fin 2) F

private def entries (F : Type*) : mat F ≃ quad F
    where
  toFun A := ((A 0 0, A 1 1), (A 0 1, A 1 0))
  invFun := fun ((a, d), (b, c)) ↦ !![a, b; c, d]
  left_inv _ := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

private lemma traceQ {F : Type*} [Field F] (A : mat F) :
    (A ^ 2).trace = (A 0 0) ^ 2 + (A 1 1) ^ 2 + 2 * (A 0 1 * A 1 0) := by
  simp [Matrix.trace, pow_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

private lemma traceD {F : Type*} [Field F] (A : mat F) (h : A.det = 0) :
    (A ^ 2).trace = (A.trace) ^ 2 := by
  rw [traceQ]; rw [Matrix.det_fin_two] at h;
  simp only [Matrix.trace, Fin.sum_univ_two, diag_apply]; linear_combination -2 * h

private lemma prodCount {F : Type*} [Field F] [Fintype F] [DecidableEq F] (t : F) :
    cnt (fun z : pair F ↦ z.1 * z.2 = t) =
      (Fintype.card F : ℤ) - 1 + if t = 0 then (Fintype.card F : ℤ) else 0 := by
  classical
  rw [cntProd];
  have row (x : F) :
    cnt (fun y : F ↦ x * y = t) =
      if x = 0 then (if t = 0 then (Fintype.card F : ℤ) else 0) else 1 := by
    by_cases h : x = 0
    · subst x; by_cases d : t = 0 <;> simp [cnt, d, eq_comm]
    · rw [ite_eq_right h];
      have H (y : F) : x * y = t ↔ y = t / x := by rw [eq_div_iff h, mul_comm]
      simp [cnt, H]
  simp_rw [row];
  have E :
    ∀ x : F,
      (if x = 0 then (if t = 0 then (Fintype.card F : ℤ) else 0) else 1) =
        1 + if x = 0 then (if t = 0 then (Fintype.card F : ℤ) else 0) - 1 else 0 :=
    by intro x; split_ifs <;> ring
  calc
    (∑ x : F, if x = 0 then (if t = 0 then (Fintype.card F : ℤ) else 0) else 1) =
        ∑ x : F, (1 + if x = 0 then (if t = 0 then (Fintype.card F : ℤ) else 0) - 1 else 0) :=
      sum_congr rfl (fun x _ ↦ E x)
    _ = _ := by
      rw [sum_add_distrib];
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, Finset.sum_ite_eq', mem_univ,
        ite_true];
      ring

private noncomputable abbrev sqrtN {F : Type*} [Field F] [Fintype F] (t : F) :=
  cnt (fun x : F ↦ x ^ 2 = t)

private lemma diffCount {F : Type*} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (t : F) :
    cnt (fun z : pair F ↦ z.1 ^ 2 - z.2 ^ 2 = t) = cnt (fun z : pair F ↦ z.1 * z.2 = t) := by
  let e : pair F ≃ pair F :=
    { toFun := fun (x, y) ↦ (x - y, x + y), invFun := fun (a, b) ↦ ((b + a) / 2, (b - a) / 2),
      left_inv := by rintro ⟨x, y⟩; apply Prod.ext <;> dsimp <;> field_simp <;> ring,
      right_inv := by rintro ⟨x, y⟩; apply Prod.ext <;> dsimp <;> field_simp <;> ring }
  apply Eq.trans _ (cntEquiv e (fun z : pair F ↦ z.1 * z.2 = t)); congr 1; ext z; dsimp [e];
  rw [show (z.1 - z.2) * (z.1 + z.2) = z.1 ^ 2 - z.2 ^ 2 by ring]

private lemma circle {F : Type*} [Field F] [Fintype F] [DecidableEq F] (H : ringChar F ≠ 2)
    (t : F) :
    cnt (fun z : pair F ↦ z.1 ^ 2 + z.2 ^ 2 = t) =
      Fintype.card F +
        quadraticChar F (-1) * (if t = 0 then (Fintype.card F : ℤ) - 1 else -1) := by
  classical
  have sq (b : F) : sqrtN b = 1 + quadraticChar F b := by
    rw [sqrtN, cntEq];
    rw [Set.ncard_eq_toFinset_card, add_comm];
    simpa only [Set.toFinite_toFinset] using quadraticChar_card_sqrts H b
  have h2 : (2 : F) ≠ 0 := fun e ↦ H ((CharP.ringChar_of_prime_eq_zero (by decide) e))
  have D := diffCount h2 t; rw [cntProd, prodCount] at D
  have d (x : F) : cnt (fun y : F ↦ x ^ 2 - y ^ 2 = t) = 1 + quadraticChar F (x ^ 2 - t) := by
    rw [← sq]; congr 1; funext y; apply propext;
    constructor <;> intro h <;> linear_combination -h
  change (∑ x, cnt (fun y : F ↦ x ^ 2 - y ^ 2 = t)) = _ at D; simp_rw [d] at D;
  rw [sum_add_distrib] at D; simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at D
  have eq (x : F) :
    cnt (fun y : F ↦ x ^ 2 + y ^ 2 = t) =
      1 + quadraticChar F (-1) * quadraticChar F (x ^ 2 - t) :=
    by
    rw [← map_mul, ← sq]; congr 1; funext y; apply propext;
    constructor <;> intro h <;> linear_combination h
  rw [cntProd]; change (∑ x, cnt (fun y : F ↦ x ^ 2 + y ^ 2 = t)) = _; simp_rw [eq];
  rw [sum_add_distrib, ← mul_sum]; simp only [sum_const, card_univ, nsmul_eq_mul, mul_one];
  split_ifs at * <;> linear_combination (quadraticChar F (-1)) * D

private lemma countAll {F : Type*} [Field F] [Fintype F] [DecidableEq F] (H : ringChar F ≠ 2)
    (t : F) :
    cnt (fun A : mat F ↦ (A ^ 2).trace = t) =
      (Fintype.card F : ℤ) ^ 3 +
        quadraticChar F (-1) * Fintype.card F *
          (if t = 0 then (Fintype.card F : ℤ) - 1 else -1) := by
  classical
  have h₂ : (2 : F) ≠ 0 := fun e ↦ H (CharP.ringChar_of_prime_eq_zero (by decide) e)
  let P (v : quad F) := v.1.1 ^ 2 + v.1.2 ^ 2 + 2 * (v.2.1 * v.2.2) = t
  have T : cnt (fun A : mat F ↦ (A ^ 2).trace = t) = cnt P := by
    rw [← cntEquiv (entries F) P]; congr 1; funext A; rw [traceQ]; rfl
  rw [T, cntProd]; let q : ℤ := Fintype.card F
  have row (v : pair F) :
    cnt (fun w : pair F ↦ P (v, w)) =
      (q - 1) + (if v.1 ^ 2 + v.2 ^ 2 = t then 1 else 0) * q := by
    let c := (t - (v.1 ^ 2 + v.2 ^ 2)) / 2
    have h : (fun w : pair F ↦ P (v, w)) = (fun w ↦ w.1 * w.2 = c) := by
      funext w;
      apply propext; dsimp [P, c]; rw [eq_div_iff h₂];
      constructor <;> intro h <;> linear_combination h
    have zero : c = 0 ↔ v.1 ^ 2 + v.2 ^ 2 = t := by
      dsimp [c];
      simp only [div_eq_zero_iff, sub_eq_zero, h₂, or_false]; exact eq_comm
    rw [h, prodCount]; by_cases z : c = 0
    · simp [z, zero.mp z, q]
    · have zz : ¬v.1 ^ 2 + v.2 ^ 2 = t := fun h ↦ z (zero.mpr h)
      simp [z, zz, q]
  simp_rw [row]; rw [sum_add_distrib, ← sum_mul];
  have same :
    (∑ v : pair F, if v.1 ^ 2 + v.2 ^ 2 = t then (1 : ℤ) else 0) =
      cnt (fun v : pair F ↦ v.1 ^ 2 + v.2 ^ 2 = t) :=
    by classical unfold cnt; apply sum_congr rfl; intro v _; split_ifs <;> rfl
  rw [same]
  rw [circle H]; by_cases z : t = 0 <;> simp [z, q, Fintype.card_prod] <;> ring

private lemma traceAndDet {F : Type*} [Field F] [Fintype F] [DecidableEq F] (u : F) :
    cnt (fun A : mat F ↦ A.trace = u ∧ A.det = 0) =
      (Fintype.card F : ℤ) ^ 2 + (if u = 0 then 0 else (Fintype.card F : ℤ)) := by
  classical
  let P (v : quad F) := v.1.1 + v.1.2 = u ∧ v.2.1 * v.2.2 = v.1.1 * v.1.2
  have H : cnt (fun A : mat F ↦ A.trace = u ∧ A.det = 0) = cnt P := by
    rw [← cntEquiv (entries F) P]; congr 1; funext A; apply propext;
    rw [Matrix.det_fin_two, sub_eq_zero];
    simp only [Matrix.trace, Fin.sum_univ_two, diag_apply];
    exact and_congr_right (fun _ ↦ eq_comm)
  rw [H, cntProd];
  have row (v : pair F) :
    cnt (fun b : pair F ↦ P (v, b)) =
      if v.2 = u - v.1 then cnt (fun b : pair F ↦ b.1 * b.2 = v.1 * v.2) else 0 := by
    by_cases h : v.2 = u - v.1
    · simp [P, h]
    · have e : v.1 + v.2 ≠ u := fun e ↦ h (by linear_combination e); simp [P, e, h, cnt]
  simp_rw [row]; rw [Fintype.sum_prod_type];
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]; simp_rw [prodCount];
  rw [sum_add_distrib]; let q : ℤ := Fintype.card F
  have e (x : F) : x * (u - x) = 0 ↔ x = 0 ∨ x = u := by
    simp [mul_eq_zero, sub_eq_zero, eq_comm]
  simp_rw [e]; by_cases h : u = 0
  · subst u; simp; ring
  · have eq (x : F) :
      (if x = 0 ∨ x = u then (q : ℤ) else 0) =
        (if x = 0 then q else 0) + (if x = u then q else 0) :=
      by by_cases a : x = 0 <;> by_cases b : x = u <;> simp_all
    change _ + (∑ x : F, if x = 0 ∨ x = u then q else 0) = _; simp_rw [eq];
    rw [sum_add_distrib]; simp [q, h]; ring

private lemma singular {F : Type*} [Field F] [Fintype F] [DecidableEq F] (t : F) :
    cnt (fun A : mat F ↦ (A ^ 2).trace = t ∧ A.det = 0) =
      if t = 0 then (Fintype.card F : ℤ) ^ 2
      else sqrtN t * (Fintype.card F) * (Fintype.card F + 1) := by
  classical
  let q : ℤ := Fintype.card F
  have V :
    cnt (fun A : mat F ↦ (A ^ 2).trace = t ∧ A.det = 0) =
      ∑ u : F, if u ^ 2 = t then cnt (fun A : mat F ↦ A.trace = u ∧ A.det = 0) else 0 := by
    simp only [cnt]; simp_rw [Finset.ite_sum_zero]; rw [sum_comm]; apply sum_congr rfl;
    intro A _
    have eq (u : F) :
      (if u ^ 2 = t then if A.trace = u ∧ A.det = 0 then (1 : ℤ) else 0 else 0) =
        if u = A.trace then (if A.trace ^ 2 = t ∧ A.det = 0 then 1 else 0) else 0 := by
      by_cases h : u = A.trace <;> by_cases e : u ^ 2 = t <;> by_cases d : A.det = 0 <;>
        simp_all [eq_comm]
    calc
      _ = (if A.trace ^ 2 = t ∧ A.det = 0 then (1 : ℤ) else 0) := by
        by_cases h : A.det = 0;
        · simp [h, traceD A h]
        · simp [h]
      _ =
          ∑ u : F,
            if u = A.trace then (if A.trace ^ 2 = t ∧ A.det = 0 then (1 : ℤ) else 0) else 0 :=
        by simp
      _ = _ := by
        apply sum_congr rfl; intro u _;
        convert (eq u).symm using 1; split_ifs <;> rfl
  rw [V]; simp_rw [traceAndDet]; by_cases h : t = 0
  · subst t; simp
  · rw [ite_eq_right h];
    have E (u : F) :
      (if u ^ 2 = t then q ^ 2 + (if u = 0 then 0 else q) else 0) =
        (if u ^ 2 = t then 1 else 0) * (q * (q + 1)) :=
      by by_cases z : u ^ 2 = t <;> by_cases e : u = 0 <;> simp_all; ring
    change (∑ u : F, if u ^ 2 = t then q ^ 2 + (if u = 0 then 0 else q) else 0) = _;
    rw [sum_congr rfl (fun u _ ↦ E u), ← sum_mul];
    have same : (∑ i : F, if i ^ 2 = t then (1 : ℤ) else 0) = sqrtN t := by
      unfold sqrtN cnt;
      apply sum_congr rfl; intro i _; split_ifs <;> rfl
    rw [same]; ring

private lemma charTwo {F : Type*} [Field F] [Fintype F] (H : ringChar F = 2)
    (t : F) : cnt (fun A : mat F ↦ (A ^ 2).trace = t) = (Fintype.card F : ℤ) ^ 3 := by
  classical
  let cp : CharP F 2 := H ▸ ringChar.charP F
  have zero : (2 : F) = 0 := CharP.cast_eq_zero F 2
  let sq : F → F := fun a ↦ a ^ 2;
  have inj : Function.Injective sq := by
    intro x y h; apply sub_eq_zero.mp;
    apply (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp; change x ^ 2 = y ^ 2 at h;
    linear_combination h + (y * y - x * y) * zero
  obtain ⟨u, U⟩ := (Finite.surjective_of_injective inj) t
  have E : (fun A : mat F ↦ (A ^ 2).trace = t) = (fun A ↦ A 1 1 = u - A 0 0) := by
    funext A;
    rw [traceQ, ← U]; apply propext;
    rw [zero, zero_mul, add_zero,
      show A 0 0 ^ 2 + A 1 1 ^ 2 = (A 0 0 + A 1 1) ^ 2 by
        linear_combination -(A 0 0 * A 1 1) * zero];
    exact inj.eq_iff.trans (by constructor <;> intro h <;> linear_combination h)
  let P (v : quad F) := v.1.2 = u - v.1.1
  rw [E]; change cnt (P ∘ entries F) = _; rw [cntEquiv]
  have e : { w : quad F // P w } ≃ F × F × F :=
    { toFun := fun w ↦ (w.val.1.1, w.val.2), invFun := fun w ↦ ⟨((w.1, u - w.1), w.2), rfl⟩,
      left_inv := by
        rintro ⟨⟨⟨a, b⟩, y⟩, B⟩; apply Subtype.ext;
        change ((a, u - a), y) = ((a, b), y); rw [show u - a = b from B.symm],
      right_inv := fun _ ↦ rfl }
  rw [cntEq, ← Nat.card_coe_set_eq]; change ((Nat.card { w : quad F // P w } : ℕ) : ℤ) = _;
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card]; push_cast;
  ring

private lemma countGL {F : Type*} [Field F] [Fintype F] (t : F) :
    ({g : GL (Fin 2) F | (g.val ^ 2).trace = t}.ncard : ℤ) =
      cnt (fun A : mat F ↦ (A ^ 2).trace = t ∧ ¬A.det = 0) := by
  rw [cntEq]; congr 1; apply Set.ncard_congr (fun g _ ↦ g.val)
  · intro g h; exact ⟨h, ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero⟩
  · intro g h _ _ e; exact Units.ext e
  · rintro A ⟨T, D⟩; exact ⟨GeneralLinearGroup.mkOfDetNeZero A D, T, rfl⟩

/-- **Trace-of-the-square fibers on invertible two-by-two matrices.**
Over a finite field of odd order $q$, write $ε$ for the quadratic character of $-1$.
Among all two-by-two matrices, the trace of the square takes the value zero
$q³+εq(q-1)$ times and each nonzero value $q³-εq$ times. In characteristic two, each
value occurs $q³$ times. To count only invertible matrices, subtract $q²$ at zero;
at a nonzero value $t$, subtract $q(q+1)$ for each square root of $t$.

Source: K. Conrad, [*Bilinear Forms*](https://kconrad.math.uconn.edu/blurbs/linmultialg/bilinearform.pdf),
Example 6.2, p. 35, for the trace-square quadratic form. The finite-field fiber counts
and the restriction to invertible matrices are derived here. -/
public theorem trace_of_the_square_fibers_on_invertible_two_by_two_matrices (F : Type*)
    [Field F] [Fintype F] [DecidableEq F] (t : F) :
    let q : ℤ := Fintype.card F;
    let e := quadraticChar F (-1)
    let total :=
      if ringChar F = 2 then q ^ 3 else q ^ 3 + e * q * (if t = 0 then q - 1 else -1)
    let r : ℤ := {x : F | x ^ 2 = t}.ncard
    ({A : Matrix (Fin 2) (Fin 2) F | (A ^ 2).trace = t}.ncard : ℤ) = total ∧
      ({A : GL (Fin 2) F | (A.val ^ 2).trace = t}.ncard : ℤ) =
        total - (if t = 0 then q ^ 2 else r * q * (q + 1)) := by
  intro q e total r;
  have H : cnt (fun A : mat F ↦ (A ^ 2).trace = t) = total := by
    dsimp only [total]; by_cases z : ringChar F = 2
    · rw [ite_eq_left z]; exact charTwo z t
    · rw [ite_eq_right z]; exact countAll z t
  refine ⟨(cntEq _).symm.trans H, ?_⟩; rw [countGL];
  have Z := cntSplit (fun A : mat F ↦ (A ^ 2).trace = t) (fun A ↦ A.det = 0);
  rw [H, singular] at Z
  have R : sqrtN t = r := cntEq _; rw [R] at Z; exact eq_sub_of_add_eq' Z.symm

end MetaMathlibExt
