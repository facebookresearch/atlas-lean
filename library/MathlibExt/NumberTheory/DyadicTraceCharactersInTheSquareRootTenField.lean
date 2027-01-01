/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.QuadraticAlgebra
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

/-! # Trace characters at the dyadic ideal of the square-root-ten field -/

namespace MetaMathlibExt
open Ideal
private abbrev S :=
  Zsqrtd 10

private abbrev C :=
  AddCircle (1 : ℚ)

private abbrev s : S :=
  ⟨0, 1⟩

private abbrev P :=
  span ({(2 : S), s} : Set S)

private def coord (A B : ℤ) (x : S) : Prop :=
  A ∣ x.re ∧ B ∣ x.im

private lemma memP (x : S) : x ∈ P ↔ (2 : ℤ) ∣ x.re := by
  constructor
  · intro hx; obtain ⟨a, b, h⟩ := Ideal.mem_span_pair.mp hx; rw [← h];
    change (2 : ℤ) ∣ (a.re * 2 + 10 * a.im * 0) + (b.re * 0 + 10 * b.im * 1);
    exact ⟨a.re + 5 * b.im, by ring⟩
  · rintro ⟨t, T⟩; apply Ideal.mem_span_pair.mpr; refine ⟨⟨t, 0⟩, ⟨x.im, 0⟩, ?_⟩;
    apply Zsqrtd.ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul, s]; omega

private lemma P2 : P ^ 2 = span {(2 : S)} := by
  rw [pow_two, Ideal.span_pair_mul_span_pair]; apply le_antisymm
  · apply Ideal.span_le.mpr; rintro x (rfl | rfl | rfl | x);
    all_goals
      try { apply Ideal.mem_span_singleton.mpr; exact ⟨s, by rfl⟩
      };
        try { exact Ideal.mem_span_singleton.mpr ⟨2, rfl⟩
        }
    obtain rfl := Set.mem_singleton_iff.mp x
    exact Ideal.mem_span_singleton.mpr ⟨5, rfl⟩
  · apply Ideal.span_le.mpr; intro x H; obtain rfl := Set.mem_singleton_iff.mp H;
    let I := span ({(2 : S) * 2, 2 * s, s * 2, s * s} : Set S);
    have A : (2 : S) * 2 ∈ I := subset_span (by simp);
    have B : s * s ∈ I := subset_span (by simp); exact I.sub_mem B (I.mul_mem_left 2 A)

private lemma levelEven (r : ℕ) (x : S) : x ∈ P ^ (2 * r) ↔ coord (2 ^ r) (2 ^ r) x := by
  rw [pow_mul, P2, Ideal.span_singleton_pow, Ideal.mem_span_singleton];
  have E : (2 : S) ^ r = ⟨(2 : ℤ) ^ r, 0⟩ := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [pow_succ, ih];
      apply Zsqrtd.ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul, pow_succ]
  rw [E]; constructor
  · rintro ⟨y, rfl⟩; constructor <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
  · rintro ⟨⟨a, A⟩, ⟨b, B⟩⟩;
    exact ⟨⟨a, b⟩, by apply Zsqrtd.ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul, A, B]⟩

private lemma levelOdd (r : ℕ) (x : S) :
    x ∈ P ^ (2 * r + 1) ↔ coord (2 ^ (r + 1)) (2 ^ r) x := by
  rw [pow_succ, pow_mul, P2, Ideal.span_singleton_pow, mul_comm,
    Ideal.mem_mul_span_singleton];
  have E : (2 : S) ^ r = ⟨(2 : ℤ) ^ r, 0⟩ := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [pow_succ, ih];
      apply Zsqrtd.ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul, pow_succ]
  rw [E]; constructor
  · rintro ⟨y, H, rfl⟩; obtain ⟨a, A⟩ := (memP _).mp H; constructor
    · refine ⟨a, ?_⟩; simp [Zsqrtd.re_mul, A, pow_succ]; ring
    · refine ⟨y.im, ?_⟩; simp [Zsqrtd.im_mul]; ring
  · rintro ⟨⟨a, A⟩, ⟨b, B⟩⟩; refine ⟨⟨2 * a, b⟩, (memP _).mpr ⟨a, rfl⟩, ?_⟩;
    apply Zsqrtd.ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul, A, B, pow_succ] <;> ring

private noncomputable def phase (N : ℕ) (z : ℤ) : C :=
  ((z : ℚ) / (N : ℚ) : ℚ)

private lemma phaseEq {N : ℕ} (H : 0 < N) (a b : ℤ) :
    phase N a = phase N b ↔ (N : ℤ) ∣ a - b := by
  rw [← sub_eq_zero]; change (↑((a : ℚ) / N) : C) - ↑((b : ℚ) / N) = 0 ↔ _;
  rw [← AddCircle.coe_sub, ← sub_div, AddCircle.coe_eq_zero_iff]; constructor
  · rintro ⟨z, Z⟩; refine ⟨z, ?_⟩;
    rw [zsmul_eq_mul, mul_one, eq_div_iff (by positivity)] at Z;
    exact_mod_cast (by linarith [mul_comm (z : ℚ) (N : ℚ)] : (a : ℚ) - b = N * z)
  · rintro ⟨z, Z⟩; use z; rw [zsmul_eq_mul, mul_one, eq_div_iff (by positivity)];
    exact_mod_cast (by linarith [mul_comm z (N : ℤ)] : z * (N : ℤ) = a - b)

private lemma char_eval (χ : S →+ C) (x : S) : χ x = x.re • χ 1 + x.im • χ s := by
  have E : x = x.re • (1 : S) + x.im • s := by
    rw [zsmul_eq_mul, zsmul_eq_mul, mul_one];
    apply Zsqrtd.ext <;> simp [s]
  conv_lhs => rw [E, map_add, map_zsmul, map_zsmul]

private lemma phaseSum {N M : ℕ} (u v : ℤ) (x : S) :
    x.re • phase N u + x.im • phase M v = (↑((x.re : ℚ) * u / N + (x.im : ℚ) * v / M) : C) :=
  by
  dsimp [phase]; rw [← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul, ← AddCircle.coe_add];
  congr 1; rw [zsmul_eq_mul, zsmul_eq_mul]; ring

private def aa (r : ℕ) (oddLevel : Bool) :=
  2 ^ (r + (if oddLevel then 1 else 0))

private def bb (r : ℕ) :=
  2 ^ r

private abbrev char (I : Ideal S) :=
  { χ : S →+ C // ∀ x ∈ I, χ x = 0 }

private def level (r : ℕ) (o : Bool) :=
  2 * r + (if o then 1 else 0)

private lemma memLevel (r : ℕ) (o : Bool) (x : S) :
    x ∈ P ^ (level r o) ↔ coord (aa r o) (bb r) x := by
  cases o <;> simp [level, aa, bb, levelEven, levelOdd]

private def mkHom (u v : C) : S →+ C
    where
  toFun x := x.re • u + x.im • v
  map_zero' := by simp
  map_add' x y := by simp [add_zsmul]; abel

private lemma pairEquiv (r : ℕ) (o : Bool) :
    ∃ e : (Fin (aa r o) × Fin (bb r)) ≃ char (P ^ (level r o)),
      ∀ z x, (e z).1 x = x.re • phase (aa r o) z.1.val + x.im • phase (bb r) z.2.val := by
  let A := aa r o; let B := bb r; have a : 0 < A := by dsimp [A, aa]; positivity
  have b : 0 < B := by dsimp [B, bb]; positivity
  let L (z : Fin A × Fin B) := mkHom (phase A z.1.val) (phase B z.2.val)
  have Lmem (z : Fin A × Fin B) (x : S) (H : x ∈ P ^ (level r o)) : L z x = 0 := by
    obtain ⟨⟨d, D⟩, ⟨c, E⟩⟩ := (memLevel r o x).mp H
    change x.re • phase A _ + x.im • phase B _ = 0; change x.re = (A : ℤ) * d at D;
    change x.im = (B : ℤ) * c at E
    rw [D, E]; dsimp [phase];
    rw [← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul, ← AddCircle.coe_add,
      AddCircle.coe_eq_zero_iff];
    refine ⟨d * z.1.val + c * z.2.val, ?_⟩; push_cast;
    rw [zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]; push_cast; field_simp
  let l (z : Fin A × Fin B) : char (P ^ (level r o)) := ⟨L z, Lmem z⟩
  have atOne (z : Fin A × Fin B) : (l z).1 1 = phase A z.1.val := by simp [l, L, mkHom]
  have atS (z : Fin A × Fin B) : (l z).1 s = phase B z.2.val := by simp [l, L, mkHom, s]
  have inj {N : ℕ} (hN : 0 < N) (x y : Fin N) (H : phase N x.val = phase N y.val) : x = y := by
    obtain ⟨t, T⟩ := (phaseEq hN ..).mp H; apply Fin.ext; have X := x.isLt; have Y := y.isLt;
    by_cases h : t = 0
    · rw [h, mul_zero] at T; omega
    · rcases lt_or_gt_of_ne h with H | H
      · have := mul_le_mul_of_nonneg_left (by omega : t ≤ -1) (Int.natCast_nonneg N);
        simp at this; omega
      · have := mul_le_mul_of_nonneg_left (by omega : 1 ≤ t) (Int.natCast_nonneg N);
        simp at this; omega
  refine ⟨Equiv.ofBijective l ⟨?_, ?_⟩, fun _ _ ↦ rfl⟩
  · intro x y H; apply Prod.ext
    · apply inj a; rw [← atOne, ← atOne, H]
    · apply inj b; rw [← atS, ← atS, H]
  · intro χ
    have memA : ((A : ℕ) • (1 : S)) ∈ P ^ (level r o) := by
      rw [memLevel, nsmul_eq_mul, mul_one]; constructor <;> simp [A]
    have memB : ((B : ℕ) • s) ∈ P ^ (level r o) := by
      rw [memLevel, nsmul_eq_mul];
      constructor <;> simp [s, B]
    have HA := χ.2 _ memA; have HB := χ.2 _ memB; rw [map_nsmul] at HA HB
    obtain ⟨u, U, E⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1 : ℚ)) a).mp HA
    obtain ⟨v, V, F⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1 : ℚ)) b).mp HB
    refine ⟨(⟨u, U⟩, ⟨v, V⟩), Subtype.ext (AddMonoidHom.ext (fun x ↦ ?_))⟩
    change x.re • phase A (u : ℤ) + x.im • phase B (v : ℤ) = χ.1 x
    rw [char_eval χ.1, ← E, ← F]; simp [phase]

private noncomputable def fivePerm (r : ℕ) : Equiv.Perm (Fin (bb r)) := by
  let B := bb r; have pos : 0 < B := by dsimp [B, bb]; positivity
  let p (x : Fin B) : Fin B := ⟨(5 * x.val) % B, Nat.mod_lt _ pos⟩
  exact
    Equiv.ofBijective p
      (Finite.injective_iff_bijective.mp
        (fun x y H ↦
          Fin.ext
            ((Nat.ModEq.cancel_left_of_coprime
                  ((Nat.Coprime.pow_left r (by decide : Nat.Coprime 2 5)))
                  (congrArg Fin.val H)).eq_of_lt_of_lt
              x.isLt y.isLt)))

private lemma fivePhase (r : ℕ) (z : Fin (bb r)) :
    phase (bb r) (fivePerm r z).val = phase (bb r) (5 * z.val) := by
  apply (phaseEq (by dsimp [bb]; positivity) ..).mpr;
  change ((bb r : ℕ) : ℤ) ∣ (((5 * z.val) % (bb r) : ℕ) : ℤ) - 5 * z.val
  refine ⟨-((5 * z.val) / (bb r) : ℕ), ?_⟩; have H := Nat.mod_add_div (5 * z.val) (bb r);
  zify at H; push_cast at *; linarith

private abbrev elem {A B : ℕ} (z : Fin A × Fin B) : S :=
  ⟨z.1.val, z.2.val⟩

private noncomputable def theta (r : ℕ) (o : Bool) (x : S) :=
  if o then phase (aa r o) x.re else phase (aa r o) x.im

private lemma model (r : ℕ) (o : Bool) :
    ∃ e : (Fin (aa r o) × Fin (bb r)) ≃ char (P ^ (level r o)),
      ∀ z x, (e z).1 x = theta r o (elem z * x) := by
  cases o
  · obtain ⟨e, E⟩ := pairEquiv r false; refine ⟨(Equiv.prodComm _ _).trans e, ?_⟩; intro z x
    change (e (z.2, z.1)).1 x = phase (bb r) (elem z * x).im; rw [E, phaseSum];
    apply congrArg (fun q : ℚ ↦ (q : C));
    simp only [aa, bb, Bool.false_eq_true, ite_false, Nat.add_zero, elem, Zsqrtd.im_mul];
    push_cast; ring
  · obtain ⟨e, E⟩ := pairEquiv r true;
    refine ⟨(Equiv.prodCongr (Equiv.refl _) (fivePerm r)).trans e, ?_⟩; intro z x
    change (e (z.1, fivePerm r z.2)).1 x = phase (aa r true) (elem z * x).re;
    rw [E, fivePhase, phaseSum]; apply congrArg (fun q : ℚ ↦ (q : C));
    simp only [aa, bb, ite_true, elem, Zsqrtd.re_mul]; push_cast; field_simp; ring

private def primAt (k : ℕ) (χ : S →+ C) :=
  ∃ x ∈ P ^ (k - 1), χ x ≠ 0

private lemma phaseZero {N : ℕ} (H : 0 < N) (z : ℤ) : phase N z = 0 ↔ (N : ℤ) ∣ z := by
  simpa [phase] using phaseEq H z 0

private lemma doubleTest {N : ℤ} (H : N ≠ 0) (z : ℤ) : 2 * N ∣ N * z ↔ 2 ∣ z := by
  rw [mul_comm 2 N]; exact Int.mul_dvd_mul_iff_left H

private lemma primIff (r : ℕ) (o : Bool) (pos : 0 < level r o) (z : Fin (aa r o) × Fin (bb r))
    (χ : S →+ C) (E : ∀ x, χ x = theta r o (elem z * x)) :
    primAt (level r o) χ ↔ ¬(2 : ℤ) ∣ z.1.val := by
  cases o
  · cases r with
    | zero => simp [level] at pos
    | succ n =>
      let N : ℤ := 2 ^ n; have hn : N ≠ 0 := by dsimp [N]; positivity
      have pr : level (n + 1) false - 1 = 2 * n + 1 := by simp [level]; omega
      have ev (x : S) : χ x = 0 ↔ 2 * N ∣ (z.1.val : ℤ) * x.im + (z.2.val : ℤ) * x.re := by
        rw [E];
        simp only [theta, aa, Bool.false_eq_true, ite_false, Nat.add_zero, elem,
          Zsqrtd.im_mul];
        rw [phaseZero (by positivity)]; simp only [N, pow_succ];
        rw [mul_comm (2 : ℤ) _]; push_cast; rfl
      constructor
      · rintro ⟨x, X, A⟩ ⟨t, T⟩; rw [pr, levelOdd] at X; obtain ⟨⟨c, C'⟩, ⟨d, D⟩⟩ := X;
        apply A; apply (ev x).mpr; refine ⟨t * d + z.2.val * c, ?_⟩; rw [T, C', D, pow_succ];
        dsimp [N]; ring
      · intro H; refine ⟨⟨0, N⟩, ?_, ?_⟩
        · rw [pr, levelOdd]; exact ⟨dvd_zero _, dvd_refl _⟩
        · intro h; have A := (ev _).mp h;
          change 2 * N ∣ (z.1.val : ℤ) * N + (z.2.val : ℤ) * 0 at A;
          rw [mul_zero, add_zero, mul_comm (z.1.val : ℤ), doubleTest hn] at A; exact H A
  · let N : ℤ := 2 ^ r; have hn : N ≠ 0 := by dsimp [N]; positivity
    have pr : level r true - 1 = 2 * r := by simp [level]
    have ev (x : S) : χ x = 0 ↔ 2 * N ∣ (z.1.val : ℤ) * x.re + 10 * (z.2.val : ℤ) * x.im := by
      rw [E]; simp only [theta, aa, ite_true, elem, Zsqrtd.re_mul];
      rw [phaseZero (by positivity)]; simp only [N, pow_succ];
      rw [mul_comm (2 : ℤ) _]; push_cast; rfl
    constructor
    · rintro ⟨x, X, A⟩ ⟨t, T⟩; rw [pr, levelEven] at X; obtain ⟨⟨c, C'⟩, ⟨d, D⟩⟩ := X;
      apply A; apply (ev x).mpr; refine ⟨t * c + 5 * z.2.val * d, ?_⟩; rw [T, C', D];
      dsimp [N]; ring
    · intro H; refine ⟨⟨N, 0⟩, ?_, ?_⟩
      · rw [pr, levelEven]; exact ⟨dvd_refl _, dvd_zero _⟩
      · intro h; have A := (ev _).mp h;
        change 2 * N ∣ (z.1.val : ℤ) * N + 10 * (z.2.val : ℤ) * 0 at A;
        rw [mul_zero, add_zero, mul_comm (z.1.val : ℤ), doubleTest hn] at A; exact H A

private lemma charOrder (r : ℕ) (o : Bool) (z : Fin (aa r o) × Fin (bb r))
    (χ : char (P ^ (level r o))) (E : ∀ x, χ.1 x = theta r o (elem z * x))
    (H : ¬(2 : ℤ) ∣ z.1.val) : addOrderOf χ.1 = aa r o := by
  let A := aa r o; have pos : 0 < A := by dsimp [A, aa]; positivity
  have W (x : S) : A • x ∈ P ^ (level r o) := by
    rw [memLevel, nsmul_eq_mul];
    change (A : ℤ) ∣ (A * x : S).re ∧ ((bb r : ℕ) : ℤ) ∣ (A * x : S).im
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul];
    have BA : ((bb r : ℕ) : ℤ) ∣ (A : ℤ) := by
      dsimp [A, aa, bb];
      apply pow_dvd_pow; omega
    constructor
    · exact ⟨x.re, by simp⟩
    · exact BA.trans ⟨x.im, by simp⟩
  have hi : addOrderOf χ.1 ∣ A :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      (AddMonoidHom.ext
        (fun x ↦ by rw [AddMonoidHom.nsmul_apply, ← map_nsmul]; exact χ.2 _ (W x)))
  let g : S := if o then 1 else s
  have V : χ.1 g = phase A z.1.val := by
    rw [E];
    cases o <;> simp [theta, g, A, elem, s, Zsqrtd.im_mul]
  have cop : z.1.val.Coprime A :=
    (Nat.Coprime.pow_right _
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr
          (fun h ↦ H (Int.natCast_dvd_natCast.mpr h))).symm)
  have D : addOrderOf (χ.1 g) = A := by
    rw [V];
    simpa [phase] using (AddCircle.addOrderOf_div_of_gcd_eq_one (p := (1 : ℚ)) pos cop)
  apply Nat.dvd_antisymm hi; rw [← D]; exact addOrderOf_map_dvd (AddMonoidHom.eval g) χ.1

private lemma oddParams (m b : ℕ) :
    Nat.card { z : Fin (2 * m) × Fin b // ¬(2 : ℤ) ∣ z.1.val } = m * b := by
  let e : (Fin m × Fin b) ≃ { z : Fin (2 * m) × Fin b // ¬(2 : ℤ) ∣ z.1.val } :=
    { toFun := fun z ↦
        ⟨(⟨2 * z.1.val + 1, by have := z.1.isLt; omega⟩, z.2), by
          change ¬(2 : ℤ) ∣ ((2 * z.1.val + 1 : ℕ) : ℤ); push_cast; omega⟩
      invFun := fun z ↦ (⟨z.1.1.val / 2, by have := z.1.1.isLt; omega⟩, z.1.2)
      left_inv := fun z ↦ Prod.ext (Fin.ext (by dsimp; omega)) rfl
      right_inv := fun z ↦
        Subtype.ext
          (Prod.ext
            (Fin.ext (by have H := z.2; change ¬(2 : ℤ) ∣ (z.1.1.val : ℤ) at H; dsimp; omega))
            rfl) }
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_fin, Nat.card_fin]

private lemma countPrim (r : ℕ) (o : Bool) (K : 0 < level r o) :
    Nat.card { χ : char (P ^ (level r o)) // primAt (level r o) χ.1 } = 2 ^ (level r o - 1) := by
  obtain ⟨e, E⟩ := model r o;
  have H :=
    e.subtypeEquiv (p := fun z ↦ ¬(2 : ℤ) ∣ z.1.val) (q := fun χ ↦ primAt (level r o) χ.1)
      (fun z ↦ (primIff r o K z (e z).1 (E z)).symm)
  rw [← Nat.card_congr H]; cases o
  · cases r with
    | zero => simp [level] at K
    | succ n =>
      dsimp [aa, bb, level]; rw [pow_succ 2 n, mul_comm (2 ^ n) 2, oddParams];
      rw [mul_comm 2 (2 ^ n), ← pow_succ, ← pow_add,
        show 2 * (n + 1) - 1 = n + (n + 1) by omega]
  · dsimp [aa, bb, level]; rw [pow_succ, mul_comm (2 ^ r) 2, oddParams, ← pow_add]; congr 1;
    omega

private def quotientChars (I : Ideal S) : char I ≃ ((S ⧸ I) →+ C)
    where
  toFun χ := QuotientAddGroup.lift I.toAddSubgroup χ.1 (fun x hx ↦ χ.2 x hx)
  invFun
    χ :=
    ⟨χ.comp (Ideal.Quotient.mk I).toAddMonoidHom, fun x hx ↦ by
      change χ (Ideal.Quotient.mk I x) = 0;
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]⟩
  left_inv _ := rfl
  right_inv χ := AddMonoidHom.ext fun x ↦ Quotient.inductionOn' x (fun _ ↦ rfl)

private lemma quotParam (r : ℕ) (o : Bool) :
    Function.Bijective
      (fun z : Fin (aa r o) × Fin (bb r) ↦ Ideal.Quotient.mk (P ^ (level r o)) (elem z)) := by
  let A := aa r o; let B := bb r; have a : 0 < A := by dsimp [A, aa]; positivity
  have b : 0 < B := by dsimp [B, bb]; positivity
  have elemEq (x y : S) :
    Ideal.Quotient.mk (P ^ (level r o)) x = Ideal.Quotient.mk _ y ↔
      ((A : ℤ) ∣ x.re - y.re ∧ (B : ℤ) ∣ x.im - y.im) :=
    by rw [Ideal.Quotient.eq, memLevel]; rfl
  constructor
  · intro z w H; obtain ⟨U, V⟩ := (elemEq _ _).mp H
    have inj {n : ℕ} (x y : Fin n) (D : (n : ℤ) ∣ (x.val : ℤ) - y.val) : x = y := by
      apply Fin.ext;
      exact
        (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr D)).symm.eq_of_lt_of_lt x.isLt y.isLt
    exact Prod.ext (inj _ _ U) (inj _ _ V)
  · intro x; obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    let v (n : ℕ) (h : 0 < n) (t : ℤ) : Fin n := ⟨t.natMod n, Int.natMod_lt h.ne'⟩
    have V (n : ℕ) (h : 0 < n) (t : ℤ) : (n : ℤ) ∣ ((v n h t).val : ℤ) - t := by
      change _ ∣ ((t.natMod n : ℕ) : ℤ) - t;
      rw [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))];
      exact Int.modEq_iff_dvd.mp (Int.mod_modEq t n).symm
    exact ⟨(v A a y.re, v B b y.im), (elemEq _ _).mpr ⟨V A a _, V B b _⟩⟩

/-- **The trace characters at the dyadic prime of the square-root-ten field.**

Write $P=(2,s)$ for $s^2=10$. At positive integer level $k$ the real and radical coordinates run
modulo $2^{\lceil k/2\rceil}$ and $2^{\lfloor k/2\rfloor}$. The generator of the character module
sends $a+bs$ to $b/2^r$ at level $2r$, and to $a/2^{r+1}$ at level $2r+1$, modulo one. Multiplying
its argument by each of the residue classes gives every character exactly once. The character has
conductor $P^k$ exactly when the multiplier's real coordinate is odd; then its additive order is
$2^{\lceil k/2\rceil}$. There are $2^{k-1}$ such characters.

Source: Keith Conrad, [The Different Ideal](https://kconrad.math.uconn.edu/blurbs/gradnumthy/different.pdf#page=14),
Example 4.17 and Theorems 5.2–5.4. The level formulas and counts are derived here. -/
public theorem square_root_ten_dyadic_trace_characters (r : ℕ) (oddLevel : Bool)
    (hk : 0 < 2 * r + (if oddLevel then 1 else 0)) :
    let k := 2 * r + (if oddLevel then 1 else 0);
    let A := 2 ^ (r + (if oddLevel then 1 else 0));
    let B := 2 ^ r
    let I := Ideal.span ({(2 : Zsqrtd 10), ⟨0, 1⟩} : Set (Zsqrtd 10));
    let π := Ideal.Quotient.mk (I ^ k)
    ∃ e : (Fin A × Fin B) ≃ (((Zsqrtd 10) ⧸ I ^ k) →+ AddCircle (1 : ℚ)),
      Function.Bijective (fun z : Fin A × Fin B ↦ π (⟨z.1.val, z.2.val⟩ : Zsqrtd 10)) ∧
        (∀ z x,
            let y := (⟨z.1.val, z.2.val⟩ : Zsqrtd 10) * x;
            e z (π x) = ↑(((if oddLevel then y.re else y.im) : ℚ) / A)) ∧
          (∀ z, (∃ x ∈ I ^ (k - 1), e z (π x) ≠ 0) ↔ ¬(2 : ℤ) ∣ z.1.val) ∧
            (∀ z, ¬(2 : ℤ) ∣ z.1.val → addOrderOf (e z) = A) ∧
              Nat.card
                  { χ : ((Zsqrtd 10) ⧸ I ^ k) →+ AddCircle (1 : ℚ) //
                    ∃ x ∈ I ^ (k - 1), χ (π x) ≠ 0 } =
                2 ^ (k - 1) := by
  let k := level r oddLevel; let I := P ^ k; let π := Ideal.Quotient.mk I
  obtain ⟨e, E⟩ := model r oddLevel; let q := quotientChars I
  have ev (z x) : (q (e z)) (π x) = theta r oddLevel (elem z * x) := E z x
  have prim (z) : (∃ x ∈ P ^ (k - 1), (q (e z)) (π x) ≠ 0) ↔ ¬(2 : ℤ) ∣ z.1.val :=
    primIff r oddLevel hk z _ (E z)
  refine ⟨e.trans q, quotParam r oddLevel, ?_, prim, ?_, ?_⟩
  · intro z x; dsimp only; exact (ev z x).trans (by cases oddLevel <;> rfl)
  · intro z H; have O := charOrder r oddLevel z (e z) (E z) H
    have T (n : ℕ) : n • (q (e z)) = 0 ↔ n • (e z).1 = 0 := by
      constructor
      · intro N; ext x; exact DFunLike.congr_fun N (π x)
      · intro N; ext y; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y;
        exact DFunLike.congr_fun N x
    refine Eq.trans (b := addOrderOf (e z).1) ?_ O
    exact
      Nat.dvd_antisymm
        (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((T _).mpr (addOrderOf_nsmul_eq_zero _)))
        (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((T _).mp (addOrderOf_nsmul_eq_zero _)))
  · have H :=
      q.subtypeEquiv (p := fun χ ↦ primAt k χ.1) (q := fun χ ↦ ∃ x ∈ P ^ (k - 1), χ (π x) ≠ 0)
        (fun _ ↦ Iff.rfl)
    exact (Nat.card_congr H).symm.trans (countPrim r oddLevel hk)

/-- **Trace parameters for the parity of the dyadic level.**

In the rational quadratic algebra with $s^2=10$, the parameters $1/(2^{r+1}s)$ and $1/2^{r+2}$
give the even- and odd-level character generators under the field trace, respectively. -/
public theorem square_root_ten_dyadic_trace_parameters (r : ℕ) (a b : ℚ) :
    let x : QuadraticAlgebra ℚ 10 0 := ⟨a, b⟩
    Algebra.trace ℚ _ (x * ⟨0, 1 / (10 * 2 ^ (r + 1))⟩) = b / 2 ^ r ∧
      Algebra.trace ℚ _ (x * ⟨1 / 2 ^ (r + 2), 0⟩) = a / 2 ^ (r + 1) :=
  by
  dsimp only;
  rw [Algebra.trace_quadraticAlgebra_apply, Algebra.trace_quadraticAlgebra_apply];
  simp only [QuadraticAlgebra.trace_def, QuadraticAlgebra.re_mul, zero_mul, add_zero];
  simp only [pow_succ]; constructor <;> field_simp <;> ring

end MetaMathlibExt
