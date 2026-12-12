/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.MinusFiveIdealClass
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# Free direct powers of the ideal (2, 1 + √-5) in the integers of ℚ(√-5)

## References

* J. S. Milne, *Algebraic Number Theory*, Chapter 3.
-/

namespace NumberField
open Ideal Module Finset
open scoped NumberField nonZeroDivisors
private lemma powerTest {R : Type*} [CommRing R] (I J : Ideal R) (n : ℕ)
    (h : ∀ v : Fin n → I, (∏ j, (v j : R)) ∈ J) : I ^ n ≤ J := by
  have aux (k : ℕ) (a : R) (H : ∀ v : Fin k → I, a * (∏ j, (v j : R)) ∈ J) :
    ∀ x ∈ I ^ k, a * x ∈ J := by
    induction k generalizing a with
    | zero =>
      intro x _
      have t := H (fun i => Fin.elim0 i)
      exact J.mul_mem_right x (by simpa using t : a ∈ J)
    | succ k ih =>
      intro z hz
      rw [pow_succ'] at hz
      refine Submodule.mul_induction_on (C := fun t : R => a * t ∈ J) hz ?_ ?_
      · intro x hx y hy
        rw [← mul_assoc]; apply ih (a * x) _ y hy; intro v
        have e := H (Fin.cons ⟨x, hx⟩ v)
        simpa [Fin.prod_univ_succ, mul_assoc] using e
      · intro x y ex ey; rw [mul_add]; exact J.add_mem ex ey
  intro x hx; simpa using aux n 1 (by simpa using h) x hx

private lemma detIdeal {R : Type*} [CommRing R] (I : Ideal R) {n : ℕ}
    (e : (Fin n → R) ≃ₗ[R] (Fin n → I)) : (I ^ n).IsPrincipal := by
  classical
  let b := (Pi.basisFun R (Fin n)).map e
  let M : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => (b j i).val
  have col (z : Fin n → I) (i : Fin n) : (z i : R) = ∑ j, M i j * b.repr z j := by
    have h := congrArg (fun x : Fin n → I => (x i : R)) (b.sum_repr z)
    simpa [M, mul_comm] using h.symm
  have detmem : M.det ∈ I ^ n := by
    rw [Matrix.det_apply]; apply (I ^ n).sum_mem; intro σ _
    have p :=
      Ideal.prod_mem_prod (I := fun _ : Fin n => I) (s := univ) (x := fun i => M (σ i) i)
        (fun i _ => (b i (σ i)).property)
    have hp : (∏ i, M (σ i) i) ∈ I ^ n := by simpa using p
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, hp]
  refine
    ⟨M.det,
      le_antisymm (powerTest I _ n ?_) ((Ideal.span_singleton_le_iff_mem _).mpr detmem)⟩
  intro v; let d (j : Fin n) : Fin n → I := Pi.single j (v j)
  let T := Matrix.of fun i j => b.repr (d j) i
  have mt : M * T = Matrix.diagonal (fun j => (v j : R)) := by
    ext i j
    rw [Matrix.mul_apply]; change (∑ k, M i k * b.repr (d j) k) = _; rw [← col]
    by_cases eq : i = j <;> simp [d, Matrix.diagonal, eq]
  rw [Ideal.mem_span_singleton]
  exact ⟨T.det, by rw [← Matrix.det_mul, mt, Matrix.det_diagonal]⟩

private lemma pair {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (θ : R)
    (ht : θ ^ 2 = -5) (I : Ideal R) (h₂ : (2 : R) ∈ I) (hp : 1 + θ ∈ I)
    (hs : I ^ 2 = Ideal.span {(2 : R)}) :
    ∃ e : (R × R) ≃ₗ[R] (I × I),
      ∀ a b : R,
        ((e (a, b)).1 : R) = 2 * a + (1 - θ) * b ∧
          ((e (a, b)).2 : R) = (1 + θ) * a + 2 * b := by
  have hm : 1 - θ ∈ I := by convert I.sub_mem h₂ hp using 1; ring
  let f : (R × R) →ₗ[R] (I × I) :=
    { toFun := fun x =>
        (⟨2 * x.1 + (1 - θ) * x.2,
            I.add_mem (I.mul_mem_right _ h₂) (I.mul_mem_right _ hm)⟩,
          ⟨(1 + θ) * x.1 + 2 * x.2,
            I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_right _ h₂)⟩)
      map_add' := by
        rintro ⟨a, b⟩ ⟨c, d⟩
        apply Prod.ext <;> apply Subtype.ext <;> dsimp <;> ring
      map_smul' := by
        rintro c ⟨a, b⟩
        apply Prod.ext <;> apply Subtype.ext <;> dsimp <;> ring }
  have canc {a b : R} (h : 2 * a = 2 * b) : a = b :=
    mul_left_cancel₀ (by norm_num : (2 : R) ≠ 0) h
  have size : (1 - θ) * (1 + θ) = 6 := by linear_combination -ht
  have inj : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h; have h₁ := congrArg (fun x : I × I => (x.1 : R)) h
    have h₂ := congrArg (fun x : I × I => (x.2 : R)) h; dsimp [f] at h₁ h₂
    apply Prod.ext <;> apply canc
    · dsimp; linear_combination -2 * h₁ + (1 - θ) * h₂ + (a - c) * ht
    · dsimp; linear_combination (1 + θ) * h₁ - 2 * h₂ + (b - d) * ht
  have divis {x y : R} (hx : x ∈ I) (hy : y ∈ I) : (2 : R) ∣ x * y := by
    apply Ideal.mem_span_singleton.mp; rw [← hs, pow_two]; exact Ideal.mul_mem_mul hx hy
  have sur : Function.Surjective f := by
    rintro ⟨x, y⟩; obtain ⟨s, eqs⟩ := divis hp x.property
    obtain ⟨t, eqt⟩ := divis hm y.property
    refine ⟨(-(x : R) + t, s - (y : R)), ?_⟩
    apply Prod.ext <;> apply Subtype.ext <;> apply canc <;> dsimp [f]
    · linear_combination -2 * eqt - (1 - θ) * eqs - (x : R) * ht
    · linear_combination -2 * eqs - (1 + θ) * eqt - (y : R) * ht
  exact ⟨LinearEquiv.ofBijective f ⟨inj, sur⟩, fun _ _ => ⟨rfl, rfl⟩⟩

private noncomputable def doublePi {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (n : ℕ) : (Fin n → M × M) ≃ₗ[R] (Fin n → M) × (Fin n → M)
    where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun x i := (x.1 i, x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def block {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (k : ℕ) : (Fin (k * 2) → M) ≃ₗ[R] (Fin k → M × M) :=
  (LinearEquiv.piCongrLeft R (fun _ : Fin (k * 2) => M) finProdFinEquiv).symm |>.trans
    ((LinearEquiv.curry R M (Fin k) (Fin 2)).trans
      (LinearEquiv.piCongrRight fun _ => LinearEquiv.finTwoArrow R M))

/-- **Even direct powers of $(2,1+\sqrt{-5})$ in the integers of $\mathbb Q(\sqrt{-5})$ are free.**
In the integers of the field generated by the square root of minus five, take the ideal
generated by two and one plus that square root. Two copies of the ideal are isomorphic to
two copies of the ring: the columns of an explicit isomorphism are $(2,1+\sqrt{-5})$ and
$(1-\sqrt{-5},2)$. More generally, a direct sum of copies of this ideal is free precisely
when the number of copies is even.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, the class-number-two example on p. 54 and the order-two ideal example in the notes
after Theorem 3.32, p. 58. The matrix and the parity criterion are derived here. -/
public theorem minus_five_nonprincipal_ideal_direct_powers_free_iff_even {K : Type*}
    [Field K] [NumberField K] (degree : finrank ℚ K = 2) (θ : 𝓞 K) (ht : θ ^ 2 = -5) :
    let R := 𝓞 K
    let I := Ideal.span ({2, 1 + θ} : Set R)
    (∃ e : (R × R) ≃ₗ[R] (I × I),
        ∀ a b : R,
          ((e (a, b)).1 : R) = 2 * a + (1 - θ) * b ∧
            ((e (a, b)).2 : R) = (1 + θ) * a + 2 * b) ∧
      (¬I.IsPrincipal) ∧ ∀ n : ℕ, Module.Free R (Fin n → I) ↔ Even n := by
  classical
  intro R I
  obtain ⟨sq, _, hI, ord, _⟩ :=
    classGroup_generated_by_two_one_add_sqrt_neg_five degree θ ht
  obtain ⟨e, he⟩ := pair θ ht I (subset_span (by simp)) (subset_span (by simp)) sq
  refine ⟨⟨e, he⟩, fun princ => ?_, ?_⟩
  · have eq := (ClassGroup.mk0_eq_one_iff hI).mpr princ; rw [eq, orderOf_one] at ord
    contradiction
  intro n; constructor
  · intro hf
    let f :=
      (doublePi (R := R) (M := R) n).symm.trans
        ((LinearEquiv.piCongrRight fun _ : Fin n => e).trans
          (doublePi (R := R) (M := I) n))
    have rank := f.finrank_eq
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi,
      Fintype.card_fin] at rank
    have dim : finrank R (Fin n → I) = n := by omega
    let b := (Module.finBasis R (Fin n → I)).reindex (finCongr dim)
    have principal := detIdeal I b.equivFun.symm
    have eq := (ClassGroup.mk0_eq_one_iff (pow_mem hI n)).mpr principal
    change ClassGroup.mk0 ((⟨I, hI⟩ : (Ideal R)⁰) ^ n) = 1 at eq
    rw [map_pow, ← orderOf_dvd_iff_pow_eq_one, ord] at eq; exact even_iff_two_dvd.mpr eq
  · rintro ⟨k, rfl⟩; rw [← Nat.mul_two]
    exact
      Module.Free.of_equiv
        ((block (R := R) (M := R) k).trans
          ((LinearEquiv.piCongrRight fun _ => e).trans (block (R := R) (M := I) k).symm))


end NumberField
