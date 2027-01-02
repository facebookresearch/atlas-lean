/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# The index-two sublattices of the four-dimensional critical lattice
-/

namespace CriticalFourLattice
open Matrix Finset
private abbrev V :=
  Fin 4 → ℤ

private abbrev Mat :=
  Matrix (Fin 4) (Fin 4) ℤ

private def B : Mat :=
  !![1, 1, 1, 1; -1, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

private def G : Mat :=
  !![2, 0, 1, 1; 0, 2, 1, 1; 1, 1, 2, 1; 1, 1, 1, 2]

private def orth : Mat :=
  2 • (1 : Mat)

private def chain : Mat :=
  !![2, -1, 0, 0; -1, 2, -1, 0; 0, -1, 2, 0; 0, 0, 0, 4]

private def bits (m : Fin 15) (i : Fin 4) : ZMod 2 :=
  ((m.val + 1) / 2 ^ i.val : ℕ)

private def M : Fin 15 → Mat :=
  ![!![0, 0, 0, -2; -1, 1, 0, -1; 0, -1, 1, 1; 0, 0, -1, 1],
    !![0, 0, -1, -1; 0, 0, 0, -2; -1, 1, 0, 1; 0, -1, 1, 1],
    !![0, 0, 1, 1; 0, 0, 1, -1; -1, 1, -1, 0; 0, -1, 0, 0],
    !![0, 0, 1, 1; -1, 1, 0, 1; 0, 0, 0, -2; 0, -1, 0, 0],
    !![0, 0, -1, -1; -1, 1, -1, 0; 0, 0, 1, -1; 0, -1, 1, 1],
    !![0, -1, 0, 0; 0, -1, 1, -1; 0, 1, -1, -1; -1, 1, 0, 1],
    !![0, -1, 1, 0; 0, -1, 0, -1; 0, 0, -1, 1; -1, 1, 0, 0],
    !![0, 0, 1, 1; -1, 1, 0, 1; 0, -1, 0, 0; 0, 0, 0, -2],
    !![0, 0, -1, -1; -1, 1, -1, 0; 0, -1, 1, 1; 0, 0, 1, -1],
    !![0, -1, 0, 0; 0, -1, 1, -1; -1, 1, 0, 1; 0, 1, -1, -1],
    !![0, -1, 1, 0; 0, -1, 0, -1; -1, 1, 0, 0; 0, 0, -1, 1],
    !![0, -1, 1, 0; -1, 0, 1, 0; 0, 0, -1, -1; 0, 0, -1, 1],
    !![0, -1, 0, 0; -1, 0, 0, 1; 0, 0, 1, -1; 0, 1, -1, -1],
    !![-1, 0, 0, 1; -1, 0, 1, 0; 0, 1, -1, -1; 1, -1, 0, -1],
    !![1, 0, 0, -1; 0, 0, 1, -1; -1, 1, -1, 0; 0, -1, 0, 0]]

private def N : Fin 15 → Mat :=
  ![!![-1, -2, -2, -2; -2, 0, -2, -2; -1, 0, 0, -2; -1, 0, 0, 0],
    !![-2, -1, -2, -2; -2, 0, 0, -2; -2, 1, 0, 0; 0, -1, 0, 0],
    !![-1, -1, -2, -2; 0, 0, 0, -2; 1, 1, 0, 0; 1, -1, 0, 0],
    !![0, -2, -1, -2; 0, 0, 0, -2; 2, 0, 1, 0; 0, 0, -1, 0],
    !![-1, -2, -1, -2; -2, 0, 0, -2; -1, 0, 1, 0; -1, 0, -1, 0],
    !![-2, -1, -1, -2; -2, 0, 0, 0; -2, 1, -1, 0; 0, -1, -1, 0],
    !![-1, -1, -1, -2; -1, -1, -1, 0; 1, -1, -1, 0; 1, -1, 1, 0],
    !![0, -2, -2, -1; 0, 0, -2, 0; 2, 0, 0, 1; 0, 0, 0, -1],
    !![-1, -2, -2, -1; -2, 0, -2, 0; -1, 0, 0, 1; -1, 0, 0, -1],
    !![-2, -1, -2, -1; -2, 0, 0, 0; -2, 1, 0, -1; 0, -1, 0, -1],
    !![-1, -1, -2, -1; -1, -1, 0, -1; 1, -1, 0, -1; 1, -1, 0, 1],
    !![0, -2, -1, -1; -2, 0, -1, -1; 0, 0, -1, -1; 0, 0, -1, 1],
    !![-1, -2, -1, -1; -2, 0, 0, 0; -1, 0, 1, -1; -1, 0, -1, -1],
    !![-2, -1, -1, -1; -2, 0, 0, -2; -2, 1, -1, -1; 0, -1, -1, -1],
    !![1, -1, -1, -1; 0, 0, 0, -2; -1, 1, -1, -1; -1, -1, -1, -1]]

private def short (m : Fin 15) : Bool :=
  ![false, false, false, false, false, false, true, false, false, false, true, true,
      false, false, false]
    m

private def lab (m : Fin 15) (x : V) : ZMod 2 :=
  ∑ i, bits m i * (x i : ZMod 2)

private def H (m : Fin 15) : AddSubgroup V :=
  AddMonoidHom.ker
    { toFun := lab m, map_zero' := by simp [lab],
      map_add' := by intro x y; simp [lab, mul_add, sum_add_distrib] }

private lemma cert :
    ∀ m : Fin 15,
      M m * N m = 2 • (1 : Mat) ∧
        N m * M m = 2 • (1 : Mat) ∧
          (M m)ᵀ * G * M m = (if short m then orth else chain) ∧
            ((M m)ᵀ * G * M m).det = 16 ∧
              (∀ i : Fin 4,
                  (fun j : Fin 4 => ((N m i j : ℤ) : ZMod 2)) = 0 ∨
                    (fun j : Fin 4 => ((N m i j : ℤ) : ZMod 2)) = bits m) ∧
                (∀ i : Fin 4, ∑ j, bits m j * ((M m j i : ℤ) : ZMod 2) = 0) :=
  by decide +kernel

private def unitVec (i : Fin 4) : V :=
  Pi.single i 1

private lemma dotUnit (m : Fin 15) (i : Fin 4) : lab m (unitVec i) = bits m i := by
  simp [lab, unitVec, Pi.single_apply, mul_ite]

private lemma nonzeroBits (m : Fin 15) : bits m ≠ 0 :=
  (by decide +kernel : ∀ m : Fin 15, bits m ≠ 0) m

private lemma onto (m : Fin 15) : Function.Surjective (lab m) := by
  intro y; have cases : y = 0 ∨ y = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) y
  rcases cases with rfl | rfl
  · exact ⟨0, by simp [lab]⟩
  · obtain ⟨i, h⟩ := (by decide +kernel : ∀ m : Fin 15, ∃ i, bits m i = 1) m
    exact ⟨unitVec i, (dotUnit m i).trans h⟩

private def hom (m : Fin 15) : V →+ ZMod 2 :=
  { toFun := lab m, map_zero' := by simp [lab],
    map_add' := by intro x y; simp [lab, mul_add, sum_add_distrib] }

private lemma index (m : Fin 15) : (H m).index = 2 := by
  change (hom m).ker.index = 2
  rw [AddSubgroup.index_ker, (hom m).range_eq_top.mpr (onto m), AddSubgroup.card_top,
    Nat.card_zmod]

private lemma distinct : Function.Injective H := by
  intro i j h
  apply (by decide +kernel : Function.Injective bits); funext k
  have a : unitVec k ∈ H i ↔ unitVec k ∈ H j := h ▸ Iff.rfl
  change lab i (unitVec k) = 0 ↔ lab j (unitVec k) = 0 at a; rw [dotUnit, dotUnit] at a
  exact (by decide : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b) _ _ a

private lemma exhaustive (S : AddSubgroup V) (idx : S.index = 2) :
    ∃ m : Fin 15, H m = S := by
  have sz : Nat.card (V ⧸ S) = 2 := idx
  let e : V ⧸ S ≃+ ZMod 2 :=
    (zmodAddCyclicAddEquiv (isAddCyclic_of_prime_card sz)).symm.trans
      (ZMod.ringEquivCongr sz).toAddEquiv
  let p := e.toAddMonoidHom.comp (QuotientAddGroup.mk' S)
  let f : Fin 4 → ZMod 2 := fun i => p (unitVec i)
  have decomp (x : V) : x = ∑ i, x i • unitVec i := by
    ext j
    simp [unitVec, Finset.sum_apply, Pi.single_apply]
  have formula (x : V) : p x = ∑ i, f i * (x i : ZMod 2) := by
    conv_lhs => rw [decomp x, map_sum]
    apply sum_congr rfl; intro i _; rw [map_zsmul, zsmul_eq_mul, mul_comm]
  have sur : Function.Surjective p :=
    e.surjective.comp (QuotientAddGroup.mk'_surjective S)
  have nz : f ≠ 0 := by intro z; obtain ⟨x, h⟩ := sur 1; rw [formula, z] at h; simp at h
  obtain ⟨m, hm⟩ :=
    (by decide +kernel : ∀ f : Fin 4 → ZMod 2, f ≠ 0 → ∃ m : Fin 15, bits m = f) f nz
  refine ⟨m, ?_⟩; ext x; change (∑ i, bits m i * (x i : ZMod 2)) = 0 ↔ x ∈ S
  rw [hm, ← formula]; change e (QuotientAddGroup.mk' S x) = 0 ↔ _
  rw [← e.map_zero, e.injective.eq_iff, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_zero_iff]

private noncomputable def indexEquiv : { S : AddSubgroup V // S.index = 2 } ≃ Fin 15 :=
  (Equiv.ofBijective
      (fun m : Fin 15 => (⟨H m, index m⟩ : { S : AddSubgroup V // S.index = 2 }))
      ⟨fun _ _ h => distinct (congrArg Subtype.val h), by
        rintro ⟨S, idx⟩
        obtain ⟨m, rfl⟩ := exhaustive _ idx; exact ⟨m, rfl⟩⟩).symm

private lemma image (m : Fin 15) (x : V) : x ∈ H m ↔ ∃ z : V, x = M m *ᵥ z := by
  let c := cert m
  have red (x : V) (i : Fin 4) :
    (((N m *ᵥ x) i : ℤ) : ZMod 2) = ∑ j, ((N m i j : ℤ) : ZMod 2) * (x j : ZMod 2) := by
    simp [Matrix.mulVec, dotProduct, Int.cast_sum]
  constructor
  · intro hx
    have even (i : Fin 4) : (2 : ℤ) ∣ (N m *ᵥ x) i := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp; rw [red]
      rcases c.2.2.2.2.1 i with h | h
      · simp only [show ∀ j, ((N m i j : ℤ) : ZMod 2) = 0 from fun j => congrFun h j,
          zero_mul, sum_const_zero]
      · simpa only [fun j => congrFun h j] using
          (show (∑ j, bits m j * (x j : ZMod 2)) = 0 from hx)
    let z : V := fun i => (N m *ᵥ x) i / 2
    have z2 : (2 : ℤ) • z = N m *ᵥ x := by
      funext i
      change 2 * ((N m *ᵥ x) i / 2) = (N m *ᵥ x) i; exact Int.mul_ediv_cancel' (even i)
    have eq := congrArg (fun y : V => M m *ᵥ y) z2
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, c.1, Matrix.smul_mulVec,
      Matrix.one_mulVec] at eq
    exact
      ⟨z,
        funext fun i => by
          have v := congrFun eq i
          change 2 * ((M m *ᵥ z) i) = 2 * (x i) at v; omega⟩
  · rintro ⟨z, rfl⟩; change (∑ i, bits m i * ((∑ j, M m i j * z j : ℤ) : ZMod 2)) = 0
    push_cast; simp_rw [mul_sum, ← mul_assoc]; rw [sum_comm]
    simp only [← sum_mul, c.2.2.2.2.2, zero_mul, sum_const_zero]

private def length (x : V) : ℤ :=
  ∑ i, ((B *ᵥ x) i) ^ 2

private lemma model (x : V) :
    length x =
      2 *
        (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 +
            x 1 * x 3 +
          x 2 * x 3) :=
  by simp [length, B, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring

private lemma evenImage (v : V) : (∃ x : V, v = B *ᵥ x) ↔ Even (∑ i, v i) := by
  simp only [Fin.sum_univ_four]; constructor
  · rintro ⟨x, rfl⟩; refine ⟨x 1 + x 2 + x 3, ?_⟩
    simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring
  · rintro ⟨u, eq⟩; refine ⟨![u - v 1 - v 2 - v 3, u - v 2 - v 3, v 2, v 3], ?_⟩
    funext i; fin_cases i <;> simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    omega

private lemma limits (x : V) (h : length x = 2) : ∀ i, -2 ≤ x i ∧ x i ≤ 2 := by
  have bd (i : Fin 4) : -1 ≤ (B *ᵥ x) i ∧ (B *ᵥ x) i ≤ 1 := by
    have le : ((B *ᵥ x) i) ^ 2 ≤ length x :=
      single_le_sum (f := fun j => ((B *ᵥ x) j) ^ 2) (fun j _ => sq_nonneg _)
        (mem_univ i)
    rw [h] at le; constructor <;> by_contra! n <;> nlinarith
  have a := bd 0; have b := bd 1; have c := bd 2; have d := bd 3
  simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at a b c d; intro i; fin_cases i
  · change -2 ≤ x 0 ∧ x 0 ≤ 2; omega
  · change -2 ≤ x 1 ∧ x 1 ≤ 2; omega
  · change -2 ≤ x 2 ∧ x 2 ≤ 2; omega
  · change -2 ≤ x 3 ∧ x 3 ≤ 2; omega

private def decode (v : Fin 4 → Fin 5) : V := fun i => (v i).val - 2

private lemma roots (m : Fin 15) :
    Nat.card { x : V // x ∈ H m ∧ length x = 2 } = if short m then 8 else 12 := by
  let enc (x : { x : V // x ∈ H m ∧ length x = 2 }) (i : Fin 4) : Fin 5 :=
    ⟨(x.val i + 2).toNat, by have := limits x.val x.prop.2 i; omega⟩
  have dec (x : { x : V // x ∈ H m ∧ length x = 2 }) : decode (enc x) = x.val := by
    funext i; have := limits x.val x.prop.2 i; dsimp [decode, enc]; omega
  let e :
    { x : V // x ∈ H m ∧ length x = 2 } ≃
      { v : Fin 4 → Fin 5 // lab m (decode v) = 0 ∧ length (decode v) = 2 } :=
    { toFun := fun x => ⟨enc x, by rw [dec]; exact x.prop⟩,
      invFun := fun v => ⟨decode v.val, v.prop⟩, left_inv := fun x => Subtype.ext (dec x),
      right_inv := by
        intro v; apply Subtype.ext; funext i; apply Fin.ext
        dsimp [decode, enc]; omega }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact
    (by decide +kernel :
        ∀ j : Fin 15,
          ({v : Fin 4 → Fin 5 | lab j (decode v) = 0 ∧ length (decode v) = 2} :
                Finset _).card =
            if short j then 8 else 12)
      m

private lemma leastRoot (m : Fin 15) :
    IsLeast {z : ℤ | ∃ x ∈ H m, x ≠ 0 ∧ z = length x} 2 := by
  have pos : 0 < Nat.card { x : V // x ∈ H m ∧ length x = 2 } := by
    rw [roots]
    split <;> decide
  obtain ⟨⟨x, hx, lx⟩⟩ := (Nat.card_pos_iff.mp pos).1; refine ⟨⟨x, hx, ?_, lx.symm⟩, ?_⟩
  · rintro rfl; rw [model] at lx; norm_num at lx
  · rintro z ⟨v, _, nv, rfl⟩
    have non : 0 ≤ length v := sum_nonneg (fun i _ => sq_nonneg _)
    have nz : length v ≠ 0 := by
      intro e
      have vanish (i : Fin 4) : (B *ᵥ v) i = 0 := by
        have h : ((B *ᵥ v) i) ^ 2 ≤ length v :=
          single_le_sum (f := fun j => ((B *ᵥ v) j) ^ 2) (fun _ _ => sq_nonneg _)
            (mem_univ i)
        rw [e] at h; exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))
      have h₀ : v 0 + (v 1 + (v 2 + v 3)) = 0 := by
        simpa [B, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, add_assoc] using vanish 0
      have h₁ : -v 0 + v 1 = 0 := by
        simpa [B, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using vanish 1
      have h₂ : v 2 = 0 := by
        simpa [B, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using vanish 2
      have h₃ : v 3 = 0 := by
        simpa [B, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using vanish 3
      apply nv; funext i; fin_cases i
      · change v 0 = 0; omega
      · change v 1 = 0; omega
      · exact h₂
      · exact h₃
    rw [model] at *; omega

/-- **The fifteen index-two sublattices of the critical four-dimensional lattice.**
Twice the critical form is the squared Euclidean length on the lattice of
integer quadruples with even coordinate sum. Use the ordered basis consisting
of the first coordinate vector minus the second, and the first coordinate
vector plus each of the second, third and fourth. In these basis coordinates
each nonzero parity functional gives an index-two sublattice, and every such
sublattice occurs exactly once.

Three of the fifteen have an integral basis of four orthogonal roots of squared
length two. The other twelve have an integral basis for a chain of three roots
of type $A_3$ perpendicular to a vector of squared length four. The Gram
determinant is sixteen in both cases. The minima are two, attained at eight
vectors in the orthogonal case and twelve in the chain case. The change of
basis describes the whole sublattice, not just a sublattice with the stated
Gram matrix.

Source: Pete L. Clark, [*Geometry of Numbers with Applications to Number Theory*](http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf#page=57),
proof of Theorem 10.6, p. 57 (not read; unverified). The source exhibits the critical form; the
index-two classification and the counts of shortest vectors are deductions. -/
public theorem index_two_sublattices_of_the_critical_four_lattice :
    let V := Fin 4 → ℤ
    let C : Matrix (Fin 4) (Fin 4) ℤ :=
      !![1, 1, 1, 1; -1, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
    let L (x : V) := ∑ i, ((C *ᵥ x) i) ^ 2
    let S := { H : AddSubgroup V // H.index = 2 }
    (∀ v : V, (∃ x : V, v = C *ᵥ x) ↔ Even (∑ i, v i)) ∧
      C.det = 2 ∧
        (∀ x : V,
            L x =
              2 *
                (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 0 * x 2 + x 0 * x 3 +
                      x 1 * x 2 +
                    x 1 * x 3 +
                  x 2 * x 3)) ∧
          ∃ (e : Fin 15 ≃ S) (orth : Fin 15 → Bool),
            Nat.card S = 15 ∧
              Nat.card { i : Fin 15 // orth i = true } = 3 ∧
                Nat.card { i : Fin 15 // orth i = false } = 12 ∧
                  ∀ i : Fin 15,
                    (∀ x : V,
                        x ∈ (e i).val ↔
                          ∑ j : Fin 4,
                              (((i.val + 1) / 2 ^ j.val : ℕ) : ZMod 2) * (x j : ZMod 2) =
                            0) ∧
                      (∃ A : Matrix (Fin 4) (Fin 4) ℤ,
                          (∀ x : V, x ∈ (e i).val ↔ ∃ z : V, x = A *ᵥ z) ∧
                            A.det.natAbs = 2 ∧
                              (Aᵀ * (Cᵀ * C) * A).det = 16 ∧
                                Aᵀ * (Cᵀ * C) * A =
                                  (if orth i then 2 • (1 : Matrix (Fin 4) (Fin 4) ℤ)
                                  else
                                    !![2, -1, 0, 0;
                                      -1, 2, -1, 0;
                                      0, -1, 2, 0;
                                      0, 0, 0, 4])) ∧
                        IsLeast {z : ℤ | ∃ x ∈ (e i).val, x ≠ 0 ∧ z = L x} 2 ∧
                          Nat.card { x : V // x ∈ (e i).val ∧ L x = 2 } =
                            if orth i then 8 else 12 := by
  intro V C L S; let e := indexEquiv.symm
  refine
    ⟨evenImage, by decide, model, e, short,
      (Nat.card_congr indexEquiv).trans (Nat.card_fin 15), ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide
  · intro i; have gram : Bᵀ * B = G := by decide +kernel
    have c := cert i
    refine
      ⟨fun _ => Iff.rfl,
        ⟨M i, image i, (by decide +kernel : ∀ j, (M j).det.natAbs = 2) i, ?_, ?_⟩,
        leastRoot i, roots i⟩
    · change ((M i)ᵀ * (Bᵀ * B) * M i).det = 16; rw [gram, c.2.2.2.1]
    · change (M i)ᵀ * (Bᵀ * B) * M i = _; rw [gram, c.2.2.1]; rfl


end CriticalFourLattice
