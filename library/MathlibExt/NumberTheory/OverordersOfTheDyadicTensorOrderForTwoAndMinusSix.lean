/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.Discriminant
public import Mathlib.Algebra.Group.Submonoid.Units
import Mathlib

/-! # Orders between two dyadic integer rings -/
namespace MetaMathlibExt
namespace DyadicTensorOverorders
noncomputable section
open QuadraticAlgebra
private abbrev D (R : Type*) [CommRing R] :=
  QuadraticAlgebra R 2 0

private abbrev O (R : Type*) [CommRing R] :=
  QuadraticAlgebra (D R) (-1) (-1)

private abbrev pi (R : Type*) [CommRing R] : D R :=
  ω

private def sub {R : Type*} [CommRing R] (j : ℕ) : Subalgebra (D R) (O R)
    where
  carrier := {z | pi R ^ j ∣ z.im}
  algebraMap_mem' r := by simp
  add_mem' := fun hx hy ↦ dvd_add hx hy
  mul_mem' := by
    intro x y X Y;
    change pi R ^ j ∣ x.re * y.im + x.im * y.re + (-1) * x.im * y.im;
    exact
      dvd_add (dvd_add (dvd_mul_of_dvd_right Y _) (dvd_mul_of_dvd_left X _))
        (dvd_mul_of_dvd_right Y _)

private lemma memSub {R : Type*} [CommRing R] (j : ℕ) (z : O R) :
    z ∈ sub j ↔ pi R ^ j ∣ z.im :=
  Iff.rfl

private lemma memCond {R : Type*} [CommRing R] (j : ℕ) (z : O R) :
    (∀ w : O R, z * w ∈ sub j) ↔ pi R ^ j ∣ z.re ∧ pi R ^ j ∣ z.im := by
  constructor
  · intro H; have I : pi R ^ j ∣ z.im := by simpa only [mul_one, memSub] using H 1
    have Dv : pi R ^ j ∣ z.re - z.im := by simpa [memSub, sub_eq_add_neg] using H ω
    exact ⟨by simpa using dvd_add Dv I, I⟩
  · rintro ⟨X, Y⟩ w;
    apply dvd_add (dvd_add (dvd_mul_of_dvd_left X _) (dvd_mul_of_dvd_left Y _));
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right Y _) _

private lemma sqpi {R : Type*} [CommRing R] : pi R ^ 2 = 2 := by ext <;> simp [pi, sq]

private lemma cubePi {R : Type*} [CommRing R] : pi R ^ 3 = 2 * pi R := by rw [pow_succ, sqpi]

private def theta (R : Type*) [CommRing R] : O R :=
  algebraMap (D R) (O R) (pi R) * (1 + 2 * ω)

private lemma adj {R : Type*} [CommRing R] : Algebra.adjoin (D R) {theta R} = sub 3 := by
  let B := Algebra.adjoin (D R) {theta R}; apply le_antisymm
  · apply Algebra.adjoin_le; rw [Set.singleton_subset_iff]; change pi R ^ 3 ∣ (theta R).im;
    rw [cubePi]; simp [theta, mul_comm]
  · intro z Z; obtain ⟨a, A⟩ := (memSub _ _).mp Z;
    have T : theta R ∈ B := Algebra.subset_adjoin (Set.mem_singleton _)
    have W : ((algebraMap (D R) (O R) ((pi R) ^ 3)) * ω) ∈ B := by
      convert B.sub_mem T (B.algebraMap_mem (pi R)) using 1; rw [cubePi];
      simp [theta, map_ofNat]; ring
    convert B.add_mem (B.algebraMap_mem z.re) (B.mul_mem (B.algebraMap_mem a) W) using 1;
    apply QuadraticAlgebra.ext <;>
        simp only [re_add, im_add, re_mul, im_mul, QuadraticAlgebra.algebraMap_eq, re_C, im_C,
          re_omega, im_omega, zero_mul, mul_zero, mul_one, zero_add, add_zero, A];
      ring

private lemma coeffCriterion {p : ℕ} [Fact p.Prime] (z : ℤ_[p]) :
    (p : ℤ_[p]) ∣ z ↔ PadicInt.toZMod z = 0 := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
    RingHom.mem_ker]

private lemma unitCriterion {p : ℕ} [Fact p.Prime] (z : ℤ_[p]) :
    IsUnit z ↔ PadicInt.toZMod z ≠ 0 := by
  rw [← not_iff_not, not_not, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

private lemma divPi {R : Type*} [CommRing R] (z : D R) : pi R ∣ z ↔ (2 : R) ∣ z.re := by
  constructor
  · rintro ⟨q, rfl⟩; use q.im; simp [pi]
  · rintro ⟨q, Q⟩; use ⟨z.im, q⟩; ext <;> simp [pi, Q]

private lemma unitD (z : D ℤ_[2]) : IsUnit z ↔ PadicInt.toZMod z.re ≠ 0 := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, unitCriterion, QuadraticAlgebra.norm_def];
  simp [map_ofNat, show (2 : ZMod 2) = 0 by decide]

private lemma chain {R : Type*} [CommRing R] (t : R) (U : ∀ x : R, ¬t ∣ x → IsUnit x)
    (I : Ideal R) (n : ℕ) (N : t ^ n ∈ I) : ∃ j ≤ n, ∀ x : R, x ∈ I ↔ t ^ j ∣ x := by
  induction n generalizing I with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩; intro x; rw [pow_zero] at N ⊢
    simp [Ideal.eq_top_of_isUnit_mem I N isUnit_one]
  | succ n ih =>
    by_cases H : ∀ x ∈ I, t ∣ x
    · let J : Ideal R :=
        { carrier := {x | x * t ∈ I}, zero_mem' := by simp,
          add_mem' := by
            intro a b A B; change (a + b) * t ∈ I; rw [add_mul];
            exact I.add_mem A B,
          smul_mem' := by
            intro a x X; change (a * x) * t ∈ I; rw [mul_assoc];
            exact I.mul_mem_left a X };
      have Jmem (x : R) : x ∈ J ↔ x * t ∈ I := Iff.rfl
      obtain ⟨j, B, E⟩ := ih J (by rw [Jmem, ← pow_succ]; exact N);
      refine ⟨j + 1, by omega, ?_⟩; intro x; constructor
      · intro X; obtain ⟨q, rfl⟩ := H x X; have K : q ∈ J := by rw [Jmem, mul_comm]; exact X
        rw [pow_succ']; exact mul_dvd_mul_left t ((E q).mp K)
      · rintro ⟨q, rfl⟩; rw [pow_succ, mul_right_comm];
        exact (Jmem _).mp ((E _).mpr (dvd_mul_right ..))
    · push Not at H; obtain ⟨x, X, T⟩ := H; refine ⟨0, by omega, ?_⟩; intro y;
      simp [Ideal.eq_top_of_isUnit_mem I X (U x T)]

private lemma classify (B : Subalgebra (D ℤ_[2]) (O ℤ_[2])) (H : sub 3 ≤ B) :
    ∃ j ≤ 3, B = sub j := by
  let inc : D ℤ_[2] → O ℤ_[2] := fun y ↦ ⟨0, y⟩;
  let I : Ideal (D ℤ_[2]) :=
    { carrier := {y | inc y ∈ B}, zero_mem' := by change (0 : O ℤ_[2]) ∈ B; exact B.zero_mem,
      add_mem' := by
        intro a b X Y; change inc (a + b) ∈ B; convert B.add_mem X Y using 1;
        ext <;> simp [inc],
      smul_mem' := by
        intro a x X; change inc (a * x) ∈ B;
        convert B.mul_mem (B.algebraMap_mem a) X using 1; ext <;> simp [inc] }
  have A (z : O ℤ_[2]) : z ∈ B ↔ z.im ∈ I := by
    constructor
    · intro Z; change inc z.im ∈ B; convert B.sub_mem Z (B.algebraMap_mem z.re) using 1;
      ext <;> simp [inc]
    · intro Z; change inc z.im ∈ B at Z; convert B.add_mem (B.algebraMap_mem z.re) Z using 1;
      ext <;> simp [inc]
  obtain ⟨j, J, E⟩ :=
    chain (pi ℤ_[2])
      (fun x h ↦ (unitD x).mpr (fun K ↦ h ((divPi x).mpr ((coeffCriterion x.re).mpr K)))) I 3
      (H (show inc (pi ℤ_[2] ^ 3) ∈ sub 3 from dvd_refl _));
  exact ⟨j, J, SetLike.ext (fun z ↦ (A z).trans (E z.im))⟩

private abbrev P :=
  ℤ_[2]

private abbrev F :=
  ZMod 4

private def red : P →+* F :=
  PadicInt.toZModPow 2

private def mapQ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {a b : R} {c d : S}
    (A : f a = c) (B : f b = d) : QuadraticAlgebra R a b →+* QuadraticAlgebra S c d
    where
  toFun z := ⟨f z.re, f z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [A, B]

private def rd : D P →+* D F :=
  mapQ red (by simp [map_ofNat]) (map_zero _)

private def ro : O P →+* O F :=
  mapQ rd (by simp) (by simp)

private lemma ontoD : Function.Surjective rd := by
  intro z; use ⟨z.re.val, z.im.val⟩;
  apply QuadraticAlgebra.ext <;>
    first
    | exact (map_natCast red _).trans (ZMod.natCast_zmod_val _)

private lemma ontoO : Function.Surjective ro := by
  intro z; obtain ⟨x, X⟩ := ontoD z.re;
  obtain ⟨y, Y⟩ := ontoD z.im; exact ⟨⟨x, y⟩, QuadraticAlgebra.ext X Y⟩

private lemma kerRed (x : P) : red x = 0 ↔ 4 ∣ x := by
  change x ∈ RingHom.ker (PadicInt.toZModPow 2) ↔ _;
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]; norm_num

private lemma kerD (x : D P) (H : rd x = 0) : pi P ^ 4 ∣ x := by
  obtain ⟨a, A⟩ := (kerRed x.re).mp (congrArg re H);
  obtain ⟨b, B⟩ := (kerRed x.im).mp (congrArg im H); use ⟨a, b⟩;
  rw [show pi P ^ 4 = (pi P ^ 2) ^ 2 by ring, sqpi];
  apply QuadraticAlgebra.ext <;> simp [sq, A, B] <;> norm_num

private lemma dvReduce (j : ℕ) (J : j ≤ 4) (x : D P) : pi F ^ j ∣ rd x ↔ pi P ^ j ∣ x := by
  have E : rd (pi P) = pi F := by ext <;> simp [rd, mapQ, pi]
  constructor
  · rintro ⟨u, H⟩; obtain ⟨t, rfl⟩ := ontoD u;
    have T := kerD (x - pi P ^ j * t) (by rw [map_sub, map_mul, map_pow, E, H, sub_self]);
    have V : pi P ^ j ∣ x - pi P ^ j * t := (pow_dvd_pow _ J).trans T;
    simpa using dvd_add V (dvd_mul_right (pi P ^ j) t)
  · rintro ⟨t, T⟩; use rd t; rw [T, map_mul, map_pow, E]

private lemma redReflect (x : P) (H : IsUnit (red x)) : IsUnit x := by
  rw [unitCriterion]; intro Z; obtain ⟨a, A⟩ := (coeffCriterion x).mpr Z;
  rw [A, map_mul, map_natCast] at H; have K : IsUnit (2 : F) := isUnit_of_mul_isUnit_left H;
  have N : ¬IsUnit (2 : F) := by
    change ¬IsUnit ((2 : ℕ) : ZMod 4);
    rw [ZMod.isUnit_iff_coprime]; decide
  exact N K

private lemma normD (x : D P) : (rd x).norm = red x.norm := by
  simp [QuadraticAlgebra.norm_def, rd, mapQ, map_ofNat]

private lemma normO (x : O P) : (ro x).norm = rd x.norm := by
  simp only [QuadraticAlgebra.norm_def, map_sub, map_add, map_mul, map_neg, map_one]; rfl

private lemma liftUnit (x : O P) (H : IsUnit (ro x)) : IsUnit x := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, normO, QuadraticAlgebra.isUnit_iff_norm_isUnit,
    normD] at H;
  exact
    QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
      (QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (redReflect _ H))

private lemma ontoU : Function.Surjective (Units.map ro.toMonoidHom) := by
  intro u;
  obtain ⟨x, X⟩ := ontoO (u : O F); have U := liftUnit x (X ▸ u.isUnit);
  exact ⟨U.unit, Units.ext X⟩

private def ug {R : Type*} [CommRing R] (j : ℕ) :=
  (sub (R := R) j).toSubsemiring.toSubmonoid.units

private lemma memUG {R : Type*} [CommRing R] (j : ℕ) (u : (O R)ˣ) :
    u ∈ ug j ↔ (u : O R) ∈ sub j := by
  change (((u : O R) ∈ sub j) ∧ ((↑u⁻¹ : O R) ∈ sub j)) ↔ _; apply and_iff_left_of_imp;
  intro H
  let v := (QuadraticAlgebra.isUnit_iff_norm_isUnit.mp u.isUnit).unit;
  have E : (↑u⁻¹ : O R) = (algebraMap (D R) (O R)) (↑v⁻¹ : D R) * star (u : O R) := by
    apply Units.inv_eq_of_mul_eq_one_left;
    rw [mul_assoc, mul_comm (star _) _, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, ←
      map_mul];
    change (algebraMap (D R) (O R)) (↑v⁻¹ * ↑v) = 1; simp
  rw [E]; apply (sub j).mul_mem ((sub j).algebraMap_mem _); rw [memSub, im_star, dvd_neg];
  exact H

private def ag {R : Type*} [CommRing R] (j : ℕ) :=
  (sub (R := R) j).toSubring.toAddSubgroup

private lemma indexReduce (j : ℕ) (J : j ≤ 4) :
    (ag (R := P) j).index = (ag (R := F) j).index ∧
      (ug (R := P) j).index = (ug (R := F) j).index := by
  have A : ag (R := P) j = (ag (R := F) j).comap ro.toAddMonoidHom :=
    SetLike.ext fun z ↦ (dvReduce j J z.im).symm
  have U : ug (R := P) j = (ug (R := F) j).comap (Units.map ro.toMonoidHom) := by
    ext u;
    change u ∈ ug j ↔ Units.map ro.toMonoidHom u ∈ ug j; rw [memUG, memUG];
    exact (dvReduce j J (u : O P).im).symm
  rw [A, U];
  exact
    ⟨AddSubgroup.index_comap_of_surjective _ ontoO,
      Subgroup.index_comap_of_surjective _ ontoU⟩

private local instance fqD : Fintype (D F) :=
  Fintype.ofEquiv (F × F) (equivProd (2 : F) 0).symm

private local instance fqO : Fintype (O F) :=
  Fintype.ofEquiv (D F × D F) (equivProd (-1 : D F) (-1)).symm

private def ok (z : O F) : Prop :=
  z.norm.norm.val.Coprime 4

private def goodJ (j : ℕ) (z : O F) : Prop :=
  ∃ q : D F, z.im = pi F ^ j * q

private local instance okDec (z : O F) : Decidable (ok z) :=
  inferInstanceAs (Decidable (Nat.Coprime _ _))

private local instance jDec (j : ℕ) (z : O F) : Decidable (goodJ j z) :=
  Fintype.decidableExistsFintype

private lemma okIff (z : O F) : ok z ↔ IsUnit z := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, QuadraticAlgebra.isUnit_iff_norm_isUnit];
  unfold ok; rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]

private def eU : (O F)ˣ ≃ { z : O F // ok z } :=
  ⟨fun u ↦ ⟨u, (okIff _).mpr u.isUnit⟩, fun z ↦ ((okIff _).mp z.prop).unit, fun _ ↦
    Units.ext rfl, fun _ ↦ rfl⟩

set_option maxHeartbeats 1600000 in
-- Count four residue orders and their unit subgroups over the ring of order four.
private lemma finiteC (j : Fin 4) :
    (ag (R := F) j).index = 2 ^ j.val ∧
      (ug (R := F) j).index = (if j.val = 0 then 1 else 3 * 2 ^ (j.val - 1)) := by
  let v := (ug (R := F) j); let a := (ag (R := F) j);
  let ea : a ≃ { z : O F // goodJ j z } := Equiv.refl _
  let ev : v ≃ { z : O F // ok z ∧ goodJ j z } := by
    apply
      ((eU.subtypeEquiv (p := fun u ↦ u ∈ v) (q := fun z ↦ goodJ j z.val)
            (fun u ↦ show u ∈ ug j ↔ goodJ j (u : O F) from memUG j u)).trans
        ?_);
    exact
      ⟨fun z ↦ ⟨z.val.val, z.val.prop, z.prop⟩, fun z ↦ ⟨⟨z.val, z.prop.1⟩, z.prop.2⟩, fun _ ↦
        rfl, fun _ ↦ rfl⟩
  have U := v.index_mul_card;
  rw [Nat.card_congr ev, Nat.card_congr eU, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype] at U
  have M := a.index_mul_card;
  rw [Nat.card_congr ea, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype] at M
  have Z :
    ∀ j : Fin 4,
      ((Finset.univ : Finset (O F)).filter (goodJ j)).card = 256 / 2 ^ j.val ∧
        ((Finset.univ : Finset (O F)).filter (fun z ↦ ok z ∧ goodJ j z)).card =
          192 / (if j.val = 0 then 1 else 3 * 2 ^ (j.val - 1)) :=
    by decide +kernel
  have B : Fintype.card (O F) = 256 := by decide +kernel
  have V : ((Finset.univ : Finset (O F)).filter ok).card = 192 := by decide +kernel
  rw [(Z j).1, B] at M; rw [(Z j).2, V] at U; change a.index = _ ∧ v.index = _;
  fin_cases j <;> norm_num at M U ⊢ <;> constructor <;> omega

private def vecs (R : Type*) [CommRing R] (j : ℕ) : Fin 4 → O R :=
  ![1, QuadraticAlgebra.C (pi R), ⟨0, pi R ^ j⟩, ⟨0, pi R ^ (j + 1)⟩]

private lemma coords (j : ℕ) (z : O P) :
    z ∈ sub j ↔
      ∃ a b c d : P, z = a • vecs P j 0 + b • vecs P j 1 + c • vecs P j 2 + d • vecs P j 3 := by
  constructor
  · rintro ⟨v, V⟩; refine ⟨z.re.re, z.re.im, v.re, v.im, ?_⟩; apply QuadraticAlgebra.ext
    · ext <;> simp [vecs, pi]
    · rw [V]; apply QuadraticAlgebra.ext <;> simp [vecs, pow_succ, pi] <;> ring
  · rintro ⟨a, b, c, d, rfl⟩; change pi P ^ j ∣ _; use ⟨c, d⟩;
    apply QuadraticAlgebra.ext <;> simp [vecs, pow_succ, pi] <;> ring

private lemma tQ {R : Type*} [CommRing R] {a b : R} (z : QuadraticAlgebra R a b) :
    Algebra.trace R _ z = 2 * z.re + b * z.im := by
  rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis a b)];
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Algebra.leftMulMatrix_eq_repr_mul,
    QuadraticAlgebra.basis_repr_apply];
  ring

private lemma tO (R : Type*) [CommRing R] (z : O R) :
    Algebra.trace R (O R) z = 4 * z.re.re - 2 * z.im.re := by
  rw [← Algebra.trace_trace (S := D R), tQ, tQ]; simp; ring

private def gram (j : ℕ) : Matrix (Fin 4) (Fin 4) ℤ := fun i k ↦
  let z := vecs ℤ j i * vecs ℤ j k;
  4 * z.re.re - 2 * z.im.re

private lemma disc (j : Fin 4) : Algebra.discr P (vecs P j) = 9 * 2 ^ (6 + 2 * j.val) := by
  let φ := Int.castRingHom P;
  have G : Algebra.traceMatrix P (vecs P j) = φ.mapMatrix (gram j) := by
    ext i k;
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, tO];
    fin_cases j <;> fin_cases i <;> fin_cases k <;>
        norm_num [gram, vecs, φ, pi, RingHom.mapMatrix, Matrix.map_apply, pow_succ]
  have N : ∀ i : Fin 4, (gram i).det = 9 * 2 ^ (6 + 2 * i.val) := by
    intro i;
    fin_cases i <;> rw [Matrix.det_succ_row_zero] <;>
      norm_num [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix, gram, vecs, pi,
        Fin.succAbove, pow_succ]
  rw [Algebra.discr_def, G, ← RingHom.map_det, N]; simp [φ]

private lemma thetaSq (R : Type*) [CommRing R] : (theta R) ^ 2 = -6 := by
  have W : (ω : O R) ^ 2 = -1 - ω := by apply QuadraticAlgebra.ext <;> simp [sq]
  have S : (algebraMap (D R) (O R) (pi R)) ^ 2 = 2 := by rw [← map_pow, sqpi, map_ofNat]
  rw [theta, mul_pow, S]; linear_combination 8 * W

end
end DyadicTensorOverorders
open DyadicTensorOverorders

/-- **The dyadic tensor order for the square roots of two and minus six.**

Write $D=\mathbb Z_2[\pi]$ with $\pi^2=2$. In the unramified quadratic extension
of $D$ take $\zeta^2+\zeta+1=0$, so that $\pi(1+2\zeta)$ is a square root of $-6$.
The integer ring has the presentation $D[\zeta]$. The order generated by the two
ramified quadratic integer rings is $D+\pi^3D\zeta$. Every intermediate order is
$D+\pi^jD\zeta$ for $0\leq j\leq3$; its conductor is $\pi^jD[\zeta]$, its additive
index is $2^j$, and the discriminant of the basis
$1,\pi,\pi^j\zeta,\pi^{j+1}\zeta$ is $9\cdot2^{6+2j}$.
The unit indices, in increasing order of $j$, are $1,3,6,12$.

Source: Brian Conrad, [Tame ramification and composite fields](https://math.stanford.edu/~conrad/248APage/handouts/tamecomp.pdf#page=2),
Stanford Math 248A, Example 2.2, gives the quadratic fields and their unramified
compositum over each. The order, conductor, discriminant and unit calculations are derived here. -/
public theorem overorders_of_the_dyadic_tensor_order_for_two_and_minus_six :
    let D := QuadraticAlgebra ℤ_[2] 2 0;
    let O := QuadraticAlgebra D (-1) (-1);
    let π : D := QuadraticAlgebra.omega;
    let ζ : O := QuadraticAlgebra.omega;
    let θ : O := algebraMap D O π * (1 + 2 * ζ)
    ∃ B : Fin 4 → Subalgebra D O,
      θ ^ 2 = (-6 : O) ∧
        Algebra.adjoin D { θ } = B 3 ∧
          (∀ A : Subalgebra D O, B 3 ≤ A ↔ ∃ j : Fin 4, A = B j) ∧
            ∀ j : Fin 4,
              (∀ z : O, z ∈ B j ↔ π ^ j.val ∣ z.im) ∧
                (∀ z : O, (∀ w : O, z * w ∈ B j) ↔ π ^ j.val ∣ z.re ∧ π ^ j.val ∣ z.im) ∧
                  (B j).toSubring.toAddSubgroup.index = 2 ^ j.val ∧
                    (B j).toSubsemiring.toSubmonoid.units.index =
                        (if j = 0 then 1 else 3 * 2 ^ (j.val - 1)) ∧
                      let b : Fin 4 → O :=
                        ![1, QuadraticAlgebra.C π, ⟨0, π ^ j.val⟩, ⟨0, π ^ (j.val + 1)⟩];
                      Algebra.discr ℤ_[2] b = 9 * 2 ^ (6 + 2 * j.val) ∧
                        ∀ z : O,
                          z ∈ B j ↔
                            ∃ a c d e : ℤ_[2], z = a • b 0 + c • b 1 + d • b 2 + e • b 3 := by
  intro D O π ζ θ; refine ⟨fun j ↦ sub j, ?_, adj, ?_, ?_⟩
  · exact thetaSq P
  · intro A; constructor;
    · intro H; obtain ⟨j, J, E⟩ := classify A H; exact ⟨⟨j, by omega⟩, E⟩
    rintro ⟨j, rfl⟩ z H; exact (pow_dvd_pow _ (by omega : j.val ≤ 3)).trans H
  · intro j; have G := indexReduce j (by omega : j.val ≤ 4); have F := finiteC j
    have J : j.val = 0 ↔ j = 0 := ⟨fun e ↦ Fin.ext e, fun e ↦ congrArg Fin.val e⟩
    have Q :
      (if j.val = 0 then 1 else 3 * 2 ^ (j.val - 1)) =
        (if j = 0 then 1 else 3 * 2 ^ (j.val - 1)) :=
      if_congr J rfl rfl
    exact ⟨memSub _, memCond _, G.1.trans F.1, G.2.trans (F.2.trans Q), disc j, coords _⟩

end MetaMathlibExt
