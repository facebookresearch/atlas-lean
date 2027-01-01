/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Condensed.SolidFpScalarModels
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Tactic.Ring

/-!
# Local finite-field scalars

On a strictly totally disconnected affine untilting, the finite-field function ring maps
to the torsion coefficients for each pseudouniformizer dividing the characteristic prime.
The map on characteristic functions is reduction of the corresponding plus-ring idempotent.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.SolidFrobeniusComparison

open MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry
open MathlibExt.AlgebraicGeometry.AffineAdicSpectra
open MathlibExt.RingTheory.CompleteHuberPairModels
open MathlibExt.Condensed.LocalSolidCoefficientModels
open MathlibExt.Condensed.SolidTorsionFrobeniusModels
open MathlibExt.Condensed.SolidFpScalarModels
open Filter Topology

private def Supports (A : HuberPair) (e : A.plus) (U : Set A.Space) : Prop :=
  e * e = e ∧ ∀ x : A.Space, ¬ x.1.relation.vle (e : A.ring) 0 ↔ x ∈ U

section Laurent

variable {R : Type} [CommRing R]

-- A ring of definition with a single denominator. The Laurent charts need not be
-- complete; all comparisons on them are algebraic.
private structure Chart (R : Type) [CommRing R] where
  B : Subring R
  t : Rˣ
  mem : (t : R) ∈ B
  clear : ∀ a : R, ∃ n : ℕ, (t : R) ^ n * a ∈ B

private def Chart.Point (C : Chart R) (v : ValuativeRel R) : Prop :=
  (∀ x ∈ C.B, v.vle x 1) ∧ ¬ v.vle 1 C.t ∧
    ∀ x : R, ¬ v.vle x 0 → ∃ n : ℕ, v.vle ((C.t : R) ^ n) x

-- A nonunit of the subring stays a nonunit in some valuation ring of a residue field.
private theorem existsValuation (B : Subring R) (t : Rˣ) (ht : (t : R) ∈ B)
    (h : (↑t⁻¹ : R) ∉ B) :
    ∃ (Γ : Type) (_ : LinearOrderedCommGroupWithZero Γ) (v : Valuation R Γ),
      (∀ x ∈ B, v x ≤ 1) ∧ v t < 1 := by
  let S : Submonoid R :=
    { carrier := {x | ∃ b ∈ B, x = 1 - (t : R) * b}
      one_mem' := ⟨0, B.zero_mem, by simp⟩
      mul_mem' := by
        rintro x y ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b - t * (a * b), B.sub_mem (B.add_mem ha hb)
          (B.mul_mem ht (B.mul_mem ha hb)), by ring⟩ }
  have hS : Disjoint ((⊥ : Ideal R) : Set R) (S : Set R) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨b, hb, hxb⟩
    change x = 0 at hx
    rw [hx, eq_comm, sub_eq_zero] at hxb
    apply h
    rwa [show (↑t⁻¹ : R) = b by
      calc
        _ = (↑t⁻¹ : R) * ((t : R) * b) := by rw [← hxb, mul_one]
        _ = b := t.inv_mul_cancel_left b]
  obtain ⟨I, hI, -, hIS⟩ := Ideal.exists_le_prime_disjoint _ _ hS
  let K := FractionRing (R ⧸ I)
  let f := (algebraMap _ K).comp (Ideal.Quotient.mk I)
  let D := B.map f
  let u : D := ⟨f t, ⟨_, ht, rfl⟩⟩
  have hu : Ideal.span {u} ≠ ⊤ := by
    rw [ne_eq, Ideal.span_singleton_eq_top]
    rintro hunit
    obtain ⟨⟨y, b, hb, rfl⟩, hy⟩ := isUnit_iff_exists_inv.mp hunit
    have eq : f t * f b = 1 := congrArg Subtype.val hy
    refine Set.disjoint_left.mp hIS ?_ (show 1 - (t : R) * b ∈ S from ⟨b, hb, rfl⟩)
    change 1 - (t : R) * b ∈ I
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply IsFractionRing.injective (R ⧸ I) K
    rw [map_zero]
    change f (1 - (t : R) * b) = 0
    rw [map_sub, map_one, map_mul, eq, sub_self]
  obtain ⟨V, hV, hlt⟩ := Ideal.image_subset_nonunits_valuationSubring _ hu
  refine ⟨_, _, V.valuation.comap f, fun x hx ↦ (V.valuation_le_one_iff _).mpr
    (hV (show f x ∈ D from ⟨_, hx, rfl⟩)), ?_⟩
  exact V.mem_nonunits_iff.mp (hlt ⟨u, Ideal.subset_span rfl, rfl⟩)

-- Collapse values smaller than every power of t to zero. This preserves comparisons
-- with 1 and makes the powers of t cofinal at zero.
private theorem chartPointOfBounded (C : Chart R) {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation R Γ) (hb : ∀ a ∈ C.B, v a ≤ 1) (ht : v C.t < 1)
    (x : R) (hx : 1 ≤ v x) : ∃ w, C.Point w ∧ w.vle 1 x := by
  classical
  let big := fun a : R ↦ ∃ n : ℕ, v C.t ^ n ≤ v a
  have hpos : 0 < v C.t := pos_iff_ne_zero.mpr (C.t.isUnit.map v).ne_zero
  have h1 : big 1 := ⟨0, by simp⟩
  have ht' : big C.t := ⟨1, by simp⟩
  have mul (a b : R) : big (a * b) ↔ big a ∧ big b := by
    have left (a b : R) (h : big (a * b)) : big a := by
      obtain ⟨n, hn⟩ := h
      obtain ⟨m, hm⟩ := C.clear b
      refine ⟨n + m, ?_⟩
      rw [pow_add]
      apply le_trans (mul_le_mul_left hn _)
      calc
        _ = v a * v ((C.t : R) ^ m * b) := by simp only [map_mul, map_pow]; ac_rfl
        _ ≤ v a := mul_le_of_le_one_right (by exact zero_le) (hb _ hm)
    refine ⟨fun h ↦ ⟨left a b h, left b a ((mul_comm a b) ▸ h)⟩, ?_⟩
    rintro ⟨⟨n, hn⟩, ⟨m, hm⟩⟩
    exact ⟨n + m, by rw [pow_add, map_mul]; gcongr⟩
  let w : Valuation R Γ :=
    { toFun := fun a ↦ if big a then v a else 0
      map_zero' := by simp [big, (pow_pos hpos _).not_ge]
      map_one' := by simp [h1]
      map_mul' := by
        intro a b
        simp only [mul, map_mul]
        split_ifs <;> simp_all only [and_self, mul_zero, zero_mul] <;> tauto
      map_add_le_max' := by
        intro a b
        split_ifs with h ha hb' <;> try exact zero_le
        all_goals
          rcases le_total (v a) (v b) with hab | hab
          · have hle := (v.map_add a b).trans (max_le hab le_rfl)
            have hbig : big b := h.imp fun _ hn ↦ hn.trans hle
            first | exact le_max_of_le_right hle | contradiction
          · have hle := (v.map_add a b).trans (max_le le_rfl hab)
            have hbig : big a := h.imp fun _ hn ↦ hn.trans hle
            first | exact le_max_of_le_left hle | contradiction }
  have hw (a : R) : w a = if big a then v a else 0 := rfl
  refine ⟨ValuativeRel.ofValuation w, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a ha
    change w a ≤ w 1
    rw [map_one, hw]
    split <;> [exact hb a ha; exact zero_le]
  · change ¬ w 1 ≤ w C.t
    rw [map_one, hw, ite_eq_left ht']
    exact ht.not_ge
  · intro a ha
    change ¬ w a ≤ w 0 at ha
    rw [map_zero, hw] at ha
    split at ha
    · rename_i h
      obtain ⟨n, hn⟩ := h
      refine ⟨n, ?_⟩
      change w ((C.t : R) ^ n) ≤ w a
      rw [map_pow, hw, ite_eq_left ht', hw, ite_eq_left (show big a from ⟨n, hn⟩)]
      exact hn
    · exact (ha le_rfl).elim
  · change w 1 ≤ w x
    rwa [map_one, hw, ite_eq_left (show big x from ⟨0, by simpa using hx⟩)]

-- The pointwise strict bound on x forces 1/t to belong to B[1/x]. Clearing the
-- denominator gives a recurrence for xⁿ/t, valid even when x is a zero divisor.
private theorem smallPower (C : Chart R) (x : R)
    (hx : ∀ v, C.Point v → ¬ v.vle 1 x) :
    ∀ᶠ n : ℕ in atTop, (↑C.t⁻¹ : R) * x ^ n ∈ C.B := by
  let L := Localization.Away x
  let f := algebraMap R L
  let z := IsLocalization.Away.invSelf (S := L) x
  have hz : f x * z = 1 := IsLocalization.Away.mul_invSelf x
  let : Algebra C.B L := (f.comp C.B.subtype).toAlgebra
  let D := Algebra.adjoin C.B ({z} : Set L)
  have hmem : f (↑C.t⁻¹ : R) ∈ D := by
    by_contra h
    obtain ⟨Γ, inst, v, hb, ht⟩ := existsValuation D.toSubring (Units.map f.toMonoidHom C.t)
      (D.algebraMap_mem ⟨C.t, C.mem⟩) h
    have hx' : 1 ≤ v (f x) := by
      have hle := hb z (Algebra.subset_adjoin (s := {z}) rfl)
      calc
        1 = v (f x) * v z := by rw [← map_mul, hz, map_one]
        _ ≤ _ := mul_le_of_le_one_right zero_le hle
    obtain ⟨w, hw, hwx⟩ := chartPointOfBounded C (v.comap f)
      (fun a ha ↦ hb _ (D.algebraMap_mem ⟨a, ha⟩)) ht x hx'
    exact hx w hw hwx
  obtain ⟨P, hP⟩ := Algebra.adjoin_eq_exists_aeval C.B z ⟨_, hmem⟩
  change Polynomial.aeval z P = f (↑C.t⁻¹ : R) at hP
  let d := P.natDegree
  let a (i : ℕ) : R := P.coeff i
  have hr : f ((↑C.t⁻¹ : R) * x ^ d) =
      f (∑ i ∈ Finset.range (d + 1), a i * x ^ (d - i)) := by
    rw [map_mul, ← hP, Polynomial.aeval_eq_sum_range, Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [Algebra.smul_def]
    change f (a i) * z ^ i * f (x ^ d) = _
    rw [map_mul, map_pow, map_pow, mul_assoc]
    congr 1
    calc
      _ = z ^ i * ((f x) ^ i * f x ^ (d - i)) := by rw [pow_mul_pow_sub _ hi']
      _ = _ := by rw [← mul_assoc, ← mul_pow, mul_comm z, hz, one_pow, one_mul]
  obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq x hr
  let m := k + d
  have step (n : ℕ) (hn : m ≤ n) (b : R)
      (h : ∀ i ≤ d, b * x ^ (n - i) ∈ C.B) : (↑C.t⁻¹ : R) * (b * x ^ n) ∈ C.B := by
    have eq : (↑C.t⁻¹ : R) * (b * x ^ n) =
        ∑ i ∈ Finset.range (d + 1), a i * (b * x ^ (n - i)) := by
      calc
        _ = b * x ^ (n - m) * (x ^ k * ((↑C.t⁻¹ : R) * x ^ d)) := by
          conv_lhs => rw [← Nat.sub_add_cancel hn, pow_add, show x ^ m = _ from pow_add x k d]
          ac_rfl
        _ = _ := by
          rw [hk, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          have hi' : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          rw [show n - i = (n - m) + k + (d - i) by dsimp [m] at *; omega,
            pow_add, pow_add]
          ac_rfl
    rw [eq]
    exact C.B.sum_mem fun i hi ↦ C.B.mul_mem (P.coeff i).property
      (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  obtain ⟨l, hl⟩ := C.clear x
  let r := l * m
  have bound (n : ℕ) : (C.t : R) ^ r * x ^ n ∈ C.B := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < m
      · have hle : l * n ≤ r := Nat.mul_le_mul_left _ hn.le
        rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, pow_mul, ← mul_pow]
        exact C.B.mul_mem (C.B.pow_mem C.mem _) (C.B.pow_mem hl _)
      obtain ⟨j, hj⟩ := C.clear (x ^ n)
      have descend (s : ℕ) (hs : (C.t : R) ^ s * ((C.t : R) ^ r * x ^ n) ∈ C.B) :
          (C.t : R) ^ r * x ^ n ∈ C.B := by
        induction s with
        | zero => simpa using hs
        | succ s is =>
          apply is
          have hstep := step n (le_of_not_gt hn) ((C.t : R) ^ (s + 1) * (C.t : R) ^ r) (by
            intro i hi
            rw [mul_assoc]
            by_cases hi0 : i = 0
            · simpa [hi0] using hs
            exact C.B.mul_mem (C.B.pow_mem C.mem _) (ih _ (by omega)))
          rwa [mul_assoc, pow_succ', mul_assoc, Units.inv_mul_cancel_left] at hstep
      apply descend j
      rw [mul_left_comm]
      exact C.B.mul_mem (C.B.pow_mem C.mem _) hj
  have improve (s : ℕ) : ∀ᶠ n : ℕ in atTop,
      ((↑C.t⁻¹ : R) ^ s * (C.t : R) ^ r) * x ^ n ∈ C.B := by
    induction s with
    | zero => exact Eventually.of_forall fun n ↦ by simpa using bound n
    | succ s ih =>
      obtain ⟨N, hN⟩ := eventually_atTop.1 ih
      filter_upwards [eventually_ge_atTop (N + m)] with n hn
      rw [pow_succ', mul_assoc, mul_assoc, ← mul_assoc ((↑C.t⁻¹ : R) ^ s)]
      exact step n (by omega) _ (fun i hi ↦ hN _ (by dsimp [m] at *; omega))
  simpa only [pow_succ', mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
    using improve (r + 1)

private def adjoining (B : Subring R) (a : R) : Subring R :=
  (Algebra.adjoin B ({a} : Set R)).toSubring

-- On the overlap, split a Laurent polynomial into nonnegative and negative powers.
private theorem laurentSum {L : Type} [CommRing L] (B : Subring R) (f : R →+* L)
    (x : R) (z : L) (hz : f x * z = 1) {y : L}
    (hy : y ∈ adjoining ((adjoining B x).map f) z) :
    ∃ a ∈ adjoining B x, ∃ b ∈ adjoining (B.map f) z, y = f a + b := by
  let A := adjoining B x
  let D := adjoining (B.map f) z
  let E : AddSubgroup L := (A.map f).toAddSubgroup ⊔ D.toAddSubgroup
  suffices y ∈ E by
    obtain ⟨u, hu, b, hb, eq⟩ := AddSubgroup.mem_sup.mp this
    obtain ⟨a, ha, rfl⟩ := Subring.mem_map.mp (show u ∈ A.map f from hu)
    exact ⟨a, ha, b, hb, eq.symm⟩
  obtain ⟨P, hP⟩ := Algebra.adjoin_eq_exists_aeval (A.map f) z ⟨y, hy⟩
  change Polynomial.aeval z P = y at hP
  rw [← hP, Polynomial.aeval_eq_sum_range]
  apply E.sum_mem
  intro i _
  rw [Algebra.smul_def]
  change (P.coeff i : L) * z ^ i ∈ E
  obtain ⟨a, ha, ea⟩ := Subring.mem_map.mp (P.coeff i).property
  rw [← ea]
  obtain ⟨Q, hQ⟩ := Algebra.adjoin_eq_exists_aeval B x ⟨a, ha⟩
  change Polynomial.aeval x Q = a at hQ
  rw [← hQ, Polynomial.aeval_eq_sum_range, map_sum, Finset.sum_mul]
  apply E.sum_mem
  intro j _
  rw [Algebra.smul_def]
  let c : R := Q.coeff j
  change f (c * x ^ j) * z ^ i ∈ E
  rcases le_total i j with hij | hji
  · apply le_sup_left (a := (A.map f).toAddSubgroup) (b := D.toAddSubgroup)
    change _ ∈ A.map f
    refine ⟨c * x ^ (j - i), A.mul_mem ((Algebra.adjoin B {x}).algebraMap_mem (Q.coeff j))
      (A.pow_mem (Algebra.subset_adjoin rfl) _), ?_⟩
    rw [map_mul, map_mul, map_pow, map_pow, mul_assoc]
    rw [← pow_sub_mul_pow (f x) hij, mul_assoc, ← mul_pow, hz, one_pow, mul_one]
  · apply le_sup_right (a := (A.map f).toAddSubgroup) (b := D.toAddSubgroup)
    rw [map_mul, map_pow, mul_assoc, ← pow_mul_pow_sub z hji, ← mul_assoc (f x ^ j),
      ← mul_pow, hz, one_pow, one_mul]
    exact D.mul_mem ((Algebra.adjoin (B.map f) {z}).algebraMap_mem
      ⟨f c, c, (Q.coeff j).property, rfl⟩) (D.pow_mem (Algebra.subset_adjoin rfl) _)

private def Close (v : ValuativeRel R) (U : ValuativeRel R → Prop) (x : R) : Prop :=
  (U v → ¬ v.vle 1 (x - 1)) ∧ (¬ U v → ¬ v.vle 1 x)

private def Approx (C : Chart R) (U : ValuativeRel R → Prop) : Prop :=
  ∃ x : R, ∀ v, C.Point v → Close v U x

private def Chart.left (C : Chart R) (x : R) : Chart R where
  B := adjoining C.B x
  t := C.t
  mem := (Algebra.adjoin C.B {x}).algebraMap_mem ⟨C.t, C.mem⟩
  clear a := by
    obtain ⟨n, hn⟩ := C.clear a
    exact ⟨n, (Algebra.adjoin C.B {x}).algebraMap_mem ⟨_, hn⟩⟩

private def Chart.right (C : Chart R) (x : R) : Chart (Localization.Away x) :=
  let L := Localization.Away x
  let f := algebraMap R L
  let z := IsLocalization.Away.invSelf (S := L) x
  let D := Algebra.adjoin (C.B.map f) ({z} : Set L)
  { B := D.toSubring
    t := Units.map f.toMonoidHom C.t
    mem := D.algebraMap_mem ⟨f C.t, C.t, C.mem, rfl⟩
    clear := by
      intro b
      obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj x b
      obtain ⟨n, hn⟩ := C.clear a
      refine ⟨n, ?_⟩
      have hz : f x * z = 1 := IsLocalization.Away.mul_invSelf x
      change b * f x ^ m = f a at ha
      change f C.t ^ n * b ∈ D
      rw [show f C.t ^ n * b = f ((C.t : R) ^ n * a) * z ^ m by
        rw [map_mul, map_pow, ← ha, mul_assoc, mul_assoc, ← mul_pow, hz, one_pow, mul_one]]
      exact D.mul_mem (D.algebraMap_mem ⟨_, _, hn, rfl⟩) (D.pow_mem (Algebra.subset_adjoin rfl) _) }

@[instance_reducible] private def pull (x : R) (v : ValuativeRel (Localization.Away x)) :
    ValuativeRel R :=
  comapRelation (algebraMap R (Localization.Away x)) v

-- The two approximations agree modulo elements of value < 1 on the overlap.
-- A Frobenius power makes their difference divisible by t in the Laurent subring.
open ValuativeRel in
private theorem glue (p : ℕ) [Fact p.Prime] [CharP R p] (C : Chart R)
    (U : ValuativeRel R → Prop) (x : R) (hl : Approx (C.left x) U)
    (hr : Approx (C.right x) (U ∘ pull x)) : Approx C U := by
  let L := Localization.Away x
  let f := algebraMap R L
  let z := IsLocalization.Away.invSelf (S := L) x
  have hz : f x * z = 1 := IsLocalization.Away.mul_invSelf x
  obtain ⟨a, ha⟩ := hl
  obtain ⟨b, hb⟩ := hr
  let D := (C.left x).right x
  have hsmall : ∀ v, D.Point v → ¬ v.vle 1 (f a - b) := by
    intro v hv
    have hvl : (C.left x).Point (pull x v) := by
      refine ⟨fun y hy ↦ ?_, ?_, fun y hy ↦ ?_⟩
      · change v.vle (f y) (f 1)
        rw [map_one]
        exact hv.1 _ ((Algebra.adjoin ((C.left x).B.map f) {z}).algebraMap_mem
          ⟨f y, y, hy, rfl⟩)
      · change ¬ v.vle (f 1) (f C.t)
        rw [map_one]
        exact hv.2.1
      · change ¬ v.vle (f y) (f 0) at hy
        rw [map_zero] at hy
        obtain ⟨n, hn⟩ := hv.2.2 (f y) hy
        exact ⟨n, show v.vle (f ((C.t : R) ^ n)) (f y) by rw [map_pow]; exact hn⟩
    have hvr : (C.right x).Point v := by
      refine ⟨fun y hy ↦ hv.1 y ?_, hv.2⟩
      change y ∈ Algebra.adjoin ((C.left x).B.map f) {z}
      change y ∈ Algebra.adjoin (C.B.map f) {z} at hy
      induction hy using Algebra.adjoin_induction with
      | mem y h => exact Algebra.subset_adjoin h
      | algebraMap r =>
        obtain ⟨w, hw, he⟩ := r.property
        exact (Algebra.adjoin ((C.left x).B.map f) {z}).algebraMap_mem
          ⟨r, w, (Algebra.adjoin C.B {x}).algebraMap_mem ⟨w, hw⟩, he⟩
      | add _ _ _ _ h k => exact add_mem h k
      | mul _ _ _ _ h k => exact mul_mem h k
    let : ValuativeRel L := v
    let V := valuation L
    have le (r s : L) : v.vle r s ↔ V r ≤ V s := Valuation.Compatible.vle_iff_le (v := V) r s
    rw [le, map_one, not_le]
    by_cases h : U (pull x v)
    · have h1 : ¬ v.vle (f 1) (f (a - 1)) := (ha _ hvl).1 h
      have h2 : ¬ v.vle 1 (b - 1) := (hb _ hvr).1 h
      rw [map_sub, map_one, le, map_one, not_le] at h1
      rw [le, map_one, not_le] at h2
      simpa only [sub_sub_sub_cancel_right] using V.map_sub_lt h1 h2
    · have h1 : ¬ v.vle (f 1) (f a) := (ha _ hvl).2 h
      have h2 : ¬ v.vle 1 b := (hb _ hvr).2 h
      rw [map_one, le, map_one, not_le] at h1
      rw [le, map_one, not_le] at h2
      exact V.map_sub_lt h1 h2
  have hp := Fact.out (p := p.Prime)
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hp.one_lt).eventually
    (smallPower D _ hsmall)).exists
  have hpow (c d : L) : (c - d) ^ p ^ n = c ^ p ^ n - d ^ p ^ n := by
    cases subsingleton_or_nontrivial L with
    | inl h => exact h.elim _ _
    | inr h =>
      have : CharP L p := (CharP.charP_iff_prime_eq_zero hp).2 (by
        rw [← map_natCast f, CharP.cast_eq_zero R p, map_zero])
      exact sub_pow_char_pow _ _ _
  obtain ⟨u, hu, w, hw, he⟩ := laurentSum C.B f x z hz hn
  change f (↑C.t⁻¹ : R) * (f a - b) ^ p ^ n = f u + w at he
  rw [hpow, ← map_pow] at he
  let c := a ^ p ^ n - C.t * u
  have hc : f c = b ^ p ^ n + f C.t * w := by
    have he' := congrArg (f C.t * ·) he
    rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul, mul_add] at he'
    dsimp [c]
    rw [map_sub, map_mul]
    linear_combination he'
  refine ⟨c, fun v hv ↦ ?_⟩
  let : ValuativeRel R := v
  let V := valuation R
  have le (r s : R) : v.vle r s ↔ V r ≤ V s := Valuation.Compatible.vle_iff_le (v := V) r s
  have ht := hv.2.1
  rw [le, map_one, not_le] at ht
  rcases le_total (V x) 1 with h | h
  · have hB : adjoining C.B x ≤ V.integer := by
      intro y hy
      change y ∈ Algebra.adjoin C.B {x} at hy
      induction hy using Algebra.adjoin_induction with
      | mem y hy => obtain rfl : y = x := hy; exact h
      | algebraMap r =>
        change V r ≤ 1
        simpa only [le, map_one] using hv.1 r r.property
      | add _ _ _ _ hi hj => exact V.integer.add_mem hi hj
      | mul _ _ _ _ hi hj => exact V.integer.mul_mem hi hj
    have hvl : (C.left x).Point v :=
      ⟨fun y hy ↦ (le y 1).2 (by rw [map_one]; exact hB hy), hv.2⟩
    have htu : V ((C.t : R) * u) < 1 := by
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le (show V u ≤ 1 from hB hu)).trans_lt ht
    have ha' := ha v hvl
    simp only [Close, le, map_one, not_le] at ha' ⊢
    refine ⟨fun hU ↦ ?_, fun hU ↦ V.map_sub_lt ?_ htu⟩
    · rw [show c - 1 = (a - 1) ^ p ^ n - C.t * u by
        dsimp [c]; rw [sub_pow_char_pow, one_pow]; ring]
      apply V.map_sub_lt _ htu
      rw [map_pow]
      exact pow_lt_one₀ zero_le (ha'.1 hU) (pow_ne_zero _ hp.ne_zero)
    · rw [map_pow]
      exact pow_lt_one₀ zero_le (ha'.2 hU) (pow_ne_zero _ hp.ne_zero)
  · have hx : V x ≠ 0 := (zero_lt_one.trans_le h).ne'
    have hS : Submonoid.powers x ≤ V.supp.primeCompl := by
      rintro y ⟨i, rfl⟩
      change V (x ^ i) ≠ 0
      rw [map_pow]
      exact pow_ne_zero _ hx
    let W := V.extendToLocalization hS L
    have wf (r : R) : W (f r) = V r := V.extendToLocalization_apply_map_apply hS L r
    have hwz : W z ≤ 1 := by
      calc
        _ ≤ W (f x) * W z := le_mul_of_one_le_left zero_le (by rwa [wf])
        _ = 1 := by rw [← map_mul, hz, map_one]
    have hB : adjoining (C.B.map f) z ≤ W.integer := by
      intro y hy
      change y ∈ Algebra.adjoin (C.B.map f) {z} at hy
      induction hy using Algebra.adjoin_induction with
      | mem y hy => obtain rfl : y = z := hy; exact hwz
      | algebraMap r =>
        obtain ⟨d, hd, heq⟩ := r.property
        change W r ≤ 1
        rw [← heq, wf]
        simpa only [le, map_one] using hv.1 d hd
      | add _ _ _ _ hi hj => exact W.integer.add_mem hi hj
      | mul _ _ _ _ hi hj => exact W.integer.mul_mem hi hj
    let q := ofValuation W
    have hq : pull x q = v := by
      apply ValuativeRel.ext
      funext r s
      exact propext (show W (f r) ≤ W (f s) ↔ v.vle r s by rw [wf, wf, le])
    have hpq : (C.right x).Point q := by
      refine ⟨fun y hy ↦ ?_, ?_, fun y hy ↦ ?_⟩
      · change W y ≤ W 1
        rw [map_one]; exact hB hy
      · change ¬ W 1 ≤ W (f C.t)
        rw [map_one, wf]; exact ht.not_ge
      · change ¬ W y ≤ W 0 at hy
        rw [map_zero, not_le] at hy
        obtain ⟨m, d, hd⟩ := IsLocalization.Away.surj x y
        have hdy : W y * V x ^ m = V d := by
          rw [← wf d, ← wf x, ← map_pow, ← map_mul, hd]
        have hd0 : ¬ v.vle d 0 := by
          rw [le, map_zero, not_le, ← hdy]
          exact mul_pos hy (pow_pos (pos_iff_ne_zero.mpr hx) _)
        obtain ⟨i, hi⟩ := hv.2.2 d hd0
        obtain ⟨j, hj⟩ := C.clear (x ^ m)
        have hj' := hv.1 _ hj
        rw [le, map_mul, map_pow, map_pow, map_one] at hj'
        rw [le, map_pow, ← hdy] at hi
        refine ⟨i + j, ?_⟩
        change W (f C.t ^ (i + j)) ≤ W y
        rw [map_pow, wf, pow_add]
        calc
          _ ≤ (W y * V x ^ m) * V C.t ^ j := by gcongr
          _ ≤ W y := by rw [mul_assoc, mul_comm (V x ^ m)]; exact mul_le_of_le_one_right zero_le hj'
    have hb' := hb q hpq
    change (U (pull x q) → ¬ W 1 ≤ W (b - 1)) ∧ (¬ U (pull x q) → ¬ W 1 ≤ W b) at hb'
    rw [hq, map_one, not_le, not_le] at hb'
    have htw : W (f C.t * w) < 1 := by
      rw [map_mul, wf]
      exact (mul_le_of_le_one_right zero_le (show W w ≤ 1 from hB hw)).trans_lt ht
    simp only [Close, le, map_one, not_le]
    rw [← wf (c - 1), ← wf c, map_sub, map_one, hc]
    refine ⟨fun hU ↦ ?_, fun hU ↦ W.map_add_lt ?_ htw⟩
    · rw [show b ^ p ^ n + f C.t * w - 1 = (b - 1) ^ p ^ n + f C.t * w by
        rw [hpow, one_pow]; ring]
      apply W.map_add_lt _ htw
      rw [map_pow]
      exact pow_lt_one₀ zero_le (hb'.1 hU) (pow_ne_zero _ hp.ne_zero)
    · rw [map_pow]
      exact pow_lt_one₀ zero_le (hb'.2 hU) (pow_ne_zero _ hp.ne_zero)

-- A triple (a,b,n) separates opposite labels when |a| > max(|b|,|t|ⁿ) at the
-- first point and |a| < |b| at the second. Cut at |a| = |t|ⁿ before dividing by a.
private def Separates (C : Chart R) (s : Finset (R × R × ℕ)) (U : ValuativeRel R → Prop) : Prop :=
  ∀ v, C.Point v → U v → ∀ w, C.Point w → ¬ U w →
    ∃ q ∈ s, ¬ v.vle q.1 q.2.1 ∧ ¬ w.vle q.2.1 q.1 ∧
      ¬ v.vle q.1 ((C.t : R) ^ q.2.2)

private theorem approximate (p : ℕ) [Fact p.Prime] [CharP R p]
    (C : Chart R) (s : Finset (R × R × ℕ)) (U : ValuativeRel R → Prop)
    (hs : Separates C s U) : Approx C U := by
  classical
  have left {S : Type} [CommRing S] (D : Chart S) (x : S) (v : ValuativeRel S)
      (hv : (D.left x).Point v) : D.Point v ∧ v.vle x 1 :=
    ⟨⟨fun y hy ↦ hv.1 y ((Algebra.adjoin D.B {x}).algebraMap_mem ⟨y, hy⟩), hv.2⟩,
      hv.1 x (Algebra.subset_adjoin rfl)⟩
  have right {S : Type} [CommRing S] (D : Chart S) (x : S)
      (v : ValuativeRel (Localization.Away x)) (hv : (D.right x).Point v) :
      D.Point (pull x v) ∧ (pull x v).vle 1 x := by
    let f := algebraMap S (Localization.Away x)
    let z := IsLocalization.Away.invSelf (S := Localization.Away x) x
    refine ⟨⟨fun y hy ↦ ?_, ?_, fun y hy ↦ ?_⟩, ?_⟩
    · change v.vle (f y) (f 1)
      rw [map_one]
      exact hv.1 _ ((Algebra.adjoin (D.B.map f) {z}).algebraMap_mem ⟨f y, y, hy, rfl⟩)
    · change ¬ v.vle (f 1) (f D.t)
      rw [map_one]
      exact hv.2.1
    · change ¬ v.vle (f y) (f 0) at hy
      rw [map_zero] at hy
      obtain ⟨n, hn⟩ := hv.2.2 (f y) hy
      exact ⟨n, show v.vle (f ((D.t : S) ^ n)) (f y) by rw [map_pow]; exact hn⟩
    · have hz := hv.1 z (Algebra.subset_adjoin rfl)
      have h := v.mul_vle_mul_left hz (f x)
      change v.vle (f 1) (f x)
      rw [map_one]
      rwa [mul_comm z, show f x * z = 1 from IsLocalization.Away.mul_invSelf x, one_mul] at h
  have go (l : Finset (R × R × ℕ)) : ∀ {S : Type} [CommRing S] (D : Chart S) (g : R →+* S),
      (∀ v, D.Point v → U (comapRelation g v) → ∀ w, D.Point w → ¬ U (comapRelation g w) →
        ∃ q ∈ l, ¬ v.vle (g q.1) (g q.2.1) ∧ ¬ w.vle (g q.2.1) (g q.1) ∧
          ¬ v.vle (g q.1) (g ((C.t : R) ^ q.2.2))) → Approx D (U ∘ comapRelation g) := by
    induction l using Finset.induction_on with
    | empty =>
      intro S _ D g h
      by_cases hU : ∃ v, D.Point v ∧ U (comapRelation g v)
      · obtain ⟨v, hv, hU⟩ := hU
        refine ⟨1, fun w hw ↦ ⟨fun _ ↦ by rw [sub_self]; exact w.not_vle_one_zero, fun hn ↦ ?_⟩⟩
        obtain ⟨q, hq, -⟩ := h v hv hU w hw hn
        exact (Finset.notMem_empty q hq).elim
      · exact ⟨0, fun v hv ↦ ⟨fun h ↦ (hU ⟨v, hv, h⟩).elim, fun _ ↦ v.not_vle_one_zero⟩⟩
    | @insert q l _ ih =>
      intro S _ D g h
      rcases subsingleton_or_nontrivial S with hS | hS
      · exact ⟨0, fun v _ ↦ (v.not_vle_one_zero
          (by rw [hS.elim (1 : S) 0])).elim⟩
      have hchar {T : Type} [CommRing T] [Nontrivial T] (i : R →+* T) : CharP T p :=
        (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
          rw [← map_natCast i, CharP.cast_eq_zero R p, map_zero])
      have : CharP S p := hchar g
      let e := Units.map g.toMonoidHom (C.t ^ q.2.2)
      let x := (↑e⁻¹ : S) * g q.1
      have xe : x * (e : S) = g q.1 := by rw [mul_comm]; exact e.mul_inv_cancel_left _
      apply glue p D _ x
      · apply ih
        intro v hv hvU w hw hwU
        obtain ⟨r, hr, h1, h2, h3⟩ := h v (left _ _ _ hv).1 hvU w (left _ _ _ hw).1 hwU
        rcases Finset.mem_insert.mp hr with rfl | hr
        · have he := v.mul_vle_mul_left (left _ _ _ hv).2 (e : S)
          rw [xe, one_mul] at he
          exact (h3 he).elim
        exact ⟨r, hr, h1, h2, h3⟩
      · let L := Localization.Away x
        let f := algebraMap S L
        let z := IsLocalization.Away.invSelf (S := L) x
        let y := f ((↑e⁻¹ : S) * g q.2.1) * z
        have hy : y * f (g q.1) = f (g q.2.1) := by
          have hz : f x * z = 1 := IsLocalization.Away.mul_invSelf x
          calc
            _ = f ((↑e⁻¹ : S) * g q.2.1) * (f x * z) * f e := by
              dsimp only [y]; rw [← xe, map_mul f x]; ac_rfl
            _ = _ := by rw [hz, mul_one, ← map_mul, mul_comm, Units.mul_inv_cancel_left]
        rcases subsingleton_or_nontrivial L with hL | hL
        · exact ⟨0, fun v _ ↦ (v.not_vle_one_zero
            (by rw [hL.elim (1 : L) 0]; exact (v.vle_total 0 0).elim id id)).elim⟩
        have : CharP L p := hchar (f.comp g)
        apply glue p (D.right x) _ y
        · apply ih ((D.right x).left y) (f.comp g)
          intro v hv hvU w hw hwU
          obtain ⟨r, hr, h1, h2, h3⟩ := h (pull x v) (right _ _ _ (left _ _ _ hv).1).1 hvU
            (pull x w) (right _ _ _ (left _ _ _ hw).1).1 hwU
          rcases Finset.mem_insert.mp hr with rfl | hr
          · have he := w.mul_vle_mul_left (left _ _ _ hw).2 (f (g r.1))
            rw [hy, one_mul] at he
            exact (h2 he).elim
          exact ⟨r, hr, h1, h2, h3⟩
        · apply ih _ ((algebraMap L (Localization.Away y)).comp (f.comp g))
          intro v hv hvU w hw hwU
          obtain ⟨r, hr, h1, h2, h3⟩ := h (pull x (pull y v)) (right _ _ _ (right _ _ _ hv).1).1 hvU
            (pull x (pull y w)) (right _ _ _ (right _ _ _ hw).1).1 hwU
          rcases Finset.mem_insert.mp hr with rfl | hr
          · have he := (pull y v).mul_vle_mul_left (right _ _ _ hv).2 (f (g r.1))
            rw [hy, one_mul] at he
            exact (h1 he).elim
          exact ⟨r, hr, h1, h2, h3⟩
  exact go s C (RingHom.id R) hs

end Laurent

private def huberChart (A : HuberPair) (t : A.ringˣ) (ht : (t : A.ring) ∈ A.plus)
    (hn : IsTopologicallyNilpotent (t : A.ring)) : Chart A.ring where
  B := A.plus
  t := t
  mem := ht
  clear a := by
    have h : Tendsto (fun n : ℕ ↦ (t : A.ring) ^ n * a) atTop (𝓝 0) := by
      simpa using (show Tendsto (fun n : ℕ ↦ (t : A.ring) ^ n) atTop (𝓝 0) from hn).mul_const a
    exact (h.eventually (A.plus_open.mem_nhds A.plus.zero_mem)).exists

open ValuativeRel in
private theorem point_iff (A : HuberPair) (t : A.ringˣ) (ht : (t : A.ring) ∈ A.plus)
    (hn : IsTopologicallyNilpotent (t : A.ring)) (v : ValuativeRel A.ring) :
    (huberChart A t ht hn).Point v ↔ (⟨v⟩ : Spectrum A.ring) ∈ Spa A.plus := by
  let : ValuativeRel A.ring := v
  let V := valuation A.ring
  have le (r s : A.ring) : v.vle r s ↔ V r ≤ V s := Valuation.Compatible.vle_iff_le (v := V) r s
  have hpos : 0 < V t := pos_iff_ne_zero.mpr (t.isUnit.map V).ne_zero
  change ((∀ a ∈ A.plus, v.vle a 1) ∧ ¬ v.vle 1 t ∧
    ∀ b, ¬ v.vle b 0 → ∃ n : ℕ, v.vle ((t : A.ring) ^ n) b) ↔
    (∀ b, IsOpen {a | ¬ v.vle b a}) ∧ ∀ a ∈ A.plus, v.vle a 1
  constructor
  · rintro ⟨hb, ht', hc⟩
    refine ⟨fun b ↦ isOpen_iff_mem_nhds.mpr fun a ha ↦ ?_, hb⟩
    change ¬ v.vle b a at ha
    obtain ⟨n, hn'⟩ := hc b (fun h ↦ ha (v.vle_trans h (zero_vle a)))
    rw [le, map_pow] at hn'
    rw [le, map_one, not_le] at ht'
    rw [le, not_le] at ha
    let u := t ^ (n + 1)
    have hu : V u < V b := by
      change V ((t : A.ring) ^ (n + 1)) < _
      rw [map_pow, pow_succ]
      exact lt_of_lt_of_le (by simpa using mul_lt_mul_of_pos_left ht' (pow_pos hpos n)) hn'
    have hcont : Continuous (fun y ↦ (↑u⁻¹ : A.ring) * (y - a)) :=
      continuous_const.mul (continuous_id.sub continuous_const)
    have hmem := (A.plus_open.preimage hcont).mem_nhds (x := a) (by simp)
    apply Filter.mem_of_superset hmem
    intro y hy
    have hy' := hb ((↑u⁻¹ : A.ring) * (y - a)) hy
    rw [le, map_one] at hy'
    have hdiff : V (y - a) < V b := by
      calc
        _ = V u * V ((↑u⁻¹ : A.ring) * (y - a)) := by rw [← map_mul, Units.mul_inv_cancel_left]
        _ ≤ V u := mul_le_of_le_one_right zero_le hy'
        _ < V b := hu
    change ¬ v.vle b y
    rw [le, not_le]
    simpa using V.map_add_lt hdiff ha
  · rintro ⟨hc, hb⟩
    have hsmall (b : A.ring) (h : ¬ v.vle b 0) : ∃ n : ℕ, ¬ v.vle b ((t : A.ring) ^ n) :=
      (hn.eventually ((hc b).mem_nhds (x := 0) h)).exists
    refine ⟨hb, ?_, fun b h ↦ ?_⟩
    · obtain ⟨n, hn'⟩ := hsmall 1 v.not_vle_one_zero
      rw [le, map_one, map_pow] at hn'
      rw [le, map_one]
      exact fun h ↦ hn' (one_le_pow₀ h)
    · obtain ⟨n, hn'⟩ := hsmall b h
      exact ⟨n, (v.vle_total _ _).resolve_left hn'⟩

-- The two compact sides give finite lists of weak comparisons. Cross-products
-- of comparisons from opposite sides give strict comparisons in both directions.
open TopologicalSpace ValuativeRel in
private theorem finiteSeparation (A : HuberPair) (t : A.ringˣ) (ht : (t : A.ring) ∈ A.plus)
    (hn : IsTopologicallyNilpotent (t : A.ring)) (hc : IsCompact (Set.univ : Set A.Space))
    (U : Set A.Space) (hU : IsClopen U) :
    ∃ s, Separates (huberChart A t ht hn) s (fun v ↦ ∃ h, (⟨⟨v⟩, h⟩ : A.Space) ∈ U) := by
  classical
  let Test := A.ring × A.ring × ℕ
  let detects (x y : A.Space) (q : Test) :=
    x.val.relation.vle q.1 q.2.1 ∧ ¬ y.val.relation.vle q.1 q.2.1 ∧
    x.val.relation.vle ((t : A.ring) ^ q.2.2) q.2.1 ∧
    y.val.relation.vle ((t : A.ring) ^ q.2.2) q.1
  have localTest (W : Set (Spectrum A.ring)) (ho : IsOpen W) :
      ∀ x : A.Space, x.val ∈ W → ∃ s : Finset Test,
        ∀ᶠ u in 𝓝 x, ∀ y : A.Space, y.val ∉ W → ∃ q ∈ s, detects u y q := by
    change GenerateOpen {W | ∃ a b : A.ring, W = basicOpen a b} W at ho
    induction ho with
    | basic W h =>
      obtain ⟨a, b, rfl⟩ := h
      intro x hx
      obtain ⟨n, hn'⟩ := ((point_iff A t ht hn _).mpr x.property).2.2 b hx.2
      let r := (t : A.ring) ^ n
      refine ⟨{(a,b,n), (r,b,n)}, ?_⟩
      have hbasic (a : A.ring) (h : x.val ∈ basicOpen a b) :
          ∀ᶠ u in 𝓝 x, u.val ∈ basicOpen a b :=
        (continuous_subtype_val.continuousAt (x := x)).eventually
          ((show IsOpen (basicOpen a b) from isOpen_generateFrom_of_mem ⟨a, b, rfl⟩).mem_nhds h)
      filter_upwards [hbasic a hx, hbasic r ⟨hn', hx.2⟩] with u hu hr
      intro y hy
      let : ValuativeRel A.ring := y.val.relation
      by_cases h : y.val.relation.vle r b
      · have h0 : ¬ y.val.relation.vle b 0 := by
          intro hb
          exact ((show IsUnit r from t.isUnit.pow n).map (valuation A.ring)).ne_zero
            (valuation_eq_zero_iff.mpr (y.val.relation.vle_trans h hb))
        have hba := (vle_total a b).resolve_left (fun hab ↦ hy ⟨hab, h0⟩)
        exact ⟨(a,b,n), by simp, hu.1, fun hab ↦ hy ⟨hab, h0⟩, hr.1, vle_trans h hba⟩
      · exact ⟨(r,b,n), by simp, hr.1, h, hr.1, vle_refl _⟩
    | univ => exact fun _ _ ↦ ⟨∅, Eventually.of_forall fun _ y hy ↦ (hy trivial).elim⟩
    | inter B D _ _ ih ij =>
      intro x hx
      obtain ⟨s, hs⟩ := ih x hx.1
      obtain ⟨l, hl⟩ := ij x hx.2
      refine ⟨s ∪ l, ?_⟩
      filter_upwards [hs, hl] with u hu hv
      intro y hy
      by_cases h : y.val ∈ B
      · obtain ⟨q, hq, hd⟩ := hv y (fun hd ↦ hy ⟨h, hd⟩)
        exact ⟨q, Finset.mem_union_right _ hq, hd⟩
      · obtain ⟨q, hq, hd⟩ := hu y h
        exact ⟨q, Finset.mem_union_left _ hq, hd⟩
    | sUnion S _ ih =>
      rintro x ⟨W, hW, hx⟩
      obtain ⟨s, hs⟩ := ih W hW x hx
      exact ⟨s, hs.mono fun _ hu y hy ↦ hu y (fun h ↦ hy ⟨W, hW, h⟩)⟩
  have side (H : Set A.Space) (hH : IsClopen H) : ∃ s : Finset Test,
      ∀ x ∈ H, ∀ y ∉ H, ∃ q ∈ s, detects x y q := by
    obtain ⟨W, ho, rfl⟩ := isOpen_induced_iff.mp hH.isOpen
    let V (s : Finset Test) := {x : A.Space | ∀ y : A.Space, y.val ∉ W → ∃ q ∈ s, detects x y q}
    obtain ⟨l, hl⟩ := (hc.of_isClosed_subset hH.isClosed (Set.subset_univ _)).elim_finite_subcover
      (fun s ↦ interior (V s)) (fun _ ↦ isOpen_interior) (by
        intro x hx
        obtain ⟨s, hs⟩ := localTest W ho x hx
        exact Set.mem_iUnion.mpr ⟨s, mem_interior_iff_mem_nhds.mpr hs⟩)
    refine ⟨l.biUnion id, fun x hx y hy ↦ ?_⟩
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp (hl hx)
    obtain ⟨hm, hv⟩ := Set.mem_iUnion.mp hs
    obtain ⟨q, hq, hd⟩ := (show x ∈ V s from interior_subset hv) y hy
    exact ⟨q, Finset.mem_biUnion.mpr ⟨s, hm, hq⟩, hd⟩
  obtain ⟨s, hs⟩ := side U hU
  obtain ⟨l, hl⟩ := side Uᶜ hU.compl
  let test (q r : Test) : Test := (q.2.1 * r.1, q.1 * r.2.1, q.2.2 + r.2.2 + 1)
  refine ⟨(s ×ˢ l).image (fun z ↦ test z.1 z.2), ?_⟩
  rintro v hv ⟨hv', hx⟩ w hw hy
  let x : A.Space := ⟨⟨v⟩, hv'⟩
  let y : A.Space := ⟨⟨w⟩, (point_iff A t ht hn w).mp hw⟩
  have hy' : y ∉ U := fun h ↦ hy ⟨y.property, h⟩
  obtain ⟨q, hq, h1, h2, h3, h4⟩ := hs x hx y hy'
  obtain ⟨r, hr, k1, k2, k3, k4⟩ := hl y hy' x (not_not.mpr hx)
  refine ⟨test q r, Finset.mem_image.mpr ⟨(q, r), Finset.mem_product.mpr ⟨hq, hr⟩, rfl⟩, ?_, ?_, ?_⟩
  · let : ValuativeRel A.ring := v
    have hb : 0 <ᵥ q.2.1 := fun h ↦ (t.isUnit.pow q.2.2 |>.map (valuation A.ring)).ne_zero
      (valuation_eq_zero_iff.mpr (v.vle_trans h3 h))
    exact (mul_vlt_mul_right hb (show r.2.1 <ᵥ r.1 from k2)).not_vle ∘
      fun h ↦ v.vle_trans h (mul_vle_mul h1 (vle_refl _))
  · let : ValuativeRel A.ring := w
    have hd : 0 <ᵥ r.2.1 := fun h ↦ (t.isUnit.pow r.2.2 |>.map (valuation A.ring)).ne_zero
      (valuation_eq_zero_iff.mpr (w.vle_trans k3 h))
    intro h
    have h' := w.vle_trans h (mul_vle_mul (vle_refl q.2.1) k1)
    change q.1 * r.2.1 ≤ᵥ q.2.1 * r.2.1 at h'
    rw [mul_comm q.1, mul_comm q.2.1] at h'
    exact (mul_vlt_mul_right hd (show q.2.1 <ᵥ q.1 from h2)).not_vle h'
  · let : ValuativeRel A.ring := v
    change ¬ v.vle (q.2.1 * r.1) ((t : A.ring) ^ (q.2.2 + r.2.2 + 1))
    rw [pow_succ]
    intro h
    have h0 : 0 <ᵥ (t : A.ring) ^ (q.2.2 + r.2.2) := fun h ↦
      (t.isUnit.pow _ |>.map (valuation A.ring)).ne_zero (valuation_eq_zero_iff.mpr h)
    have h' := mul_vlt_mul_right h0 (show (t : A.ring) <ᵥ 1 from hv.2.1)
    rw [mul_one] at h'
    apply h'.not_vle
    refine v.vle_trans ?_ h
    rw [pow_add]
    exact mul_vle_mul h3 k4

private theorem smallUnit (A : HuberPair) (W : Set A.ring) (hW : W ∈ 𝓝 0) :
    ∃ t : A.ringˣ, (t : A.ring) ∈ A.plus ∧ IsTopologicallyNilpotent (t : A.ring) ∧
      ∀ y ∈ A.plus, (t : A.ring) * y ∈ W := by
  obtain ⟨V, hV, h⟩ := A.uniform W hW
  have hp : Tendsto (fun n : ℕ ↦ (A.parameter : A.ring) ^ n) atTop (𝓝 0) :=
    A.parameter_nilpotent
  obtain ⟨n, hn, hu, hv⟩ := ((eventually_ge_atTop 1).and ((hp.eventually
    (A.plus_open.mem_nhds A.plus.zero_mem)).and (hp.eventually hV))).exists
  refine ⟨A.parameter ^ n, hu, ?_, fun y hy ↦ h _ hv y (A.plus_bound hy)⟩
  have hmul : Tendsto (fun m : ℕ ↦ n * m) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ Nat.le_mul_of_pos_left m hn) tendsto_id
  simpa only [IsTopologicallyNilpotent, Function.comp_def, pow_mul, Units.val_pow_eq_pow_val]
    using hp.comp hmul

private theorem smallLimit (A : HuberPair) (a : A.ring)
    (ha : ∀ x : A.Space, ¬ x.val.relation.vle 1 a) : IsTopologicallyNilpotent a := by
  intro W hW
  obtain ⟨t, ht, hn, hw⟩ := smallUnit A W hW
  have hs := smallPower (huberChart A t ht hn) a
    (fun v hv ↦ ha ⟨⟨v⟩, (point_iff A t ht hn v).mp hv⟩)
  refine hs.mono fun n h ↦ ?_
  change a ^ n ∈ W
  simpa only [Units.mul_inv_cancel_left] using hw ((↑t⁻¹ : A.ring) * a ^ n) h

variable (p : ℕ) [Fact p.Prime]

private theorem tiltSupport (A : CharPPerfectoidPair p)
    (hc : IsCompact (Set.univ : Set A.toHuberPair.Space))
    (U : Set A.toHuberPair.Space) (hU : IsClopen U) :
    ∃ e, Supports A.toHuberPair e U := by
  obtain ⟨t, ht, hn, -⟩ := smallUnit A.toHuberPair Set.univ univ_mem
  obtain ⟨s, hs⟩ := finiteSeparation A.toHuberPair t ht hn hc U hU
  obtain ⟨a, ha⟩ := approximate p _ s _ hs
  have close (x : A.toHuberPair.Space) :
      (x ∈ U → ¬ x.val.relation.vle 1 (a - 1)) ∧ (x ∉ U → ¬ x.val.relation.vle 1 a) := by
    have hx := ha x.val.relation ((point_iff _ _ _ _ _).mpr x.property)
    exact ⟨fun h ↦ hx.1 ⟨x.property, h⟩, fun h ↦ hx.2 fun ⟨_, hy⟩ ↦ h hy⟩
  have diff (m : ℕ) (hm : m ≠ 0) : IsTopologicallyNilpotent (a ^ m - a) := by
    apply smallLimit A.toHuberPair
    intro x
    let : ValuativeRel A.ring := x.val.relation
    let v := ValuativeRel.valuation A.ring
    have le (r s : A.ring) : x.val.relation.vle r s ↔ v r ≤ v s :=
      Valuation.Compatible.vle_iff_le (v := v) r s
    rw [le, map_one, not_le]
    by_cases h : x ∈ U
    · have hv := (close x).1 h
      rw [le, map_one, not_le] at hv
      have h1 : v a = 1 := by simpa using v.map_one_add_of_lt hv
      have hpow (k : ℕ) : v (a ^ k - 1) < 1 := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show a ^ (k + 1) - 1 = (a ^ k - 1) * a + (a - 1) by rw [pow_succ]; ring]
          exact v.map_add_lt (by rw [map_mul, h1, mul_one]; exact ih) hv
      simpa only [sub_sub_sub_cancel_right] using v.map_sub_lt (hpow m) hv
    · have hv := (close x).2 h
      rw [le, map_one, not_le] at hv
      exact v.map_sub_lt (by rw [map_pow]; exact pow_lt_one₀ zero_le hv hm) hv
  have : NonarchimedeanAddGroup A.ring := by
    constructor
    intro W hW
    obtain ⟨u, _, _, hu⟩ := smallUnit A.toHuberPair W hW
    let f : A.ring →+ A.ring := AddMonoidHom.mulLeft (↑u⁻¹ : A.ring)
    have hf : Continuous f := continuous_const.mul continuous_id
    refine ⟨⟨A.plus.toAddSubgroup.comap f, A.plus_open.preimage hf⟩, fun y hy ↦ ?_⟩
    simpa only [Units.mul_inv_cancel_left] using hu ((↑u⁻¹ : A.ring) * y) hy
  have hp : p.Prime := Fact.out
  let b := fun n : ℕ ↦ a ^ p ^ n
  have hpow : Tendsto (fun n : ℕ ↦ p ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hp.one_lt
  have hdiff (m : ℕ) (hm : m ≠ 0) : Tendsto (fun n ↦ b n ^ m - b n) atTop (𝓝 0) := by
    have h := (show Tendsto (fun k : ℕ ↦ (a ^ m - a) ^ k) atTop (𝓝 0) from diff m hm).comp hpow
    refine h.congr fun n ↦ ?_
    change (a ^ m - a) ^ p ^ n = (a ^ p ^ n) ^ m - _
    rw [sub_pow_char_pow, ← pow_mul, ← pow_mul, mul_comm m]
  have hnext : Tendsto (fun n ↦ b (n + 1) - b n) atTop (𝓝 0) := by
    simpa only [b, pow_succ p, pow_mul] using hdiff p hp.ne_zero
  obtain ⟨e, he⟩ := cauchySeq_tendsto_of_complete
    (NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero hnext)
  have he2 : e ^ 2 = e := sub_eq_zero.mp (tendsto_nhds_unique
    ((he.pow 2).sub he) (hdiff 2 (by decide)))
  have hem : e ∈ A.plus := by
    apply Subring.isIntegrallyClosedIn_iff.mp A.plus_integral
    refine ⟨Polynomial.X ^ 2 - Polynomial.X, Polynomial.monic_X_pow_sub ?_, ?_⟩
    · exact lt_of_le_of_lt Polynomial.degree_X_le (by norm_num)
    · simp [he2]
  refine ⟨⟨e, hem⟩, Subtype.ext (show e * e = e by rwa [← pow_two]), fun x ↦ ?_⟩
  let : ValuativeRel A.ring := x.val.relation
  let v := ValuativeRel.valuation A.ring
  have le (r s : A.ring) : x.val.relation.vle r s ↔ v r ≤ v s :=
    Valuation.Compatible.vle_iff_le (v := v) r s
  obtain ⟨n, hn'⟩ := ((tendsto_const_nhds (x := e) |>.sub he).eventually
    ((x.property.1 1).mem_nhds (x := e - e) (by
      rw [sub_self]; exact x.val.relation.not_vle_one_zero))).exists
  change ¬ x.val.relation.vle 1 (e - b n) at hn'
  rw [le, map_one, not_le] at hn'
  change ¬ x.val.relation.vle e 0 ↔ _
  rw [le, map_zero, not_le]
  by_cases h : x ∈ U
  · have hv := (close x).1 h
    rw [le, map_one, not_le] at hv
    have hb : v (b n - 1) < 1 := by
      dsimp [b]
      rw [← one_pow (p ^ n) (M := A.ring), ← sub_pow_char_pow, map_pow]
      exact pow_lt_one₀ zero_le hv (pow_ne_zero _ hp.ne_zero)
    have h1 : v (e - 1) < 1 := by simpa using v.map_add_lt hn' hb
    have h2 : v e = 1 := by simpa using v.map_one_add_of_lt h1
    exact iff_of_true (by rw [h2]; exact zero_lt_one) h
  · have hv := (close x).2 h
    rw [le, map_one, not_le] at hv
    have hlt : v e < 1 := by
      have hb : v (b n) < 1 := by
        rw [show b n = a ^ p ^ n from rfl, map_pow]
        exact pow_lt_one₀ zero_le hv (pow_ne_zero _ hp.ne_zero)
      simpa using v.map_add_lt hn' hb
    have h0 := ((show IsIdempotentElem e by simpa [IsIdempotentElem, pow_two] using he2).map v
      |>.eq_zero_or_one).resolve_right hlt.ne
    exact iff_of_false (by rw [h0]; exact lt_irrefl _) h

variable (P : AffineUntilting p) (π : Pseudouniformizer p P)

open MathlibExt.AlgebraicGeometry.IntegralTiltModels in
private theorem clopenSupport (hP : IsStrictlyTotallyDisconnected p P)
    (U : Set P.pair.toHuberPair.Space) (hU : IsClopen U) :
    ∃! e, Supports P.pair.toHuberPair e U := by
  let E := P.points.homeomorph
  obtain ⟨b, hb, hbs⟩ := tiltSupport p P.tilt.pair hP.1.1 (E.symm ⁻¹' U)
    (hU.preimage E.symm.continuous)
  obtain ⟨a, ha, ha'⟩ := (P.tilt.plus b).mp b.property
  let g : IntegralRing p P.pair →* P.pair.ring :=
    P.pair.powerbounded.subtype.toMonoidHom.comp PreTilt.untilt
  let e : P.pair.plus := ⟨g a, ha'⟩
  have hie : e * e = e := by
    let r := rootElement p P.pair (D := P.input)
    let f := algebraMap (IntegralRing p P.pair) (TateRing p P.pair (D := P.input))
    have h : f (a * a) = f a := by
      apply P.tilt.ringEquiv.injective
      rw [map_mul, map_mul, show P.tilt.ringEquiv (f a) = b from ha]
      exact congrArg Subtype.val hb
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq r h
    have hu : IsUnit (g r) := by
      change IsUnit (sharp p P.pair (D := P.input) (rootElement p P.pair (D := P.input)))
      rw [sharp_root]
      exact P.input.root_zero_unit
    have hg := congrArg g hn
    rw [map_mul, map_mul, map_mul, map_pow] at hg
    exact Subtype.ext ((hu.pow n).mul_right_inj.mp hg)
  have hes : Supports P.pair.toHuberPair e U := by
    refine ⟨hie, fun x ↦ ?_⟩
    have h := P.points.comparison x a 0
    rw [map_zero, sharp_zero, show TiltModel.integralMap p P.pair P.tilt a = b from ha] at h
    have h' := hbs (E x)
    rw [Set.mem_preimage, E.symm_apply_apply] at h'
    exact (not_congr h.symm).trans h'
  have mulEq (c d : P.pair.plus) (hc : Supports P.pair.toHuberPair c U)
      (hd : Supports P.pair.toHuberPair d U) : c * d = c := by
    let z : P.pair.ring := (c : P.pair.ring) * (1 - (d : P.pair.ring))
    have hz : IsIdempotentElem z :=
      (show IsIdempotentElem (c : P.pair.ring) from congrArg Subtype.val hc.1).mul
        (show IsIdempotentElem (d : P.pair.ring) from congrArg Subtype.val hd.1).one_sub
    have hlim := smallLimit P.pair.toHuberPair z (by
      intro x
      let : ValuativeRel P.pair.ring := x.val.relation
      let v := ValuativeRel.valuation P.pair.ring
      have hz0 : v z = 0 := by
        dsimp only [z]
        rw [map_mul]
        by_cases h : x ∈ U
        · have hne : v d ≠ 0 := fun he ↦ (hd.2 x).mpr h (ValuativeRel.valuation_eq_zero_iff.mp he)
          have hmul := (show IsIdempotentElem (d : P.pair.ring) from
            congrArg Subtype.val hd.1).mul_one_sub_self
          have hv := congrArg v hmul
          rw [map_mul, map_zero] at hv
          rw [(mul_eq_zero.mp hv).resolve_left hne, mul_zero]
        · have hc0 : v c = 0 := ValuativeRel.valuation_eq_zero_iff.mpr
            (not_not.mp (fun hn ↦ h ((hc.2 x).mp hn)))
          rw [hc0, zero_mul]
      rw [Valuation.Compatible.vle_iff_le (v := v), map_one, hz0]
      exact zero_lt_one.not_ge)
    have heq : z = 0 := tendsto_nhds_unique (f := fun n : ℕ ↦ z ^ n)
      (tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop 0] with n hn
        exact (hz.pow_eq hn.ne').symm)) hlim
    apply Subtype.ext
    change (c : P.pair.ring) * d = c
    exact (sub_eq_zero.mp (by simpa only [z, mul_sub, mul_one] using heq)).symm
  refine ⟨e, hes, fun d hd ↦ ?_⟩
  rw [← mulEq d e hd hes, mul_comm, mulEq e d hes hd]

private theorem scalarModel (hdiv : π.element ∣ (p : P.pair.plus))
    (lift : ∀ U : Set P.pair.toHuberPair.Space, IsClopen U →
      ∃! e, Supports P.pair.toHuberPair e U) : Nonempty (FpScalarModel p P π) := by
  classical
  let : TopologicalSpace (ZMod p) := ⊥
  let : DiscreteTopology (ZMod p) := ⟨rfl⟩
  let fibre (f : FpFunctions p P) (i : ZMod p) := {x | f.down x = i}
  have hc (f : FpFunctions p P) (i : ZMod p) : IsClopen (fibre f i) :=
    (isClopen_discrete ({i} : Set (ZMod p))).preimage f.down.continuous
  choose E hE using fun f i ↦ (lift _ (hc f i)).exists
  have idem (f : FpFunctions p P) (i : ZMod p) : IsIdempotentElem (E f i) := (hE f i).1
  let nz (x : P.pair.toHuberPair.Space) (e : P.pair.plus) :=
    ¬ x.val.relation.vle (e : P.pair.ring) 0
  have nzMul (x : P.pair.toHuberPair.Space) (e d : P.pair.plus) :
      nz x (e * d) ↔ nz x e ∧ nz x d := by
    let : ValuativeRel P.pair.ring := x.val.relation
    simp only [nz, Subring.coe_mul, ← ValuativeRel.valuation_eq_zero_iff, map_mul, mul_eq_zero,
      not_or]
  have vanish (e : P.pair.plus) (he : IsIdempotentElem e) (h : ∀ x, ¬ nz x e) : e = 0 := by
    apply (lift ∅ isClopen_empty).unique
    · exact ⟨he, fun x ↦ iff_of_false (h x) id⟩
    · refine ⟨mul_zero _, fun x ↦ iff_of_false ?_ id⟩
      exact not_not.mpr ((x.val.relation.vle_total 0 0).elim id id)
  have kill (f : FpFunctions p P) (i : ZMod p) (e : P.pair.plus) (he : IsIdempotentElem e)
      (h : ∀ x, nz x e → f.down x ≠ i) : E f i * e = 0 := by
    refine vanish _ ((idem f i).mul he) (fun x hx ↦ ?_)
    obtain ⟨ha, hb⟩ := (nzMul x _ _).mp hx
    exact h x hb (((hE f i).2 x).mp ha)
  have partition (f : FpFunctions p P) : ∑ i, E f i = 1 := by
    have hm (i : ZMod p) : (∑ j, E f j) * E f i = E f i := by
      rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · exact (hE f i).1
      · intro j _ hj
        exact kill f j _ (idem f i) fun x hx ↦ ((show f.down x = i from
          ((hE f i).2 x).mp hx).trans_ne hj.symm)
    apply (lift Set.univ isClopen_univ).unique
    · refine ⟨by rw [Finset.mul_sum]; simp only [hm], fun x ↦ iff_of_true ?_ trivial⟩
      intro h
      have hh : ¬ nz x (∑ i, E f i) := fun h' ↦ h' h
      have hx : nz x (E f (f.down x)) := ((hE f _).2 x).mpr rfl
      exact hh ((nzMul x _ (E f (f.down x))).mp ((hm _).symm ▸ hx)).1
    · exact ⟨one_mul _, fun x ↦ iff_of_true x.val.relation.not_vle_one_zero trivial⟩
  let red : P.pair.plus →+* TorsionRing p P π :=
    (reduction p P π).comp ULift.ringEquiv.symm.toRingHom
  have := ringChar.charP (TorsionRing p P π)
  let j := ZMod.castHom (ringChar.dvd (prime_zero p P π hdiv)) (TorsionRing p P π)
  let F (f : FpFunctions p P) := ∑ i, j i * red (E f i)
  have eval (f : FpFunctions p P) (i : ZMod p) (e : P.pair.plus) (he : IsIdempotentElem e)
      (h : ∀ x, nz x e → f.down x = i) : F f * red e = j i * red e := by
    have off (k : ZMod p) (hk : k ≠ i) : E f k * e = 0 :=
      kill f k _ he (fun x hx ↦ (h x hx).trans_ne hk.symm)
    have hi : E f i * e = e := by
      have H := congrArg (· * e) (partition f)
      simpa only [Finset.sum_mul, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
        (fun k _ hk ↦ off k hk), one_mul] using H
    dsimp only [F]
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [mul_assoc, ← map_mul, hi]
    · intro k _ hk
      rw [mul_assoc, ← map_mul, off k hk, map_zero, mul_zero]
  have ext (f : FpFunctions p P) (a b : TorsionRing p P π)
      (h : ∀ i, a * red (E f i) = b * red (E f i)) : a = b := by
    have h1 : ∑ i, red (E f i) = 1 := by rw [← map_sum, partition, map_one]
    simpa only [← Finset.mul_sum, h1, mul_one] using Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun i _ ↦ h i)
  have binary (f g : FpFunctions p P) (a b : TorsionRing p P π)
      (h : ∀ (i k : ZMod p) (e : P.pair.plus), IsIdempotentElem e →
        (∀ x, nz x e → f.down x = i) → (∀ x, nz x e → g.down x = k) →
        a * red e = b * red e) : a = b := by
    apply ext f
    intro i
    apply ext g
    intro k
    rw [mul_assoc, mul_assoc b, ← map_mul]
    exact h i k _ ((idem f i).mul (idem g k))
      (fun x hx ↦ ((hE f i).2 x).mp ((nzMul x _ _).mp hx).1)
      (fun x hx ↦ ((hE g k).2 x).mp ((nzMul x _ _).mp hx).2)
  refine ⟨⟨{ toFun := F, map_zero' := ?_, map_one' := ?_, map_add' := ?_, map_mul' := ?_ }, ?_⟩⟩
  · apply ext 1
    intro i
    rw [eval 1 1 _ (idem 1 i) (fun _ _ ↦ rfl), map_one]
  · intro f g
    apply binary f g
    intro i k e he hf hg
    have hfg : ∀ x, nz x e → (f * g).down x = i * k := fun x hx ↦
      congrArg₂ (· * ·) (hf x hx) (hg x hx)
    rw [eval _ _ _ he hfg, mul_assoc (F f), eval _ _ _ he hg, mul_left_comm (F f),
      eval _ _ _ he hf, map_mul, mul_assoc, mul_left_comm]
  · apply ext 0
    intro i
    rw [eval 0 0 _ (idem 0 i) (fun _ _ ↦ rfl), map_zero]
  · intro f g
    apply binary f g
    intro i k e he hf hg
    have hfg : ∀ x, nz x e → (f + g).down x = i + k := fun x hx ↦
      congrArg₂ (· + ·) (hf x hx) (hg x hx)
    rw [eval _ _ _ he hfg, add_mul (F f), eval _ _ _ he hf, eval _ _ _ he hg, map_add, add_mul]
  · intro f hf
    let g : FpFunctions p P := ULift.up f
    refine ⟨E g 1, (hE g 1).1, (hE g 1).2, ?_⟩
    change F g = red (E g 1)
    dsimp only [F]
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _), map_one, one_mul]
    intro i _ hi
    by_cases h : i = 0
    · rw [h, map_zero, zero_mul]
    have hei := vanish _ (idem g i) (fun x hx ↦ by
      have hxi : f x = i := ((hE g i).2 x).mp hx
      exact (hf x).elim (fun h0 ↦ h (hxi.symm.trans h0)) (fun h1 ↦ hi (hxi.symm.trans h1)))
    rw [hei, map_zero, mul_zero]

/-- The actual clopen-idempotent coefficient map on a qualified disconnected chart, for a
pseudouniformizer dividing `p` (without `π ∣ p` no unital map to `A⁺/π` from an `𝔽_p`-algebra
exists; Mann, Defs. 3.9.10, 3.9.21). -/
public def localFpScalars (hdiv : π.element ∣ (p : P.pair.plus))
    (hP : IsStrictlyTotallyDisconnected p P) : FpScalarModel p P π :=
  Classical.choice (scalarModel p P π hdiv (clopenSupport p P hP))

end WantedExt.AlgebraicGeometry.SolidFrobeniusComparison
