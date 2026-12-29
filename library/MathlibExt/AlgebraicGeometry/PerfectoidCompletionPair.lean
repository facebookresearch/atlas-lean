/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.UniformTatePair
import MathlibExt.AlgebraicGeometry.PerfectoidSpaCompact
import MathlibExt.AlgebraicGeometry.PerfectoidSpaFunctions
public import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Quotient
import Mathlib.Topology.Algebra.Valued.ValuedField

/-!
# Completing a ring along an integrally closed subring

Let `S` be an integrally closed subring of a commutative ring `D` and `u ∈ S` a unit of `D` such
that every element of `D` lies in `u⁻ⁿ S` for some `n`. The completion of `D` for the topology with
basis `uⁿ S` of neighbourhoods of zero is a uniform Tate pair. It is universal among the maps from
`D` to such pairs that send `S` to the plus ring and `u` to a topologically nilpotent element. If
`D` is perfect of characteristic `p` and `u⁻¹` does not lie in `S`, the completion is perfectoid.
-/

noncomputable section

namespace MathlibExt.RingTheory.CompleteHuberPairModels

open Filter TopologicalSpace Topology
open MathlibExt.AlgebraicGeometry.AffineAdicSpectra

/-- The valuation spectrum is T0: valuations with the same comparisons are equal. -/
public instance instT0SpaceSpectrum {A : Type} [CommRing A] : T0Space (Spectrum A) := by
  refine ⟨fun x y h ↦ ?_⟩
  have h' (a b : A) : x ∈ basicOpen a b ↔ y ∈ basicOpen a b :=
    h.mem_open_iff (isOpen_generateFrom_of_mem ⟨a, b, rfl⟩)
  have h₀ (v : Spectrum A) (b : A) : v ∈ basicOpen b b ↔ ¬v.relation.vle b 0 :=
    and_iff_right ((v.relation.vle_total b b).elim id id)
  have h₁ (v : Spectrum A) (a b : A) :
      v.relation.vle a b ↔ v ∈ basicOpen a b ∨ v ∉ basicOpen a a ∧ v ∉ basicOpen b b := by
    let _ := v.relation
    rw [h₀, h₀, not_not, not_not]
    by_cases hb : v.relation.vle b 0
    · refine ⟨fun h ↦ .inr ⟨v.relation.vle_trans h hb, hb⟩, fun h ↦ h.elim (fun h ↦ h.1) ?_⟩
      exact fun h ↦ v.relation.vle_trans h.1 (ValuativeRel.zero_vle b)
    · exact ⟨fun h ↦ .inl ⟨h, hb⟩, fun h ↦ h.elim (fun h ↦ h.1) fun h ↦ absurd h.2 hb⟩
  apply Spectrum.ext
  apply ValuativeRel.ext
  funext a b
  exact propext (by rw [h₁, h₁, h', h', h'])

/-- The ring of an affine perfectoid of characteristic `p` is perfect. -/
public theorem CharPPerfectoidPair.perfectRing {p : ℕ} [Fact p.Prime] (P : CharPPerfectoidPair p) :
    PerfectRing P.ring p := by
  have := P.isReduced
  refine PerfectRing.ofSurjective P.ring p fun x ↦ ?_
  obtain ⟨n, hn⟩ := eventually_atTop.1 (P.eventually_pow_mul_mem P.parameter_nilpotent x)
  obtain ⟨r, hr⟩ := P.frobenius_surjective (Ideal.Quotient.mk _ ⟨_, P.plus_bound
    (hn (n * p) (Nat.le_mul_of_pos_right n (Fact.out : p.Prime).pos))⟩)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective r
  have hp : Ideal.span {(p : P.powerbounded)} = ⊥ := by
    rw [Ideal.span_singleton_eq_bot]
    exact Subtype.ext (by rw [Subring.coe_natCast, Subring.coe_zero, CharP.cast_eq_zero])
  have hy : (y : P.ring) ^ p = (P.parameter : P.ring) ^ (n * p) * x := by
    have h := Ideal.Quotient.eq.1 ((map_pow _ y p).trans hr)
    rw [hp, Ideal.mem_bot, sub_eq_zero] at h
    exact congrArg Subtype.val h
  refine ⟨↑(P.parameter ^ n)⁻¹ * y, ?_⟩
  rw [frobenius_def, mul_pow, hy, pow_mul, ← mul_assoc, ← mul_pow, ← Units.val_pow_eq_pow_val,
    Units.inv_mul, one_pow, one_mul]

/-- An integrally closed subring `plus` of a commutative ring `D` together with a unit of `D` in
`plus` such that every element of `D` has a multiple by a power of the unit in `plus`. -/
public structure TateSubring (D : Type) [CommRing D] where
  /-- The integrally closed subring. -/
  plus : Subring D
  /-- The unit along which the ring is completed. -/
  unit : Dˣ
  unit_mem : (unit : D) ∈ plus
  exists_pow_mul_mem : ∀ x : D, ∃ n : ℕ, (unit : D) ^ n * x ∈ plus
  integral : IsIntegrallyClosedIn plus D

namespace TateSubring

variable {D : Type} [CommRing D] (L : TateSubring D)

/-- The integral closure in `D` of a subring `A` that contains a unit `u` of `D`, when every element
of `D` has a multiple by a power of `u` in `A`. -/
@[expose] public def ofSubring (A : Subring D) (u : Dˣ) (hu : (u : D) ∈ A)
    (h : ∀ x : D, ∃ n : ℕ, (u : D) ^ n * x ∈ A) : TateSubring D where
  plus := (integralClosure A D).toSubring
  unit := u
  unit_mem := isIntegral_algebraMap (x := (⟨u, hu⟩ : A))
  exists_pow_mul_mem x := (h x).imp fun _ hn ↦ isIntegral_algebraMap (x := (⟨_, hn⟩ : A))
  integral := inferInstanceAs (IsIntegrallyClosedIn (integralClosure A D).toSubring D)

/-- The subring `A` is contained in the plus ring of `ofSubring A u hu h`. -/
public theorem le_plus_ofSubring {A : Subring D} {u : Dˣ} (hu : (u : D) ∈ A)
    (h : ∀ x : D, ∃ n : ℕ, (u : D) ^ n * x ∈ A) : A ≤ (ofSubring A u hu h).plus :=
  fun x hx ↦ isIntegral_algebraMap (x := (⟨x, hx⟩ : A))

/-- An integrally closed subring containing `A` contains the plus ring of `ofSubring A u hu h`. This
is a corollary of `Subring.integralClosure_subring_le_iff`. -/
public theorem plus_ofSubring_le {A : Subring D} {u : Dˣ} (hu : (u : D) ∈ A)
    (h : ∀ x : D, ∃ n : ℕ, (u : D) ^ n * x ∈ A) {B : Subring D} (hB : IsIntegrallyClosedIn B D)
    (hAB : A ≤ B) : (ofSubring A u hu h).plus ≤ B :=
  Subring.integralClosure_subring_le_iff.2 hAB

open Polynomial in
private lemma isIntegral_of_sum_mem {S : Subring D} {n : ℕ} (hn : 0 < n) (c : Fin n → S) (y : D)
    (h : ∑ j, (c j : D) * y ^ (j : ℕ) + y ^ n ∈ S) : IsIntegral S y := by
  let q : S[X] := ∑ j : Fin n, C (c j) * X ^ (j : ℕ)
  let e : S := ⟨_, h⟩
  have hq : degree (q - C e) < (n : WithBot ℕ) :=
    (degree_sub_le _ _).trans_lt (max_lt (degree_sum_fin_lt _)
      (degree_C_le.trans_lt (by exact_mod_cast hn)))
  refine ⟨X ^ n + (q - C e), monic_X_pow_add hq, ?_⟩
  rw [eval₂_add, eval₂_sub, eval₂_finsetSum, eval₂_X_pow, eval₂_C]
  simp only [eval₂_mul, eval₂_C, eval₂_X_pow]
  change y ^ n + (∑ j, (c j : D) * y ^ (j : ℕ) - (∑ j, (c j : D) * y ^ (j : ℕ) + y ^ n)) = 0
  ring

private lemma isIntegrallyClosedIn_of_dense {R : Type} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (i : D →+* R) (hi : DenseRange i) (S : Subring D) (T : Subring R)
    (hT : IsOpen (T : Set R)) (h : ∀ x, i x ∈ T ↔ x ∈ S) (hS : IsIntegrallyClosedIn S D) :
    IsIntegrallyClosedIn T R := by
  rw [Subring.isIntegrallyClosedIn_iff] at hS ⊢
  rintro x ⟨f, hf, hx⟩
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hf.coeff_natDegree, map_one,
    one_mul] at hx
  obtain h0 | h0 := Nat.eq_zero_or_pos f.natDegree
  · rw [h0, Finset.sum_range_zero, zero_add, pow_zero] at hx
    rw [← one_mul x, hx, zero_mul]
    exact T.zero_mem
  let W : Set ((Fin f.natDegree → R) × R) := {q | q.1 ∈ Set.univ.pi (fun _ ↦ (T : Set R)) ∧
    x - q.2 ∈ T ∧ ∑ j, q.1 j * q.2 ^ (j : ℕ) + q.2 ^ f.natDegree ∈ T}
  have hW : IsOpen W := by
    refine ((isOpen_set_pi Set.finite_univ fun _ _ ↦ hT).preimage continuous_fst).inter
      ((hT.preimage (by fun_prop)).inter (hT.preimage (by fun_prop)))
  have hx' : ((fun j : Fin f.natDegree ↦ (f.coeff j : R)), x) ∈ W := by
    refine ⟨fun j _ ↦ (f.coeff j).2, by simp, ?_⟩
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (f.coeff j : R) * x ^ j)]
    exact hx ▸ T.zero_mem
  obtain ⟨⟨c, y⟩, hc, hy, hcy⟩ := ((DenseRange.piMap fun _ ↦ hi).prodMap hi).exists_mem_open hW
    ⟨_, hx'⟩
  have hc' (j : Fin f.natDegree) : c j ∈ S := (h _).1 (hc j trivial)
  have hz : ∑ j, c j * y ^ (j : ℕ) + y ^ f.natDegree ∈ S := (h _).1 (by simpa using hcy)
  have hy' : y ∈ S := hS (isIntegral_of_sum_mem h0 (fun j ↦ ⟨c j, hc' j⟩) y hz)
  have hy₁ : x - i y ∈ T := hy
  simpa using T.add_mem hy₁ ((h y).2 hy')

/-- The multiples of `plus` by the `n`th power of the unit. -/
private def ball (n : ℕ) : AddSubgroup D :=
  L.plus.toAddSubgroup.comap (AddMonoidHom.mulLeft (↑(L.unit ^ n)⁻¹ : D))

private lemma mem_ball {n : ℕ} {x : D} : x ∈ L.ball n ↔ (↑(L.unit ^ n)⁻¹ : D) * x ∈ L.plus :=
  Iff.rfl

private lemma mem_ball_zero {x : D} : x ∈ L.ball 0 ↔ x ∈ L.plus := by simp [mem_ball]

private lemma ball_anti : Antitone L.ball := by
  intro n m h x hx
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have : (↑(L.unit ^ n)⁻¹ : D) * x = (L.unit : D) ^ d * ((↑(L.unit ^ (n + d))⁻¹ : D) * x) := by
    rw [pow_add, mul_inv_rev, Units.val_mul, ← mul_assoc, ← mul_assoc, ← Units.val_pow_eq_pow_val,
      Units.mul_inv, one_mul]
  rw [mem_ball, this]
  exact L.plus.mul_mem (L.plus.pow_mem L.unit_mem d) hx

private lemma basis : RingSubgroupsBasis L.ball := by
  apply RingSubgroupsBasis.of_comm
  · exact fun i j ↦ ⟨max i j, le_inf (L.ball_anti (le_max_left _ _))
      (L.ball_anti (le_max_right _ _))⟩
  · intro i
    refine ⟨i, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change (↑(L.unit ^ i)⁻¹ : D) * (x * y) ∈ L.plus
    rw [← mul_assoc]
    exact L.plus.mul_mem hx (L.mem_ball_zero.1 (L.ball_anti (Nat.zero_le i) hy))
  · intro x i
    obtain ⟨n, hn⟩ := L.exists_pow_mul_mem x
    refine ⟨i + n, fun y hy ↦ ?_⟩
    change (↑(L.unit ^ i)⁻¹ : D) * (x * y) ∈ L.plus
    have : (↑(L.unit ^ i)⁻¹ : D) * (x * y) =
        (L.unit : D) ^ n * x * ((↑(L.unit ^ (i + n))⁻¹ : D) * y) := by
      rw [pow_add, mul_inv, Units.val_mul, ← Units.val_pow_eq_pow_val]
      linear_combination (-(↑(L.unit ^ i)⁻¹ : D) * x * y) * (L.unit ^ n).mul_inv
    rw [this]
    exact L.plus.mul_mem hn hy

section Topology

/-! Throughout this section the topology of `D` has the multiples of `plus` by the powers of the
unit as a basis of neighbourhoods of zero. -/

variable [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D]
  (hL : (𝓝 (0 : D)).HasBasis (fun _ : ℕ ↦ True) fun n ↦ (L.ball n : Set D))

open UniformSpace

private def coe : D →+* Completion D := Completion.coeRingHom

private lemma isDenseInducing_coe : IsDenseInducing (coe (D := D)) := Completion.isDenseInducing_coe

private def plusHat : Subring (Completion D) := (L.plus.map coe).topologicalClosure

include hL

omit [IsUniformAddGroup D] [IsTopologicalRing D] in
private lemma plus_mem_nhds : (L.plus : Set D) ∈ 𝓝 0 :=
  hL.mem_iff.2 ⟨0, trivial, fun _ ↦ L.mem_ball_zero.1⟩

private lemma coe_mem_plusHat {x : D} : coe x ∈ L.plusHat ↔ x ∈ L.plus := by
  have hc : IsClosed (L.plus : Set D) := L.plus.toAddSubgroup.isClosed_of_isOpen
    (L.plus.toAddSubgroup.isOpen_of_mem_nhds (L.plus_mem_nhds hL))
  have := isDenseInducing_coe.isInducing.closure_eq_preimage_closure_image (L.plus : Set D)
  rw [hc.closure_eq] at this
  exact (Set.ext_iff.1 this x).symm

private lemma isOpen_plusHat : IsOpen (L.plusHat : Set (Completion D)) := by
  refine L.plusHat.toAddSubgroup.isOpen_of_mem_nhds (g := 0) ?_
  have := isDenseInducing_coe.closure_image_mem_nhds (L.plus_mem_nhds hL)
  rwa [map_zero] at this

private lemma exists_mul_mem {U : Set (Completion D)} (hU : U ∈ 𝓝 0) :
    ∃ n : ℕ, ∀ x ∈ L.plusHat, coe (L.unit ^ n : D) * x ∈ U := by
  obtain ⟨V, hV, hc, hVU⟩ := exists_mem_nhds_isClosed_subset hU
  obtain ⟨n, -, hn⟩ := hL.mem_iff.1 (isDenseInducing_coe.continuous.continuousAt.preimage_mem_nhds
    (by rwa [map_zero] : V ∈ 𝓝 (coe (0 : D))))
  refine ⟨n, fun x hx ↦ hVU ?_⟩
  rw [← hc.closure_eq]
  refine map_mem_closure (continuous_const.mul continuous_id) hx ?_
  rintro _ ⟨y, hy, rfl⟩
  change coe (L.unit ^ n : D) * coe y ∈ V
  rw [← map_mul]
  refine hn (L.mem_ball.2 ?_)
  rwa [← Units.val_pow_eq_pow_val, Units.inv_mul_cancel_left]

private lemma isBoundedSet_plusHat :
    IsBoundedSet (Completion D) (L.plusHat : Set (Completion D)) := by
  intro U hU
  obtain ⟨n, hn⟩ := L.exists_mul_mem hL hU
  refine ⟨{x | coe (↑(L.unit ^ n)⁻¹ : D) * x ∈ L.plusHat},
    ((L.isOpen_plusHat hL).preimage (continuous_const.mul continuous_id)).mem_nhds
      (by simp), fun v hv s hs ↦ ?_⟩
  have := hn _ (L.plusHat.mul_mem hv hs)
  rwa [← mul_assoc, ← mul_assoc, ← map_mul, ← Units.val_pow_eq_pow_val, Units.mul_inv, map_one,
    one_mul] at this

omit [IsUniformAddGroup D] [IsTopologicalRing D] in
private lemma isTopologicallyNilpotent_unit : IsTopologicallyNilpotent (L.unit : D) := by
  refine hL.tendsto_right_iff.2 fun n _ ↦ (eventually_ge_atTop n).mono fun m hm ↦
    L.ball_anti hm (L.mem_ball.2 ?_)
  rw [← Units.val_pow_eq_pow_val, Units.inv_mul]
  exact L.plus.one_mem

private def pairOf : HuberPair :=
  HuberPair.ofBounded L.plusHat (Units.map (coe : D →+* Completion D).toMonoidHom L.unit)
    (L.isOpen_plusHat hL)
    (isIntegrallyClosedIn_of_dense coe isDenseInducing_coe.dense L.plus L.plusHat
      (L.isOpen_plusHat hL) (fun _ ↦ L.coe_mem_plusHat hL) L.integral)
    (L.isBoundedSet_plusHat hL)
    ((L.isTopologicallyNilpotent_unit hL).map isDenseInducing_coe.continuous)

private lemma exists_extension (v : ValuativeRel D) (h₁ : ∀ a ∈ L.plus, v.vle a 1)
    (h₂ : ∀ b, ¬v.vle b 0 → ∃ n : ℕ, ¬v.vle b ((L.unit : D) ^ n)) :
    ∃ w : (L.pairOf hL).Space, comap coe w.1 = ⟨v⟩ := by
  let val : Valuation D (ValuativeRel.ValueGroupWithZero D) := ValuativeRel.valuation D
  have hval (a b : D) : v.vle a b ↔ val a ≤ val b := val.vle_iff_le
  let A := D ⧸ val.supp
  let K := FractionRing A
  let vA := val.onQuot le_rfl
  have hA : nonZeroDivisors A ≤ vA.supp.primeCompl := by
    intro x hx h
    rw [SetLike.mem_coe, Valuation.supp_quot_supp] at h
    exact nonZeroDivisors.ne_zero hx h
  let vK := vA.extendToLocalization hA K
  let φ : D →+* K := (algebraMap A K).comp (Ideal.Quotient.mk val.supp)
  have hφ (a : D) : vK (φ a) = val a := vA.extendToLocalization_apply_map_apply hA K _
  let _ : Valued K (ValuativeRel.ValueGroupWithZero D) := Valued.mk' vK
  have hc : Continuous φ := by
    refine continuous_of_tendsto_nhds_zero φ fun U hU ↦ ?_
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 hU
    obtain ⟨y, hy⟩ : ∃ y, vK.restrict y = γ.1 :=
      MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective _ _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hb' : val b ≠ 0 := by
      rw [← hφ]
      exact vK.ne_zero_iff.2 (show algebraMap A K _ ≠ 0 from
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb)
    have ha' : ¬v.vle a 0 := by
      intro ha
      rw [hval, map_zero, le_zero_iff, ← hφ] at ha
      apply γ.ne_zero
      rw [← hy, Valuation.zero_iff, ← Valuation.zero_iff vK, map_div₀]
      exact (div_eq_zero_iff).2 (Or.inl ha)
    obtain ⟨n, hn⟩ := h₂ a ha'
    obtain ⟨k, hk⟩ := L.exists_pow_mul_mem b
    refine mem_map.2 (mem_of_superset (hL.mem_of_mem (i := n + k) trivial) fun x hx ↦ hγ ?_)
    change vK.restrict (φ x) < γ.1
    rw [← hy, Valuation.restrict_lt_iff, map_div₀, hφ,
      lt_div_iff₀ (zero_lt_iff.2 (by exact hφ b ▸ hb'))]
    change val x * vK (φ b) < vK (φ a)
    rw [hφ, hφ, ← map_mul]
    rw [hval, not_le] at hn
    refine lt_of_le_of_lt ?_ hn
    have e : x * b = (↑(L.unit ^ (n + k))⁻¹ : D) * x * ((L.unit : D) ^ k * b) *
        (L.unit : D) ^ n := by
      have := (L.unit ^ (n + k)).mul_inv
      rw [Units.val_pow_eq_pow_val, pow_add] at this
      linear_combination (-(x * b)) * this
    have h₃ := h₁ _ (L.plus.mul_mem hx hk)
    rw [hval, map_one] at h₃
    rw [e, map_mul]
    exact mul_le_of_le_one_left' h₃
  let Φ : Completion D →+* Completion K := Completion.mapRingHom φ hc
  have hΦ : Continuous Φ := Completion.continuous_map
  let vh : Valuation (Completion K) (ValuativeRel.ValueGroupWithZero D) := Valued.v
  have hΦ' (a : D) : vh (Φ (coe a)) = val a := by
    rw [show Φ (coe a) = (φ a : Completion K) from Completion.mapRingHom_coe hc a]
    exact (Valued.valuedCompletion_apply _).trans (hφ a)
  let w : ValuativeRel (Completion D) := comapRelation Φ (ValuativeRel.ofValuation vh)
  have hw (x y : Completion D) : w.vle x y ↔ vh (Φ x) ≤ vh (Φ y) := Iff.rfl
  refine ⟨⟨⟨w⟩, fun b ↦ ?_, fun a ha ↦ ?_⟩, ?_⟩
  · have : {a | ¬w.vle b a} = Φ ⁻¹' {x | vh.restrict x < vh.restrict (Φ b)} := by
      ext a
      exact (not_le (a := vh (Φ b))).trans vh.restrict_lt_iff.symm
    change IsOpen {a | ¬w.vle b a}
    rw [this]
    exact (Valued.isOpen_ball (Completion K) _).preimage hΦ
  · have h := (Valued.isClosed_integer (Completion K)).preimage hΦ
    have h' : a ∈ Φ ⁻¹' (vh.integer : Set (Completion K)) := by
      refine h.closure_subset_iff.2 ?_ ha
      rintro _ ⟨x, hx, rfl⟩
      change vh (Φ (coe x)) ≤ 1
      rw [hΦ', ← map_one val, ← hval]
      exact h₁ x hx
    change vh (Φ a) ≤ vh (Φ 1)
    rw [map_one, map_one]
    exact h'
  · apply Spectrum.ext
    apply ValuativeRel.ext
    funext a b
    have h : vh (Φ (coe a)) ≤ vh (Φ (coe b)) ↔ v.vle a b := by rw [hΦ', hΦ', hval]
    exact propext h

private lemma exists_sub_mem (f : Completion D) (n : ℕ) :
    ∃ a : D, coe (↑(L.unit ^ n)⁻¹ : D) * (f - coe a) ∈ L.plusHat :=
  isDenseInducing_coe.dense.exists_mem_open
    ((L.isOpen_plusHat hL).preimage (f := fun x ↦ coe (↑(L.unit ^ n)⁻¹ : D) * (f - x))
      (by fun_prop)) ⟨f, by simp⟩

omit hL [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D] in
private lemma comparison {R Γ : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation R Γ) {f g a b t : R} (h₁ : v (f - a) < v t) (h₂ : v (g - b) < v t)
    (h₃ : v t ≤ v g) (h₄ : v f ≤ v g) : v t ≤ v b ∧ v a ≤ v b := by
  have hb : v b = v g := by
    rw [← sub_sub_cancel g b]
    exact v.map_sub_eq_of_lt_left (h₂.trans_le h₃)
  refine ⟨hb ▸ h₃, ?_⟩
  rw [hb, ← sub_sub_cancel f a]
  exact (v.map_sub _ _).trans (max_le h₄ (h₁.le.trans h₃))

omit hL in
private lemma vlt_of_mul_mem {w : ValuativeRel (Completion D)} (hw : ∀ a ∈ L.plusHat, w.vle a 1)
    (hu : ¬w.vle 1 (coe (L.unit : D))) {n : ℕ} {x : Completion D}
    (hx : coe (↑(L.unit ^ (n + 1))⁻¹ : D) * x ∈ L.plusHat) :
    ¬w.vle (coe ((L.unit : D) ^ n)) x := by
  intro h
  have h₁ := w.vle_trans (w.mul_vle_mul_left h (coe (↑(L.unit ^ (n + 1))⁻¹ : D)))
    ((mul_comm x _).symm ▸ hw _ hx)
  have h₂ := w.mul_vle_mul_left h₁ (coe (L.unit : D))
  rw [one_mul, ← map_mul, ← map_mul, mul_right_comm, ← pow_succ, ← Units.val_pow_eq_pow_val,
    Units.mul_inv, map_one] at h₂
  exact hu h₂

omit hL in
private lemma vle_of_sub_mem {w : ValuativeRel (Completion D)} (hw : ∀ a ∈ L.plusHat, w.vle a 1)
    (hu : ¬w.vle 1 (coe (L.unit : D))) {n : ℕ} {f g a b : Completion D}
    (ha : coe (↑(L.unit ^ (n + 1))⁻¹ : D) * (f - a) ∈ L.plusHat)
    (hb : coe (↑(L.unit ^ (n + 1))⁻¹ : D) * (g - b) ∈ L.plusHat)
    (h₁ : w.vle f g) (h₂ : w.vle (coe ((L.unit : D) ^ n)) g) :
    w.vle a b ∧ w.vle (coe ((L.unit : D) ^ n)) b ∧ ¬w.vle b 0 := by
  let val := ValuativeRel.valuation (Completion D)
  have hv (x y : Completion D) : w.vle x y ↔ val x ≤ val y := val.vle_iff_le
  have h₃ {x : Completion D} (hx : coe (↑(L.unit ^ (n + 1))⁻¹ : D) * x ∈ L.plusHat) :
      val x < val (coe ((L.unit : D) ^ n)) :=
    lt_of_not_ge fun h ↦ L.vlt_of_mul_mem hw hu hx ((hv _ _).2 h)
  obtain ⟨h₄, h₅⟩ := comparison val (h₃ ha) (h₃ hb) ((hv _ _).1 h₂) ((hv _ _).1 h₁)
  refine ⟨(hv _ _).2 h₅, (hv _ _).2 h₄, fun h ↦ ?_⟩
  rw [hv, map_zero] at h
  exact (h₄.trans h).not_gt (zero_le.trans_lt (h₃ ha))

private lemma isInducing_comap :
    IsInducing fun w : (L.pairOf hL).Space ↦ comap (coe (D := D)) w.1 := by
  have hc : Continuous fun w : (L.pairOf hL).Space ↦ comap (coe (D := D)) w.1 :=
    (continuous_comap _).comp continuous_subtype_val
  refine isInducing_iff_nhds.2 fun w₀ ↦ le_antisymm (map_le_iff_le_comap.1 hc.continuousAt) ?_
  refine (HuberPair.le_nhds_iff _ _ _).2 fun (f g : Completion D) h ↦ ?_
  obtain ⟨n, hn⟩ := ((L.isTopologicallyNilpotent_unit hL).map
    (φ := coe) isDenseInducing_coe.continuous).exists_pow_mem_of_mem_nhds
      ((w₀.2.1 g).mem_nhds h.2)
  rw [← map_pow] at hn
  obtain ⟨a, ha⟩ := L.exists_sub_mem hL f (n + 1)
  obtain ⟨b, hb⟩ := L.exists_sub_mem hL g (n + 1)
  let t : D := (L.unit : D) ^ n
  have hO : AlgebraicGeometry.AffineAdicSpectra.comap (coe (D := D)) ⁻¹'
      (basicOpen a b ∩ basicOpen t b) =
        basicOpen (coe a) (coe b) ∩ basicOpen (coe t) (coe b) := by
    rw [Set.preimage_inter, comap_basicOpen, comap_basicOpen]
  refine mem_comap.2 ⟨basicOpen a b ∩ basicOpen t b,
    IsOpen.mem_nhds (.inter (isOpen_generateFrom_of_mem ⟨a, b, rfl⟩)
      (isOpen_generateFrom_of_mem ⟨t, b, rfl⟩)) (hO.ge ?_), fun w hw ↦ ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := L.vle_of_sub_mem w₀.2.2 (HuberPair.parameter_vlt_one _ w₀) ha hb h.1
      ((w₀.1.relation.vle_total _ _).resolve_right hn)
    exact ⟨⟨h₁, h₃⟩, h₂, h₃⟩
  · have hw' := hO.le hw
    replace ha := L.plusHat.neg_mem ha
    replace hb := L.plusHat.neg_mem hb
    rw [← mul_neg, neg_sub] at ha hb
    obtain ⟨h₁, h₂, h₃⟩ :=
      L.vle_of_sub_mem w.2.2 (HuberPair.parameter_vlt_one _ w) ha hb hw'.1.1 hw'.2.1
    exact ⟨h₁, h₃⟩

private lemma exists_unique_lift (C : HuberPair) (f : D →+* C.ring)
    (hf : ∀ x ∈ L.plus, f x ∈ C.plus) (hu : IsTopologicallyNilpotent (f L.unit)) :
    ∃! g : RingMap (L.pairOf hL) C, g.hom.comp coe = f := by
  have hc : Continuous f := continuous_of_tendsto_nhds_zero f <|
    (hL.tendsto_iff (C.hasBasis_nhds_zero (t := Units.map f.toMonoidHom L.unit) hu)).2
      fun n _ ↦ ⟨n, trivial, fun x hx ↦ by
        change _ ∈ C.plus
        rw [← map_pow, ← map_inv]
        exact map_mul f _ x ▸ hf _ (L.mem_ball.1 hx)⟩
  refine ⟨⟨Completion.extensionHom f hc, Completion.continuous_extension, fun a ha ↦ ?_⟩, ?_, ?_⟩
  · have h := (C.plus.toAddSubgroup.isClosed_of_isOpen C.plus_open).preimage
      (Completion.continuous_extension (f := f))
    refine h.closure_subset_iff.2 ?_ ha
    rintro _ ⟨x, hx, rfl⟩
    change Completion.extensionHom f hc (x : Completion D) ∈ C.plus
    rw [Completion.extensionHom_coe]
    exact hf x hx
  · ext x
    exact Completion.extensionHom_coe f hc x
  · intro g hg
    apply RingMap.ext
    refine DFunLike.ext' (Completion.denseRange_coe.equalizer g.continuous
      Completion.continuous_extension (funext fun x ↦ ?_))
    exact (DFunLike.congr_fun hg x).trans (Completion.extensionHom_coe f hc x).symm

private lemma surjective_pow (p : ℕ) [Fact p.Prime] [CharP D p] [PerfectRing D p] :
    Function.Surjective fun x : Completion D ↦ x ^ p := by
  let σ : D →+* D := (frobeniusEquiv D p).symm.toRingHom
  have hσ (x : D) : σ x ^ p = x := frobeniusEquiv_symm_pow_p D p x
  have hc : Continuous σ := by
    refine continuous_of_tendsto_nhds_zero σ ((hL.tendsto_iff hL).2 fun n _ ↦
      ⟨n * p, trivial, fun x hx ↦ L.mem_ball.2 ?_⟩)
    refine Subring.isIntegrallyClosedIn_iff.mp L.integral
      (.of_pow (Fact.out : p.Prime).pos ?_)
    rw [mul_pow, hσ, ← Units.val_pow_eq_pow_val, inv_pow, ← pow_mul]
    exact isIntegral_algebraMap (x := (⟨_, L.mem_ball.1 hx⟩ : L.plus))
  intro y
  refine ⟨Completion.mapRingHom σ hc y, ?_⟩
  induction y using Completion.induction_on with
  | hp => exact isClosed_eq (Completion.continuous_map.pow p) continuous_id
  | ih a =>
    change Completion.mapRingHom σ hc a ^ p = a
    rw [Completion.mapRingHom_coe]
    exact (map_pow coe (σ a) p).symm.trans (congrArg _ (hσ a))

private lemma charP (h : (↑L.unit⁻¹ : D) ∉ L.plus) (p : ℕ) [Fact p.Prime] [CharP D p] :
    CharP (Completion D) p := by
  have : Nontrivial (Completion D) := by
    refine ⟨0, 1, fun h₀ ↦ h ((L.coe_mem_plusHat hL).1 ?_)⟩
    rw [← one_mul (coe _), ← h₀, zero_mul]
    exact L.plusHat.zero_mem
  refine ringChar.of_eq (CharP.ringChar_of_prime_eq_zero Fact.out ?_)
  rw [← map_natCast (coe (D := D)), CharP.cast_eq_zero, map_zero]

end Topology

@[instance_reducible] private def uniformSpace : UniformSpace D :=
  let _ := L.basis.topology
  have := L.basis.toRingFilterBasis.isTopologicalRing
  IsTopologicalAddGroup.rightUniformSpace D

private lemma isTopologicalRing : @IsTopologicalRing D L.uniformSpace.toTopologicalSpace _ :=
  L.basis.toRingFilterBasis.isTopologicalRing

private lemma isUniformAddGroup : @IsUniformAddGroup D L.uniformSpace _ :=
  @isUniformAddGroup_of_addCommGroup D _ L.basis.topology _

private lemma hasBasis_nhds_zero :
    (@nhds D L.uniformSpace.toTopologicalSpace 0).HasBasis (fun _ ↦ True)
      fun n ↦ (L.ball n : Set D) :=
  L.basis.hasBasis_nhds_zero

/-- The completion of `D` for the topology with the multiples of `plus` by the powers of the unit
as a basis of neighbourhoods of zero. Its plus ring is the closure of `plus`. -/
public def completion : HuberPair :=
  let _ := L.uniformSpace
  have := L.isTopologicalRing
  have := L.isUniformAddGroup
  L.pairOf L.hasBasis_nhds_zero

/-- The map from `D` to its completion. -/
public def toCompletion : D →+* L.completion.ring :=
  let _ := L.uniformSpace
  have := L.isTopologicalRing
  have := L.isUniformAddGroup
  coe

/-- The image of `D` is dense in its completion. -/
public theorem denseRange_toCompletion : DenseRange L.toCompletion :=
  let _ := L.uniformSpace
  have := L.isTopologicalRing
  have := L.isUniformAddGroup
  isDenseInducing_coe.dense

/-- The parameter of the completion is the image of the unit of `L`. -/
public theorem parameter_completion :
    (L.completion.parameter : L.completion.ring) = L.toCompletion L.unit := by
  rfl

/-- An element of `D` maps to the plus ring of the completion exactly when it lies in `L.plus`. -/
public theorem toCompletion_mem_plus {x : D} : L.toCompletion x ∈ L.completion.plus ↔ x ∈ L.plus :=
  let _ := L.uniformSpace
  have := L.isTopologicalRing
  have := L.isUniformAddGroup
  L.coe_mem_plusHat L.hasBasis_nhds_zero

/-- The map to the completion is onto if all nested balls `a m + L.unit ^ m * L.plus` meet. -/
public theorem surjective_toCompletion
    (h : ∀ a : ℕ → D, (∀ m n : ℕ, m ≤ n → (↑(L.unit ^ m)⁻¹ : D) * (a n - a m) ∈ L.plus) →
      ∃ y : D, ∀ m : ℕ, (↑(L.unit ^ m)⁻¹ : D) * (y - a m) ∈ L.plus) :
    Function.Surjective L.toCompletion := by
  intro x
  let P := L.completion
  let c (n : ℕ) : P.ring := ↑(P.parameter ^ n)⁻¹
  have hc (n : ℕ) : c n = L.toCompletion ↑(L.unit ^ n)⁻¹ := by
    have e : P.parameter = Units.map L.toCompletion.toMonoidHom L.unit :=
      Units.ext L.parameter_completion
    change ((P.parameter ^ n)⁻¹ : P.ringˣ).val = _
    rw [e, ← map_pow, ← map_inv]
    rfl
  have ha (n : ℕ) : ∃ a : D, c n * (x - L.toCompletion a) ∈ P.plus :=
    L.denseRange_toCompletion.exists_mem_open (P.plus_open.preimage
      (continuous_const.mul (continuous_const.sub continuous_id) :
        Continuous fun z : P.ring ↦ c n * (x - z)))
      ⟨x, show c n * (x - x) ∈ P.plus by rw [sub_self, mul_zero]; exact P.plus.zero_mem⟩
  choose a ha using ha
  have hcm {m n : ℕ} (hmn : m ≤ n) {z : P.ring} (hz : c n * z ∈ P.plus) : c m * z ∈ P.plus := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have e : c m * z = (P.parameter : P.ring) ^ d * (c (m + d) * z) := by
      simp only [c]
      rw [pow_add, mul_inv_rev, Units.val_mul, ← mul_assoc, ← mul_assoc,
        ← Units.val_pow_eq_pow_val, Units.mul_inv, one_mul]
    rw [e]
    exact P.plus.mul_mem (P.plus.pow_mem
      (P.mem_plus_of_isTopologicallyNilpotent P.parameter_nilpotent) d) hz
  obtain ⟨y, hy⟩ := h a fun m n hmn ↦ by
    have := P.plus.sub_mem (ha m) (hcm hmn (ha n))
    rw [← mul_sub, sub_sub_sub_cancel_left, hc, ← map_sub, ← map_mul] at this
    exact L.toCompletion_mem_plus.1 this
  refine ⟨y, (sub_eq_zero.1 (P.eq_zero_of_forall_pow P.parameter_nilpotent fun n ↦ ?_)).symm⟩
  have := P.plus.sub_mem (ha n) (L.toCompletion_mem_plus.2 (hy n))
  rw [map_mul, ← hc, map_sub, ← mul_sub, sub_sub_sub_cancel_right] at this
  exact this

-- A ring map from `D` to a complete uniform Tate pair that sends `plus` to the plus ring and the
-- unit to a topologically nilpotent element extends uniquely to the completion.
/-- Maps respecting `plus`, topologically nilpotent at `unit`, extend uniquely to `completion`. -/
public theorem existsUnique_ringMap (C : HuberPair) (f : D →+* C.ring)
    (hf : ∀ x ∈ L.plus, f x ∈ C.plus) (hu : IsTopologicallyNilpotent (f L.unit)) :
    ∃! g : RingMap L.completion C, g.hom.comp L.toCompletion = f :=
  let _ := L.uniformSpace
  have := L.isTopologicalRing
  have := L.isUniformAddGroup
  L.exists_unique_lift L.hasBasis_nhds_zero C f hf hu

/-- A valuation with `plus ≤ 1` and `unit ^ n → 0` extends to a point of the completion. -/
public theorem exists_space (v : ValuativeRel D) (h₁ : ∀ a ∈ L.plus, v.vle a 1)
    (h₂ : ∀ b, ¬v.vle b 0 → ∃ n : ℕ, ¬v.vle b ((L.unit : D) ^ n)) :
    ∃ w : L.completion.Space, comap L.toCompletion w.1 = ⟨v⟩ :=
  let _ := L.uniformSpace
  have := L.isTopologicalRing
  have := L.isUniformAddGroup
  L.exists_extension L.hasBasis_nhds_zero v h₁ h₂

/-- Restriction to `D` embeds the points of the completion in the valuation spectrum of `D`. -/
public theorem isEmbedding_comap :
    IsEmbedding fun w : L.completion.Space ↦ comap L.toCompletion w.1 :=
  let _ := L.uniformSpace
  have := L.isTopologicalRing
  have := L.isUniformAddGroup
  (L.isInducing_comap L.hasBasis_nhds_zero).isEmbedding

/-- The completion of a ring of characteristic `p` in which the inverse of the unit does not lie in
`plus` has characteristic `p`. -/
private theorem charP_completion (h : (↑L.unit⁻¹ : D) ∉ L.plus) (p : ℕ) [Fact p.Prime]
    [CharP D p] : CharP L.completion.ring p :=
  let _ := L.uniformSpace
  have := L.isTopologicalRing
  have := L.isUniformAddGroup
  L.charP L.hasBasis_nhds_zero h p

/-- Every element of the completion of a perfect ring of characteristic `p` is a `p`th power. -/
private theorem surjective_pow_completion (p : ℕ) [Fact p.Prime] [CharP D p] [PerfectRing D p] :
    Function.Surjective fun x : L.completion.ring ↦ x ^ p :=
  let _ := L.uniformSpace
  have := L.isTopologicalRing
  have := L.isUniformAddGroup
  L.surjective_pow L.hasBasis_nhds_zero p

/-- The completion of a perfect ring of characteristic `p` in which the inverse of the unit does not
lie in `plus`, as an affine perfectoid. -/
@[expose] public def perfectoid (h : (↑L.unit⁻¹ : D) ∉ L.plus) (p : ℕ) [Fact p.Prime]
    [CharP D p] [PerfectRing D p] : CharPPerfectoidPair p :=
  @HuberPair.toCharPPerfectoidPair L.completion p _ (by exact L.charP_completion h p)
    (by exact L.surjective_pow_completion p)

end TateSubring

end MathlibExt.RingTheory.CompleteHuberPairModels
