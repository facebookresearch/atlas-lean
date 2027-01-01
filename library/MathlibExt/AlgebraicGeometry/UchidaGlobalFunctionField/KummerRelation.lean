/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.NumberTheory.FunctionField
public import MathlibExt.RingTheory.Valuation.InertiaSubgroupIn
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.EffectiveDivisors

/-!
# A Kummer relation between two separable closures

Internal step of the reconstruction in Uchida's theorem. Let `K₁'/K₁` and `K₂'/K₂` be field
extensions and `ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)` an isomorphism. The structure `IsKummerRel` lists
the properties of a relation between `K₁'` and `K₂'` used in the reconstruction. In prime
characteristic `p`, such a relation gives a ring isomorphism `σ : K₂' ≃+* K₁'` with
`σ (ϕ g y) = g (σ y)`, provided that some power `x ↦ x ^ p ^ N` brings every element of `K₁'`, and
some power `y ↦ y ^ p ^ M` every element of `K₂'`, into the elements that are zero or related to
some element, and that `K₂'` is generated as a field by its `p`-th powers and one element.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

variable {K₁ K₂ K₁' K₂' : Type*} [Field K₁] [Field K₂] [Field K₁'] [Field K₂']
    [Algebra K₁ K₁'] [Algebra K₂ K₂']

/-- The properties of matching Kummer classes from which a field isomorphism is recovered: `R`
relates only nonzero elements, each to at most one element on either side; it relates `1` to `1`, is
compatible with products, with the Galois actions through `ϕ` and with adding `1` whenever both
partners exist, in either direction, and descends along `p`-th powers; and for every nonzero element
of either field some `p ^ N`-th power is related to an element of the other. -/
structure IsKummerRel (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)) (p : ℕ) (R : K₁' → K₂' → Prop) : Prop where
  ne_zero : ∀ x y, R x y → x ≠ 0
  ne_zero' : ∀ x y, R x y → y ≠ 0
  uniq : ∀ x y y', R x y → R x y' → y = y'
  inj : ∀ x x' y, R x y → R x' y → x = x'
  mul : ∀ x x' y y', R x y → R x' y' → R (x * x') (y * y')
  proot : ∀ x y, R (x ^ p) (y ^ p) → R x y
  equiv : ∀ (g : Gal(K₁'/K₁)) x y, R x y → R (g x) (ϕ g y)
  one : R 1 1
  exists_right : ∀ x : K₁', x ≠ 0 → ∃ (N : ℕ) (y : K₂'), R (x ^ p ^ N) y
  exists_left : ∀ y : K₂', y ≠ 0 → ∃ (N : ℕ) (x : K₁'), R x (y ^ p ^ N)
  add_one : ∀ u y z, R u y → R (1 + u) z → z = 1 + y
  add_one' : ∀ x x' u, R x u → R x' (1 + u) → x' = 1 + x

namespace IsKummerRel

variable {ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)} {p : ℕ} {R : K₁' → K₂' → Prop}

-- A Kummer relation is compatible with powers.
private theorem pow (hR : IsKummerRel ϕ p R) {x : K₁'} {y : K₂'} (h : R x y) (n : ℕ) :
    R (x ^ n) (y ^ n) := by
  induction n with
  | zero => simpa using hR.one
  | succ n ih => simpa [pow_succ] using hR.mul _ _ _ _ ih h

-- A Kummer relation descends along `p ^ N`-th powers.
private theorem of_pow_pow (hR : IsKummerRel ϕ p R) (N : ℕ) {x : K₁'} {y : K₂'}
    (h : R (x ^ p ^ N) (y ^ p ^ N)) : R x y := by
  induction N generalizing x y with
  | zero => simpa using h
  | succ N ih =>
    refine ih (hR.proot _ _ ?_)
    rwa [pow_succ, pow_mul, pow_mul] at h

-- A Kummer relation is compatible with inverses.
private theorem inv (hR : IsKummerRel ϕ p R) {x : K₁'} {y : K₂'} (h : R x y) : R x⁻¹ y⁻¹ := by
  have hx := hR.ne_zero _ _ h
  obtain ⟨N, w, hw⟩ := hR.exists_right x⁻¹ (inv_ne_zero hx)
  have h1 := hR.mul _ _ _ _ (hR.pow h (p ^ N)) hw
  rw [← mul_pow, mul_inv_cancel₀ hx, one_pow] at h1
  have h2 := hR.uniq _ _ _ h1 hR.one
  have hw' : w = y⁻¹ ^ p ^ N := by
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_right h2
  rw [hw'] at hw
  exact hR.of_pow_pow N hw

variable [hp : Fact p.Prime] [CharP K₁' p] [CharP K₂' p]

-- In prime characteristic `p`, a Kummer relation is compatible with sums `u + v ≠ 0`.
private theorem add (hR : IsKummerRel ϕ p R) {u v : K₁'} {y z : K₂'} (hu : R u y) (hv : R v z)
    (huv : u + v ≠ 0) : R (u + v) (y + z) := by
  have hu0 := hR.ne_zero _ _ hu
  have hy0 := hR.ne_zero' _ _ hu
  have hr := hR.mul _ _ _ _ hv (hR.inv hu)
  have e₁ : u * (1 + v * u⁻¹) = u + v := by field_simp
  have e₂ : y * (1 + z * y⁻¹) = y + z := by field_simp
  have h1r : 1 + v * u⁻¹ ≠ 0 := by
    intro h
    apply huv
    rw [← e₁, h, mul_zero]
  have key : R (1 + v * u⁻¹) (1 + z * y⁻¹) := by
    by_cases hs : 1 + z * y⁻¹ = 0
    · exfalso
      obtain ⟨N, w, hw⟩ := hR.exists_right _ h1r
      have hw' := hw
      rw [add_pow_expChar_pow, one_pow] at hw'
      have h3 := hR.add_one _ _ _ (hR.pow hr (p ^ N)) hw'
      rw [← one_pow (p ^ N), ← add_pow_expChar_pow, hs, zero_pow (expChar_pow_pos K₂' p N).ne']
        at h3
      exact hR.ne_zero' _ _ hw h3
    · obtain ⟨N, x', hx'⟩ := hR.exists_left _ hs
      have hx'' := hx'
      rw [add_pow_expChar_pow, one_pow] at hx''
      have h3 := hR.add_one' _ _ _ (hR.pow hr (p ^ N)) hx''
      rw [h3, ← one_pow (p ^ N), ← add_pow_expChar_pow] at hx''
      rw [h3, ← one_pow (p ^ N), ← add_pow_expChar_pow] at hx'
      exact hR.of_pow_pow N hx'
  have := hR.mul _ _ _ _ hu key
  rwa [e₁, e₂] at this

-- In prime characteristic `p`, the element `-1` has a partner.
private theorem neg_one (hR : IsKummerRel ϕ p R) : ∃ w, R (-1) w := by
  obtain ⟨N, w, hw⟩ := hR.exists_right (-1 : K₁') (neg_ne_zero.mpr one_ne_zero)
  refine ⟨w, ?_⟩
  rcases hp.out.eq_two_or_odd' with rfl | hodd
  · rw [CharTwo.neg_eq (1 : K₁'), one_pow] at hw
    rwa [CharTwo.neg_eq (1 : K₁')]
  · rwa [(hodd.pow).neg_one_pow] at hw

-- In prime characteristic `p`, partners of elements summing to zero sum to zero.
private theorem add_eq_zero (hR : IsKummerRel ϕ p R) {u v : K₁'} {y z : K₂'} (hu : R u y)
    (hv : R v z)
    (huv : u + v = 0) : y + z = 0 := by
  have hu0 := hR.ne_zero _ _ hu
  have hy0 := hR.ne_zero' _ _ hu
  obtain ⟨w, hw⟩ := hR.neg_one
  have hv' : v = -1 * u := by linear_combination huv
  have h := hR.mul _ _ _ _ hw hu
  rw [← hv'] at h
  have hz : z = w * y := hR.uniq _ _ _ hv h
  have hw2 := hR.uniq _ _ _ (by simpa using hR.mul _ _ _ _ hw hw) hR.one
  rcases mul_self_eq_one_iff.mp hw2 with h1 | h1
  · rw [h1] at hw
    have h11 : (-1 : K₁') = 1 := hR.inj _ _ _ hw hR.one
    have hp2 : p = 2 := by
      have h2 : ((2 : ℕ) : K₁') = 0 := by push_cast; linear_combination -h11
      rw [CharP.cast_eq_zero_iff K₁' p] at h2
      exact (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h2
    subst hp2
    rw [hz, h1, one_mul, CharTwo.add_self_eq_zero]
  · rw [hz, h1]
    ring

/-- For a prime `p` and fields of characteristic `p`, the elements of `K₁'` that are zero or related
to some element of `K₂'` form a subfield of `K₁'`. -/
def domain (hR : IsKummerRel ϕ p R) : Subfield K₁' where
  carrier := {x | x = 0 ∨ ∃ y, R x y}
  zero_mem' := Or.inl rfl
  one_mem' := Or.inr ⟨1, hR.one⟩
  mul_mem' := by
    rintro a b (rfl | ⟨y, hy⟩) (rfl | ⟨z, hz⟩)
    · simp
    · simp
    · simp
    · exact Or.inr ⟨y * z, hR.mul _ _ _ _ hy hz⟩
  add_mem' := by
    rintro a b (rfl | ⟨y, hy⟩) (rfl | ⟨z, hz⟩)
    · simp
    · simpa using Or.inr ⟨z, hz⟩
    · simpa using Or.inr ⟨y, hy⟩
    · by_cases hab : a + b = 0
      · exact Or.inl hab
      · exact Or.inr ⟨y + z, hR.add hy hz hab⟩
  neg_mem' := by
    rintro a (rfl | ⟨y, hy⟩)
    · simp
    · obtain ⟨w, hw⟩ := hR.neg_one
      exact Or.inr ⟨w * y, by simpa using hR.mul _ _ _ _ hw hy⟩
  inv_mem' := by
    rintro a (rfl | ⟨y, hy⟩)
    · simp
    · exact Or.inr ⟨y⁻¹, hR.inv hy⟩

omit hp [CharP K₁' p] [CharP K₂' p] in
-- The converse relation for the inverse isomorphism.
theorem symm (hR : IsKummerRel ϕ p R) : IsKummerRel ϕ.symm p (fun y x => R x y) where
  ne_zero _ _ h := hR.ne_zero' _ _ h
  ne_zero' _ _ h := hR.ne_zero _ _ h
  uniq _ _ _ h h' := hR.inj _ _ _ h h'
  inj _ _ _ h h' := hR.uniq _ _ _ h h'
  mul _ _ _ _ h h' := hR.mul _ _ _ _ h h'
  proot _ _ h := hR.proot _ _ h
  equiv g y x h := by simpa using hR.equiv (ϕ.symm g) x y h
  one := hR.one
  exists_right y hy := hR.exists_left y hy
  exists_left x hx := hR.exists_right x hx
  add_one _ _ _ h h' := hR.add_one' _ _ _ h h'
  add_one' _ _ _ h h' := hR.add_one _ _ _ h h'

section Twist

variable (hR : IsKummerRel ϕ p R) {N : ℕ} (hN : ∀ x : K₁', x ^ p ^ N ∈ hR.domain)
include hN

-- If every `x ^ p ^ N` lies in the domain, `x ^ p ^ N` has a partner for every nonzero `x`.
private theorem exists_of_mem {x : K₁'} (hx : x ≠ 0) : ∃ y, R (x ^ p ^ N) y :=
  (show _ ∨ _ from hN x).resolve_left (pow_ne_zero _ hx)

open scoped Classical in
-- The function sending a nonzero `x` to the partner of `x ^ p ^ N`, and `0` to `0`.
private noncomputable def twistFun (x : K₁') : K₂' :=
  if hx : x = 0 then 0 else (exists_of_mem hR hN hx).choose

-- The function `twistFun` sends `0` to `0`.
private theorem twistFun_zero : twistFun hR hN 0 = 0 := by simp [twistFun]

private theorem twistFun_spec {x : K₁'} (hx : x ≠ 0) : R (x ^ p ^ N) (twistFun hR hN x) := by
  simp only [twistFun, hx, ↓reduceDIte]
  exact (exists_of_mem hR hN hx).choose_spec

private theorem twistFun_eq {x : K₁'} {y : K₂'} (hx : x ≠ 0) (h : R (x ^ p ^ N) y) :
    twistFun hR hN x = y :=
  hR.uniq _ _ _ (twistFun_spec hR hN hx) h

-- In prime characteristic `p`, the function `twistFun` as a ring homomorphism.
private noncomputable def twist : K₁' →+* K₂' where
  toFun := twistFun hR hN
  map_one' := twistFun_eq hR hN one_ne_zero (by rw [one_pow]; exact hR.one)
  map_mul' x y := by
    by_cases hx : x = 0
    · rw [hx, zero_mul, twistFun_zero, zero_mul]
    by_cases hy : y = 0
    · rw [hy, mul_zero, twistFun_zero, mul_zero]
    refine twistFun_eq hR hN (mul_ne_zero hx hy) ?_
    rw [mul_pow]
    exact hR.mul _ _ _ _ (twistFun_spec hR hN hx) (twistFun_spec hR hN hy)
  map_zero' := twistFun_zero hR hN
  map_add' x y := by
    by_cases hx : x = 0
    · rw [hx, zero_add, twistFun_zero, zero_add]
    by_cases hy : y = 0
    · rw [hy, add_zero, twistFun_zero, add_zero]
    have e : (x + y) ^ p ^ N = x ^ p ^ N + y ^ p ^ N := add_pow_expChar_pow x y p N
    by_cases hxy : x + y = 0
    · rw [hxy, twistFun_zero]
      refine (hR.add_eq_zero (twistFun_spec hR hN hx) (twistFun_spec hR hN hy) ?_).symm
      rw [← e, hxy, zero_pow (pow_ne_zero _ hp.out.ne_zero)]
    · refine twistFun_eq hR hN hxy ?_
      rw [e]
      refine hR.add (twistFun_spec hR hN hx) (twistFun_spec hR hN hy) ?_
      rw [← e]
      exact pow_ne_zero _ hxy

private theorem twist_spec {x : K₁'} (hx : x ≠ 0) : R (x ^ p ^ N) (twist hR hN x) :=
  twistFun_spec hR hN hx

-- The twist is equivariant for `ϕ`.
private theorem twist_apply_smul (g : Gal(K₁'/K₁)) (x : K₁') :
    twist hR hN (g x) = ϕ g (twist hR hN x) := by
  by_cases hx : x = 0
  · simp [hx]
  have hgx : g x ≠ 0 := by simpa using hx
  refine hR.uniq _ _ _ (twist_spec hR hN hgx) ?_
  rw [← map_pow]
  exact hR.equiv g _ _ (twist_spec hR hN hx)

-- If every `y ^ p ^ M` lies in the domain of the inverse relation, every `y ^ p ^ (N + M)` is a
-- value of the twist.
private theorem pow_mem_range_twist {M : ℕ} (hM : ∀ y : K₂', y ^ p ^ M ∈ hR.symm.domain) (y : K₂') :
    ∃ x, twist hR hN x = y ^ p ^ (N + M) := by
  by_cases hy : y = 0
  · exact ⟨0, by rw [hy, map_zero, zero_pow (pow_ne_zero _ hp.out.ne_zero)]⟩
  obtain ⟨x, hx⟩ := (show _ ∨ _ from hM y).resolve_left (pow_ne_zero _ hy)
  have hx0 := hR.ne_zero _ _ hx
  refine ⟨x, hR.uniq _ _ _ (twist_spec hR hN hx0) ?_⟩
  rw [pow_add, mul_comm, pow_mul]
  exact hR.pow hx (p ^ N)

end Twist

end IsKummerRel

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

-- In prime characteristic `p`, if `K` is the only subfield containing all `p`-th powers and some
-- fixed element, every subfield containing all `p`-th powers is either `K` or consists of `p`-th
-- powers.
private theorem eq_top_or_forall_pow_of_pow_mem
    (ht : ∃ t : K, ∀ S : Subfield K, (∀ x, x ^ p ∈ S) → t ∈ S → S = ⊤)
    (S : Subfield K) (hS : ∀ x, x ^ p ∈ S) : S = ⊤ ∨ ∀ x ∈ S, ∃ w, w ^ p = x := by
  classical
  obtain ⟨t, ht⟩ := ht
  by_cases htS : t ∈ S
  · exact Or.inl (ht S hS htS)
  right
  intro s hs
  by_contra hns
  push Not at hns
  apply htS
  let E : Subfield K := (frobenius K p).fieldRange
  have hmemE : ∀ x : K, x ^ p ∈ E := fun x => ⟨x, rfl⟩
  have hsE : s ∉ E := fun ⟨w, hw⟩ => hns w hw
  have hmonic : ∀ a : E, (Polynomial.X ^ p - Polynomial.C a).Monic := fun a =>
    Polynomial.monic_X_pow_sub_C a hp.out.ne_zero
  have hroot : ∀ x : K,
      Polynomial.aeval x (Polynomial.X ^ p - Polynomial.C (⟨x ^ p, hmemE x⟩ : E)) = 0 :=
    fun x => by
      simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      exact sub_self _
  have hti : IsIntegral E t := ⟨_, hmonic _, hroot t⟩
  have hsi : IsIntegral E s := ⟨_, hmonic _, hroot s⟩
  have htop : IntermediateField.adjoin E {t} = ⊤ := by
    have h := ht (IntermediateField.adjoin E {t}).toSubfield
      (fun x => (IntermediateField.adjoin E {t}).algebraMap_mem (⟨x ^ p, hmemE x⟩ : E))
      (IntermediateField.subset_adjoin E {t} rfl)
    rw [eq_top_iff]
    intro x _
    have : x ∈ (IntermediateField.adjoin E {t}).toSubfield := h ▸ Subfield.mem_top x
    exact this
  have hfin : FiniteDimensional E K := by
    have := IntermediateField.adjoin.finiteDimensional hti
    rw [htop] at this
    exact Module.Finite.equiv IntermediateField.topEquiv.toLinearEquiv
  have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C (⟨s ^ p, hmemE s⟩ : E)) := by
    refine irreducible_X_pow_sub_C_of_prime hp.out fun b hb => hsE ?_
    have hb' : (b : K) ^ p = s ^ p := congrArg Subtype.val hb
    rw [← frobenius_def, ← frobenius_def] at hb'
    rw [← frobenius_inj K p hb']
    exact b.2
  have hmin := minpoly.eq_of_irreducible_of_monic hirr (hroot s) (hmonic _)
  have hds : Module.finrank E (IntermediateField.adjoin E {s}) = p := by
    rw [IntermediateField.adjoin.finrank hsi, ← hmin, Polynomial.natDegree_X_pow_sub_C]
  have hdt : Module.finrank E (IntermediateField.adjoin E {t}) ≤ p := by
    rw [IntermediateField.adjoin.finrank hti]
    have h := minpoly.min E t (hmonic (⟨t ^ p, hmemE t⟩ : E)) (hroot t)
    rw [Polynomial.degree_X_pow_sub_C hp.out.pos] at h
    exact Polynomial.natDegree_le_iff_degree_le.mpr h
  have hle : IntermediateField.adjoin E {s} ≤ IntermediateField.adjoin E {t} := by
    rw [htop]
    exact le_top
  have heq : IntermediateField.adjoin E {s} = IntermediateField.adjoin E {t} :=
    IntermediateField.eq_of_le_of_finrank_le hle (by rw [hds]; exact hdt)
  have ht' : t ∈ IntermediateField.adjoin E {s} := heq ▸ IntermediateField.subset_adjoin E {t} rfl
  let S' : IntermediateField E K := S.toIntermediateField fun x => by
    obtain ⟨w, hw⟩ := x.2
    change (x : K) ∈ S
    rw [← hw]
    exact hS w
  exact (IntermediateField.adjoin_simple_le_iff.mpr (show s ∈ S' from hs)) ht'

-- In prime characteristic `p`, if `K` is the only subfield containing all `p`-th powers and some
-- fixed element, every subfield containing all `p ^ L`-th powers is the set of all `p ^ j`-th
-- powers for some `j`.
private theorem exists_forall_mem_iff_pow
    (ht : ∃ t : K, ∀ S : Subfield K, (∀ x, x ^ p ∈ S) → t ∈ S → S = ⊤) (L : ℕ) :
    ∀ S : Subfield K, (∀ x, x ^ p ^ L ∈ S) → ∃ j, ∀ x, x ∈ S ↔ ∃ z, z ^ p ^ j = x := by
  induction L with
  | zero =>
    intro S hS
    exact ⟨0, fun x => ⟨fun _ => ⟨x, by simp⟩, fun _ => by simpa using hS x⟩⟩
  | succ L ih =>
    intro S hS
    let T : Subfield K := S.comap (frobenius K p)
    have hmemT : ∀ x, x ∈ T ↔ x ^ p ∈ S := fun x => by
      simp only [T, Subfield.mem_comap, frobenius_def]
    have hT : ∀ x, x ^ p ^ L ∈ T := fun x => by
      rw [hmemT, ← pow_mul, ← pow_succ]
      exact hS x
    obtain ⟨j, hj⟩ := ih T hT
    have hST : ∀ x ∈ S, x ∈ T := fun x hx => (hmemT x).mpr (pow_mem hx p)
    let S' : Subfield K := S.comap (iterateFrobenius K p j)
    have hmemS' : ∀ z, z ∈ S' ↔ z ^ p ^ j ∈ S := fun z => by
      simp only [S', Subfield.mem_comap, iterateFrobenius_def]
    have hS' : ∀ w, w ^ p ∈ S' := fun w => by
      rw [hmemS', ← pow_mul, mul_comm, pow_mul]
      exact (hmemT _).mp ((hj _).mpr ⟨w, rfl⟩)
    rcases eq_top_or_forall_pow_of_pow_mem ht S' hS' with htop | hpow
    · refine ⟨j, fun x => ⟨fun hx => (hj x).mp (hST x hx), ?_⟩⟩
      rintro ⟨z, rfl⟩
      exact (hmemS' z).mp (htop ▸ Subfield.mem_top z)
    · refine ⟨j + 1, fun x => ⟨fun hx => ?_, ?_⟩⟩
      · obtain ⟨z, rfl⟩ := (hj x).mp (hST x hx)
        obtain ⟨w, rfl⟩ := hpow z ((hmemS' z).mpr hx)
        exact ⟨w, by rw [← pow_mul, ← pow_succ']⟩
      · rintro ⟨z, rfl⟩
        rw [pow_succ', pow_mul]
        exact (hmemS' (z ^ p)).mp (hS' z)

namespace IsKummerRel

variable {ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)} {R : K₁' → K₂' → Prop} [CharP K₁' p] [CharP K₂' p]

-- In prime characteristic `p`, a relation with the properties `IsKummerRel` gives an equivariant
-- ring isomorphism when uniform Frobenius twists `hN` and `hM` bring every element into its domains
-- and one element generates `K₂'` over the `p`-th powers.
theorem exists_ringEquiv (hR : IsKummerRel ϕ p R) {N M : ℕ}
    (hN : ∀ x : K₁', x ^ p ^ N ∈ hR.domain) (hM : ∀ y : K₂', y ^ p ^ M ∈ hR.symm.domain)
    (ht : ∃ t : K₂', ∀ S : Subfield K₂', (∀ x, x ^ p ∈ S) → t ∈ S → S = ⊤) :
    ∃ σ : K₂' ≃+* K₁', ∀ (g : Gal(K₁'/K₁)) (y : K₂'), σ (ϕ g y) = g (σ y) := by
  set τ := twist hR hN
  obtain ⟨j, hj⟩ := exists_forall_mem_iff_pow ht (N + M) τ.fieldRange fun y => by
    obtain ⟨x, hx⟩ := hR.pow_mem_range_twist hN hM y
    exact ⟨x, hx⟩
  have hex : ∀ x, ∃ z, z ^ p ^ j = τ x := fun x => (hj _).mp ⟨x, rfl⟩
  choose σ' hσ' using hex
  have hinj : Function.Injective fun z : K₂' => z ^ p ^ j := by
    intro a b h
    apply (iterateFrobenius K₂' p j).injective
    simpa only [iterateFrobenius_def] using h
  let f : K₁' →+* K₂' :=
    { toFun := σ'
      map_one' := hinj (by simp only [hσ', map_one, one_pow])
      map_mul' := fun x y => hinj (by simp only [hσ', map_mul, mul_pow])
      map_zero' := hinj (by
        simp only [hσ', map_zero, zero_pow (pow_ne_zero _ hp.out.ne_zero)])
      map_add' := fun x y => hinj (by
        simp only [hσ', map_add, add_pow_expChar_pow (σ' x) (σ' y) p j]) }
  have hsurj : Function.Surjective f := by
    intro w
    obtain ⟨x, hx⟩ := (hj (w ^ p ^ j)).mpr ⟨w, rfl⟩
    exact ⟨x, hinj (by simp only [f, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, hσ', hx])⟩
  have hequiv : ∀ (g : Gal(K₁'/K₁)) x, f (g x) = ϕ g (f x) := fun g x => hinj (by
    simp only [f, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, hσ']
    rw [← map_pow, hσ']
    exact twist_apply_smul hR hN g x)
  let e := RingEquiv.ofBijective f ⟨f.injective, hsurj⟩
  refine ⟨e.symm, fun g y => e.injective ?_⟩
  rw [RingEquiv.apply_symm_apply]
  change _ = f (g (e.symm y))
  rw [hequiv]
  change _ = ϕ g (e (e.symm y))
  rw [RingEquiv.apply_symm_apply]

end IsKummerRel

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
