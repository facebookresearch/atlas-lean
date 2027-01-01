/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PGroup
public import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.TwistNorm
import Mathlib.Algebra.Central.Matrix
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Matrix
import MathlibExt.Algebra.CentralSimpleAlgebraDimensionSquare
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.CommutantDimension
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.CrossedProduct
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.PrimitiveAction
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.PrimitiveConfiguration

/-!
# Components of the algebra spanned by a finite matrix group

Let `D` be a finite-dimensional central division algebra over a field `K` of characteristic zero
with `[D : K] = m ^ 2`, let `p` be a prime and `p ^ j ∣ m`. Let `ρ` be a homomorphism from a finite
group `G` to the invertible `k × k` matrices over `D`, such that the matrices that commute with its
image form an algebra of dimension prime to `p` over `K`.

* There are a finite extension `Z` of `K` of degree prime to `p`, a finite-dimensional central
  division algebra `E` over `Z` with `[E : Z] = i ^ 2` and `p ^ j ∣ i`, and a homomorphism from `G`
  to the invertible `n × n` matrices over `E`, `1 ≤ n ≤ k`, whose image spans `M_n(E)` over `Z`
  (`component_transfer`).
* Suppose that `G` has a commutative normal subgroup `C` such that every element of `G` has a power
  with exponent a power of `p` in `C`. Then there are a finite group `U` of invertible `r × r`
  matrices over `D`, `1 ≤ r ≤ k`, a normal subgroup `A` of `U` that contains its centralizer, and a
  finite Galois extension `L` of `K` in `M_r(D)` whose automorphisms over `K` commute, such that `U`
  normalizes `L`, `A` lies in `L`, the centralizer of `L` has dimension prime to `p` over `L`, and
  `U ⧸ A` is a `p`-group of order at least `p ^ j` (`exists_twisted_corner`).

The algebra spanned by the image of `ρ` over `K` is a product of matrix algebras `M_n(E)`, and its
commutant is the direct sum of the commutants of these factors in the corners that they generate. So
one factor has a commutant there of dimension prime to `p`. By `finrank_centralizer_tensor_mul_eq`,
`[Z : K] ^ 2 * c * i ^ 2 = r ^ 2 * m ^ 2` for this factor, where `Z` is the centre of `E`, `c` is
the dimension of the commutant over `Z` and `r` is a natural number, so `p ^ j ∣ i`.

For the second statement, `exists_primitive_configuration` is applied to the factor. Its field is a
maximal subfield of `M_l(E)`, and `L` is the subfield generated over `K` by the roots of unity in
the image of `A`.
-/

noncomputable section

namespace MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal

open Module
open scoped Matrix

private theorem valuation_step {p z c ι r m j : ℕ} (hp : p.Prime) (hz : ¬ p ∣ z * c)
    (h : z ^ 2 * c * ι ^ 2 = r ^ 2 * m ^ 2) (hj : p ^ j ∣ m) : p ^ j ∣ ι := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hc0 : c ≠ 0 := by rintro rfl; simp at hz
  rcases Nat.eq_zero_or_pos ι with rfl | hι
  · exact dvd_zero _
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp [hz0, hc0, hι.ne'] at h
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp [hz0, hc0, hι.ne'] at h
  have hf := congrArg (fun x => x.factorization p) h
  simp only [Nat.factorization_mul (mul_ne_zero (pow_ne_zero 2 hz0) hc0) (pow_ne_zero 2 hι.ne'),
    Nat.factorization_mul (pow_ne_zero 2 hz0) hc0,
    Nat.factorization_mul (pow_ne_zero 2 hr0) (pow_ne_zero 2 hm0), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hf
  have hzp : z.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h => hz (dvd_mul_of_dvd_left h c)
  have hcp : c.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h => hz (dvd_mul_of_dvd_right h z)
  have hjm := (hp.pow_dvd_iff_le_factorization hm0).mp hj
  rw [hp.pow_dvd_iff_le_factorization hι.ne']
  omega

-- The commutant, inside the corner of `ψ 1`, of the image of a non-unital algebra map into
-- `M_k(D)`.
private def cornerCommutant {K D E : Type} [Field K] [DivisionRing D] [Algebra K D] [Ring E]
    [Algebra K E] {k n : ℕ} (ψ : Matrix (Fin n) (Fin n) E →ₙₐ[K] Matrix (Fin k) (Fin k) D) :
    Submodule K (Matrix (Fin k) (Fin k) D) where
  carrier := {c | ψ 1 * c = c ∧ c * ψ 1 = c ∧ ∀ y, c * ψ y = ψ y * c}
  add_mem' := fun {a b} ha hb => ⟨by rw [mul_add, ha.1, hb.1], by rw [add_mul, ha.2.1, hb.2.1],
    fun y => by rw [add_mul, mul_add, ha.2.2, hb.2.2]⟩
  zero_mem' := ⟨by simp, by simp, fun y => by simp⟩
  smul_mem' := fun c a ha => ⟨by rw [mul_smul_comm, ha.1], by rw [smul_mul_assoc, ha.2.1],
    fun y => by rw [smul_mul_assoc, mul_smul_comm, ha.2.2]⟩

-- The row vectors fixed by right multiplication by `e`.
private def cornerRows {K D : Type} [Field K] [DivisionRing D] [Algebra K D] {k : ℕ}
    (e : Matrix (Fin k) (Fin k) D) : Submodule K (Fin k → D) where
  carrier := {v | v ᵥ* e = v}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.add_vecMul, ha, hb]
  zero_mem' := by simp
  smul_mem' := fun c v hv => by
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.smul_vecMul, hv]

-- The same rows, as a left `D`-subspace.
private def leftRows {D : Type} [DivisionRing D] {k : ℕ} (e : Matrix (Fin k) (Fin k) D) :
    Submodule D (Fin k → D) :=
  LinearMap.ker (e.vecMulLinear - LinearMap.id)

private theorem mem_leftRows {D : Type} [DivisionRing D] {k : ℕ} {e : Matrix (Fin k) (Fin k) D}
    {v : Fin k → D} : v ∈ leftRows e ↔ v ᵥ* e = v := by
  rw [leftRows, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
    Matrix.vecMulLinear_apply]

private theorem finrank_cornerRows {K D : Type} [Field K] [DivisionRing D] [Algebra K D] {k : ℕ}
    (e : Matrix (Fin k) (Fin k) D) :
    finrank K (cornerRows (K := K) e) = finrank D (leftRows e) * finrank K D := by
  have h : (leftRows e).restrictScalars K = cornerRows (K := K) e :=
    Submodule.ext fun _ => mem_leftRows
  rw [← h, mul_comm, Module.finrank_mul_finrank K D (leftRows e)]
  rfl

-- A finite-dimensional division algebra is central over its centre, a finite extension of `K`.
private theorem exists_center_field {K E : Type} [Field K] [DivisionRing E] [Algebra K E]
    [Module.Finite K E] :
    ∃ (Z : Type) (_ : Field Z) (_ : Algebra K Z) (_ : Module.Finite K Z) (_ : Algebra Z E)
      (_ : IsScalarTower K Z E) (_ : Module.Finite Z E), Algebra.IsCentral Z E := by
  let Z := Subring.center E
  let fK : K →+* Z := (algebraMap K E).codRestrict Z fun c =>
    Subring.mem_center_iff.mpr fun x => (Algebra.commutes c x).symm
  let hKZ : Algebra K Z := fK.toAlgebra
  let hZE : Algebra Z E := RingHom.toAlgebra' Z.subtype fun z x =>
    (Subring.mem_center_iff.mp z.2 x).symm
  have hT : IsScalarTower K Z E := IsScalarTower.of_algebraMap_eq fun c => rfl
  have hinj : Function.Injective (IsScalarTower.toAlgHom K Z E) := Subtype.val_injective
  have hfin : Module.Finite K Z :=
    Module.Finite.of_injective (IsScalarTower.toAlgHom K Z E).toLinearMap hinj
  refine ⟨Z, inferInstance, hKZ, hfin, hZE, hT, Module.Finite.of_restrictScalars_finite K Z E,
    ⟨fun {x} hx => ?_⟩⟩
  exact Algebra.mem_bot.mpr ⟨⟨x, Subring.mem_center_iff.mpr fun y =>
    (Subalgebra.mem_center_iff.mp hx y)⟩, rfl⟩

-- A simple component of the span of `ρ` whose corner commutant has dimension prime to `p`, as
-- matrices over a finite-dimensional division algebra.
private theorem exists_good_block {K D G : Type} [Field K] [CharZero K] [DivisionRing D]
    [Algebra K D] [Module.Finite K D] [Group G] [Finite G] {k p : ℕ}
    (ρ : G →* (Matrix (Fin k) (Fin k) D)ˣ)
    (hdim : ¬ p ∣ finrank K (Subalgebra.centralizer K (Set.range fun g : G => (ρ g).val))) :
    ∃ (E : Type) (_ : DivisionRing E) (_ : Algebra K E) (_ : Module.Finite K E) (n : ℕ)
      (_ : NeZero n) (ψ : Matrix (Fin n) (Fin n) E →ₙₐ[K] Matrix (Fin k) (Fin k) D)
      (π : G →* (Matrix (Fin n) (Fin n) E)ˣ),
      Function.Injective ψ ∧ ¬ p ∣ finrank K (cornerCommutant ψ) ∧
      (∀ g, ψ (π g).val = ψ 1 * (ρ g).val) ∧
      ∀ W : Submodule K (Matrix (Fin n) (Fin n) E), (∀ g, (π g).val ∈ W) → ∀ x, x ∈ W := by
  classical
  let A := Matrix (Fin k) (Fin k) D
  let F : MonoidAlgebra K G →ₐ[K] A := MonoidAlgebra.lift K A G ((Units.coeHom A).comp ρ)
  have hFof (g : G) : F (MonoidAlgebra.of K G g) = (ρ g : A) := MonoidAlgebra.lift_of _ _
  let B := F.range
  have hF : Function.Surjective F.rangeRestrict := F.rangeRestrict_surjective
  have : NeZero (Nat.card G : K) := ⟨by exact_mod_cast (Nat.card_pos (α := G)).ne'⟩
  have : IsSemisimpleRing B := RingHom.isSemisimpleRing_of_surjective F.rangeRestrict.toRingHom hF
  have : Module.Finite K B := Module.Finite.of_surjective F.rangeRestrict.toLinearMap hF
  obtain ⟨s, E, n, hE, hEK, hEf, hn, ⟨φ⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite K B
  let M (i : Fin s) := Matrix (Fin (n i)) (Fin (n i)) (E i)
  let ψ (i : Fin s) : M i →ₙₐ[K] A :=
    { toFun := fun x => (φ.symm (Pi.single i x) : A)
      map_smul' := fun c x => by simp [Pi.single_smul]
      map_zero' := by simp
      map_add' := fun x y => by simp [Pi.single_add]
      map_mul' := fun x y => by simp [Pi.single_mul] }
  have hψ (i : Fin s) (x : M i) : ψ i x = (φ.symm (Pi.single i x) : A) := rfl
  have hψinj (i : Fin s) : Function.Injective (ψ i) := fun x y h =>
    Pi.single_injective i (φ.symm.injective (Subtype.ext h))
  have hsingle_mul (i : Fin s) (f : ∀ j, M j) : Pi.single i 1 * f = Pi.single i (f i) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have hψψ (i j : Fin s) (x : M i) (y : M j) (h : i ≠ j) : ψ i x * ψ j y = 0 := by
    rw [hψ, hψ, ← Subalgebra.coe_mul, ← map_mul]
    have : (Pi.single i x : ∀ l, M l) * Pi.single j y = 0 := by
      funext l
      by_cases hl : l = i
      · subst hl; simp [h]
      · simp [hl]
    rw [this, map_zero]
    rfl
  have hsum1 : ∑ i, ψ i 1 = 1 := by
    change ∑ i, B.val (φ.symm (Pi.single i 1)) = 1
    rw [← map_sum, ← map_sum, Finset.univ_sum_single]
    rw [show (fun i => (1 : M i)) = 1 from rfl, map_one, map_one]
  let ρB : G →* B := F.rangeRestrict.toMonoidHom.comp (MonoidAlgebra.of K G)
  have hρB (g : G) : ((ρB g : B) : A) = (ρ g : A) := hFof g
  have hdecomp (b : B) : (b : A) = ∑ i, ψ i (φ b i) := by
    change B.val b = ∑ i, B.val (φ.symm (Pi.single i (φ b i)))
    rw [← map_sum, ← map_sum, Finset.univ_sum_single, AlgEquiv.symm_apply_apply]
  let Cρ := Subalgebra.centralizer K (Set.range fun g : G => (ρ g).val)
  have hcB (c : Cρ) (b : B) : (c : A) * b = b * c := by
    obtain ⟨a, rfl⟩ := hF b
    change (c : A) * F a = F a * c
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      rw [hFof]
      exact ((Subalgebra.mem_centralizer_iff K).mp c.2 _ ⟨g, rfl⟩).symm
    | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
    | smul r x hx => simp only [map_smul, mul_smul_comm, smul_mul_assoc, hx]
  have hcψ (c : Cρ) (i : Fin s) (y : M i) : (c : A) * ψ i y = ψ i y * c :=
    hcB c (φ.symm (Pi.single i y))
  have hψ1 (i : Fin s) (y : M i) : ψ i 1 * ψ i y = ψ i y := by rw [← map_mul, one_mul]
  have hψ1' (i : Fin s) (y : M i) : ψ i y * ψ i 1 = ψ i y := by rw [← map_mul, mul_one]
  have hL (i j : Fin s) (x : M j) (t : cornerCommutant (ψ i)) (h : i ≠ j) :
      ψ j x * (t : A) = 0 := by
    rw [← t.2.1, ← mul_assoc, hψψ j i x 1 (Ne.symm h), zero_mul]
  have hR (i j : Fin s) (x : M j) (t : cornerCommutant (ψ i)) (h : i ≠ j) :
      (t : A) * ψ j x = 0 := by
    rw [← t.2.2.1, mul_assoc, hψψ i j 1 x h, mul_zero]
  let Θ : Cρ ≃ₗ[K] (∀ i, cornerCommutant (ψ i)) :=
    { toFun := fun c i => ⟨ψ i 1 * c, by
        refine ⟨by rw [← mul_assoc, hψ1], by rw [mul_assoc, hcψ c i 1, ← mul_assoc, hψ1],
          fun y => ?_⟩
        rw [mul_assoc, hcψ c i y, ← mul_assoc, hψ1, ← mul_assoc, hψ1']⟩
      map_add' := fun c c' => by
        funext i
        apply Subtype.ext
        change ψ i 1 * ((c : A) + c') = ψ i 1 * c + ψ i 1 * c'
        rw [mul_add]
      map_smul' := fun a c => by
        funext i
        apply Subtype.ext
        change ψ i 1 * (a • (c : A)) = a • (ψ i 1 * c)
        rw [mul_smul_comm]
      invFun := fun t => ⟨∑ i, (t i : A), by
        rw [Subalgebra.mem_centralizer_iff K]
        rintro _ ⟨g, rfl⟩
        change (ρ g : A) * _ = _ * (ρ g : A)
        have hl : (∑ j, ψ j (φ (ρB g) j)) * ∑ i, (t i : A) =
            ∑ j, ψ j (φ (ρB g) j) * (t j : A) := by
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · intro i _ hij
            exact hL i j _ (t i) hij
          · simp
        have hr : (∑ i, (t i : A)) * ∑ j, ψ j (φ (ρB g) j) =
            ∑ j, ψ j (φ (ρB g) j) * (t j : A) := by
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · exact (t i).2.2.2 _
          · intro j _ hji
            exact hR i j _ (t i) (Ne.symm hji)
          · simp
        rw [← hρB, hdecomp, hl, hr]⟩
      left_inv := fun c => by
        apply Subtype.ext
        change ∑ i, ψ i 1 * (c : A) = c
        rw [← Finset.sum_mul, hsum1, one_mul]
      right_inv := fun t => by
        funext i
        apply Subtype.ext
        change ψ i 1 * ∑ j, (t j : A) = t i
        rw [Finset.mul_sum, Finset.sum_eq_single i]
        · exact (t i).2.1
        · intro j _ hj
          exact hL j i 1 (t j) hj
        · simp }
  have hdimsum : finrank K Cρ = ∑ i, finrank K (cornerCommutant (ψ i)) := by
    rw [Θ.finrank_eq, Module.finrank_pi_fintype]
  obtain ⟨i, hi⟩ : ∃ i, ¬ p ∣ finrank K (cornerCommutant (ψ i)) := by
    by_contra! h
    exact hdim (hdimsum ▸ Finset.dvd_sum fun i _ => h i)
  let π : G →* (M i)ˣ :=
    ((Pi.evalMonoidHom (fun j => M j) i).comp (φ.toMonoidHom.comp ρB)).toHomUnits
  have hπ (g : G) : ((π g : (M i)ˣ) : M i) = φ (ρB g) i := rfl
  refine ⟨E i, hE i, hEK i, hEf i, n i, hn i, ψ i, π, hψinj i, hi, fun g => ?_, fun W hW x => ?_⟩
  · rw [hπ, hψ, hψ, ← hρB, ← Subalgebra.coe_mul]
    congr 1
    apply φ.injective
    rw [AlgEquiv.apply_symm_apply, map_mul, AlgEquiv.apply_symm_apply, hsingle_mul]
  · have hall (a : MonoidAlgebra K G) : φ (F.rangeRestrict a) i ∈ W := by
      induction a using MonoidAlgebra.induction_on with
      | of g => exact hW g
      | add a b ha hb => rw [map_add, map_add, Pi.add_apply]; exact W.add_mem ha hb
      | smul r a ha => rw [map_smul, map_smul, Pi.smul_apply]; exact W.smul_mem r ha
    obtain ⟨a, ha⟩ := hF (φ.symm (Pi.single i x))
    have := hall a
    rwa [ha, AlgEquiv.apply_symm_apply, Pi.single_eq_same] at this

-- A simple component of the span of `ρ` whose commutant has dimension prime to `p`, as matrices
-- over a central division algebra `E` over a finite extension `Z` of `K`.
private theorem exists_good_component {K D G : Type} [Field K] [CharZero K] [DivisionRing D]
    [Algebra K D] [Module.Finite K D] [Group G] [Finite G] {k p : ℕ}
    (ρ : G →* (Matrix (Fin k) (Fin k) D)ˣ)
    (hdim : ¬ p ∣ finrank K (Subalgebra.centralizer K (Set.range fun g : G => (ρ g).val))) :
    ∃ (Z : Type) (_ : Field Z) (_ : Algebra K Z) (_ : Module.Finite K Z)
      (E : Type) (_ : DivisionRing E) (_ : Algebra Z E) (_ : Algebra K E)
      (_ : IsScalarTower K Z E) (_ : Module.Finite Z E) (_ : Algebra.IsCentral Z E) (n : ℕ)
      (_ : NeZero n) (ψ : Matrix (Fin n) (Fin n) E →ₙₐ[K] Matrix (Fin k) (Fin k) D)
      (π : G →* (Matrix (Fin n) (Fin n) E)ˣ),
      Function.Injective ψ ∧ ¬ p ∣ finrank K (cornerCommutant ψ) ∧
      (∀ g, ψ (π g).val = ψ 1 * (ρ g).val) ∧
      ∀ W : Submodule K (Matrix (Fin n) (Fin n) E), (∀ g, (π g).val ∈ W) → ∀ x, x ∈ W := by
  obtain ⟨E, _, _, _, n, _, ψ, π, h1, h2, h3, h4⟩ := exists_good_block ρ hdim
  obtain ⟨Z, _, _, _, _, _, _, _⟩ := exists_center_field (K := K) (E := E)
  exact ⟨Z, inferInstance, inferInstance, inferInstance, E, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, n, inferInstance, ψ, π, h1, h2, h3,
    h4⟩

-- Double centralizer dimension formula for a component in a corner of `M_k(D)`.
private theorem corner_double_centralizer {K D E : Type} [Field K] [DivisionRing D] [Algebra K D]
    [Module.Finite K D] [Algebra.IsCentral K D] [DivisionRing E] [Algebra K E]
    [Module.Finite K E] {k n m : ℕ} [NeZero n] (hm : finrank K D = m ^ 2)
    (ψ : Matrix (Fin n) (Fin n) E →ₙₐ[K] Matrix (Fin k) (Fin k) D) :
    finrank K (cornerCommutant ψ) * (m ^ 2 * (n ^ 2 * finrank K E)) =
      finrank K (cornerRows (K := K) (ψ 1)) ^ 2 := by
  classical
  set e := ψ 1 with he
  have hel (y : Matrix (Fin n) (Fin n) E) : e * ψ y = ψ y := by rw [he, ← map_mul, one_mul]
  have her (y : Matrix (Fin n) (Fin n) E) : ψ y * e = ψ y := by rw [he, ← map_mul, mul_one]
  have hee : e * e = e := hel 1
  let V := cornerRows (K := K) e
  have hV (v : Fin k → D) : v ∈ V ↔ v ᵥ* e = v := Iff.rfl
  let α : D →ₐ[K] Module.End K V :=
    { toFun := fun d =>
        { toFun := fun v => ⟨d • (v : Fin k → D), by
            rw [hV, Matrix.smul_vecMul, (hV _).mp v.2]⟩
          map_add' := fun v w => by ext1; simp [smul_add]
          map_smul' := fun c v => by ext1; simp [smul_comm c d] }
      map_one' := by ext1 v; ext1; simp
      map_mul' := fun a b => by ext1 v; ext1; simp [mul_smul]
      map_zero' := by ext1 v; ext1; simp
      map_add' := fun a b => by ext1 v; ext1; simp [add_smul]
      commutes' := fun c => by
        ext1 v; ext1
        simp [Algebra.algebraMap_eq_smul_one, smul_assoc] }
  let β : (Matrix (Fin n) (Fin n) E)ᵐᵒᵖ →ₐ[K] Module.End K V :=
    { toFun := fun y =>
        { toFun := fun v => ⟨(v : Fin k → D) ᵥ* ψ y.unop, by
            rw [hV, Matrix.vecMul_vecMul, her]⟩
          map_add' := fun v w => by ext1; simp [Matrix.add_vecMul]
          map_smul' := fun c v => by ext1; simp [Matrix.smul_vecMul] }
      map_one' := by
        ext1 v; ext1
        simp only [MulOpposite.unop_one, LinearMap.coe_mk, AddHom.coe_mk, one_apply_eq_self]
        exact (hV _).mp v.2
      map_mul' := fun a b => by
        ext1 v; ext1
        simp [Matrix.vecMul_vecMul]
      map_zero' := by ext1 v; ext1; simp
      map_add' := fun a b => by ext1 v; ext1; simp [Matrix.vecMul_add]
      commutes' := fun c => by
        ext1 v; ext1
        change (v : Fin k → D) ᵥ* ψ (MulOpposite.unop (algebraMap K _ c)) = c • (v : Fin k → D)
        rw [MulOpposite.algebraMap_apply, MulOpposite.unop_op, Algebra.algebraMap_eq_smul_one,
          map_smul, ← he, Matrix.vecMul_smul, (hV _).mp v.2] }
  have hαβ : ∀ d b, Commute (α d) (β b) := fun d b => by
    ext1 v; ext1
    change d • ((v : Fin k → D) ᵥ* ψ b.unop) = (d • (v : Fin k → D)) ᵥ* ψ b.unop
    rw [Matrix.smul_vecMul]
  have hmain := finrank_centralizer_tensor_mul_eq α β hαβ
  have hop : finrank K (Matrix (Fin n) (Fin n) E)ᵐᵒᵖ = n ^ 2 * finrank K E := by
    rw [← (MulOpposite.opLinearEquiv K).finrank_eq, Module.finrank_matrix, Fintype.card_fin]
    ring
  rw [hop, hm] at hmain
  rw [← hmain]
  congr 1
  have hcomm (φ : Subalgebra.centralizer K (Set.range α ∪ Set.range β)) (g : Module.End K V)
      (hg : g ∈ Set.range α ∪ Set.range β) : g * (φ : Module.End K V) = (φ : Module.End K V) * g :=
    (Subalgebra.mem_centralizer_iff K).mp φ.2 g hg
  let Rm (c : Matrix (Fin k) (Fin k) D) (hc : c * e = c) : Module.End K V :=
    { toFun := fun v => ⟨(v : Fin k → D) ᵥ* c, by rw [hV, Matrix.vecMul_vecMul, hc]⟩
      map_add' := fun v w => by ext1; simp [Matrix.add_vecMul]
      map_smul' := fun a v => by ext1; simp [Matrix.smul_vecMul] }
  have hRm (c : Matrix (Fin k) (Fin k) D) (hc : c * e = c) (v : V) :
      ((Rm c hc v : V) : Fin k → D) = (v : Fin k → D) ᵥ* c := rfl
  let Φ (φ : Subalgebra.centralizer K (Set.range α ∪ Set.range β)) :
      (Fin k → D) →ₗ[D] (Fin k → D) :=
    { toFun := fun w =>
        (((φ : Module.End K V) ⟨w ᵥ* e, by rw [hV, Matrix.vecMul_vecMul, hee]⟩ : V) : Fin k → D)
      map_add' := fun w w' => by
        rw [← Submodule.coe_add, ← map_add]
        congr 2
        ext1
        simp [Matrix.add_vecMul]
      map_smul' := fun d w => by
        have h1 := LinearMap.congr_fun (hcomm φ (α d) (Or.inl ⟨d, rfl⟩))
          ⟨w ᵥ* e, by rw [hV, Matrix.vecMul_vecMul, hee]⟩
        have h2 : (α d) ⟨w ᵥ* e, by rw [hV, Matrix.vecMul_vecMul, hee]⟩ =
            ⟨(d • w) ᵥ* e, by rw [hV, Matrix.vecMul_vecMul, hee]⟩ := by
          ext1
          change d • (w ᵥ* e) = (d • w) ᵥ* e
          rw [Matrix.smul_vecMul]
        rw [mul_apply_eq_comp, mul_apply_eq_comp, h2] at h1
        rw [RingHom.id_apply, ← h1]
        rfl }
  have hΦ (φ : Subalgebra.centralizer K (Set.range α ∪ Set.range β)) (w : Fin k → D) :
      w ᵥ* Matrix.toLinearMapRight'.symm (Φ φ) = Φ φ w := by
    rw [← Matrix.toLinearMapRight'_apply, LinearEquiv.apply_symm_apply]
  have hmemE (w : Fin k → D) : w ᵥ* e ∈ V := by rw [hV, Matrix.vecMul_vecMul, hee]
  have hΦapp (φ : Subalgebra.centralizer K (Set.range α ∪ Set.range β)) (w : Fin k → D) :
      Φ φ w = (((φ : Module.End K V) ⟨w ᵥ* e, hmemE w⟩ : V) : Fin k → D) := rfl
  let Θ : cornerCommutant ψ ≃ₗ[K] Subalgebra.centralizer K (Set.range α ∪ Set.range β) :=
    { toFun := fun c => ⟨Rm c.1 c.2.2.1, by
        rw [Subalgebra.mem_centralizer_iff K]
        rintro g (⟨d, rfl⟩ | ⟨b, rfl⟩)
        · ext1 v; ext1
          change d • ((v : Fin k → D) ᵥ* c.1) = (d • (v : Fin k → D)) ᵥ* c.1
          rw [Matrix.smul_vecMul]
        · ext1 v; ext1
          change ((v : Fin k → D) ᵥ* c.1) ᵥ* ψ b.unop = ((v : Fin k → D) ᵥ* ψ b.unop) ᵥ* c.1
          rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, c.2.2.2]⟩
      map_add' := fun c c' => by
        ext1; ext1 v; ext1
        change (v : Fin k → D) ᵥ* (c.1 + c'.1) = (v : Fin k → D) ᵥ* c.1 + (v : Fin k → D) ᵥ* c'.1
        rw [Matrix.vecMul_add]
      map_smul' := fun a c => by
        ext1; ext1 v; ext1
        change (v : Fin k → D) ᵥ* (a • c.1) = a • ((v : Fin k → D) ᵥ* c.1)
        rw [Matrix.vecMul_smul]
      invFun := fun φ => ⟨Matrix.toLinearMapRight'.symm (Φ φ), by
        refine ⟨?_, ?_, fun y => ?_⟩
        · rw [Matrix.ext_iff_vecMul]
          intro w
          rw [← Matrix.vecMul_vecMul, hΦ, hΦ, hΦapp, hΦapp]
          have hx : (⟨(w ᵥ* e) ᵥ* e, hmemE _⟩ : V) = ⟨w ᵥ* e, hmemE w⟩ :=
            Subtype.ext (by
              change (w ᵥ* e) ᵥ* e = w ᵥ* e
              rw [Matrix.vecMul_vecMul, hee])
          rw [hx]
        · rw [Matrix.ext_iff_vecMul]
          intro w
          rw [← Matrix.vecMul_vecMul, hΦ]
          exact (hV _).mp (((φ : Module.End K V) ⟨w ᵥ* e, hmemE w⟩).2)
        · rw [Matrix.ext_iff_vecMul]
          intro w
          rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hΦ, hΦ, hΦapp, hΦapp]
          have h1 := LinearMap.congr_fun (hcomm φ (β (MulOpposite.op y)) (Or.inr ⟨_, rfl⟩))
            ⟨w ᵥ* e, hmemE w⟩
          rw [mul_apply_eq_comp, mul_apply_eq_comp] at h1
          have h2 : β (MulOpposite.op y) ⟨w ᵥ* e, hmemE w⟩ = ⟨(w ᵥ* ψ y) ᵥ* e, hmemE _⟩ := by
            ext1
            change (w ᵥ* e) ᵥ* ψ y = (w ᵥ* ψ y) ᵥ* e
            rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hel, her]
          rw [h2] at h1
          exact congrArg Subtype.val h1⟩
      left_inv := fun c => by
        ext1
        rw [Matrix.ext_iff_vecMul]
        intro w
        rw [hΦ, hΦapp]
        change (w ᵥ* e) ᵥ* c.1 = w ᵥ* c.1
        rw [Matrix.vecMul_vecMul, c.2.1]
      right_inv := fun φ => by
        ext1; ext1 v; ext1
        change (v : Fin k → D) ᵥ* Matrix.toLinearMapRight'.symm (Φ φ) = _
        rw [hΦ, hΦapp]
        congr 2
        ext1
        exact (hV _).mp v.2 }
  exact Θ.finrank_eq

-- The rows of the corner of a component of size `n` are `n` copies of the rows of the image of the
-- first diagonal matrix unit.
private theorem cornerRows_finrank_eq {K D E : Type} [Field K] [DivisionRing D] [Algebra K D]
    [Module.Finite K D] [Ring E] [Algebra K E] {k n : ℕ} [NeZero n]
    (ψ : Matrix (Fin n) (Fin n) E →ₙₐ[K] Matrix (Fin k) (Fin k) D) :
    finrank K (cornerRows (K := K) (ψ 1)) =
      n * finrank K (cornerRows (K := K) (ψ (Matrix.single 0 0 1))) := by
  classical
  let u (a b : Fin n) : Matrix (Fin k) (Fin k) D := ψ (Matrix.single a b 1)
  have huu (a b c d : Fin n) : u a b * u c d = if b = c then u a d else 0 := by
    split_ifs with h
    · subst h; simp only [u, ← map_mul, Matrix.single_mul_single_same, mul_one]
    · change ψ _ * ψ _ = 0
      rw [← map_mul, Matrix.single_mul_single_of_ne (h := h), map_zero]
  have hsum : ∑ a, u a a = ψ 1 := by simp only [u, ← map_sum, Matrix.sum_single_one]
  have hu1 (a b : Fin n) : u a b * ψ 1 = u a b := by simp only [u, ← map_mul, mul_one]
  let W := cornerRows (K := K) (u 0 0)
  have hW (v : Fin k → D) : v ∈ W ↔ v ᵥ* u 0 0 = v := Iff.rfl
  have hV (v : Fin k → D) : v ∈ cornerRows (K := K) (ψ 1) ↔ v ᵥ* ψ 1 = v := Iff.rfl
  let Φ : cornerRows (K := K) (ψ 1) ≃ₗ[K] (Fin n → W) :=
    { toFun := fun v j => ⟨(v : Fin k → D) ᵥ* u j 0, by
        rw [hW, Matrix.vecMul_vecMul, huu, ite_eq_left rfl]⟩
      map_add' := fun v w => by ext j; simp [Matrix.add_vecMul]
      map_smul' := fun c v => by ext j; simp [Matrix.smul_vecMul]
      invFun := fun t => ⟨∑ j, (t j : Fin k → D) ᵥ* u 0 j, by
        rw [hV, Matrix.sum_vecMul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.vecMul_vecMul, hu1]⟩
      left_inv := fun v => by
        apply Subtype.ext
        change ∑ j, ((v : Fin k → D) ᵥ* u j 0) ᵥ* u 0 j = v
        simp only [Matrix.vecMul_vecMul, huu, ↓reduceIte]
        rw [← Matrix.vecMul_sum, hsum]
        exact (hV _).mp v.2
      right_inv := fun t => by
        funext j
        apply Subtype.ext
        change (∑ l, (t l : Fin k → D) ᵥ* u 0 l) ᵥ* u j 0 = t j
        rw [Matrix.sum_vecMul]
        simp only [Matrix.vecMul_vecMul, huu]
        rw [Finset.sum_eq_single j]
        · rw [ite_eq_left rfl]
          exact (hW _).mp (t j).2
        · intro l _ hl
          rw [ite_eq_right hl, Matrix.vecMul_zero]
        · simp }
  rw [Φ.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

-- The corner commutant of a component over a central division algebra `E` over `Z` is a `Z`-vector
-- space.
private theorem cornerCommutant_finrank {K D Z E : Type} [Field K] [DivisionRing D] [Algebra K D]
    [Field Z] [Algebra K Z] [Module.Finite K Z] [DivisionRing E]
    [Algebra Z E] [Algebra K E] [IsScalarTower K Z E] {k n : ℕ}
    (ψ : Matrix (Fin n) (Fin n) E →ₙₐ[K] Matrix (Fin k) (Fin k) D) :
    ∃ c : ℕ, finrank K (cornerCommutant ψ) = finrank K Z * c := by
  classical
  let σ (z : Z) : Matrix (Fin k) (Fin k) D := ψ (algebraMap Z (Matrix (Fin n) (Fin n) E) z)
  have hσc (z : Z) (y : Matrix (Fin n) (Fin n) E) : σ z * ψ y = ψ y * σ z := by
    simp only [σ, ← map_mul, Algebra.commutes]
  have hσ1 : σ 1 = ψ 1 := by simp only [σ, map_one]
  have hσmul (z z' : Z) : σ (z * z') = σ z * σ z' := by simp only [σ, map_mul]
  have hσadd (z z' : Z) : σ (z + z') = σ z + σ z' := by simp only [σ, map_add]
  have hσ0 : σ 0 = 0 := by simp only [σ, map_zero]
  have hσsmul (a : K) (z : Z) : σ (a • z) = a • σ z := by
    simp only [σ]
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_assoc, map_smul]
  let C := cornerCommutant ψ
  have hmem (z : Z) (c : C) : σ z * (c : Matrix (Fin k) (Fin k) D) ∈ C := by
    obtain ⟨h1, h2, h3⟩ := c.2
    refine ⟨?_, ?_, fun y => ?_⟩
    · rw [← mul_assoc, show ψ 1 * σ z = σ z from by rw [← hσ1, ← hσmul, one_mul]]
    · rw [mul_assoc, h2]
    · rw [mul_assoc, h3, ← mul_assoc, hσc, mul_assoc]
  let _ : Module Z C :=
    { smul := fun z c => ⟨σ z * c, hmem z c⟩
      one_smul := fun c => Subtype.ext (by
        change σ 1 * (c : Matrix (Fin k) (Fin k) D) = c
        rw [hσ1]
        exact c.2.1)
      mul_smul := fun z z' c => Subtype.ext (by
        change σ (z * z') * (c : Matrix (Fin k) (Fin k) D) = σ z * (σ z' * c)
        rw [hσmul, mul_assoc])
      smul_zero := fun z => Subtype.ext (by
        change σ z * 0 = 0
        rw [mul_zero])
      smul_add := fun z c c' => Subtype.ext (by
        change σ z * ((c : Matrix (Fin k) (Fin k) D) + c') = σ z * c + σ z * c'
        rw [mul_add])
      add_smul := fun z z' c => Subtype.ext (by
        change σ (z + z') * (c : Matrix (Fin k) (Fin k) D) = σ z * c + σ z' * c
        rw [hσadd, add_mul])
      zero_smul := fun c => Subtype.ext (by
        change σ 0 * (c : Matrix (Fin k) (Fin k) D) = 0
        rw [hσ0, zero_mul]) }
  have : IsScalarTower K Z C := ⟨fun a z c => Subtype.ext (by
    change σ (a • z) * (c : Matrix (Fin k) (Fin k) D) = a • (σ z * c)
    rw [hσsmul, smul_mul_assoc])⟩
  exact ⟨finrank Z C, (Module.finrank_mul_finrank K Z C).symm⟩

-- An injective non-unital algebra map from `M_n(E)` to `M_k(D)` forces `n ≤ k`.
private theorem size_le_of_injective {K D E : Type} [Field K] [DivisionRing D] [Algebra K D]
    [Ring E] [Nontrivial E] [Algebra K E] {k n : ℕ}
    (ψ : Matrix (Fin n) (Fin n) E →ₙₐ[K] Matrix (Fin k) (Fin k) D) (hψ : Function.Injective ψ) :
    n ≤ k := by
  classical
  have h := card_le_of_orthogonal (E := D) (fun j
      : Fin n => ψ (Matrix.single j j 1))
    (fun j hj => by
      have h0 := hψ (hj.trans (map_zero ψ).symm)
      have h1 := congrFun (congrFun h0 j) j
      simp at h1)
    (fun j => by rw [← map_mul, Matrix.single_mul_single_same, mul_one])
    (fun i j hij => by rw [← map_mul, Matrix.single_mul_single_of_ne (h := hij), map_zero])
  simpa using h

-- Dimensions along a component `E`, central over `Z` with `[E : Z] = i ^ 2`, whose corner commutant
-- has dimension `c` over `Z`; `r` is the rank over `D` of the image of a diagonal matrix unit.
private theorem component_identity {K D Z E : Type} [Field K] [DivisionRing D] [Algebra K D]
    [Module.Finite K D] [Algebra.IsCentral K D] [Field Z] [Algebra K Z] [Module.Finite K Z]
    [DivisionRing E] [Algebra Z E] [Algebra K E] [IsScalarTower K Z E] [Module.Finite Z E]
    {k n m i c : ℕ} [NeZero n] (hm : finrank K D = m ^ 2) (hi : finrank Z E = i ^ 2)
    (ψ : Matrix (Fin n) (Fin n) E →ₙₐ[K] Matrix (Fin k) (Fin k) D)
    (hc : finrank K (cornerCommutant ψ) = finrank K Z * c) :
    ∃ r : ℕ, finrank K Z ^ 2 * c * i ^ 2 = r ^ 2 * m ^ 2 := by
  have : Module.Finite K E := Module.Finite.trans Z E
  have hdc := corner_double_centralizer hm ψ
  have hE : finrank K E = finrank K Z * i ^ 2 := by
    rw [← Module.finrank_mul_finrank K Z E, hi]
  let r := finrank D (leftRows (ψ (Matrix.single 0 0 1)))
  rw [hc, hE, cornerRows_finrank_eq, finrank_cornerRows, hm] at hdc
  refine ⟨r, ?_⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact Module.finrank_pos.ne' hm
  have hpos : 0 < n ^ 2 * m ^ 2 := by have := NeZero.pos n; positivity
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc n ^ 2 * m ^ 2 * (finrank K Z ^ 2 * c * i ^ 2)
      = finrank K Z * c * (m ^ 2 * (n ^ 2 * (finrank K Z * i ^ 2))) := by ring
    _ = (n * (r * m ^ 2)) ^ 2 := hdc
    _ = n ^ 2 * m ^ 2 * (r ^ 2 * m ^ 2) := by ring

-- If a finite group spans `M_l(E)` over `Z`, and `A` contains its centralizer and spans the field
-- `L`, then `[L : Z] = l * i` for `[E : Z] = i ^ 2`.
private theorem primitive_maximal {Z E H L : Type} [Field Z] [DivisionRing E] [Algebra Z E]
    [Algebra.IsCentral Z E] [FiniteDimensional Z E] [Group H] [Finite H] [Field L] [Algebra Z L]
    {l i : ℕ} [NeZero l] (hi : finrank Z E = i ^ 2)
    (π : H →* (Matrix (Fin l) (Fin l) E)ˣ) (hπ : Function.Injective π)
    (hs : ∀ W : Submodule Z (Matrix (Fin l) (Fin l) E), (∀ g, (π g).val ∈ W) → ∀ x, x ∈ W)
    (A : Subgroup H) [A.Normal] (hA : Subgroup.centralizer (A : Set H) ≤ A)
    (ι : L →ₐ[Z] Matrix (Fin l) (Fin l) E) (hAL : ∀ a ∈ A, (π a).val ∈ ι.range)
    (hLA : ∀ W : Submodule Z (Matrix (Fin l) (Fin l) E), (∀ a ∈ A, (π a).val ∈ W) →
      ∀ x : L, ι x ∈ W) :
    finrank Z L = l * i ∧ Nat.card (H ⧸ A) = l * i := by
  have : Module.Finite Z L := Module.Finite.of_injective ι.toLinearMap ι.injective
  obtain ⟨φ, _, hk, _, hf⟩ := exists_primitive_action π hπ hs A hA ι hAL hLA
  have hd := primitive_action_degree φ hf
  have hu := finrank_le_primitive_action π hs ι φ (by rw [hk]; exact hAL) hf
  have hc := finrank_cent_mul_finrank ι
  have hL : finrank Z L ≤ finrank Z (Cent ι) := by
    have : Module.Finite Z (Cent ι) :=
      FiniteDimensional.finiteDimensional_submodule (Subalgebra.toSubmodule (Cent ι))
    exact LinearMap.finrank_le_finrank_of_injective
      (f := (ι.codRestrict (Cent ι) (mem_cent ι)).toLinearMap)
      (fun x y h => ι.injective (congrArg Subtype.val h))
  have hm : finrank Z (Matrix (Fin l) (Fin l) E) = (l * i) ^ 2 := by
    rw [Module.finrank_matrix, Fintype.card_fin, hi, mul_pow, sq l]
  rw [hm, ← hd] at hu
  have he : finrank Z L = l * i := by
    apply Nat.pow_left_injective (by decide : 2 ≠ 0)
    apply le_antisymm _ hu
    rw [← hm, ← hc, sq]
    exact Nat.mul_le_mul_right _ hL
  exact ⟨he, by rw [← Subgroup.index_eq_card, ← hk, Subgroup.index_ker, ← hd, he]⟩

-- `M_l(E)` embeds in `M_n(E)` as the upper left corner when `l ≤ n`.
private theorem exists_block_embedding {K E : Type} [Field K] [Ring E] [Algebra K E] {l n : ℕ}
    [NeZero l] [NeZero n] (hln : l ≤ n) :
    ∃ β : Matrix (Fin l) (Fin l) E →ₙₐ[K] Matrix (Fin n) (Fin n) E,
      Function.Injective β ∧ β (Matrix.single 0 0 1) = Matrix.single 0 0 1 := by
  classical
  let e : Fin l ⊕ Fin (n - l) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hln))
  let β : Matrix (Fin l) (Fin l) E →ₙₐ[K] Matrix (Fin n) (Fin n) E :=
    { toFun := fun x => Matrix.reindex e e (Matrix.fromBlocks x 0 0 0)
      map_smul' := fun c x => by
        ext a b
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, MonoidHom.id_apply,
          Matrix.smul_apply]
        rcases e.symm a with a' | a' <;> rcases e.symm b with b' | b' <;> simp
      map_zero' := by
        ext a b
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.zero_apply]
        rcases e.symm a with a' | a' <;> rcases e.symm b with b' | b' <;> simp
      map_add' := fun x y => by
        ext a b
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply]
        rcases e.symm a with a' | a' <;> rcases e.symm b with b' | b' <;> simp
      map_mul' := fun x y => by
        simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
          Matrix.mul_zero, Matrix.zero_mul, add_zero] }
  refine ⟨β, fun x y h => ?_, ?_⟩
  · have h1 := (Matrix.reindex e e).injective h
    exact (Matrix.fromBlocks_inj.mp h1).1
  · have he0 : e.symm 0 = Sum.inl 0 := by
      apply e.injective
      rw [Equiv.apply_symm_apply]
      rfl
    ext a b
    change (Matrix.fromBlocks (Matrix.single 0 0 1) 0 0 0 : Matrix _ _ E) (e.symm a) (e.symm b) = _
    have hne (x : Fin n) (hx : x ≠ 0) : e.symm x ≠ Sum.inl 0 := fun h =>
      hx (by rw [← e.apply_symm_apply x, h, ← he0, e.apply_symm_apply])
    by_cases ha : a = 0
    · subst ha
      rw [he0]
      by_cases hb : b = 0
      · subst hb; rw [he0]; simp
      · have hb' := hne b hb
        rcases hbb : e.symm b with b' | b'
        · have : b' ≠ 0 := fun h => hb' (by rw [hbb, h])
          simp [Ne.symm this, Ne.symm hb]
        · simp [Ne.symm hb]
    · have ha' := hne a ha
      rcases haa : e.symm a with a' | a'
      · have : a' ≠ 0 := fun h => ha' (by rw [haa, h])
        rcases e.symm b with b' | b' <;> simp [Ne.symm this, Ne.symm ha]
      · rcases e.symm b with b' | b' <;> simp [Ne.symm ha]

-- A non-unital embedding into `M_k(D)` corestricts to a unital embedding into `M_{k'}(D)`, where
-- `k' * [D : K]` is the dimension of the rows fixed by the image of `1`.
private theorem exists_unital_corner {K D S : Type} [Field K] [DivisionRing D] [Algebra K D]
    [Ring S] [Nontrivial S] [Algebra K S] {k : ℕ}
    (ψ : S →ₙₐ[K] Matrix (Fin k) (Fin k) D) (hψ : Function.Injective ψ) :
    ∃ (k' : ℕ) (_ : NeZero k') (ψ' : S →ₐ[K] Matrix (Fin k') (Fin k') D),
      Function.Injective ψ' ∧ k' ≤ k ∧
      finrank K (cornerRows (K := K) (ψ 1)) = k' * finrank K D := by
  classical
  set f := ψ 1 with hf
  have hfr (s : S) : ψ s * f = ψ s := by rw [hf, ← map_mul, mul_one]
  have hfl (s : S) : f * ψ s = ψ s := by rw [hf, ← map_mul, one_mul]
  let W := leftRows f
  have hW (v : Fin k → D) : v ∈ W ↔ v ᵥ* f = v := mem_leftRows
  set k' := finrank D W
  let b := Module.finBasis D W
  -- right multiplication by ψ s on W
  let T (s : S) : W →ₗ[D] W :=
    { toFun := fun w => ⟨(w : Fin k → D) ᵥ* ψ s, by rw [hW, Matrix.vecMul_vecMul, hfr]⟩
      map_add' := fun v w => by ext1; simp [Matrix.add_vecMul]
      map_smul' := fun d w => by ext1; simp [Matrix.smul_vecMul] }
  let T' (s : S) : (Fin k' → D) →ₗ[D] (Fin k' → D) :=
    b.equivFun.toLinearMap ∘ₗ T s ∘ₗ b.equivFun.symm.toLinearMap
  let M (s : S) : Matrix (Fin k') (Fin k') D := Matrix.toLinearMapRight'.symm (T' s)
  have hM (s : S) : Matrix.toLinearMapRight' (M s) = T' s := LinearEquiv.apply_symm_apply _ _
  have hTapp (s : S) (w : W) : ((T s w : W) : Fin k → D) = (w : Fin k → D) ᵥ* ψ s := rfl
  have hT'mul (s t : S) : T' (s * t) = T' t ∘ₗ T' s := by
    refine LinearMap.ext fun v => ?_
    change b.equivFun (T (s * t) (b.equivFun.symm v)) =
      b.equivFun (T t (b.equivFun.symm (b.equivFun (T s (b.equivFun.symm v)))))
    rw [LinearEquiv.symm_apply_apply]
    congr 1
    ext1
    rw [hTapp, hTapp, hTapp, map_mul, Matrix.vecMul_vecMul]
  have hMmul (s t : S) : M (s * t) = M s * M t := Matrix.toLinearMapRight'.injective (by
    rw [Matrix.toLinearMapRight'_mul, hM, hM, hM, hT'mul])
  have hM1 : M 1 = 1 := Matrix.toLinearMapRight'.injective (by
    rw [hM]
    refine LinearMap.ext fun v => ?_
    rw [Matrix.toLinearMapRight'_apply, Matrix.vecMul_one]
    change b.equivFun (T 1 (b.equivFun.symm v)) = v
    have : T 1 (b.equivFun.symm v) = b.equivFun.symm v := by
      ext1
      rw [hTapp]
      exact (hW _).mp (b.equivFun.symm v).2
    rw [this, LinearEquiv.apply_symm_apply])
  have hMadd (s t : S) : M (s + t) = M s + M t := Matrix.toLinearMapRight'.injective (by
    rw [map_add, hM, hM, hM]
    refine LinearMap.ext fun v => ?_
    change b.equivFun (T (s + t) (b.equivFun.symm v)) =
      b.equivFun (T s (b.equivFun.symm v)) + b.equivFun (T t (b.equivFun.symm v))
    rw [← map_add]
    congr 1
    ext1
    simp only [hTapp, map_add, Matrix.vecMul_add, Submodule.coe_add])
  have hM0 : M 0 = 0 := by
    have h := hMadd 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  have hMalg (c : K) : M (algebraMap K S c) = algebraMap K _ c :=
    Matrix.toLinearMapRight'.injective (by
    rw [hM]
    refine LinearMap.ext fun v => ?_
    rw [Matrix.toLinearMapRight'_apply,
      Algebra.algebraMap_eq_smul_one (A := Matrix (Fin k') (Fin k') D), Matrix.vecMul_smul,
      Matrix.vecMul_one]
    change b.equivFun (T (algebraMap K S c) (b.equivFun.symm v)) = c • v
    have : T (algebraMap K S c) (b.equivFun.symm v) = c • b.equivFun.symm v := by
      ext1
      rw [hTapp, Algebra.algebraMap_eq_smul_one, map_smul, ← hf, Matrix.vecMul_smul,
        (hW _).mp (b.equivFun.symm v).2]
      rfl
    rw [this, ← algebraMap_smul D c, map_smul, LinearEquiv.apply_symm_apply, algebraMap_smul])
  let ψ' : S →ₐ[K] Matrix (Fin k') (Fin k') D :=
    { toFun := M
      map_one' := hM1
      map_mul' := hMmul
      map_zero' := hM0
      map_add' := hMadd
      commutes' := hMalg }
  have hk' : k' ≠ 0 := by
    intro h0
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp h0
    apply one_ne_zero (α := S)
    apply hψ
    rw [map_zero]
    rw [Matrix.ext_iff_vecMul]
    intro v
    have hv : v ᵥ* f ∈ W := by rw [hW, Matrix.vecMul_vecMul, hfr]
    rw [hbot, Submodule.mem_bot] at hv
    rw [Matrix.vecMul_zero]
    exact hv
  refine ⟨k', ⟨hk'⟩, ψ', fun s t hst => ?_, ?_, ?_⟩
  · have hT : T' s = T' t := by rw [← hM, ← hM]; exact congrArg _ hst
    apply hψ
    rw [Matrix.ext_iff_vecMul]
    intro v
    have hv : v ᵥ* f ∈ W := by rw [hW, Matrix.vecMul_vecMul, hfr]
    have h1 := congrArg (fun φ => b.equivFun.symm (φ (b.equivFun ⟨v ᵥ* f, hv⟩))) hT
    simp only [T', LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h1
    have h2 := congrArg Subtype.val h1
    rw [hTapp, hTapp, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hfl, hfl] at h2
    exact h2
  · exact (Submodule.finrank_le W).trans (by simp)
  · exact finrank_cornerRows f

-- A finite group in a good component of the span, with `A` and `L` as in
-- `exists_primitive_configuration`, acts in a corner of `M_k(D)` where the centralizer of `L` has
-- dimension prime to `p` over `L`.
private theorem corner_configuration {K D Z E H L : Type} [Field K] [DivisionRing D]
    [Algebra K D] [Module.Finite K D] [Algebra.IsCentral K D] [Field Z] [Algebra K Z]
    [Module.Finite K Z] [DivisionRing E] [Algebra Z E] [Algebra K E] [IsScalarTower K Z E]
    [Module.Finite Z E] [Algebra.IsCentral Z E] [Group H] [Finite H] [Field L] [Algebra Z L]
    [Algebra K L] [IsScalarTower K Z L] {k n l m p : ℕ} [NeZero n] [NeZero l]
    (hm : finrank K D = m ^ 2)
    (ψ : Matrix (Fin n) (Fin n) E →ₙₐ[K] Matrix (Fin k) (Fin k) D) (hψ : Function.Injective ψ)
    (hgood : ¬ p ∣ finrank K (cornerCommutant ψ)) (hln : l ≤ n)
    (π : H →* (Matrix (Fin l) (Fin l) E)ˣ) (hπ : Function.Injective π)
    (hs : ∀ W : Submodule Z (Matrix (Fin l) (Fin l) E), (∀ g, (π g).val ∈ W) → ∀ x, x ∈ W)
    (A : Subgroup H) [A.Normal] (hA : Subgroup.centralizer (A : Set H) ≤ A)
    (ι : L →ₐ[Z] Matrix (Fin l) (Fin l) E) (hAL : ∀ a ∈ A, (π a).val ∈ ι.range)
    (hLA : ∀ W : Submodule Z (Matrix (Fin l) (Fin l) E), (∀ a ∈ A, (π a).val ∈ W) →
      ∀ x : L, ι x ∈ W) :
    ∃ (k' : ℕ) (_ : NeZero k') (θ : H →* (Matrix (Fin k') (Fin k') D)ˣ)
      (ι' : L →ₐ[K] Matrix (Fin k') (Fin k') D),
      k' ≤ k ∧ Function.Injective θ ∧ (∀ a ∈ A, (θ a).val ∈ ι'.range) ∧
      (∀ (g : H) (x : L), ∃ y : L, (θ g).val * ι' x = ι' y * (θ g).val) ∧
      ¬ p ∣ finrank L (Cent ι') ∧
      (∀ (g : H) (x : L), ι x = (π g).val → ι' x = (θ g).val) := by
  classical
  obtain ⟨β, hβinj, hβ00⟩ := exists_block_embedding (K := K) (E := E) hln
  let ψ₁ : Matrix (Fin l) (Fin l) E →ₙₐ[K] Matrix (Fin k) (Fin k) D := ψ.comp β
  have hψ₁ : Function.Injective ψ₁ := hψ.comp hβinj
  obtain ⟨k', hk', ψ', hψ'inj, hk'k, hrows'⟩ := exists_unital_corner ψ₁ hψ₁
  obtain ⟨i, hi⟩ :=
    MathlibExt.Algebra.CentralSimpleAlgebraDimensionSquareWanted.finrank_centralSimple_eq_sq
      (k := Z) (A := E)
  obtain ⟨c, hc⟩ := cornerCommutant_finrank (Z := Z) ψ
  have : Module.Finite K E := Module.Finite.trans Z E
  have hdc := corner_double_centralizer hm ψ
  have hrows := cornerRows_finrank_eq (K := K) ψ
  have hrows₁ := cornerRows_finrank_eq (K := K) ψ₁
  have hu : ψ₁ (Matrix.single 0 0 1) = ψ (Matrix.single 0 0 1) := by
    change ψ (β (Matrix.single 0 0 1)) = _
    rw [hβ00]
  rw [hu] at hrows₁
  have : FiniteDimensional Z L := Module.Finite.of_injective ι.toLinearMap ι.toRingHom.injective
  have : FiniteDimensional K L := Module.Finite.trans Z L
  have hE : finrank K E = finrank K Z * i ^ 2 := by
    rw [← Module.finrank_mul_finrank K Z E, hi]
  obtain ⟨φ, hφ, _⟩ := exists_primitive_action π hπ hs A hA ι hAL hLA
  have hLZ := (primitive_maximal hi π hπ hs A hA ι hAL hLA).1
  have hLK : finrank K L = finrank K Z * (l * i) := by
    rw [← Module.finrank_mul_finrank K Z L, hLZ]
  let ι' : L →ₐ[K] Matrix (Fin k') (Fin k') D := ψ'.comp (ι.restrictScalars K)
  let θ : H →* (Matrix (Fin k') (Fin k') D)ˣ := (Units.map ψ'.toMonoidHom).comp π
  have hθ (g : H) : (θ g).val = ψ' (π g).val := rfl
  refine ⟨k', hk', θ, ι', hk'k, ?_, fun a ha => ?_, fun g x => ?_, ?_, fun g x hx => ?_⟩
  · intro g g' h
    apply hπ
    apply Units.ext
    apply hψ'inj
    rw [← hθ, ← hθ, h]
  · obtain ⟨y, hy⟩ := hAL a ha
    refine ⟨y, ?_⟩
    change ψ' (ι y) = (θ a).val
    rw [hθ]
    exact congrArg ψ' hy
  · refine ⟨φ g x, ?_⟩
    change (θ g).val * ψ' (ι x) = ψ' (ι (φ g x)) * (θ g).val
    rw [hθ, ← map_mul, hφ, map_mul]
  · have hcent := finrank_cent_mul_finrank ι'
    have htower := Module.finrank_mul_finrank K L (Cent ι')
    rw [Module.finrank_matrix, Fintype.card_fin, hm] at hcent
    rw [hc, hE, hrows] at hdc
    have hm0 : m ≠ 0 := by
      rintro rfl
      have : 0 < finrank K D := Module.finrank_pos
      rw [hm] at this
      simp at this
    have hl0 : l ≠ 0 := NeZero.ne l
    have hn0 : n ≠ 0 := NeZero.ne n
    have hZ0 : finrank K Z ≠ 0 := Module.finrank_pos.ne'
    have hi0 : i ≠ 0 := by
      rintro rfl
      have : 0 < finrank Z E := Module.finrank_pos
      rw [hi] at this
      simp at this
    have hX : finrank L (Cent ι') = c := by
      set X := finrank L (Cent ι')
      set R := finrank K (cornerRows (K := K) (ψ (Matrix.single 0 0 1)))
      set z := finrank K Z
      have h1 : X * (z * (l * i)) * (z * (l * i)) = k' * k' * m ^ 2 := by
        calc X * (z * (l * i)) * (z * (l * i)) = finrank K L * X * finrank K L := by
              rw [hLK]; ring
          _ = k' * k' * m ^ 2 := by rw [htower, hcent]
      have h2 : k' * m ^ 2 = l * R := by
        rw [← hm, ← hrows', hrows₁]
      have h3 : z * c * (m ^ 2 * (n ^ 2 * (z * i ^ 2))) = (n * R) ^ 2 := hdc
      have hpos : 0 < (z * l * i * m) ^ 2 * n ^ 2 := by positivity
      apply Nat.eq_of_mul_eq_mul_right hpos
      have e1 : X * ((z * l * i * m) ^ 2 * n ^ 2) = (k' * m ^ 2) ^ 2 * n ^ 2 := by
        calc X * ((z * l * i * m) ^ 2 * n ^ 2)
            = X * (z * (l * i)) * (z * (l * i)) * m ^ 2 * n ^ 2 := by ring
          _ = k' * k' * m ^ 2 * m ^ 2 * n ^ 2 := by rw [h1]
          _ = (k' * m ^ 2) ^ 2 * n ^ 2 := by ring
      rw [e1, h2]
      calc (l * R) ^ 2 * n ^ 2 = l ^ 2 * (n * R) ^ 2 := by ring
        _ = l ^ 2 * (z * c * (m ^ 2 * (n ^ 2 * (z * i ^ 2)))) := by rw [h3]
        _ = c * ((z * l * i * m) ^ 2 * n ^ 2) := by ring
    rw [hX]
    exact fun h => hgood (hc ▸ dvd_mul_of_dvd_right h _)
  · change ψ' (ι x) = ψ' (π g).val
    rw [hx]

-- A component `E` of the span, over an extension `Z` of `K` of degree prime to `p`, whose index `i`
-- is divisible by the `p`-part of the index `m` of `D`.
public theorem component_transfer {K D G : Type} [Field K] [CharZero K] [DivisionRing D]
    [Algebra K D] [Module.Finite K D] [Algebra.IsCentral K D] [Group G] [Finite G] {k m p j : ℕ}
    (ρ : G →* (Matrix (Fin k) (Fin k) D)ˣ) (hm : finrank K D = m ^ 2)
    (hp : p.Prime) (hj : p ^ j ∣ m)
    (hdim : ¬ p ∣ finrank K (Subalgebra.centralizer K (Set.range fun g : G => (ρ g).val))) :
    ∃ (Z : Type) (_ : Field Z) (_ : Algebra K Z) (_ : Module.Finite K Z)
      (E : Type) (_ : DivisionRing E) (_ : Algebra Z E) (_ : Module.Finite Z E)
      (_ : Algebra.IsCentral Z E) (n i : ℕ) (_ : NeZero n)
      (π : G →* (Matrix (Fin n) (Fin n) E)ˣ),
      (∀ W : Submodule Z (Matrix (Fin n) (Fin n) E), (∀ g, (π g).val ∈ W) → ∀ x, x ∈ W) ∧
        n ≤ k ∧ ¬ p ∣ finrank K Z ∧ finrank Z E = i ^ 2 ∧ p ^ j ∣ i := by
  obtain ⟨Z, _, _, _, E, _, _, _, _, _, _, n, _, ψ, π, hψ, hpC, -, hspan⟩ :=
    exists_good_component ρ hdim
  obtain ⟨i, hi⟩ :=
    MathlibExt.Algebra.CentralSimpleAlgebraDimensionSquareWanted.finrank_centralSimple_eq_sq
      (k := Z) (A := E)
  obtain ⟨c, hc⟩ := cornerCommutant_finrank (Z := Z) ψ
  obtain ⟨r, hr⟩ := component_identity hm hi ψ hc
  rw [hc] at hpC
  exact ⟨Z, inferInstance, inferInstance, inferInstance, E, inferInstance, inferInstance,
    inferInstance, inferInstance, n, i, inferInstance, π,
    fun W hW x => hspan (W.restrictScalars K) hW x, size_le_of_injective ψ hψ,
    fun h => hpC (dvd_mul_of_dvd_left h c), hi, valuation_step hp hpC hr hj⟩

-- If `L` is generated by a finite Galois `L'` and a field `FZ` of degree prime to `p`, then
-- `[L : L']` is prime to `p`.
private theorem degree_prime_to_p {K L : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (L' FZ : IntermediateField K L) [IsGalois K L'] (hsup : L' ⊔ FZ = ⊤) {p : ℕ}
    (hFZ : ¬ p ∣ finrank K FZ) : ¬ p ∣ finrank L' L := by
  have : IsGalois FZ L := IsGalois.sup_right L' FZ hsup
  have hinj := IntermediateField.restrictRestrictAlgEquivMapHom_injective L' FZ hsup
  have hdvd : Nat.card Gal(L/FZ) ∣ Nat.card Gal(L'/K) := Subgroup.card_dvd_of_injective _ hinj
  rw [IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank] at hdvd
  obtain ⟨q, hq⟩ := hdvd
  have t1 := Module.finrank_mul_finrank K FZ L
  have t2 := Module.finrank_mul_finrank K L' L
  have hpos : 0 < finrank FZ L := Module.finrank_pos
  have h3 : finrank L' L * q = finrank K FZ := by
    apply Nat.eq_of_mul_eq_mul_left hpos
    calc finrank FZ L * (finrank L' L * q) = finrank K L' * finrank L' L := by rw [hq]; ring
      _ = finrank K L := t2
      _ = finrank FZ L * finrank K FZ := by rw [← t1]; ring
  intro h
  exact hFZ (h3 ▸ dvd_mul_of_dvd_left h q)

-- A finite group of units of a field generates a cyclotomic, hence abelian Galois, subfield which
-- is stable under the endomorphisms preserving the group.
private theorem cyclotomic_subfield {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L]
    (S : Subgroup Lˣ) [Finite S] :
    ∃ L' : IntermediateField K L, IsGalois K L' ∧
      (∀ (σ τ : L' ≃ₐ[K] L') (x : L'), σ (τ x) = τ (σ x)) ∧ (∀ s ∈ S, (s : L) ∈ L') ∧
      ∀ φ : L →ₐ[K] L, (∀ s ∈ S, ∃ t ∈ S, φ (s : L) = (t : L)) → ∀ x ∈ L', φ x ∈ L' := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := S)
  let N := Nat.card S
  have : NeZero N := ⟨Nat.card_pos.ne'⟩
  have hprim : IsPrimitiveRoot ((g : Lˣ) : L) N := by
    rw [IsPrimitiveRoot.coe_units_iff]
    have h1 : orderOf (g : Lˣ) = N := by
      rw [Subgroup.orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers hg]
    rw [← h1]
    exact IsPrimitiveRoot.orderOf _
  let L' := IntermediateField.adjoin K {((g : Lˣ) : L)}
  have hcyc : IsCyclotomicExtension {N} K L' :=
    hprim.intermediateField_adjoin_isCyclotomicExtension K
  have hab : IsAbelianGalois K L' := IsCyclotomicExtension.isAbelianGalois {N} K L'
  have hmem (s : S) : (((s : Lˣ)) : L) ∈ L' := by
    obtain ⟨e, he⟩ := hg s
    rw [← he]
    simp only [Subgroup.coe_zpow, Units.val_zpow_eq_zpow_val]
    exact zpow_mem (IntermediateField.subset_adjoin K _ rfl) e
  refine ⟨L', hab.toIsGalois, fun σ τ x => ?_, fun s hs => hmem ⟨s, hs⟩, fun φ hφ x hx => ?_⟩
  · have hcomm := hab.toIsMulCommutative
    have hc : σ * τ = τ * σ := hcomm.is_comm.comm σ τ
    exact congrArg (fun f : L' ≃ₐ[K] L' => f x) hc
  · obtain ⟨t, ht, hφt⟩ := hφ g g.2
    have hle : L' ≤ L'.comap φ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      change φ ((g : Lˣ) : L) ∈ L'
      rw [hφt]
      exact hmem ⟨t, ht⟩
    exact hle hx

-- The `p`-part of the index of `D` is at most the order of a quotient `U ⧸ A` of a finite group `U`
-- in a corner of `M_k(D)`.
public theorem exists_twisted_corner {K D G : Type} [Field K] [CharZero K] [DivisionRing D]
    [Algebra K D] [Module.Finite K D] [Algebra.IsCentral K D] [Group G] [Finite G] {k m p j : ℕ}
    (ρ : G →* (Matrix (Fin k) (Fin k) D)ˣ) (hm : finrank K D = m ^ 2) (hp : p.Prime)
    (hj : p ^ j ∣ m)
    (hdim : ¬ p ∣ finrank K (Subalgebra.centralizer K (Set.range fun g : G => (ρ g).val)))
    (C : Subgroup G) [C.Normal] (hC : IsMulCommutative C) (hpow : ∀ g : G, ∃ t : ℕ, g ^ p ^ t ∈ C) :
    ∃ (r : ℕ) (_ : NeZero r) (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Module.Finite K L)
      (_ : IsGalois K L) (U : Type) (_ : Group U) (_ : Finite U)
      (θ : U →* (Matrix (Fin r) (Fin r) D)ˣ) (A : Subgroup U) (_ : A.Normal)
      (ι : L →ₐ[K] Matrix (Fin r) (Fin r) D),
      r ≤ k ∧ (∀ (σ τ : L ≃ₐ[K] L) (x : L), σ (τ x) = τ (σ x)) ∧ Function.Injective θ ∧
      Subgroup.centralizer (A : Set U) ≤ A ∧ IsPGroup p (U ⧸ A) ∧
      (∀ a ∈ A, (θ a).val ∈ ι.range) ∧ (∀ (g : U) (x : L), ∃ y : L,
        (θ g).val * ι x = ι y * (θ g).val) ∧ ¬ p ∣ finrank L (Cent ι) ∧
      p ^ j ≤ Nat.card (U ⧸ A) := by
  obtain ⟨Z, _, _, _, E, _, _, _, _, _, _, n, _, ψ, π, hψ, hgood, -, hspan⟩ :=
    exists_good_component ρ hdim
  have hsZ : ∀ W : Submodule Z (Matrix (Fin n) (Fin n) E), (∀ g, (π g).val ∈ W) → ∀ x, x ∈ W :=
    fun W hW x => hspan (W.restrictScalars K) hW x
  have : CharZero Z := charZero_of_injective_algebraMap (algebraMap K Z).injective
  obtain ⟨l, _, H, _, _, π', A, _, L, _, _, ι, hln, hπ', hs', hA, hPA, hAL, hLA⟩ :=
    exists_primitive_configuration hp π hsZ C hC hpow
  let _ : Algebra K L := ((algebraMap Z L).comp (algebraMap K Z)).toAlgebra
  have : IsScalarTower K Z L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite Z L :=
    Module.Finite.of_injective ι.toLinearMap ι.toRingHom.injective
  have : Module.Finite K L := Module.Finite.trans Z L
  obtain ⟨k', hk', θ, ι', hk'k, hθ, hAL', hnorm, hd, hrel⟩ :=
    corner_configuration (p := p) hm ψ hψ hgood hln π' hπ' hs' A hA ι hAL hLA
  have hcard : p ^ j ≤ Nat.card (H ⧸ A) := by
    obtain ⟨i, hi⟩ :=
      MathlibExt.Algebra.CentralSimpleAlgebraDimensionSquareWanted.finrank_centralSimple_eq_sq
        (k := Z) (A := E)
    have hQ := (primitive_maximal hi π' hπ' hs' A hA ι hAL hLA).2
    obtain ⟨c, hc⟩ := cornerCommutant_finrank (Z := Z) ψ
    obtain ⟨r, hr⟩ := component_identity hm hi ψ hc
    have hji := valuation_step hp (hc ▸ hgood) hr hj
    have hi0 : i ≠ 0 := by
      rintro rfl
      have : 0 < finrank Z E := Module.finrank_pos
      rw [hi] at this
      simp at this
    rw [hQ]
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hji).trans
      (Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero (NeZero.ne l)))
  have hιinj : Function.Injective ι := ι.toRingHom.injective
  have hι'inj : Function.Injective ι' := ι'.toRingHom.injective
  let M := Matrix (Fin l) (Fin l) E
  let S : Subgroup Lˣ :=
    { carrier := {u | ∃ a ∈ A, ι (u : L) = ((π' a : Mˣ) : M)}
      one_mem' := ⟨1, A.one_mem, by simp⟩
      mul_mem' := fun {u v} ⟨a, ha, hu⟩ ⟨b, hb, hv⟩ => ⟨a * b, A.mul_mem ha hb, by
        rw [Units.val_mul, map_mul, hu, hv, map_mul, Units.val_mul]⟩
      inv_mem' := fun {u} ⟨a, ha, hu⟩ => ⟨a⁻¹, A.inv_mem ha, by
        have h1 : ι ((u⁻¹ : Lˣ) : L) * ι (u : L) = 1 := by
          rw [← map_mul, Units.inv_mul, map_one]
        rw [hu] at h1
        calc ι ((u⁻¹ : Lˣ) : L)
            = ι ((u⁻¹ : Lˣ) : L) * (((π' a : Mˣ) : M) * ((π' a⁻¹ : Mˣ) : M)) := by
              rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, mul_one]
          _ = ((π' a⁻¹ : Mˣ) : M) := by rw [← mul_assoc, h1, one_mul]⟩ }
  have hSfin : Finite S := by
    refine Finite.of_injective (β := Set.range fun a : A => ((π' a : Mˣ) : M))
      (fun u => ⟨ι ((u : Lˣ) : L), by
        obtain ⟨a, ha, hu⟩ := u.2
        exact ⟨⟨a, ha⟩, hu.symm⟩⟩) fun u v h => ?_
    apply Subtype.ext
    apply Units.ext
    exact hιinj (congrArg Subtype.val h)
  obtain ⟨L', hGal, hcomm, hSmem, hstab⟩ := cyclotomic_subfield (K := K) S
  have hxunit (a : H) (ha : a ∈ A) : ∃ u : Lˣ, u ∈ S ∧ ι (u : L) = ((π' a : Mˣ) : M) := by
    obtain ⟨x, hx⟩ := hAL a ha
    have hx' : ι x = ((π' a : Mˣ) : M) := hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hx'
      exact (π' a).ne_zero hx'.symm
    exact ⟨Units.mk0 x hx0, ⟨a, ha, hx'⟩, hx'⟩
  obtain ⟨φ, hφ⟩ := exists_conj_action θ ι' hnorm
  have hfu (g : H) (x y : L) (hy : (θ g).val * ι' x = ι' y * (θ g).val) : φ g x = y :=
    hι'inj ((Units.mul_left_inj (θ g)).mp ((hφ g x).symm.trans hy))
  have hσS (g : H) : ∀ s ∈ S, ∃ t ∈ S, φ g (s : L) = (t : L) := by
    rintro s ⟨a, ha, hs⟩
    have hga : g * a * g⁻¹ ∈ A := ‹A.Normal›.conj_mem a ha g
    obtain ⟨t, htS, ht⟩ := hxunit _ hga
    refine ⟨t, htS, hfu g _ _ ?_⟩
    rw [hrel _ _ hs, hrel _ _ ht, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul,
      mul_assoc, mul_assoc, inv_mul_cancel, mul_one]
  have : Module.Finite K L' :=
    Module.Finite.of_injective L'.val.toLinearMap Subtype.val_injective
  let ι₂ : L' →ₐ[K] Matrix (Fin k') (Fin k') D := ι'.comp L'.val
  have hd₂ : ¬ p ∣ finrank L' (Cent ι₂) := by
    have hdeg : ¬ p ∣ finrank L' L := by
      have := hGal
      let FZ : IntermediateField K L := (IsScalarTower.toAlgHom K Z L).fieldRange
      obtain ⟨c, hc⟩ := cornerCommutant_finrank (Z := Z) ψ
      have hZp : ¬ p ∣ finrank K Z := fun h => hgood (hc ▸ dvd_mul_of_dvd_left h c)
      have hFZ : finrank K FZ = finrank K Z :=
        (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K Z L)).toLinearEquiv.finrank_eq.symm
      have hsup : L' ⊔ FZ = ⊤ := by
        let W' : Submodule Z L :=
          { carrier := ((L' ⊔ FZ : IntermediateField K L) : Set L)
            add_mem' := fun ha hb => (L' ⊔ FZ).add_mem ha hb
            zero_mem' := (L' ⊔ FZ).zero_mem
            smul_mem' := fun z y hy => by
              rw [Algebra.smul_def]
              refine (L' ⊔ FZ).mul_mem (le_sup_right (a := L') ?_) hy
              exact ⟨z, rfl⟩ }
        let W : Submodule Z M := W'.map ι.toLinearMap
        refine eq_top_iff.mpr fun x _ => ?_
        obtain ⟨y, hy, hyx⟩ := hLA W (fun a ha => by
          obtain ⟨u, huS, hu⟩ := hxunit a ha
          exact ⟨(u : L), le_sup_left (b := FZ) (hSmem u huS), hu⟩) x
        have hxy : y = x := hιinj hyx
        rw [← hxy]
        exact hy
      exact degree_prime_to_p L' FZ hsup (hFZ ▸ hZp)
    have h1 := finrank_cent_mul_finrank ι₂
    have h2 := finrank_cent_mul_finrank ι'
    have t1 := Module.finrank_mul_finrank K L' (Cent ι₂)
    have t2 := Module.finrank_mul_finrank K L (Cent ι')
    have t3 := Module.finrank_mul_finrank K L' L
    have hpos : 0 < finrank K L' := Module.finrank_pos
    have hX : finrank L' (Cent ι₂) = finrank L (Cent ι') * finrank L' L ^ 2 := by
      have e : finrank L' (Cent ι₂) * finrank K L' * finrank K L' =
          finrank L (Cent ι') * finrank L' L ^ 2 * finrank K L' * finrank K L' := by
        calc finrank L' (Cent ι₂) * finrank K L' * finrank K L'
            = finrank K (Cent ι₂) * finrank K L' := by rw [← t1]; ring
          _ = finrank K (Cent ι') * finrank K L := by rw [h1, h2]
          _ = finrank L (Cent ι') * finrank L' L ^ 2 * finrank K L' * finrank K L' := by
              rw [← t2, ← t3]; ring
      exact Nat.eq_of_mul_eq_mul_right hpos (Nat.eq_of_mul_eq_mul_right hpos e)
    rw [hX]
    intro h
    rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · exact hd h
    · exact hdeg (hp.dvd_of_dvd_pow h)
  refine ⟨k', hk', L', inferInstance, inferInstance, inferInstance, hGal, H, inferInstance,
    inferInstance, θ, A, inferInstance, ι₂, hk'k, hcomm, hθ, hA, hPA, fun a ha => ?_,
    fun g x => ?_, hd₂, hcard⟩
  · obtain ⟨u, huS, hu⟩ := hxunit a ha
    exact ⟨⟨(u : L), hSmem u huS⟩, hrel a _ hu⟩
  · exact ⟨⟨φ g x, hstab (φ g) (hσS g) x x.2⟩, hφ g x⟩

end MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal
