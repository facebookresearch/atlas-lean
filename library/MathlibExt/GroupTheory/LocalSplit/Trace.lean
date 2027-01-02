/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.LocalSplit.Images
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.NormNum

/-!
# Transfer of projection traces between two weights

On functions on the plane we can average with a formal fifth root of unity, then specialize
the root in two ways. An idempotent defined over the localized integers gives the same trace
after either specialization, because the trace before specialization is a natural number.
-/

namespace LocalSplit

open Finset Polynomial

noncomputable section

public scoped instance instPrimeField : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance instPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Reduction of the local coefficient ring modulo eleven. -/
@[expose] public def residue : A →+* K :=
  IsLocalization.lift (M := (Ideal.span {(11 : ℤ)}).primeCompl) (g := Int.castRingHom K) fun y => by
    apply isUnit_iff_ne_zero.mpr
    exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd y.val 11).mp
      (fun h => y.property (Ideal.mem_span_singleton.mpr h))

/-- The row vectors on which the group acts on the right. -/
public abbrev Plane := Fin 2 → K

variable {S : Type} [CommRing S]

/-- The representation by precomposition on functions on the plane. -/
@[expose] public def action (S : Type) [CommRing S] : G →* Module.End S (Plane → S) where
  toFun g :=
    { toFun := fun f v => f (Matrix.vecMul v g.val)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by
    apply LinearMap.ext; intro f; funext v
    change f (Matrix.vecMul v (1 : G).val) = f v
    simp
  map_mul' g h := by
    apply LinearMap.ext; intro f; funext v
    change f (Matrix.vecMul v (g * h).val) = f (Matrix.vecMul (Matrix.vecMul v g.val) h.val)
    rw [Matrix.vecMul_vecMul, Matrix.SpecialLinearGroup.coe_mul]

/-- Extend the action linearly, specializing the coefficients by `φ`. -/
@[expose] public def act (φ : A →+* S) : R →+* Module.End S (Plane → S) :=
  ((MonoidAlgebra.lift S _ G (action S)).toRingHom).comp (MonoidAlgebra.mapRingHom G φ)

public lemma act_single (φ : A →+* S) (g : G) (x : A) :
    act φ (MonoidAlgebra.single g x) = φ x • action S g := by
  change MonoidAlgebra.lift S _ G (action S) (MonoidAlgebra.mapRingHom G φ _) = _
  rw [MonoidAlgebra.mapRingHom_single, MonoidAlgebra.lift_single]

public lemma act_basis (φ : A →+* S) (g : G) : act φ (basisElem g) = action S g := by
  change act φ (MonoidAlgebra.single g 1) = _
  rw [act_single, map_one, one_smul]

/-- Precomposition by the scalar `2`, weighted by `z`. -/
@[expose] public def shift (z : S) : Module.End S (Plane → S) where
  toFun f v := z * f ((2 : K) • v)
  map_add' f g := by ext; simp [mul_add]
  map_smul' r f := by ext; simp [mul_left_comm]

private lemma shift_pow (z : S) (i : ℕ) (f : Plane → S) (v : Plane) :
    (shift z ^ i) f v = z ^ i * f ((2 : K) ^ i • v) := by
  induction i generalizing v with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change z * (shift z ^ i) f ((2 : K) • v) = _
    rw [ih, smul_smul, pow_succ (2 : K), pow_succ' z, mul_assoc]

private lemma shift_order {z : S} (hz : z ^ 5 = 1) : shift z ^ 10 = 1 := by
  apply LinearMap.ext; intro f; funext v
  rw [shift_pow, show z ^ 10 = 1 by rw [show 10 = 5 * 2 from rfl, pow_mul, hz, one_pow],
    show (2 : K) ^ 10 = 1 by decide, one_mul, one_smul, one_apply_eq_self]

private lemma comm_shift (φ : A →+* S) (z : S) (r : R) : Commute (act φ r) (shift z) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact Commute.zero_left _
  | add x y hx hy => rw [map_add]; exact hx.add_left hy
  | single g x =>
    rw [act_single]
    apply Commute.smul_left
    change action S g * shift z = shift z * action S g
    apply LinearMap.ext; intro f; funext v
    change z * f ((2 : K) • (Matrix.vecMul v g.val)) = z * f (Matrix.vecMul ((2 : K) • v) g.val)
    rw [Matrix.smul_vecMul]

/-- For a ring homomorphism `φ : A →+* S` to a commutative ring and `z : S`, the weighted
average of precomposition by `2 ^ i` for `0 ≤ i < 10`, with weights `z ^ i` and normalization
by the image under `φ` of the inverse of ten. When `z ^ 5 = 1`, this is a projection onto
the functions fixed by `shift z`. -/
@[expose] public def weight (φ : A →+* S) (z : S) : Module.End S (Plane → S) :=
  avg 10 (φ (↑(unitCast 10 (by decide)).unit⁻¹)) (shift z)

private lemma normal (φ : A →+* S) :
    φ (↑(unitCast 10 (by decide)).unit⁻¹) * (↑(10 : ℕ) : S) = 1 := by
  rw [← map_natCast φ, ← map_mul, (unitCast 10 (by decide)).val_inv_mul, map_one]

public lemma weight_fixed (φ : A →+* S) {z : S} (hz : z ^ 5 = 1) :
    shift z * weight φ z = weight φ z := mul_avg (shift_order hz) _

public lemma weight_comm (φ : A →+* S) (z : S) (r : R) : Commute (act φ r) (weight φ z) :=
  (Commute.sum_right _ _ _ fun i _ => (comm_shift φ z r).pow_right i).smul_right _

public lemma weighted_idem (φ : A →+* S) {z : S} (hz : z ^ 5 = 1) {r : R}
    (hr : IsIdempotentElem r) : IsIdempotentElem (act φ r * weight φ z) :=
  IsIdempotentElem.mul_of_commute (weight_comm φ z r) (hr.map _)
    (avg_idem (normal φ) (shift_order hz))

public lemma weight_apply {z : S} (φ : A →+* S) {f : Plane → S} (hf : shift z f = f) :
    weight φ z f = f := by
  have hi (i : ℕ) : (shift z ^ i) f = f := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, mul_apply_eq_comp, hf, ih]
  rw [weight, avg, LinearMap.smul_apply, LinearMap.sum_apply]
  simp only [hi, sum_const, card_range, ← Nat.cast_smul_eq_nsmul S, smul_smul, normal, one_smul]

private lemma map_act (φ : A →+* S) (ψ : S →+* K) (r : R) (f : Plane → S) (v : Plane) :
    ψ (act φ r f v) = act (ψ.comp φ) r (ψ ∘ f) v := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, Pi.add_apply, hx, hy]
  | single g x =>
    rw [act_single, act_single]
    change ψ (φ x * f (Matrix.vecMul v g.val)) = ψ (φ x) * ψ (f (Matrix.vecMul v g.val))
    rw [map_mul]

private lemma map_weight (φ : A →+* S) (ψ : S →+* K) (z : S) (f : Plane → S) :
    ψ ∘ (weight φ z f) = weight (ψ.comp φ) (ψ z) (ψ ∘ f) := by
  funext v
  simp only [Function.comp_apply, weight, avg, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, LinearMap.sum_apply, Finset.sum_apply, shift_pow, map_mul, map_sum, map_pow,
    RingHom.comp_apply]

private lemma map_projection (φ : A →+* S) (ψ : S →+* K) (z : S) (r : R) :
    ψ.mapMatrix (LinearMap.toMatrix' (act φ r * weight φ z)) =
      LinearMap.toMatrix' (act (ψ.comp φ) r * weight (ψ.comp φ) (ψ z)) := by
  ext i j
  have hs : ψ ∘ (Pi.single j 1 : Plane → S) = (Pi.single j 1 : Plane → K) := by
    funext x
    simp [Pi.single_apply, apply_ite ψ]
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix'_apply,
    LinearMap.toMatrix'_apply, mul_apply_eq_comp, mul_apply_eq_comp, map_act, map_weight, hs]

private lemma trace_nat [IsDomain S] {M : Matrix Plane Plane S} (hM : IsIdempotentElem M) :
    ∃ n : ℕ, M.trace = n := by
  let L := FractionRing S
  let ι := algebraMap S L
  let N := ι.mapMatrix M
  have hN : IsIdempotentElem N := hM.map ι.mapMatrix
  have hp : IsIdempotentElem N.toLin' := by
    change N.toLin' ∘ₗ N.toLin' = N.toLin'
    rw [← Matrix.toLin'_mul, hN.eq]
  refine ⟨Module.finrank L (LinearMap.range N.toLin'), IsFractionRing.injective S L ?_⟩
  rw [map_natCast, AddMonoidHom.map_trace]
  change N.trace = _
  rw [← Matrix.trace_toLin'_eq]
  exact (LinearMap.IsIdempotentElem.isProj_range _ hp).trace

private lemma compare (φ : A →+* S) (ψ : S →+* K) (hφ : ψ.comp φ = residue) (z : S) (r : R)
    (n : ℕ) (hn : (LinearMap.toMatrix' (act φ r * weight φ z)).trace = n) :
    LinearMap.trace K _ (act residue r * weight residue (ψ z)) = n := by
  have h := congrArg ψ hn
  rw [map_natCast, AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, map_projection, hφ,
    ← Matrix.trace_toLin'_eq, Matrix.toLin'_toMatrix'] at h
  exact h

private abbrev poly := cyclotomic 5 A

private lemma poly_prime : Prime poly := by
  let ι : A →+* ℚ := IsLocalization.lift (M := (Ideal.span {(11 : ℤ)}).primeCompl)
    (g := Int.castRingHom ℚ) fun y => by
      apply isUnit_iff_ne_zero.mpr
      have h : y.val ≠ 0 := fun he => y.property (he ▸ Ideal.zero_mem _)
      change (y.val : ℚ) ≠ 0
      exact_mod_cast h
  apply Irreducible.prime
  apply Monic.irreducible_of_irreducible_map ι _ (cyclotomic.monic 5 A)
  rw [map_cyclotomic]
  exact cyclotomic.irreducible_rat (by decide)

private lemma root_pow : (AdjoinRoot.root poly) ^ 5 = 1 := by
  have h := congrArg (eval₂ (AdjoinRoot.of poly) (AdjoinRoot.root poly))
    (cyclotomic_prime_mul_X_sub_one A 5)
  rw [eval₂_mul, AdjoinRoot.eval₂_root poly, zero_mul, eval₂_sub, eval₂_pow, eval₂_X,
    eval₂_one] at h
  exact sub_eq_zero.mp h.symm

private lemma root_mod (z : K) (hz : z ^ 5 = 1) (hne : z ≠ 1) : eval₂ residue z poly = 0 := by
  have h := congrArg (eval₂ residue z) (cyclotomic_prime_mul_X_sub_one A 5)
  simp only [eval₂_mul, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one, hz, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)

/-- Idempotents in the localized group ring have equal traces on the scalar weights of
homogeneous degree two and four. The inverse eigenvalues in the residue field are 3 and 9. -/
public theorem trace_transfer {r : R} (hr : IsIdempotentElem r) :
    LinearMap.trace K _ (act residue r * weight residue 3) =
      LinearMap.trace K _ (act residue r * weight residue 9) := by
  let : IsDomain (AdjoinRoot poly) := AdjoinRoot.isDomain_of_prime poly_prime
  let φ := AdjoinRoot.of poly
  let z := AdjoinRoot.root poly
  have hi : IsIdempotentElem (LinearMap.toMatrix' (act φ r * weight φ z)) := by
    unfold IsIdempotentElem
    rw [← LinearMap.toMatrix'_mul, (weighted_idem φ root_pow hr).eq]
  obtain ⟨n, hn⟩ := trace_nat hi
  have specialize (x : K) (hx : eval₂ residue x poly = 0) :
      LinearMap.trace K _ (act residue r * weight residue x) = n := by
    have hφ : (AdjoinRoot.lift residue x hx).comp φ = residue := by
      ext a
      exact AdjoinRoot.lift_of hx
    have h := compare φ (AdjoinRoot.lift residue x hx) hφ z r n hn
    rw [show AdjoinRoot.lift residue x hx z = x from AdjoinRoot.lift_root hx] at h
    exact h
  exact (specialize 3 (root_mod _ (by decide) (by decide))).trans
    (specialize 9 (root_mod _ (by decide) (by decide))).symm

end

end LocalSplit
