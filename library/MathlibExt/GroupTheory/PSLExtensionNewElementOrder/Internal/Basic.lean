/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.Tactic.Group
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.FieldTheory.Separable

/-!
# Norm tests for groups with a prescribed quotient

Let a finite group `G` map onto `Q` with a nontrivial kernel. For a common prime divisor `r` of
the orders of `Q` and the kernel, `NormTest Q r` asks for a nontrivial cyclic norm on each finite
nonzero elementary abelian `r`-group with a `Q`-action. The cyclic subgroup must have order `m`
such that no element order in `Q` is divisible by `r * m`. If the test holds at every such prime,
`reduce_kernel` gives an element order of `G` absent from `Q`.

For projective special linear groups over finite fields in dimension at least three,
`missing_large` excludes extra primes other than the characteristic for sufficiently large orders
prime to the characteristic.
-/

@[expose] public section

open scoped MatrixGroups

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder

section BoundScope
open Module LinearMap
open scoped IsMulCommutative

section Bound

variable {F V : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V]
  [Finite V] [FiniteDimensional F V] [Nontrivial V]

omit [Finite F] [FiniteDimensional F V] in
/-- On a finite nonzero space with no proper nonzero `T`-invariant subspace, the norm power acts by
the determinant, a nonzero `T` has period dividing the number of nonzero vectors, and there exists a
subalgebra containing `T` with surjective determinant and at most as many elements as the space. -/
theorem irreducible_with_norm (T : End F V)
    (hi : ∀ W : Submodule F V, (∀ v ∈ W, T v ∈ W) → W ≠ ⊥ → W = ⊤) :
    T ^ (∑ i ∈ Finset.range (finrank F V), Nat.card F ^ i) = LinearMap.det T • (1 : End F V) ∧
    (T ≠ 0 → T ^ (Nat.card V - 1) = 1) ∧
    ∃ B : Subalgebra F (End F V), T ∈ B ∧ Nat.card B ≤ Nat.card V ∧
      ∀ c : F, ∃ b ∈ B, LinearMap.det b = c := by
  classical
  let B := Algebra.adjoin F ({T} : Set (End F V))
  have hT : T ∈ B := Algebra.self_mem_adjoin_singleton _ _
  let ev (v : V) : B →ₗ[F] V := (LinearMap.applyₗ (R := F) v).comp B.val.toLinearMap
  have hs (v : V) (hv : v ≠ 0) : Function.Surjective (ev v) := by
    apply LinearMap.range_eq_top.mp
    apply hi
    · rintro _ ⟨x, rfl⟩
      exact ⟨⟨T, hT⟩ * x, rfl⟩
    · intro he
      have : v ∈ LinearMap.range (ev v) := ⟨1, rfl⟩
      exact hv (by simpa [he] using this)
  have hz (v : V) (hv : v ≠ 0) (b : B) (hb : (b : End F V) v = 0) : b = 0 := by
    apply Subtype.ext
    ext w
    obtain ⟨x, rfl⟩ := hs v hv w
    change ((b * x : B) : End F V) v = 0
    rw [mul_comm]
    change (x : End F V) ((b : End F V) v) = 0
    rw [hb, map_zero]
  have hinj (v : V) (hv : v ≠ 0) : Function.Injective (ev v) := by
    exact LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (hz v hv))
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let e := LinearEquiv.ofBijective (ev v) ⟨hinj v hv, hs v hv⟩
  have : NoZeroDivisors B := by
    constructor
    intro a b hab
    by_cases h : (b : End F V) v = 0
    · exact Or.inr (hz v hv b h)
    · exact Or.inl (hz _ h a (congrArg (ev v) hab))
  have : IsDomain B := NoZeroDivisors.to_isDomain B
  have : Finite B := Finite.of_injective _ (hinj v hv)
  let _ : Field B := (Finite.isField_of_domain B).toField
  have hconj (b : B) : e.toLinearMap ∘ₗ Algebra.lmul F B b ∘ₗ e.symm.toLinearMap = (b :
    End F V) := by
    ext w
    obtain ⟨x, rfl⟩ := e.surjective w
    simp only [comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rfl
  constructor
  · let t : B := ⟨T,hT⟩
    have hd : Algebra.norm F t = LinearMap.det T := by
      rw [Algebra.norm_apply, ← det_conj _ e, hconj]
    have h := FiniteField.algebraMap_norm_eq_pow_sum F B t
    rw [e.finrank_eq,hd,Algebra.algebraMap_eq_smul_one] at h
    exact congrArg (fun b : B => b.val) h.symm
  constructor
  · intro hne
    let _ := Fintype.ofFinite B
    have hn : (⟨T,hT⟩ : B) ≠ 0 := fun heq => hne (congrArg Subtype.val heq)
    rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
    exact congrArg (fun b : B => b.val) (FiniteField.pow_card_sub_one_eq_one _ hn)
  refine ⟨B, hT, (Nat.card_congr e.toEquiv).le, ?_⟩
  intro c
  obtain ⟨b, hb⟩ := FiniteField.norm_surjective F B c
  refine ⟨b, b.2, ?_⟩
  rw [← hconj b, det_conj]
  exact hb

omit [Finite F] [FiniteDimensional F V] in
/-- On a finite nonzero irreducible space the field model supplies all determinants and bounds the
period of nonzero `T`. -/
theorem irreducible_algebra (T : End F V)
    (hi : ∀ W : Submodule F V, (∀ v ∈ W, T v ∈ W) → W ≠ ⊥ → W = ⊤) :
    (T ≠ 0 → T ^ (Nat.card V - 1) = 1) ∧
    ∃ B : Subalgebra F (End F V), T ∈ B ∧ Nat.card B ≤ Nat.card V ∧
      ∀ c : F, ∃ b ∈ B, LinearMap.det b = c := (irreducible_with_norm T hi).2

omit [Finite F] [Finite V] [FiniteDimensional F V] [Nontrivial V] in
/-- Pointwise form of `Module.End.pow_restrict`: restriction commutes with taking powers. -/
theorem restrict_power (T : End F V) (W : Submodule F V) (hw : ∀ v ∈ W, T v ∈ W)
    (i : ℕ) (v : W) : ((T.restrict hw ^ i : End F W) v : V) = (T ^ i) v := by
  rw [Module.End.pow_restrict i hw]
  rfl

omit [Finite F] [Finite V] [FiniteDimensional F V] [Nontrivial V] in
/-- An invariant subspace of an endomorphism of finite order prime to the characteristic has an
invariant complement, by `Module.End.isSemisimple_of_squarefree_aeval_eq_zero`. -/
theorem cyclic_complement (T : End F V) {m : ℕ} (hm : (m : F) ≠ 0) (hT : T ^ m = 1)
    (W : Submodule F V) (hw : ∀ v ∈ W, T v ∈ W) :
    ∃ U : Submodule F V, IsCompl W U ∧ ∀ v ∈ U, T v ∈ U := by
  have hs : T.IsSemisimple := Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (1 : F) hm one_ne_zero).squarefree (by simp [hT])
  obtain ⟨U, hU, h⟩ := Module.End.isSemisimple_iff.mp hs W hw
  exact ⟨U, h, hU⟩

omit [Finite F] in
/-- On a finite nonzero space, if `T ^ m = 1` and `m` is nonzero in the field, `T` belongs to a
subalgebra with at most as many elements as the space and with surjective determinant. -/
theorem semisimple_algebra (T : End F V) {m : ℕ} (hm : (m : F) ≠ 0) (hT : T ^ m = 1) :
    ∃ B : Subalgebra F (End F V), T ∈ B ∧ Nat.card B ≤ Nat.card V ∧
      ∀ c : F, ∃ b ∈ B, LinearMap.det b = c := by
  classical
  induction hn : finrank F V using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases hi : ∀ W : Submodule F V, (∀ v ∈ W, T v ∈ W) → W ≠ ⊥ → W = ⊤
    · exact (irreducible_algebra T hi).2
    simp only [not_forall, exists_prop] at hi
    obtain ⟨W, hw, hw₀, hw₁⟩ := hi
    obtain ⟨U, hc, hu⟩ := cyclic_complement T hm hT W hw
    have hu₀ : U ≠ ⊥ := fun h => hw₁ (by simpa [h] using hc.sup_eq_top)
    have hu₁ : U ≠ ⊤ := fun h => hw₀ (by simpa [h] using hc.inf_eq_bot)
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw₀
    have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hu₀
    have hr (L : Submodule F V) (hl : ∀ v ∈ L, T v ∈ L) : (T.restrict hl) ^ m = 1 := by
      ext v
      rw [restrict_power, hT]
      rfl
    obtain ⟨B, hb, hcb, hdb⟩ := ih _ (hn ▸ Submodule.finrank_lt hw₁) (T.restrict hw) (hr W hw) rfl
    obtain ⟨C, hc', hcc, _⟩ := ih _ (hn ▸ Submodule.finrank_lt hu₁) (T.restrict hu) (hr U hu) rfl
    let e := W.prodEquivOfIsCompl U hc
    let φ := (e.conjAlgEquiv F).toAlgHom.comp (prodMapAlgHom F W U)
    let D := (B.prod C).map φ
    refine ⟨D, Subalgebra.mem_map.mpr ⟨(T.restrict hw, T.restrict hu), ⟨hb, hc'⟩, ?_⟩, ?_, ?_⟩
    · ext v
      obtain ⟨x, rfl⟩ := e.surjective v
      change e (((T.restrict hw).prodMap (T.restrict hu)) (e.symm (e x))) = T (e x)
      rw [e.symm_apply_apply]
      simp only [e, Submodule.coe_prodEquivOfIsCompl', map_add]
      rfl
    · have : Finite (End F V) := Finite.of_injective (fun f : End F V => (f : V → V))
        DFunLike.coe_injective
      let ψ : B × C → D := fun x => ⟨φ (x.1, x.2), Subalgebra.mem_map.mpr
        ⟨(x.1, x.2), ⟨x.1.2, x.2.2⟩, rfl⟩⟩
      have hs : Function.Surjective ψ := by
        rintro ⟨z, hz⟩
        obtain ⟨⟨a, b⟩, ha, rfl⟩ := Subalgebra.mem_map.mp hz
        exact ⟨(⟨a, ha.1⟩, ⟨b, ha.2⟩), rfl⟩
      have : Finite B := Finite.of_injective (fun f : B => ((f : End F W) : W → W))
        (DFunLike.coe_injective.comp Subtype.val_injective)
      have : Finite C := Finite.of_injective (fun f : C => ((f : End F U) : U → U))
        (DFunLike.coe_injective.comp Subtype.val_injective)
      apply (Nat.card_le_card_of_surjective ψ hs).trans
      rw [Nat.card_prod, ← Nat.card_congr e.toEquiv, Nat.card_prod]
      exact Nat.mul_le_mul hcb hcc
    · intro c
      obtain ⟨b, hB, hdet⟩ := hdb c
      refine ⟨φ (b, 1), Subalgebra.mem_map.mpr ⟨(b, 1), ⟨hB, C.one_mem⟩, rfl⟩, ?_⟩
      change LinearMap.det (e.toLinearMap ∘ₗ (b.prodMap (1 : End F U)) ∘ₗ e.symm.toLinearMap) = c
      rw [det_conj, det_prodMap, hdet, map_one, mul_one]

end Bound

open Matrix.SpecialLinearGroup

/-- The natural representation of the special linear group by endomorphisms. -/
abbrev linSL (n : ℕ) (F : Type) [Field F] : SL(n, F) →* End F (Fin n → F) :=
  DistribMulAction.toModuleEnd F (Fin n → F)

/-- By `Module.End.pow_restrict` the restriction of an action inherits each period. -/
lemma period_restrict {F V : Type} [Field F] [AddCommGroup V] [Module F V] {m : ℕ}
    (T : End F V) (L : Submodule F V) (hl : ∀ v ∈ L, T v ∈ L)
    (ht : T ^ m = 1) : T.restrict hl ^ m = 1 := by
  rw [Module.End.pow_restrict]; ext; simp [ht]

section Spectrum
variable {F : Type} [Field F] [Finite F] {n : ℕ}

private theorem prime_to_char_bound (y : PSL(n, F)) (hn : 0 < n)
    (hchar : ((orderOf y * Nat.card Fˣ : ℕ) : F) ≠ 0) :
    orderOf y * Nat.card (Subgroup.center SL(n, F)) * Nat.card Fˣ ≤ Nat.card F ^ n := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  let π := QuotientGroup.mk' (Subgroup.center SL(n, F))
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(n, F)) y
  let L := linSL n F
  have hL : Function.Injective L := fun _ _ h => Subtype.ext (Matrix.toLin'.injective h)
  have hdet (a : SL(n, F)) : LinearMap.det (L a) = 1 :=
    (LinearMap.det_toLin' _).trans a.det_coe
  have hzero (z : Subgroup.center SL(n, F)) : π z = 1 := (QuotientGroup.eq_one_iff _).mpr z.2
  have hZ : x ^ orderOf (π x) ∈ Subgroup.center SL(n, F) := by
    apply (QuotientGroup.eq_one_iff _).mp
    change π (x ^ orderOf (π x)) = 1
    rw [map_pow, pow_orderOf_eq_one]
  have hpow : (L x) ^ (orderOf (π x) * Nat.card Fˣ) = 1 := by
    rw [pow_mul, ← map_pow]
    change (Matrix.toLin' ((x ^ orderOf (π x)).val)) ^ _ = _
    rw [← Matrix.toLin'_pow, eq_scalar_center_equiv_rootsOfUnity ⟨_, hZ⟩, ← map_pow]
    let a : Fˣ := (center_equiv_rootsOfUnity (⟨_, hZ⟩ : Subgroup.center SL(n, F))).val
    have ha : (a : F) ^ Nat.card Fˣ = 1 := by
      rw [← Units.val_pow_eq_pow_val, pow_card_eq_one']
      rfl
    rw [ha, map_one, Matrix.toLin'_one]
    rfl
  obtain ⟨B, hx, hcard, hd⟩ := semisimple_algebra (L x) hchar hpow
  have hz (z : Subgroup.center SL(n, F)) : L z ∈ B := by
    change Matrix.toLin' z.val.val ∈ B
    rw [eq_scalar_center_equiv_rootsOfUnity z, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
      map_smul, Matrix.toLin'_one]
    exact B.smul_mem B.one_mem _
  choose b hb hdb using hd
  let A := Fin (orderOf (π x)) × Subgroup.center SL(n, F)
  let a (u : A) := x ^ u.1.val * u.2.val
  have ha (u : A) : L (a u) ∈ B := by
    rw [show a u = _ from rfl, map_mul, map_pow]
    exact B.mul_mem (B.pow_mem hx _) (hz u.2)
  let f (u : A × Fˣ) : B := ⟨L (a u.1) * b u.2, B.mul_mem (ha _) (hb _)⟩
  have hinj : Function.Injective f := by
    rintro ⟨⟨i, z⟩, c⟩ ⟨⟨j, w⟩, d⟩ he
    have h := congrArg Subtype.val he
    change L (x ^ i.val * z.val) * b c = L (x ^ j.val * w.val) * b d at h
    have hh := congrArg (fun t : End F (Fin n → F) => LinearMap.det t) h
    rw [map_mul, map_mul (LinearMap.det : End F (Fin n → F) →* F), hdet, hdet, hdb, hdb,
      one_mul, one_mul] at hh
    obtain rfl : c = d := Units.ext hh
    have hu : IsUnit (b c) := (LinearMap.isUnit_iff_isUnit_det _).mpr (by rw [hdb]; exact c.isUnit)
    have h' := hL (hu.mul_right_cancel h)
    have hh' := congrArg π h'
    rw [map_mul, map_mul, hzero, hzero, mul_one, mul_one, map_pow, map_pow] at hh'
    obtain rfl : i = j := Fin.ext (pow_injOn_Iio_orderOf i.isLt j.isLt hh')
    obtain rfl : z = w := Subtype.ext (mul_left_cancel h')
    rfl
  have : Finite (End F (Fin n → F)) := Finite.of_injective
    (fun t : End F (Fin n → F) => (t : _ → _)) DFunLike.coe_injective
  have h := (Nat.card_le_card_of_injective f hinj).trans hcard
  simpa only [A, Nat.card_prod, Nat.card_fin, Nat.card_fun] using h

end Spectrum
end BoundScope

section Reduction

open Subgroup

variable {Q : Type} [Group Q]

/-- No element of the base group has order divisible by this enlarged order. -/
def Missing (r : ℕ) (x : Q) : Prop := ∀ y : Q, ¬ r * orderOf x ∣ orderOf y

/-- Test norms on finite nontrivial abelian groups of exponent dividing `r`, written
multiplicatively. -/
def NormTest (Q : Type) [Group Q] (r : ℕ) : Prop :=
  ∀ (V : Type) [CommGroup V] [Finite V] [Nontrivial V], (∀ v : V, v ^ r = 1) →
    ∀ ρ : Q →* MulAut V, ∃ x : Q, Missing r x ∧
      ∃ v : V, (∏ i ∈ Finset.range (orderOf x), ρ (x ^ i) v) ≠ 1

/-- A fixed-point-free complement criterion with a test for trivial subgroup actions. -/
def ComplementTest (Q : Type) [Group Q] (r : ℕ) : Prop :=
  ∃ (U : Subgroup Q) (x : Q), ¬ r ∣ Nat.card U ∧ Missing r x ∧
    (∀ i : ℕ, 0 < i → i < orderOf x → ∃ e : Equiv.Perm U,
      ∀ u : U, (u : Q) * x ^ i * (u : Q)⁻¹ = (e u : Q) * x ^ i) ∧
    ∃ y ∈ normalClosure (U : Set Q), ¬ r ∣ orderOf y ∧ Missing r y

private theorem norm_of_fixed {V : Type} [CommGroup V] {r : ℕ} (hr : r.Prime)
    (hexp : ∀ v : V, v ^ r = 1) (ρ : Q →* MulAut V)
    {y : Q} (hy : ¬ r ∣ orderOf y) {v : V} (hv : v ≠ 1) (hfix : ρ y v = v) :
    (∏ i ∈ Finset.range (orderOf y), ρ (y ^ i) v) ≠ 1 := by
  have hv' (i : ℕ) : ρ (y ^ i) v = v := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, map_mul, MulAut.mul_apply, hfix, ih]
  simp only [hv', Finset.prod_const, Finset.card_range]
  intro h
  exact hv ((pow_eq_one_iff_of_coprime (hr.coprime_iff_not_dvd.mpr hy)).mp ⟨hexp v, h⟩)

private theorem vanishing_norm_forces_trivial [Finite Q] {r : ℕ} (hr : r.Prime)
    {V : Type} [CommGroup V] (hexp : ∀ v : V, v ^ r = 1) (ρ : Q →* MulAut V)
    (U : Subgroup Q) (x : Q) (hcard : ¬ r ∣ Nat.card U)
    (he : ∀ i : ℕ, 0 < i → i < orderOf x → ∃ e : Equiv.Perm U,
      ∀ u : U, (u : Q) * x ^ i * (u : Q)⁻¹ = (e u : Q) * x ^ i)
    (hzero : ∀ v : V, (∏ i ∈ Finset.range (orderOf x), ρ (x ^ i) v) = 1) :
    U ≤ ρ.ker := by
  classical
  let := Fintype.ofFinite U
  intro a ha
  apply MonoidHom.mem_ker.mpr
  ext v
  let A (i : ℕ) := ∏ u : U, ρ ((u : Q) * x ^ i * (u : Q)⁻¹) v
  have hA : (∏ i ∈ Finset.range (orderOf x), A i) = 1 := by
    unfold A
    rw [Finset.prod_comm]
    apply Finset.prod_eq_one
    intro u _
    simp only [map_mul, MulAut.mul_apply, mul_assoc]
    rw [← map_prod, hzero, map_one]
  have hi (i : ℕ) (hi₀ : 0 < i) (hi : i < orderOf x) : ρ a (A i) = A i := by
    obtain ⟨e, he⟩ := he i hi₀ hi
    unfold A
    rw [map_prod]
    apply Fintype.prod_equiv ((e.trans (Equiv.mulLeft (⟨a, ha⟩ : U))).trans e.symm)
    intro u
    rw [he, he, ← MulAut.mul_apply, ← map_mul, ← mul_assoc]
    simp
  let S := (Finset.range (orderOf x)).erase 0
  have hS : ρ a (∏ i ∈ S, A i) = ∏ i ∈ S, A i := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun i hi' => hi i (Nat.pos_of_ne_zero
      (Finset.mem_erase.mp hi').1) (Finset.mem_range.mp (Finset.mem_erase.mp hi').2)
  have hz : A 0 * (∏ i ∈ S, A i) = 1 :=
    (Finset.mul_prod_erase _ _ (Finset.mem_range.mpr (orderOf_pos x))).trans hA
  have hz' := congrArg (ρ a) hz
  rw [map_mul, hS, map_one] at hz'
  have hfix := mul_right_cancel (hz'.trans hz.symm)
  have heq : A 0 = v ^ Nat.card U := by simp [A, Nat.card_eq_fintype_card]
  rw [heq, map_pow] at hfix
  change ρ a v = v
  apply div_eq_one.mp
  apply (pow_eq_one_iff_of_coprime (hr.coprime_iff_not_dvd.mpr hcard)).mp
  exact ⟨hexp _, by rw [div_pow, div_eq_one]; exact hfix⟩

/-- For a finite group the fixed-point-free complement test implies the norm test at a prime. -/
theorem norm_of_complement [Finite Q] {r : ℕ} (hr : r.Prime)
    (h : ComplementTest Q r) : NormTest Q r := by
  intro V _ _ _ hexp ρ
  obtain ⟨U, x, hcard, hx, he, y, hyU, hy, hmiss⟩ := h
  by_cases hz : ∀ v : V, (∏ i ∈ Finset.range (orderOf x), ρ (x ^ i) v) = 1
  · have hu := vanishing_norm_forces_trivial hr hexp ρ U x hcard he hz
    have hker : ρ y = 1 := normalClosure_le_normal (N := ρ.ker) hu hyU
    obtain ⟨v, hv⟩ := exists_ne (1 : V)
    exact ⟨y, hmiss, v, norm_of_fixed hr hexp ρ hy hv (by rw [hker]; rfl)⟩
  · exact ⟨x, hx, not_forall.mp hz⟩

variable [Finite Q]

private theorem elementary_kernel {G : Type} [Group G] [Finite G]
    (f : G →* Q) (hf : Function.Surjective f) (hn : f.ker ≠ ⊥)
    {r : ℕ} (hr : r.Prime) (ht : NormTest Q r)
    (hab : ∀ a b : f.ker, a * b = b * a) (hexp : ∀ a : f.ker, a ^ r = 1) :
    ∃ g : G, ∀ y : Q, orderOf y ≠ orderOf g := by
  let : CommGroup f.ker := { (inferInstance : Group f.ker) with mul_comm := hab }
  have := f.ker.nontrivial_iff_ne_bot.mpr hn
  have : Fact r.Prime := ⟨hr⟩
  let c := MulAut.conjNormal (H := f.ker)
  have hc : f.ker ≤ c.ker := by
    intro a ha
    apply MonoidHom.mem_ker.mpr
    ext b
    change a * (b : G) * a⁻¹ = b
    have h := congrArg Subtype.val (hab ⟨a, ha⟩ b)
    change a * (b : G) = b * a at h
    rw [h, mul_inv_cancel_right]
  let ρ := f.liftOfSurjective hf ⟨c, hc⟩
  have hρ (g : G) : ρ (f g) = c g := by simp [ρ]
  obtain ⟨x, hx, v, hv⟩ := ht f.ker hexp ρ
  obtain ⟨a, rfl⟩ := hf x
  have hp (m : ℕ) : ((v : G) * a) ^ m =
      ((∏ i ∈ Finset.range m, ρ (f a ^ i) v : f.ker) : G) * a ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, Finset.prod_range_succ, coe_mul, ← map_pow, hρ,
        pow_succ, show (c (a ^ m) v : G) = a ^ m * (v : G) * (a ^ m)⁻¹ from rfl]
      group
  obtain ⟨b, hb, hne⟩ : ∃ b : G, f b = f a ∧ b ^ orderOf (f a) ≠ 1 := by
    by_cases ha : a ^ orderOf (f a) = 1
    · refine ⟨(v : G) * a, by rw [map_mul, MonoidHom.mem_ker.mp v.2, one_mul], ?_⟩
      rw [hp, ha, mul_one]
      exact fun he => hv (Subtype.ext he)
    exact ⟨a, rfl, ha⟩
  have hbk : b ^ orderOf (f a) ∈ f.ker := by
    rw [MonoidHom.mem_ker, map_pow, hb, pow_orderOf_eq_one]
  have hord : orderOf (b ^ orderOf (f a)) = r :=
    orderOf_eq_prime (congrArg Subtype.val (hexp ⟨_, hbk⟩)) hne
  have hd : orderOf (f a) ∣ orderOf b := hb ▸ orderOf_map_dvd f b
  rw [orderOf_pow_of_dvd (orderOf_pos _).ne' hd] at hord
  refine ⟨b, fun y hy => hx y ?_⟩
  rw [hy, ← hord, Nat.div_mul_cancel hd]

private lemma ker_card_dvd {G K : Type} [Group G] [Group K]
    (f : G →* Q) (hf : Function.Surjective f) (φ : K →* Q) (hφ : Function.Surjective φ)
    (hd : Nat.card K ∣ Nat.card G) : Nat.card φ.ker ∣ Nat.card f.ker := by
  apply Nat.dvd_of_mul_dvd_mul_right (Nat.card_pos (α := Q))
  rwa [Subgroup.card_ker_mul_card_of_surjective hf, Subgroup.card_ker_mul_card_of_surjective hφ]

/-- Norm tests at common prime divisors suffice for a surjection of finite groups with nontrivial
kernel. -/
theorem reduce_kernel (G : Type) [Group G] [Finite G] (f : G →* Q) (hf : Function.Surjective f)
    (hn : f.ker ≠ ⊥) (ht : ∀ r : ℕ, r.Prime → r ∣ Nat.card Q → r ∣ Nat.card f.ker → NormTest Q r) :
    ∃ g : G, ∀ y : Q, orderOf y ≠ orderOf g := by
  classical
  induction hcard : Nat.card G using Nat.strong_induction_on generalizing G with
  | ind m ih =>
    by_cases hs : ∃ K : Subgroup G, K.Normal ∧ K ≠ ⊥ ∧ K < f.ker
    · obtain ⟨K, hK, hne, hlt⟩ := hs
      let φ := QuotientGroup.lift K f hlt.le
      have hφ : Function.Surjective φ := by
        intro y
        obtain ⟨x, rfl⟩ := hf y
        exact ⟨QuotientGroup.mk' K x, rfl⟩
      have hk : φ.ker ≠ ⊥ := by
        obtain ⟨a, ha, ha'⟩ := IsConcreteLE.exists_of_lt hlt
        intro heq
        have h : QuotientGroup.mk' K a ∈ φ.ker := ha
        rw [heq, mem_bot] at h
        exact ha' ((QuotientGroup.eq_one_iff a).mp h)
      have hsm : Nat.card (G ⧸ K) < m := by
        rw [← hcard, K.card_eq_card_quotient_mul_card_subgroup]
        simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left (K.one_lt_card_iff_ne_bot.mpr hne)
          (Nat.card_pos (α := G ⧸ K))
      have hdiv := ker_card_dvd f hf φ hφ (by
        rw [K.card_eq_card_quotient_mul_card_subgroup]
        exact dvd_mul_right _ _)
      obtain ⟨b, hb⟩ := ih _ hsm _ φ hφ hk (fun r hr hq hd => ht r hr hq (hd.trans hdiv)) rfl
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K b
      refine ⟨x, fun y hy => ?_⟩
      have hd : orderOf (QuotientGroup.mk' K x) ∣ orderOf y := hy.symm ▸ orderOf_map_dvd _ x
      exact hb _ (orderOf_pow_orderOf_div (orderOf_pos y).ne' hd)
    have hmin (K : Subgroup G) [K.Normal] (hne : K ≠ ⊥) (hle : K ≤ f.ker) : K = f.ker :=
      hle.eq_or_lt.resolve_right (fun hlt => hs ⟨K, inferInstance, hne, hlt⟩)
    obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (mt f.ker.eq_bot_iff_card.mpr hn)
    have : Fact r.Prime := ⟨hr⟩
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' r hd
    by_cases hdQ : r ∣ Nat.card Q
    case neg =>
      refine ⟨z, fun y hy => hdQ ?_⟩
      change orderOf y = orderOf (f.ker.subtype z) at hy
      rw [← hz, ← orderOf_injective f.ker.subtype f.ker.subtype_injective, ← hy]
      exact orderOf_dvd_natCard y
    let P : Sylow r f.ker := default
    let S := P.1.map f.ker.subtype
    have hS : S ≠ ⊥ := mt (P.1.map_eq_bot_iff_of_injective f.ker.subtype_injective).mp
      (P.ne_bot_of_dvd_card hd)
    have hle : S ≤ f.ker := map_subtype_le _
    let N := normalizer (S : Set G)
    by_cases hN : N = ⊤
    case neg =>
      have hsm : Nat.card N < m := by
        rw [← hcard]
        exact lt_of_le_of_ne N.card_le_card_group (mt N.card_eq_iff_eq_top.mp hN)
      let φ := f.comp N.subtype
      have hNsup : N ⊔ f.ker = ⊤ := P.normalizer_sup_eq_top
      have hmap : N.map f = ⊤ := by
        have h := congrArg (Subgroup.map f) hNsup
        rw [Subgroup.map_sup, Subgroup.map_top, MonoidHom.range_eq_top.mpr hf] at h
        simpa using h
      have hφ : Function.Surjective φ := by
        intro y
        obtain ⟨x, hx, hxy⟩ := show y ∈ N.map f by rw [hmap]; trivial
        exact ⟨⟨x, hx⟩, hxy⟩
      have hk : φ.ker ≠ ⊥ := by
        obtain ⟨a, ha, ha'⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hS)
        have h : (⟨a, le_normalizer ha⟩ : N) ∈ φ.ker := hle ha
        intro heq
        rw [heq, mem_bot] at h
        exact ha' (congrArg Subtype.val h)
      have hdiv := ker_card_dvd f hf φ hφ (Subgroup.card_subgroup_dvd_card N)
      obtain ⟨b, hb⟩ := ih _ hsm _ φ hφ hk (fun r hr hq hd => ht r hr hq (hd.trans hdiv)) rfl
      exact ⟨b, fun y hy => hb y (hy.trans (orderOf_injective N.subtype N.subtype_injective b))⟩
    have : S.Normal := normalizer_eq_top_iff.mp hN
    have hpg : IsPGroup r f.ker := by
      have h : IsPGroup r S := P.isPGroup.map f.ker.subtype
      rwa [hmin S hS hle] at h
    have hall (K : Subgroup f.ker) [K.Characteristic] (hne : K ≠ ⊥) : K = ⊤ := by
      have h := hmin (K.map f.ker.subtype)
        (mt (K.map_eq_bot_iff_of_injective f.ker.subtype_injective).mp hne) (map_subtype_le K)
      exact K.eq_top_of_card_eq ((card_subtype _ _).symm.trans
        (congrArg (fun B : Subgroup G => Nat.card B) h))
    have : Nontrivial f.ker := f.ker.nontrivial_iff_ne_bot.mpr hn
    have hcen := hall (center f.ker) ((center f.ker).nontrivial_iff_ne_bot.mp hpg.center_nontrivial)
    have hab (a b : f.ker) : a * b = b * a :=
      mem_center_iff.mp (show b ∈ center f.ker by rw [hcen]; trivial) a
    let _ : CommGroup f.ker := { (inferInstance : Group f.ker) with mul_comm := hab }
    let K := (powMonoidHom (α := f.ker) r).ker
    have hmem (a : f.ker) : a ∈ K ↔ a ^ r = 1 := Iff.rfl
    have : K.Characteristic := by
      refine characteristic_iff_le_comap.mpr ?_
      intro e a ha
      change (e a) ^ r = 1
      rw [← map_pow, (hmem a).mp ha, map_one]
    have hne : K ≠ ⊥ := by
      have h : z ∈ K := (hmem z).mpr (hz ▸ pow_orderOf_eq_one z)
      intro heq
      rw [heq, mem_bot] at h
      exact hr.ne_one (hz.symm.trans (by rw [h, orderOf_one]))
    apply elementary_kernel f hf hn hr (ht r hr hdQ hd) hab
    intro a
    exact (hmem a).mp (by rw [hall K hne]; trivial)

end Reduction

/-- In `PSL(n,q)` with `n ≥ 3`, `q = p ^ k`, `p` prime and `k > 0`, an order `m` prime to `p` with
`m * #Z(SL(n,q)) ≥ q ^ (n - 1) - 1` cannot gain a prime factor `r ≠ p`. -/
theorem missing_large {n p r k : ℕ} [Fact p.Prime] (hn : 3 ≤ n) (hk : 0 < k)
    (hr : r.Prime) (hne : r ≠ p) (x : PSL(n, GaloisField p k))
    (hx : ¬ p ∣ orderOf x)
    (hsize : (p ^ k) ^ (n - 1) - 1 ≤ orderOf x *
      Nat.card (Subgroup.center SL(n, GaloisField p k))) :
    Missing r x := by
  have hp : p.Prime := Fact.out
  have hq : 2 ≤ p ^ k := hp.two_le.trans (Nat.le_self_pow hk.ne' _)
  have hF : Nat.card (GaloisField p k)ˣ = p ^ k - 1 := by
    rw [Nat.card_units, GaloisField.card _ _ hk.ne']
  have hc : ¬ p ∣ p ^ k - 1 := by
    intro h
    have : p ∣ p ^ k - (p ^ k - 1) := Nat.dvd_sub (dvd_pow_self _ hk.ne') h
    rw [show p ^ k - (p ^ k - 1) = 1 by omega] at this
    exact hp.not_dvd_one this
  intro y hy
  let z := y ^ (orderOf y / (r * orderOf x))
  have hz : orderOf z = r * orderOf x := orderOf_pow_orderOf_div (orderOf_pos _).ne' hy
  have hchar : ((orderOf z * Nat.card (GaloisField p k)ˣ : ℕ) : GaloisField p k) ≠ 0 := by
    rw [ne_eq, CharP.cast_eq_zero_iff (GaloisField p k) p, hF, hz]
    exact hp.not_dvd_mul (hp.not_dvd_mul
      (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).symm)
      hx) hc
  have hbound := prime_to_char_bound z (by omega) hchar
  rw [hz, hF, GaloisField.card _ _ hk.ne', mul_assoc r, mul_comm r, mul_assoc] at hbound
  have hmain : p ^ k + 1 ≤ r * (p ^ k - 1) := by
    by_cases h : p ^ k = 2
    · have hpp := Nat.le_self_pow hk.ne' p
      have hp2 := hp.two_le
      have hr2 := hr.two_le
      rw [h]; simp; omega
    have := Nat.mul_le_mul_right (p ^ k - 1) hr.two_le
    omega
  have hs : p ^ k + 1 < (p ^ k) ^ (n - 1) := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by omega : 0 < p ^ k) (by omega : 2 ≤ n - 1))
    nlinarith
  have hlt := (Nat.mul_le_mul hsize hmain).trans hbound
  conv_rhs at hlt => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ]
  rw [Nat.sub_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at hlt
  omega

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder
