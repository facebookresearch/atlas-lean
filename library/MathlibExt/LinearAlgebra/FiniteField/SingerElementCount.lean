/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Field.IsField
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Adjoin.PowerBasis

/-!
# Counting elements of maximal order in a finite general linear group

We count presentations of an operator as multiplication by a primitive element of a degree-`n`
extension, expressed in a choice of linear coordinates. The powers of a maximal-order operator
exhaust the nonzero elements of its generated algebra, so every such operator has a presentation.
The coordinate changes between presentations consist of a nonzero scalar and a field automorphism.
-/

namespace Matrix.SingerCount

/-- Take the power basis inside the commutative singleton adjoin, even if `A` is not
commutative. -/
private theorem finrank_adjoin_singleton (K : Type*) [Field K] {A : Type*} [Ring A]
    [Algebra K A] {a : A} (ha : IsIntegral K a) :
    Module.finrank K (Algebra.adjoin K {a}) = (minpoly K a).natDegree := by
  let S := Algebra.adjoin K {a}
  let x : S := ⟨a, Algebra.self_mem_adjoin_singleton K a⟩
  have htop : Algebra.adjoin K {x} = ⊤ := by
    have heq : {x} = ((↑) : S → A) ⁻¹' {a} := by
      ext y
      exact Subtype.ext_iff
    rw [heq]
    exact Algebra.adjoin_adjoin_coe_preimage
  have hint : IsIntegral K x := (isIntegral_algHom_iff S.val Subtype.val_injective).mp ha
  calc
    Module.finrank K S = (minpoly K x).natDegree := (PowerBasis.ofAdjoinEqTop hint htop).finrank
    _ = (minpoly K a).natDegree := congrArg Polynomial.natDegree
      (minpoly.algHom_eq S.val Subtype.val_injective x).symm

private theorem singerAlgebra (K : Type*) [Field K] [Finite K] (n : ℕ) [NeZero n]
    (T : (Fin n → K) ≃ₗ[K] (Fin n → K)) (h : orderOf T = Nat.card K ^ n - 1) :
    ∃ S : Subalgebra K (Module.End K (Fin n → K)), T.toLinearMap ∈ S ∧
      Module.finrank K S = n ∧ ∀ s : S, s ≠ 0 → IsUnit s ∧
        ∃ j : ℕ, (s : Module.End K (Fin n → K)) = T.toLinearMap ^ j := by
  classical
  let S := Algebra.adjoin K {T.toLinearMap}
  have hT : T.toLinearMap ∈ S := Algebra.self_mem_adjoin_singleton K _
  let x : S := ⟨T.toLinearMap, hT⟩
  have hdim : Module.finrank K S ≤ n := calc
    Module.finrank K S = (minpoly K T.toLinearMap).natDegree :=
      finrank_adjoin_singleton K T.toLinearMap.isIntegral
    _ ≤ T.toLinearMap.charpoly.natDegree := Polynomial.natDegree_le_of_dvd
      T.toLinearMap.minpoly_dvd_charpoly T.toLinearMap.charpoly_monic.ne_zero
    _ = n := by simp [LinearMap.charpoly_natDegree]
  have hord : orderOf x = orderOf T := calc
    orderOf x = orderOf (S.val x) :=
      (orderOf_injective S.val.toMonoidHom Subtype.val_injective x).symm
    _ = orderOf T := orderOf_injective LinearEquiv.automorphismGroup.toLinearMapMonoidHom
      LinearEquiv.toLinearMap_injective T
  have : Finite (Module.End K (Fin n → K)) := Finite.of_injective
    (fun u : Module.End K (Fin n → K) ↦ (u : (Fin n → K) → (Fin n → K))) DFunLike.coe_injective
  have : Finite S := Finite.of_injective S.val Subtype.val_injective
  have hq : 1 < Nat.card K := Finite.one_lt_card
  have hpos : 0 < orderOf x := by
    rw [hord, h]
    exact Nat.sub_pos_of_lt (one_lt_pow₀ hq (NeZero.ne n))
  have hu : IsUnit x := (orderOf_pos_iff.mp hpos).isUnit
  let f (i : Fin (orderOf x)) : {s : S // s ≠ 0} := ⟨x ^ (i : ℕ), (hu.pow _).ne_zero⟩
  have hinj : Function.Injective f := fun i j hij ↦ Fin.ext <|
    pow_injOn_Iio_orderOf i.isLt j.isLt (congrArg Subtype.val hij)
  have hc : Nat.card {s : S // s ≠ 0} = Nat.card K ^ Module.finrank K S - 1 := by
    rw [← Module.natCard_eq_pow_finrank (K := K) (V := S)]
    let _ := Fintype.ofFinite S
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  have hle : Nat.card {s : S // s ≠ 0} ≤ Nat.card (Fin (orderOf x)) := by
    rw [Nat.card_fin, hord, h, hc]
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hdim) 1
  have hsurj := (hinj.bijective_of_nat_card_le hle).surjective
  have heq := Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)
  rw [Nat.card_fin, hord, h, hc] at heq
  have hrank : Module.finrank K S = n := by
    apply Nat.pow_right_injective hq
    change Nat.card K ^ Module.finrank K S = Nat.card K ^ n
    have hnpos : 0 < Nat.card K ^ n := pow_pos (by omega) _
    have hdpos : 0 < Nat.card K ^ Module.finrank K S := pow_pos (by omega) _
    omega
  refine ⟨S, hT, hrank, ?_⟩
  intro s hs
  obtain ⟨i, hi⟩ := hsurj ⟨s, hs⟩
  have hi' : x ^ (i : ℕ) = s := congrArg Subtype.val hi
  exact ⟨hi' ▸ hu.pow _, i, (congrArg S.val hi'.symm).trans (map_pow S.val x i)⟩

section Realize

variable {K : Type*} [Field K] [Finite K] {p : ℕ} [Fact p.Prime] [CharP K p]
  {n : ℕ} [NeZero n]

local notation "V" => Fin n → K
local notation "E" => FiniteField.Extension K p n

/-- A maximal-order linear operator is multiplication by a primitive unit of the
chosen degree-`n` extension, in a suitable `K`-linear coordinate system. -/
private theorem exists_regularRepresentation_of_orderOf
    (T : V ≃ₗ[K] V) (hT : orderOf T = Nat.card K ^ n - 1) :
    ∃ (a : Eˣ) (e : E ≃ₗ[K] V), orderOf a = Nat.card E - 1 ∧
      ∀ x, T (e x) = e ((a : E) * x) := by
  classical
  obtain ⟨S, hTS, hdim, hS⟩ := singerAlgebra K n T hT
  have hfield : IsField S := {
    exists_pair_ne := ⟨0, 1, zero_ne_one⟩
    mul_comm := by
      intro s r
      by_cases hs : s = 0
      · simp [hs]
      by_cases hr : r = 0
      · simp [hr]
      obtain ⟨i, hi⟩ := (hS s hs).2
      obtain ⟨j, hj⟩ := (hS r hr).2
      apply Subtype.ext
      change (s : Module.End K V) * r = (r : Module.End K V) * s
      rw [hi, hj]
      exact ((Commute.refl _).pow_pow i j).eq
    mul_inv_cancel := fun {s} hs ↦ (hS s hs).1.exists_right_inv }
  let : Field S := hfield.toField
  let φ := FiniteField.algEquivExtension K p n S hdim
  let t : S := ⟨T.toLinearMap, hTS⟩
  have ht : t ≠ 0 := by
    intro h
    exact ((Module.End.isUnit_iff _).2 T.bijective).ne_zero (congrArg S.val h)
  let a : Eˣ := Units.mk0 (φ t) ((map_ne_zero φ).2 ht)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let ev : S →ₗ[K] V := {
    toFun := fun s ↦ (s : Module.End K V) v
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  have hev : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro s hs
    by_contra h
    have hu := (hS s h).1.map S.val.toMonoidHom
    have hinj := ((Module.End.isUnit_iff _).1 hu).1
    exact hv (hinj (hs.trans (map_zero (s : Module.End K V)).symm))
  let b := ev.linearEquivOfInjective hev (hdim.trans (Module.finrank_fin_fun K).symm)
  refine ⟨a, φ.symm.toLinearEquiv.trans b, ?_, ?_⟩
  · calc
      orderOf a = orderOf (φ t) := orderOf_units.symm
      _ = orderOf t := φ.toMulEquiv.orderOf_eq t
      _ = orderOf T.toLinearMap :=
        (orderOf_injective S.val.toMonoidHom Subtype.val_injective t).symm
      _ = orderOf T := orderOf_injective LinearEquiv.automorphismGroup.toLinearMapMonoidHom
        LinearEquiv.toLinearMap_injective T
      _ = Nat.card E - 1 := by rw [hT, FiniteField.natCard_extension]
  · intro x
    change T ((φ.symm x : Module.End K V) v) = (φ.symm (φ t * x) : Module.End K V) v
    rw [map_mul, φ.symm_apply_apply]
    rfl

end Realize

section Fibers

private abbrev Models (K E V : Type*) [Field K] [Field E] [Algebra K E]
    [AddCommGroup V] [Module K V] (T : V ≃ₗ[K] V) :=
  {p : Eˣ × (E ≃ₗ[K] V) // orderOf p.1 = Nat.card E - 1 ∧
    ∀ x : E, T (p.2 x) = p.2 ((p.1 : E) * x)}

variable {K E V : Type*} [Field K] [Field E] [Algebra K E]
  [AddCommGroup V] [Module K V] {T : V ≃ₗ[K] V}

private noncomputable def scale (K : Type*) [Field K] [Algebra K E] (c : Eˣ) : E ≃ₗ[K] E :=
  (LinearEquiv.smulOfUnit (M := E) c).restrictScalars K

private theorem exists_pow_unit [Finite E] (a u : Eˣ) (ha : orderOf a = Nat.card E - 1) :
    ∃ n : ℕ, a ^ n = u := by
  classical
  let _ := Fintype.ofFinite Eˣ
  have hcard : Fintype.card (Submonoid.powers a) = Fintype.card Eˣ := by
    rw [← orderOf_eq_card_powers, ← Nat.card_eq_fintype_card, Nat.card_units, ha]
  let i : (Submonoid.powers a) → Eˣ := Subtype.val
  have hi : Function.Injective i := Subtype.val_injective
  have hs : Function.Surjective i := (hi.bijective_of_nat_card_le (by
    simpa only [Nat.card_eq_fintype_card] using hcard.ge)).surjective
  obtain ⟨z, rfl⟩ := hs u
  exact (Submonoid.mem_powers_iff _ _).mp z.property

/-- A unital linear intertwiner is multiplicative: the powers of `a` cover the nonzero field. -/
private theorem normalized_mul [Finite E] (a b : Eˣ) (g : E ≃ₗ[K] E)
    (ha : orderOf a = Nat.card E - 1) (h1 : g 1 = 1)
    (hstep : ∀ y : E, g ((a : E) * y) = (b : E) * g y) (x y : E) :
    g (x * y) = g x * g y := by
  have hpow (n : ℕ) : ∀ z : E, g ((a : E) ^ n * z) = (b : E) ^ n * g z := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro z
      simp only [pow_succ', mul_assoc, hstep, ih]
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨n, hn⟩ := exists_pow_unit a (Units.mk0 x hx) ha
  have hnx : (a : E) ^ n = x := by simpa using congrArg (Units.val : Eˣ → E) hn
  have hbase : g ((a : E) ^ n) = (b : E) ^ n := by simpa [h1] using hpow n 1
  rw [← hnx, hpow, hbase]

private noncomputable def modelOf (m₀ : Models K E V T) (p : (E ≃ₐ[K] E) × Eˣ) :
    Models K E V T := by
  let σ := p.1
  let c := p.2
  let a₀ := m₀.val.1
  let e₀ := m₀.val.2
  let τ := Units.mapEquiv σ.symm.toRingEquiv.toMulEquiv
  refine ⟨⟨τ a₀, (σ.toLinearEquiv.trans (scale K c)).trans e₀⟩, ?_, ?_⟩
  · exact (τ.orderOf_eq _).trans m₀.property.1
  · intro x
    change T (e₀ ((c : E) * σ x)) = e₀ ((c : E) * σ (σ.symm (a₀ : E) * x))
    rw [m₀.property.2, map_mul σ, σ.apply_symm_apply]
    congr 1
    ac_rfl

private theorem modelOf_injective (m₀ : Models K E V T) :
    Function.Injective (modelOf m₀) := by
  rintro ⟨σ, c⟩ ⟨τ, d⟩ h
  have hcoord (x : E) : (c : E) * σ x = (d : E) * τ x :=
    m₀.val.2.injective (congrArg (fun m : Models K E V T => m.val.2 x) h)
  have hcd : c = d := Units.ext (by simpa using hcoord 1)
  subst d
  have hστ : σ = τ := by
    ext x
    exact mul_left_cancel₀ c.ne_zero (hcoord x)
  subst τ
  rfl

private theorem modelOf_surjective [Finite E] (m₀ : Models K E V T) :
    Function.Surjective (modelOf m₀) := by
  intro m
  let a := m.val.1
  let a₀ := m₀.val.1
  let e := m.val.2
  let e₀ := m₀.val.2
  let f := e.trans e₀.symm
  have hef (x : E) : e₀ (f x) = e x := e₀.apply_symm_apply _
  have hf (x : E) : f ((a : E) * x) = (a₀ : E) * f x := by
    apply e₀.injective
    calc
      _ = e ((a : E) * x) := hef _
      _ = T (e x) := (m.property.2 x).symm
      _ = T (e₀ (f x)) := by rw [hef]
      _ = _ := m₀.property.2 _
  let c : Eˣ := Units.mk0 (f 1) (fun h => one_ne_zero (f.injective (h.trans f.map_zero.symm)))
  let g := f.trans (scale K c⁻¹)
  have hg (x : E) : g x = (↑c⁻¹ : E) * f x := rfl
  have hg1 : g 1 = 1 := by
    rw [hg]
    change (↑c⁻¹ : E) * (c : E) = 1
    simp
  have hstep (x : E) : g ((a : E) * x) = (a₀ : E) * g x := by
    rw [hg, hf, hg]
    ac_rfl
  let σ := AlgEquiv.ofLinearEquiv g hg1 (normalized_mul a a₀ g m.property.1 hg1 hstep)
  have hσ (x : E) : σ x = (↑c⁻¹ : E) * f x := hg x
  have ha : σ (a : E) = (a₀ : E) := by
    change g (a : E) = _
    simpa [hg1] using hstep 1
  refine ⟨(σ, c), Subtype.ext (Prod.ext ?_ ?_)⟩
  · apply Units.ext
    change σ.symm (a₀ : E) = (a : E)
    rw [← ha, σ.symm_apply_apply]
  · apply LinearEquiv.ext
    intro x
    change e₀ ((c : E) * σ x) = e x
    rw [hσ, ← mul_assoc]
    simpa using hef x

/-- Relative to one regular model, the others are parametrized by an algebra automorphism
and the nonzero image of one in reference coordinates. -/
private noncomputable def modelsEquiv [Finite E] (m₀ : Models K E V T) :
    Models K E V T ≃ (E ≃ₐ[K] E) × Eˣ :=
  (Equiv.ofBijective (modelOf m₀) ⟨modelOf_injective m₀, modelOf_surjective m₀⟩).symm

private theorem card_models [Finite E] (m₀ : Models K E V T) :
    Nat.card (Models K E V T) = Nat.card (E ≃ₐ[K] E) * Nat.card Eˣ :=
  (Nat.card_congr (modelsEquiv m₀)).trans (Nat.card_prod _ _)

end Fibers

private theorem primitive_card (E : Type*) [Field E] [Finite E] :
    Nat.card {a : Eˣ // orderOf a = Nat.card E - 1} = Nat.totient (Nat.card E - 1) := by
  classical
  let _ := Fintype.ofFinite E
  rw [← Nat.card_units, Nat.card_eq_fintype_card (α := Eˣ), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  exact IsCyclic.card_orderOf_eq_totient dvd_rfl

section Action

variable {K E V : Type*} [Field K] [Field E] [Algebra K E] [AddCommGroup V] [Module K V]

private noncomputable def actHom (e : E ≃ₗ[K] V) : Eˣ →* (V ≃ₗ[K] V) :=
  ((LinearMap.GeneralLinearGroup.congrLinearEquiv e).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K V)).toMonoidHom.comp
      (Units.map (Algebra.lmul K E).toMonoidHom)

private noncomputable def act (e : E ≃ₗ[K] V) (a : Eˣ) : V ≃ₗ[K] V := actHom e a

private theorem act_apply (e : E ≃ₗ[K] V) (a : Eˣ) (x : E) :
    act e a (e x) = e ((a : E) * x) := by
  change e ((a : E) * e.symm (e x)) = _
  rw [e.symm_apply_apply]

private theorem order_act (e : E ≃ₗ[K] V) (a : Eˣ) : orderOf (act e a) = orderOf a := by
  apply orderOf_injective (actHom e) _ a
  intro b c h
  have h₁ : act e b (e 1) = act e c (e 1) := congrArg (fun T : V ≃ₗ[K] V => T (e 1)) h
  simpa only [act_apply, mul_one, e.injective.eq_iff, Units.val_inj] using h₁

end Action

private noncomputable def glEquiv (K : Type*) [Field K] (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) K ≃* ((Fin n → K) ≃ₗ[K] (Fin n → K)) :=
  (Matrix.GeneralLinearGroup.toLin' (Pi.basisFun K (Fin n))).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin n → K))

private theorem gl_orders (K : Type*) [Field K] (n m : ℕ) :
    Nat.card {A : Matrix.GeneralLinearGroup (Fin n) K // orderOf A = m} =
      Nat.card {T : (Fin n → K) ≃ₗ[K] (Fin n → K) // orderOf T = m} := by
  let f := glEquiv K n
  apply Nat.card_congr (f.toEquiv.subtypeEquiv _)
  intro A
  change orderOf A = m ↔ orderOf (f A) = m
  rw [f.orderOf_eq]

private theorem gl_card (K : Type*) [Field K] (n : ℕ) :
    Nat.card (Matrix.GeneralLinearGroup (Fin n) K) = Nat.card ((Fin n → K) ≃ₗ[K] (Fin n → K)) :=
  Nat.card_congr (glEquiv K n).toEquiv

private theorem count_presentations (K E V : Type*) [Field K] [Field E] [Algebra K E]
    [Finite E] [AddCommGroup V] [Module K V] [Finite V]
    (m c : ℕ) (hc : ∀ T : V ≃ₗ[K] V, orderOf T = m →
      Nat.card {p : Eˣ × (E ≃ₗ[K] V) // orderOf p.1 = m ∧
        ∀ x : E, T (p.2 x) = p.2 ((p.1 : E) * x)} = c) :
    Nat.card {T : V ≃ₗ[K] V // orderOf T = m} * c =
      Nat.card {a : Eˣ // orderOf a = m} * Nat.card (E ≃ₗ[K] V) := by
  classical
  let _ : Finite (E ≃ₗ[K] V) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Finite (V ≃ₗ[K] V) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let I := {T : V ≃ₗ[K] V // orderOf T = m}
  let P := {a : Eˣ // orderOf a = m} × (E ≃ₗ[K] V)
  let F (p : P) : I := ⟨act p.2 p.1.1, (order_act _ _).trans p.1.2⟩
  let _ : Fintype I := Fintype.ofFinite I
  let _ : Finite P := inferInstanceAs (Finite (_ × _))
  have fiber (T : I) : Nat.card {p : P // F p = T} = c := by
    rw [← hc T.val T.property]
    apply Nat.card_congr
    refine {
      toFun := fun ⟨p, h⟩ => ⟨(p.1.1, p.2), p.1.2, fun x => ?_⟩
      invFun := fun ⟨p, ha, he⟩ => ⟨(⟨p.1, ha⟩, p.2), ?_⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    · have hT : act p.2 p.1.1 = T.val := congrArg Subtype.val h
      rw [← hT, act_apply]
    · apply Subtype.ext
      apply LinearEquiv.ext
      intro y
      obtain ⟨x, rfl⟩ := p.2.surjective y
      exact (act_apply _ _ _).trans (he x).symm
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv F)
  rw [Nat.card_sigma, Finset.sum_const_nat (fun T _ => fiber T), Finset.card_univ,
    Fintype.card_eq_nat_card] at h
  exact h.trans (Nat.card_prod _ _)

private theorem bases_card (K E V : Type*) [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup V] [Module K V] (e₀ : E ≃ₗ[K] V) :
    Nat.card (E ≃ₗ[K] V) = Nat.card (V ≃ₗ[K] V) :=
  Nat.card_congr {
    toFun := fun e => e₀.symm.trans e
    invFun := fun g => e₀.trans g
    left_inv := fun _ => by ext x; simp
    right_inv := fun _ => by ext x; simp }

end Matrix.SingerCount

namespace Matrix.GeneralLinearGroup

open Matrix.SingerCount

/-- **Counting Singer elements in a finite general linear group.** Let $K$ be a finite field
of order $q$ and $n$ a positive integer. The number of elements of multiplicative order
$q^n-1$ in $\mathrm{GL}_n(K)$ is
$|\mathrm{GL}_n(K)|\varphi(q^n-1)/(n(q^n-1))$, where $\varphi$ is Euler's totient.
This counts elements, not cyclic subgroups.

Source: S. R. Ghorpade, S. U. Hasan and M. Kumari, *Primitive Polynomials, Singer Cycles, and
Word-Oriented Linear Feedback Shift Registers*, Designs, Codes and Cryptography 58 (2011),
123–134, [DOI](https://doi.org/10.1007/s10623-010-9387-7), read in
[arXiv:0904.1331v2](https://arxiv.org/pdf/0904.1331v2), §3, p. 4 (definition following
Proposition 3.1), and §7, proof of Theorem 7.1, p. 9.
In that proof the block parameter is one, so the displayed count is for all Singer elements
of the matrix size denoted there by $m$. The proof is given here. -/
public theorem natCard_orderOf_eq_pow_sub_one (K : Type*) [Field K] [Finite K] (n : ℕ)
    (hn : 0 < n) :
    Nat.card {A : GeneralLinearGroup (Fin n) K // orderOf A = Nat.card K ^ n - 1} =
      Nat.card (GeneralLinearGroup (Fin n) K) * (Nat.card K ^ n - 1).totient /
        (n * (Nat.card K ^ n - 1)) := by
  classical
  let _ : NeZero n := ⟨hn.ne'⟩
  let p := ringChar K
  let _ : Fact p.Prime := ⟨CharP.prime_ringChar K⟩
  let E := FiniteField.Extension K p n
  let V := Fin n → K
  have hE : Nat.card E = Nat.card K ^ n := FiniteField.natCard_extension K p n
  have he : Module.finrank K E = Module.finrank K V :=
    (FiniteField.finrank_extension K p n).trans (Module.finrank_fin_fun K).symm
  let e₀ : E ≃ₗ[K] V := LinearEquiv.ofFinrankEq _ _ he
  let m := Nat.card E - 1
  have hm : 0 < m := Nat.sub_pos_of_lt (Finite.one_lt_card (α := E))
  have fibers (T : V ≃ₗ[K] V) (hT : orderOf T = m) :
      Nat.card {z : Eˣ × (E ≃ₗ[K] V) // orderOf z.1 = m ∧
        ∀ x : E, T (z.2 x) = z.2 ((z.1 : E) * x)} = n * m := by
    obtain ⟨a, e, ha, h⟩ := exists_regularRepresentation_of_orderOf (p := p) T (hT.trans (by
      change Nat.card E - 1 = _; rw [hE]))
    have hh := card_models (K := K) (E := E) (V := V) (T := T) ⟨(a, e), ha, h⟩
    simpa only [FiniteField.natCard_algEquiv_extension, Nat.card_units, m, E] using hh
  have eqn := count_presentations K E V m (n * m) fibers
  rw [primitive_card E, bases_card K E V e₀, ← gl_card K n, ← gl_orders K n m] at eqn
  have divEq := congrArg (· / (n * m)) eqn
  rw [Nat.mul_div_cancel _ (Nat.mul_pos hn hm)] at divEq
  simpa only [m, hE, Nat.mul_comm (Nat.totient _)] using divEq

end Matrix.GeneralLinearGroup
