/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.VarietyJoinFiniteSectionKourovka8Problem22.Channels
public import Mathlib.GroupTheory.Index

/-!
# Evaluation on two subgroups of the free group

For a substitution into the witness group, the vector coordinate becomes additive
on the kernel of the projection. If each generator vector is zero or `basis 1`, as in
`exists_calibration`, the two moments are additive on the subgroup preserving their
values on the orbit of the identity basis vector. This subgroup has finite index when
the projection has four-periodic readings.
-/

public noncomputable section

namespace GroupLawSeparation

open scoped commutatorElement

private abbrev R := FreeGroup ℕ
private abbrev Model := Witness (fun _ => 1)

variable {l : K →ₗ[F] F} {φ : FreeGroup ℕ →* Witness (fun _ => 1)}

private def proj (φ : R →* Model) := Witness.proj.comp φ

private theorem mul_v (φ : R →* Model) (x y : R) :
    (φ (x * y)).v = (φ x).v + act (proj φ x) (φ y).v := by rw [map_mul]; rfl

private theorem repeats_all (ha : ∀ i, (φ (.of i)).q.a = 0 ∨ (φ (.of i)).q.a = (1, 0))
    (hl : Repeats l (1, 0)) (x : R) : Repeats l (proj φ x).a := by
  have zero : Repeats l 0 := fun n => by simp [pulse]
  have move {a : A} (h : Repeats l a) (d : ℤ) : Repeats l (shift d a) := by
    intro n
    simp only [pulse_shift]
    exact h.add_const d n
  induction x using FreeGroup.induction_on with
  | one => rw [map_one]; exact zero
  | of i =>
    change Repeats l (φ (.of i)).q.a
    rcases ha i with h|h
    · rw [h]; exact zero
    · rw [h]; exact hl
  | inv_of i ih => rw [map_inv]; exact move ih _
  | mul x y hx hy =>
    rw [map_mul]
    change Repeats l ((proj φ x).a + shift (proj φ x).d (proj φ y).a)
    intro n
    rw [pulse_add, pulse_add, hx n, move hy _ n]

private theorem total_comm (hr : ∀ x, Repeats l (proj φ x).a) (x y : R) :
    total l (proj φ ⁅x, y⁆).a = 0 := by
  have h (u v : R) : total l (proj φ (u * v)).a =
      total l (proj φ u).a + total l (proj φ v).a := by
    rw [map_mul]
    change total l ((proj φ u).a + shift (proj φ u).d (proj φ v).a) = _
    rw [← total_shift (hr v) (proj φ u).d]
    simp only [total, pulse_add]
    ac_rfl
  have he : ⁅x, y⁆ * (y * x) = x * y := by simp [commutatorElement_def, mul_assoc]
  apply add_right_cancel (b := total l (proj φ (y * x)).a)
  rw [← h, he, zero_add, h, h, add_comm]

private def preserve (l : K →ₗ[F] F) (φ : R →* Model) : Subgroup R where
  carrier := {x | ∀ y, moments l (basis (proj φ (x * y))) = moments l (basis (proj φ y))}
  one_mem' y := by rw [one_mul]
  mul_mem' := fun {x y} hx hy z => by rw [mul_assoc, hx, hy]
  inv_mem' := fun {x} hx y => by rw [← hx (x⁻¹ * y), mul_inv_cancel_left]

private theorem preserve_index (hr : ∀ x, Repeats l (proj φ x).a) :
    (preserve l φ).FiniteIndex := by
  let key (x : R) : DihedralGroup 3 × F × Fin 4 :=
    let q := proj φ x
    (q.s, l q.a.1, ⟨(q.d % 4).toNat, by omega⟩)
  have he {x y : R} (h : key x = key y) (z : R) :
      moments l (basis (proj φ (x * z))) = moments l (basis (proj φ (y * z))) := by
    have hs : (proj φ x).s = (proj φ y).s := congrArg Prod.fst h
    have ha : l (proj φ x).a.1 = l (proj φ y).a.1 := congrArg (fun t => t.2.1) h
    have hd : ((proj φ x).d % 4).toNat = ((proj φ y).d % 4).toNat :=
      congrArg (fun t => t.2.2.val) h
    have eq : pulse l (proj φ z).a (proj φ x).d = pulse l (proj φ z).a (proj φ y).d := by
      rw [pulse_mod (hr z) (proj φ x).d, pulse_mod (hr z) (proj φ y).d,
        show (proj φ x).d % 4 = (proj φ y).d % 4 by omega]
    have read (u v : Q) : l (u * v).a.1 = l u.a.1 + pulse l v.a u.d := map_add l _ _
    simp only [map_mul, moments_basis, Q.mul_s, read, hs, ha, eq]
  rw [Subgroup.finiteIndex_iff_finite_quotient]
  apply Finite.of_injective (fun c : R ⧸ preserve l φ => key c.out⁻¹)
  intro x y h
  rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y, QuotientGroup.eq]
  intro z
  simpa only [mul_assoc, inv_mul_cancel_left] using he h (y.out * z)

private theorem moments_act (hv : ∀ i, (φ (.of i)).v = 0 ∨ (φ (.of i)).v = basis 1)
    (x : preserve l φ) (y z : R) :
    moments l (act (proj φ (x.val * z)) (φ y).v) = moments l (act (proj φ z) (φ y).v) := by
  induction y using FreeGroup.induction_on generalizing z with
  | one => rw [map_one]; change moments l (act _ 0) = moments l (act _ 0); simp
  | of i =>
    rcases hv i with h|h
    · simp [h]
    · rw [h, act_basis, act_basis, mul_one, mul_one]
      exact x.property z
  | inv_of i ih =>
    have hi : (φ (.of i)⁻¹).v = act (proj φ (.of i)⁻¹) (φ (.of i)).v := by
      rw [map_inv, map_inv]; rfl
    rw [hi, act_act, act_act, ← map_mul, ← map_mul, mul_assoc]
    exact ih _
  | mul a b ha hb =>
    rw [mul_v, map_add, map_add, map_add, map_add, ha, act_act, act_act, ← map_mul,
      ← map_mul, mul_assoc, hb]

private theorem moment_lift (l : K →ₗ[F] F)
    (hv : ∀ i, (φ (.of i)).v = 0 ∨ (φ (.of i)).v = basis 1) :
    ∃ g : preserve l φ →* Lift pairForm, ∀ x, (g x).v = moments l (φ x.val).v := by
  apply Lift.exists_hom
  intro x y
  have e := moments_act hv x y.val 1
  rw [mul_one, map_one, act_one] at e
  rw [Subgroup.coe_mul, mul_v, map_add, e]

private theorem kernel_lift (l : K →ₗ[F] F) (φ : R →* Model) :
    ∃ f : (proj φ).ker →* Lift (slopeForm l), ∀ x, (f x).v = (φ x.val).v := by
  apply Lift.exists_hom
  intro x y
  rw [Subgroup.coe_mul, mul_v, show proj φ x.val = 1 from x.property, act_one]

variable {M : Type} [AddCommGroup M] [Module F M] {B : M →ₗ[F] M →ₗ[F] F}
  {T : Subgroup (FreeGroup ℕ)}

/-- A word lies in the domain subgroup and maps to the central element of scalar `c`. -/
@[expose] def Reads (f : T →* Lift B) (w : FreeGroup ℕ) (c : F) : Prop :=
  ∃ x : T, x.val = w ∧ f x = Lift.center B c

private theorem read_comm (f : T →* Lift B) (hT : (proj φ).ker ≤ T)
    (P : V → M) (hf : ∀ x, (f x).v = P (φ x.val).v)
    (r : A → F) (hr : ∀ a v, B (P v) (P (act (translate a) v)) +
      B (P (act (translate a) v)) (P v) = parity 1 v * r a)
    (u h : R) (hu : proj φ u = 1) (a : A) (hh : proj φ h = translate a) :
    Reads f ⁅u, h * u * h⁻¹⁆ (parity 1 (φ u).v * r a) := by
  have hc : proj φ (h * u * h⁻¹) = 1 := by simp [hu]
  have hv : (φ (h * u * h⁻¹)).v = act (translate a) (φ u).v := by
    have e := congrArg (fun x => (φ x).v) (inv_mul_cancel_right (h * u) h)
    rw [mul_v, hc, act_one, mul_v φ h u, hh, add_comm (φ h).v] at e
    exact add_right_cancel e
  let x : T := ⟨u, hT hu⟩
  let y : T := ⟨h * u * h⁻¹, hT hc⟩
  refine ⟨⁅x, y⁆, rfl, ?_⟩
  rw [map_commutatorElement, Lift.comm, hf, hf, show y.val = h * u * h⁻¹ from rfl, hv, hr]

private def seed (θ : R →* R) : R :=
  ⁅⁅θ (.of 0), θ (.of 1)⁆ ^ 2, ⁅θ (.of 2), θ (.of 3)⁆ ^ 3⁆

private def pair (φ : R →* Model) (θ : R →* R) : A :=
  (proj φ ⁅θ (.of 4), θ (.of 5)⁆).a

private def index (φ : R →* Model) (θ : R →* R) : ℤ := (proj φ (θ (.of 6))).d

private theorem read_E (f : T →* Lift B) (hT : (proj φ).ker ≤ T)
    (P : V → M) (hf : ∀ x, (f x).v = P (φ x.val).v)
    (r : A → F) (hr : ∀ a v, B (P v) (P (act (translate a) v)) +
      B (P (act (translate a) v)) (P v) = parity 1 v * r a)
    (θ : R →* R) (m : ℕ) :
    Reads f (θ (E m)) (parity 1 (φ (seed θ)).v *
      (r (H (m * index φ θ) (pair φ θ)) + r (H (index φ θ) (pair φ θ)))) := by
  let h := fun n : ℕ => ⁅θ (.of 6) ^ n, ⁅θ (.of 4), θ (.of 5)⁆ ^ 3⁆
  have he (n : ℕ) := read_comm f hT P hf r hr (seed θ) (h n)
    (by simp only [seed, map_commutatorElement, map_pow, comm_powers])
    (H (n * index φ θ) (pair φ θ)) (by
      simp only [h, map_commutatorElement, map_pow, comm_cube, comm_translate, pair, index])
  obtain ⟨x, hx, fx⟩ := he m
  obtain ⟨y, hy, fy⟩ := he 1
  rw [Nat.cast_one, one_mul] at fy
  refine ⟨x * y⁻¹, ?_, ?_⟩
  · rw [Subgroup.coe_mul, Subgroup.coe_inv, hx, hy]
    simp only [E, seed, h, map_mul, map_inv, map_commutatorElement, map_pow]
  · rw [map_mul, map_inv, fx, fy, mul_add, Lift.center_add]
    congr 1
    apply inv_eq_of_mul_eq_one_right
    rw [← Lift.center_add, add_twice]
    rfl

private def value (l : K →ₗ[F] F) (φ : R →* Model) (θ : R →* R) : F :=
  parity 1 (φ (seed θ)).v * (l (H (3 * index φ θ) (pair φ θ)).1 +
    l (H (index φ θ) (pair φ θ)).1)

/-- There exist a binary linear functional `l : K →ₗ[F] F`, two subgroups `I`, `J` of
the free group with `J` of finite index, and homomorphisms from `I` to `Lift (slopeForm l)`
and from `J` to the finite group `Lift pairForm`. For each substitution `θ` there is a
common central scalar `c θ` that the first homomorphism reads on all odd prime words and
the second reads on the reference word. The identity substitution gives scalar one. -/
theorem exists_readings :
    ∃ (l : K →ₗ[F] F) (I J : Subgroup (FreeGroup ℕ))
      (f : I →* Lift (slopeForm l)) (g : J →* Lift pairForm)
      (c : (FreeGroup ℕ →* FreeGroup ℕ) → F),
      J.FiniteIndex ∧ c (MonoidHom.id _) = 1 ∧
      ∀ θ, Reads g (θ W) (c θ) ∧ ∀ p : ℕ, p.Prime → Odd p → Reads f (θ (E p)) (c θ) := by
  obtain ⟨l, hl⟩ := exists_pulse
  obtain ⟨φ, ha, hv, hu, hp, hi⟩ := exists_calibration (fun _ => 1)
  have hr := repeats_all ha (l := l) (by
    intro n
    rw [hl, hl, show (n + 4) % 4 = n % 4 by omega])
  obtain ⟨f, hf⟩ := kernel_lift l φ
  obtain ⟨g, hg⟩ := moment_lift l hv
  have hT : (proj φ).ker ≤ preserve l φ := by
    intro x hx y
    rw [map_mul, show proj φ x = 1 from hx, one_mul]
  refine ⟨l, _, _, f, g, value l φ, preserve_index hr, ?_, fun θ => ⟨?_, ?_⟩⟩
  · have he : pair φ (MonoidHom.id _) = H 1 (1, 0) := by
      rw [pair, map_commutatorElement]; exact hp
    have hs : parity 1 (φ (seed (MonoidHom.id _))).v = 1 := by
      simpa only [seed, MonoidHom.id_apply, map_commutatorElement, map_pow] using hu
    rw [value, hs, one_mul, he, show index φ (MonoidHom.id _) = 1 from hi, mul_one]
    have e (n : ℤ) : l (H n (H 1 (1, 0))).1 =
        pulse l (1, 0) 0 + pulse l (1, 0) 1 + (pulse l (1, 0) n + pulse l (1, 0) (n + 1)) := by
      simp only [H, shift_add, Prod.fst_add, map_add, shift_shift, pulse, shift_zero]
    rw [e, e, hl, hl, hl, hl, hl]
    decide +kernel
  · simpa only [W, Nat.cast_ofNat, value] using
      read_E g hT (moments l) hg (fun a => l a.1) (pair_diag l) θ 3
  · intro p hprime ho
    have h := read_E f (le_refl (proj φ).ker) id hf (selected l) (slope_diag l) θ p
    have hz : total l (pair φ θ) = 0 := total_comm hr _ _
    rw [selected_prime (a := pair φ θ) (hr _) hz _ hprime ho] at h
    exact h

end GroupLawSeparation
