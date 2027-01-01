/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.MolecularDynamics.AngularMomentumMatrices
public import Mathlib.Algebra.Lie.OfAssociative
public import MathlibExt.Analysis.InnerProductSpace.CauchyInterlacing
public import MathlibExt.Analysis.InnerProductSpace.DegenerateRayleighSchrodinger

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Weak-field anomalous Zeeman effect

The orbital and spin triples act on the same complex inner product space. Axes `0, 1, 2`
are `x, y, z`. The projection argument uses commutators, not a choice of Clebsch–Gordan
coefficients. Only the passage from compression to actual energy branches is perturbative.
-/

@[expose] public section

noncomputable section

namespace Domains.Physics.AnomalousZeeman

open Domains.Chemistry.MolecularDynamics (magneticNumber)
open MathlibExt.Analysis.InnerProductSpace.CauchyInterlacing (compression compression_apply)
open Module.End Filter Topology Asymptotics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The dot product of operator triples, multiplying in the indicated order. -/
def operatorDot (X Y : Fin 3 → Module.End ℂ H) : Module.End ℂ H :=
  X 0 * Y 0 + X 1 * Y 1 + X 2 * Y 2

/-- The squared angular momentum eigenvalue at quantum number `a`. -/
def casimirValue (hbar a : ℝ) : ℝ := hbar ^ 2 * (a * (a + 1))

/-- Hermitian components with the three cyclic angular momentum commutators. -/
structure IsAngularMomentum (hbar : ℝ) (X : Fin 3 → Module.End ℂ H) : Prop where
  symmetric : ∀ i, (X i).IsSymmetric
  cyclic : ∀ i, ⁅X i, X (i + 1)⁆ = (Complex.I * hbar) • X (i + 2)

/-- An LS-coupled multiplet. `s` and `n` are twice the spin and total quantum numbers.
The triangle bounds and parity give the unit-step coupling range. `M` is the full joint
Casimir eigenspace and `u` lists its magnetic states in increasing order. -/
structure IsMultiplet (hbar : ℝ) (L S : Fin 3 → Module.End ℂ H) (l s n : ℕ)
    (M : Submodule ℂ H) (u : OrthonormalBasis (Fin (n + 1)) ℂ M) : Prop where
  orbital : IsAngularMomentum hbar L
  spin : IsAngularMomentum hbar S
  commute : ∀ i j, Commute (L i) (S j)
  allowed : 2 * l ≤ s + n ∧ s ≤ 2 * l + n ∧ n ≤ 2 * l + s ∧ Even (2 * l + s + n)
  space : M = eigenspace (operatorDot L L) (casimirValue hbar l : ℂ) ⊓
    eigenspace (operatorDot S S) (casimirValue hbar (s / 2) : ℂ) ⊓
    eigenspace (operatorDot (L + S) (L + S)) (casimirValue hbar (n / 2) : ℂ)
  magnetic : ∀ k, (L + S) 2 (u k : H) = ((hbar * magneticNumber n k : ℝ) : ℂ) • (u k : H)

/-- The Landé factor for orbital `l`, spin `a` and positive total angular momentum `j`. -/
def landeFactor (l a j : ℝ) : ℝ :=
  1 + (j * (j + 1) + a * (a + 1) - l * (l + 1)) / (2 * (j * (j + 1)))

/-- The electronic Zeeman interaction for field `B` along the third axis, with orbital
and spin factors 1 and 2. -/
def interaction (hbar μ B : ℝ) (L S : Fin 3 → Module.End ℂ H) : Module.End ℂ H :=
  ((μ * B / hbar : ℝ) : ℂ) • (L 2 + (2 : ℂ) • S 2)

variable {hbar μ : ℝ} {L S : Fin 3 → Module.End ℂ H} {l s n : ℕ}
  {M : Submodule ℂ H} {u : OrthonormalBasis (Fin (n + 1)) ℂ M}

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma dot_cycle (X Y : Fin 3 → Module.End ℂ H) (i : Fin 3) :
    operatorDot X Y = X i * Y i + X (i + 1) * Y (i + 1) + X (i + 2) * Y (i + 2) := by
  let z := fun k => X k * Y k
  fin_cases i
  · rfl
  · change z 0 + z 1 + z 2 = z 1 + z 2 + z 0
    ac_rfl
  · change z 0 + z 1 + z 2 = z 2 + z 0 + z 1
    ac_rfl

private lemma rotate (i : Fin 3) : i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧
    i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 := by
  revert i
  decide

private lemma square_lie (A B : Module.End ℂ H) :
    ⁅A * A, B⁆ = A * ⁅A, B⁆ + ⁅A, B⁆ * A := by
  simp only [Ring.lie_def]
  noncomm_ring

private lemma IsAngularMomentum.rotate_lie (h : IsAngularMomentum hbar S) (i : Fin 3) :
    ⁅S (i + 1), S (i + 2)⁆ = (Complex.I * hbar) • S i ∧
    ⁅S (i + 2), S i⁆ = (Complex.I * hbar) • S (i + 1) := by
  obtain ⟨a, b, c, d⟩ := rotate i
  exact ⟨by simpa only [a, b] using h.cyclic (i + 1),
    by simpa only [c, d] using h.cyclic (i + 2)⟩

-- `T` transforms as a vector under `X`. First commute one component through the square.
private lemma casimir_lie {X T : Fin 3 → Module.End ℂ H} (ht : IsAngularMomentum hbar T)
    (hv : ∀ i j, ⁅X i, T j⁆ = ⁅T i, T j⁆) (i : Fin 3) :
    let κ := Complex.I * hbar
    ⁅operatorDot X X, T i⁆ = (2 * κ) •
      (T (i + 1) * X (i + 2) - T (i + 2) * X (i + 1) - κ • T i) := by
  intro κ
  have h₁ : X (i + 1) * T (i + 2) = κ • T i + T (i + 2) * X (i + 1) :=
    sub_eq_iff_eq_add.mp ((hv _ _).trans (ht.rotate_lie i).1)
  have h₂ : X (i + 2) * T (i + 1) = -(κ • T i) + T (i + 1) * X (i + 2) := by
    apply sub_eq_iff_eq_add.mp
    change ⁅X _, T _⁆ = _
    rw [hv, ← lie_skew, (ht.rotate_lie i).1]
  have h₃ : ⁅T (i + 1), T i⁆ = -(κ • T (i + 2)) := by
    rw [← lie_skew, ht.cyclic]
  rw [dot_cycle X X i, add_lie, add_lie, square_lie, square_lie, square_lie,
    hv, hv, hv, lie_self, h₃, (ht.rotate_lie i).2]
  simp only [mul_zero, zero_mul, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, h₁, h₂]
  unfold κ
  module

private lemma IsAngularMomentum.central (h : IsAngularMomentum hbar S) (i : Fin 3) :
    Commute (operatorDot S S) (S i) := by
  rw [commute_iff_lie_eq, casimir_lie h (fun _ _ => rfl) i, ← Ring.lie_def,
    (h.rotate_lie i).1, sub_self, smul_zero]

private lemma IsMultiplet.total (h : IsMultiplet hbar L S l s n M u) :
    IsAngularMomentum hbar (L + S) where
  symmetric i := (h.orbital.symmetric i).add (h.spin.symmetric i)
  cyclic i := by
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, add_lie, lie_add, lie_add,
      (h.commute i (i + 1)).lie_eq, (h.commute (i + 1) i).symm.lie_eq, h.orbital.cyclic,
      h.spin.cyclic, smul_add, zero_add, add_zero]

private lemma IsMultiplet.spin_lie (h : IsMultiplet hbar L S l s n M u) (i j : Fin 3) :
    ⁅(L + S) i, S j⁆ = ⁅S i, S j⁆ := by
  rw [Pi.add_apply, add_lie, (h.commute i j).lie_eq, zero_add]

-- The two commutators on the left vanish after compression. On the right the two
-- scalar products are Casimir combinations, leaving just one unknown component.
private lemma projection_identity {X T : Fin 3 → Module.End ℂ H}
    (hx : IsAngularMomentum hbar X) (ht : IsAngularMomentum hbar T)
    (hv : ∀ i j, ⁅X i, T j⁆ = ⁅T i, T j⁆) (i : Fin 3) :
    let K := operatorDot X X
    ⁅K, T (i + 1)⁆ * X (i + 2) - ⁅K, T (i + 2)⁆ * X (i + 1) =
      (2 * (Complex.I * hbar)) • (operatorDot T X * X i - T i * K) := by
  intro K
  obtain ⟨a, b, c, d⟩ := rotate i
  have h₁ := sub_eq_iff_eq_add.mp (show X i * X (i + 1) - X (i + 1) * X i = _ from hx.cyclic i)
  have h₂ : X i * X (i + 2) = -((Complex.I * hbar) • X (i + 1)) + X (i + 2) * X i := by
    apply sub_eq_iff_eq_add.mp
    change ⁅X _, X _⁆ = _
    rw [← lie_skew, (hx.rotate_lie i).2]
  unfold K
  rw [casimir_lie ht hv, casimir_lie ht hv, a, b, c, d, smul_mul_assoc, smul_mul_assoc,
    ← smul_sub, dot_cycle T X i, dot_cycle X X i]
  congr 1
  simp only [sub_mul, add_mul, mul_add, smul_mul_assoc, mul_assoc, h₁, h₂, mul_neg, mul_smul_comm]
  abel

private lemma IsMultiplet.invariant (h : IsMultiplet hbar L S l s n M u) (i : Fin 3)
    {v : H} (hv : v ∈ M) : (L + S) i v ∈ M := by
  have aux {X Y : Fin 3 → Module.End ℂ H} (hc : ∀ j, Commute (X j) (Y i)) :
      Commute (operatorDot X X) (Y i) :=
    ((Commute.mul_left (hc 0) (hc 0)).add_left ((hc 1).mul_left (hc 1))).add_left
      ((hc 2).mul_left (hc 2))
  have hL := (h.orbital.central i).add_right (aux (X := L) (Y := S) fun j => h.commute j i)
  have hS := (aux (X := S) (Y := L) fun j => (h.commute i j).symm).add_right (h.spin.central i)
  rw [h.space] at hv ⊢
  exact ⟨⟨mapsTo_genEigenspace_of_comm hL _ 1 hv.1.1, mapsTo_genEigenspace_of_comm hS _ 1 hv.1.2⟩,
    mapsTo_genEigenspace_of_comm (h.total.central i) _ 1 hv.2⟩

private lemma IsMultiplet.casimir (h : IsMultiplet hbar L S l s n M u) {v : H} (hv : v ∈ M) :
    operatorDot (L + S) (L + S) v = (casimirValue hbar (n / 2) : ℂ) • v := by
  rw [h.space] at hv
  exact mem_eigenspace_iff.mp hv.2

private lemma IsAngularMomentum.symmetric_sq (h : IsAngularMomentum hbar S) :
    (operatorDot S S).IsSymmetric := by
  simp only [operatorDot, ← pow_two]
  exact (((h.symmetric 0).pow 2).add ((h.symmetric 1).pow 2)).add ((h.symmetric 2).pow 2)

private lemma casimir_ne (hh : 0 < hbar) (hn : 0 < n) :
    (casimirValue hbar (n / 2) : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  unfold casimirValue
  positivity

private lemma factor_identity (hbar l a j : ℝ) (hj : 0 < j) :
    2 * ((landeFactor l a j - 1) * casimirValue hbar j) =
      casimirValue hbar j + casimirValue hbar a - casimirValue hbar l := by
  unfold landeFactor casimirValue
  field_simp
  ring

-- Twice S · J is J² + S² − L²; in particular it acts by a scalar on the whole space M.
private lemma IsMultiplet.dot_spin (h : IsMultiplet hbar L S l s n M u) (hn : 0 < n)
    {v : H} (hv : v ∈ M) :
    let g := landeFactor l (s / 2) (n / 2)
    operatorDot S (L + S) v = (((g - 1) * casimirValue hbar (n / 2) : ℝ) : ℂ) • v := by
  intro g
  have heq : (2 : ℂ) • operatorDot S (L + S) = operatorDot (L + S) (L + S) +
      operatorDot S S - operatorDot L L := by
    have hc (i : Fin 3) := (h.commute i i).eq
    simp only [operatorDot, Pi.add_apply, mul_add, add_mul, hc]
    module
  have hm := hv
  rw [h.space] at hm
  rw [← smul_right_inj (two_ne_zero (α := ℂ)), ← LinearMap.smul_apply, heq,
    LinearMap.sub_apply, LinearMap.add_apply, h.casimir hv,
    mem_eigenspace_iff.mp hm.1.2, mem_eigenspace_iff.mp hm.1.1, ← add_smul, ← sub_smul, smul_smul]
  congr 1
  exact_mod_cast (factor_identity hbar l (s / 2) (n / 2) (by positivity)).symm

private lemma IsMultiplet.expectation (h : IsMultiplet hbar L S l s n M u)
    (hh : 0 < hbar) (hn : 0 < n) (v : M) (hv : ‖v‖ = 1) :
    inner ℂ (v : H) (operatorDot (L + S) (L + (2 : ℂ) • S) v) /
      (casimirValue hbar (n / 2) : ℂ) = (landeFactor l (s / 2) (n / 2) : ℂ) := by
  have hdot : operatorDot (L + S) (L + (2 : ℂ) • S) =
      operatorDot (L + S) (L + S) + operatorDot S (L + S) := by
    have hc (i : Fin 3) := (h.commute i i).eq
    simp only [operatorDot, Pi.add_apply, Pi.smul_apply, mul_add, add_mul, mul_smul_comm, hc]
    module
  rw [hdot, LinearMap.add_apply, h.casimir v.2, h.dot_spin hn v.2,
    inner_add_right, inner_smul_right, inner_smul_right,
    inner_self_eq_one_of_norm_eq_one (show ‖(v : H)‖ = 1 from hv), div_eq_iff (casimir_ne hh hn)]
  push_cast
  ring

section Projection

variable [M.HasOrthogonalProjection]

-- On an eigenspace of a symmetric operator the compression of any commutator with it
-- vanishes. This also applies when the second operator does not preserve the space.
private lemma project_lie {K : Module.End ℂ H} {q : ℝ} (hs : K.IsSymmetric)
    (he : ∀ v ∈ M, K v = (q : ℂ) • v) (T : Module.End ℂ H) {v : H} (hv : v ∈ M) :
    M.orthogonalProjectionOnto (⁅K, T⁆ v) = 0 := by
  apply ext_inner_left ℂ
  intro w
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, Ring.lie_def, LinearMap.sub_apply,
    mul_apply_eq_comp, mul_apply_eq_comp, inner_sub_right, ← hs, he _ w.2, he _ hv,
    map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, sub_self, inner_zero_right]

private lemma IsMultiplet.project_spin (h : IsMultiplet hbar L S l s n M u)
    (hh : 0 < hbar) (hn : 0 < n) (i : Fin 3) (v : M) :
    let g := landeFactor l (s / 2) (n / 2)
    (M.orthogonalProjectionOnto (S i v) : H) = ((g - 1 : ℝ) : ℂ) • (L + S) i v := by
  intro g
  let J := L + S
  let P := M.orthogonalProjectionOnto
  have hz := project_lie (M := M) h.total.symmetric_sq (fun _ hx => h.casimir hx)
  have hid := congrArg (fun A : Module.End ℂ H => P (A v))
    (projection_identity h.total h.spin h.spin_lie i)
  have hi := h.invariant i v.2
  have hκ : 2 * (Complex.I * (hbar : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hh.ne'))
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, map_sub,
    hz _ (h.invariant (i + 2) v.2), hz _ (h.invariant (i + 1) v.2), sub_self,
    LinearMap.smul_apply, map_smul, eq_comm, smul_eq_zero, or_iff_right hκ,
    LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, h.dot_spin hn hi,
    h.casimir v.2, map_smul, map_sub, map_smul, map_smul, sub_eq_zero] at hid
  have hP : P (J i v) = (⟨J i v, hi⟩ : M) :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨J i v, hi⟩
  rw [hP, Complex.ofReal_mul, mul_comm, ← smul_smul, smul_right_inj (casimir_ne hh hn)] at hid
  exact congrArg Subtype.val hid.symm

private lemma IsMultiplet.project_moment (h : IsMultiplet hbar L S l s n M u)
    (hh : 0 < hbar) (hn : 0 < n) (i : Fin 3) (v : M) :
    (compression ((L + (2 : ℂ) • S) i) M v : H) =
      (landeFactor l (s / 2) (n / 2) : ℂ) • (L + S) i v := by
  have hP := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
    (⟨(L + S) i v, h.invariant i v.2⟩ : M)
  have hsum : (L + (2 : ℂ) • S) i = (L + S) i + S i := by
    simp only [Pi.add_apply, two_smul, add_assoc]
  rw [compression_apply, hsum, LinearMap.add_apply, map_add, Submodule.coe_add,
    h.project_spin hh hn, hP, Complex.ofReal_sub, Complex.ofReal_one]
  module

private lemma interaction_eq (hbar μ B : ℝ) (L S : Fin 3 → Module.End ℂ H) :
    interaction hbar μ B L S = ((μ * B / hbar : ℝ) : ℂ) • ((L + S) 2 + S 2) := by
  simp only [interaction, Pi.add_apply, two_smul, add_assoc]

private lemma IsMultiplet.project_interaction (h : IsMultiplet hbar L S l s n M u)
    (hh : 0 < hbar) (hn : 0 < n) (μ B : ℝ) (v : M) :
    (compression (interaction hbar μ B L S) M v : H) =
      ((μ * B / hbar * landeFactor l (s / 2) (n / 2) : ℝ) : ℂ) • (L + S) 2 v := by
  rw [interaction, compression_apply, LinearMap.smul_apply, map_smul, Submodule.coe_smul_of_tower]
  rw [Complex.ofReal_mul, ← smul_smul]
  exact congrArg (((μ * B / hbar : ℝ) : ℂ) • ·) (h.project_moment hh hn 2 v)

private lemma IsMultiplet.diagonal (h : IsMultiplet hbar L S l s n M u)
    (hh : 0 < hbar) (hn : 0 < n) (μ B : ℝ) (k : Fin (n + 1)) :
    compression (interaction hbar μ B L S) M (u k) =
      ((μ * landeFactor l (s / 2) (n / 2) * magneticNumber n k * B : ℝ) : ℂ) • u k := by
  apply Subtype.ext
  rw [h.project_interaction hh hn, h.magnetic, smul_smul, Submodule.coe_smul_of_tower,
    ← Complex.ofReal_mul]
  congr 2
  field_simp

end Projection

-- A nonzero term of the basis-change determinant pairs the two lists including repeated
-- eigenvalues. This makes no assumption about the order or sign of the slopes.
private lemma match_eigenbases {d : ℕ} {W : Module.End ℂ H} (hw : W.IsSymmetric)
    (u b : OrthonormalBasis (Fin d) ℂ H) (f g : Fin d → ℝ)
    (hu : ∀ i, W (u i) = (f i : ℂ) • u i) (hb : ∀ i, W (b i) = (g i : ℂ) • b i) :
    ∃ σ : Equiv.Perm (Fin d), ∀ i, g (σ i) = f i := by
  have hd := Matrix.det_ne_zero_of_left_inverse
    (u.toBasis.toMatrix_mul_toMatrix_flip b.toBasis)
  rw [Matrix.det_apply'] at hd
  obtain ⟨σ, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  refine ⟨σ, fun i => ?_⟩
  have hn := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hs) i (Finset.mem_univ i)
  rw [Module.Basis.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply,
    u.coe_toBasis] at hn
  have he := hw (b (σ i)) (u i)
  rw [hb, hu, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at he
  exact Complex.ofReal_injective (mul_right_cancel₀ hn he)

private lemma weak_accuracy {d : ℕ} {energy : Fin d → ℝ → ℝ} {slope : Fin d → ℝ}
    {E₀ : ℝ} (hμ : 0 < μ) {r : ℝ} (hr : 0 < r)
    (hO : ∀ i, (fun B => energy i B - (E₀ + B * slope i)) =O[𝓝 0] (fun B => B ^ 2)) :
    ∀ᶠ B in 𝓝 (0 : ℝ), ∀ k, |energy k B - E₀ - slope k * B| ≤ r * |μ * B| := by
  refine eventually_all.mpr fun i => ?_
  have he := ((hO i).trans_isLittleO (isLittleO_pow_id (by decide : 1 < 2))).def (mul_pos hr hμ)
  filter_upwards [he] with B hb
  rw [abs_mul, abs_of_pos hμ, ← mul_assoc, sub_sub, mul_comm (slope i)]
  simpa only [Real.norm_eq_abs] using hb

private lemma weak_gaps [FiniteDimensional ℂ H] (H₀ : Module.End ℂ H) (E₀ μ : ℝ)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ B in 𝓝 (0 : ℝ), ∀ E' : ℝ, H₀.HasEigenvalue (E' : ℂ) → E' ≠ E₀ →
      |μ * B| < r * |E' - E₀| := by
  have hf : Set.Finite {x : ℝ | H₀.HasEigenvalue (x : ℂ)} :=
    H₀.finite_hasEigenvalue.preimage Complex.ofReal_injective.injOn
  refine (eventually_all_finite hf).mpr fun x _ => ?_
  by_cases hx : x = E₀
  · exact Eventually.of_forall fun _ h => (h hx).elim
  have hc : ContinuousAt (fun B : ℝ => |μ * B|) 0 := (continuousAt_const.mul continuousAt_id).abs
  have hp := mul_pos hr (abs_pos.mpr (sub_ne_zero.mpr hx))
  exact (hc.eventually (gt_mem_nhds (by simpa using hp : |μ * 0| < r * |x - E₀|))).mono
    fun _ hb _ => hb

private lemma doublet (l n : ℕ) (hn : 0 < n) (h : n = 2 * l + 1 ∨ n + 1 = 2 * l) :
    let g := landeFactor l (1 / 2) (n / 2)
    g = ((n : ℝ) + 1) / (2 * l + 1) ∧
      ((n = 2 * l + 1 ∧ g = 1 + 1 / (2 * l + 1)) ∨
       (n + 1 = 2 * l ∧ g = 1 - 1 / (2 * l + 1))) := by
  intro g
  have eq : g = ((n : ℝ) + 1) / (2 * l + 1) := by
    have hl : (l : ℝ) = (n - 1 : ℝ) / 2 ∨ (l : ℝ) = (n + 1 : ℝ) / 2 := by
      rcases h with h | h
      · left
        linarith [show (n : ℝ) = 2 * l + 1 by exact_mod_cast h]
      · right
        linarith [show (n : ℝ) + 1 = 2 * l by exact_mod_cast h]
    unfold g landeFactor
    field_simp
    rcases hl with hl | hl <;> rw [hl] <;> ring
  refine ⟨eq, ?_⟩
  rw [eq]
  rcases h with h | h
  · refine Or.inl ⟨h, ?_⟩
    rw [show (n : ℝ) = 2 * l + 1 by exact_mod_cast h]
    field_simp
  · refine Or.inr ⟨h, ?_⟩
    rw [show (n : ℝ) + 1 = 2 * l by exact_mod_cast h]
    field_simp
    ring

private lemma pure_spin (s : ℕ) (hs : 0 < s) : landeFactor 0 (s / 2) (s / 2) = 2 := by
  unfold landeFactor
  field_simp
  ring

variable [FiniteDimensional ℂ H]

/-- **Weak-field anomalous Zeeman splitting and Landé factor.** For positive `hbar` and
Bohr magneton `μ`, take an LS multiplet of commuting orbital and spin angular momenta on a
finite-dimensional complex inner product space, with orbital `l`, spin `s/2`, allowed total
`j = n/2 > 0`, and magnetic basis `u` indexed by `m = -j, -j+1, …, j`.

Writing `J = L + S`, all three components of `L + 2S` compress to `g J` on the multiplet,
where `g = 1 + (j(j+1) + (s/2)(s/2+1) - l(l+1))/(2j(j+1))` is also the expectation of
`J · (L + 2S)` in any unit state there divided by `hbar² j(j+1)`. For every real field `B`,
`H_Z = (μ B/hbar)(J_z + S_z)` compresses to `(μ B/hbar) g J_z`, diagonal in `u` with shifts
`μ g m B` spaced by `μ g B`. The factors are 1 for zero spin, 2 for zero orbital momentum,
and `(2j+1)/(2l+1) = 1 ± 1/(2l+1)` for spin one-half and `j = l ± 1/2`.

Also derived here: if this is the entire eigenspace of a Hermitian `H₀` at real `E₀`,
`H₀ + H_Z` has analytic orthonormal eigenbranches near zero field with energies
`E₀ + B (μ g m) + O(B²)`, counting multiplicity. For every `r > 0`, near zero the field
energy `|μ B|` is below `r` times every other level gap from `E₀` and the errors are at most
`r |μ B|`. This local conclusion does not assert exact linearity of the perturbed energies.

Source: ATLAS, *Weak-field anomalous Zeeman splitting and Landé g-factor*, Theorem, parts
1–2. Its references are A. Landé, *Termstruktur und Zeemaneffekt der Multipletts*, Zeitschrift
für Physik 15 (1923), pp. 189–205 (not read; unverified); C. J. Foot, *Atomic Physics*,
Oxford University Press (2005), §5.5, Eqs. (5.20)–(5.23), pp. 86–89 (not read; unverified);
J. J. Sakurai and J. Napolitano, *Modern Quantum Mechanics*, 3rd ed., Cambridge University
Press (2020), §5.3 (not read; unverified). -/
theorem weakFieldAnomalousZeeman (h : IsMultiplet hbar L S l s n M u)
    (hh : 0 < hbar) (hμ : 0 < μ) (hn : 0 < n) :
    letI : CompleteSpace M := FiniteDimensional.completeSpace ℂ M
    let J := L + S
    let g := landeFactor l (s / 2) (n / 2)
    let slope := fun k => μ * g * magneticNumber n k
    let Z := fun B => interaction hbar μ B L S
    (∀ i (v : M), (compression ((L + (2 : ℂ) • S) i) M v : H) = (g : ℂ) • J i v) ∧
    (∀ v : M, ‖v‖ = 1 → inner ℂ (v : H) (operatorDot J (L + (2 : ℂ) • S) v) /
      (casimirValue hbar (n / 2) : ℂ) = (g : ℂ)) ∧
    (∀ B : ℝ, Z B = ((μ * B / hbar : ℝ) : ℂ) • (J 2 + S 2) ∧
      (∀ v : M, (compression (Z B) M v : H) = ((μ * B / hbar * g : ℝ) : ℂ) • J 2 v) ∧
      (∀ k, compression (Z B) M (u k) = ((slope k * B : ℝ) : ℂ) • u k) ∧
      ∀ k : Fin n, slope k.succ * B - slope k.castSucc * B = μ * g * B) ∧
    (s = 0 → n = 2 * l ∧ g = 1) ∧
    (l = 0 → n = s ∧ g = 2) ∧
    (s = 1 → g = ((n : ℝ) + 1) / (2 * l + 1) ∧
      ((n = 2 * l + 1 ∧ g = 1 + 1 / (2 * l + 1)) ∨
       (n + 1 = 2 * l ∧ g = 1 - 1 / (2 * l + 1)))) ∧
    ∀ (H₀ : Module.End ℂ H) (E₀ : ℝ), H₀.IsSymmetric → eigenspace H₀ (E₀ : ℂ) = M →
      ∃ (energy : Fin (n + 1) → ℝ → ℝ) (ψ : Fin (n + 1) → ℝ → H) (ε : ℝ), 0 < ε ∧
        (∀ x : ℝ, Module.finrank ℂ (eigenspace (compression (Z 1) M) (x : ℂ)) =
          Nat.card {k // slope k = x}) ∧
        (∀ k, AnalyticOnNhd ℝ (energy k) (Set.Ioo (-ε) ε) ∧
          AnalyticOnNhd ℝ (ψ k) (Set.Ioo (-ε) ε)) ∧
        (∀ B : ℝ, |B| < ε → Orthonormal ℂ (fun k => ψ k B) ∧
          ∀ k, (H₀ + Z B) (ψ k B) = (energy k B : ℂ) • ψ k B) ∧
        (∀ k, energy k 0 = E₀ ∧ (fun B => energy k B - (E₀ + B * slope k)) =O[𝓝 0]
          (fun B => B ^ 2)) ∧
        ∀ r : ℝ, 0 < r → ∀ᶠ B in 𝓝 (0 : ℝ), |B| < ε ∧
          (∀ E' : ℝ, H₀.HasEigenvalue (E' : ℂ) → E' ≠ E₀ → |μ * B| < r * |E' - E₀|) ∧
          ∀ k, |energy k B - E₀ - slope k * B| ≤ r * |μ * B| := by
  have : CompleteSpace M := FiniteDimensional.completeSpace ℂ M
  intro J g slope Z
  obtain ⟨hl, hs, hj, a, ha⟩ := h.allowed
  refine ⟨h.project_moment hh hn, h.expectation hh hn, ?_, ?_, ?_, ?_, ?_⟩
  · intro B
    refine ⟨interaction_eq _ _ _ _ _, h.project_interaction hh hn μ B, h.diagonal hh hn μ B, ?_⟩
    intro k
    simp only [slope, magneticNumber, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  · intro hz
    have he : n = 2 * l := by omega
    refine ⟨he, ?_⟩
    simp [g, hz, he, landeFactor]
  · intro hz
    have he : n = s := by omega
    refine ⟨he, ?_⟩
    simpa only [g, he, hz, Nat.cast_zero] using pure_spin s (by omega)
  · intro ho
    simpa only [g, ho, Nat.cast_one] using doublet l n hn (by omega)
  intro H₀ E₀ hs₀ hM
  subst M
  let V := Z 1
  have hv : V.IsSymmetric := by
    unfold V Z
    rw [interaction_eq]
    exact LinearMap.IsSymmetric.smul (Complex.conj_ofReal _)
      ((h.total.symmetric 2).add (h.spin.symmetric 2))
  have hz (B : ℝ) : Z B = (B : ℂ) • V := by
    unfold V Z interaction
    rw [smul_smul, ← Complex.ofReal_mul]
    congr 2
    ring
  have hd : Module.finrank ℂ (eigenspace H₀ (E₀ : ℂ)) = n + 1 := by
    rw [Module.finrank_eq_card_basis u.toBasis, Fintype.card_fin]
  have he : H₀.HasEigenvalue (E₀ : ℂ) := by
    rw [hasEigenvalue_iff, ← Submodule.nontrivial_iff_ne_bot]
    exact Module.nontrivial_of_finrank_pos (hd.symm ▸ Nat.succ_pos n :
      0 < Module.finrank ℂ (eigenspace H₀ (E₀ : ℂ)))
  obtain ⟨hw, shift, b, energy, ψ, ε, hε, _, hmult, hb, hana, hpair, hinit, _⟩ :=
    WantedExt.Physics.degenerate_first_order_rayleigh_schrodinger H₀ V hs₀ hv E₀ he
      (n + 1) (by omega) hd
  have hu (i) : compression V (eigenspace H₀ (E₀ : ℂ)) (u i) = (slope i : ℂ) • u i := by
    simpa only [mul_one] using h.diagonal hh hn μ 1 i
  obtain ⟨σ, hσ⟩ := match_eigenbases hw u b slope shift hu hb
  have hO (i) : (fun B => energy (σ i) B - (E₀ + B * slope i)) =O[𝓝 0] (fun B => B ^ 2) := by
    rw [← hσ i]
    exact (hinit (σ i)).2.2
  refine ⟨energy ∘ σ, ψ ∘ σ, ε, hε, ?_, fun k => hana (σ k), ?_,
    fun k => ⟨(hinit (σ k)).1, hO k⟩, ?_⟩
  · intro x
    exact (hmult x).trans (Nat.card_congr (σ.subtypeEquiv (fun k => by rw [hσ k])).symm)
  · intro B hB
    obtain ⟨ho, hp⟩ := hpair B hB
    rw [hz]
    exact ⟨ho.comp σ σ.injective, fun k => hp (σ k)⟩
  · intro r hr
    have hi : ∀ᶠ B in 𝓝 (0 : ℝ), |B| < ε := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with B hB
      exact abs_lt.mpr hB
    exact hi.and ((weak_gaps H₀ E₀ μ hr).and
      (weak_accuracy (energy := energy ∘ σ) hμ hr hO))

/-- At total angular momentum zero the multiplet has dimension one, the spin quantum
number equals the orbital one, and the compressed Zeeman interaction is zero for every
field. This statement uses no Landé factor. -/
theorem zero_total_zeeman {u : OrthonormalBasis (Fin 1) ℂ M}
    (h : IsMultiplet hbar L S l s 0 M u) (hh : 0 < hbar) (μ B : ℝ) :
    letI : CompleteSpace M := FiniteDimensional.completeSpace ℂ M
    Module.finrank ℂ M = 1 ∧ s = 2 * l ∧ compression (interaction hbar μ B L S) M = 0 := by
  have : CompleteSpace M := FiniteDimensional.completeSpace ℂ M
  refine ⟨by rw [Module.finrank_eq_card_basis u.toBasis, Fintype.card_fin], ?_, ?_⟩
  · obtain ⟨h₁, h₂, _⟩ := h.allowed
    omega
  let J := L + S
  have hz : J 2 ∘ₗ M.subtype = 0 := by
    apply u.toBasis.ext
    intro k
    rw [u.coe_toBasis, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.zero_apply]
    have hk : k = 0 := Subsingleton.elim _ _
    simpa [J, hk, magneticNumber] using h.magnetic k
  have hzero : ∀ v ∈ M, J 2 v = 0 := fun v hv => LinearMap.congr_fun hz ⟨v, hv⟩
  have hk : Complex.I * (hbar : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hh.ne')
  have hx : ∀ v ∈ M, J 0 v = ((0 : ℝ) : ℂ) • v := by
    intro v hv
    have hc : ⁅J 1, J 2⁆ = (Complex.I * hbar) • J 0 := h.total.cyclic 1
    have he := LinearMap.congr_fun hc v
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      hzero v hv, hzero _ (h.invariant 1 hv), map_zero, sub_self, LinearMap.smul_apply] at he
    rw [Complex.ofReal_zero, zero_smul]
    exact (smul_eq_zero.mp he.symm).resolve_left hk
  ext v
  have hc : ⁅J 0, S 1⁆ = (Complex.I * hbar) • S 2 :=
    (h.spin_lie 0 1).trans (h.spin.cyclic 0)
  have hs := project_lie (h.total.symmetric 0) hx (S 1) v.2
  rw [hc, LinearMap.smul_apply, map_smul] at hs
  rw [compression_apply, interaction_eq, LinearMap.smul_apply, LinearMap.add_apply, hzero _ v.2,
    zero_add, map_smul, (smul_eq_zero.mp hs).resolve_left hk, smul_zero, LinearMap.zero_apply]

end Domains.Physics.AnomalousZeeman
