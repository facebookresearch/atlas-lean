/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Exponent
import MathlibExt.GroupTheory.ExponentNilpotentLengthKourovka3Problem26.TensorExponent
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Nilpotent length of groups of exponent p^α q^β (Kourovka Notebook Problem 3.26)

We use the affine action on the tensor cube of the plane over the field of three elements.
Its linear part combines independent changes of basis with permutations of the three slots.
Five periodic commutator calculations force any normal series of length five with nilpotent
factors to contain a nonidentity translation in its bottom term.
-/

namespace MathlibExt.GroupTheory.ExponentNilpotentLengthKourovka3Problem26Wanted

/-!
Source: Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue, Problem 3.26
(not read; unverified). UnsolvedMath record UM-00700177 (`KOU-3.26`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Nilpotent length at most `n`: a chain of `n + 1` normal subgroups from `1` to `G` with nilpotent
factors, a factor `K / L` being nilpotent when some term of the lower central series of `K`
(commutators taken in `G`) lies in `L`. Exponent dividing `p^α q^β` is used; it gives the same claim
as exponent equal to `p^α q^β`, since a smaller exponent `p^a q^b` has `a + b ≤ α + β`.
-/

@[expose] public section

/-- `G` has nilpotent (Fitting) length at most `n`: a chain `1 = N₀ ≤ N₁ ≤ ⋯ ≤ Nₙ = G` of normal
subgroups with nilpotent factors, where `Nᵢ₊₁ / Nᵢ` is nilpotent when some term of the lower
central series of `Nᵢ₊₁` (computed with commutator subgroups in `G`) lies in `Nᵢ`. -/
def NilpotentLengthLE (G : Type) [Group G] (n : ℕ) : Prop :=
  ∃ N : Fin (n + 1) → Subgroup G, N 0 = ⊥ ∧ N (Fin.last n) = ⊤ ∧ (∀ i, (N i).Normal) ∧
    ∀ i : Fin n, N i.castSucc ≤ N i.succ ∧
      ∃ c : ℕ, (fun M : Subgroup G => ⁅M, N i.succ⁆)^[c] (N i.succ) ≤ N i.castSucc

/-- Kourovka 3.26 (F. Gross; V. D. Mazurov): for all primes `p, q` and all `α, β`, a finite group
of exponent dividing `p^α q^β` has nilpotent length at most `α + β`. -/
def exponentBoundsNilpotentLength : Prop :=
  ∀ (p q α β : ℕ) (G : Type) [Group G] [Finite G], p.Prime → q.Prime →
    Monoid.exponent G ∣ p ^ α * q ^ β → NilpotentLengthLE G (α + β)

end

open scoped commutatorElement

section

variable {G : Type} [Group G]

private def sweep (x y : G) := ⁅y, x⁆

private lemma down {M N : Subgroup G} [N.Normal] {x y : G} (hx : x ∈ N)
    (h : ∃ c : ℕ, (fun L : Subgroup G => ⁅L, N⁆)^[c] N ≤ M)
    (r : ℕ) (hr : (sweep x)^[r + 1] y = y) : y ∈ M := by
  obtain ⟨c, hc⟩ := h
  have hy (z : G) : sweep x z ∈ N :=
    Subgroup.commutator_le_right (H₁ := ⊤) (H₂ := N)
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top z) hx)
  have hit (n : ℕ) (z : G) (hz : z ∈ N) :
      (sweep x)^[n] z ∈ (fun L : Subgroup G => ⁅L, N⁆)^[n] N := by
    induction n with
    | zero => exact hz
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact Subgroup.commutator_mem_commutator ih hx
  -- Back up by a multiple of the period so that the last c steps start inside N.
  have hh : (sweep x)^[(r + 1) * (c + 1)] y = y := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hr _
  rw [← hh, Nat.add_mul, one_mul, Nat.add_comm, Function.iterate_add_apply,
    Function.iterate_succ_apply]
  exact hc (hit c _ (hy _))

private lemma obstruction {s c b r i v : G}
    (hc : (sweep s)^[2] c = c) (hb : (sweep c)^[3] b = b)
    (hr : (sweep b)^[2] r = r) (hi : (sweep r)^[3] i = i)
    (hv : (sweep (i ^ 2))^[2] v = v) (hne : v ≠ 1) : ¬ NilpotentLengthLE G 5 := by
  rintro ⟨N, h0, h5, hn, hs⟩
  have h (k : Fin 5) {x y : G} (hx : x ∈ N k.succ) (n : ℕ)
      (hp : (sweep x)^[n + 1] y = y) : y ∈ N k.castSucc := by
    have := hn k.succ
    exact down hx (hs k).2 n hp
  have t : s ∈ N (4 : Fin 5).succ := by
    change s ∈ N (Fin.last 5)
    rw [h5]
    trivial
  have h4 := h 4 t 1 hc
  have h3 := h 3 h4 2 hb
  have h2 := h 2 h3 1 hr
  have h1 := h 1 h2 2 hi
  have hbot : v ∈ N 0 := h 0 ((N _).pow_mem h1 2) 1 hv
  rw [h0, Subgroup.mem_bot] at hbot
  exact hne hbot

end

open Module AffineTensor

local notation "K" => ZMod 3
local notation "E" => Fin 2 → K
local notation "M" => Matrix (Fin 2) (Fin 2) K
local notation "V" => (Fin 3 → Fin 2) → K
local notation "U" => V × K
local notation "Perm" => Equiv.Perm (Fin 3)

-- Units of this finite monoid realize the affine group. In fact every member is a unit:
-- the exponent bound gives an inverse without choosing factorizations of the inverse map.
private def affine : Submonoid (End K U) where
  carrier := {f | (∀ u, (f u).2 = u.2) ∧ ∃ (D : Fin 3 → M) (_ : ∀ j, IsUnit (D j)) (σ : Perm),
    ∀ x, f (pureTensor x, 0) = (pureTensor (fun j => (D j).mulVec (x (σ j))), 0)}
  one_mem' := by
    refine ⟨fun _ => rfl, fun _ => 1, fun _ => isUnit_one, 1, fun x => ?_⟩
    simp
  mul_mem' := by
    rintro f g ⟨hf, D, hD, σ, hσ⟩ ⟨hg, A, hA, τ, hτ⟩
    refine ⟨fun u => (hf (g u)).trans (hg u), fun j => D j * A (σ j),
      fun j => (hD j).mul (hA _), σ.trans τ, fun x => ?_⟩
    simp only [mul_apply_eq_comp, hτ, hσ, Matrix.mulVec_mulVec, Equiv.trans_apply]

private lemma pow_affine (a : affine) : a ^ 72 = 1 := by
  obtain ⟨ha, D, hD, σ, hσ⟩ := a.property
  exact Subtype.ext (AffineTensor.pow_eq_one a.val ha D hD σ hσ)

local notation "G" => affineˣ

private lemma exponent : Monoid.exponent G ∣ 72 := by
  refine Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr fun a => Units.ext ?_
  rw [Units.val_pow_eq_pow_val, pow_affine, Units.val_one]

private def act (a : G) : End K U := a.val.val

private lemma act_mul (a b : G) (u : U) : act (a * b) u = act a (act b u) := rfl

private lemma act_ext {a b : G}
    (h : ∀ x, act a (pureTensor x, 0) = act b (pureTensor x, 0))
    (h₁ : act a (0, 1) = act b (0, 1)) : a = b := by
  suffices act a = act b from Units.ext (Subtype.ext this)
  refine LinearMap.ext fun ⟨v, t⟩ => ?_
  rw [show (v, t) = (v, 0) + t • ((0, 1) : U) by simp]
  rw [map_add, map_add, map_smul, map_smul, h₁, eq_on_plane h]

private def tensor (D : Fin 3 → M) (σ : Perm) : End K V :=
  let A : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) K := Matrix.of fun i k => ∏ j, D j (i j) (k j)
  A.mulVecLin.comp (LinearMap.funLeft K K fun k => k ∘ σ.symm)

private lemma tensor_pure (D : Fin 3 → M) (σ : Perm) (x : Fin 3 → E) :
    tensor D σ (pureTensor x) = pureTensor (fun j => (D j).mulVec (x (σ j))) := by
  have perm : (LinearMap.funLeft K K (fun k => k ∘ σ.symm)) (pureTensor x) =
      pureTensor (x ∘ σ) := by
    funext i
    change (∏ j, x j (i (σ.symm j))) = ∏ j, x (σ j) (i j)
    rw [← Equiv.prod_comp σ (fun j => x j (i (σ.symm j)))]
    simp
  unfold tensor
  rw [LinearMap.comp_apply, perm, Matrix.mulVecLin_apply]
  funext i
  simp only [pureTensor, Matrix.mulVec, Matrix.of_apply, dotProduct, Function.comp_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.prod_mul_distrib.symm

private def block (D : Fin 3 → M) (σ : Perm) (hD : ∀ j, (D j).det ≠ 0) : G := by
  have hu (j) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hD j))
  let a : affine := ⟨(tensor D σ).prodMap LinearMap.id, fun _ => rfl, D, hu, σ, fun x =>
    Prod.ext (tensor_pure D σ x) rfl⟩
  exact Units.ofPowEqOne a 72 (pow_affine a) (by decide)

private lemma block_pure (D : Fin 3 → M) (σ : Perm) (hD : ∀ j, (D j).det ≠ 0) (x : Fin 3 → E) :
    act (block D σ hD) (pureTensor x, 0) = (pureTensor (fun j => (D j).mulVec (x (σ j))), 0) := by
  exact Prod.ext (tensor_pure D σ x) rfl

private lemma block_origin (D : Fin 3 → M) (σ : Perm) (hD : ∀ j, (D j).det ≠ 0) :
    act (block D σ hD) (0, 1) = (0, 1) := by
  exact Prod.ext (map_zero (tensor D σ)) rfl

-- Check [a, b] = c as ab = cba: only the three slots and their matrices need comparing.
private lemma sweep_block {A B C : Fin 3 → M} {σ τ ρ : Perm}
    {hA : ∀ j, (A j).det ≠ 0} {hB : ∀ j, (B j).det ≠ 0} {hC : ∀ j, (C j).det ≠ 0}
    (hp : ∀ j, τ (σ j) = σ (τ (ρ j)))
    (hm : ∀ j, A j * B (σ j) = C j * (B (ρ j) * A (τ (ρ j)))) :
    sweep (block B τ hB) (block A σ hA) = block C ρ hC := by
  rw [sweep, commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_assoc]
  apply act_ext
  · intro x
    simp only [act_mul, block_pure, Matrix.mulVec_mulVec, hp, hm]
  · simp only [act_mul, block_origin]

private def translation (v : V) : G := by
  let a : affine := ⟨LinearMap.id + (LinearMap.snd K V K).smulRight (v, (0 : K)), by
    refine ⟨fun u => ?_, fun _ => 1, fun _ => isUnit_one, 1, fun x => ?_⟩ <;> simp⟩
  exact Units.ofPowEqOne a 72 (pow_affine a) (by decide)

private lemma translation_apply (v w : V) (t : K) :
    act (translation v) (w, t) = (w + t • v, t) := by
  change (w, t) + t • ((v, 0) : U) = _
  simp

-- In slot zero we use an element of order three inverted by a reflection, then
-- three elements of order four whose negatives are cycled by conjugation.
private lemma cycles : ¬ NilpotentLengthLE G 5 := by
  let B : M := !![2, 0; 1, 1]
  let R : M := !![0, 1; 2, 2]
  let I : M := !![0, 1; 2, 0]
  let J : M := !![1, 1; 1, 2]
  let L : M := !![1, 2; 2, 2]
  let s := block (fun _ => 1) (Equiv.swap 0 1) (by simp)
  let c := block (fun _ => 1) (finRotate 3) (by simp)
  let c' := block (fun _ => 1) (finRotate 3).symm (by simp)
  let b := block ![B, B, 1] 1 (by decide +kernel)
  let b' := block ![1, B, B] 1 (by decide +kernel)
  let b'' := block ![B, 1, B] 1 (by decide +kernel)
  let r := block ![R, 1, 1] 1 (by decide +kernel)
  let r' := block ![R * R, 1, 1] 1 (by decide +kernel)
  let i := block ![-I, 1, 1] 1 (by decide +kernel)
  let j := block ![-J, 1, 1] 1 (by decide +kernel)
  let l := block ![-L, 1, 1] 1 (by decide +kernel)
  have hc : (sweep s)^[2] c = c := by
    have h₁ : sweep s c = c' := by apply sweep_block <;> decide +kernel
    have h₂ : sweep s c' = c := by apply sweep_block <;> decide +kernel
    exact (congrArg (sweep s) h₁).trans h₂
  have hb : (sweep c)^[3] b = b := by
    have h₁ : sweep c b = b' := by apply sweep_block <;> decide +kernel
    have h₂ : sweep c b' = b'' := by apply sweep_block <;> decide +kernel
    have h₃ : sweep c b'' = b := by apply sweep_block <;> decide +kernel
    exact (congrArg (sweep c) ((congrArg (sweep c) h₁).trans h₂)).trans h₃
  have hr : (sweep b)^[2] r = r := by
    have h₁ : sweep b r = r' := by apply sweep_block <;> decide +kernel
    have h₂ : sweep b r' = r := by apply sweep_block <;> decide +kernel
    exact (congrArg (sweep b) h₁).trans h₂
  have hi : (sweep r)^[3] i = i := by
    have h₁ : sweep r i = l := by apply sweep_block <;> decide +kernel
    have h₂ : sweep r l = j := by apply sweep_block <;> decide +kernel
    have h₃ : sweep r j = i := by apply sweep_block <;> decide +kernel
    exact (congrArg (sweep r) ((congrArg (sweep r) h₁).trans h₂)).trans h₃
  -- Squaring i negates exactly one factor, hence it negates the entire tensor.
  have neg (v : V) : act (i ^ 2) (v, 0) = (-v, 0) := by
    suffices act (i ^ 2) (v, 0) = (-1 : End K U) (v, 0) by simpa using this
    refine eq_on_plane (fun x => ?_) v
    have e : -I * -I = -1 := by decide +kernel
    simp only [sq, i, act_mul, block_pure, Equiv.Perm.one_apply, Matrix.mulVec_mulVec]
    ext k
    · simp [pureTensor, Fin.prod_univ_three, e, Matrix.neg_mulVec]
    · simp
  have origin : act (i ^ 2) (0, 1) = (0, 1) := by simp only [sq, i, act_mul, block_origin]
  have ht (v : V) : sweep (i ^ 2) (translation v) = translation (-v) := by
    rw [sweep, commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_assoc]
    apply act_ext
    · intro x
      simp [act_mul, translation_apply, neg]
    · have h : act (i ^ 2) (v, 1) = (-v, 1) := by
        rw [show (v, (1 : K)) = (v, 0) + (0, 1) by simp, map_add, origin, neg]
        simp
      have e : -v + -v = v := by
        funext k
        exact (by decide : ∀ a : K, -a + -a = a) (v k)
      simp [act_mul, translation_apply, h, origin, e]
  refine obstruction (v := translation 1) hc hb hr hi ?_ ?_
  · change sweep (i ^ 2) (sweep (i ^ 2) (translation 1)) = _
    rw [ht, ht, neg_neg]
  · intro he
    have hv := congrArg (fun a => (act a (0, 1)).1) he
    change (act (translation 1) (0, 1)).1 = 0 at hv
    simp [translation_apply] at hv

/--
Resolved false: some finite group of exponent `p^α q^β` has nilpotent length greater than `α + β`.
Source: Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue, Problem 3.26
(not read; unverified); resolution: E. I. Khukhro, Algebra and Logic 17 (1978), 473-482
(not read; unverified).
-/
public theorem exponentBoundsNilpotentLength_refuted : ¬ exponentBoundsNilpotentLength := by
  let : Finite (End K U) := Finite.of_injective (fun f : End K U => (f : U → U))
    (fun _ _ h => LinearMap.ext (congrFun h))
  exact fun h => cycles (h 2 3 3 2 G (by decide) (by decide) exponent)

end MathlibExt.GroupTheory.ExponentNilpotentLengthKourovka3Problem26Wanted
