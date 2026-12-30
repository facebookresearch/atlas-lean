/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

/-!
# Faithfully flat extensions adjoining compatible roots

For `p > 0` and a nontrivial ring `D`, the iterated root tower on a list of elements of `D` is
faithfully flat over `D` (`chain_flat`), and every entry of the list has a compatible system of
`p`-power roots in it (`chain_roots`).

Source: B. Bhatt, *On the direct summand conjecture and its derived variant*
(arXiv:1608.08882v2, 2017, proof of Proposition 5.2, unramified case).
-/

@[expose] public noncomputable section

namespace DirectSummandAux.Internal.RootTower

open Polynomial

private theorem flat_limit {R : Type*} [CommRing R] (F : ℕ → Type*)
    [∀ n, CommRing (F n)] [∀ n, Algebra R (F n)] [∀ n, Module.Flat R (F n)]
    (f : ∀ i j, i ≤ j → F i →ₐ[R] F j) [DirectedSystem F (f · · ·)] :
    Module.Flat R (DirectLimit F f) := by
  let ι := DirectLimit.Algebra.of F f
  apply Module.Flat.of_forall_isTrivialRelation
  intro l a x hx
  choose i y hy using fun j => DirectLimit.exists_eq_mk f (x j)
  let n := Finset.univ.sup i
  have hn (j) : i j ≤ n := Finset.le_sup (f := i) (Finset.mem_univ j)
  let z (j) := f (i j) n (hn j) (y j)
  have hz (j) : ι n (z j) = x j :=
    (DirectLimit.Algebra.of_f (f := f) (hn j) (y j)).trans (hy j).symm
  have hzero : ι n (∑ j, a j • z j) = 0 := by simp only [map_sum, map_smul, hz, hx]
  obtain ⟨m, hnm, hm⟩ := (DirectLimit.exists_eq_zero (f := f) ⟨n, ∑ j, a j • z j⟩).mp hzero
  change f n m hnm (∑ j, a j • z j) = 0 at hm
  simp only [map_sum, map_smul] at hm
  obtain ⟨k, c, w, hw, hc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (R := R) (M := F m) (f := a) (x := fun j => f n m hnm (z j)) hm
  refine ⟨k, c, fun j => ι m (w j), fun j => ?_, hc⟩
  have h := congrArg (ι m) (hw j)
  rw [map_sum] at h
  simp only [map_smul] at h
  rw [← h, ← hz j]
  exact (DirectLimit.Algebra.of_f (f := f) hnm (z j)).symm

variable {R : Type*} [CommRing R] (p : ℕ) (x : R)

/-- The polynomial `X ^ (p ^ n) - x`. -/
abbrev poly (n : ℕ) : R[X] := X ^ (p ^ n) - C x

/-- The algebra with a `p ^ n`-th root of `x` adjoined. -/
abbrev Stage (n : ℕ) := AdjoinRoot (poly p x n)

/-- The adjoined root at level `n` has `p ^ n`-th power `x`. -/
theorem root_pow (n : ℕ) :
    AdjoinRoot.root (poly p x n) ^ (p ^ n) = algebraMap R (Stage p x n) x := by
  have h := AdjoinRoot.eval₂_root (poly p x n)
  simp only [poly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
  exact sub_eq_zero.mp h

/-- The map from level `i` to level `j` compatible with the adjoined roots. -/
def transition (i j : ℕ) (h : i ≤ j) : Stage p x i →ₐ[R] Stage p x j :=
  AdjoinRoot.liftAlgHom (poly p x i) (Algebra.ofId R (Stage p x j))
    (AdjoinRoot.root (poly p x j) ^ (p ^ (j - i))) (by
      simp only [poly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
      rw [← pow_mul, ← pow_add, Nat.sub_add_cancel h]
      exact sub_eq_zero.mpr (root_pow p x j))

private theorem transition_root (i j : ℕ) (h : i ≤ j) :
    transition p x i j h (AdjoinRoot.root (poly p x i)) =
      AdjoinRoot.root (poly p x j) ^ (p ^ (j - i)) := AdjoinRoot.liftAlgHom_root ..

/-- The levels form a directed system. -/
instance instDirectedSystem : DirectedSystem (Stage p x) (transition p x · · ·) where
  map_self i y := by
    have h : transition p x i i le_rfl = AlgHom.id R (Stage p x i) := by
      apply AdjoinRoot.algHom_ext
      rw [transition_root, Nat.sub_self, pow_zero, pow_one, AlgHom.id_apply]
    exact DFunLike.congr_fun h y
  map_map k j i hij hjk y := by
    have h : (transition p x j k hjk).comp (transition p x i j hij) =
        transition p x i k (hij.trans hjk) := by
      apply AdjoinRoot.algHom_ext
      rw [AlgHom.comp_apply, transition_root, map_pow, transition_root, transition_root,
        ← pow_mul, ← pow_add, show k - j + (j - i) = k - i by omega]
    exact DFunLike.congr_fun h y

/-- The direct limit of the levels. -/
abbrev Carrier := DirectLimit (Stage p x) (transition p x)

/-- The map from level `n` to the direct limit. -/
abbrev incl (n : ℕ) : Stage p x n →ₐ[R] Carrier p x :=
  DirectLimit.Algebra.of (Stage p x) (transition p x) n

/-- The adjoined root of level `n` in the direct limit. -/
abbrev root (n : ℕ) := incl p x n (AdjoinRoot.root (poly p x n))

private theorem root_zero : root p x 0 = algebraMap R (Carrier p x) x := by
  have h := root_pow p x 0
  rw [pow_zero, pow_one] at h
  rw [root, h, AlgHom.commutes]

/-- The `p`-th power of each root is the previous one. -/
theorem root_succ (n : ℕ) : root p x (n + 1) ^ p = root p x n := by
  have h := DirectLimit.Algebra.of_f (f := transition p x) (Nat.le_succ n)
    (AdjoinRoot.root (poly p x n))
  rw [transition_root, show n.succ - n = 1 by omega, pow_one, map_pow] at h
  exact h

private theorem faithfullyFlat [Nontrivial R] (hp : 0 < p) :
    Module.FaithfullyFlat R (Carrier p x) := by
  have monic (n : ℕ) : (poly p x n).Monic := monic_X_pow_sub_C _ (pow_ne_zero n hp.ne')
  have : ∀ n, Module.Flat R (Stage p x n) := fun n => by
    have := (monic n).free_adjoinRoot
    infer_instance
  have : Module.Flat R (Carrier p x) := flat_limit _ (transition p x)
  have : Algebra.IsIntegral R (Carrier p x) := by
    constructor
    intro y
    obtain ⟨i, z, rfl⟩ := DirectLimit.exists_eq_mk (transition p x) y
    have := (monic i).finite_adjoinRoot
    exact (Algebra.IsIntegral.isIntegral (R := R) z).map (incl p x i)
  have hinj : Function.Injective (algebraMap R (Carrier p x)) := by
    refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
    rw [← (incl p x 0).commutes] at ha
    obtain ⟨j, h, hj⟩ := (DirectLimit.exists_eq_zero (f := transition p x)
      ⟨0, algebraMap R (Stage p x 0) a⟩).mp ha
    change transition p x 0 j h (algebraMap R (Stage p x 0) a) = 0 at hj
    rw [AlgHom.commutes] at hj
    have hdeg : 0 < (poly p x j).degree := by
      rw [poly, degree_X_pow_sub_C (pow_pos hp j)]
      exact_mod_cast pow_pos hp j
    exact (injective_iff_map_eq_zero _).mp
      (AdjoinRoot.of.injective_of_monic_of_degree_pos (monic j) hdeg) a hj
  apply Module.FaithfullyFlat.of_comap_surjective
  intro q
  obtain ⟨P, -, hP, hPq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral q.asIdeal
    (⊥ : Ideal (Carrier p x)) (by
      rw [Ideal.under, Ideal.comap_bot_of_injective _ hinj]
      exact bot_le)
  exact ⟨⟨P, hP⟩, PrimeSpectrum.ext_iff.mpr hPq⟩

universe u

variable {D : Type u} [CommRing D]

/-- The tower of roots of the image of `z` over a `D`-algebra. -/
def extend (B : CommAlgCat.{u} D) (z : D) : CommAlgCat.{u} D :=
  let E := Carrier p (algebraMap D B z)
  let : Algebra D E := ((algebraMap B E).comp (algebraMap D B)).toAlgebra
  CommAlgCat.of D E

/-- The iterated tower of roots of the entries of a list. -/
def chain : List D → CommAlgCat.{u} D
  | [] => CommAlgCat.of D D
  | z :: zs => extend p (chain zs) z

private theorem extend_flat [Nontrivial D] (hp : 0 < p) (B : CommAlgCat.{u} D)
    (hB : Module.FaithfullyFlat D B) (z : D) : Module.FaithfullyFlat D (extend p B z) := by
  let E := Carrier p (algebraMap D B z)
  let : Algebra D E := ((algebraMap B E).comp (algebraMap D B)).toAlgebra
  have : IsScalarTower D B E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Nontrivial B := (FaithfulSMul.algebraMap_injective D B).nontrivial
  have : Module.FaithfullyFlat B E := faithfullyFlat p _ hp
  exact Module.FaithfullyFlat.trans D B E

/-- For `p > 0`, the iterated tower over a nontrivial ring is faithfully flat. -/
theorem chain_flat [Nontrivial D] (hp : 0 < p) (zs : List D) :
    Module.FaithfullyFlat D (chain p zs) := by
  induction zs with
  | nil => exact (inferInstance : Module.FaithfullyFlat D D)
  | cons z zs ih => exact extend_flat p hp (chain p zs) ih z

/-- Every entry of the list has compatible `p`-power roots in the iterated tower. -/
theorem chain_roots (zs : List D) (z : D) (hz : z ∈ zs) :
    ∃ a : ℕ → chain p zs, a 0 = algebraMap D (chain p zs) z ∧ ∀ i, a (i + 1) ^ p = a i := by
  induction zs with
  | nil => simp at hz
  | cons w ws ih =>
    let B := chain p ws
    let E := Carrier p (algebraMap D B w)
    rcases List.mem_cons.mp hz with rfl | h
    · exact ⟨root p (algebraMap D B z), root_zero _ _, root_succ _ _⟩
    obtain ⟨a, h0, hs⟩ := ih h
    refine ⟨algebraMap B E ∘ a, ?_, fun i => ?_⟩
    · change algebraMap B E (a 0) = algebraMap B E (algebraMap D B z)
      rw [h0]
    · change (algebraMap B E (a (i + 1))) ^ p = algebraMap B E (a i)
      rw [← map_pow, hs]

end DirectSummandAux.Internal.RootTower
