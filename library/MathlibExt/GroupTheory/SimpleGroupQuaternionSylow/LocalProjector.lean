/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.PrincipalBlock
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.Characters
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.Interpolation
import MathlibExt.GroupTheory.BurnsidePaqb.CentralCharacter

/-!
# Local realization of the principal block projector

View characters and all their right translates as vectors indexed by the group. The class-sum
matrices act on these vectors by their usual central character values. Interpolation over the
local coefficient ring isolates precisely the congruence class of the trivial character.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

open BurnsidePaqb Matrix

private abbrev O := integralClosure ℤ ℂ

private def IsSpectrum {G : Type} [Group G] [Fintype G] (A : Matrix G G ℂ) (f : Irr G → ℂ) :=
  ∀ (c : Irr G) (b : G), A *ᵥ (fun x ↦ Irr.charFun G c (x * b)) =
    f c • (fun x ↦ Irr.charFun G c (x * b))

private theorem isSpectrum_mul {G : Type} [Group G] [Fintype G] {A B : Matrix G G ℂ}
    {u v : Irr G → ℂ} (hA : IsSpectrum A u) (hB : IsSpectrum B v) : IsSpectrum (A * B) (u * v) := by
  intro c b
  rw [← Matrix.mulVec_mulVec, hB, Matrix.mulVec_smul, hA, smul_smul, mul_comm, Pi.mul_apply]

private def spectra {G : Type} [Group G] [Fintype G] [DecidableEq G] {R : Type*} [CommRing R]
    (j : R →+* ℂ) : Subalgebra R (Irr G → R) where
  carrier := {f | ∃ A : Matrix G G R, IsSpectrum (j.mapMatrix A) (fun c ↦ j (f c))}
  mul_mem' := by
    rintro f g ⟨A, hA⟩ ⟨B, hB⟩
    refine ⟨A * B, fun c b ↦ ?_⟩
    simpa only [map_mul, Pi.mul_apply] using isSpectrum_mul hA hB c b
  add_mem' := by
    rintro f g ⟨A, hA⟩ ⟨B, hB⟩
    refine ⟨A + B, fun c b ↦ ?_⟩
    simp only [map_add, Matrix.add_mulVec, hA c b, hB c b, Pi.add_apply, add_smul]
  algebraMap_mem' a := by
    refine ⟨Matrix.diagonal fun _ ↦ a, fun c b ↦ ?_⟩
    ext i
    simp [RingHom.mapMatrix_apply, Matrix.diagonal_map, Matrix.mulVec_diagonal]

/-- **Integral class scalar.** For an element $s$ of a finite group and an ordinary irreducible
character $\chi$, this algebraic integer is $|s^G|\chi(s)/\chi(1)$. At the identity it is one.

Source: [T. Breuer, *Blocks of Character Tables* (§3.2-1, central characters)][breuerCTBlocks]. -/
@[expose] public noncomputable def integralClassWeight {G : Type} [Group G] [Fintype G] (s : G)
    (c : Irr G) : integralClosure ℤ ℂ :=
  ⟨(conjClass s).card * Irr.charFun G c s / Irr.charFun G c 1, by
    let V := (Irr.repBundle G c).val
    let ρ : Representation ℂ G V := V.ρ
    have hs : CategoryTheory.Simple V := (Irr.repBundle G c).property
    have hr : ρ.IsIrreducible := irreducible_of_simple_fdrep_aux G V ρ rfl
    rw [mem_integralClosure_iff]
    simpa only [Irr.charFun_eq_repBundle_char] using classSum_centralScalar_isIntegral ρ s⟩

private noncomputable abbrev weight {G : Type} [Group G] [Fintype G] (s : G) (c : Irr G) :=
  integralClassWeight s c

private theorem weight_mem {G : Type} [Group G] [Fintype G] [DecidableEq G] {R : Type*}
    [CommRing R] (a : O →+* R) (j : R →+* ℂ) (hj : ∀ o : O, j (a o) = (o : ℂ)) (s : G) :
    (fun c : Irr G ↦ a (weight s c)) ∈ spectra j := by
  classical
  let T (x : G) : Equiv.Perm G := Equiv.mulLeft x
  refine ⟨∑ x ∈ conjClass s, (T x).permMatrix R, fun c b ↦ ?_⟩
  have hm (x : G) : j.mapMatrix ((T x).permMatrix R) = (T x).permMatrix ℂ := by
    ext i l
    simp [RingHom.mapMatrix_apply, Matrix.map_apply, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, apply_ite j]
  rw [map_sum, Finset.sum_congr rfl (fun x _ ↦ hm x), Matrix.sum_mulVec]
  funext i
  simpa only [Finset.sum_apply, Matrix.permMatrix_mulVec, Function.comp_apply, T,
    Equiv.coe_mulLeft, mul_assoc, Pi.smul_apply, smul_eq_mul, hj, weight, integralClassWeight] using
    sum_charFun_translate c s (i * b)

private theorem mem_iff_weight {G : Type} [Group G] [Fintype G]
    {I : Ideal O} {c : Irr G} : c ∈ principalCongruenceClass G I ↔
      ∀ s : G, weight s c - ((conjClass s).card : O) ∈ I := by
  classical
  change (c ∈ Finset.univ.filter _) ↔ _
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ c)]
  apply forall_congr' fun s ↦ ?_
  constructor
  · rintro ⟨z, hz, he⟩
    have h : z = weight s c - ((conjClass s).card : O) := by
      apply Subtype.ext
      simpa [weight, integralClassWeight] using he
    exact h ▸ hz
  · intro h
    exact ⟨_, h, by simp [weight, integralClassWeight]⟩

open Classical in
/-- **Integral interpolation on the principal congruence class.** Let $G$ be a finite group, $O$
the algebraic integers in $\mathbb C$, $I$ a prime ideal of $O$, and $R=O_I$. For any homomorphism
$j:R\to\mathbb C$ extending inclusion of $O$, there exists a matrix over $R$ indexed by $G$
whose image acts on each vector $x\mapsto\chi(xb)$, for each ordinary irreducible character
$\chi$ and $b\in G$, as the identity if $\chi$ has trivial central character modulo $I$, and as
zero otherwise. No assumption on the residue characteristic is needed.

Source: [T. Breuer, *Blocks of Character Tables* (§3.2-1, central congruences)][breuerCTBlocks]. -/
public theorem exists_local_spectrum {G : Type} [Group G] [Fintype G]
    (I : Ideal (integralClosure ℤ ℂ)) [I.IsPrime] (j : Localization.AtPrime I →+* ℂ)
    (hj : ∀ o : integralClosure ℤ ℂ, j (algebraMap _ _ o) = (o : ℂ)) :
    ∃ E : Matrix G G (Localization.AtPrime I), ∀ (c : Irr G) (b : G),
      j.mapMatrix E *ᵥ (fun x ↦ Irr.charFun G c (x * b)) =
        if c ∈ principalCongruenceClass G I then (fun x ↦ Irr.charFun G c (x * b)) else 0 := by
  classical
  let a := algebraMap O (Localization.AtPrime I)
  let B := principalCongruenceClass G I
  have sep (c : Irr G) (hc : c ∈ B) (d : Irr G) (hd : d ∉ B) :
      ∃ f ∈ spectra j, IsUnit (f c - f d) := by
    obtain ⟨s, hs⟩ := Classical.not_forall.mp (mt (mem_iff_weight (I := I) (c := d)).mpr hd)
    refine ⟨_, weight_mem a j hj s, ?_⟩
    rw [← map_sub]
    apply IsLocalization.map_units (M := I.primeCompl) (Localization.AtPrime I)
      (⟨weight s c - weight s d, ?_⟩ : I.primeCompl)
    intro hmem
    apply hs
    convert I.sub_mem (mem_iff_weight.mp hc s) hmem using 1
    abel
  obtain ⟨E, he⟩ := indicator_mem_of_unit_differences (spectra j) B sep
  refine ⟨E, fun c b ↦ ?_⟩
  by_cases hc : c ∈ B <;> simpa [B, hc] using he c b

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
