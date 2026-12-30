/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_IsLocalRing_isRegular_of_systemOfParameters.lean`
and `P2M/Sol/S_IsLocalRing_isRegular_of_systemOfParameters.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import Mathlib.RingTheory.Depth.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.Data.ENat.Lattice
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.KrullDimension.LocalRing
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import MathlibExt.RingTheory.Depth.FiniteLocalHom
import MathlibExt.RingTheory.Depth.QuotSMulTop

/-!
# Systems of parameters in Cohen–Macaulay local rings

Let `R` be a Noetherian local ring with `depth R = dim R = d`, i.e. a Cohen–Macaulay local
ring. We prove that every system of parameters of `R` is an `R`-regular sequence: if
`x₁, …, x_d` lie in the maximal ideal and `R ⧸ (x₁, …, x_d)` has Krull dimension zero, then
`x₁, …, x_d` is a regular sequence.

Depth is Mathlib's `IsLocalRing.depth`, defined through `Ext`. The proof uses two facts about
Noetherian local rings. The depth of a nonzero finite module `M` drops by one modulo an element of
the maximal ideal that is a nonzerodivisor on `M` (`IsLocalRing.depth_quotSMulTop_add_one`). The
depth of a finite module over the target of a finite local homomorphism is unchanged under
restriction of scalars (`IsLocalRing.depth_eq_depth_of_finite_of_isLocalHom`).

The key step is unmixedness: every associated prime `p` of `R` satisfies
`depth R ≤ dim (R ⧸ p)`, so in the Cohen–Macaulay case `dim (R ⧸ p) = dim R`. A parameter
therefore avoids all associated primes and is a nonzerodivisor, and the statement follows by
induction on `d`.

## Main results

* `IsLocalRing.isRegular_of_systemOfParameters`: in a Cohen–Macaulay Noetherian local ring,
  every system of parameters is a regular sequence.
-/

@[expose] public section

open IsLocalRing RingTheory RingTheory.Sequence Module
open scoped Pointwise

namespace IsLocalRing.SystemOfParameters

universe u

section Quotient

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- Let `R` be a commutative local ring and `I` an ideal of `R` such that `R ⧸ I` is local. If
every element of `l` lies in the maximal ideal of `R`, then every element of the image of `l` in
`R ⧸ I` lies in the maximal ideal of `R ⧸ I`. -/
private lemma forall_mem_maximalIdeal_map_mk (I : Ideal R) [IsLocalRing (R ⧸ I)] {l : List R}
    (hl : ∀ y ∈ l, y ∈ maximalIdeal R) :
    ∀ y ∈ l.map (Ideal.Quotient.mk I), y ∈ maximalIdeal (R ⧸ I) := by
  intro y' hy'
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
  rw [← IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective]
  exact Ideal.mem_map_of_mem (Ideal.Quotient.mk I) (hl y hy)

private lemma isLocalRing_quotient_span_singleton {x : R} (hx : x ∈ maximalIdeal R) :
    IsLocalRing (R ⧸ Ideal.span {x}) := by
  have hne : Ideal.span {x} ≠ ⊤ := by
    intro h
    rw [Ideal.span_singleton_eq_top] at h
    exact hx h
  have : Nontrivial (R ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.mpr hne
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

private lemma ringKrullDim_quotient_span_singleton_of_eq_succ [IsNoetherianRing R] {x : R}
    (hxreg : IsSMulRegular R x) (hx : x ∈ maximalIdeal R) {d : ℕ}
    (hd : ringKrullDim R = ((d + 1 : ℕ) : WithBot ℕ∞)) :
    ringKrullDim (R ⧸ Ideal.span {x}) = ((d : ℕ) : WithBot ℕ∞) := by
  have h := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hxreg hx
  rw [hd] at h
  have : IsLocalRing (R ⧸ Ideal.span {x}) := isLocalRing_quotient_span_singleton hx
  have hbot : ringKrullDim (R ⧸ Ideal.span {x}) ≠ ⊥ := ringKrullDim_ne_bot
  have htop : ringKrullDim (R ⧸ Ideal.span {x}) ≠ ⊤ := ringKrullDim_ne_top
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ringKrullDim (R ⧸ Ideal.span {x}) = ((m : ℕ) : WithBot ℕ∞) := by
    cases hk : ringKrullDim (R ⧸ Ideal.span {x}) with
    | bot => exact absurd hk hbot
    | coe e =>
      cases e with
      | top => exact absurd hk htop
      | coe m => exact ⟨m, by norm_cast⟩
  rw [hm] at h ⊢
  rw [← Nat.cast_add_one (R := WithBot ℕ∞) m] at h
  have hmd : m + 1 = d + 1 := by exact_mod_cast h
  have hfin : m = d := by omega
  rw [hfin]

end Quotient

section Unmixed

private lemma ringKrullDim_quotient_succ_le_of_lt {R : Type*} [CommRing R] {p q : Ideal R}
    [p.IsPrime] (hpq : p < q) :
    ringKrullDim (R ⧸ q) + 1 ≤ ringKrullDim (R ⧸ p) := by
  obtain ⟨x, hxq, hxp⟩ := IsConcreteLE.exists_of_lt hpq
  refine ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hpq.le)
    (Ideal.Quotient.factor_surjective hpq.le) (r := Ideal.Quotient.mk p x) ?_ ?_
  · exact mem_nonZeroDivisors_of_ne_zero
      fun h => hxp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  · rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact hxq

/-- The elements of `M` killed by every element of `p`. -/
private def pTorsion {R : Type*} [CommRing R] (p : Ideal R) (M : Type*) [AddCommGroup M]
    [Module R M] : Submodule R M where
  carrier := {m : M | ∀ a ∈ p, a • m = 0}
  zero_mem' := fun a _ => smul_zero a
  add_mem' := by
    intro m₁ m₂ h₁ h₂
    change ∀ a ∈ p, a • (m₁ + m₂) = 0
    intro a ha
    rw [smul_add, h₁ a ha, h₂ a ha, add_zero]
  smul_mem' := by
    intro c m hm
    change ∀ a ∈ p, a • (c • m) = 0
    intro a ha
    rw [smul_comm, hm a ha, smul_zero]

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

omit [IsLocalRing R] in
/-- If `M` is a module over a Noetherian commutative ring `R`, then an associated prime `p` of
`M` annihilates some nonzero element of `M`. -/
private lemma exists_ne_zero_forall_smul_eq_zero_of_isAssociatedPrime {M : Type*}
    [AddCommGroup M] [Module R M] {p : Ideal R} (hp : IsAssociatedPrime p M) :
    ∃ y : M, y ≠ 0 ∧ ∀ a ∈ p, a • y = 0 := by
  obtain ⟨hprime, y, hy⟩ := isAssociatedPrime_iff.mp hp
  refine ⟨y, ?_, fun a ha => ?_⟩
  · rintro rfl
    apply hprime.ne_top
    rw [hy, Submodule.colon_singleton_zero]
  · have hay : a ∈ (⊥ : Submodule R M).colon {y} := hy ▸ ha
    rwa [Submodule.mem_colon_singleton, Submodule.mem_bot] at hay

private lemma exists_forall_smul_eq_zero_notMem_smul_top {M : Type*} [AddCommGroup M]
    [Module R M] [Module.Finite R M] {p : Ideal R} (hp : IsAssociatedPrime p M)
    {x : R} (hx : x ∈ maximalIdeal R) (hxreg : IsSMulRegular M x) :
    ∃ k : M, (∀ a ∈ p, a • k = 0) ∧ k ∉ x • (⊤ : Submodule R M) := by
  obtain ⟨z, hz0, hzann⟩ := exists_ne_zero_forall_smul_eq_zero_of_isAssociatedPrime hp
  by_contra hcon
  have hcon' : ∀ k : M, (∀ a ∈ p, a • k = 0) → k ∈ x • (⊤ : Submodule R M) := by
    intro k hk
    by_contra hknot
    exact hcon ⟨k, hk, hknot⟩
  have hKle : pTorsion p M ≤ x • (⊤ : Submodule R M) := fun k hk => hcon' k hk
  have hKxK : pTorsion p M ≤ Ideal.span {x} • pTorsion p M := by
    rw [Submodule.ideal_span_singleton_smul]
    intro k hk
    have hk' : ∀ a ∈ p, a • k = 0 := hk
    obtain ⟨m, -, hm⟩ := (Submodule.mem_smul_pointwise_iff_exists k x ⊤).mp (hKle hk)
    have hmK : ∀ a ∈ p, a • m = 0 := by
      intro a ha
      apply hxreg
      change x • a • m = x • (0 : M)
      rw [smul_zero, smul_comm x a m, hm]
      exact hk' a ha
    have hmK' : m ∈ pTorsion p M := hmK
    exact (Submodule.mem_smul_pointwise_iff_exists k x (pTorsion p M)).mpr ⟨m, hmK', hm⟩
  have hKbot : pTorsion p M = ⊥ := by
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {x}) (pTorsion p M)
      (IsNoetherian.noetherian (pTorsion p M)) hKxK ?_
    refine le_trans ?_ (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hx
  have hzK : z ∈ pTorsion p M := hzann
  rw [hKbot, Submodule.mem_bot] at hzK
  exact hz0 hzK

private lemma exists_isAssociatedPrime_quotSMulTop_le {M : Type*} [AddCommGroup M]
    [Module R M] [Module.Finite R M] {p : Ideal R} (hp : IsAssociatedPrime p M)
    {x : R} (hx : x ∈ maximalIdeal R) (hxreg : IsSMulRegular M x) :
    ∃ q : Ideal R, IsAssociatedPrime q (QuotSMulTop x M) ∧ p ≤ q ∧ x ∈ q := by
  obtain ⟨k, hkp, hkx⟩ := exists_forall_smul_eq_zero_notMem_smul_top hp hx hxreg
  have hk0 : (Submodule.Quotient.mk k : QuotSMulTop x M) ≠ 0 := by
    rw [ne_eq, Submodule.Quotient.mk_eq_zero]
    exact hkx
  obtain ⟨q, hq, hle⟩ :=
    exists_le_isAssociatedPrime_of_isNoetherianRing R (Submodule.Quotient.mk k) hk0
  refine ⟨q, hq, ?_, ?_⟩
  · intro a ha
    refine hle ?_
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
      hkp a ha, Submodule.Quotient.mk_eq_zero]
    exact Submodule.zero_mem _
  · refine hle ?_
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul k x ⊤ Submodule.mem_top

private lemma natCast_le_ringKrullDim_quotient_of_le_depth (n : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] (p : Ideal R),
      IsAssociatedPrime p M → (n : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of R M) →
      ((n : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
  induction n with
  | zero =>
    intro M _ _ _ p hp _
    have hprime : p.IsPrime := hp.isPrime
    have hnt : Nontrivial (R ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hprime.ne_top
    simpa using ringKrullDim_nonneg_of_nontrivial (R := R ⧸ p)
  | succ n IH =>
    intro M _ _ _ p hp hn
    have hprime : p.IsPrime := hp.isPrime
    have hM : Nontrivial M := not_subsingleton_iff_nontrivial.mp fun _ =>
      not_isAssociatedPrime_of_subsingleton hp
    push_cast at hn
    obtain ⟨x, hx, hxreg⟩ := IsLocalRing.one_le_depth_iff.mp (le_add_self.trans hn)
    have hpSet : p ∈ associatedPrimes R M := hp
    have hxp : x ∉ p := by
      intro hxpmem
      have hmem : x ∈ ⋃ q ∈ associatedPrimes R M, (q : Set R) :=
        Set.mem_biUnion hpSet hxpmem
      rw [biUnion_associatedPrimes_eq_compl_regular R M] at hmem
      exact hmem hxreg
    obtain ⟨q, hq, hpq, hxq⟩ := exists_isAssociatedPrime_quotSMulTop_le hp hx hxreg
    have hdrop : (n : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of R (QuotSMulTop x M)) := by
      rw [← IsLocalRing.depth_quotSMulTop_add_one hx hxreg] at hn
      exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp hn
    have hIH : ((n : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ q) :=
      IH (QuotSMulTop x M) q hq hdrop
    have hlt : p < q := lt_of_le_of_ne hpq (by rintro rfl; exact hxp hxq)
    have hdim : ringKrullDim (R ⧸ q) + 1 ≤ ringKrullDim (R ⧸ p) :=
      ringKrullDim_quotient_succ_le_of_lt hlt
    push_cast
    calc ((n : ℕ) : WithBot ℕ∞) + 1
        ≤ ringKrullDim (R ⧸ q) + 1 := add_le_add hIH le_rfl
      _ ≤ ringKrullDim (R ⧸ p) := hdim

/-- Every associated prime `p` of a finite module `M` over a Noetherian local ring `R` satisfies
`depth M ≤ dim (R ⧸ p)`. -/
private lemma depth_le_ringKrullDim_quotient_of_mem_associatedPrimes
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    {p : Ideal R} (hp : p ∈ associatedPrimes R M) :
    (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
  have hnt : Nontrivial (R ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp.isPrime.ne_top
  obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp
    (ringKrullDim_eq_bot_iff_subsingleton.not.mpr (not_subsingleton (R ⧸ p)))
  rw [← he, WithBot.coe_le_coe, ← ENat.forall_natCast_le_iff_le]
  intro n hn
  have h := natCast_le_ringKrullDim_quotient_of_le_depth n M p hp hn
  rw [← he] at h
  exact_mod_cast h

end Unmixed

section SystemOfParameters

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

private lemma notMem_of_ringKrullDim_quotient_cons_le_zero {x : R} {rest : List R}
    (hmem : ∀ y ∈ x :: rest, y ∈ maximalIdeal R)
    (hsop : ringKrullDim (R ⧸ Ideal.ofList (x :: rest)) ≤ 0)
    {p : Ideal R} (hp : p.IsPrime)
    (hpdim : ringKrullDim (R ⧸ p) = ringKrullDim R)
    (hlen : ((rest.length : ℕ) : WithBot ℕ∞) < ringKrullDim R) :
    x ∉ p := by
  classical
  intro hxp
  have : IsLocalRing (R ⧸ p) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  set s : Set (R ⧸ p) := {y | y ∈ rest.map (Ideal.Quotient.mk p)} with hs_def
  have hjac : s ⊆ Ring.jacobson (R ⧸ p) := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact forall_mem_maximalIdeal_map_mk p fun y hy => hmem y (List.mem_cons_of_mem x hy)
  have hcount := ringKrullDim_le_ringKrullDim_quotient_add_encard s hjac
  have hspan : Ideal.span s = Ideal.map (Ideal.Quotient.mk p) (Ideal.ofList rest) := by
    rw [Ideal.map_ofList]
  have hsup : Ideal.ofList (x :: rest) ≤ p ⊔ Ideal.ofList rest := by
    rw [Ideal.ofList_cons]
    exact sup_le_sup_right (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxp)) _
  have hdq : ringKrullDim ((R ⧸ p) ⧸ Ideal.span s) ≤ 0 := by
    rw [hspan, ringKrullDim_eq_of_ringEquiv
      (DoubleQuot.quotQuotEquivQuotSup p (Ideal.ofList rest))]
    calc ringKrullDim (R ⧸ (p ⊔ Ideal.ofList rest))
        ≤ ringKrullDim (R ⧸ Ideal.ofList (x :: rest)) :=
          ringKrullDim_le_of_surjective (Ideal.Quotient.factor hsup)
            (Ideal.Quotient.factor_surjective hsup)
      _ ≤ 0 := hsop
  have hcard : s.encard ≤ (rest.length : ℕ∞) := by
    rw [hs_def]
    calc ({y | y ∈ rest.map (Ideal.Quotient.mk p)} : Set (R ⧸ p)).encard
        = (((rest.map (Ideal.Quotient.mk p)).toFinset : Set (R ⧸ p))).encard := by
          rw [List.coe_toFinset]
      _ = ((rest.map (Ideal.Quotient.mk p)).toFinset.card : ℕ∞) :=
          Set.encard_coe_eq_coe_finsetCard _
      _ ≤ ((rest.map (Ideal.Quotient.mk p)).length : ℕ∞) := by
          exact_mod_cast List.toFinset_card_le (rest.map (Ideal.Quotient.mk p))
      _ = (rest.length : ℕ∞) := by rw [List.length_map]
  rw [hpdim] at hcount
  have hfinal : ringKrullDim R ≤ ((rest.length : ℕ) : WithBot ℕ∞) := by
    refine hcount.trans ?_
    calc ringKrullDim ((R ⧸ p) ⧸ Ideal.span s) + (s.encard : WithBot ℕ∞)
        ≤ 0 + (((rest.length : ℕ) : ℕ∞) : WithBot ℕ∞) := by
          refine add_le_add hdq ?_
          exact_mod_cast hcard
      _ = ((rest.length : ℕ) : WithBot ℕ∞) := by
          rw [zero_add]
          norm_cast
  exact absurd hfinal (not_le.mpr hlen)

private lemma isRegular_of_sop_aux (d : ℕ) :
    ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
      (IsLocalRing.depth (ModuleCat.of R R) : WithBot ℕ∞) = ringKrullDim R →
      ringKrullDim R = (d : WithBot ℕ∞) →
      ∀ xs : List R, xs.length = d →
        (∀ y ∈ xs, y ∈ maximalIdeal R) →
        ringKrullDim (R ⧸ Ideal.ofList xs) = 0 →
        Sequence.IsRegular R xs := by
  induction d with
  | zero =>
    intro R _ _ _ hCM hdim xs hlen hmem hsop
    cases xs with
    | nil => exact Sequence.IsRegular.nil R R
    | cons x rest => exact absurd hlen (by simp)
  | succ n IH =>
    intro R _ _ _ hCM hdim xs hlen hmem hsop
    cases xs with
    | nil => exact absurd hlen (by simp)
    | cons x rest =>
    have hrestlen : rest.length = n := by simpa using hlen
    have hxm : x ∈ maximalIdeal R := hmem x (by simp)
    have hdepth : IsLocalRing.depth (ModuleCat.of R R) = ((n + 1 : ℕ) : ℕ∞) := by
      have h := hCM.trans hdim
      exact_mod_cast h
    have hxreg : IsSMulRegular R x := by
      by_contra hcon
      have hx_in : x ∈ {r : R | IsSMulRegular R r}ᶜ := hcon
      rw [← biUnion_associatedPrimes_eq_compl_regular R R] at hx_in
      simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at hx_in
      obtain ⟨p, hpass, hxp⟩ := hx_in
      have hpprime : p.IsPrime := hpass.isPrime
      have hpdim : ringKrullDim (R ⧸ p) = ringKrullDim R := by
        refine le_antisymm (ringKrullDim_quotient_le p) ?_
        rw [← hCM]
        exact depth_le_ringKrullDim_quotient_of_mem_associatedPrimes R hpass
      refine (notMem_of_ringKrullDim_quotient_cons_le_zero hmem (le_of_eq hsop) hpprime hpdim
        ?_) hxp
      rw [hdim, hrestlen]
      exact_mod_cast Nat.lt_succ_self n
    have : IsLocalRing (R ⧸ Ideal.span {x}) := isLocalRing_quotient_span_singleton hxm
    have hdim' : ringKrullDim (R ⧸ Ideal.span {x}) = ((n : ℕ) : WithBot ℕ∞) :=
      ringKrullDim_quotient_span_singleton_of_eq_succ hxreg hxm (by rw [hdim])
    have hsub : (Ideal.span {x} : Submodule R R) = x • (⊤ : Submodule R R) := by
      rw [← Submodule.ideal_span_singleton_smul]
      simp
    have hdepth' : IsLocalRing.depth (ModuleCat.of (R ⧸ Ideal.span {x}) (R ⧸ Ideal.span {x})) =
        ((n : ℕ) : ℕ∞) := by
      have : IsLocalHom (algebraMap R (R ⧸ Ideal.span {x})) :=
        IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
      have h := IsLocalRing.depth_quotSMulTop_add_one hxm hxreg
      rw [← IsLocalRing.depth_eq_of_linearEquiv (Submodule.quotEquivOfEq _ _ hsub),
        IsLocalRing.depth_eq_depth_of_finite_of_isLocalHom (S := R ⧸ Ideal.span {x}),
        hdepth, Nat.cast_succ] at h
      exact WithTop.add_right_cancel ENat.one_ne_top h
    have hCM' : (IsLocalRing.depth
        (ModuleCat.of (R ⧸ Ideal.span {x}) (R ⧸ Ideal.span {x})) : WithBot ℕ∞) =
          ringKrullDim (R ⧸ Ideal.span {x}) := by
      rw [hdepth', hdim']
      rfl
    have hlen' : (rest.map (Ideal.Quotient.mk (Ideal.span {x}))).length = n := by
      rw [List.length_map]; exact hrestlen
    have hmem' : ∀ y ∈ rest.map (Ideal.Quotient.mk (Ideal.span {x})),
        y ∈ maximalIdeal (R ⧸ Ideal.span {x}) :=
      forall_mem_maximalIdeal_map_mk (Ideal.span {x}) fun y hy =>
        hmem y (List.mem_cons_of_mem x hy)
    have hsop' : ringKrullDim ((R ⧸ Ideal.span {x}) ⧸
        Ideal.ofList (rest.map (Ideal.Quotient.mk (Ideal.span {x})))) = 0 := by
      have hofl : Ideal.ofList (rest.map (Ideal.Quotient.mk (Ideal.span {x}))) =
          Ideal.map (Ideal.Quotient.mk (Ideal.span {x})) (Ideal.ofList rest) :=
        (Ideal.map_ofList _ _).symm
      rw [hofl, ringKrullDim_eq_of_ringEquiv
        (DoubleQuot.quotQuotEquivQuotSup (Ideal.span {x}) (Ideal.ofList rest))]
      rw [show Ideal.span {x} ⊔ Ideal.ofList rest = Ideal.ofList (x :: rest) from
        (Ideal.ofList_cons x rest).symm]
      exact hsop
    have hIH := IH (R ⧸ Ideal.span {x}) hCM' hdim'
      (rest.map (Ideal.Quotient.mk (Ideal.span {x}))) hlen' hmem' hsop'
    refine Sequence.IsRegular.cons' hxreg ?_
    have e' : (R ⧸ Ideal.span {x}) ≃ₗ[R ⧸ Ideal.span {x}] QuotSMulTop x R :=
      LinearEquiv.extendScalarsOfSurjective
        (by rw [Ideal.Quotient.algebraMap_eq]; exact Ideal.Quotient.mk_surjective)
        (Submodule.quotEquivOfEq _ _ hsub)
    exact (LinearEquiv.isRegular_congr e' _).mp hIH

end SystemOfParameters

end IsLocalRing.SystemOfParameters

/-- In a Cohen–Macaulay Noetherian local ring `R` of dimension `d`, every system of parameters
`x₁, …, x_d` (elements of the maximal ideal with `dim R ⧸ (x₁, …, x_d) = 0`) is an
`R`-regular sequence. -/
theorem IsLocalRing.isRegular_of_systemOfParameters
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (hCM : (IsLocalRing.depth (ModuleCat.of R R) : WithBot ℕ∞) = ringKrullDim R)
    {d : ℕ} (hdim : ringKrullDim R = d)
    (xs : List R) (hlen : xs.length = d) (hmem : ∀ y ∈ xs, y ∈ maximalIdeal R)
    (hsop : ringKrullDim (R ⧸ Ideal.ofList xs) = 0) :
    RingTheory.Sequence.IsRegular R xs := by
  exact SystemOfParameters.isRegular_of_sop_aux d R hCM hdim xs hlen hmem hsop
