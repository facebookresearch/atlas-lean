/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# On the coherence of one-relator groups and their group algebras

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4): taken from leanprover/lean-eval
at commit 38361be884302c7edce1908c4aef8296eb2cb27e, module
`LeanEval.GroupTheory.OnCoherenceOfOneRelatorGroups` — annals_on_coherence_of_one_relator_groups
(manifest `manifests/problems/annals_on_coherence_of_one_relator_groups.toml`, rev 1, submitter
Katerina Hristova, status active) — distributed under the Apache License, Version 2.0. lean-eval
ships no `NOTICE` file. Changes made: converted each `@[eval_problem]` theorem into a Batteries
`theorem_wanted` (data/instance holes into `def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules, and placed the declarations in
the `MathlibExt.GroupTheory.OnCoherenceOfOneRelatorGroupsWanted` namespace. Mathematical statements
are unchanged. Source: A. Jaikin-Zapirain and M. Linton, `On the coherence of one-relator groups and
their group algebras`, Annals of Math, 201 (3) 2025. Statement taken from
https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14),
AnnalsChallenge/AnnalsOfMathematics/2025-201-3-OnCoherenceOfOneRelatorGroups.lean
ATLAS subsequently moved the declarations to this module and supplied the proof.
-/
module

public import Mathlib
public import MathlibExt.GroupTheory.OneRelatorGroup
import MathlibExt.GroupTheory.OneRelatorLocallyIndicableKourovka4Problem10
public import MathlibExt.GroupTheory.OneRelatorCoherence.RegularDual
public import MathlibExt.GroupTheory.OneRelatorCoherence.ScalarDescent
public import MathlibExt.GroupTheory.OneRelatorCoherence.FiniteOrder
public import MathlibExt.GroupTheory.OneRelatorCoherence.KernelReduction

@[expose] public section

namespace MathlibExt.GroupTheory.OneRelatorCoherence.Internal

open MonoidAlgebra

universe u

open MathlibExt.GroupTheory.OneRelatorLocallyIndicableKourovka4Problem10Wanted
open MathlibExt.GroupTheory.Internal.Freiheitssatz

variable {n : ℕ} (u : FreeGroup (Fin n)) (m : ℕ)

private theorem cuts_from_subgroups {G : Type} [Group G] (s : Finset G)
    (N : Subgroup G) (hs : ∀ g ∈ s, g ∈ N)
    (h : ∀ H : Subgroup G, H ≤ N → H.FG → (∃ g ∈ s, ∃ k ∈ s, g ≠ k ∧ g * k⁻¹ ∈ H) →
      ∃ w : H →* Multiplicative ℤ, Function.Surjective w) : Cuts s := by
  classical
  intro t hts hcard
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  let f : G → G := fun g => g * b⁻¹
  let H := Subgroup.closure (f '' (t : Set G))
  have hf : ∀ g ∈ t, f g ∈ H := fun g hg => Subgroup.subset_closure ⟨_, hg, rfl⟩
  have hN : H ≤ N := by
    change Subgroup.closure (f '' (t : Set G)) ≤ _
    rw [Subgroup.closure_le]
    rintro _ ⟨g, hg, rfl⟩
    exact N.mul_mem (hs g (hts hg)) (N.inv_mem (hs _ (hts hb)))
  have hfg : H.FG := (Subgroup.fg_iff _).mpr ⟨_, rfl, t.finite_toSet.image _⟩
  obtain ⟨w, hw⟩ := h H hN hfg ⟨a, hts ha, b, hts hb, hab, hf a ha⟩
  obtain ⟨v, hv⟩ := hw (Multiplicative.ofAdd 1)
  let d : G → H := fun g => if hg : g ∈ t then ⟨f g, hf g hg⟩ else 1
  have hd (g : G) (hg : g ∈ t) : (d g).val = f g := by simp [d, hg]
  refine ⟨H, w, b, d, ⟨v, congrArg Multiplicative.toAdd hv⟩, hd, ?_⟩
  have hb1 : d b = 1 := Subtype.ext (by rw [hd _ hb]; exact mul_inv_cancel b)
  by_contra hne
  push Not at hne
  have hle : H ≤ w.ker.map H.subtype := by
    change Subgroup.closure (f '' (t : Set G)) ≤ _
    rw [Subgroup.closure_le]
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨d g, ?_, hd g hg⟩
    have he := hne g hg b hb
    rw [hb1, ht, ht, map_one] at he
    exact Multiplicative.toAdd.injective he
  obtain ⟨x, hx, he⟩ := hle v.property
  have h1 : w x = 1 := hx
  rw [show x = v from Subtype.ext he, hv] at h1
  have : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd h1
  omega

private theorem cuts_of_inj {G Q : Type} [Group G] [Group Q] (π : G →* Q)
    (hQ : IsLocallyIndicable Q) (s : Finset G) (hs : Set.InjOn π (s : Set G)) : Cuts s := by
  refine cuts_from_subgroups s ⊤ (fun _ _ => trivial) ?_
  rintro H - hfg ⟨g, hg, k, hk, hne, hx⟩
  have hn : H.map π ≠ ⊥ := by
    intro he
    have h1 : π (g * k⁻¹) ∈ H.map π := ⟨_, hx, rfl⟩
    rw [he, Subgroup.mem_bot, map_mul, map_inv, mul_inv_eq_one] at h1
    exact hne (hs hg hk h1)
  obtain ⟨w, hw⟩ := hQ (H.map π) inferInstance hn
  let f : H →* H.map π := π.subgroupMap H
  have hf : Function.Surjective f := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  exact ⟨w.comp f, hw.comp hf⟩

private theorem free_char {G : Type} [Group G] [IsFreeGroup G] (g : G) (hg : g ≠ 1) :
    ∃ w : G →* Multiplicative ℤ, Function.Surjective w := by
  classical
  have hn : Nonempty (IsFreeGroup.Generators G) := by
    by_contra he
    have heq : MonoidHom.id G = (1 : G →* G) :=
      IsFreeGroup.ext_hom fun x => False.elim (he ⟨x⟩)
    exact hg (DFunLike.congr_fun heq g)
  obtain ⟨x⟩ := hn
  let w : G →* Multiplicative ℤ := IsFreeGroup.lift fun _ => Multiplicative.ofAdd 1
  refine ⟨w, fun a => ⟨IsFreeGroup.of x ^ Multiplicative.toAdd a, ?_⟩⟩
  rw [map_zpow, show w (IsFreeGroup.of x) = Multiplicative.ofAdd 1 from IsFreeGroup.lift_of _ _,
    ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]

private theorem virtualCuts_power
    (hm : 0 < m) (hr : ∀ v : FreeGroup (Fin n), ∀ k : ℕ, v ^ k = u → k ≤ 1) :
    VirtualCuts (OneRel (u ^ m)) := by
  classical
  have hQ : IsLocallyIndicable (OneRel u) :=
    torsionFreeOneRelatorLocallyIndicable_holds n u (fun g hg hf => hg (KMS.tf_of_root u hr g hf))
  have hne : u ≠ 1 := fun h => (by have := hr 1 2 (by rw [h, one_pow]); omega)
  obtain ⟨G, _, _, ψ, hψ⟩ := finite_order_word u hne m hm
  obtain ⟨p, hp⟩ := base_quot (r := u ^ m) ψ (by
    rw [map_pow]; exact orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hψ))
  obtain ⟨π, hπ⟩ := power_to_root u m
  have hfree : IsFreeGroup (π.prod p).ker := by
    apply kernel_power u m hr _ (π.prod p)
    · rw [MonoidHom.prod_apply, hπ, hp, show proj u u = 1 from
        PresentedGroup.one_of_mem (Set.mem_singleton _), order_pair, hψ]
    · intro w hw
      rw [← hπ]
      exact congrArg Prod.fst hw
  refine ⟨p.ker, inferInstance, fun s hs => cuts_from_subgroups s p.ker hs ?_⟩
  rintro H hsub hfg ⟨g, _, k, _, hgk, hx⟩
  by_cases h : H.map π = ⊥
  · have he : H ≤ (π.prod p).ker := by
      intro y hy
      have h1 : π y ∈ H.map π := ⟨y, hy, rfl⟩
      rw [h, Subgroup.mem_bot] at h1
      exact MonoidHom.mem_ker.mpr (Prod.ext h1 (MonoidHom.mem_ker.mp (hsub hy)))
    have : IsFreeGroup H := free_of_inj (Subgroup.inclusion he) (Subgroup.inclusion_injective he)
    exact free_char ⟨g * k⁻¹, hx⟩ (fun e => hgk (mul_inv_eq_one.mp (congrArg Subtype.val e)))
  · obtain ⟨w, hw⟩ := hQ (H.map π) inferInstance h
    exact ⟨w.comp (π.subgroupMap H), hw.comp (π.subgroupMap_surjective H)⟩

private theorem fox_cuts
    (hr : ∀ v : FreeGroup (Fin n), ∀ k : ℕ, v ^ k = u → k ≤ 1)
    (hcr : FreeGroup.IsCyclicallyReduced u.toWord) :
    ∃ i : Fin n,
      let a := FoxCalculus.deriv ℂ (PresentedGroup.mk ({u ^ m} : Set (FreeGroup (Fin n)))) i u
      a.coeff.support.Nonempty ∧ Cuts a.coeff.support := by
  have hQ : IsLocallyIndicable (OneRel u) :=
    torsionFreeOneRelatorLocallyIndicable_holds n u (fun g hg hf => hg (KMS.tf_of_root u hr g hf))
  let φ := PresentedGroup.mk ({u ^ m} : Set (FreeGroup (Fin n)))
  let ψ := PresentedGroup.mk ({u} : Set (FreeGroup (Fin n)))
  let π : OneRel (u ^ m) →* OneRel u := QuotientGroup.lift _ ψ (by
    apply Subgroup.normalClosure_le_normal
    refine Set.singleton_subset_iff.mpr ?_
    change ψ (u ^ m) = 1
    rw [map_pow, show ψ u = 1 from PresentedGroup.one_of_mem
      (Set.mem_singleton _), one_pow])
  have hs : Simple u.toWord (π.comp φ) := by
    have hπ : π.comp φ = ψ := by ext; rfl
    rw [hπ]
    exact simple_relator u hcr
  have hs' : Simple u.toWord φ := by
    intro a b c he hb hl hh
    exact hs a b c he hb hl (by rw [MonoidHom.comp_apply, hh, map_one])
  have hne : u ≠ 1 := fun h => (by have := hr 1 2 (by rw [h, one_pow]); omega)
  obtain ⟨i, hi⟩ := simple_fox_exists ℂ φ u hcr hne hs'
  refine ⟨i, Finsupp.support_nonempty_iff.mpr (fun h => hi (MonoidAlgebra.coeff_injective
    (h.trans coeff_zero.symm))), cuts_of_inj π hQ _ ?_⟩
  simpa only [FreeGroup.mk_toWord] using fox_support_inj (K := ℂ) φ π _ hs hcr i

private theorem kerFG_power
    (hm : 0 < m) (hr : ∀ v : FreeGroup (Fin n), ∀ k : ℕ, v ^ k = u → k ≤ 1)
    (hcr : FreeGroup.IsCyclicallyReduced u.toWord) : KerFG (OneRelAlg ℂ (u ^ m)) := by
  obtain ⟨i, hne, hc⟩ := fox_cuts u m hr hcr
  obtain ⟨hd, V, _, _, hv, he⟩ := regular_extension u m hm i (noKernel_of_cuts _ hne hc)
  have haug : AugResolution ℂ (OneRel (u ^ m)) :=
    ⟨Fin n → MonoidAlgebra ℂ (OneRel (u ^ m)), relQ₂ ℂ u m, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, relQ₂_projective ℂ u m hm, relD ℂ u m, relP ℂ (u ^ m), hd,
      relP_surjective ℂ (u ^ m), relD_range ℂ u m hm⟩
  intro k f
  have := projective_ker_of_augResolution haug k f
  exact fg_of_rankBound (rankBound_of_virtualCuts (virtualCuts_power u m hm hr)) hv _
    (countable_ker ℂ _ k f) (extension_of_diagonal (relD ℂ u m) (relP ℂ (u ^ m)) hd
      (relP_surjective ℂ (u ^ m)) (LinearMap.exact_iff.mpr (relD_range ℂ u m hm).symm) he k f)

private theorem kerFG_conjugate (v c : FreeGroup (Fin n)) (h : u = c * v * c⁻¹)
    (hv : KerFG (OneRelAlg ℂ v)) : KerFG (OneRelAlg ℂ u) := by
  subst u
  exact kerFG_of_ringEquiv (MonoidAlgebra.domCongr ℂ ℂ
    (conjEquiv v c)).toRingEquiv hv

private theorem kerFG_complex
    (r : FreeGroup (Fin n)) : KerFG (OneRelAlg ℂ r) := by
  have h : ∀ {k : ℕ} (w : FreeGroup (Fin k)), w ≠ 1 → KerFG (OneRelAlg ℂ w) := by
    intro k w hw
    obtain ⟨u, m, hm, rfl, hr⟩ := exists_root w hw
    obtain ⟨v, c, hv, huc, -⟩ := exists_cyclicallyReduced_conj u
    apply kerFG_conjugate _ (v ^ m) c (by rw [huc, conj_pow])
    refine kerFG_power v m hm (fun a j haj => hr (c * a * c⁻¹) j ?_) hv
    rw [conj_pow, haj, ← huc]
  by_cases hr : r = 1
  · subst r
    exact kerFG_of_ringEquiv (MonoidAlgebra.domCongr ℂ ℂ (freeOneRelEquiv n).symm).toRingEquiv
      (h _ (FreeGroup.of_ne_one _))
  exact h r hr

private theorem kerFG_oneRelator
    (K : Type u) [Field K] [CharZero K] (r : FreeGroup (Fin n)) : KerFG (OneRelAlg K r) :=
  kerFG_charZero K (kerFG_complex r)

end MathlibExt.GroupTheory.OneRelatorCoherence.Internal

namespace MathlibExt.GroupTheory.OnCoherenceOfOneRelatorGroupsWanted
/-!
# Main Statement from On the coherence of one-relator groups and their group algebras

We prove the main result of A. Jaikin-Zapirain and M. Linton,
`On the coherence of one-relator groups and their group algebras`, Annals of Math, 201 (3) 2025.

The first proof is due to A. Jaikin-Zapirain and M. Linton (2023), *On the coherence of
one-relator groups and their group algebras*, as read. This formalisation makes no claim of
independence or priority.
The induction behind the regular-representation test (`noKernel_of_cuts`) follows Lemma 5.1 of
that paper.
-/

set_option autoImplicit false

/-- A group is coherent if all of its finitely generated subgroups are finitely presented. -/
def Group.Coherent (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → Group.IsFinitelyPresented H

/-- **Coherent ring.** A semiring $R$ is (left) coherent if every finitely generated left ideal
of $R$ is finitely presented as an $R$-module. -/
def Ring.Coherent (R : Type*) [Semiring R] : Prop :=
  ∀ I : Ideal R, I.FG → Module.FinitePresentation R I

private theorem OneRelatorCoherence.Internal.isFinitelyPresented_of_coherent_mulEquiv
    {G H : Type*} [Group G]
    [Group H] (e : G ≃* H) (h : Group.Coherent G) : Group.Coherent H := by
  intro L hL
  have hfg : (L.map (e.symm : H →* G)).FG := (isMulFG_congr (e.symm.subgroupMap L)).mp hL
  have := h _ hfg
  exact Group.IsFinitelyPresented.equiv ((e.symm.subgroupMap L).symm)

namespace OnCoherenceOfOneRelatorGroups

open MathlibExt.GroupTheory.OneRelatorCoherence.Internal

/--
**Jaikin-Zapirain–Linton theorem: one-relator groups are coherent.** Let $G$ be a one-relator
group and $K$ a field of characteristic zero. Then $G$ is a coherent group and the group
algebra $K[G]$ is a (left) coherent ring.

Source: A. Jaikin-Zapirain and M. Linton, `On the coherence of one-relator groups and their group algebras`, Annals of Math, 201 (3) 2025. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2025-201-3-OnCoherenceOfOneRelatorGroups.lean Via leanprover/lean-eval@38361be, problem `annals_on_coherence_of_one_relator_groups`.
-/
public theorem theorem_1_1 (G K : Type*) [Group G] [Field K] [CharZero K]
    (hG : Group.OneRelator G) :
    Group.Coherent G ∧ Ring.Coherent (MonoidAlgebra K G) := by
  obtain ⟨n, rel, ⟨e⟩⟩ := hG
  refine ⟨?_, ?_⟩
  · intro L hL
    have hcoh : Group.Coherent (PresentedGroup ({rel} : Set (FreeGroup (Fin n)))) :=
      GroupCoherence.coh_oneRel ℚ
        (fun _ rel' => kerFG_oneRelator ℚ rel') rel
    exact OneRelatorCoherence.Internal.isFinitelyPresented_of_coherent_mulEquiv e hcoh L hL
  · intro I hI
    exact finitePresentation_of_kerFG
      (kerFG_of_ringEquiv
        (MonoidAlgebra.domCongr K K e).toRingEquiv
        (kerFG_oneRelator K rel)) I hI

end OnCoherenceOfOneRelatorGroups

end MathlibExt.GroupTheory.OnCoherenceOfOneRelatorGroupsWanted
