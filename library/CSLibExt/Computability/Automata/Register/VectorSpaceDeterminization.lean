/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Nominal.ModularClosureSplits
public import CSLibExt.Computability.Automata.Register.HierarchicalDiagonalCollapse

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel

/-!
# Vector-Space `ModClosureSystem` and Orbit-Finite Myhill–Nerode Collapse over `(𝔽₂^(ℕ), +, 0)`

Infinite-dimensional vector spaces over finite fields are the canonical non-hierarchical
oligomorphic `ω`-stable atom domains in the Cherlin–Harrington–Lachlan classification. In
`HierarchicalDiagonalCollapse`, `not_hasBoundedSubsupports_vecF2Structure` showed that
`(ℕ →₀ ZMod 2, +, 0)` lacks bounded copy-only real subsupports, while its algebraic closure
`cl(S) = addSpan(S)` is non-distributive (`addSpan(A ∪ B) ⊃ addSpan(A) ∪ addSpan(B)`), placing it
outside unary `DclSystem`.

This module instantiates `ModClosureSystem` (`CSLibExt.Foundations.Nominal.ModularClosureSplits`)
on `(ℕ →₀ ZMod 2, +, 0)` (`vecF2Structure`) and proves multi-register semantic deterministic
collapse for register automata over `(ℕ →₀ ZMod 2, +, 0)`:

* `addSpan`: computable `𝔽₂`-linear span of a finite set of vectors (`|addSpan S| ≤ 2 ^ |S|`).
* `exists_relAut_extending`: back-and-forth homogeneity of `vecF2Structure` — every injective
  additive map defined on a finite subspace extends to a global automorphism in
  `RelAut vecF2Structure`, proved constructively via separating coordinate functionals and pairs of
  involutive transvections.
* `modClosureSystem_vecF2`: `ModClosureSystem (RelAut vecF2Structure) (ℕ →₀ ZMod 2)` with
  `cl = addSpan`, `clBound n = 2 ^ n`, and `univBound N = 2 ^ N`.
* `hasAtMostOrbits_config_vecF2`: configurations `Config Q (ℕ →₀ ZMod 2) r` have at most
  `Nat.card Q * 2 ^ r * 2 ^ (2 ^ r)` orbits under `RelAut vecF2Structure`.
* `hasAtMostOrbits_nerodeClass_of_configLang_cover_vecF2`: the orbit bound for every language
  whose left quotients, and those of its complement, are finite unions of equivariant
  configuration languages; the register-automaton results below are instances.
* `hasAtMostOrbits_nerodeClass_of_complementary_nras_vecF2` and
  `orbitFinite_nerodeClass_of_complementary_nras_vecF2`: for **every** complementary pair of
  multi-register nondeterministic register automata `L, Lᶜ ∈ NRA(𝔽₂^(ℕ), +, 0)`, the Myhill–Nerode
  quotient `(S × 𝔽₂^(ℕ))* / ~_L` is orbit-finite under `Aut(𝔽₂^(ℕ), +, 0)` with an explicit
  elementary orbit bound.
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal Cslib.Language
open scoped Pointwise

/-- Abbreviation for the countably infinite-dimensional `𝔽₂`-vector space `ℕ →₀ ZMod 2`. -/
abbrev VecF2 : Type := ℕ →₀ ZMod 2

/-- The automorphism group $\mathrm{Aut}(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$, that is
`RelAut vecF2Structure`. -/
abbrev VecF2Aut : Type := RelAut vecF2Structure

namespace VecF2

/-! ### Characteristic-2 arithmetic and finite subspaces -/

theorem char2_zmod (c : ZMod 2) : c + c = 0 :=
  (by decide : ∀ x : ZMod 2, x + x = 0) c

theorem zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 :=
  (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) c

theorem zmod2_eq_one_of_ne_zero {c : ZMod 2} (h : c ≠ 0) : c = 1 :=
  (zmod2_eq_zero_or_one c).resolve_left h

@[simp]
theorem add_self_vec (v : VecF2) : v + v = 0 := by
  ext k
  change v k + v k = 0
  exact char2_zmod (v k)

theorem add_cancel_left (u v : VecF2) : u + (u + v) = v := by
  rw [← add_assoc, add_self_vec, zero_add]

theorem add_cancel_right (u v : VecF2) : (u + v) + v = u := by
  rw [add_assoc, add_self_vec, add_zero]

theorem aut_zero (g : VecF2Aut) : g • (0 : VecF2) = 0 :=
  (g.map_rel_iff .zero fun _ => 0).mpr rfl

theorem aut_add (g : VecF2Aut) (u v : VecF2) : g • (u + v) = g • u + g • v := by
  let tup : Fin 3 → VecF2 := ![u, v, u + v]
  have h : vecF2Structure.interp .add tup := rfl
  exact ((g.map_rel_iff .add tup).mpr h).symm

theorem aut_sum {ι : Type*} (g : VecF2Aut) (s : Finset ι) (f : ι → VecF2) :
    g • (∑ i ∈ s, f i) = ∑ i ∈ s, g • f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aut_zero g
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, aut_add, ih]

/-- Scalar multiplication by `ZMod 2` on `VecF2`. -/
def zsm (c : ZMod 2) (w : VecF2) : VecF2 :=
  if c = 0 then 0 else w

@[simp] theorem zsm_zero (w : VecF2) : zsm 0 w = 0 := rfl
@[simp] theorem zsm_one (w : VecF2) : zsm 1 w = w := rfl

theorem zsm_add_left (c₁ c₂ : ZMod 2) (w : VecF2) :
    zsm (c₁ + c₂) w = zsm c₁ w + zsm c₂ w := by
  rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c₂ with rfl | rfl
  · simp [zsm]
  · simp [zsm]
  · simp [zsm]
  · change zsm ((1 : ZMod 2) + 1) w = w + w
    rw [char2_zmod 1, add_self_vec]; rfl

theorem zsm_add_right (c : ZMod 2) (u v : VecF2) :
    zsm c (u + v) = zsm c u + zsm c v := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [zsm]

/-- The standard basis vector $e_i$ of `VecF2` (`Finsupp.single i 1`). -/
noncomputable def stdBasis (i : ℕ) : VecF2 := Finsupp.single i 1

theorem stdBasis_injective : Function.Injective stdBasis := fun i j h => by
  by_contra hne
  have h1 : stdBasis i i = 1 := Finsupp.single_eq_same
  have h0 : stdBasis j i = 0 := Finsupp.single_eq_of_ne hne
  rw [h, h0] at h1
  exact zero_ne_one h1

/-- A finite set $W$ of vectors of `VecF2` is an $\mathbb{F}_2$-linear subspace: $0 \in W$ and
$u + v \in W$ for all $u, v \in W$. -/
def IsSubspace2 (W : Finset VecF2) : Prop :=
  (0 : VecF2) ∈ W ∧ ∀ u ∈ W, ∀ v ∈ W, u + v ∈ W

theorem IsSubspace2.sum_mem {ι : Type*} {W : Finset VecF2} (hW : IsSubspace2 W)
    (s : Finset ι) (f : ι → VecF2) (hf : ∀ i ∈ s, f i ∈ W) :
    (∑ i ∈ s, f i) ∈ W := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hW.1
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact hW.2 _ (hf a (Finset.mem_insert_self a t)) _
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- The $\mathbb{F}_2$-linear span of a finite set $S$ of vectors of `VecF2`: all sums
$\sum_{v \in T} v$ over subsets $T \subseteq S$. -/
noncomputable def addSpan (S : Finset VecF2) : Finset VecF2 :=
  S.powerset.image fun T => ∑ v ∈ T, v

theorem zero_mem_addSpan (S : Finset VecF2) : (0 : VecF2) ∈ addSpan S :=
  Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset S), Finset.sum_empty⟩

theorem subset_addSpan (S : Finset VecF2) : S ⊆ addSpan S := fun v hv =>
  Finset.mem_image.mpr ⟨{v}, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hv), by simp⟩

theorem addSpan_mono {S T : Finset VecF2} (hST : S ⊆ T) : addSpan S ⊆ addSpan T := by
  intro x hx
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr
    ⟨A, Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hA).trans hST), rfl⟩

theorem card_addSpan_le (S : Finset VecF2) : (addSpan S).card ≤ 2 ^ S.card :=
  Finset.card_image_le.trans (by rw [Finset.card_powerset])

theorem isSubspace2_addSpan (S : Finset VecF2) : IsSubspace2 (addSpan S) := by
  refine ⟨zero_mem_addSpan S, ?_⟩
  intro x hx y hy
  obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨T₂, hT₂, rfl⟩ := Finset.mem_image.mp hy
  have hT₁S : T₁ ⊆ S := Finset.mem_powerset.mp hT₁
  have hT₂S : T₂ ⊆ S := Finset.mem_powerset.mp hT₂
  let D := (T₁ \ T₂) ∪ (T₂ \ T₁)
  have hDS : D ⊆ S := Finset.union_subset (Finset.sdiff_subset.trans hT₁S)
    (Finset.sdiff_subset.trans hT₂S)
  refine Finset.mem_image.mpr ⟨D, Finset.mem_powerset.mpr hDS, ?_⟩
  have hsplit₁ : (∑ v ∈ T₁, v) = (∑ v ∈ T₁ \ T₂, v) + (∑ v ∈ T₁ ∩ T₂, v) := by
    conv_lhs => rw [← Finset.sdiff_union_inter T₁ T₂]
    exact Finset.sum_union (Finset.disjoint_sdiff_inter T₁ T₂)
  have hsplit₂ : (∑ v ∈ T₂, v) = (∑ v ∈ T₂ \ T₁, v) + (∑ v ∈ T₁ ∩ T₂, v) := by
    conv_lhs => rw [← Finset.sdiff_union_inter T₂ T₁, Finset.inter_comm T₂ T₁]
    exact Finset.sum_union (Finset.inter_comm T₁ T₂ ▸ Finset.disjoint_sdiff_inter T₂ T₁)
  have hdisjD : Disjoint (T₁ \ T₂) (T₂ \ T₁) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rw [Finset.sum_union hdisjD, hsplit₁, hsplit₂]
  have hpair : ∀ w : VecF2, w + w = 0 := add_self_vec
  calc (∑ v ∈ T₁ \ T₂, v) + (∑ v ∈ T₂ \ T₁, v)
      = (∑ v ∈ T₁ \ T₂, v) + (∑ v ∈ T₂ \ T₁, v) +
          ((∑ v ∈ T₁ ∩ T₂, v) + (∑ v ∈ T₁ ∩ T₂, v)) := by rw [hpair, add_zero]
    _ = ((∑ v ∈ T₁ \ T₂, v) + (∑ v ∈ T₁ ∩ T₂, v)) +
          ((∑ v ∈ T₂ \ T₁, v) + (∑ v ∈ T₁ ∩ T₂, v)) := by abel

theorem addSpan_eq_self_iff {W : Finset VecF2} : addSpan W = W ↔ IsSubspace2 W := by
  refine ⟨fun h => h ▸ isSubspace2_addSpan W, fun hW => ?_⟩
  apply Finset.Subset.antisymm _ (subset_addSpan W)
  intro x hx
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hx
  exact hW.sum_mem T id fun v hv => Finset.mem_powerset.mp hT hv

theorem addSpan_idem (S : Finset VecF2) : addSpan (addSpan S) = addSpan S :=
  addSpan_eq_self_iff.mpr (isSubspace2_addSpan S)

theorem addSpan_smul (g : VecF2Aut) (S : Finset VecF2) :
    addSpan (S.image (g • ·)) = (addSpan S).image (g • ·) := by
  apply Finset.Subset.antisymm
  · intro y hy
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hy
    have hUS : U ⊆ S.image (g • ·) := Finset.mem_powerset.mp hU
    let T := S.filter fun v => g • v ∈ U
    have hU_eq : U = T.image (g • ·) := by
      ext u; simp only [T, Finset.mem_image, Finset.mem_filter]
      refine ⟨fun huU => ?_, fun ⟨v, ⟨_, hgu⟩, hEq⟩ => hEq ▸ hgu⟩
      obtain ⟨v, hvS, hEq⟩ := Finset.mem_image.mp (hUS huU)
      exact ⟨v, ⟨hvS, hEq.symm ▸ huU⟩, hEq⟩
    rw [hU_eq, Finset.sum_image fun _ _ _ _ h => MulAction.injective g h, ← aut_sum]
    exact Finset.mem_image.mpr ⟨∑ v ∈ T, v,
      Finset.mem_image.mpr ⟨T, Finset.mem_powerset.mpr (Finset.filter_subset _ S), rfl⟩, rfl⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hx
    rw [aut_sum]
    have hsum_img : (∑ v ∈ T.image (g • ·), v) = ∑ v ∈ T, g • v :=
      Finset.sum_image (f := id) fun _ _ _ _ h => MulAction.injective g h
    rw [← hsum_img]
    exact Finset.mem_image.mpr ⟨T.image (g • ·),
      Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp hT)), rfl⟩

theorem smul_eq_of_mem_addSpan {g : VecF2Aut} {S : Finset VecF2} {v : VecF2}
    (hfix : ∀ u ∈ S, g • u = u) (hv : v ∈ addSpan S) : g • v = v := by
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hv
  rw [aut_sum]
  exact Finset.sum_congr rfl fun u hu => hfix u (Finset.mem_powerset.mp hT hu)

theorem modular_drop_addSpan {C C' H : Finset VecF2}
    (hC : addSpan C = C) (hC' : addSpan C' = C') (hH : addSpan H = H) (hCC' : C ⊆ C')
    (hnot : ¬ (C' ∩ addSpan (C ∪ H) ⊆ C)) : ∃ h ∈ H, h ∈ C' ∧ h ∉ C := by
  have hCs := addSpan_eq_self_iff.mp hC
  have hC's := addSpan_eq_self_iff.mp hC'
  have hHs := addSpan_eq_self_iff.mp hH
  obtain ⟨z, hz_mem, hz_notC⟩ := Finset.not_subset.mp hnot
  obtain ⟨hzC', hz_span⟩ := Finset.mem_inter.mp hz_mem
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hz_span
  have hTCH : T ⊆ C ∪ H := Finset.mem_powerset.mp hT
  let Tc := T ∩ C
  let Th := T \ C
  have hT_eq : T = Th ∪ Tc := (Finset.sdiff_union_inter T C).symm
  have hdisj : Disjoint Th Tc := Finset.disjoint_sdiff_inter T C
  have hc_mem : (∑ v ∈ Tc, v) ∈ C :=
    hCs.sum_mem Tc id fun v hv => (Finset.mem_inter.mp hv).2
  have hh_mem : (∑ v ∈ Th, v) ∈ H := hHs.sum_mem Th id fun v hv => by
    obtain ⟨hvT, hv_notC⟩ := Finset.mem_sdiff.mp hv
    exact (Finset.mem_union.mp (hTCH hvT)).resolve_left hv_notC
  let c := ∑ v ∈ Tc, v
  let h := ∑ v ∈ Th, v
  have hz_eq : (∑ v ∈ T, v) = c + h := by rw [hT_eq, Finset.sum_union hdisj, add_comm]
  refine ⟨h, hh_mem, ?_, ?_⟩
  · have : c + (c + h) ∈ C' := hC's.2 c (hCC' hc_mem) (c + h) (hz_eq ▸ hzC')
    rwa [add_cancel_left] at this
  · intro hhC
    exact hz_notC (hz_eq ▸ hCs.2 c hc_mem h hhC)

/-! ### Separating functionals, transvections, and back-and-forth extension -/

/-- For an additive map $\varphi$ from `VecF2` to $\mathbb{F}_2$ and a vector $d$ with
$\varphi(d) = 0$, the involutive automorphism $v \mapsto v + \varphi(v)\,d$ of
$(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$. -/
noncomputable def transvectionAut (φ : VecF2 → ZMod 2) (hφ_add : ∀ u v, φ (u + v) = φ u + φ v)
    (d : VecF2) (hφd : φ d = 0) : VecF2Aut :=
  have hφ0 : φ 0 = 0 := by
    have h := hφ_add 0 0
    rw [add_zero] at h
    have h2 := congrArg (· + φ 0) h
    simpa [add_assoc, char2_zmod] using h2.symm
  have htfun_add : ∀ u v, (u + v) + zsm (φ (u + v)) d =
      (u + zsm (φ u) d) + (v + zsm (φ v) d) := fun u v => by
    rw [hφ_add, zsm_add_left]; abel
  have htfun_zero : (0 : VecF2) + zsm (φ 0) d = 0 := by simp [hφ0]
  have hφ_zsm : ∀ c, φ (zsm c d) = 0 := fun c => by
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [zsm, hφ0, hφd]
  have htfun_inv : ∀ v, (v + zsm (φ v) d) + zsm (φ (v + zsm (φ v) d)) d = v := fun v => by
    rw [hφ_add, hφ_zsm, add_zero, add_assoc, ← zsm_add_left, char2_zmod, zsm_zero, add_zero]
  { toEquiv := ⟨fun v => v + zsm (φ v) d, fun v => v + zsm (φ v) d, htfun_inv, htfun_inv⟩
    map_rel_iff' := fun {_} R tup => by
      cases R with
      | zero =>
        change (tup 0 + zsm (φ (tup 0)) d) = 0 ↔ tup 0 = 0
        exact ⟨fun h => by rw [← htfun_inv (tup 0), h, htfun_zero],
               fun h => by rw [h, htfun_zero]⟩
      | add =>
        change (tup 0 + zsm (φ (tup 0)) d) + (tup 1 + zsm (φ (tup 1)) d) =
          (tup 2 + zsm (φ (tup 2)) d) ↔ tup 0 + tup 1 = tup 2
        rw [← htfun_add]
        exact (Equiv.mk (fun v => v + zsm (φ v) d) (fun v => v + zsm (φ v) d)
          htfun_inv htfun_inv).injective.eq_iff }

@[simp]
theorem transvectionAut_apply (φ : VecF2 → ZMod 2) (hφ_add : ∀ u v, φ (u + v) = φ u + φ v)
    (d : VecF2) (hφd : φ d = 0) (v : VecF2) :
    transvectionAut φ hφ_add d hφd • v = v + zsm (φ v) d := rfl

/-- Given a finite subspace `W` and `w ∉ W`, there is an additive functional `φ : VecF2 → ZMod 2`
vanishing on `W`, taking value `1` at `w`, and depending only on coordinates in
`(W ∪ {w}).biUnion Finsupp.support`. -/
private theorem exists_sep_functional :
    ∀ (n : ℕ) {W : Finset VecF2} (_ : IsSubspace2 W)
      (_ : (W.biUnion Finsupp.support).card ≤ n) {w : VecF2} (_ : w ∉ W),
      ∃ φ : VecF2 → ZMod 2,
        (∀ x y, φ (x + y) = φ x + φ y) ∧
        (∀ u ∈ W, φ u = 0) ∧
        φ w = 1 ∧
        (∀ x, (∀ j ∈ (W ∪ {w}).biUnion Finsupp.support, x j = 0) → φ x = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W hW hsupp_le w hw
    by_cases hW_zero : ∀ u ∈ W, u = 0
    · have hw_ne0 : w ≠ 0 := fun h0 => hw (h0 ▸ hW.1)
      obtain ⟨j₀, hj₀⟩ := Finsupp.support_nonempty_iff.mpr hw_ne0
      have hw_j₀ : w j₀ = 1 := zmod2_eq_one_of_ne_zero (Finsupp.mem_support_iff.mp hj₀)
      refine ⟨fun x => x j₀, fun x y => rfl, fun u hu => by rw [hW_zero u hu]; rfl, hw_j₀,
        fun x hx => hx j₀ (Finset.mem_biUnion.mpr ⟨w, by simp, hj₀⟩)⟩
    · have hex_u₀ : ∃ u₀ ∈ W, u₀ ≠ 0 := by
        by_contra hall
        exact hW_zero fun u hu => Classical.not_not.mp fun hne => hall ⟨u, hu, hne⟩
      obtain ⟨u₀, hu₀W, hu₀_ne0⟩ := hex_u₀
      obtain ⟨j₀, hj₀⟩ := Finsupp.support_nonempty_iff.mpr hu₀_ne0
      have hu₀_j₀ : u₀ j₀ = 1 := zmod2_eq_one_of_ne_zero (Finsupp.mem_support_iff.mp hj₀)
      let P : VecF2 → VecF2 := fun v => v + zsm (v j₀) u₀
      have hP_add : ∀ x y, P (x + y) = P x + P y := fun x y => by
        change (x + y) + zsm (x j₀ + y j₀) u₀ = (x + zsm (x j₀) u₀) + (y + zsm (y j₀) u₀)
        rw [zsm_add_left]; abel
      have hP_zero : P 0 = 0 := by simp [P, zsm]
      have hP_j₀ : ∀ v, (P v) j₀ = 0 := fun v => by
        dsimp [P]
        rcases zmod2_eq_zero_or_one (v j₀) with h0 | h1
        · simp [h0, zsm]
        · simp [h1, zsm, hu₀_j₀, char2_zmod]
      have hP_memW : ∀ u ∈ W, P u ∈ W := fun u hu => by
        dsimp [P]
        rcases zmod2_eq_zero_or_one (u j₀) with h0 | h1
        · simpa [h0, zsm] using hu
        · simpa [h1, zsm] using hW.2 u hu u₀ hu₀W
      let W' := W.image P
      have hW'_sub : W' ⊆ W := fun y hy => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
        exact hP_memW u hu
      have hW'_isSub : IsSubspace2 W' := by
        refine ⟨Finset.mem_image.mpr ⟨0, hW.1, hP_zero⟩, ?_⟩
        intro x hx y hy
        obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hy
        rw [← hP_add]
        exact Finset.mem_image.mpr ⟨u₁ + u₂, hW.2 u₁ hu₁ u₂ hu₂, rfl⟩
      have hPw_not : P w ∉ W' := by
        intro hmem
        have hPwW : P w ∈ W := hW'_sub hmem
        have hw_recover : w = P w + zsm (w j₀) u₀ := by
          dsimp [P]; rw [add_cancel_right]
        have hz_mem : zsm (w j₀) u₀ ∈ W := by
          rcases zmod2_eq_zero_or_one (w j₀) with h0 | h1
          · simpa [h0, zsm] using hW.1
          · simpa [h1, zsm] using hu₀W
        exact hw (hw_recover ▸ hW.2 _ hPwW _ hz_mem)
      have hsupp_P : ∀ v, (P v).support ⊆ v.support ∪ u₀.support := fun v k hk => by
        have hne := Finsupp.mem_support_iff.mp hk
        by_contra hnot
        simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hnot
        have hval : (P v) k = 0 := by
          dsimp [P]
          rcases zmod2_eq_zero_or_one (v j₀) with h0 | h1
          · simp [h0, zsm, hnot.1]
          · simp [h1, zsm, hnot.1, hnot.2]
        exact hne hval
      have hj₀_in_W : j₀ ∈ W.biUnion Finsupp.support :=
        Finset.mem_biUnion.mpr ⟨u₀, hu₀W, hj₀⟩
      have hW'_supp_sub : W'.biUnion Finsupp.support ⊆ (W.biUnion Finsupp.support).erase j₀ := by
        intro k hk
        obtain ⟨y, hyW', hky⟩ := Finset.mem_biUnion.mp hk
        obtain ⟨u, huW, rfl⟩ := Finset.mem_image.mp hyW'
        have hk_ne : k ≠ j₀ := fun hEq =>
          (Finsupp.mem_support_iff.mp hky) (hEq ▸ hP_j₀ u)
        refine Finset.mem_erase.mpr ⟨hk_ne, ?_⟩
        rcases Finset.mem_union.mp (hsupp_P u hky) with hku | hku₀
        · exact Finset.mem_biUnion.mpr ⟨u, huW, hku⟩
        · exact Finset.mem_biUnion.mpr ⟨u₀, hu₀W, hku₀⟩
      have hcard_lt : (W'.biUnion Finsupp.support).card < n := by
        have hle := Finset.card_le_card hW'_supp_sub
        rw [Finset.card_erase_of_mem hj₀_in_W] at hle
        have hpos : 1 ≤ (W.biUnion Finsupp.support).card := Finset.card_pos.mpr ⟨j₀, hj₀_in_W⟩
        omega
      obtain ⟨φ', hφ'_add, hφ'_W', hφ'_Pw, hφ'_van⟩ :=
        ih (W'.biUnion Finsupp.support).card hcard_lt hW'_isSub le_rfl hPw_not
      refine ⟨fun x => φ' (P x), fun x y => by
          change φ' (P (x + y)) = φ' (P x) + φ' (P y)
          rw [hP_add, hφ'_add],
        fun u hu => hφ'_W' (P u) (Finset.mem_image_of_mem P hu), hφ'_Pw, ?_⟩
      intro x hx
      have hxj₀ : x j₀ = 0 := hx j₀ (Finset.mem_biUnion.mpr ⟨u₀, by simp [hu₀W], hj₀⟩)
      have hPx : P x = x := by simp [P, hxj₀, zsm]
      change φ' (P x) = 0
      rw [hPx]
      apply hφ'_van x
      intro k hk
      obtain ⟨y, hy, hky⟩ := Finset.mem_biUnion.mp hk
      rcases Finset.mem_union.mp hy with hyW' | hyPw
      · have hkW := Finset.erase_subset j₀ _ (hW'_supp_sub
          (Finset.mem_biUnion.mpr ⟨y, hyW', hky⟩))
        obtain ⟨u, huW, hku⟩ := Finset.mem_biUnion.mp hkW
        exact hx k (Finset.mem_biUnion.mpr ⟨u, Finset.mem_union_left _ huW, hku⟩)
      · rw [Finset.mem_singleton.mp hyPw] at hky
        rcases Finset.mem_union.mp (hsupp_P w hky) with hkw | hku₀
        · exact hx k (Finset.mem_biUnion.mpr ⟨w, by simp, hkw⟩)
        · exact hx k (Finset.mem_biUnion.mpr ⟨u₀, by simp [hu₀W], hku₀⟩)

/-- Let $A_0$ be a finite subspace (`IsSubspace2`), $w \notin A_0$, and $k$ an index with $u_k = 0$
for every $u \in A_0$ and $w_k = 0$. Then some automorphism of $(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$
fixes $A_0$ pointwise and sends $w$ to $e_k$ (`stdBasis k`). -/
theorem exists_aut_move_to_fresh_basis {A₀ : Finset VecF2} (hA₀ : IsSubspace2 A₀)
    {w : VecF2} (hw : w ∉ A₀) {k : ℕ}
    (hk_A₀ : ∀ u ∈ A₀, u k = 0) (hk_w : w k = 0) :
    ∃ τ : VecF2Aut, (∀ u ∈ A₀, τ • u = u) ∧ τ • w = stdBasis k := by
  obtain ⟨φ, hφ_add, hφ_A₀, hφ_w, hφ_van⟩ :=
    exists_sep_functional (A₀.biUnion Finsupp.support).card hA₀ le_rfl hw
  have hφ_ek : φ (stdBasis k) = 0 := by
    apply hφ_van
    intro j hj
    have hjk : j ≠ k := by
      intro hEq
      subst hEq
      obtain ⟨v, hv, hkv⟩ := Finset.mem_biUnion.mp hj
      have hvk0 : v j = 0 := by
        rcases Finset.mem_union.mp hv with hvA₀ | hvw
        · exact hk_A₀ v hvA₀
        · rw [Finset.mem_singleton.mp hvw]; exact hk_w
      exact (Finsupp.mem_support_iff.mp hkv) hvk0
    exact Finsupp.single_eq_of_ne hjk
  let τ₁ := transvectionAut φ hφ_add (stdBasis k) hφ_ek
  let τ₂ := transvectionAut (fun v => v k) (fun u v => Finsupp.add_apply u v k) w hk_w
  refine ⟨τ₂ * τ₁, ?_, ?_⟩
  · intro u hu
    rw [mul_smul]
    have h1 : τ₁ • u = u := by
      change u + zsm (φ u) (stdBasis k) = u
      rw [hφ_A₀ u hu, zsm_zero, add_zero]
    rw [h1]
    change u + zsm (u k) w = u
    rw [hk_A₀ u hu, zsm_zero, add_zero]
  · rw [mul_smul]
    have h1 : τ₁ • w = w + stdBasis k := by
      change w + zsm (φ w) (stdBasis k) = w + stdBasis k
      rw [hφ_w, zsm_one]
    rw [h1]
    have hwk1 : (w + stdBasis k) k = 1 := by
      change w k + stdBasis k k = 1
      rw [hk_w, zero_add]; exact Finsupp.single_eq_same
    change (w + stdBasis k) + zsm ((w + stdBasis k) k) w = stdBasis k
    rw [hwk1, zsm_one, add_comm w (stdBasis k), add_cancel_right]

/-- Maximal proper subspace decomposition: if `C ⊆ A` are finite subspaces and `C ≠ A`, there exist
`A₀` and `a₀ ∈ A \ A₀` such that `IsSubspace2 A₀`, `C ⊆ A₀`, `A₀.card < A.card`,
`A = A₀ ∪ A₀.image (a₀ + ·)`, and `Disjoint A₀ (A₀.image (a₀ + ·))`. -/
private theorem exists_codim_one_step {C A : Finset VecF2}
    (hC : IsSubspace2 C) (hA : IsSubspace2 A) (hCA : C ⊆ A) (hne : C ≠ A) :
    ∃ A₀ a₀, IsSubspace2 A₀ ∧ C ⊆ A₀ ∧ A₀.card < A.card ∧ a₀ ∈ A ∧ a₀ ∉ A₀ ∧
      A = A₀ ∪ A₀.image (a₀ + ·) ∧ Disjoint A₀ (A₀.image (a₀ + ·)) := by
  classical
  let ℒ := A.powerset.filter fun W => IsSubspace2 W ∧ C ⊆ W ∧ W ≠ A
  have hC_mem : C ∈ ℒ :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hCA, hC, Finset.Subset.rfl, hne⟩
  obtain ⟨A₀, hA₀_mem, hA₀_max⟩ := Finset.exists_max_image ℒ Finset.card ⟨C, hC_mem⟩
  obtain ⟨hA₀_pow, hA₀_sub, hCA₀, hA₀_ne⟩ := Finset.mem_filter.mp hA₀_mem
  have hA₀A : A₀ ⊆ A := Finset.mem_powerset.mp hA₀_pow
  have hA₀_ssub : A₀ ⊂ A := ⟨hA₀A, fun h => hA₀_ne (Finset.Subset.antisymm hA₀A h)⟩
  obtain ⟨a₀, ha₀A, ha₀_not⟩ := Finset.exists_of_ssubset hA₀_ssub
  let W₁ := A₀ ∪ A₀.image (a₀ + ·)
  have hdisj : Disjoint A₀ (A₀.image (a₀ + ·)) := by
    refine Finset.disjoint_left.mpr fun u hu himg => ?_
    obtain ⟨v, hv, hEq⟩ := Finset.mem_image.mp himg
    have ha₀_eq : a₀ = u + v := by
      have h1 : (a₀ + v) + v = u + v := congrArg (· + v) hEq
      rwa [add_cancel_right] at h1
    exact ha₀_not (ha₀_eq ▸ hA₀_sub.2 u hu v hv)
  have hW₁_sub_A : W₁ ⊆ A := Finset.union_subset hA₀A fun x hx => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact hA.2 a₀ ha₀A v (hA₀A hv)
  have hW₁_isSub : IsSubspace2 W₁ := by
    refine ⟨Finset.mem_union_left _ hA₀_sub.1, ?_⟩
    intro x hx y hy
    rcases Finset.mem_union.mp hx with hx0 | hx1 <;>
      rcases Finset.mem_union.mp hy with hy0 | hy1
    · exact Finset.mem_union_left _ (hA₀_sub.2 x hx0 y hy0)
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy1
      rw [show x + (a₀ + v) = a₀ + (x + v) by abel]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hA₀_sub.2 x hx0 v hv))
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx1
      rw [show (a₀ + u) + y = a₀ + (u + y) by abel]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hA₀_sub.2 u hu y hy0))
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy1
      have hsum : (a₀ + u) + (a₀ + v) = u + v := by
        calc (a₀ + u) + (a₀ + v) = (a₀ + a₀) + (u + v) := by abel
          _ = u + v := by rw [add_self_vec, zero_add]
      rw [hsum]
      exact Finset.mem_union_left _ (hA₀_sub.2 u hu v hv)
  have hW₁_eq_A : W₁ = A := by
    by_contra hW₁_ne
    have hW₁_mem : W₁ ∈ ℒ := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hW₁_sub_A, hW₁_isSub,
        hCA₀.trans Finset.subset_union_left, hW₁_ne⟩
    have hlt_W₁ : A₀.card < W₁.card := Finset.card_lt_card
      ⟨Finset.subset_union_left, fun h => ha₀_not (h (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨0, hA₀_sub.1, add_zero a₀⟩)))⟩
    exact Nat.not_lt.mpr (hA₀_max W₁ hW₁_mem) hlt_W₁
  exact ⟨A₀, a₀, hA₀_sub, hCA₀, Finset.card_lt_card hA₀_ssub, ha₀A, ha₀_not, hW₁_eq_A.symm, hdisj⟩

private theorem isSubspace2_zero : IsSubspace2 ({0} : Finset VecF2) := by
  simp [IsSubspace2]

private theorem IsSubspace2.inter {A B : Finset VecF2} (hA : IsSubspace2 A) (hB : IsSubspace2 B) :
    IsSubspace2 (A ∩ B) := by
  simp only [IsSubspace2, Finset.mem_inter]
  exact ⟨⟨hA.1, hB.1⟩, fun u hu v hv => ⟨hA.2 u hu.1 v hv.1, hB.2 u hu.2 v hv.2⟩⟩

private theorem exists_vanishing_tail (S : Finset VecF2) :
    ∃ M : ℕ, ∀ v ∈ S, ∀ i : ℕ, v (M + i) = 0 := by
  let T := S.biUnion Finsupp.support
  refine ⟨T.sup id + 1, fun v hv i => Finsupp.notMem_support_iff.mp fun hi => ?_⟩
  have hle : T.sup id + 1 + i ≤ T.sup id :=
    Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨v, hv, hi⟩)
  omega

/-- **Extension of linear isomorphisms between finite subspaces.** Let $A$ be a finite subspace of
`VecF2` (`IsSubspace2`) and let $f$ be additive on $A$ ($f(u + v) = f(u) + f(v)$ for $u, v \in A$)
and injective on $A$. Then some $g \in \mathrm{Aut}(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$ satisfies
$g \cdot a = f(a)$ for every $a \in A$. -/
theorem exists_relAut_extending {A : Finset VecF2} (hA : IsSubspace2 A)
    {f : VecF2 → VecF2} (hf_add : ∀ u ∈ A, ∀ v ∈ A, f (u + v) = f u + f v)
    (hf_inj : Set.InjOn f (A : Set VecF2)) :
    ∃ g : VecF2Aut, ∀ a ∈ A, g • a = f a := by
  classical
  have hstrong : ∀ (n : ℕ) {A : Finset VecF2}, IsSubspace2 A → A.card ≤ n →
      ∀ {f : VecF2 → VecF2}, (∀ u ∈ A, ∀ v ∈ A, f (u + v) = f u + f v) →
      Set.InjOn f (A : Set VecF2) → ∃ g : VecF2Aut, ∀ a ∈ A, g • a = f a := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro A hA hcard f hf_add hf_inj
      have hf0 : f 0 = 0 := by
        have h := hf_add 0 hA.1 0 hA.1
        rw [add_zero] at h
        have h2 := congrArg (· + f 0) h
        simpa [add_assoc, add_self_vec] using h2.symm
      by_cases hA_zero : ({0} : Finset VecF2) = A
      · refine ⟨1, fun a ha => ?_⟩
        rw [← hA_zero] at ha
        rw [Finset.mem_singleton.mp ha, one_smul, hf0]
      · obtain ⟨A₀, a₀, hA₀, _, hA₀_lt, ha₀A, ha₀_not, hA_eq, _⟩ :=
          exists_codim_one_step isSubspace2_zero hA (Finset.singleton_subset_iff.mpr hA.1) hA_zero
        have hA₀A : A₀ ⊆ A := hA_eq ▸ Finset.subset_union_left
        obtain ⟨g₀, hg₀⟩ := ih A₀.card (lt_of_lt_of_le hA₀_lt hcard) hA₀ le_rfl
          (fun u hu v hv => hf_add u (hA₀A hu) v (hA₀A hv))
          (hf_inj.mono (Finset.coe_subset.mpr hA₀A))
        let b₀ := g₀⁻¹ • f a₀
        have hb₀_not : b₀ ∉ A₀ := by
          intro hb₀
          have hEq : f a₀ = f b₀ := by
            calc f a₀ = g₀ • (g₀⁻¹ • f a₀) := (smul_inv_smul g₀ (f a₀)).symm
              _ = g₀ • b₀ := rfl
              _ = f b₀ := hg₀ b₀ hb₀
          exact ha₀_not (hf_inj (Finset.mem_coe.mpr ha₀A) (Finset.mem_coe.mpr (hA₀A hb₀)) hEq ▸ hb₀)
        obtain ⟨k, hk⟩ := exists_vanishing_tail (A₀ ∪ {a₀, b₀})
        have hk_van : ∀ v ∈ A₀ ∪ {a₀, b₀}, v k = 0 := fun v hv => hk v hv 0
        obtain ⟨τ_a, hτa_fix, hτa_w⟩ := exists_aut_move_to_fresh_basis hA₀ ha₀_not
          (fun u hu => hk_van u (Finset.mem_union_left _ hu))
          (hk_van a₀ (Finset.mem_union_right _ (by simp)))
        obtain ⟨τ_b, hτb_fix, hτb_w⟩ := exists_aut_move_to_fresh_basis hA₀ hb₀_not
          (fun u hu => hk_van u (Finset.mem_union_left _ hu))
          (hk_van b₀ (Finset.mem_union_right _ (by simp)))
        let h := τ_b⁻¹ * τ_a
        have hh_fix : ∀ u ∈ A₀, h • u = u := fun u hu => by
          change τ_b⁻¹ • (τ_a • u) = u
          rw [hτa_fix u hu, inv_smul_eq_iff, hτb_fix u hu]
        have hh_a₀ : h • a₀ = b₀ := by
          change τ_b⁻¹ • (τ_a • a₀) = b₀
          rw [hτa_w, inv_smul_eq_iff, hτb_w]
        refine ⟨g₀ * h, fun x hx => ?_⟩
        rw [hA_eq] at hx
        rcases Finset.mem_union.mp hx with hx0 | hx1
        · rw [mul_smul, hh_fix x hx0, hg₀ x hx0]
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx1
          rw [mul_smul, aut_add, hh_a₀, hh_fix u hu, aut_add, hg₀ u hu]
          have hgb₀ : g₀ • b₀ = f a₀ := smul_inv_smul g₀ (f a₀)
          rw [hgb₀, ← hf_add a₀ ha₀A u (hA₀A hu)]
  exact hstrong A.card hA le_rfl hf_add hf_inj

/-! ### Relative basis decomposition `exists_basis_over` and the `ModClosureSystem` axioms -/

/-- Every finite subspace `A` containing a subspace `C` admits a list of generators `vs` of length
at most `A.card` such that `(c, mask) ↦ c + ∑ i, if mask i then vs[i] else 0` is a bijection from
`C × (Fin vs.length → Bool)` onto `A`. -/
private theorem exists_basis_over {C A : Finset VecF2} (hC : IsSubspace2 C) (hA : IsSubspace2 A)
    (hCA : C ⊆ A) :
    ∃ (m : ℕ) (vs : Fin m → VecF2), m ≤ A.card ∧
      (∀ c ∈ C, ∀ mask : Fin m → Bool,
        c + (∑ i : Fin m, if mask i then vs i else 0) ∈ A) ∧
      (∀ a ∈ A, ∃ c ∈ C, ∃ mask : Fin m → Bool,
        c + (∑ i : Fin m, if mask i then vs i else 0) = a) ∧
      (∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ m₁ m₂ : Fin m → Bool,
        c₁ + (∑ i : Fin m, if m₁ i then vs i else 0) =
          c₂ + (∑ i : Fin m, if m₂ i then vs i else 0) →
        c₁ = c₂ ∧ m₁ = m₂) := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hEq : C = A
    · subst hEq
      refine ⟨0, Fin.elim0, Nat.zero_le _, fun c hc _ => by simpa using hc,
        fun a ha => ⟨a, ha, Fin.elim0, by simp⟩,
        fun c₁ _ c₂ _ m₁ m₂ h => ⟨by simpa using h, funext fun i => i.elim0⟩⟩
    · obtain ⟨A₀, a₀, hA₀, hCA₀, hA₀_lt, ha₀A, ha₀_not, hA_eq, hdisj⟩ :=
        exists_codim_one_step hC hA hCA hEq
      obtain ⟨m₀, vs₀, hm₀_le, hmem₀, hsurj₀, hinj₀⟩ :=
        ih A₀ ⟨hA_eq ▸ Finset.subset_union_left, fun h => ha₀_not (h ha₀A)⟩ hA₀ hCA₀
      let vs : Fin (m₀ + 1) → VecF2 := Fin.snoc vs₀ a₀
      have hsum_snoc : ∀ mask : Fin (m₀ + 1) → Bool,
          (∑ i : Fin (m₀ + 1), if mask i then vs i else 0) =
            (∑ i : Fin m₀, if mask i.castSucc then vs₀ i else 0) +
              (if mask (Fin.last m₀) then a₀ else 0) := fun mask => by
        rw [Fin.sum_univ_castSucc]
        simp [vs, Fin.snoc_castSucc, Fin.snoc_last]
      refine ⟨m₀ + 1, vs, by omega, ?_, ?_, ?_⟩
      · intro c hc mask
        rw [hsum_snoc, ← add_assoc]
        have hbase := hmem₀ c hc (fun i => mask i.castSucc)
        rw [hA_eq]
        cases mask (Fin.last m₀)
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          exact Finset.mem_union_left _ hbase
        · simp only [↓reduceIte]
          rw [add_comm _ a₀]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hbase)
      · intro a ha
        rw [hA_eq] at ha
        rcases Finset.mem_union.mp ha with ha0 | ha1
        · obtain ⟨c, hc, mask₀, rfl⟩ := hsurj₀ a ha0
          refine ⟨c, hc, Fin.snoc mask₀ false, ?_⟩
          rw [hsum_snoc]; simp [Fin.snoc_castSucc, Fin.snoc_last]
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha1
          obtain ⟨c, hc, mask₀, rfl⟩ := hsurj₀ u hu
          refine ⟨c, hc, Fin.snoc mask₀ true, ?_⟩
          rw [hsum_snoc]; simp [Fin.snoc_castSucc, Fin.snoc_last]; abel
      · intro c₁ hc₁ c₂ hc₂ m₁ m₂ h
        rw [hsum_snoc m₁, hsum_snoc m₂] at h
        let u₁ := c₁ + ∑ i : Fin m₀, if m₁ i.castSucc then vs₀ i else 0
        let u₂ := c₂ + ∑ i : Fin m₀, if m₂ i.castSucc then vs₀ i else 0
        have hu₁A₀ : u₁ ∈ A₀ := hmem₀ c₁ hc₁ _
        have hu₂A₀ : u₂ ∈ A₀ := hmem₀ c₂ hc₂ _
        have h' : u₁ + (if m₁ (Fin.last m₀) then a₀ else 0) =
            u₂ + (if m₂ (Fin.last m₀) then a₀ else 0) := by simpa [u₁, u₂, add_assoc] using h
        cases hm₁L : m₁ (Fin.last m₀) <;> cases hm₂L : m₂ (Fin.last m₀)
        · simp only [hm₁L, hm₂L, Bool.false_eq_true, ↓reduceIte, add_zero] at h'
          obtain ⟨hcEq, hmEq⟩ := hinj₀ c₁ hc₁ c₂ hc₂ _ _ h'
          refine ⟨hcEq, funext fun i => ?_⟩
          exact Fin.lastCases (by rw [hm₁L, hm₂L]) (fun j => congrFun hmEq j) i
        · simp only [hm₁L, hm₂L, Bool.false_eq_true, ↓reduceIte, add_zero] at h'
          rw [add_comm u₂ a₀] at h'
          exact absurd (h' ▸ Finset.mem_image_of_mem (a₀ + ·) hu₂A₀)
            (Finset.disjoint_left.mp hdisj hu₁A₀)
        · simp only [hm₁L, hm₂L, Bool.false_eq_true, ↓reduceIte, add_zero] at h'
          rw [add_comm u₁ a₀] at h'
          exact absurd (h'.symm ▸ Finset.mem_image_of_mem (a₀ + ·) hu₁A₀)
            (Finset.disjoint_left.mp hdisj hu₂A₀)
        · simp only [hm₁L, hm₂L, ↓reduceIte] at h'
          have huEq : u₁ = u₂ := by
            have := congrArg (· + a₀) h'
            simpa [add_cancel_right] using this
          obtain ⟨hcEq, hmEq⟩ := hinj₀ c₁ hc₁ c₂ hc₂ _ _ huEq
          refine ⟨hcEq, funext fun i => ?_⟩
          exact Fin.lastCases (by rw [hm₁L, hm₂L]) (fun j => congrFun hmEq j) i

private theorem aut_sum_mask {m : ℕ} (g : VecF2Aut) (vs : Fin m → VecF2) (mask : Fin m → Bool) :
    g • (∑ i, if mask i then vs i else 0) = ∑ i, if mask i then g • vs i else 0 := by
  rw [aut_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases mask i
  · exact aut_zero g
  · rfl

private theorem sum_mask_xor {m : ℕ} (vs : Fin m → VecF2) (m₁ m₂ : Fin m → Bool) :
    (∑ i, if m₁ i then vs i else 0) + (∑ i, if m₂ i then vs i else 0) =
      ∑ i, if Bool.xor (m₁ i) (m₂ i) then vs i else 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases m₁ i <;> cases m₂ i <;> simp

section BasisExtension

variable {A B : Finset VecF2} (hA : IsSubspace2 A) (hB : IsSubspace2 B)
    {m : ℕ} {vs : Fin m → VecF2}
    (hmemA : ∀ c ∈ A ∩ B, ∀ mask : Fin m → Bool,
      c + (∑ i : Fin m, if mask i then vs i else 0) ∈ A)
    (hsurjA : ∀ a ∈ A, ∃ c ∈ A ∩ B, ∃ mask : Fin m → Bool,
      c + (∑ i : Fin m, if mask i then vs i else 0) = a)
    (hinjA : ∀ c₁ ∈ A ∩ B, ∀ c₂ ∈ A ∩ B, ∀ m₁ m₂ : Fin m → Bool,
      c₁ + (∑ i : Fin m, if m₁ i then vs i else 0) =
        c₂ + (∑ i : Fin m, if m₂ i then vs i else 0) → c₁ = c₂ ∧ m₁ = m₂)

include hA hB hmemA hsurjA hinjA

/-- Direct-sum decomposition of `addSpan (A ∪ B)` when `IsSubspace2 A`, `IsSubspace2 B`, and `vs` is
a basis of `A` over `A ∩ B`: every element of `addSpan (A ∪ B)` decomposes uniquely as
`b + ∑ i, if mask i then vs i else 0` with `b ∈ B`. -/
private theorem addSpan_union_decomp :
    (∀ x ∈ addSpan (A ∪ B), ∃ b ∈ B, ∃ mask : Fin m → Bool,
      b + (∑ i : Fin m, if mask i then vs i else 0) = x) ∧
    (∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ m₁ m₂ : Fin m → Bool,
      b₁ + (∑ i : Fin m, if m₁ i then vs i else 0) =
        b₂ + (∑ i : Fin m, if m₂ i then vs i else 0) → b₁ = b₂ ∧ m₁ = m₂) := by
  classical
  constructor
  · intro x hx
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hx
    have hTAB : T ⊆ A ∪ B := Finset.mem_powerset.mp hT
    have hT_split : (∑ v ∈ T, v) = (∑ v ∈ T ∩ A, v) + (∑ v ∈ T \ A, v) := by
      conv_lhs => rw [← Finset.sdiff_union_inter T A]
      rw [Finset.sum_union (Finset.disjoint_sdiff_inter T A), add_comm]
    have ha : (∑ v ∈ T ∩ A, v) ∈ A :=
      hA.sum_mem _ id fun v hv => (Finset.mem_inter.mp hv).2
    have hb₀ : (∑ v ∈ T \ A, v) ∈ B := hB.sum_mem _ id fun v hv => by
      obtain ⟨hvT, hv_notA⟩ := Finset.mem_sdiff.mp hv
      exact (Finset.mem_union.mp (hTAB hvT)).resolve_left hv_notA
    obtain ⟨c, hcAB, mask, hc_eq⟩ := hsurjA _ ha
    refine ⟨c + ∑ v ∈ T \ A, v, hB.2 c (Finset.mem_inter.mp hcAB).2 _ hb₀, mask, ?_⟩
    rw [hT_split, ← hc_eq]; abel
  · intro b₁ hb₁ b₂ hb₂ m₁ m₂ h
    let mXor : Fin m → Bool := fun i => Bool.xor (m₁ i) (m₂ i)
    have hb_eq : b₁ + b₂ = ∑ i : Fin m, if mXor i then vs i else 0 := by
      have h1 := congrArg (fun z => b₁ + z + (∑ i : Fin m, if m₂ i then vs i else 0)) h
      change b₁ + (b₁ + (∑ i : Fin m, if m₁ i then vs i else 0)) +
          (∑ i : Fin m, if m₂ i then vs i else 0) =
        b₁ + (b₂ + (∑ i : Fin m, if m₂ i then vs i else 0)) +
          (∑ i : Fin m, if m₂ i then vs i else 0) at h1
      rw [add_cancel_left, sum_mask_xor, ← add_assoc b₁ b₂ _, add_cancel_right] at h1
      exact h1.symm
    have hmem_AB : (b₁ + b₂) ∈ A ∩ B := by
      refine Finset.mem_inter.mpr ⟨?_, hB.2 b₁ hb₁ b₂ hb₂⟩
      rw [hb_eq, ← zero_add (∑ i : Fin m, if mXor i then vs i else 0)]
      exact hmemA 0 (Finset.mem_inter.mpr ⟨hA.1, hB.1⟩) mXor
    have hzero_eq : (b₁ + b₂) + (∑ i : Fin m, if false then vs i else 0) =
        0 + (∑ i : Fin m, if mXor i then vs i else 0) := by
      rw [hb_eq]; simp
    obtain ⟨hb12_zero, hmXor_eq⟩ :=
      hinjA (b₁ + b₂) hmem_AB 0 (Finset.mem_inter.mpr ⟨hA.1, hB.1⟩) (fun _ => false) mXor hzero_eq
    have hb_same : b₁ = b₂ := by
      have := congrArg (· + b₂) hb12_zero
      simpa [add_cancel_right] using this
    refine ⟨hb_same, funext fun i => ?_⟩
    have hi : false = Bool.xor (m₁ i) (m₂ i) := congrFun hmXor_eq i
    cases hm1 : m₁ i <;> cases hm2 : m₂ i
    · rfl
    · rw [hm1, hm2] at hi; cases hi
    · rw [hm1, hm2] at hi; cases hi
    · rfl

/-- Given `a ∈ addSpan (A ∪ B)` under `addSpan_union_decomp`, apply the unique decomposition map
sending `b + ∑ mask vs[i] ↦ b + ∑ mask ws[i]` and show it is additive on `addSpan (A ∪ B)`. -/
private noncomputable def extendFromBasis (ws : Fin m → VecF2) (x : VecF2) : VecF2 := by
  classical
  exact if hx : x ∈ addSpan (A ∪ B) then
    let hdec := (addSpan_union_decomp hA hB hmemA hsurjA hinjA).1 x hx
    let b := hdec.choose
    let mask := hdec.choose_spec.2.choose
    b + ∑ i : Fin m, if mask i then ws i else 0
  else 0

private theorem extendFromBasis_spec (ws : Fin m → VecF2) {b : VecF2} (hb : b ∈ B)
    (mask : Fin m → Bool) :
    extendFromBasis hA hB hmemA hsurjA hinjA ws
      (b + ∑ i : Fin m, if mask i then vs i else 0) =
        b + ∑ i : Fin m, if mask i then ws i else 0 := by
  classical
  let x := b + ∑ i : Fin m, if mask i then vs i else 0
  have hx : x ∈ addSpan (A ∪ B) := by
    have ha : (∑ i : Fin m, if mask i then vs i else 0) ∈ A := by
      simpa using hmemA 0 (Finset.mem_inter.mpr ⟨hA.1, hB.1⟩) mask
    exact (isSubspace2_addSpan (A ∪ B)).2
      b (subset_addSpan _ (Finset.mem_union_right _ hb))
      _ (subset_addSpan _ (Finset.mem_union_left _ ha))
  dsimp only [extendFromBasis]
  split_ifs with h_in
  · let hdec := (addSpan_union_decomp hA hB hmemA hsurjA hinjA).1
      (b + ∑ i : Fin m, if mask i then vs i else 0) h_in
    let b_ch := hdec.choose
    let m_ch := hdec.choose_spec.2.choose
    have hb_ch : b_ch ∈ B := hdec.choose_spec.1
    have hEq : b_ch + (∑ i : Fin m, if m_ch i then vs i else 0) =
        b + ∑ i : Fin m, if mask i then vs i else 0 :=
      hdec.choose_spec.2.choose_spec
    obtain ⟨hbeq, hmask⟩ :=
      (addSpan_union_decomp hA hB hmemA hsurjA hinjA).2 b_ch hb_ch b hb m_ch mask hEq
    change b_ch + (∑ i : Fin m, if m_ch i then ws i else 0) = _
    rw [hbeq, hmask]
  · exact absurd hx h_in

private theorem extendFromBasis_add (ws : Fin m → VecF2) {x y : VecF2}
    (hx : x ∈ addSpan (A ∪ B)) (hy : y ∈ addSpan (A ∪ B)) :
    extendFromBasis hA hB hmemA hsurjA hinjA ws (x + y) =
      extendFromBasis hA hB hmemA hsurjA hinjA ws x +
        extendFromBasis hA hB hmemA hsurjA hinjA ws y := by
  obtain ⟨b₁, hb₁, m₁, rfl⟩ := (addSpan_union_decomp hA hB hmemA hsurjA hinjA).1 x hx
  obtain ⟨b₂, hb₂, m₂, rfl⟩ := (addSpan_union_decomp hA hB hmemA hsurjA hinjA).1 y hy
  let mXor : Fin m → Bool := fun i => Bool.xor (m₁ i) (m₂ i)
  have hsum_eq : ∀ u : Fin m → VecF2,
      (b₁ + ∑ i : Fin m, if m₁ i then u i else 0) +
        (b₂ + ∑ i : Fin m, if m₂ i then u i else 0) =
          (b₁ + b₂) + ∑ i : Fin m, if mXor i then u i else 0 := fun u => by
    rw [add_add_add_comm, sum_mask_xor]
  rw [hsum_eq vs,
    extendFromBasis_spec hA hB hmemA hsurjA hinjA ws (hB.2 b₁ hb₁ b₂ hb₂) mXor,
    extendFromBasis_spec hA hB hmemA hsurjA hinjA ws hb₁ m₁,
    extendFromBasis_spec hA hB hmemA hsurjA hinjA ws hb₂ m₂,
    hsum_eq ws]

end BasisExtension

private theorem sum_stdBasis_apply {m : ℕ} (M : ℕ) (mask : Fin m → Bool) (i : Fin m) :
    (∑ j, if mask j then stdBasis (M + j.val) else 0) (M + i.val) = if mask i then 1 else 0 := by
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · cases mask i <;> simp [stdBasis]
  · intro j _ hji
    cases mask j
    · rfl
    · exact Finsupp.single_eq_of_ne fun h => hji (Fin.ext (Nat.add_left_cancel h.symm))

-- Move a basis of A over A ∩ B to consecutive coordinates unused by B, fixing B.
private theorem exists_aut_to_stdBasis {A B : Finset VecF2} (hA : IsSubspace2 A)
    (hB : IsSubspace2 B) (M : ℕ) (hM : ∀ b ∈ B, ∀ i : ℕ, b (M + i) = 0) :
    ∃ (g : VecF2Aut) (m : ℕ), m ≤ A.card ∧ (∀ b ∈ B, g • b = b) ∧
      ∀ a ∈ A, ∃ b ∈ B, ∃ mask : Fin m → Bool,
        g • a = b + ∑ i, if mask i then stdBasis (M + i.val) else 0 := by
  obtain ⟨m, vs, hm, hmem, hsurj, hinj⟩ :=
    exists_basis_over (hA.inter hB) hA Finset.inter_subset_left
  let ws : Fin m → VecF2 := fun i => stdBasis (M + i.val)
  let f := extendFromBasis hA hB hmem hsurj hinj ws
  have hf_inj : Set.InjOn f (addSpan (A ∪ B) : Set VecF2) := by
    intro x hx y hy heq
    have hdec := (addSpan_union_decomp hA hB hmem hsurj hinj).1
    obtain ⟨b₁, hb₁, m₁, rfl⟩ := hdec x hx
    obtain ⟨b₂, hb₂, m₂, rfl⟩ := hdec y hy
    dsimp only [f] at heq
    rw [extendFromBasis_spec hA hB hmem hsurj hinj ws hb₁ m₁,
        extendFromBasis_spec hA hB hmem hsurj hinj ws hb₂ m₂] at heq
    have hm_eq : m₁ = m₂ := by
      funext i
      have hi := congrArg (fun v : VecF2 => v (M + i.val)) heq
      simp only [ws, Finsupp.add_apply, hM b₁ hb₁, hM b₂ hb₂, zero_add, sum_stdBasis_apply] at hi
      cases h₁ : m₁ i <;> cases h₂ : m₂ i <;> simp [h₁, h₂] at hi ⊢
    subst m₂
    rw [add_right_cancel heq]
  obtain ⟨g, hg⟩ := exists_relAut_extending (isSubspace2_addSpan (A ∪ B))
    (fun _ hx _ hy => extendFromBasis_add hA hB hmem hsurj hinj ws hx hy) hf_inj
  refine ⟨g, m, hm, fun b hb => ?_, fun a ha => ?_⟩
  · rw [hg b (subset_addSpan _ (Finset.mem_union_right _ hb))]
    simpa using extendFromBasis_spec hA hB hmem hsurj hinj ws hb (fun _ => false)
  · rw [hg a (subset_addSpan _ (Finset.mem_union_left _ ha))]
    obtain ⟨b, hb, mask, rfl⟩ := hsurj a ha
    have hbB := (Finset.mem_inter.mp hb).2
    exact ⟨b, hbB, mask, extendFromBasis_spec hA hB hmem hsurj hinj ws hbB mask⟩

/-- Let $C$, $A$, $B$ be finite sets of vectors with `addSpan C = C`. Then some automorphism
of $(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$ fixes $C$ pointwise and maps $A \setminus C$ to a set
disjoint from $B \setminus C$. -/
theorem exists_fresh_vecF2 {C A B : Finset VecF2}
    (hC : addSpan C = C) :
    ∃ g : VecF2Aut, (∀ c ∈ C, g • c = c) ∧ Disjoint ((A \ C).image (g • ·)) (B \ C) := by
  obtain ⟨M, hM⟩ := exists_vanishing_tail (C ∪ B)
  obtain ⟨g, m, _, hfix, hmap⟩ := exists_aut_to_stdBasis (isSubspace2_addSpan A)
    (addSpan_eq_self_iff.mp hC) M (fun c hc => hM c (Finset.mem_union_left _ hc))
  refine ⟨g, hfix, Finset.disjoint_left.mpr ?_⟩
  intro y hy hyB
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hb, hnot⟩ := Finset.mem_sdiff.mp hyB
  obtain ⟨c, hc, mask, heq⟩ := hmap a (subset_addSpan A (Finset.mem_sdiff.mp ha).1)
  have hzero : mask = fun _ => false := by
    funext i
    have hi := hM _ (Finset.mem_union_right _ hb) i.val
    rw [heq, Finsupp.add_apply, hM c (Finset.mem_union_left _ hc), zero_add,
      sum_stdBasis_apply] at hi
    cases hm : mask i
    · rfl
    · simp [hm] at hi
  apply hnot
  simpa [heq, hzero] using hc

/-- Let $A$, $B$ be finite sets of vectors, each equal to its `addSpan`, and let $g_1, g_2$ be
automorphisms such that for every $u \in A$: $g_1 u \in B \iff g_2 u \in B$, and $g_1 u \in B$
implies $g_1 u = g_2 u$. Then some automorphism $\sigma$ fixes $B$ pointwise and satisfies
$\sigma(g_1 u) = g_2 u$ for every $u \in A$. -/
theorem exists_fixing_eq_of_agree_vecF2 {B A : Finset VecF2}
    (hB : addSpan B = B) (hA : addSpan A = A) (g₁ g₂ : VecF2Aut)
    (hagree : ∀ u ∈ A, (g₁ • u ∈ B ↔ g₂ • u ∈ B) ∧ (g₁ • u ∈ B → g₁ • u = g₂ • u)) :
    ∃ σ : VecF2Aut, (∀ b ∈ B, σ • b = b) ∧ ∀ u ∈ A, σ • (g₁ • u) = g₂ • u := by
  classical
  have hBs := addSpan_eq_self_iff.mp hB
  let A₁ := A.image (g₁ • ·)
  have hA₁ : IsSubspace2 A₁ := addSpan_eq_self_iff.mp (by
    change addSpan (A.image (g₁ • ·)) = A.image (g₁ • ·)
    rw [addSpan_smul, hA])
  have hC₁ := hA₁.inter hBs
  obtain ⟨m, vs, _, hmem, hsurj, hinj⟩ := exists_basis_over hC₁ hA₁ Finset.inter_subset_left
  let ws : Fin m → VecF2 := fun i => g₂ • (g₁⁻¹ • vs i)
  let f := extendFromBasis hA₁ hBs hmem hsurj hinj ws
  have hvs_memA : ∀ i : Fin m, g₁⁻¹ • vs i ∈ A := by
    intro i
    have hvi : vs i ∈ A₁ := by
      have h := hmem 0 hC₁.1 (fun j => decide (j = i))
      have hsum : (∑ j : Fin m, if decide (j = i) then vs j else 0) = vs i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hbad; exact absurd (Finset.mem_univ i) hbad
      simpa [hsum] using h
    obtain ⟨a, haA, hEq⟩ := Finset.mem_image.mp hvi
    rwa [← hEq, inv_smul_smul]
  have hAs := addSpan_eq_self_iff.mp hA
  have hf_add : ∀ x ∈ addSpan (A₁ ∪ B), ∀ y ∈ addSpan (A₁ ∪ B), f (x + y) = f x + f y :=
    fun _ hx _ hy => extendFromBasis_add hA₁ hBs hmem hsurj hinj ws hx hy
  have hf_inj : Set.InjOn f (addSpan (A₁ ∪ B) : Set VecF2) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hx₁' : x₁ ∈ addSpan (A₁ ∪ B) := Finset.mem_coe.mp hx₁
    have hx₂' : x₂ ∈ addSpan (A₁ ∪ B) := Finset.mem_coe.mp hx₂
    have hdiff : f (x₁ + x₂) = 0 := by
      rw [hf_add x₁ hx₁' x₂ hx₂', hEq, add_self_vec]
    obtain ⟨b, hb, mask, hbx⟩ :=
      (addSpan_union_decomp hA₁ hBs hmem hsurj hinj).1 (x₁ + x₂)
        ((isSubspace2_addSpan _).2 x₁ hx₁' x₂ hx₂')
    rw [← hbx] at hdiff
    dsimp [f] at hdiff
    rw [extendFromBasis_spec hA₁ hBs hmem hsurj hinj ws hb mask] at hdiff
    let asum : VecF2 := ∑ i : Fin m, if mask i then g₁⁻¹ • vs i else 0
    have hasum_A : asum ∈ A := hAs.sum_mem _ _ fun i _ => by
      cases mask i
      · exact hAs.1
      · exact hvs_memA i
    have hg₂_asum : g₂ • asum = ∑ i : Fin m, if mask i then ws i else 0 :=
      aut_sum_mask g₂ (fun i => g₁⁻¹ • vs i) mask
    have hg₁_asum : g₁ • asum = ∑ i : Fin m, if mask i then vs i else 0 := by
      simp only [asum, aut_sum_mask, smul_inv_smul]
    have hb_eq_g₂ : g₂ • asum = b := by
      rw [hg₂_asum]
      have := congrArg (b + ·) hdiff
      simpa [add_cancel_left] using this
    have hg₁_in_B : g₁ • asum ∈ B := (hagree asum hasum_A).1.mpr (hb_eq_g₂ ▸ hb)
    have hg₁_eq_b : g₁ • asum = b := ((hagree asum hasum_A).2 hg₁_in_B).trans hb_eq_g₂
    have hb_in_C₁ : b ∈ A₁ ∩ B := Finset.mem_inter.mpr
      ⟨hg₁_eq_b ▸ Finset.mem_image_of_mem _ hasum_A, hb⟩
    have hzero_eq : b + (∑ i : Fin m, if false then vs i else 0) =
        0 + (∑ i : Fin m, if mask i then vs i else 0) := by
      simp [← hg₁_eq_b, hg₁_asum]
    obtain ⟨hb0, hmask0⟩ := hinj b hb_in_C₁ 0 hC₁.1 (fun _ => false) mask hzero_eq
    have hx12_zero : x₁ + x₂ = 0 := by
      rw [← hbx, hb0, ← hmask0]; simp
    have := congrArg (· + x₂) hx12_zero
    simpa [add_cancel_right] using this
  obtain ⟨σ, hσ⟩ := exists_relAut_extending (isSubspace2_addSpan (A₁ ∪ B)) hf_add hf_inj
  refine ⟨σ, fun b hb => ?_, fun u hu => ?_⟩
  · have hb_span : b ∈ addSpan (A₁ ∪ B) := subset_addSpan _ (Finset.mem_union_right _ hb)
    rw [hσ b hb_span]
    simpa using extendFromBasis_spec hA₁ hBs hmem hsurj hinj ws hb (fun _ => false)
  · have hgu_A₁ : g₁ • u ∈ A₁ := Finset.mem_image_of_mem _ hu
    have hgu_span : g₁ • u ∈ addSpan (A₁ ∪ B) := subset_addSpan _ (Finset.mem_union_left _ hgu_A₁)
    obtain ⟨c, hcC₁, mask, hc_eq⟩ := hsurj (g₁ • u) hgu_A₁
    rw [hσ (g₁ • u) hgu_span, ← hc_eq]
    dsimp only [f]
    rw [extendFromBasis_spec hA₁ hBs hmem hsurj hinj ws (Finset.mem_inter.mp hcC₁).2 mask]
    obtain ⟨a_c, ha_cA, hac_eq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hcC₁).1
    have hc_g₂ : g₂ • a_c = c := by
      have hg₁_in_B : g₁ • a_c ∈ B := hac_eq ▸ (Finset.mem_inter.mp hcC₁).2
      exact ((hagree a_c ha_cA).2 hg₁_in_B).symm.trans hac_eq
    have hu_eq : u = a_c + ∑ i : Fin m, if mask i then g₁⁻¹ • vs i else 0 := by
      apply MulAction.injective g₁
      simp only [aut_add, hac_eq, aut_sum_mask, smul_inv_smul, hc_eq]
    rw [hu_eq, aut_add, hc_g₂, aut_sum_mask]

/-- Let $U$, $S$ be finite sets of vectors, each equal to its `addSpan`. Every automorphism of
$(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$ fixing $U \cap S$ pointwise lies in the subgroup generated by
the pointwise stabilizers of $U$ and of $S$. -/
theorem support_inter_vecF2 {U S : Finset VecF2}
    (hU : addSpan U = U) (hS : addSpan S = S) (g : VecF2Aut)
    (hg : ∀ u ∈ U, u ∈ S → g • u = u) :
    g ∈ Subgroup.closure ({σ : VecF2Aut | ∀ u ∈ U, σ • u = u} ∪
      {σ : VecF2Aut | ∀ u ∈ S, σ • u = u}) := by
  classical
  -- Step 1: Move S away from gU outside U, fixing U pointwise.
  obtain ⟨β, hβ_fixU, hdisj⟩ := exists_fresh_vecF2 (A := S) (B := U.image (g • ·)) hU
  let Stilde := S.image (β • ·)
  have hStilde_cl : addSpan Stilde = Stilde := by
    change addSpan (S.image (β • ·)) = S.image (β • ·)
    rw [addSpan_smul, hS]
  have hStilde_inter : ∀ y ∈ Stilde, y ∈ U ∪ U.image (g • ·) → y ∈ S ∩ U := by
    intro y hy hyU
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    by_cases hsU : s ∈ U
    · rw [hβ_fixU s hsU]
      exact Finset.mem_inter.mpr ⟨hs, hsU⟩
    · have hnot : β • s ∉ U := by
        intro hb
        have heq : β • s = s := MulAction.injective β (hβ_fixU _ hb)
        exact hsU (heq ▸ hb)
      exact absurd (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hyU).resolve_left hnot, hnot⟩)
        (Finset.disjoint_left.mp hdisj (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hs, hsU⟩)))
  -- Step 2: Patch `1` and `g` on `U` fixing `Stilde` via `exists_fixing_eq_of_agree_vecF2`!
  have hagree_U : ∀ u ∈ U, ((1 : VecF2Aut) • u ∈ Stilde ↔ g • u ∈ Stilde) ∧
      ((1 : VecF2Aut) • u ∈ Stilde → (1 : VecF2Aut) • u = g • u) := by
    intro u hu
    rw [one_smul]
    have hfix : u ∈ Stilde → u = g • u := fun huSt =>
      (hg u hu (Finset.mem_inter.mp (hStilde_inter u huSt (Finset.mem_union_left _ hu))).1).symm
    refine ⟨⟨fun huSt => hfix huSt ▸ huSt, ?_⟩, hfix⟩
    intro hguSt
    obtain ⟨hguS, hguU⟩ := Finset.mem_inter.mp
      (hStilde_inter _ hguSt (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)))
    have heq : g • u = u := MulAction.injective g (hg _ hguU hguS)
    rwa [heq] at hguSt
  obtain ⟨γ, hγ_fixSt, hγ_U⟩ := exists_fixing_eq_of_agree_vecF2 hStilde_cl hU 1 g hagree_U
  -- Decompose `g = γ * (γ⁻¹ * g)` and `γ = β * (β⁻¹ * γ * β) * β⁻¹`!
  let δS : VecF2Aut := β⁻¹ * γ * β
  have hδS_mem : δS ∈ Subgroup.closure
      ({σ : VecF2Aut | ∀ u ∈ U, σ • u = u} ∪ {σ : VecF2Aut | ∀ u ∈ S, σ • u = u}) := by
    apply Subgroup.subset_closure
    refine Or.inr fun s hs => ?_
    change (β⁻¹ * γ * β) • s = s
    rw [mul_smul, mul_smul, hγ_fixSt (β • s) (Finset.mem_image_of_mem _ hs), inv_smul_smul]
  have hβ_mem : β ∈ Subgroup.closure
      ({σ : VecF2Aut | ∀ u ∈ U, σ • u = u} ∪ {σ : VecF2Aut | ∀ u ∈ S, σ • u = u}) :=
    Subgroup.subset_closure (Or.inl hβ_fixU)
  have hγ_mem : γ ∈ Subgroup.closure
      ({σ : VecF2Aut | ∀ u ∈ U, σ • u = u} ∪ {σ : VecF2Aut | ∀ u ∈ S, σ • u = u}) := by
    have hγ_eq : γ = β * δS * β⁻¹ := by simp [δS, mul_assoc]
    rw [hγ_eq]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hβ_mem hδS_mem) (Subgroup.inv_mem _ hβ_mem)
  have hrem_mem : γ⁻¹ * g ∈ Subgroup.closure
      ({σ : VecF2Aut | ∀ u ∈ U, σ • u = u} ∪ {σ : VecF2Aut | ∀ u ∈ S, σ • u = u}) := by
    apply Subgroup.subset_closure
    refine Or.inl fun u hu => ?_
    rw [mul_smul, inv_smul_eq_iff]
    have h1 := hγ_U u hu
    rw [one_smul] at h1
    exact h1.symm
  have hg_eq : g = γ * (γ⁻¹ * g) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
  rw [hg_eq]
  exact Subgroup.mul_mem _ hγ_mem hrem_mem

/-- For every $N \in \mathbb{N}$ there is a finite set $S_0$ equal to its `addSpan`, with
$|S_0| \le 2^N$, such that every finite set $S$ equal to its `addSpan` with $|S| \le N$ is mapped
into $S_0$ by some automorphism. -/
theorem exists_universal_vecF2 (N : ℕ) :
    ∃ S₀ : Finset VecF2, addSpan S₀ = S₀ ∧ S₀.card ≤ 2 ^ N ∧
      ∀ S : Finset VecF2, addSpan S = S → S.card ≤ N → ∃ g : VecF2Aut, S.image (g • ·) ⊆ S₀ := by
  classical
  let E : Finset VecF2 := (Finset.range N).image stdBasis
  let S₀ : Finset VecF2 := addSpan E
  have hE_card : E.card = N := by
    rw [Finset.card_image_of_injective _ stdBasis_injective, Finset.card_range]
  refine ⟨S₀, addSpan_idem E, hE_card ▸ card_addSpan_le E, ?_⟩
  intro S hS hScard
  obtain ⟨g, m, hm, _, hmap⟩ := exists_aut_to_stdBasis (addSpan_eq_self_iff.mp hS)
    isSubspace2_zero 0 (by simp)
  have hmN := hm.trans hScard
  refine ⟨g, fun y hy => ?_⟩
  obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨c, hc, mask, heq⟩ := hmap x hxS
  rw [heq, Finset.mem_singleton.mp hc, zero_add]
  simp only [Nat.zero_add]
  exact (isSubspace2_addSpan E).sum_mem _ _ fun i _ => by
    cases mask i
    · exact zero_mem_addSpan E
    · exact subset_addSpan E
        (Finset.mem_image_of_mem stdBasis (Finset.mem_range.mpr (lt_of_lt_of_le i.2 hmN)))

/-- The `ModClosureSystem` on $(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$ with closure `addSpan`,
closure-size bound $n \mapsto 2^n$ and universal-container bound $N \mapsto 2^N$. -/
noncomputable def modClosureSystem_vecF2 : ModClosureSystem VecF2Aut VecF2 where
  cl := addSpan
  subset_cl := subset_addSpan
  cl_mono := addSpan_mono
  cl_idem := addSpan_idem
  cl_smul := addSpan_smul
  smul_eq_of_mem_cl := smul_eq_of_mem_addSpan
  clBound := (2 ^ ·)
  clBound_mono := fun _ _ h => Nat.pow_le_pow_right (by decide) h
  card_cl_le := card_addSpan_le
  support_inter := support_inter_vecF2
  exists_fresh := fun hC _ _ => exists_fresh_vecF2 hC
  exists_fixing_eq_of_agree := exists_fixing_eq_of_agree_vecF2
  modular_drop := modular_drop_addSpan
  univBound := (2 ^ ·)
  exists_universal := exists_universal_vecF2

end VecF2

/-! ### Orbit bound on configurations and Myhill–Nerode collapse over `(𝔽₂^(ℕ), +, 0)` -/

section Determinization

/-- `DclNominalSet` instance for data words over `VecF2`. -/
instance instDclNominalSetDataWordVecF2 (S : Type*) :
    DclNominalSet VecF2Aut VecF2 (DataWord S VecF2) where
  finiteSupport w := ⟨wordAtoms w.toList, fun _ hg => DataWord.ext
    (actWord_eq_self_of_fix_wordAtoms fun _ ha => hg (Finset.mem_coe.mpr ha))⟩

/-- The number $q \cdot 2^r \cdot 2^{2^r}$; `hasAtMostOrbits_config_vecF2` shows that it bounds the
orbits of `Config Q VecF2 r` when $q = |Q|$. -/
def vecF2ConfigOrbitBound (q r : ℕ) : ℕ :=
  q * 2 ^ r * 2 ^ (2 ^ r)

/-- For a finite state type $Q$ and $r \in \mathbb{N}$, the configurations `Config Q VecF2 r` form
at most $|Q| \cdot 2^r \cdot 2^{2^r}$ orbits under
$\mathrm{Aut}(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$. -/
theorem hasAtMostOrbits_config_vecF2 (Q : Type*) [Finite Q] (r : ℕ) :
    HasAtMostOrbits VecF2Aut (Set.univ : Set (Config Q VecF2 r))
      (vecF2ConfigOrbitBound (Nat.card Q) r) := by
  classical
  let _ := Fintype.ofFinite Q
  let Prof := Q × (Fin r → Bool) × (Finset (Fin r) → Bool)
  let profOf : Config Q VecF2 r → Prof := fun c =>
    (c.state,
     fun i => (c.regs i).isSome,
     fun T => decide ((∑ i ∈ T, (c.regs i).getD 0) = 0))
  let imProfs : Finset Prof := Finset.univ.filter fun p => ∃ c, profOf c = p
  have hch : ∀ p ∈ imProfs, ∃ c, profOf c = p := fun p hp => (Finset.mem_filter.mp hp).2
  choose repOf hrepOf using hch
  refine ⟨imProfs.attach.image fun p => repOf p.1 p.2, ?_, Set.subset_univ _, ?_⟩
  · calc (imProfs.attach.image fun p => repOf p.1 p.2).card
        ≤ imProfs.attach.card := Finset.card_image_le
      _ = imProfs.card := Finset.card_attach
      _ ≤ (Finset.univ : Finset Prof).card := Finset.card_le_univ _
      _ = Fintype.card Q * 2 ^ r * 2 ^ (2 ^ r) := by
          rw [Finset.card_univ]
          simp [Prof, Fintype.card_prod, Fintype.card_finset, Nat.mul_assoc]
      _ = vecF2ConfigOrbitBound (Nat.card Q) r := by
          rw [Nat.card_eq_fintype_card]; rfl
  · intro c _
    have hp : profOf c ∈ imProfs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, rfl⟩
    let c₀ := repOf (profOf c) hp
    have hprof : profOf c₀ = profOf c := hrepOf (profOf c) hp
    have hst : c₀.state = c.state := congrArg Prod.fst hprof
    have hsome : ∀ i : Fin r, (c₀.regs i).isSome = (c.regs i).isSome :=
      congrFun (congrArg (Prod.fst ∘ Prod.snd) hprof)
    have hzero_sum : ∀ T : Finset (Fin r),
        ((∑ i ∈ T, (c₀.regs i).getD 0) = 0) ↔ ((∑ i ∈ T, (c.regs i).getD 0) = 0) := by
      intro T
      have hT : decide ((∑ i ∈ T, (c₀.regs i).getD 0) = 0) =
          decide ((∑ i ∈ T, (c.regs i).getD 0) = 0) :=
        congrFun (congrArg (Prod.snd ∘ Prod.snd) hprof) T
      exact decide_eq_decide.mp hT
    let v₀ : Fin r → VecF2 := fun i => (c₀.regs i).getD 0
    let v₁ : Fin r → VecF2 := fun i => (c.regs i).getD 0
    let I_some : Finset (Fin r) := Finset.univ.filter fun i => (c₀.regs i).isSome
    let A₀ : Finset VecF2 := I_some.powerset.image fun T => ∑ i ∈ T, v₀ i
    have hsymm_sum : ∀ (u : Fin r → VecF2) (T₁ T₂ : Finset (Fin r)),
        (∑ i ∈ T₁, u i) + (∑ i ∈ T₂, u i) = ∑ i ∈ (T₁ \ T₂) ∪ (T₂ \ T₁), u i := by
      intro u T₁ T₂
      have hs₁ : (∑ i ∈ T₁, u i) = (∑ i ∈ T₁ \ T₂, u i) + (∑ i ∈ T₁ ∩ T₂, u i) := by
        conv_lhs => rw [← Finset.sdiff_union_inter T₁ T₂]
        exact Finset.sum_union (Finset.disjoint_sdiff_inter T₁ T₂)
      have hs₂ : (∑ i ∈ T₂, u i) = (∑ i ∈ T₂ \ T₁, u i) + (∑ i ∈ T₁ ∩ T₂, u i) := by
        conv_lhs => rw [← Finset.sdiff_union_inter T₂ T₁, Finset.inter_comm T₂ T₁]
        exact Finset.sum_union (Finset.inter_comm T₁ T₂ ▸ Finset.disjoint_sdiff_inter T₂ T₁)
      have hdisj : Disjoint (T₁ \ T₂) (T₂ \ T₁) :=
        Finset.disjoint_left.mpr fun _ h1 h2 =>
          (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
      rw [Finset.sum_union hdisj, hs₁, hs₂]
      calc ((∑ i ∈ T₁ \ T₂, u i) + (∑ i ∈ T₁ ∩ T₂, u i)) +
              ((∑ i ∈ T₂ \ T₁, u i) + (∑ i ∈ T₁ ∩ T₂, u i))
          = (∑ i ∈ T₁ \ T₂, u i) + (∑ i ∈ T₂ \ T₁, u i) +
              ((∑ i ∈ T₁ ∩ T₂, u i) + (∑ i ∈ T₁ ∩ T₂, u i)) := by abel
        _ = (∑ i ∈ T₁ \ T₂, u i) + (∑ i ∈ T₂ \ T₁, u i) := by
              rw [VecF2.add_self_vec, add_zero]
    have hA₀_sub : VecF2.IsSubspace2 A₀ := by
      refine ⟨Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _),
        Finset.sum_empty⟩, ?_⟩
      intro x hx y hy
      obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨T₂, hT₂, rfl⟩ := Finset.mem_image.mp hy
      rw [hsymm_sum v₀ T₁ T₂]
      exact Finset.mem_image.mpr ⟨(T₁ \ T₂) ∪ (T₂ \ T₁), Finset.mem_powerset.mpr
        (Finset.union_subset (Finset.sdiff_subset.trans (Finset.mem_powerset.mp hT₁))
          (Finset.sdiff_subset.trans (Finset.mem_powerset.mp hT₂))), rfl⟩
    have hwell : ∀ T₁ T₂ : Finset (Fin r),
        (∑ i ∈ T₁, v₀ i) = (∑ i ∈ T₂, v₀ i) ↔ (∑ i ∈ T₁, v₁ i) = (∑ i ∈ T₂, v₁ i) := by
      intro T₁ T₂
      have h0 : ∀ u : Fin r → VecF2,
          (∑ i ∈ T₁, u i) = (∑ i ∈ T₂, u i) ↔ (∑ i ∈ (T₁ \ T₂) ∪ (T₂ \ T₁), u i) = 0 := by
        intro u
        rw [← hsymm_sum u T₁ T₂]
        exact ⟨fun h => h ▸ VecF2.add_self_vec _, fun h => by
          have := congrArg (· + ∑ i ∈ T₂, u i) h
          simpa [VecF2.add_cancel_right] using this⟩
      rw [h0 v₀, h0 v₁]
      exact hzero_sum _
    let f : VecF2 → VecF2 := fun a =>
      if ha : a ∈ A₀ then
        ∑ i ∈ (Finset.mem_image.mp ha).choose, v₁ i
      else 0
    have hf_eval : ∀ T ⊆ I_some, f (∑ i ∈ T, v₀ i) = ∑ i ∈ T, v₁ i := by
      intro T hT
      have ha : (∑ i ∈ T, v₀ i) ∈ A₀ :=
        Finset.mem_image.mpr ⟨T, Finset.mem_powerset.mpr hT, rfl⟩
      dsimp only [f]
      simp only [ha, ↓reduceDIte]
      exact (hwell _ T).mp (Finset.mem_image.mp ha).choose_spec.2
    have hf_add : ∀ x ∈ A₀, ∀ y ∈ A₀, f (x + y) = f x + f y := by
      intro x hx y hy
      obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨T₂, hT₂, rfl⟩ := Finset.mem_image.mp hy
      have hD : (T₁ \ T₂) ∪ (T₂ \ T₁) ⊆ I_some :=
        Finset.union_subset (Finset.sdiff_subset.trans (Finset.mem_powerset.mp hT₁))
          (Finset.sdiff_subset.trans (Finset.mem_powerset.mp hT₂))
      rw [hsymm_sum v₀ T₁ T₂, hf_eval _ hD, hf_eval T₁ (Finset.mem_powerset.mp hT₁),
        hf_eval T₂ (Finset.mem_powerset.mp hT₂), hsymm_sum v₁ T₁ T₂]
    have hf_inj : Set.InjOn f (A₀ : Set VecF2) := by
      intro x hx y hy hEq
      obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨T₂, hT₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      rw [hf_eval T₁ (Finset.mem_powerset.mp hT₁),
          hf_eval T₂ (Finset.mem_powerset.mp hT₂)] at hEq
      exact (hwell T₁ T₂).mpr hEq
    obtain ⟨g, hg⟩ := VecF2.exists_relAut_extending hA₀_sub hf_add hf_inj
    refine ⟨c₀, Finset.mem_image.mpr ⟨⟨profOf c, hp⟩, Finset.mem_attach _ _, rfl⟩, g, ?_⟩
    refine Config.ext hst (funext fun i => ?_)
    change Option.map (g • ·) (c₀.regs i) = c.regs i
    cases hri₀ : c₀.regs i with
    | none =>
      have his := hsome i
      rw [hri₀] at his
      cases hri₁ : c.regs i with
      | none => rfl
      | some _ => rw [hri₁] at his; cases his
    | some w₀ =>
      have his := hsome i
      rw [hri₀] at his
      cases hri₁ : c.regs i with
      | none => rw [hri₁] at his; cases his
      | some w₁ =>
        have hi_mem : i ∈ I_some := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hri₀]⟩
        have hw₀_eq : v₀ i = w₀ := by simp [v₀, hri₀]
        have hw₁_eq : v₁ i = w₁ := by simp [v₁, hri₁]
        have hw₀_A₀ : w₀ ∈ A₀ := Finset.mem_image.mpr
          ⟨{i}, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hi_mem),
            by simp [hw₀_eq]⟩
        have hgw₀ : g • w₀ = w₁ := by
          rw [hg w₀ hw₀_A₀, show w₀ = ∑ j ∈ ({i} : Finset (Fin r)), v₀ j by simp [hw₀_eq],
            hf_eval {i} (Finset.singleton_subset_iff.mpr hi_mem)]
          simp [hw₁_eq]
        exact congrArg some hgw₀

private theorem supports_configLang_vecF2 {S Q : Type*} {r : ℕ}
    (K : Config Q VecF2 r → Language (S × VecF2))
    (hK : ∀ (g : VecF2Aut) (c : Config Q VecF2 r), K (g • c) = actLang g (K c))
    (c : Config Q VecF2 r) :
    MulAction.Supports VecF2Aut (c.atoms : Set VecF2) (DataWord.ofLang (K c)) := by
  intro g hg
  have hgc : g • c = c := Config.ext rfl (funext fun i => by
    change Option.map (g • ·) (c.regs i) = c.regs i
    cases h : c.regs i with
    | none => rfl
    | some a =>
      have ha : a ∈ c.atoms := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [h]⟩
      exact congrArg some (hg (Finset.mem_coe.mpr ha)))
  have h1 := hK g c
  rw [hgc] at h1
  exact (DataWord.smul_ofLang g (K c)).trans (congrArg DataWord.ofLang h1.symm)

/-- The language `K c` of a configuration `c` over `vecF2Structure` packaged as a `DclFSSet`. -/
private def configVecF2FSSet {S Q : Type*} {r : ℕ}
    (K : Config Q VecF2 r → Language (S × VecF2))
    (hK : ∀ (g : VecF2Aut) (c : Config Q VecF2 r), K (g • c) = actLang g (K c))
    (c : Config Q VecF2 r) :
    DclFSSet VecF2Aut VecF2 (DataWord S VecF2) where
  carrier := DataWord.ofLang (K c)
  finiteSupport := ⟨c.atoms, supports_configLang_vecF2 K hK c⟩

private theorem configVecF2FSSet_smul {S Q : Type*} {r : ℕ}
    (K : Config Q VecF2 r → Language (S × VecF2))
    (hK : ∀ (g : VecF2Aut) (c : Config Q VecF2 r), K (g • c) = actLang g (K c))
    (g : VecF2Aut) (c : Config Q VecF2 r) :
    configVecF2FSSet K hK (g • c) = g • configVecF2FSSet K hK c := by
  ext w
  change w ∈ DataWord.ofLang (K (g • c)) ↔ w ∈ g • DataWord.ofLang (K c)
  rw [hK, DataWord.smul_ofLang]

private theorem card_clSupp_configVecF2FSSet_le {S Q : Type*} {r : ℕ}
    (K : Config Q VecF2 r → Language (S × VecF2))
    (hK : ∀ (g : VecF2Aut) (c : Config Q VecF2 r), K (g • c) = actLang g (K c))
    (c : Config Q VecF2 r) :
    (VecF2.modClosureSystem_vecF2.clSupp (configVecF2FSSet K hK c)).card ≤ 2 ^ r := by
  have hsup : MulAction.Supports VecF2Aut (c.atoms : Set VecF2) (configVecF2FSSet K hK c) :=
    DclFSSet.supports_iff_carrier.mpr (supports_configLang_vecF2 K hK c)
  have hsub := VecF2.modClosureSystem_vecF2.clSupp_subset_cl hsup
  calc (VecF2.modClosureSystem_vecF2.clSupp (configVecF2FSSet K hK c)).card
      ≤ (VecF2.addSpan c.atoms).card := Finset.card_le_card hsub
    _ ≤ 2 ^ c.atoms.card := VecF2.card_addSpan_le c.atoms
    _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) c.card_atoms_le

/-- The number $\mathrm{modSplitOrbitBound}(n \mapsto 2^n,\ n \mapsto 2^n,\ l,\ d)$
(`ModClosureSystem.modSplitOrbitBound`) with
$l = \mathrm{vecF2ConfigOrbitBound}(q_1, r_1) + \mathrm{vecF2ConfigOrbitBound}(q_2, r_2)$ and
$d = 2^{\max(r_1, r_2)}$. -/
def vecF2NerodeOrbitBound (q₁ r₁ q₂ r₂ : ℕ) : ℕ :=
  ModClosureSystem.modSplitOrbitBound (2 ^ ·) (2 ^ ·)
    (vecF2ConfigOrbitBound q₁ r₁ + vecF2ConfigOrbitBound q₂ r₂)
    (2 ^ max r₁ r₂)

/-- **Fixed-height elementary bound on `vecF2NerodeOrbitBound`.** For all
$q_1, r_1, q_2, r_2 \in \mathbb{N}$, with $d = 2^{\max(r_1, r_2)}$,
$a = q_1 + r_1 + 2^{r_1} + q_2 + r_2 + 2^{r_2} + 1$ and $E = 2d\,\big(a + d + 2d^2(2d^2 + 1)\big)$,
we have $\mathrm{vecF2NerodeOrbitBound}(q_1, r_1, q_2, r_2) \le 2^{2^{a + d(2^{2^E} + 1)}}$. -/
theorem vecF2NerodeOrbitBound_le_elementary (q₁ r₁ q₂ r₂ : ℕ) :
    let d := 2 ^ max r₁ r₂
    let a := q₁ + r₁ + 2 ^ r₁ + q₂ + r₂ + 2 ^ r₂ + 1
    let E := 2 * d * (a + d + 2 * d * d * (2 * d * d + 1))
    vecF2NerodeOrbitBound q₁ r₁ q₂ r₂ ≤ 2 ^ (2 ^ (a + d * (2 ^ (2 ^ E) + 1))) := by
  intro d a E
  have hpow_self : ∀ n : ℕ, n ≤ 2 ^ n := fun n => by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ]; have := Nat.one_le_pow n 2 (by decide); omega
  have hl : vecF2ConfigOrbitBound q₁ r₁ + vecF2ConfigOrbitBound q₂ r₂ ≤ 2 ^ a := by
    have h1 : vecF2ConfigOrbitBound q₁ r₁ ≤ 2 ^ (q₁ + r₁ + 2 ^ r₁) := by
      calc q₁ * 2 ^ r₁ * 2 ^ (2 ^ r₁)
          ≤ 2 ^ q₁ * 2 ^ r₁ * 2 ^ (2 ^ r₁) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hpow_self q₁))
        _ = 2 ^ (q₁ + r₁ + 2 ^ r₁) := by rw [← Nat.pow_add, ← Nat.pow_add]
    have h2 : vecF2ConfigOrbitBound q₂ r₂ ≤ 2 ^ (q₂ + r₂ + 2 ^ r₂) := by
      calc q₂ * 2 ^ r₂ * 2 ^ (2 ^ r₂)
          ≤ 2 ^ q₂ * 2 ^ r₂ * 2 ^ (2 ^ r₂) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hpow_self q₂))
        _ = 2 ^ (q₂ + r₂ + 2 ^ r₂) := by rw [← Nat.pow_add, ← Nat.pow_add]
    let A₁ := q₁ + r₁ + 2 ^ r₁
    let A₂ := q₂ + r₂ + 2 ^ r₂
    have hA₁ : 2 ^ A₁ ≤ 2 ^ (A₁ + A₂) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
    have hA₂ : 2 ^ A₂ ≤ 2 ^ (A₁ + A₂) := Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
    have ha_eq : a = A₁ + A₂ + 1 := by dsimp [a, A₁, A₂]; omega
    rw [ha_eq, Nat.pow_succ]
    calc vecF2ConfigOrbitBound q₁ r₁ + vecF2ConfigOrbitBound q₂ r₂
        ≤ 2 ^ A₁ + 2 ^ A₂ := Nat.add_le_add h1 h2
      _ ≤ 2 ^ (A₁ + A₂) + 2 ^ (A₁ + A₂) := Nat.add_le_add hA₁ hA₂
      _ = 2 ^ (A₁ + A₂) * 2 := (Nat.mul_two _).symm
  exact ModClosureSystem.modSplitOrbitBound_pow2_le_elementary hl

/-- **Orbit bound for a Myhill–Nerode quotient covered by configuration languages over
$(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$.** Let $G = \mathrm{Aut}(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$,
let $Q_1$ and $Q_2$ be finite sets, $r_1, r_2 \in \mathbb{N}$, and let $L$ be a $G$-invariant
language of data words over $S \times \mathbb{F}_2^{(\mathbb{N})}$. For $i = 1, 2$, let $K_i$ assign
a language $K_i(c)$ to every configuration $c$, a state in $Q_i$ together with $r_i$ optional
register values in $\mathbb{F}_2^{(\mathbb{N})}$, such that $K_i(g c) = g K_i(c)$ for every
$g \in G$, and let $R_i$ assign to every word $v$ a finite set $R_i(v)$ of configurations, such that
$$
v^{-1} L = \bigcup_{c \in R_1(v)} K_1(c) \quad\text{and}\quad
v^{-1} L^{\complement} = \bigcup_{c \in R_2(v)} K_2(c),
$$
where $v^{-1} M = \{w : v w \in M\}$. Then the Myhill–Nerode quotient of $L$ has at most
$\mathrm{vecF2NerodeOrbitBound}(|Q_1|, r_1, |Q_2|, r_2)$ orbits under $G$. For a register
automaton, $K(c)$ is the language accepted from $c$ and $R(v)$ the set of configurations reached
by reading $v$.

Source: derived here. -/
theorem hasAtMostOrbits_nerodeClass_of_configLang_cover_vecF2
    {S Q₁ Q₂ : Type*} [Finite Q₁] [Finite Q₂] {r₁ r₂ : ℕ}
    {L : Language (S × VecF2)} (hL : IsEquivariantLang VecF2Aut L)
    (K₁ : Config Q₁ VecF2 r₁ → Language (S × VecF2))
    (hK₁ : ∀ (g : VecF2Aut) (c : Config Q₁ VecF2 r₁), K₁ (g • c) = actLang g (K₁ c))
    (K₂ : Config Q₂ VecF2 r₂ → Language (S × VecF2))
    (hK₂ : ∀ (g : VecF2Aut) (c : Config Q₂ VecF2 r₂), K₂ (g • c) = actLang g (K₂ c))
    (R₁ : List (S × VecF2) → Set (Config Q₁ VecF2 r₁)) (hR₁ : ∀ v, (R₁ v).Finite)
    (R₂ : List (S × VecF2) → Set (Config Q₂ VecF2 r₂)) (hR₂ : ∀ v, (R₂ v).Finite)
    (hL₁ : ∀ v, (L.leftQuotient v : Set (List (S × VecF2))) =
      ⋃ c ∈ R₁ v, (K₁ c : Set (List (S × VecF2))))
    (hL₂ : ∀ v, (Lᶜ.leftQuotient v : Set (List (S × VecF2))) =
      ⋃ c ∈ R₂ v, (K₂ c : Set (List (S × VecF2)))) :
    HasAtMostOrbits VecF2Aut (Set.univ : Set (DataNerodeClass L hL))
      (vecF2NerodeOrbitBound (Nat.card Q₁) r₁ (Nat.card Q₂) r₂) := by
  classical
  have hLc_eqv : IsEquivariantLang VecF2Aut Lᶜ := hL.compl
  let cfgToFS : Config Q₁ VecF2 r₁ ⊕ Config Q₂ VecF2 r₂ →
      DclFSSet VecF2Aut VecF2 (DataWord S VecF2)
    | .inl c => configVecF2FSSet K₁ hK₁ c
    | .inr c => configVecF2FSSet K₂ hK₂ c
  have hcfg_eqv : ∀ (g : VecF2Aut) (c : Config Q₁ VecF2 r₁ ⊕ Config Q₂ VecF2 r₂),
      cfgToFS (g • c) = g • cfgToFS c := by
    intro g c; cases c with
    | inl c => exact configVecF2FSSet_smul K₁ hK₁ g c
    | inr c => exact configVecF2FSSet_smul K₂ hK₂ g c
  let ℱ := Set.range cfgToFS
  have hℱinv : ∀ g : VecF2Aut, ∀ {F}, F ∈ ℱ → g • F ∈ ℱ := by
    rintro g _ ⟨c, rfl⟩; exact ⟨g • c, hcfg_eqv g c⟩
  have hCorb : HasAtMostOrbits VecF2Aut
      (Set.univ : Set (Config Q₁ VecF2 r₁ ⊕ Config Q₂ VecF2 r₂))
      (vecF2ConfigOrbitBound (Nat.card Q₁) r₁ + vecF2ConfigOrbitBound (Nat.card Q₂) r₂) := by
    have hsum := (hasAtMostOrbits_config_vecF2 Q₁ r₁).sum (hasAtMostOrbits_config_vecF2 Q₂ r₂)
    have huniv : (Sum.inl '' (Set.univ : Set (Config Q₁ VecF2 r₁)) ∪
        Sum.inr '' (Set.univ : Set (Config Q₂ VecF2 r₂))) = Set.univ := by
      ext c; cases c <;> simp
    rwa [huniv] at hsum
  have hℱorb : HasAtMostOrbits VecF2Aut ℱ
      (vecF2ConfigOrbitBound (Nat.card Q₁) r₁ + vecF2ConfigOrbitBound (Nat.card Q₂) r₂) := by
    simpa [ℱ, Set.image_univ] using hCorb.image hcfg_eqv
  have hℱdim : ∀ F ∈ ℱ, (VecF2.modClosureSystem_vecF2.clSupp F).card ≤ 2 ^ max r₁ r₂ := by
    rintro _ ⟨c, rfl⟩
    cases c with
    | inl c =>
      exact (card_clSupp_configVecF2FSSet_le K₁ hK₁ c).trans
        (Nat.pow_le_pow_right (by decide) (le_max_left r₁ r₂))
    | inr c =>
      exact (card_clSupp_configVecF2FSSet_le K₂ hK₂ c).trans
        (Nat.pow_le_pow_right (by decide) (le_max_right r₁ r₂))
  have hSplitsOrb := VecF2.modClosureSystem_vecF2.hasAtMostOrbits_splits hℱinv hℱorb hℱdim
  have hwordSplit : ∀ v : List (S × VecF2),
      IsSplit (DclFSSet.carrier '' ℱ)
        (DataWord.ofLang (L.leftQuotient v)) (DataWord.ofLang (Lᶜ.leftQuotient v)) := by
    intro v
    have hdisj : Disjoint (DataWord.ofLang (L.leftQuotient v))
        (DataWord.ofLang (Lᶜ.leftQuotient v)) :=
      Set.disjoint_left.mpr fun _ hw₁ hw₂ => hw₂ hw₁
    have hcov : DataWord.ofLang (L.leftQuotient v) ∪ DataWord.ofLang (Lᶜ.leftQuotient v) =
        Set.univ := by
      ext w; simp only [Set.mem_union, DataWord.mem_ofLang, Language.mem_leftQuotient,
        Set.mem_univ, iff_true]; exact Classical.em _
    have hAfin := hR₁ v
    have hBfin := hR₂ v
    refine ⟨hcov, hdisj, ?_, ?_⟩
    · refine ⟨hAfin.toFinset.image fun c => DataWord.ofLang (K₁ c), ?_, ?_⟩
      · intro K hK
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hK)
        exact ⟨configVecF2FSSet K₁ hK₁ c, ⟨Sum.inl c, rfl⟩, rfl⟩
      · ext w
        rw [DataWord.mem_ofLang]
        have hq := congrArg (w.toList ∈ ·) (hL₁ v)
        change (w.toList ∈ L.leftQuotient v) =
          (w.toList ∈ ⋃ c ∈ R₁ v, (K₁ c : Set (List (S × VecF2)))) at hq
        rw [hq]
        exact ⟨fun hw => by
            obtain ⟨_, hK, hwK⟩ := Set.mem_iUnion₂.mp hw
            obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hK
            exact Set.mem_iUnion₂.mpr ⟨c, hAfin.mem_toFinset.mp hc, hwK⟩,
          fun hw => by
            obtain ⟨c, hc, hwc⟩ := Set.mem_iUnion₂.mp hw
            exact Set.mem_iUnion₂.mpr ⟨DataWord.ofLang (K₁ c),
              Finset.mem_image_of_mem _ (hAfin.mem_toFinset.mpr hc), hwc⟩⟩
    · refine ⟨hBfin.toFinset.image fun c => DataWord.ofLang (K₂ c), ?_, ?_⟩
      · intro K hK
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hK)
        exact ⟨configVecF2FSSet K₂ hK₂ c, ⟨Sum.inr c, rfl⟩, rfl⟩
      · ext w
        rw [DataWord.mem_ofLang]
        have hq := congrArg (w.toList ∈ ·) (hL₂ v)
        change (w.toList ∈ Lᶜ.leftQuotient v) =
          (w.toList ∈ ⋃ c ∈ R₂ v, (K₂ c : Set (List (S × VecF2)))) at hq
        rw [hq]
        exact ⟨fun hw => by
            obtain ⟨_, hK, hwK⟩ := Set.mem_iUnion₂.mp hw
            obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hK
            exact Set.mem_iUnion₂.mpr ⟨c, hBfin.mem_toFinset.mp hc, hwK⟩,
          fun hw => by
            obtain ⟨c, hc, hwc⟩ := Set.mem_iUnion₂.mp hw
            exact Set.mem_iUnion₂.mpr ⟨DataWord.ofLang (K₂ c),
              Finset.mem_image_of_mem _ (hBfin.mem_toFinset.mpr hc), hwc⟩⟩
  let toSplit : DataNerodeClass L hL →
      Set (DataWord S VecF2) × Set (DataWord S VecF2) := fun q =>
    Quotient.lift (s := nerodeSetoid L)
      (fun v => (DataWord.ofLang (L.leftQuotient v), DataWord.ofLang (Lᶜ.leftQuotient v)))
      (fun u v huv => by
        have h1 : L.leftQuotient u = L.leftQuotient v := huv
        have h2 : Lᶜ.leftQuotient u = Lᶜ.leftQuotient v := by
          ext z; exact not_congr ((nerodeRel_iff.mp huv) z)
        exact Prod.ext (congrArg DataWord.ofLang h1) (congrArg DataWord.ofLang h2))
      q.toNerode
  have htoSplit_eqv : ∀ (g : VecF2Aut) (q : DataNerodeClass L hL),
      toSplit (g • q) = g • toSplit q := by
    rintro g ⟨q⟩
    induction q using Quotient.inductionOn with
    | _ v =>
      have hleft : ∀ (K : Language (S × VecF2)),
          IsEquivariantLang VecF2Aut K →
          DataWord.ofLang (K.leftQuotient (actWord g v)) =
            g • DataWord.ofLang (K.leftQuotient v) := by
        intro K hK; ext w
        rw [Set.mem_smul_set_iff_inv_smul_mem, DataWord.mem_ofLang, DataWord.mem_ofLang,
          Language.mem_leftQuotient, Language.mem_leftQuotient]
        have h := isEquivariantLang_iff.mp hK g⁻¹ (actWord g v ++ w.toList)
        simpa [actWord_append, actWord_inv_cancel] using h.symm
      exact Prod.ext (hleft L hL) (hleft Lᶜ hLc_eqv)
  have htoSplit_inj : Set.InjOn toSplit (Set.univ : Set (DataNerodeClass L hL)) := by
    rintro ⟨q₁⟩ _ ⟨q₂⟩ _ hEq
    induction q₁ using Quotient.inductionOn with
    | _ v₁ =>
      induction q₂ using Quotient.inductionOn with
      | _ v₂ =>
        exact DataNerodeClass.ext (Quotient.sound
          (DataWord.ofLang_injective (congrArg Prod.fst hEq)))
  exact hSplitsOrb.of_injOn htoSplit_eqv (fun ⟨q⟩ _ => by
      induction q using Quotient.inductionOn with
      | _ v => exact hwordSplit v)
    htoSplit_inj (fun _ _ _ => Set.mem_univ _)

/-- **Orbit bound for the Myhill–Nerode quotient over $(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$.** Let
$A$ and $B$ be register automata over `vecF2Structure` with finite state types $Q_1$, $Q_2$ and
$r_1$, $r_2$ registers, such that the language of $B$ is the complement of the language of $A$. Then
the Myhill–Nerode quotient of the language of $A$ has at most
$\mathrm{vecF2NerodeOrbitBound}(|Q_1|, r_1, |Q_2|, r_2)$ orbits under
$\mathrm{Aut}(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$. -/
theorem hasAtMostOrbits_nerodeClass_of_complementary_nras_vecF2
    {S Q₁ Q₂ : Type*} [Finite Q₁] [Finite Q₂] {r₁ r₂ : ℕ}
    (A : RegisterAutomaton vecF2Structure S Q₁ r₁)
    (B : RegisterAutomaton vecF2Structure S Q₂ r₂)
    (hcompl : B.language = A.languageᶜ) :
    HasAtMostOrbits VecF2Aut
      (Set.univ : Set (DataNerodeClass A.language A.language_equivariant))
      (vecF2NerodeOrbitBound (Nat.card Q₁) r₁ (Nat.card Q₂) r₂) :=
  hasAtMostOrbits_nerodeClass_of_configLang_cover_vecF2 A.language_equivariant
    A.configLang A.configLang_smul B.configLang B.configLang_smul
    A.reachable A.reachable_finite B.reachable B.reachable_finite
    A.leftQuotient_language (fun v => by rw [← hcompl]; exact B.leftQuotient_language v)

/-- **Orbit-finite Myhill–Nerode quotient over $(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$.** If a data
language $L$ over `vecF2Structure` and its complement are both NRA-recognizable
(`IsNRARecognizable`), then $L$ is equivariant and its Myhill–Nerode quotient is orbit-finite under
$\mathrm{Aut}(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$. -/
theorem orbitFinite_nerodeClass_of_nra_and_coNra_vecF2 {S : Type*}
    {L : Language (S × VecF2)}
    (hL : IsNRARecognizable vecF2Structure L)
    (hLc : IsNRARecognizable vecF2Structure Lᶜ) :
    ∃ hEqv : IsEquivariantLang VecF2Aut L,
      OrbitFinite VecF2Aut VecF2 (Set.univ : Set (DataNerodeClass L hEqv)) := by
  obtain ⟨r₁, _, Q₁, _, A, hAL⟩ := hL
  obtain ⟨r₂, _, Q₂, _, B, hBL⟩ := hLc
  subst hAL
  refine ⟨A.language_equivariant, ?_⟩
  exact (orbitFinite_iff_exists_hasAtMostOrbits fun _ => Set.smul_set_univ).mpr
    ⟨_, hasAtMostOrbits_nerodeClass_of_complementary_nras_vecF2 A B hBL⟩

end Determinization

end Cslib.Automata.Register
