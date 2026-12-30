/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.CoprimeActionTwo
public import MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.CoprimePart
public import Mathlib.GroupTheory.Schreier
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Reduction to nilpotent displacement groups

Let `σ` be an automorphism with `σ⁴ = 1` and at most `m` fixed points of a finite group `G`. The
displacements of a subgroup `H` are the elements `x⁻¹ σ²(x)`, `x ∈ H`, and `disp σ H` is the
subgroup they generate. If `A` is a stable nilpotent normal subgroup and the displacements of a
stable subgroup of `G ⧸ A` generate a nilpotent subgroup, then so do those of a stable subgroup of
`G`, at the cost of a factor of the index that depends on `m` alone (`lift_reduction`).

Hall's criterion reduces the case of a nilpotent normal subgroup `A` to its abelianization: if
`W` contains `A` and `W / [A,A]` is nilpotent, so is `W`. For abelian `A`, the proof bounds
the action on its part of order coprime to `p` and transfers the bound to a Sylow `p`-subgroup
of the displacement group.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.NilpotentReduction

open Subgroup CoprimeAction Automorphisms FiniteFitting CoprimePart
open MathlibExt.GroupTheory.NilpotentThreeConjugatesFittingKourovka17Problem40Wanted
  (fittingSubgroup)
open scoped IsMulCommutative commutatorElement CoprimePart

section BoundedMotion

variable {M : Type*} [Group M] [Finite M]

/-- In a finite nilpotent group, a subgroup that generates the group together with the commutator
subgroup is the whole group. -/
private theorem eq_top_of_sup_commutator [Group.IsNilpotent M] {B : Subgroup M}
    (hB : B ⊔ commutator M = ⊤) : B = ⊤ := by
  by_contra h
  obtain ⟨K, hK, hle⟩ := (eq_top_or_exists_le_coatom B).resolve_left h
  have hKp := (isCoatom_iff_index_prime K).mp hK
  have hKn : K.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom K hK
  have hp : Fact K.index.Prime := ⟨hKp⟩
  have hcyc : IsCyclic (M ⧸ K) := isCyclic_of_prime_card (index_eq_card K).symm
  have hcomm : commutator M ≤ K := by
    rw [_root_.commutator_def, commutator_le]
    intro a _ b _
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' K ⁅a, b⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact (IsCyclic.commGroup (α := M ⧸ K)).mul_comm _ _
  exact hK.1 (top_le_iff.mp (hB ▸ sup_le hle hcomm))

/-- In a finite nilpotent group, the chosen representatives of the elements of the abelianization
generate the group. -/
private theorem closure_range_out [Group.IsNilpotent M] :
    closure (Set.range fun c : M ⧸ commutator M => c.out) = ⊤ := by
  refine eq_top_of_sup_commutator (top_unique fun x _ => ?_)
  have h1 : (Quotient.out (x : M ⧸ commutator M))⁻¹ * x ∈ commutator M :=
    QuotientGroup.eq.mp (QuotientGroup.out_eq' (x : M ⧸ commutator M))
  have h0 : Quotient.out (x : M ⧸ commutator M) ∈
      closure (Set.range fun c : M ⧸ commutator M => c.out) := subset_closure ⟨_, rfl⟩
  have h2 := mul_mem (mem_sup_left (T := commutator M) h0) (mem_sup_right h1)
  rwa [mul_inv_cancel_left] at h2

/-- **Hall's criterion for finite groups.** Let `A` be a nilpotent normal subgroup of a finite group
`W`. If the quotient of `W` by the commutator subgroup of `A` is nilpotent, then `W` is nilpotent.
-/
private theorem nilpotent_of_quotient_commutator {W : Type*} [Group W] [Finite W] (A : Subgroup W)
    [A.Normal] [Group.IsNilpotent A]
    (h : Group.IsNilpotent (W ⧸ (commutator A).map A.subtype)) : Group.IsNilpotent W := by
  refine ((Group.isNilpotent_of_finite_tfae (G := W)).out 3 1).mp fun H hH => ?_
  let A' : Subgroup W := (commutator A).map A.subtype
  have hA'n : A'.Normal := ConjAct.normal_of_characteristic_of_normal
  let π := QuotientGroup.mk' A'
  by_cases hle : A' ≤ H
  · -- `H` corresponds to a maximal subgroup of the quotient
    have hcm : (H.map π).comap π = H := by
      rw [comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hle]
    have hco : IsCoatom (H.map π) := by
      refine ⟨fun ht => hH.1 (by rw [← hcm, ht, comap_top]), fun K hK => ?_⟩
      have h1 : H < K.comap π := by
        rw [← hcm]
        exact (comap_lt_comap_of_surjective (QuotientGroup.mk'_surjective A')).mpr hK
      have h2 := hH.2 _ h1
      rw [← map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective A') K]
      change (K.comap π).map π = ⊤
      rw [h2, ← MonoidHom.range_eq_map]
      exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective A')
    have h3 : (H.map π).Normal :=
      (Group.normalizerCondition_of_isNilpotent (G := W ⧸ A')).normal_of_coatom _ hco
    rw [← hcm]
    exact h3.comap π
  · -- otherwise `H` contains `A`, hence its commutator subgroup
    exfalso
    have hsup : H ⊔ A' = ⊤ := hH.2 _ (lt_of_le_of_ne le_sup_left fun he =>
      hle (by rw [he]; exact le_sup_right))
    have hBt : H.subgroupOf A = ⊤ := by
      refine eq_top_of_sup_commutator (top_unique fun a _ => ?_)
      obtain ⟨x, hx, c, hc, hxc⟩ := mem_sup_of_normal_right.mp (hsup ▸ mem_top (a : W))
      obtain ⟨c', hc', rfl⟩ := hc
      have h1 : a * c'⁻¹ ∈ H.subgroupOf A := by
        rw [mem_subgroupOf]
        change (a : W) * (c' : W)⁻¹ ∈ H
        rw [← hxc]
        change x * (c' : W) * (c' : W)⁻¹ ∈ H
        rwa [mul_inv_cancel_right]
      have h2 := mul_mem (mem_sup_left (T := commutator A) h1) (mem_sup_right hc')
      rwa [inv_mul_cancel_right] at h2
    refine hle ?_
    rintro _ ⟨c, -, rfl⟩
    have h1 : c ∈ H.subgroupOf A := hBt ▸ mem_top c
    exact h1

/-- **A characteristic subgroup of bounded index inside a subgroup of bounded index.** Let `M` be a
finite nilpotent group whose abelianization has order at most `a`, and `C` a subgroup of index at
most `c`. Then `C` contains a subgroup of index at most `c! ^ (c! ^ a)` that every automorphism of
`M` maps into itself. -/
private theorem exists_characteristic_le [Group.IsNilpotent M] (C : Subgroup M) {a c : ℕ}
    (ha : Nat.card (M ⧸ commutator M) ≤ a) (hc : C.index ≤ c) :
    ∃ R : Subgroup M, R ≤ C ∧ (∀ α : MulAut M, ∀ x ∈ R, α x ∈ R) ∧
      R.index ≤ c.factorial ^ c.factorial ^ a := by
  classical
  let H := M →* Equiv.Perm (M ⧸ C)
  have hinj : Function.Injective fun (f : H) (t : M ⧸ commutator M) => f t.out := by
    intro f g h
    refine MonoidHom.eq_of_eqOn_top fun x _ => ?_
    have h1 : Set.EqOn f g (closure (Set.range fun c : M ⧸ commutator M => c.out)) :=
      MonoidHom.eqOn_closure (by rintro _ ⟨t, rfl⟩; exact congrFun h t)
    rw [closure_range_out] at h1
    exact h1 (mem_top x)
  have : Finite H := Finite.of_injective _ hinj
  have := Fintype.ofFinite H
  have hperm : Nat.card (Equiv.Perm (M ⧸ C)) ≤ c.factorial := by
    rw [Nat.card_perm, ← index_eq_card]
    exact Nat.factorial_le hc
  have hH : Nat.card H ≤ c.factorial ^ a := by
    calc Nat.card H ≤ Nat.card (M ⧸ commutator M → Equiv.Perm (M ⧸ C)) :=
          Nat.card_le_card_of_injective _ hinj
      _ = Nat.card (Equiv.Perm (M ⧸ C)) ^ Nat.card (M ⧸ commutator M) := Nat.card_fun
      _ ≤ c.factorial ^ Nat.card (M ⧸ commutator M) := Nat.pow_le_pow_left hperm _
      _ ≤ c.factorial ^ a := Nat.pow_le_pow_right (Nat.factorial_pos c) ha
  refine ⟨⨅ f : H, f.ker, ?_, fun α x hx => ?_, ?_⟩
  · refine (iInf_le _ (MulAction.toPermHom M (M ⧸ C))).trans ?_
    rw [← normalCore_eq_ker]
    exact normalCore_le C
  · rw [mem_iInf] at hx ⊢
    exact fun f => hx (f.comp α.toMonoidHom)
  · refine (index_iInf_le _).trans
      ((Finset.prod_le_pow_card _ _ c.factorial fun f _ => ?_).trans ?_)
    · rw [index_ker]
      exact (Nat.card_le_card_of_injective _ f.range.subtype_injective).trans hperm
    · rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact Nat.pow_le_pow_right (Nat.factorial_pos c) hH

end BoundedMotion

section Group

variable {G : Type*} [Group G] [Finite G]

/-- The bound for the order in `card_le_of_nilpotent`. -/
private def costGroup (m c : ℕ) : ℕ :=
  let i := c.factorial ^ c.factorial ^ (m ^ 4 * c)
  (Finset.range (i * i + 1)).sup cardCommutatorBound * (m ^ 4 * c)

/-- **Bounded motion.** Let `σ` be an automorphism of a finite group `G` with `σ⁴ = 1` and at most
`m` fixed points. Let `M` be the subgroup generated by the elements `x⁻¹ σ²(x)`, and suppose that
`M` is normal, `σ`-stable and nilpotent. If the fixed points of `σ²` in `M` have index at most `c`
in `M`, then `M` has order at most `costGroup m c`. -/
private theorem card_le_of_nilpotent (σ : MulAut G) (hσ4 : ∀ x, σ (σ (σ (σ x))) = x) {m c : ℕ}
    (hm : Nat.card {x : G // σ x = x} ≤ m) (M : Subgroup G) [M.Normal] (hMσ : ∀ x ∈ M, σ x ∈ M)
    (hgen : M = closure {y | ∃ x : G, y = x⁻¹ * σ (σ x)}) [Group.IsNilpotent M]
    (hc : ((fixedSq σ).subgroupOf M).index ≤ c) : Nat.card M ≤ costGroup m c := by
  classical
  have hD : ∀ x : G, x⁻¹ * σ (σ x) ∈ M := fun x => by
    rw [hgen]
    exact subset_closure ⟨x, rfl⟩
  let ρ := restrictAut σ M hMσ
  let C := (fixedSq σ).subgroupOf M
  have hC : ∀ x : M, x ∈ C ↔ ρ (ρ x) = x := fun x =>
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  -- the abelianization is bounded
  have hcomm : ∀ x ∈ commutator M, ρ x ∈ commutator M := fun x hx => by
    have hmap : (commutator M).map ρ.toMonoidHom ≤ commutator M := by
      rw [_root_.commutator_def, map_commutator]
      exact commutator_mono le_top le_top
    exact hmap ⟨x, hx, rfl⟩
  let τ := quotientAut ρ (commutator M) hcomm
  have hτ : ∀ x : M, τ (x : M ⧸ commutator M) = ((ρ x : M) : M ⧸ commutator M) := fun x => rfl
  have habc : ∀ s t : M ⧸ commutator M, s * t = t * s := fun s t => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective s
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective t
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    have h1 : (x * y)⁻¹ * (y * x) = ⁅y⁻¹, x⁻¹⁆ := by
      simp only [commutatorElement_def]
      group
    rw [h1]
    exact commutator_mem_commutator (mem_top _) (mem_top _)
  have hτinv : ∀ t : M ⧸ commutator M, τ (τ t) = t⁻¹ := by
    let I : Subgroup (M ⧸ commutator M) :=
      { carrier := {t | τ (τ t) = t⁻¹}
        mul_mem' := fun {s t} hs ht => by
          change τ (τ (s * t)) = (s * t)⁻¹
          rw [map_mul, map_mul, show τ (τ s) = s⁻¹ from hs, show τ (τ t) = t⁻¹ from ht,
            mul_inv_rev, habc]
        one_mem' := by
          change τ (τ 1) = 1⁻¹
          rw [map_one, map_one, inv_one]
        inv_mem' := fun {t} ht => by
          change τ (τ t⁻¹) = t⁻¹⁻¹
          rw [map_inv, map_inv, show τ (τ t) = t⁻¹ from ht] }
    have hle : M ≤ (I.comap (QuotientGroup.mk' (commutator M))).map M.subtype := by
      conv_lhs => rw [hgen]
      refine (closure_le _).mpr ?_
      rintro _ ⟨x, rfl⟩
      let y : M := ⟨x⁻¹ * σ (σ x), hD x⟩
      refine ⟨y, ?_, rfl⟩
      change τ (τ (y : M ⧸ commutator M)) = (y : M ⧸ commutator M)⁻¹
      rw [hτ, hτ, ← QuotientGroup.mk_inv]
      congr 1
      refine Subtype.ext ?_
      change σ (σ (x⁻¹ * σ (σ x))) = (x⁻¹ * σ (σ x))⁻¹
      rw [map_mul, map_mul, map_inv, map_inv, hσ4, mul_inv_rev, inv_inv]
    intro t
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective t
    obtain ⟨y, hy, he⟩ := hle x.2
    have hyx : y = x := Subtype.ext he
    rw [hyx] at hy
    exact hy
  have hτ4 : ∀ t, τ (τ (τ (τ t))) = t := fun t => by rw [hτinv, hτinv, inv_inv]
  have hτm : Nat.card {t : M ⧸ commutator M // τ t = t} ≤ m := by
    exact (card_fixed_quotient_le ρ (commutator M) hcomm).trans
      ((card_fixed_restrict_le σ M hMσ).trans hm)
  have hAb : Nat.card (M ⧸ commutator M) ≤ m ^ 4 * c := by
    have : IsMulCommutative (⊤ : Subgroup (M ⧸ commutator M)) :=
      ⟨⟨fun s t => Subtype.ext (habc s t)⟩⟩
    have h1 := card_torsion_le τ hτ4 hτm ⊤ (fun _ _ => mem_top _) 1
    let Cb := C.map (QuotientGroup.mk' (commutator M))
    have h2 : Nat.card Cb ≤ m ^ 4 := by
      refine (Nat.card_le_card_of_injective (fun t : Cb => (⟨⟨t.1, mem_top _⟩, ?_⟩ :
        (powMonoidHom (2 ^ 1) : (⊤ : Subgroup (M ⧸ commutator M)) →* _).ker)) fun s t h => ?_).trans
          (by simpa using h1)
      · obtain ⟨_, x, hx, rfl⟩ := t
        rw [MonoidHom.mem_ker, powMonoidHom_apply]
        refine Subtype.ext ?_
        have h3 := hτinv (x : M ⧸ commutator M)
        rw [hτ, hτ, (hC x).1 hx] at h3
        change ((x : M ⧸ commutator M)) ^ (2 ^ 1) = 1
        rw [pow_one, sq]
        nth_rewrite 2 [h3]
        exact mul_inv_cancel _
      · have h3 := congrArg (fun u : (powMonoidHom (2 ^ 1) :
          (⊤ : Subgroup (M ⧸ commutator M)) →* _).ker => ((u : (⊤ : Subgroup (M ⧸ commutator M))) :
            M ⧸ commutator M)) h
        exact Subtype.ext h3
    have h3 : Cb.index ≤ c := by
      refine le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite) ?_) hc
      exact index_map_dvd C (QuotientGroup.mk'_surjective _)
    rw [← Subgroup.card_mul_index Cb]
    exact Nat.mul_le_mul h2 h3
  -- a characteristic subgroup fixed by the square is central
  obtain ⟨R, hRC, hRα, hRi⟩ := exists_characteristic_le C hAb hc
  have hRcent : R ≤ center M := fun r hr => by
    have h1 : M ≤ centralizer {(r : G)} := by
      conv_lhs => rw [hgen]
      refine (closure_le _).mpr ?_
      rintro _ ⟨x, rfl⟩
      have h2 : ∀ y : G, σ (σ (y * r * y⁻¹)) = y * r * y⁻¹ := fun y =>
        congrArg Subtype.val ((hC _).1 (hRC (hRα (MulAut.conjNormal y) r hr)))
      have h3 := h2 x
      have h4 : σ (σ (r : G)) = r := by simpa using h2 1
      rw [map_mul, map_mul, map_mul, map_mul, h4, map_inv, map_inv] at h3
      refine mem_centralizer_singleton_iff.mpr ?_
      change x⁻¹ * σ (σ x) * r = r * (x⁻¹ * σ (σ x))
      calc x⁻¹ * σ (σ x) * r = x⁻¹ * (σ (σ x) * r * (σ (σ x))⁻¹) * σ (σ x) := by group
        _ = r * (x⁻¹ * σ (σ x)) := by rw [h3]; group
    rw [mem_center_iff]
    exact fun y => Subtype.ext (mem_centralizer_singleton_iff.mp (h1 y.2))
  -- Schur's theorem
  set i := c.factorial ^ c.factorial ^ (m ^ 4 * c)
  have hset : Nat.card (commutatorSet M) ≤ i * i := by
    have hsurj : Function.Surjective fun p : (M ⧸ R) × (M ⧸ R) =>
        (⟨⁅p.1.out, p.2.out⁆, ⟨_, _, rfl⟩⟩ : commutatorSet M) := by
      rintro ⟨_, x, y, rfl⟩
      refine ⟨((x : M ⧸ R), (y : M ⧸ R)), Subtype.ext ?_⟩
      have key : ∀ x : M, ∃ z ∈ center M, Quotient.out (x : M ⧸ R) = x * z := fun x =>
        ⟨x⁻¹ * Quotient.out (x : M ⧸ R), hRcent (QuotientGroup.eq.mp
          (QuotientGroup.out_eq' (x : M ⧸ R)).symm), by rw [mul_inv_cancel_left]⟩
      obtain ⟨z, hz, h1⟩ := key x
      obtain ⟨w, hw, h2⟩ := key y
      change ⁅Quotient.out (x : M ⧸ R), Quotient.out (y : M ⧸ R)⁆ = ⁅x, y⁆
      rw [h1, h2]
      have hz' := mem_center_iff.mp hz
      have hw' := mem_center_iff.mp hw
      calc ⁅x * z, y * w⁆ = x * (z * (y * w)) * (x * z)⁻¹ * (y * w)⁻¹ := by
            simp only [commutatorElement_def]; group
        _ = x * (y * w * z) * (x * z)⁻¹ * (y * w)⁻¹ := by rw [hz' (y * w)]
        _ = x * y * w * x⁻¹ * (y * w)⁻¹ := by group
        _ = x * y * (x⁻¹ * w) * (y * w)⁻¹ := by rw [hw' x⁻¹]; group
        _ = ⁅x, y⁆ := by simp only [commutatorElement_def]; group
    calc Nat.card (commutatorSet M) ≤ Nat.card ((M ⧸ R) × (M ⧸ R)) :=
          Nat.card_le_card_of_surjective _ hsurj
      _ = R.index * R.index := by rw [Nat.card_prod, ← index_eq_card]
      _ ≤ i * i := Nat.mul_le_mul hRi hRi
  have hSchur : Nat.card (commutator M) ≤
      (Finset.range (i * i + 1)).sup cardCommutatorBound :=
    (card_commutator_le_of_finite_commutatorSet M).trans
      (Finset.le_sup (f := cardCommutatorBound) (Finset.mem_range.mpr (Nat.lt_succ_of_le hset)))
  rw [← Subgroup.card_mul_index (commutator M), index_eq_card]
  exact Nat.mul_le_mul hSchur hAb

end Group

section Sylow

/-- **An index bound from Sylow subgroups.** Let `C` be a subgroup of a finite group `N`, and let
`B > 0`. If for every prime `p` some Sylow `p`-subgroup `P` satisfies `|P : C ∩ P| ≤ B`, then `|N
: C| ≤ B ^ B`. -/
private theorem index_le_of_sylow {N : Type*} [Group N] [Finite N] (C : Subgroup N) {B : ℕ}
    (hB : 0 < B)
    (h : ∀ (p : ℕ) [Fact p.Prime], ∃ P : Sylow p N, (C.subgroupOf P).index ≤ B) :
    C.index ≤ B ^ B := by
  have hC0 : C.index ≠ 0 := index_ne_zero_of_finite
  have key : ∀ p ∈ C.index.primeFactors, p ^ C.index.factorization p ≤ B := by
    intro p hp
    have hpp : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    obtain ⟨P, hP⟩ := h p
    refine le_trans ?_ hP
    have hi0 : (C.subgroupOf P).index ≠ 0 := index_ne_zero_of_finite
    refine Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) ?_
    refine ((hpp.out.pow_dvd_iff_le_factorization hi0).mpr ?_)
    -- compare the exponents of `p` in the orders
    have e1 := congrArg (fun n => n.factorization p) (Subgroup.card_mul_index C)
    have e2 := congrArg (fun n => n.factorization p) (Subgroup.card_mul_index (C.subgroupOf P))
    rw [Nat.factorization_mul Nat.card_pos.ne' hC0, Finsupp.add_apply] at e1
    rw [Nat.factorization_mul Nat.card_pos.ne' hi0, Finsupp.add_apply] at e2
    have e3 : (Nat.card P).factorization p = (Nat.card N).factorization p := by
      rw [P.card_eq_multiplicity, Nat.factorization_pow, Finsupp.smul_apply,
        hpp.out.factorization_self, smul_eq_mul, mul_one]
    have e4 : (Nat.card (C.subgroupOf P)).factorization p ≤ (Nat.card C).factorization p := by
      refine (Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').mpr ?_ p
      have h1 : Nat.card (C.subgroupOf P) =
          Nat.card ((C.subgroupOf P).map (P : Subgroup N).subtype) :=
        Nat.card_congr ((C.subgroupOf P).equivMapOfInjective _
          (P : Subgroup N).subtype_injective).toEquiv
      rw [h1]
      refine card_dvd_of_le ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    omega
  have hle : C.index.primeFactors ⊆ Finset.Icc 1 B := fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactors hp
    refine Finset.mem_Icc.mpr ⟨hpp.one_lt.le, le_trans ?_ (key p hp)⟩
    refine Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ?_) p
    exact hpp.factorization_pos_of_dvd hC0 (Nat.dvd_of_mem_primeFactors hp)
  calc C.index = ∏ p ∈ C.index.primeFactors, p ^ C.index.factorization p :=
        (Nat.prod_factorization_pow_eq_self hC0).symm
    _ ≤ B ^ C.index.primeFactors.card := Finset.prod_le_pow_card _ _ _ key
    _ ≤ B ^ B := Nat.pow_le_pow_right hB (by simpa using Finset.card_le_card hle)

end Sylow

section Step

variable {G : Type*} [Group G] [Finite G]

/-- The index bound for one prime in `sylow_index_le`. -/
private def costPrime (m : ℕ) : ℕ := max (cost m) (costTwo m)

/-- **The bound on a Sylow subgroup.** Let `σ` be an automorphism of a finite group `G` with
`σ⁴ = 1` and at most `m` fixed points. Let `A` and `D` be `σ`-stable normal subgroups with `A`
abelian and `γ_{n+1}(D) ≤ A`. Let `C` be a subgroup of `D` that contains every `x ∈ D` with
`x⁻¹ σ²(x) ∈ fittingSubgroup G`. For every prime `p`, some Sylow `p`-subgroup `P` of `D` satisfies
`|P : C ∩ P| ≤ costPrime m`. -/
private theorem sylow_index_le (σ : MulAut G) (hσ4 : ∀ x, σ (σ (σ (σ x))) = x) {m : ℕ}
    (hm : Nat.card {x : G // σ x = x} ≤ m) (A : Subgroup G) [hAn : A.Normal] [IsMulCommutative A]
    (hAσ : ∀ x ∈ A, σ x ∈ A) (D : Subgroup G) [hDn : D.Normal] (hDσ : ∀ x ∈ D, σ x ∈ D) {n : ℕ}
    (hn : D.lowerCentralSeries n ≤ A) (C : Subgroup D)
    (hC : ∀ d : D, (d : G)⁻¹ * σ (σ d) ∈ fittingSubgroup G → d ∈ C) (p : ℕ) [hp : Fact p.Prime] :
    ∃ P : Sylow p D, (C.subgroupOf P).index ≤ costPrime m := by
  classical
  -- the normal Sylow `p`-subgroup of `D` modulo `A`
  let π := QuotientGroup.mk' A
  let Db : Subgroup (G ⧸ A) := D.map π
  have hDbn : Db.Normal := hDn.map π (QuotientGroup.mk'_surjective A)
  have hDbnil : Group.IsNilpotent Db := by
    refine (isNilpotent_iff_lowerCentralSeries Db).mpr ⟨n, ?_⟩
    rw [← map_lowerCentralSeries, eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact (QuotientGroup.eq_one_iff x).mpr (hn hx)
  let Sb : Sylow p Db := Classical.arbitrary _
  have hSbn : (Sb : Subgroup Db).Normal :=
    Sb.normal_of_normalizerCondition Group.normalizerCondition_of_isNilpotent
  have hSbc : (Sb : Subgroup Db).Characteristic := Sb.characteristic_of_normal hSbn
  let S₀ : Subgroup (G ⧸ A) := (Sb : Subgroup Db).map Db.subtype
  have hS₀n : S₀.Normal := ConjAct.normal_of_characteristic_of_normal
  have hS₀p : IsPGroup p S₀ := Sb.isPGroup.map Db.subtype
  have hS₀ : ∀ x ∈ Db, (∃ k : ℕ, x ^ p ^ k = 1) → x ∈ S₀ := by
    rintro x hx ⟨k, hk⟩
    have h1 : IsPGroup p (zpowers (⟨x, hx⟩ : Db)) := by
      rintro ⟨_, i, rfl⟩
      refine ⟨k, Subtype.ext (Subtype.ext ?_)⟩
      change (x ^ i) ^ p ^ k = 1
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hk, one_zpow]
    obtain ⟨P', hP'⟩ := h1.exists_le_sylow
    let _ : Unique (Sylow p Db) := Sb.unique_of_normal hSbn
    have h2 : Subsingleton (Sylow p Db) := inferInstance
    have h3 := hP' (mem_zpowers (⟨x, hx⟩ : Db))
    rw [Subsingleton.elim P' Sb] at h3
    exact ⟨_, h3, rfl⟩
  let S : Subgroup G := S₀.comap π
  have hSn : S.Normal := hS₀n.comap π
  have hAS : A ≤ S := fun a ha => by
    change π a ∈ S₀
    have h1 : π a = 1 := (QuotientGroup.eq_one_iff a).mpr ha
    rw [h1]
    exact one_mem _
  have hSp : ∀ x ∈ S, ∃ k : ℕ, x ^ p ^ k ∈ A := fun x hx => by
    obtain ⟨k, hk⟩ := hS₀p ⟨π x, hx⟩
    refine ⟨k, (QuotientGroup.eq_one_iff _).mp ?_⟩
    exact congrArg Subtype.val hk
  have hSmem : ∀ x ∈ D, (∃ k : ℕ, x ^ p ^ k ∈ A) → x ∈ S := by
    rintro x hx ⟨k, hk⟩
    refine hS₀ (π x) ⟨x, hx, rfl⟩ ⟨k, ?_⟩
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hk
  have hSσ : ∀ x ∈ S, σ x ∈ S := fun x hx => by
    obtain ⟨⟨_, d, hd, rfl⟩, hdS, hdx⟩ := id hx
    -- `x` agrees with an element of `D` modulo `A`
    have h1 : d⁻¹ * x ∈ A := QuotientGroup.eq.mp hdx
    obtain ⟨k, hk⟩ := hSp d (by change π d ∈ S₀; exact ⟨_, hdS, rfl⟩)
    have h2 : σ d ∈ S := hSmem _ (hDσ d hd) ⟨k, by rw [← map_pow]; exact hAσ _ hk⟩
    have h3 := mul_mem h2 (hAS (hAσ _ h1))
    rwa [← map_mul, mul_inv_cancel_left] at h3
  -- the action on the part of `A` of order coprime to `p`
  obtain ⟨F, hF, hFi⟩ := exists_index_le (Q := S) (V := Additive (coprimePart A p)) (q := p)
    (fun s => by
      obtain ⟨k, hk⟩ := hSp s s.2
      refine ⟨k, smul_eq_self ?_⟩
      rw [SubmonoidClass.coe_pow]
      exact hk)
    card_coprimePart_coprime (restrictAut σ S hSσ) (fun s => Subtype.ext (hσ4 s))
    (coprimeMap p σ hAσ) (coprimeMap_four hσ4 hAσ) (coprimeMap_smul hAσ hSσ)
    ((card_fixed_restrict_le σ S hSσ).trans hm) ((card_fixed_coprimeMap_le σ hAσ).trans hm)
  -- transport the bound to a Sylow subgroup of `D`
  let P : Sylow p D := Classical.arbitrary _
  have hPS : ∀ x : P, ((x : D) : G) ∈ S := fun x => by
    obtain ⟨k, hk⟩ := P.isPGroup x
    refine hSmem _ (x : D).2 ⟨k, ?_⟩
    have h1 := congrArg (fun y : P => ((y : D) : G)) hk
    have h2 : ((x : D) : G) ^ p ^ k = 1 := h1
    rw [h2]
    exact one_mem _
  let g : P →* S := (D.subtype.comp (P : Subgroup D).subtype).codRestrict S hPS
  refine ⟨P, ?_⟩
  have hle : F.comap g ≤ C.subgroupOf P := fun x hx =>
    hC _ (mem_fittingSubgroup_of_smul hSp ((hF (g x)).1 hx))
  calc (C.subgroupOf P).index ≤ (F.comap g).index :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite) (index_dvd_of_le hle)
    _ = F.relIndex g.range := index_comap F g
    _ ≤ F.index := by
        refine (relIndex_le_of_le_right le_top ?_).trans (relIndex_top_right _).le
        rw [relIndex_top_right]
        exact index_ne_zero_of_finite
    _ ≤ costPrime m := hFi

/-- For `m > 0`, the bound `costPrime m` is positive. -/
private theorem costPrime_pos {m : ℕ} (hm : 0 < m) : 0 < costPrime m := by
  refine lt_of_lt_of_le ?_ (le_max_left _ _)
  unfold cost
  exact Nat.mul_pos (Nat.factorial_pos _) (Nat.mul_pos hm (Nat.pow_pos (Nat.pow_pos hm)))

/-- The factor of the index in `lift_reduction`, for an automorphism with at most `m` fixed points.
-/
@[no_expose] def costStep (m : ℕ) : ℕ := costGroup m (costPrime m ^ costPrime m)

/-- **One step of the reduction.** Let `σ` be an automorphism of a finite group `G` with `σ⁴ = 1`
and at most `m` fixed points, and let `A` be a `σ`-stable abelian normal subgroup such that
`γ_{n+1}(disp σ ⊤) ≤ A`. Then for some `σ`-stable subgroup `H` of index at most `costStep m`, the
subgroup `disp σ H` lies in the Fitting subgroup of `G`. -/
private theorem reduction_step (σ : MulAut G) (hσ4 : ∀ x, σ (σ (σ (σ x))) = x) {m : ℕ}
    (hm : Nat.card {x : G // σ x = x} ≤ m) (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (hAσ : ∀ x ∈ A, σ x ∈ A) {n : ℕ} (hn : (disp σ ⊤).lowerCentralSeries n ≤ A) :
    ∃ H : Subgroup G, H.index ≤ costStep m ∧ (∀ x ∈ H, σ x ∈ H) ∧ disp σ H ≤ fittingSubgroup G := by
  have hm0 : 0 < m :=
    lt_of_lt_of_le (Nat.card_pos_iff.mpr ⟨⟨⟨1, map_one σ⟩⟩, inferInstance⟩) hm
  let F : Subgroup G := fittingSubgroup G
  have hFn : F.Normal := fittingSubgroup_normal
  have hTσ : ∀ x ∈ F, σ x ∈ F := fun x hx => map_mem_fittingSubgroup σ hx
  have hAT : A ≤ F := le_fittingSubgroup A
  have hDσ : ∀ x ∈ disp σ ⊤, σ x ∈ disp σ ⊤ := fun x hx => map_mem_disp (fun _ _ => mem_top _) hx
  let τ := quotientAut σ (F) hTσ
  have hτ : ∀ x : G, τ (x : G ⧸ F) = ((σ x : G) : G ⧸ F) := fun x => rfl
  let π := QuotientGroup.mk' (F)
  have hmem : ∀ x : G, (x : G ⧸ F) ∈ fixedSq τ ↔ x⁻¹ * σ (σ x) ∈ F := fun x => by
    rw [mem_fixedSq, hτ, hτ, eq_comm, QuotientGroup.eq]
  let C : Subgroup (disp σ ⊤) := ((fixedSq τ).comap π).subgroupOf (disp σ ⊤)
  have hCi : C.index ≤ costPrime m ^ costPrime m :=
    index_le_of_sylow C (costPrime_pos hm0) fun p _ =>
      sylow_index_le σ hσ4 hm A hAσ (disp σ ⊤) hDσ hn C (fun d hd => (hmem d).2 hd) p
  -- the image of the displacement subgroup is bounded
  let M : Subgroup (G ⧸ F) := (disp σ ⊤).map π
  have hMn : M.Normal := (disp_normal σ).map π (QuotientGroup.mk'_surjective _)
  have hMgen : M = closure {y | ∃ x : G ⧸ F, y = x⁻¹ * τ (τ x)} := by
    change (disp σ ⊤).map π = _
    rw [disp, MonoidHom.map_closure]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨x, -, rfl⟩, rfl⟩
      exact ⟨(x : G ⧸ F), rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      exact ⟨_, ⟨x, mem_top _, rfl⟩, rfl⟩
  have hMτ : ∀ x ∈ M, τ x ∈ M := by
    rintro _ ⟨d, hd, rfl⟩
    exact ⟨σ d, hDσ d hd, rfl⟩
  have hMnil : Group.IsNilpotent M := (isNilpotent_iff_lowerCentralSeries M).mpr ⟨n, by
    rw [← map_lowerCentralSeries, eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact (QuotientGroup.eq_one_iff x).mpr (hAT (hn hx))⟩
  have hMc : ((fixedSq τ).subgroupOf M).index ≤ costPrime m ^ costPrime m := by
    let g : disp σ ⊤ →* M :=
      (π.comp (disp σ ⊤).subtype).codRestrict M fun d => ⟨d, d.2, rfl⟩
    have hg : Function.Surjective g := by
      rintro ⟨_, d, hd, rfl⟩
      exact ⟨⟨d, hd⟩, rfl⟩
    have h1 : ((fixedSq τ).subgroupOf M).comap g = C := rfl
    rw [← index_comap_of_surjective _ hg, h1]
    exact hCi
  have hMcard : Nat.card M ≤ costStep m := card_le_of_nilpotent τ
    (fun x => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      rw [hτ, hτ, hτ, hτ, hσ4]) ((card_fixed_quotient_le σ (F) hTσ).trans hm) M hMτ hMgen hMc
  refine ⟨(fixedSq τ).comap π, ?_, fun x hx => ?_, ?_⟩
  · rw [index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]
    have h1 := card_le_card_mul_fixed (τ * τ) (Set.univ : Set (G ⧸ F)) (M : Set (G ⧸ F))
      fun c _ => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
        exact ⟨_, mem_disp (mem_top x), rfl⟩
    rw [Nat.card_univ] at h1
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.card_pos (α := fixedSq τ))
    rw [Subgroup.card_mul_index, mul_comm]
    exact h1.trans (Nat.mul_le_mul_right _ hMcard)
  · have h1 := hTσ _ ((hmem x).1 hx)
    rw [map_mul, map_inv] at h1
    exact (hmem (σ x)).2 h1
  · refine (closure_le _).mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (hmem x).1 hx

/-- **Hall's criterion for a subgroup.** Let `A` be a nilpotent normal subgroup of a finite group
and `W` a subgroup that contains `A`. If the image of `W` modulo `[A, A]` is nilpotent, then `W` is
nilpotent. -/
private theorem nilpotent_of_map_commutator (A : Subgroup G) [A.Normal] [Group.IsNilpotent A]
    {W : Subgroup G} (hAW : A ≤ W)
    (hW : Group.IsNilpotent (W.map (QuotientGroup.mk' ⁅A, A⁆))) : Group.IsNilpotent W := by
  have hAn : Group.IsNilpotent (A.subgroupOf W) :=
    Group.nilpotent_of_mulEquiv (subgroupOfEquivOfLe hAW).symm
  refine nilpotent_of_quotient_commutator (A.subgroupOf W) ?_
  obtain ⟨n, hn⟩ := (isNilpotent_iff_lowerCentralSeries _).mp hW
  -- the `n`-th term of the lower central series of `W` lies in the commutator subgroup of `A`
  have h1 : W.lowerCentralSeries n ≤ ⁅A, A⁆ := fun x hx => by
    have h2 : QuotientGroup.mk' ⁅A, A⁆ x ∈
        (W.lowerCentralSeries n).map (QuotientGroup.mk' ⁅A, A⁆) := ⟨x, hx, rfl⟩
    rw [map_lowerCentralSeries, hn, mem_bot] at h2
    exact (QuotientGroup.eq_one_iff x).mp h2
  have h2 : ((commutator (A.subgroupOf W)).map (A.subgroupOf W).subtype).map W.subtype =
      ⁅A, A⁆ := by
    rw [_root_.commutator_def, map_commutator, ← MonoidHom.range_eq_map, range_subtype,
      map_commutator, map_subgroupOf_eq_of_le hAW]
  rw [← Group.isNilpotent_top, isNilpotent_iff_lowerCentralSeries]
  refine ⟨n, ?_⟩
  rw [eq_bot_iff]
  have h3 : (⊤ : Subgroup (W ⧸ (commutator (A.subgroupOf W)).map (A.subgroupOf W).subtype)) =
      (⊤ : Subgroup W).map (QuotientGroup.mk' _) :=
    ((MonoidHom.range_eq_map _).symm.trans (MonoidHom.range_eq_top.mpr
      (QuotientGroup.mk'_surjective _))).symm
  rw [h3, ← map_lowerCentralSeries]
  rintro _ ⟨x, hx, rfl⟩
  refine mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr ?_)
  have h4 : (x : G) ∈ W.lowerCentralSeries n := by
    have h5 : ((⊤ : Subgroup W).lowerCentralSeries n).map W.subtype = W.lowerCentralSeries n := by
      rw [map_lowerCentralSeries, ← MonoidHom.range_eq_map, range_subtype]
    exact h5 ▸ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, he⟩ := h2.symm ▸ h1 h4
  exact (Subtype.ext he : y = x) ▸ hy

omit [Finite G] in
/-- A normal subgroup is commutative modulo its commutator subgroup, by Mathlib's
`Subgroup.commutator_self_eq_bot_iff` and `Subgroup.map_commutator`. -/
theorem isMulCommutative_map_mk (A : Subgroup G) [A.Normal] :
    IsMulCommutative (A.map (QuotientGroup.mk' ⁅A, A⁆)) := by
  rw [← commutator_self_eq_bot_iff, ← map_commutator, Subgroup.map_eq_bot_iff,
    QuotientGroup.ker_mk']

/-- **The Fitting subgroup of a quotient.** If `A` is a nilpotent normal subgroup of the finite
group `G`, the preimage in `G` of the Fitting subgroup of `G / [A, A]` lies in that of `G`. -/
theorem comap_fittingSubgroup_le (A : Subgroup G) [hAn : A.Normal] [Group.IsNilpotent A] :
    (fittingSubgroup (G ⧸ ⁅A, A⁆)).comap (QuotientGroup.mk' ⁅A, A⁆) ≤ fittingSubgroup G := by
  let π := QuotientGroup.mk' ⁅A, A⁆
  let W : Subgroup G := (fittingSubgroup (G ⧸ ⁅A, A⁆)).comap π
  have hWn : W.Normal := fittingSubgroup_normal.comap π
  have hAbn : (A.map π).Normal := hAn.map π (QuotientGroup.mk'_surjective _)
  have hAbc : IsMulCommutative (A.map π) := isMulCommutative_map_mk A
  have hAW : A ≤ W := map_le_iff_le_comap.mp (le_fittingSubgroup (A.map π))
  have hWnil : Group.IsNilpotent W := nilpotent_of_map_commutator A hAW
    (Group.nilpotent_of_mulEquiv (subgroupOfEquivOfLe (map_comap_le π _)))
  exact le_fittingSubgroup W

/-- **One step of the reduction, nilpotent case.** Let `σ` be an automorphism of a finite group `G`
with `σ⁴ = 1` and at most `m` fixed points, and let `A` be a `σ`-stable nilpotent normal subgroup
such that `γ_{n+1}(disp σ ⊤) ≤ A`. Then for some `σ`-stable subgroup `H` of index at most
`costStep m`, the subgroup `disp σ H` lies in the Fitting subgroup of `G`. -/
private theorem reduction_step_nilpotent (σ : MulAut G) (hσ4 : ∀ x, σ (σ (σ (σ x))) = x) {m : ℕ}
    (hm : Nat.card {x : G // σ x = x} ≤ m) (A : Subgroup G) [hAn : A.Normal]
    [hAnil : Group.IsNilpotent A] (hAσ : ∀ x ∈ A, σ x ∈ A) {n : ℕ}
    (hn : (disp σ ⊤).lowerCentralSeries n ≤ A) :
    ∃ H : Subgroup G, H.index ≤ costStep m ∧ (∀ x ∈ H, σ x ∈ H) ∧ disp σ H ≤ fittingSubgroup G := by
  let K : Subgroup G := ⁅A, A⁆
  have hKn : K.Normal := commutator_normal A A
  have hKσ : ∀ x ∈ K, σ x ∈ K := map_mem_commutator hAσ
  let π := QuotientGroup.mk' K
  let τ := quotientAut σ K hKσ
  have hτ : ∀ x : G, τ (x : G ⧸ K) = ((σ x : G) : G ⧸ K) := fun x => rfl
  let Ab : Subgroup (G ⧸ K) := A.map π
  have hAbn : Ab.Normal := hAn.map π (QuotientGroup.mk'_surjective K)
  have hAbc : IsMulCommutative Ab := isMulCommutative_map_mk A
  obtain ⟨Hb, h1, h2, h3⟩ := reduction_step τ
    (fun x => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      rw [hτ, hτ, hτ, hτ, hσ4]) ((card_fixed_quotient_le σ K hKσ).trans hm) Ab
    (by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨σ a, hAσ a ha, rfl⟩) (n := n) (by
      have h4 : disp τ ⊤ ≤ (disp σ ⊤).map π := by
        refine (closure_le _).mpr ?_
        rintro _ ⟨x, -, rfl⟩
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
        exact ⟨_, mem_disp (mem_top x), rfl⟩
      refine (lowerCentralSeries_mono n h4).trans ?_
      change ((disp σ ⊤).map π).lowerCentralSeries n ≤ Ab
      rw [← map_lowerCentralSeries]
      exact map_mono hn)
  refine ⟨Hb.comap π, ?_, fun x hx => h2 _ hx, ?_⟩
  · rw [index_comap_of_surjective _ (QuotientGroup.mk'_surjective K)]
    exact h1
  · refine le_trans ?_ (comap_fittingSubgroup_le A)
    refine (closure_le _).mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    exact h3 (mem_disp (x := (x : G ⧸ K)) hx)

/-- **Lifting the reduction.** Let `σ` be an automorphism of a finite group `G` with `σ⁴ = 1` and at
most `m` fixed points, and let `A` be a `σ`-stable nilpotent normal subgroup. If `G / A` has a
stable subgroup of index at most `b` whose displacement subgroup is nilpotent, then `G` has a
`σ`-stable subgroup of index at most `costStep m * b` whose displacement subgroup is nilpotent. -/
theorem lift_reduction (σ : MulAut G) (hσ4 : ∀ x, σ (σ (σ (σ x))) = x) {m b : ℕ}
    (hm : Nat.card {x : G // σ x = x} ≤ m) (A : Subgroup G) [hAn : A.Normal]
    [hAnil : Group.IsNilpotent A] (hAσ : ∀ x ∈ A, σ x ∈ A)
    (h : ∃ Hb : Subgroup (G ⧸ A), Hb.index ≤ b ∧ (∀ x ∈ Hb, quotientAut σ A hAσ x ∈ Hb) ∧
      Group.IsNilpotent (disp (quotientAut σ A hAσ) Hb)) :
    ∃ H : Subgroup G, H.index ≤ costStep m * b ∧ (∀ x ∈ H, σ x ∈ H) ∧
      Group.IsNilpotent (disp σ H) := by
  obtain ⟨Hb, hHb, hHbτ, hHbn⟩ := h
  let H₁ : Subgroup G := Hb.comap (QuotientGroup.mk' A)
  have hH₁σ : ∀ x ∈ H₁, σ x ∈ H₁ := fun x hx => hHbτ _ hx
  have hAH : A ≤ H₁ := fun a ha => by
    change (a : G ⧸ A) ∈ Hb
    rw [(QuotientGroup.eq_one_iff a).mpr ha]
    exact one_mem _
  let ρ := restrictAut σ H₁ hH₁σ
  have hρ : ∀ x : H₁, (ρ x : G) = σ x := fun x => rfl
  let A₁ : Subgroup H₁ := A.subgroupOf H₁
  have hA₁ : Group.IsNilpotent A₁ :=
    Group.nilpotent_of_mulEquiv (subgroupOfEquivOfLe hAH).symm
  obtain ⟨n, hn⟩ := (isNilpotent_iff_lowerCentralSeries _).mp hHbn
  have hn₁ : (disp ρ ⊤).lowerCentralSeries n ≤ A₁ := fun x hx => by
    let q : H₁ →* G ⧸ A := (QuotientGroup.mk' A).comp H₁.subtype
    have h1 : (disp ρ ⊤).map q ≤ disp (quotientAut σ A hAσ) Hb := by
      rw [map_le_iff_le_comap]
      refine (closure_le _).mpr ?_
      rintro _ ⟨y, -, rfl⟩
      exact mem_disp (x := ((y : G) : G ⧸ A)) y.2
    have h2 : q x ∈ ((disp ρ ⊤).lowerCentralSeries n).map q := ⟨x, hx, rfl⟩
    rw [map_lowerCentralSeries] at h2
    have h3 : q x ∈ (disp (quotientAut σ A hAσ) Hb).lowerCentralSeries n :=
      lowerCentralSeries_mono n h1 h2
    rw [hn, mem_bot] at h3
    exact (QuotientGroup.eq_one_iff (x : G)).mp h3
  obtain ⟨H₂, hH₂, hH₂ρ, hH₂n⟩ := reduction_step_nilpotent ρ (fun x => Subtype.ext (hσ4 x))
    ((card_fixed_restrict_le σ H₁ hH₁σ).trans hm)
    A₁ (fun x hx => hAσ _ hx) hn₁
  refine ⟨H₂.map H₁.subtype, ?_, ?_, ?_⟩
  · rw [index_map_subtype, index_comap_of_surjective _ (QuotientGroup.mk'_surjective A)]
    exact Nat.mul_le_mul hH₂ hHb
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨ρ x, hH₂ρ x hx, rfl⟩
  · rw [disp_map_subtype σ H₁ ρ hρ H₂]
    exact Group.nilpotent_of_mulEquiv
      (_h := Group.nilpotent_of_mulEquiv (subgroupOfEquivOfLe hH₂n))
      ((disp ρ H₂).equivMapOfInjective H₁.subtype H₁.subtype_injective)

end Step

end MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.NilpotentReduction
