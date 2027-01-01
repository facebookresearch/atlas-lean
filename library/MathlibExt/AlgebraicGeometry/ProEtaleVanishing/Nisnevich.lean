/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.PullbackPoints
public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.NisnevichNbhd
public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.MVSquare

/-!
# Nisnevich neighbourhoods

An étale neighbourhood with trivial residue field extension of a maximal point of the complement of
an open subset can be shrunk so that its off-diagonal points lie over the open subset.
-/

set_option backward.isDefEq.respectTransparency.types false

@[expose] public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme Abelian
open TopologicalSpace

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

section Algebra

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

-- Over an unramified prime, elements of the prime are multiples of the extended ideal after
-- multiplying by an element outside the prime.
theorem exists_mul_mem_map_of_mem [Algebra.Etale R B] (P : Ideal B) [P.IsPrime] {c : B}
    (hc : c ∈ P) : ∃ t : B, t ∉ P ∧ t * c ∈ (P.under R).map (algebraMap R B) := by
  have : P.LiesOver (P.under R) := ⟨rfl⟩
  let _ := Localization.AtPrime.algebraOfLiesOver (P.under R) P
  have : Algebra.IsUnramifiedAt R P := Algebra.FormallyUnramified.comp _ B _
  have h1 := Algebra.IsUnramifiedAt.map_eq R (P.under R) P
  have h2 : algebraMap B (Localization.AtPrime P) c ∈ IsLocalRing.maximalIdeal _ := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hc
  rw [← h1, IsScalarTower.algebraMap_eq R B (Localization.AtPrime P), ← Ideal.map_map,
    IsLocalization.mem_map_algebraMap_iff P.primeCompl] at h2
  obtain ⟨⟨⟨i, hi⟩, ⟨t, ht⟩⟩, he⟩ := h2
  rw [← map_mul, IsLocalization.eq_iff_exists P.primeCompl] at he
  obtain ⟨⟨t', ht'⟩, he⟩ := he
  refine ⟨t' * t, P.primeCompl.mul_mem ht' ht, ?_⟩
  have h3 : t' * t * c = t' * i := by
    change t' * (c * t) = t' * i at he
    rw [← he]
    ring
  rw [h3]
  exact Ideal.mul_mem_left _ _ hi

-- **Spreading out a trivial residue field extension.**
theorem exists_sub_mem_map_of_etale [Algebra.Etale R B] (P : Ideal B) [P.IsPrime]
    (hgen : ∀ b : B, ∃ a s : R, algebraMap R B s ∉ P ∧ algebraMap R B s * b - algebraMap R B a ∈
      P) :
    ∃ (f : R) (h : B), algebraMap R B f ∉ P ∧ h ∉ P ∧ ∀ b : B, ∃ (a : R) (n N : ℕ),
      h ^ N * (algebraMap R B f ^ n * b - algebraMap R B a) ∈ (P.under R).map (algebraMap R B) := by
  classical
  obtain ⟨gens, hgens⟩ := Algebra.FiniteType.out (R := R) (A := B)
  choose a sR hsR hc using hgen
  choose t ht htc using fun b : B ↦ exists_mul_mem_map_of_mem (R := R) P (hc b)
  let J := (P.under R).map (algebraMap R B)
  let f : R := ∏ b ∈ gens, sR b
  let h : B := ∏ b ∈ gens, t b
  have hfP : algebraMap R B f ∉ P := by
    rw [map_prod]
    exact Ideal.IsPrime.prod_mem_iff.not.2 (by push Not; exact fun b _ ↦ hsR b)
  have hhP : h ∉ P := Ideal.IsPrime.prod_mem_iff.not.2 (by push Not; exact fun b _ ↦ ht b)
  refine ⟨f, h, hfP, hhP, ?_⟩
  let S : Subalgebra R B :=
    { carrier :=
      {b | ∃ (a : R) (n N : ℕ), h ^ N * (algebraMap R B f ^ n * b - algebraMap R B a) ∈ J}
      mul_mem' := by
        rintro x y ⟨a₁, n₁, N₁, h₁⟩ ⟨a₂, n₂, N₂, h₂⟩
        refine ⟨a₁ * a₂, n₁ + n₂, N₁ + N₂, ?_⟩
        have e : h ^ (N₁ + N₂) *
          (algebraMap R B f ^ (n₁ + n₂) * (x * y) - algebraMap R B (a₁ * a₂)) =
            (h ^ N₂ * (algebraMap R B f ^ n₂ * y)) * (h ^ N₁ * (algebraMap R B f ^ n₁ * x -
              algebraMap R B a₁)) + (h ^ N₁ * algebraMap R B a₁) *
                (h ^ N₂ * (algebraMap R B f ^ n₂ * y - algebraMap R B a₂)) := by
          rw [map_mul]; ring
        rw [e]
        exact J.add_mem (J.mul_mem_left _ h₁) (J.mul_mem_left _ h₂)
      add_mem' := by
        rintro x y ⟨a₁, n₁, N₁, h₁⟩ ⟨a₂, n₂, N₂, h₂⟩
        refine ⟨a₁ * f ^ n₂ + a₂ * f ^ n₁, n₁ + n₂, N₁ + N₂, ?_⟩
        have e : h ^ (N₁ + N₂) * (algebraMap R B f ^ (n₁ + n₂) * (x + y) -
            algebraMap R B (a₁ * f ^ n₂ + a₂ * f ^ n₁)) =
            (h ^ N₂ * algebraMap R B f ^ n₂) * (h ^ N₁ * (algebraMap R B f ^ n₁ * x -
              algebraMap R B a₁)) + (h ^ N₁ * algebraMap R B f ^ n₁) *
                (h ^ N₂ * (algebraMap R B f ^ n₂ * y - algebraMap R B a₂)) := by
          rw [map_add, map_mul, map_mul, map_pow, map_pow]; ring
        rw [e]
        exact J.add_mem (J.mul_mem_left _ h₁) (J.mul_mem_left _ h₂)
      algebraMap_mem' := fun r ↦ ⟨r, 0, 0, by simp⟩ }
  have hgS : (gens : Set B) ⊆ S := by
    intro b hb
    refine ⟨a b * ∏ b' ∈ gens.erase b, sR b', 1, 1, ?_⟩
    have hf : f = sR b * ∏ b' ∈ gens.erase b, sR b' := (Finset.mul_prod_erase gens sR hb).symm
    have hh : h = t b * ∏ b' ∈ gens.erase b, t b' := (Finset.mul_prod_erase gens t hb).symm
    have e : h ^ 1 *
      (algebraMap R B f ^ 1 * b - algebraMap R B (a b * ∏ b' ∈ gens.erase b, sR b')) =
        ((∏ b' ∈ gens.erase b, t b') * algebraMap R B (∏ b' ∈ gens.erase b, sR b')) *
          (t b * (algebraMap R B (sR b) * b - algebraMap R B (a b))) := by
      rw [hf, hh, map_mul, map_mul]; ring
    rw [e]
    exact J.mul_mem_left _ (htc b)
  have hS : S = ⊤ := top_le_iff.1 (hgens ▸ Algebra.adjoin_le hgS)
  intro b
  have hb : b ∈ S := hS ▸ Algebra.mem_top
  exact hb

theorem map_under_le (P Q : Ideal B) (hPQ : P.under R ≤ Q.under R) :
    (P.under R).map (algebraMap R B) ≤ Q :=
  Ideal.map_le_iff_le_comap.2 hPQ

-- Inside the open set where the spreading out holds, every element is congruent to a quotient of
-- elements of `R`.
theorem exists_pow_mul_sub_mem (P : Ideal B) {f : R} {h : B}
    (hS : ∀ b : B, ∃ (a : R) (n N : ℕ),
      h ^ N * (algebraMap R B f ^ n * b - algebraMap R B a) ∈ (P.under R).map (algebraMap R B))
    {Q : Ideal B} [Q.IsPrime] (hPQ : P.under R ≤ Q.under R) (hh : h ∉ Q) (b : B) :
    ∃ (a : R) (n : ℕ), algebraMap R B f ^ n * b - algebraMap R B a ∈ Q := by
  obtain ⟨a, n, N, hm⟩ := hS b
  refine ⟨a, n, ?_⟩
  have h1 := map_under_le P Q hPQ hm
  rcases Ideal.IsPrime.mem_or_mem ‹_› h1 with h2 | h2
  · exact absurd (Ideal.IsPrime.mem_of_pow_mem ‹_› N h2) hh
  · exact h2

-- Inside the open set where the spreading out holds, primes are determined by their contractions.
theorem le_of_under_eq (P : Ideal B) {f : R} {h : B}
    (hS : ∀ b : B, ∃ (a : R) (n N : ℕ),
      h ^ N * (algebraMap R B f ^ n * b - algebraMap R B a) ∈ (P.under R).map (algebraMap R B))
    {Q₁ Q₂ : Ideal B} [Q₁.IsPrime] [Q₂.IsPrime] (hP₁ : P.under R ≤ Q₁.under R)
    (h₁ : h ∉ Q₁) (h₂ : h ∉ Q₂) (hf₂ : algebraMap R B f ∉ Q₂) (hQ : Q₁.under R = Q₂.under R) :
    Q₁ ≤ Q₂ := by
  intro b hb
  obtain ⟨a, n, N, hm⟩ := hS b
  have hm₁ : algebraMap R B f ^ n * b - algebraMap R B a ∈ Q₁ := by
    rcases Ideal.IsPrime.mem_or_mem ‹_› (map_under_le P Q₁ hP₁ hm) with h2 | h2
    · exact absurd (Ideal.IsPrime.mem_of_pow_mem ‹_› N h2) h₁
    · exact h2
  have hm₂ : algebraMap R B f ^ n * b - algebraMap R B a ∈ Q₂ := by
    rcases Ideal.IsPrime.mem_or_mem ‹_› (map_under_le P Q₂ (hQ ▸ hP₁) hm) with h2 | h2
    · exact absurd (Ideal.IsPrime.mem_of_pow_mem ‹_› N h2) h₂
    · exact h2
  have ha : algebraMap R B a ∈ Q₁ := by
    have h3 : algebraMap R B f ^ n * b ∈ Q₁ := Q₁.mul_mem_left _ hb
    have h4 := Q₁.sub_mem h3 hm₁
    rwa [sub_sub_cancel] at h4
  have ha' : algebraMap R B a ∈ Q₂ := by
    have h5 : a ∈ Q₁.under R := ha
    rw [hQ] at h5
    exact h5
  have h6 : algebraMap R B f ^ n * b ∈ Q₂ := by
    have h7 := Q₂.add_mem hm₂ ha'
    rwa [sub_add_cancel] at h7
  rcases Ideal.IsPrime.mem_or_mem ‹_› h6 with h8 | h8
  · exact absurd (Ideal.IsPrime.mem_of_pow_mem ‹_› n h8) hf₂
  · exact h8

end Algebra

section Affine

theorem isoSpec_inv_appTop' (Y : Scheme.{u}) [IsAffine Y] :
    Y.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(Y, ⊤)).inv := by
  rw [← cancel_epi (Scheme.ΓSpecIso Γ(Y, ⊤)).hom, Iso.hom_inv_id, ← Scheme.toSpecΓ_appTop,
    ← Scheme.isoSpec_hom, ← Scheme.Hom.comp_appTop, Iso.inv_hom_id]
  rfl

theorem specTo_appTop_apply {S : Scheme.{u}} (V : S.ProEt) (hV : IsAffine V.left)
    {B : CommRingCat.{u}} (φ : functions V ⟶ B) (a : functions V) :
    (specTo V hV φ).appTop a = (Scheme.ΓSpecIso B).inv (φ a) := by
  have : IsAffine ((toScheme S).obj V) := hV
  have h1 : (Spec.map φ).appTop = (Scheme.ΓSpecIso _).hom ≫ φ ≫ (Scheme.ΓSpecIso B).inv := by
    rw [← cancel_mono (Scheme.ΓSpecIso B).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Scheme.ΓSpecIso_naturality]
  rw [specTo, Scheme.Hom.comp_appTop, isoSpec_inv_appTop', h1, Iso.inv_hom_id_assoc]
  rfl

theorem evaluation_ΓSpecIso_inv_eq_zero_iff (B : CommRingCat.{u}) (Q : Spec B) (x : B) :
    (Spec B).evaluation ⊤ Q trivial ((Scheme.ΓSpecIso B).inv x) = 0 ↔ x ∈ Q.asIdeal := by
  have h1 := congrArg (fun φ : B ⟶ _ ↦ φ x) (Scheme.Spec.algebraMap_residueFieldIso_inv B Q)
  simp only [CommRingCat.comp_apply] at h1
  change _ = (Spec B).residue Q ((Spec B).presheaf.germ ⊤ Q trivial _) at h1
  change (Spec B).residue Q ((Spec B).presheaf.germ ⊤ Q trivial _) = 0 ↔ _
  rw [← h1]
  exact (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
    (Scheme.Spec.residueFieldIso B Q).inv).1).trans Ideal.algebraMap_residueField_eq_zero

theorem bijective_residueFieldMap_specTo {S : Scheme.{u}} (V : S.ProEt) (hV : IsAffine V.left)
    {B : Type u} [CommRing B] [Algebra (functions V) B] (Q : Spec (CommRingCat.of B))
    (hQ : ∀ b : B, ∃ a s : functions V, algebraMap _ B s ∉ Q.asIdeal ∧
      algebraMap _ B s * b - algebraMap _ B a ∈ Q.asIdeal) :
    Function.Bijective
      ((specTo V hV (CommRingCat.ofHom (algebraMap (functions V) B))).residueFieldMap Q) := by
  let g := specTo V hV (CommRingCat.ofHom (algebraMap (functions V) B))
  have hnat : ∀ x : functions V, g.residueFieldMap Q (((toScheme S).obj V).evaluation ⊤ (g Q)
      trivial x) = (Spec (.of B)).evaluation ⊤ Q trivial
        ((Scheme.ΓSpecIso (.of B)).inv (algebraMap _ B x)) := by
    intro x
    rw [Scheme.evaluation_naturality_apply]
    congr 1
    exact specTo_appTop_apply V hV _ x
  refine ⟨(g.residueFieldMap Q).hom.injective, fun y ↦ ?_⟩
  have hrange : ∀ b : B, (Spec (.of B)).evaluation ⊤ Q trivial ((Scheme.ΓSpecIso (.of B)).inv b) ∈
      Set.range (g.residueFieldMap Q) := by
    intro b
    obtain ⟨a, s, hs, hm⟩ := hQ b
    have hs' : (Spec (.of B)).evaluation ⊤ Q trivial
        ((Scheme.ΓSpecIso (.of B)).inv (algebraMap _ B s)) ≠ 0 :=
      (evaluation_ΓSpecIso_inv_eq_zero_iff _ Q _).not.2 hs
    have hm' := (evaluation_ΓSpecIso_inv_eq_zero_iff _ Q _).2 hm
    rw [map_sub, map_mul, map_sub, map_mul, sub_eq_zero] at hm'
    refine ⟨((toScheme S).obj V).evaluation ⊤ (g Q) trivial a /
      ((toScheme S).obj V).evaluation ⊤ (g Q) trivial s, ?_⟩
    rw [map_div₀, hnat, hnat, div_eq_iff hs', mul_comm]
    exact hm'.symm
  have : IsAffine (Spec (CommRingCat.of B)) := inferInstance
  obtain ⟨c, c', -, rfl⟩ := exists_eq_div_evaluation (Spec (.of B)) Q y
  obtain ⟨b, rfl⟩ := (Scheme.ΓSpecIso (.of B)).commRingCatIsoToRingEquiv.symm.surjective c
  obtain ⟨b', rfl⟩ := (Scheme.ΓSpecIso (.of B)).commRingCatIsoToRingEquiv.symm.surjective c'
  obtain ⟨z, hz⟩ := hrange b
  obtain ⟨z', hz'⟩ := hrange b'
  exact ⟨z / z', by rw [map_div₀, hz, hz']; rfl⟩

end Affine

section Topology

-- Near a maximal point `u` of the complement of an open `O`, the complement is the closure of `u`.
theorem exists_nbhd_specializes {Y : Type*} [TopologicalSpace Y] [NoetherianSpace Y] [QuasiSober Y]
    {O : Set Y} (hO : IsOpen O) {u : Y} (hmax : ∀ z', z' ⤳ u → z' ∉ O → z' = u) :
    ∃ N : Set Y, IsOpen N ∧ u ∈ N ∧ ∀ v ∈ N, v ∉ O → u ⤳ v := by
  obtain ⟨T, hT, hTc, hTi, hTZ⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible
    hO.isClosed_compl
  let T₀ : Set (Set Y) := {t | t ∈ T ∧ u ∉ t}
  have hC : IsClosed (⋃₀ T₀) :=
    (hT.subset fun t (ht : t ∈ T₀) ↦ ht.1).isClosed_sUnion fun t (ht : t ∈ T₀) ↦ hTc t ht.1
  refine ⟨(⋃₀ T₀)ᶜ, hC.isOpen_compl, fun hu ↦ ?_, fun v hv hvO ↦ ?_⟩
  · obtain ⟨t, ht, hut⟩ := Set.mem_sUnion.1 hu
    exact ht.2 hut
  · have hv' : v ∈ ⋃₀ T := hTZ ▸ hvO
    obtain ⟨t, ht, hvt⟩ := Set.mem_sUnion.1 hv'
    have hut : u ∈ t := by
      by_contra hut
      exact hv (Set.mem_sUnion.2 ⟨t, ⟨ht, hut⟩, hvt⟩)
    have hg := (hTi t ht).isGenericPoint_genericPoint_closure
    rw [(hTc t ht).closure_eq] at hg
    have hηO : (hTi t ht).genericPoint ∉ O := by
      have h1 : (hTi t ht).genericPoint ∈ ⋃₀ T := Set.mem_sUnion.2 ⟨t, ht, hg.mem⟩
      rw [← hTZ] at h1
      exact h1
    have hη := hmax _ (hg.specializes hut) hηO
    rw [hη] at hg
    exact hg.specializes hvt

end Topology

theorem bijective_comp_of_isIso {A B C : CommRingCat.{u}} (f : A ⟶ B) (g : B ⟶ C) [IsIso g]
    (hf : Function.Bijective f) : Function.Bijective (f ≫ g) := by
  have e : ⇑(ConcreteCategory.hom (f ≫ g)) = ⇑(ConcreteCategory.hom g) ∘
    ⇑(ConcreteCategory.hom f) :=
    rfl
  rw [e]
  exact (ConcreteCategory.bijective_of_isIso g).comp hf

theorem bijective_isIso_comp {A B C : CommRingCat.{u}} (f : A ⟶ B) (g : B ⟶ C) [IsIso f]
    (hg : Function.Bijective g) : Function.Bijective (f ≫ g) := by
  have e : ⇑(ConcreteCategory.hom (f ≫ g)) = ⇑(ConcreteCategory.hom g) ∘
    ⇑(ConcreteCategory.hom f) :=
    rfl
  rw [e]
  exact hg.comp (ConcreteCategory.bijective_of_isIso f)

section

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}

-- Maps into an étale `W` with the same composite agree near points over which `W` has a single
-- point with the same residue field.
theorem offDiagIn_of_fiber {U W : X.left.ProEt} (g : W ⟶ U) (hg : Etale ((toScheme X.left).map g))
    (O : ((toScheme X.left).obj U).Opens)
    (ha : ∀ w₁ w₂, (toScheme X.left).map g w₁ = (toScheme X.left).map g w₂ →
      (toScheme X.left).map g w₁ ∉ O → w₁ = w₂)
    (hb : ∀ w₁, (toScheme X.left).map g w₁ ∉ O →
      Function.Bijective (((toScheme X.left).map g).residueFieldMap w₁)) :
    OffDiagIn X g O := by
  intro Z f₁ f₂ hf z
  by_cases hO : (toScheme X.left).map (f₁ ≫ g) z ∈ O
  · exact Or.inl hO
  right
  have hΔ := isOpenImmersion_map_diagonal g hg
  have hO' : (toScheme X.left).map g ((toScheme X.left).map f₁ z) ∉ O := by
    rwa [Functor.map_comp, Scheme.Hom.comp_apply] at hO
  have hfz : (toScheme X.left).map f₁ z = (toScheme X.left).map f₂ z := by
    refine ha _ _ ?_ hO'
    have h1 := congrArg (fun φ ↦ (toScheme X.left).map φ z) hf
    simp only [Functor.map_comp, Scheme.Hom.comp_apply] at h1
    exact h1
  have hmem : (toScheme X.left).map (pullback.lift f₁ f₂ hf) z ∈
      Set.range ((toScheme X.left).map (pullback.diagonal g)) := by
    refine ⟨(toScheme X.left).map f₁ z, ?_⟩
    let e := PreservesPullback.iso (toScheme X.left) g g
    apply e.hom.homeomorph.injective
    have hfst : ∀ p, pullback.fst ((toScheme X.left).map g) ((toScheme X.left).map g) (e.hom p) =
        (toScheme X.left).map (pullback.fst g g) p :=
      fun p ↦ by rw [← Scheme.Hom.comp_apply, PreservesPullback.iso_hom_fst]
    have hsnd : ∀ p, pullback.snd ((toScheme X.left).map g) ((toScheme X.left).map g) (e.hom p) =
        (toScheme X.left).map (pullback.snd g g) p :=
      fun p ↦ by rw [← Scheme.Hom.comp_apply, PreservesPullback.iso_hom_snd]
    have hΔ1 : (toScheme X.left).map (pullback.fst g g)
        ((toScheme X.left).map (pullback.diagonal g) ((toScheme X.left).map f₁ z)) =
          (toScheme X.left).map f₁ z := by
      rw [← Scheme.Hom.comp_apply, ← Functor.map_comp, pullback.diagonal_fst,
        CategoryTheory.Functor.map_id]
      rfl
    have hΔ2 : (toScheme X.left).map (pullback.snd g g)
        ((toScheme X.left).map (pullback.diagonal g) ((toScheme X.left).map f₁ z)) =
          (toScheme X.left).map f₁ z := by
      rw [← Scheme.Hom.comp_apply, ← Functor.map_comp, pullback.diagonal_snd,
        CategoryTheory.Functor.map_id]
      rfl
    have ht1 : (toScheme X.left).map (pullback.fst g g)
        ((toScheme X.left).map (pullback.lift f₁ f₂ hf) z) = (toScheme X.left).map f₁ z := by
      rw [← Scheme.Hom.comp_apply, ← Functor.map_comp, pullback.lift_fst]
    have ht2 : (toScheme X.left).map (pullback.snd g g)
        ((toScheme X.left).map (pullback.lift f₁ f₂ hf) z) = (toScheme X.left).map f₁ z := by
      rw [← Scheme.Hom.comp_apply, ← Functor.map_comp, pullback.lift_snd, hfz]
    change e.hom ((toScheme X.left).map (pullback.diagonal g) ((toScheme X.left).map f₁ z)) =
      e.hom ((toScheme X.left).map (pullback.lift f₁ f₂ hf) z)
    have hiso : IsIso (((toScheme X.left).map g).residueFieldMap
        (pullback.fst ((toScheme X.left).map g) ((toScheme X.left).map g)
        (e.hom ((toScheme X.left).map (pullback.lift f₁ f₂ hf) z)))) := by
      rw [ConcreteCategory.isIso_iff_bijective, hfst, ht1]
      exact hb _ hO'
    refine Scheme.Pullback.eq_of_fst_eq_of_snd_eq_of_isIso_residueFieldMap ?_ ?_
    · exact (hfst _).trans (hΔ1.trans (ht1.symm.trans (hfst _).symm))
    · exact (hsnd _).trans (hΔ2.trans (ht2.symm.trans (hsnd _).symm))
  let V := (toScheme X.left).map (pullback.lift f₁ f₂ hf) ⁻¹ᵁ
    ((toScheme X.left).map (pullback.diagonal g)).opensRange
  refine ⟨V, hmem, ?_⟩
  have hr : Set.range ((toScheme X.left).map (restrictι Z V ≫ pullback.lift f₁ f₂ hf)) ⊆
      Set.range ((toScheme X.left).map (pullback.diagonal g)) := by
    rintro _ ⟨v, rfl⟩
    rw [Functor.map_comp, Scheme.Hom.comp_apply]
    exact v.2
  have hl := liftOpen_fac (pullback.diagonal g) hΔ _ hr
  have h1 := congrArg (· ≫ pullback.fst g g) hl
  have h2 := congrArg (· ≫ pullback.snd g g) hl
  simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id,
    pullback.lift_fst, pullback.lift_snd] at h1 h2
  exact h1.symm.trans h2

theorem isoSpec_hom_specTo {S : Scheme.{u}} (V : S.ProEt) (hV : IsAffine V.left)
    {B : CommRingCat.{u}} (φ : functions V ⟶ B) (Q : Spec B) :
    (@Scheme.isoSpec ((toScheme S).obj V) hV).hom (specTo V hV φ Q) = Spec.map φ Q := by
  rw [specTo, Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
  simp

section Nbhd

variable {U : X.left.ProEt} {V₀ : ((toScheme X.left).obj U).Opens} (hV₀ : IsAffineOpen V₀)
  {u : (toScheme X.left).obj U} {hu : u ∈ V₀}
  (E : EtaleNbhd (functions (restrictObj U V₀)) (resField U V₀ u hu))

theorem map_nbhdMap_apply (Q : (toScheme X.left).obj (nbhdObj hV₀ E)) :
    (toScheme X.left).map (nbhdMap hV₀ E) Q =
      V₀.ι (specTo (restrictObj U V₀) hV₀
        (CommRingCat.ofHom (algebraMap (functions (restrictObj U V₀)) E.ring)) Q) := by
  rw [Functor.map_comp, Scheme.Hom.comp_apply]
  rfl

theorem under_eq_of_map_eq (Q₁ Q₂ : Spec (CommRingCat.of E.ring))
    (h : (toScheme X.left).map (nbhdMap hV₀ E) Q₁ = (toScheme X.left).map (nbhdMap hV₀ E) Q₂) :
    Q₁.asIdeal.under (functions (restrictObj U V₀)) =
      Q₂.asIdeal.under (functions (restrictObj U V₀)) := by
  rw [map_nbhdMap_apply, map_nbhdMap_apply] at h
  have h1 := congrArg (@Scheme.isoSpec ((toScheme X.left).obj (restrictObj U V₀)) hV₀).hom
    (V₀.ι.isOpenEmbedding.injective h)
  rw [isoSpec_hom_specTo, isoSpec_hom_specTo] at h1
  exact congrArg PrimeSpectrum.asIdeal h1

theorem under_le_of_specializes (Q : Spec (CommRingCat.of E.ring))
    (h : u ⤳ (toScheme X.left).map (nbhdMap hV₀ E) Q) :
    (RingHom.ker E.point.toRingHom).under (functions (restrictObj U V₀)) ≤
      Q.asIdeal.under (functions (restrictObj U V₀)) := by
  have h0 := map_nbhdPt hV₀ E
  rw [map_nbhdMap_apply] at h0
  rw [map_nbhdMap_apply] at h
  have h1 := (V₀.ι.isOpenEmbedding.isInducing.specializes_iff).1 ((specializes_of_eq h0).trans h)
  have h2 := h1.map (@Scheme.isoSpec ((toScheme X.left).obj (restrictObj U V₀)) hV₀).hom.continuous
  rw [isoSpec_hom_specTo, isoSpec_hom_specTo] at h2
  exact (PrimeSpectrum.le_iff_specializes _ _).2 h2

end Nbhd

-- **Nisnevich neighbourhoods.** An étale neighbourhood with a point in the residue field of a
-- maximal point of the complement of an open `O` can be shrunk so that maps into it with the same
-- composite agree near every point not lying over `O`.
theorem exists_offDiagIn [LocallyOfFiniteType X.hom] {U : X.left.ProEt} (hU : Good X U)
    {V₀ : ((toScheme X.left).obj U).Opens} (hV₀ : IsAffineOpen V₀) {u : (toScheme X.left).obj U}
    {hu : u ∈ V₀} (E : EtaleNbhd (functions (restrictObj U V₀)) (resField U V₀ u hu))
    (O : ((toScheme X.left).obj U).Opens) (hmax : ∀ z', z' ⤳ u → z' ∉ O → z' = u) :
    ∃ W' : ((toScheme X.left).obj (nbhdObj hV₀ E)).Opens, nbhdPt hV₀ E ∈ W' ∧
      OffDiagIn X (restrictι _ W' ≫ nbhdMap hV₀ E) O := by
  let R := functions (restrictObj U V₀)
  let B := E.ring
  let P : Ideal B := RingHom.ker E.point.toRingHom
  have hU₀ : IsAffine ((toScheme X.left).obj (restrictObj U V₀)) := hV₀
  have hgen : ∀ b : B, ∃ a s : R, algebraMap R B s ∉ P ∧
      algebraMap R B s * b - algebraMap R B a ∈ P := by
    intro b
    obtain ⟨a, s, hs, he⟩ := exists_eq_div_evaluation ((toScheme X.left).obj (restrictObj U V₀))
      ⟨u, hu⟩ (E.point b)
    refine ⟨a, s, ?_, ?_⟩
    · change E.point (algebraMap R B s) ≠ 0
      rw [E.point.commutes]
      exact hs
    · change E.point (algebraMap R B s * b - algebraMap R B a) = 0
      rw [map_sub, map_mul, E.point.commutes, E.point.commutes]
      change ((toScheme X.left).obj (restrictObj U V₀)).evaluation ⊤ ⟨u, hu⟩ trivial s * E.point b -
        ((toScheme X.left).obj (restrictObj U V₀)).evaluation ⊤ ⟨u, hu⟩ trivial a = 0
      rw [he, mul_div_cancel₀ _ hs, sub_self]
  have hPp : P.IsPrime := RingHom.ker_isPrime _
  obtain ⟨f, h, hfP, hhP, hS⟩ := exists_sub_mem_map_of_etale P hgen
  have hN := noetherianSpace_of_good hU
  obtain ⟨N₀, hN₀o, huN₀, hN₀⟩ := exists_nbhd_specializes O.isOpen hmax
  let W' : ((toScheme X.left).obj (nbhdObj hV₀ E)).Opens :=
    PrimeSpectrum.basicOpen h ⊓ PrimeSpectrum.basicOpen (algebraMap R B f) ⊓
      ((toScheme X.left).map (nbhdMap hV₀ E) ⁻¹ᵁ ⟨N₀, hN₀o⟩)
  have hw : nbhdPt hV₀ E ∈ W' := by
    refine ⟨⟨hhP, hfP⟩, ?_⟩
    change (toScheme X.left).map (nbhdMap hV₀ E) (nbhdPt hV₀ E) ∈ N₀
    rw [map_nbhdPt]
    exact huN₀
  refine ⟨W', hw, ?_⟩
  have hspec : ∀ Q : Spec (CommRingCat.of B), Q ∈ W' →
      (toScheme X.left).map (nbhdMap hV₀ E) Q ∉ O → P.under R ≤ Q.asIdeal.under R :=
    fun Q hQ hQO ↦ under_le_of_specializes hV₀ E Q (hN₀ _ hQ.2 hQO)
  have hmapι : ∀ x : (toScheme X.left).obj (restrictObj (nbhdObj hV₀ E) W'),
      (toScheme X.left).map (restrictι _ W' ≫ nbhdMap hV₀ E) x =
        (toScheme X.left).map (nbhdMap hV₀ E) x.1 := fun x ↦ by
    rw [Functor.map_comp, Scheme.Hom.comp_apply]
    rfl
  have het : Etale ((toScheme X.left).map (restrictι _ W' ≫ nbhdMap hV₀ E)) := by
    have h1 := etale_nbhdMap hV₀ E
    have h2 : Etale W'.ι := inferInstance
    rw [Functor.map_comp]
    exact MorphismProperty.comp_mem @Etale _ _ h2 h1
  have ha : ∀ w₁ w₂, (toScheme X.left).map (restrictι _ W' ≫ nbhdMap hV₀ E) w₁ =
      (toScheme X.left).map (restrictι _ W' ≫ nbhdMap hV₀ E) w₂ →
        (toScheme X.left).map (restrictι _ W' ≫ nbhdMap hV₀ E) w₁ ∉ O → w₁ = w₂ := by
    intro w₁ w₂ heq hO₁
    rw [hmapι, hmapι] at heq
    rw [hmapι] at hO₁
    have hu1 := hspec w₁.1 w₁.2 hO₁
    have hunder := under_eq_of_map_eq hV₀ E _ _ heq
    apply Subtype.ext
    apply PrimeSpectrum.ext
    exact le_antisymm (le_of_under_eq P hS hu1 w₁.2.1.1 w₂.2.1.1 w₂.2.1.2 hunder)
      (le_of_under_eq P hS (hunder ▸ hu1) w₂.2.1.1 w₁.2.1.1 w₁.2.1.2 hunder.symm)
  have hb : ∀ w₁, (toScheme X.left).map (restrictι _ W' ≫ nbhdMap hV₀ E) w₁ ∉ O →
      Function.Bijective (((toScheme X.left).map (restrictι _ W' ≫ nbhdMap hV₀ E)).residueFieldMap
        w₁) := by
    intro w₁ hO₁
    rw [hmapι] at hO₁
    rw [Functor.map_comp, Scheme.residueFieldMap_comp]
    have hι : IsIso (((toScheme X.left).map (restrictι (nbhdObj hV₀ E) W')).residueFieldMap w₁) :=
      inferInstanceAs (IsIso (W'.ι.residueFieldMap w₁))
    refine @bijective_comp_of_isIso _ _ _ _ _ hι ?_
    change Function.Bijective (((toScheme X.left).map
      (specι (restrictObj U V₀) hV₀ E.ring _ ≫ restrictι U V₀)).residueFieldMap w₁.1)
    rw [Functor.map_comp, Scheme.residueFieldMap_comp]
    have hι₀ : IsIso (((toScheme X.left).map (restrictι U V₀)).residueFieldMap
        ((toScheme X.left).map (specι (restrictObj U V₀) hV₀ E.ring inferInstance) w₁.1)) :=
      inferInstanceAs (IsIso (V₀.ι.residueFieldMap _))
    refine @bijective_isIso_comp _ _ _ _ _ hι₀ ?_
    refine bijective_residueFieldMap_specTo (restrictObj U V₀) hV₀ w₁.1 fun b ↦ ?_
    obtain ⟨a, n, hm⟩ := exists_pow_mul_sub_mem P hS (hspec w₁.1 w₁.2 hO₁) w₁.2.1.1 b
    refine ⟨a, f ^ n, ?_, ?_⟩
    · rw [map_pow]
      exact fun h' ↦ w₁.2.1.2 (Ideal.IsPrime.mem_of_pow_mem inferInstance n h')
    · rw [map_pow]
      exact hm
  exact fun {Z} f₁ f₂ hf z ↦ offDiagIn_of_fiber (restrictι _ W' ≫ nbhdMap hV₀ E) het O ha hb
    f₁ f₂ hf z

end

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing
