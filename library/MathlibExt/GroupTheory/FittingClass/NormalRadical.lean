/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FittingClass.Wreath
import Mathlib.GroupTheory.IndexNormal

/-!
# Maximal radicals in finite soluble groups

Let `X` be a Fitting class with a nontrivial finite soluble member. If the `X`-radical is
`X`-maximal in every finite soluble group, then for each such `G` the `X`-radical of `G × G`
projects onto both factors.

## References

* [S. Reifferscheid, *On the theory of Fitting classes of finite soluble groups*
  (Theorem 3.1.3 and Lemma 3.1.13)][reifferscheid2002fitting].
-/

@[expose] public section

open Subgroup Function RegularWreathProduct
open MathlibExt.GroupTheory.FittingClassWithoutInjectorKourovka12Problem96Wanted

namespace MathlibExt.GroupTheory.FittingClass

variable {X : GroupClass}

private structure NormalData (X : GroupClass) : Prop where
  fit : IsFitting X
  witness : ∃ (K : Type) (_ : Group K) (_ : Finite K), Nontrivial K ∧ Group.IsSolvable K ∧ X.mem K
  maximal : ∀ (G : Type) [Group G] [Finite G] [Group.IsSolvable G], IsXMaximalIn X (radical X G) ⊤

private theorem NormalData.nonempty (h : NormalData X) : NonemptyFinite X := by
  obtain ⟨K, kg, kf, _, _, hk⟩ := h.witness
  exact ⟨K, kg, kf, hk⟩

private theorem range_sub_wreath {G T : Type} [Group G] [Group T] {N : Subgroup G}
    {w : G ≀ᵣ T} : w ∈ (wreathMap T N.subtype).range ↔ ∀ i, w.left i ∈ N := by
  constructor
  · rintro ⟨v, rfl⟩ i
    exact (v.left i).property
  · intro h
    exact ⟨⟨fun i ↦ ⟨w.left i, h i⟩, w.right⟩, rfl⟩

private theorem full_of_wreathOver {G T : Type} [Group G] [Group T] [Finite G] [Finite T]
    [Group.IsSolvable G] [Group.IsSolvable T] [Nontrivial T] (h : NormalData X)
    (N : Subgroup G) (hle : upperRad X G ≤ N) (hn : upperRad X (N ≀ᵣ T) = ⊤) :
    upperRad X G = ⊤ := by
  by_contra hbad
  let f := wreathMap T N.subtype
  have fit := h.fit
  have ne := h.nonempty
  have hl : upperRad X (G ≀ᵣ T) ≤ f.range := fun w hw ↦ (range_sub_wreath (N := N)).mpr
    (fun i ↦ hle (((upper_wreath fit ne hbad (w := w)).mp hw).2 i))
  have he := (upper_full_equiv fit ne
    (MonoidHom.ofInjective (wreathMap_inj T N.subtype N.subtype_injective))).mp hn
  obtain ⟨t, ht⟩ := exists_ne (1 : T)
  have ht' : (inl t : G ≀ᵣ T) ∈ f.range := ⟨inl t, rfl⟩
  have hm := upperMax fit ne (h.maximal _) f.range hl he ht'
  exact ht (((upper_wreath fit ne hbad).mp hm).1)

private noncomputable def sub_wreath_equiv_top (A T : Type) [Group A] [Group T] [Subsingleton A] :
    A ≀ᵣ T ≃* T :=
  MulEquiv.ofBijective rightHom ⟨fun _ _ he ↦ RegularWreathProduct.ext (Subsingleton.elim _ _) he,
    fun t ↦ ⟨inl t, rfl⟩⟩

private theorem prime_full (h : NormalData X) (A : Type) [Group A] [Finite A]
    (hp : (Nat.card A).Prime) : upperRad X A = ⊤ := by
  have hf : Fact (Nat.card A).Prime := ⟨hp⟩
  have hs : IsSimpleGroup A := isSimpleGroup_of_prime_card (p := Nat.card A) rfl
  have hc : IsCyclic A := isCyclic_of_prime_card (p := Nat.card A) rfl
  have hcomm : IsMulCommutative A := IsCyclic.isMulCommutative
  obtain ⟨K, _, _, hnt, hks, hK⟩ := h.witness
  rcases (inferInstance : (upperRad X A).Normal).eq_bot_or_eq_top with he | he
  · apply full_of_wreathOver (T := K) h ⊥ he.le
    exact (upper_full_equiv h.fit (h.nonempty) (sub_wreath_equiv_top _ _)).mpr
      (full_of_mem h.fit (h.nonempty) hK)
  · exact he

private theorem spread_wreath {G P : Type} [Group G] [Finite G] [Group.IsSolvable G] [Group P]
    [Finite P]
    [Nontrivial P] [IsMulCommutative P] (h : NormalData X) (hg : upperRad X G = ⊤)
    (hp : upperRad X (G ≀ᵣ P) = ⊤) (Q : Type) [Group Q] [Finite Q] (hq : (Nat.card Q).Prime) :
    upperRad X (G ≀ᵣ Q) = ⊤ := by
  have fit := h.fit
  have ne := h.nonempty
  have hf : Fact (Nat.card Q).Prime := ⟨hq⟩
  have hcyc : IsCyclic Q := isCyclic_of_prime_card (p := Nat.card Q) rfl
  have hcomm : IsMulCommutative Q := IsCyclic.isMulCommutative
  let f := base G Q
  let B := f.range
  let q : G ≀ᵣ Q →* Q := rightHom
  have he : B = q.ker := range_base G Q
  have hB : IsCoatom B := by
    apply Subgroup.isCoatom_of_index_prime
    rw [he, index_ker, q.range_eq_top_of_surjective (fun t ↦ ⟨inl t, rfl⟩), card_top]
    exact hq
  have hb : B ≤ upperRad X (G ≀ᵣ Q) :=
    (upper_full_embed fit ne f (base_inj G Q) (base_normal G Q)).mp
    (top_unique fun a _ ↦ (upper_pi fit ne (a := a)).mpr fun _ ↦ hg ▸ trivial)
  rcases hb.eq_or_lt with hd | hd
  · apply full_of_wreathOver (T := P) h B hd.ge
    let e := (MonoidHom.ofInjective (base_inj G Q))
    exact (upper_full_equiv fit ne (RegularWreathProduct.congr e (MulEquiv.refl P))).mp
      (bundle_full fit ne Q G P hp)
  · exact hB.2 _ hd

private theorem full_and_wreath {X : GroupClass} (h : NormalData X) (n : ℕ) :
    ∀ (G : Type) [Group G] [Finite G] [Group.IsSolvable G], Nat.card G = n →
      upperRad X G = ⊤ ∧ ∀ (P : Type) [Group P] [Finite P], (Nat.card P).Prime →
        upperRad X (G ≀ᵣ P) = ⊤ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ _ he
    have fit := h.fit
    have ne := h.nonempty
    rcases subsingleton_or_nontrivial G with htriv | hnt
    · refine ⟨Subsingleton.elim _ _, fun P _ _ hp ↦ ?_⟩
      exact (upper_full_equiv fit ne (sub_wreath_equiv_top G P)).mpr (prime_full h P hp)
    obtain ⟨N, hn, hp⟩ := primeIndex G
    have hlt : Nat.card N < n := by
      rw [← he]
      have hne : N ≠ ⊤ := fun ht ↦ hp.ne_one (ht ▸ index_top)
      simpa using card_lt_of_lt hne.lt_top
    -- First use the acting prime supplied by G/N; only afterward vary the acting prime.
    obtain ⟨hN, hw⟩ := ih _ hlt N rfl
    let Q := G ⧸ N
    have hq : (Nat.card Q).Prime := hp
    have hprime : Fact (Nat.card Q).Prime := ⟨hq⟩
    have hcyc : IsCyclic Q := isCyclic_of_prime_card (p := Nat.card Q) rfl
    have hc : IsMulCommutative Q := IsCyclic.isMulCommutative
    have hntr : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp hq.one_lt
    have hsub := (upper_full_subgroup fit ne (N := N)).mp hN
    have hW := hw Q hq
    have hG : upperRad X G = ⊤ := by
      rcases hsub.eq_or_lt with hh | hh
      · exact full_of_wreathOver h N hh.ge hW
      · exact (isCoatom_of_index_prime hp).2 _ hh
    exact ⟨hG, spread_wreath h hG (extend_base fit ne N hp hG hW)⟩

/-- If nontrivial soluble members exist and radicals are class-maximal in all finite soluble groups,
then the radical of every finite soluble square projects onto either factor.

Source: [S. Reifferscheid, *On the theory of Fitting classes of finite soluble groups*
(Theorem 3.1.3)][reifferscheid2002fitting]. -/
theorem upper_eq_top_of_maximal (fit : IsFitting X)
    (hw : ∃ (K : Type) (_ : Group K) (_ : Finite K), Nontrivial K ∧ Group.IsSolvable K ∧ X.mem K)
    (hm : ∀ (H : Type) [Group H] [Finite H] [Group.IsSolvable H], IsXMaximalIn X (radical X H) ⊤)
    (G : Type) [Group G] [Finite G] [Group.IsSolvable G] : upperRad X G = ⊤ :=
  (full_and_wreath ⟨fit, hw, hm⟩ _ G rfl).1

end MathlibExt.GroupTheory.FittingClass
