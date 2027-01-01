/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Solvable
import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.NoncommCoprod

/-!
# Finite groups with bounded semisimple images

Call a group semisimple if the kernels of its surjections onto simple groups that are not soluble
meet trivially. For every number `b` there is a number `F` with the following property
(`exists_solvable_normal_index_le`). If all semisimple images of subgroups of a finite group `Y`
have order at most `b`, then `Y` has a soluble normal subgroup of index at most `F`.

Dividing by the largest soluble normal subgroup, we may assume that only the trivial normal subgroup
of `Y` is soluble. Let `Y ≠ 1`, and let `N` be a minimal normal subgroup of `Y` and `M` a maximal
normal subgroup of `N`. Then `N` is perfect, `N ⧸ M` is simple and not soluble, and the conjugates
of `M` in `Y` meet trivially. So `N` is semisimple, its order is at most `b`, and its centralizer
`C` has index at most `b!`. If `W` is a semisimple image of a subgroup of `C`, then `W × N` is a
semisimple image of a subgroup of `Y`, because `C` and `N` commute and meet trivially. So `W` has
order less than `b`, and induction on `b` bounds the order of `C`.
-/

namespace MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal

-- The kernels of the surjections of `W` onto simple groups that are not soluble meet trivially.
private def IsSemisimple (W : Type) [Group W] : Prop :=
  ∀ w : W, (∀ (S : Type) [Group S], IsSimpleGroup S → ¬ Group.IsSolvable S →
    ∀ φ : W →* S, Function.Surjective φ → φ w = 1) → w = 1

-- The semisimple images of subgroups of `Z` have order at most `b`.
private def SectionsLe (Z : Type) [Group Z] (b : ℕ) : Prop :=
  ∀ (A W : Type) [Group A] [Group W] (ι : A →* Z) (π : A →* W), Function.Injective ι →
    Function.Surjective π → IsSemisimple W → Nat.card W ≤ b

-- The join of a soluble subgroup with a normal soluble subgroup is soluble.
private theorem isSolvable_sup {G : Type*} [Group G] (M N : Subgroup G) [N.Normal]
    (hM : Group.IsSolvable M) (hN : Group.IsSolvable N) : Group.IsSolvable ↥(M ⊔ N) := by
  let e := Subgroup.subgroupOfEquivOfLe (le_sup_right : N ≤ M ⊔ N)
  have : Group.IsSolvable (N.subgroupOf (M ⊔ N)) :=
    Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
  let f := QuotientGroup.quotientInfEquivProdNormalQuotient M N
  have : Group.IsSolvable (↥(M ⊔ N) ⧸ N.subgroupOf (M ⊔ N)) :=
    Group.isSolvable_of_surjective (f := f.toMonoidHom) f.surjective
  exact Group.isSolvable_of_subgroup_quotient (N.subgroupOf (M ⊔ N))

-- Every finite group has a soluble normal subgroup containing all soluble normal subgroups.
private theorem exists_solvableRadical (G : Type*) [Group G] [Finite G] :
    ∃ R : Subgroup G, R.Normal ∧ Group.IsSolvable R ∧
      ∀ S : Subgroup G, S.Normal → Group.IsSolvable S → S ≤ R := by
  classical
  have hex : ∃ k, ∃ R : Subgroup G, R.Normal ∧ Group.IsSolvable R ∧
      Nat.card G - Nat.card R = k :=
    ⟨_, ⊥, inferInstance, inferInstance, rfl⟩
  obtain ⟨R, hRn, hRs, hR⟩ := Nat.find_spec hex
  refine ⟨R, hRn, hRs, fun S hSn hSs => ?_⟩
  have := hRn
  have := hSn
  have hsup : Group.IsSolvable ↥(R ⊔ S) := isSolvable_sup R S hRs hSs
  have hle := Nat.find_min' hex ⟨R ⊔ S, inferInstance, hsup, rfl⟩
  have h1 : Nat.card R ≤ Nat.card ↥(R ⊔ S) := Subgroup.card_le_of_le le_sup_left
  have h2 : Nat.card ↥(R ⊔ S) ≤ Nat.card G :=
    (Subgroup.card_le_of_le le_top).trans (Subgroup.card_top).le
  have h3 : Nat.card R ≤ Nat.card G :=
    (Subgroup.card_le_of_le le_top).trans (Subgroup.card_top).le
  have : R = R ⊔ S := Subgroup.eq_of_le_of_card_ge le_sup_left (by omega)
  rw [this]
  exact le_sup_right

-- If only the trivial normal subgroup of a finite group is soluble, the same holds for its normal
-- subgroups.
private theorem trivialRadical_of_normal {Z : Type*} [Group Z] [Finite Z]
    (hZ : ∀ S : Subgroup Z, S.Normal → Group.IsSolvable S → S = ⊥)
    (C : Subgroup Z) [hC : C.Normal] :
    ∀ S : Subgroup C, S.Normal → Group.IsSolvable S → S = ⊥ := by
  obtain ⟨R, hRn, hRs, hR⟩ := exists_solvableRadical C
  have hmap : (R.map C.subtype).Normal := by
    constructor
    rintro _ ⟨r, hr, rfl⟩ z
    let φ : MulAut C := MulAut.conjNormal z
    have hS : (R.map φ.toMonoidHom).Normal := hRn.map _ φ.surjective
    have hSs : Group.IsSolvable ↥(R.map φ.toMonoidHom) :=
      Group.isSolvable_of_surjective (φ.toMonoidHom.subgroupMap_surjective R)
    have hle : R.map φ.toMonoidHom ≤ R := hR _ hS hSs
    refine ⟨φ r, hle ⟨r, hr, rfl⟩, ?_⟩
    simp [φ, MulAut.conjNormal_apply]
  have hsol : Group.IsSolvable ↥(R.map C.subtype) :=
    Group.isSolvable_of_surjective (C.subtype.subgroupMap_surjective R)
  have hb := hZ _ hmap hsol
  have hRb : R = ⊥ := (Subgroup.map_eq_bot_iff_of_injective R C.subtype_injective).mp hb
  intro S hSn hSs
  exact le_bot_iff.mp (hRb ▸ hR S hSn hSs)

-- Images of subgroups of a quotient are images of subgroups.
private theorem sectionsLe_quotient {Y : Type} [Group Y] (R : Subgroup Y) [R.Normal] {b : ℕ}
    (h : SectionsLe Y b) : SectionsLe (Y ⧸ R) b := by
  intro A W _ _ ι π hι hπ hW
  let A' : Subgroup Y := ι.range.comap (QuotientGroup.mk' R)
  let e : A ≃* ι.range := MonoidHom.ofInjective hι
  let ψ : A' →* ι.range :=
    ((QuotientGroup.mk' R).comp A'.subtype).codRestrict ι.range (fun x => x.2)
  refine h A' W A'.subtype (π.comp (e.symm.toMonoidHom.comp ψ)) A'.subtype_injective
    (fun w => ?_) hW
  obtain ⟨a, rfl⟩ := hπ w
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (ι a)
  have hyA : y ∈ A' := by
    change (QuotientGroup.mk' R y) ∈ ι.range
    exact ⟨a, by simpa using hy.symm⟩
  refine ⟨⟨y, hyA⟩, ?_⟩
  have : ψ ⟨y, hyA⟩ = e a := by
    apply Subtype.ext
    rw [MonoidHom.ofInjective_apply]
    exact hy
  simp [this]

-- A product of semisimple groups is semisimple.
private theorem isSemisimple_prod {W V : Type} [Group W] [Group V] (hW : IsSemisimple W)
    (hV : IsSemisimple V) : IsSemisimple (W × V) := by
  intro x hx
  refine Prod.ext (hW x.1 fun S _ hS hS' φ hφ => ?_) (hV x.2 fun S _ hS hS' φ hφ => ?_)
  · exact hx S hS hS' (φ.comp (MonoidHom.fst W V)) (hφ.comp Prod.fst_surjective)
  · exact hx S hS hS' (φ.comp (MonoidHom.snd W V)) (hφ.comp Prod.snd_surjective)

-- If only the trivial normal subgroup of `Z` is soluble, the order of `Z` is bounded in terms of
-- `b`.
private theorem card_le_of_trivialRadical (b : ℕ) : ∃ B : ℕ, ∀ (Z : Type) [Group Z] [Finite Z],
    (∀ S : Subgroup Z, S.Normal → Group.IsSolvable S → S = ⊥) → SectionsLe Z b →
    Nat.card Z ≤ B := by
  induction b with
  | zero =>
    refine ⟨0, fun Z _ _ _ hW => ?_⟩
    have h := hW _ _ (⊥ : Subgroup Z).subtype (MonoidHom.id _) (Subgroup.subtype_injective _)
      Function.surjective_id fun _ _ => Subsingleton.elim _ _
    simp at h
  | succ b ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨(b + 1).factorial * B + 1, fun Z _ _ hZ hW => ?_⟩
    classical
    rcases subsingleton_or_nontrivial Z with hsub | hnt
    · rw [Nat.card_of_subsingleton (1 : Z)]
      omega
    have hex : ∃ k, ∃ N : Subgroup Z, N.Normal ∧ N ≠ ⊥ ∧ Nat.card N = k :=
      ⟨_, ⊤, inferInstance, top_ne_bot, rfl⟩
    obtain ⟨N, hNn, hNb, hNk⟩ := Nat.find_spec hex
    have hNmin : ∀ L : Subgroup Z, L.Normal → L ≠ ⊥ → L ≤ N → L = N := fun L hLn hLb hLN =>
      Subgroup.eq_of_le_of_card_ge hLN (hNk ▸ Nat.find_min' hex ⟨L, hLn, hLb, rfl⟩)
    have := hNn
    have hperf : ⁅N, N⁆ = N := by
      refine hNmin _ inferInstance (fun h => hNb (hZ N hNn (Group.isSolvable_of_comm ?_)))
        (Subgroup.commutator_le_left N N)
      intro a c
      have ha := (Subgroup.commutator_eq_bot_iff_le_centralizer.mp h) a.2
      exact Subtype.ext ((Subgroup.mem_centralizer_iff.mp ha) c c.2).symm
    have hcommN : commutator N = ⊤ := by
      apply Subgroup.map_injective N.subtype_injective
      have h1 : (⊤ : Subgroup N).map N.subtype = N := by
        rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
      rw [commutator_def, Subgroup.map_commutator, h1, hperf]
    have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hNb
    have hexM : ∃ k, ∃ M : Subgroup N, M.Normal ∧ M ≠ ⊤ ∧ Nat.card N - Nat.card M = k :=
      ⟨_, ⊥, inferInstance, bot_ne_top, rfl⟩
    obtain ⟨M, hMn, hMt, hMk⟩ := Nat.find_spec hexM
    have := hMn
    have hMmax : ∀ K : Subgroup N, K.Normal → K ≠ ⊤ → M ≤ K → K = M := by
      intro K hKn hKt hMK
      have := Nat.find_min' hexM ⟨K, hKn, hKt, rfl⟩
      have h1 : Nat.card M ≤ Nat.card K := Subgroup.card_le_of_le hMK
      have h2 : Nat.card K ≤ Nat.card N :=
        (Subgroup.card_le_of_le le_top).trans Subgroup.card_top.le
      exact (Subgroup.eq_of_le_of_card_ge hMK (by omega)).symm
    have hsimple : IsSimpleGroup (N ⧸ M) := by
      obtain ⟨g, hg⟩ : ∃ g : N, g ∉ M := by
        by_contra h
        exact hMt (eq_top_iff.mpr fun x _ => by
          by_contra hx
          exact h ⟨x, hx⟩)
      have : Nontrivial (N ⧸ M) :=
        ⟨⟨(g : N ⧸ M), 1, fun h => hg ((QuotientGroup.eq_one_iff g).mp h)⟩⟩
      refine { eq_bot_or_eq_top_of_normal := fun L hL => ?_ }
      let K : Subgroup N := L.comap (QuotientGroup.mk' M)
      have hMK : M ≤ K := fun x hx => by
        change QuotientGroup.mk' M x ∈ L
        rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
        exact L.one_mem
      by_cases hKt : K = ⊤
      · right
        refine eq_top_iff.mpr fun q _ => ?_
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        have : x ∈ K := hKt ▸ Subgroup.mem_top x
        exact this
      · left
        have hKM := hMmax K (hL.comap _) hKt hMK
        refine eq_bot_iff.mpr fun q hq => ?_
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        have hx : x ∈ K := hq
        rw [hKM] at hx
        exact (QuotientGroup.eq_one_iff x).mpr hx
    have hnsol : ¬ Group.IsSolvable (N ⧸ M) := by
      intro hs
      have hcomm := (IsSimpleGroup.comm_iff_isSolvable (G := N ⧸ M)).mpr hs
      apply hMt
      rw [eq_top_iff, ← hcommN, commutator_def, Subgroup.commutator_le]
      intro a _ c _
      apply (QuotientGroup.eq_one_iff _).mp
      simp only [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      rw [hcomm (a : N ⧸ M) (c : N ⧸ M), mul_inv_cancel_right, mul_inv_cancel]
    have hNss : IsSemisimple N := by
      intro w hw
      have hcore : ∀ z : Z, z * (w : Z) * z⁻¹ ∈ M.map N.subtype := by
        intro z
        let φ : N →* N ⧸ M := (QuotientGroup.mk' M).comp (MulAut.conjNormal z).toMonoidHom
        have hφ : Function.Surjective φ :=
          (QuotientGroup.mk'_surjective M).comp (MulAut.conjNormal z).surjective
        have h1 : φ w = 1 := hw (N ⧸ M) hsimple hnsol φ hφ
        have h2 : (MulAut.conjNormal z w) ∈ M := (QuotientGroup.eq_one_iff _).mp h1
        exact ⟨_, h2, by simp [MulAut.conjNormal_apply]⟩
      have hle : (M.map N.subtype).normalCore ≤ N :=
        (M.map N.subtype).normalCore_le.trans (Subgroup.map_subtype_le M)
      have hbot : (M.map N.subtype).normalCore = ⊥ := by
        by_contra hne
        have heq := hNmin _ inferInstance hne hle
        apply hMt
        refine eq_top_iff.mpr fun x _ => ?_
        have hx : (x : Z) ∈ (M.map N.subtype).normalCore := by rw [heq]; exact x.2
        obtain ⟨y, hy, hyx⟩ := (M.map N.subtype).normalCore_le hx
        rwa [← Subtype.ext hyx]
      have hw' : (w : Z) ∈ (M.map N.subtype).normalCore := fun z => hcore z
      rw [hbot] at hw'
      exact Subtype.ext (Subgroup.mem_bot.mp hw')
    have hNcard : Nat.card N ≤ b + 1 :=
      hW N N N.subtype (MonoidHom.id N) N.subtype_injective Function.surjective_id hNss
    let C : Subgroup Z := Subgroup.centralizer (N : Set Z)
    have hker : (MulAut.conjNormal (H := N)).ker = C := by
      ext z
      rw [MonoidHom.mem_ker, Subgroup.mem_centralizer_iff]
      constructor
      · intro h x hx
        have h1 := congrArg (fun f : MulAut N => ((f ⟨x, hx⟩ : N) : Z)) h
        simp only [MulAut.conjNormal_apply, MulAut.one_apply] at h1
        exact (mul_inv_eq_iff_eq_mul.mp h1).symm
      · intro h
        ext x
        rw [MulAut.conjNormal_apply, MulAut.one_apply, ← h x x.2, mul_inv_cancel_right]
    have : Finite (MulAut N) :=
      Finite.of_injective (fun f : MulAut N => f.toEquiv)
        (fun f g h => MulEquiv.ext fun x => congrArg (fun e : Equiv.Perm N => e x) h)
    have hindex : C.index ≤ (b + 1).factorial := by
      rw [← hker, Subgroup.index_ker]
      calc Nat.card (MulAut.conjNormal (H := N)).range ≤ Nat.card (MulAut N) :=
            Nat.card_le_card_of_injective _ (Subgroup.subtype_injective _)
        _ ≤ Nat.card (Equiv.Perm N) :=
            Nat.card_le_card_of_injective (fun f : MulAut N => f.toEquiv)
              (fun f g h => MulEquiv.ext fun x => congrArg (fun e : Equiv.Perm N => e x) h)
        _ = (Nat.card N).factorial := Nat.card_perm
        _ ≤ (b + 1).factorial := Nat.factorial_le hNcard
    have hCN : C ⊓ N = ⊥ := by
      refine hZ _ inferInstance (Group.isSolvable_of_comm fun a c => Subtype.ext ?_)
      exact ((Subgroup.mem_centralizer_iff.mp (Subgroup.mem_inf.mp a.2).1) c
        (Subgroup.mem_inf.mp c.2).2).symm
    have hWC : SectionsLe C b := by
      intro A W _ _ ι π hι hπ hSS
      have hcomm : ∀ (a : A) (x : N), Commute ((C.subtype.comp ι) a) (N.subtype x) :=
        fun a x => ((Subgroup.mem_centralizer_iff.mp (ι a).2) x x.2).symm
      let ι' : A × N →* Z := MonoidHom.noncommCoprod (C.subtype.comp ι) N.subtype hcomm
      have hι' : Function.Injective ι' := by
        rw [injective_iff_map_eq_one]
        rintro ⟨a, x⟩ h
        have h' : ((ι a : C) : Z) * (x : Z) = 1 := h
        have hmemN : ((ι a : C) : Z) ∈ N := by
          rw [mul_eq_one_iff_eq_inv.mp h']
          exact N.inv_mem x.2
        have hmem : ((ι a : C) : Z) ∈ C ⊓ N := ⟨(ι a).2, hmemN⟩
        rw [hCN] at hmem
        have ha1 : ι a = 1 := Subtype.ext (Subgroup.mem_bot.mp hmem)
        have ha : a = 1 := hι (ha1.trans (map_one ι).symm)
        have hx : (x : Z) = 1 := by
          rw [ha, map_one] at h'
          simpa using h'
        exact Prod.ext ha (Subtype.ext hx)
      have hπ' : Function.Surjective (π.prodMap (MonoidHom.id N)) := by
        rintro ⟨w, x⟩
        obtain ⟨a, rfl⟩ := hπ w
        exact ⟨(a, x), rfl⟩
      have h := hW _ _ ι' _ hι' hπ' (isSemisimple_prod hSS hNss)
      rw [Nat.card_prod] at h
      have h2 : 1 < Nat.card N := (Subgroup.one_lt_card_iff_ne_bot N).mpr hNb
      by_contra hc
      have h3 : (b + 1) * 2 ≤ Nat.card W * Nat.card N := Nat.mul_le_mul (by omega) h2
      omega
    have hCcard : Nat.card C ≤ B := hB C (trivialRadical_of_normal hZ C) hWC
    calc Nat.card Z = Nat.card C * C.index := C.card_mul_index.symm
      _ ≤ B * (b + 1).factorial := Nat.mul_le_mul hCcard hindex
      _ ≤ (b + 1).factorial * B + 1 := by rw [mul_comm]; omega

-- If the semisimple images of subgroups of `Y` have order at most `b`, then `Y` has a soluble
-- normal subgroup of bounded index.
public theorem exists_solvable_normal_index_le (b : ℕ) :
    ∃ F : ℕ, ∀ (Y : Type) [Group Y] [Finite Y],
      (∀ (A W : Type) [Group A] [Group W] (ι : A →* Y) (π : A →* W), Function.Injective ι →
        Function.Surjective π → (∀ w : W, (∀ (S : Type) [Group S], IsSimpleGroup S →
          ¬ Group.IsSolvable S → ∀ φ : W →* S, Function.Surjective φ → φ w = 1) → w = 1) →
        Nat.card W ≤ b) →
      ∃ H : Subgroup Y, H.Normal ∧ Group.IsSolvable H ∧ H.index ≤ F := by
  obtain ⟨B, hB⟩ := card_le_of_trivialRadical b
  refine ⟨B, fun Y _ _ hW => ?_⟩
  obtain ⟨R, hRn, hRs, hR⟩ := exists_solvableRadical Y
  have := hRn
  refine ⟨R, hRn, hRs, ?_⟩
  have hZ : ∀ S : Subgroup (Y ⧸ R), S.Normal → Group.IsSolvable S → S = ⊥ := by
    intro S hSn hSs
    let K : Subgroup Y := S.comap (QuotientGroup.mk' R)
    have hRK : R ≤ K := fun x hx => by
      change QuotientGroup.mk' R x ∈ S
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
      exact S.one_mem
    let g : K →* S := ((QuotientGroup.mk' R).comp K.subtype).codRestrict S (fun x => x.2)
    have : Group.IsSolvable K := Group.isSolvable_of_ker_le_range (Subgroup.inclusion hRK) g
      (by
        intro x hx
        have hx1 : QuotientGroup.mk' R (x : Y) = 1 :=
          congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
        have hx' : (x : Y) ∈ R := by
          rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hx1
        exact ⟨⟨x, hx'⟩, rfl⟩)
    have hKle : K ≤ R := hR K (hSn.comap _) inferInstance
    rw [eq_bot_iff]
    intro q hq
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    exact (QuotientGroup.eq_one_iff y).mpr (hKle hq)
  exact hB (Y ⧸ R) hZ (sectionsLe_quotient R hW)

end MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal
