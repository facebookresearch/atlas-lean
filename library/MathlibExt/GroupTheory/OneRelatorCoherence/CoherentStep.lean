/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.GroupTheory.OneRelatorCoherence.MagnusHNN
public import MathlibExt.GroupTheory.OneRelatorCoherence.Criterion

/-!
# Coherence of one-relator groups: the induction step
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OneRelatorCoherence.Internal.GroupCoherence

open MathlibExt.GroupTheory.Internal.Freiheitssatz
open MathlibExt.GroupTheory.Internal.Freiheitssatz.Magnus
open FreeGroup Approx

-- The same condition as Group.Coherent in the final theorem module.
def Coh (G : Type*) [Group G] : Prop := ∀ Q : Subgroup G, Q.FG → Group.IsFinitelyPresented Q

section MapInl

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y] (f : X → Y) (hf : Function.Injective f)

include hf in
private theorem toWord_map (w : FreeGroup X) :
    (FreeGroup.map f w).toWord = w.toWord.map fun p => (f p.1, p.2) := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
  rw [FreeGroup.map.mk, FreeGroup.toWord_mk]
  exact ((isReduced_map_iff f hf _).mpr FreeGroup.isReduced_toWord).reduce_eq

include hf in
private theorem expSumHom_map (t : X) (w : FreeGroup X) :
    expSumHom (f t) (FreeGroup.map f w) = expSumHom t w := by
  have : (expSumHom (f t)).comp (FreeGroup.map f) = expSumHom t := by
    apply FreeGroup.ext_hom
    intro b
    by_cases hb : b = t
    · simp [expSumHom, hb]
    · simp [expSumHom, hb, hf.ne hb]
  exact congrArg (fun F => F w) this

end MapInl

section Transitive

variable {X : Type} (r : FreeGroup X)

private abbrev Enl
    (V : Type) := PresentedGroup ({FreeGroup.map Sum.inl r} : Set (FreeGroup (X ⊕ V)))

private def enlIncl (V : Type) : PresentedGroup ({r} : Set (FreeGroup X)) →* Enl r V :=
  PresentedGroup.toGroup (f := fun x => PresentedGroup.of (Sum.inl x)) (by
    intro s hs
    rw [Set.mem_singleton_iff.mp hs]
    have : FreeGroup.lift (fun x : X => (PresentedGroup.of (Sum.inl x) : Enl r V)) =
        (PresentedGroup.mk _).comp (FreeGroup.map Sum.inl) :=
      FreeGroup.ext_hom _ _ fun x => by
        rw [FreeGroup.lift_apply_of, MonoidHom.comp_apply, FreeGroup.map.of]
        rfl
    rw [this, MonoidHom.comp_apply]
    exact PresentedGroup.one_of_mem (Set.mem_singleton _))

private theorem enlIncl_of (V : Type) (x : X) :
    enlIncl r V (PresentedGroup.of x) = PresentedGroup.of (Sum.inl x) :=
  PresentedGroup.toGroup.of _

private def enlRet {V : Type} (f : V → PresentedGroup ({r} : Set (FreeGroup X))) :
    Enl r V →* PresentedGroup ({r} : Set (FreeGroup X)) :=
  PresentedGroup.toGroup (f := Sum.elim PresentedGroup.of f) (by
    intro s hs
    rw [Set.mem_singleton_iff.mp hs]
    have : (FreeGroup.lift (Sum.elim PresentedGroup.of f)).comp
        (FreeGroup.map Sum.inl) = PresentedGroup.mk ({r} : Set (FreeGroup X)) :=
      FreeGroup.ext_hom _ _ fun x => by
        rw [MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of]
        rfl
    rw [← MonoidHom.comp_apply, this]
    exact PresentedGroup.one_of_mem (Set.mem_singleton _))

private theorem enlRet_inl {V : Type} (f : V → PresentedGroup ({r} : Set (FreeGroup X))) (x : X) :
    enlRet r f (PresentedGroup.of (Sum.inl x)) = PresentedGroup.of x :=
  PresentedGroup.toGroup.of _

private theorem enlRet_inr {V : Type} (f : V → PresentedGroup ({r} : Set (FreeGroup X))) (v : V) :
    enlRet r f (PresentedGroup.of (Sum.inr v)) = f v :=
  PresentedGroup.toGroup.of _

private theorem enlRet_incl {V : Type} (f : V → PresentedGroup ({r} : Set (FreeGroup X)))
    (g : PresentedGroup ({r} : Set (FreeGroup X))) : enlRet r f (enlIncl r V g) = g := by
  have : (enlRet r f).comp (enlIncl r V) = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro x
    rw [MonoidHom.comp_apply, enlIncl_of, enlRet_inl, MonoidHom.id_apply]
  exact congrArg (fun F => F g) this

private def val (w : List (X × Bool)) : PresentedGroup ({r} : Set (FreeGroup X)) :=
  PresentedGroup.mk _ (FreeGroup.mk w)

private theorem val_append (w w' : List (X × Bool)) : val r (w ++ w') = val r w * val r w' := by
  simp only [val]
  rw [← FreeGroup.mul_mk, _root_.map_mul]

private theorem val_nil : val r [] = 1 := _root_.map_one _

private theorem exists_val (g : PresentedGroup ({r} : Set (FreeGroup X))) : ∃ w, val r w = g := by
  classical
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ g
  exact ⟨w.toWord, by simp only [val, FreeGroup.mk_toWord]⟩

private theorem val_single (x : X) (b : Bool) :
    val r [(x, b)] = if b then PresentedGroup.of x else (PresentedGroup.of x)⁻¹ := by
  cases b
  · change PresentedGroup.mk _ (FreeGroup.mk [(x, false)]) =
      (PresentedGroup.mk _ (FreeGroup.of x))⁻¹
    rw [← _root_.map_inv]
    simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
  · rfl

private theorem exists_transitive (L : Subgroup (PresentedGroup ({r} : Set (FreeGroup X))))
    (hL : L.FG) :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Finite V) (D : Set (Enl r V)), D.Finite ∧
      (∀ y ∈ D, ∃ a ∈ Subgroup.closure (Set.range fun v : V => (PresentedGroup.of (Sum.inr v) :
          Enl r V)), ∃ b ∈ Subgroup.closure (Set.range fun v : V => (PresentedGroup.of (Sum.inr v) :
          Enl r V)), y = a * b ∨ ∃ x : X, y = a * PresentedGroup.of (Sum.inl x) * b ∨
            y = a * (PresentedGroup.of (Sum.inl x))⁻¹ * b) ∧
      ∃ (ρ : Subgroup.closure D →* L) (σ : L →* Subgroup.closure D), ∀ x, ρ (σ x) = x := by
  classical
  obtain ⟨S', hS, hSfin⟩ := (Subgroup.fg_iff _).mp hL
  obtain ⟨S, rfl⟩ := hSfin.exists_finset_coe
  choose wd hwd using exists_val r
  let V : Finset (List (X × Bool)) := S.biUnion fun s => (wd s).inits.toFinset
  have hVpre : ∀ w w', w ++ w' ∈ V → w ∈ V := by
    intro w w' h
    simp only [V, Finset.mem_biUnion, List.mem_toFinset, List.mem_inits] at h ⊢
    obtain ⟨s, hs, h⟩ := h
    exact ⟨s, hs, (List.prefix_append w w').trans h⟩
  have hVwd : ∀ s ∈ S, wd s ∈ V := by
    intro s hs
    simp only [V, Finset.mem_biUnion, List.mem_toFinset, List.mem_inits]
    exact ⟨s, hs, List.prefix_rfl⟩
  let fr : V → PresentedGroup ({r} : Set (FreeGroup X)) := fun v => (val r v.1)⁻¹
  let Zs : Subgroup (Enl r V) :=
    Subgroup.closure (Set.range fun v : V => (PresentedGroup.of (Sum.inr v) : Enl r V))
  let z : List (X × Bool) → Enl r V := fun w =>
    if w = [] then 1 else if h : w ∈ V then PresentedGroup.of (Sum.inr ⟨w, h⟩) else 1
  have hz_nil : z [] = 1 := by simp [z]
  have hzZ : ∀ w, z w ∈ Zs := by
    intro w
    simp only [z]
    split_ifs with h1 h2
    · exact Zs.one_mem
    · exact Subgroup.subset_closure ⟨⟨w, h2⟩, rfl⟩
    · exact Zs.one_mem
  have hretz : ∀ w ∈ V, enlRet r fr (z w) = (val r w)⁻¹ := by
    intro w hw
    by_cases h : w = []
    · subst h; rw [hz_nil, _root_.map_one, val_nil, inv_one]
    · simp only [z, h, ite_false, hw, dite_true]
      exact enlRet_inr r fr ⟨w, hw⟩
  let u : List (X × Bool) → Enl r V := fun v =>
    (z v.dropLast)⁻¹ * enlIncl r V (val r (v.drop (v.length - 1))) * z v
  have hu : ∀ w a, u (w ++ [a]) = (z w)⁻¹ * enlIncl r V (val r [a]) * z (w ++ [a]) := by
    intro w a
    simp [u]
  have hu_nil : u [] = 1 := by simp [u, hz_nil, val_nil]
  let D : Set (Enl r V) := (u '' (V : Set _)) ∪ ((fun s => (z (wd s))⁻¹) '' (S : Set _))
  have hDfin : D.Finite := (V.finite_toSet.image _).union (S.finite_toSet.image _)
  refine ⟨V, inferInstance, inferInstance, D, hDfin, ?_, ?_⟩
  · rintro y (⟨v, hv, rfl⟩ | ⟨s, hs, rfl⟩)
    · rcases List.eq_nil_or_concat' v with rfl | ⟨w, a, rfl⟩
      · exact ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, Or.inl (by rw [hu_nil, mul_one])⟩
      · refine ⟨(z w)⁻¹, Subgroup.inv_mem _ (hzZ w), z (w ++ [a]), hzZ _, Or.inr ?_⟩
        obtain ⟨x, b⟩ := a
        refine ⟨x, ?_⟩
        rw [hu, val_single]
        cases b
        · right
          simp only [Bool.false_eq_true, ite_false, _root_.map_inv, enlIncl_of]
        · left
          simp only [ite_true, enlIncl_of]
    · exact ⟨(z (wd s))⁻¹, Subgroup.inv_mem _ (hzZ _), 1, Subgroup.one_mem _,
        Or.inl (mul_one _).symm⟩
  · -- the retraction
    have hpre : ∀ v, v ∈ V → enlIncl r V (val r v) * z v ∈ Subgroup.closure D := by
      intro v
      induction v using List.reverseRecOn with
      | nil => intro _; rw [val_nil, _root_.map_one, hz_nil, one_mul]; exact Subgroup.one_mem _
      | append_singleton w a ih =>
        intro hv
        have h1 := ih (hVpre w [a] hv)
        have h2 : u (w ++ [a]) ∈ Subgroup.closure D :=
          Subgroup.subset_closure (Or.inl ⟨_, hv, rfl⟩)
        have h3 : enlIncl r V (val r (w ++ [a])) * z (w ++ [a]) =
            enlIncl r V (val r w) * z w * u (w ++ [a]) := by
          rw [hu, val_append, _root_.map_mul]
          group
        rw [h3]
        exact Subgroup.mul_mem _ h1 h2
    have hSmem : ∀ g ∈ Subgroup.closure (S : Set _), enlIncl r V g ∈ Subgroup.closure D := by
      intro g hg
      have hle : Subgroup.closure (S : Set (PresentedGroup ({r} : Set (FreeGroup X)))) ≤
          (Subgroup.closure D).comap (enlIncl r V) := by
        rw [Subgroup.closure_le]
        intro s hs
        have h1 := hpre _ (hVwd s hs)
        have h2 : (z (wd s))⁻¹ ∈ Subgroup.closure D := Subgroup.subset_closure (Or.inr ⟨s, hs, rfl⟩)
        have h3 := Subgroup.mul_mem _ h1 h2
        rw [mul_inv_cancel_right, hwd] at h3
        exact h3
      exact hle hg
    have hDret : ∀ y ∈ Subgroup.closure D, enlRet r fr y ∈
        Subgroup.closure (S : Set (PresentedGroup ({r} : Set (FreeGroup X)))) := by
      intro y hy
      have hle : Subgroup.closure D ≤ (Subgroup.closure
          (S : Set (PresentedGroup ({r} : Set (FreeGroup X))))).comap (enlRet r fr) := by
        rw [Subgroup.closure_le]
        rintro y (⟨v, hv, rfl⟩ | ⟨s, hs, rfl⟩)
        · rw [SetLike.mem_coe, Subgroup.mem_comap]
          rcases List.eq_nil_or_concat' v with rfl | ⟨w, a, rfl⟩
          · rw [hu_nil, _root_.map_one]; exact Subgroup.one_mem _
          · have hw : w ∈ V := hVpre w [a] hv
            rw [hu, _root_.map_mul, _root_.map_mul, _root_.map_inv, hretz w hw, hretz _ hv,
              enlRet_incl, val_append, inv_inv, mul_inv_cancel]
            exact Subgroup.one_mem _
        · rw [SetLike.mem_coe, Subgroup.mem_comap, _root_.map_inv, hretz _ (hVwd s hs), inv_inv,
            hwd]
          exact Subgroup.subset_closure hs
      exact hle hy
    refine ⟨((enlRet r fr).comp (Subgroup.closure D).subtype).codRestrict _ (fun y => ?_),
      ((enlIncl r V).comp (Subgroup.subtype _)).codRestrict _ (fun g => ?_), fun x => ?_⟩
    · rw [← hS]; exact hDret y y.2
    · exact hSmem g (hS ▸ g.2)
    · apply Subtype.ext
      exact enlRet_incl r fr x

end Transitive

section Step

universe u

private theorem fp_augIdeal_of_kerFG (K : Type u) [Field K] {G G' : Type} [Group G] [Group G']
    (e : G ≃* G') (h : KerFG (MonoidAlgebra K G)) (M : Subgroup G') (hM : M.FG) :
    Module.FinitePresentation (MonoidAlgebra K M) (augIdeal K M) := by
  have : Group.FG M := (Group.fg_iff_subgroup_fg M).mpr hM
  have h1 : KerFG (MonoidAlgebra K G') :=
    kerFG_of_ringEquiv (MonoidAlgebra.domCongr K K e).toRingEquiv h
  exact finitePresentation_of_kerFG (kerFG_subgroup h1 M) _ (augIdeal_fg K)

variable (K : Type u) [Field K] [CharZero K] {X : Type} [DecidableEq X] [Finite X]

-- The zero-exponent step of the induction for group coherence.
theorem coh_step
    (hK : ∀ (Y : Type) [DecidableEq Y] [Finite Y] (s : FreeGroup Y),
      KerFG (MonoidAlgebra K (PresentedGroup ({s} : Set (FreeGroup Y)))))
    (r : FreeGroup X) (hr : IsCyclicallyReduced r.toWord) (t : X)
    (hσ : (toSplit t r).right = 1) (hx : ∃ p ∈ r.toWord, p.1 ≠ t)
    (IH : ∀ (W : Type) [DecidableEq W] [Finite W] (s : FreeGroup W),
      IsCyclicallyReduced s.toWord → s.toWord.length = r.toWord.countP (fun p => p.1 ≠ t) →
        Coh (PresentedGroup ({s} : Set (FreeGroup W)))) :
    Coh (PresentedGroup ({r} : Set (FreeGroup X))) := by
  classical
  intro L hL
  obtain ⟨V, _, _, D, hDfin, hDform, ρ, σ, hρσ⟩ := exists_transitive r L hL
  set r' : FreeGroup (X ⊕ V) := FreeGroup.map Sum.inl r with hr'def
  have hw : r'.toWord = r.toWord.map fun p => (Sum.inl p.1, p.2) :=
    toWord_map Sum.inl Sum.inl_injective r
  have hr' : IsCyclicallyReduced r'.toWord := by
    rw [hw]
    exact (isCyclicallyReduced_map_iff Sum.inl Sum.inl_injective _).mpr hr
  have hσ' : (toSplit (Sum.inl t) r').right = 1 := by
    rw [toSplit_right_eq, hr'def, expSumHom_map Sum.inl Sum.inl_injective, ← toSplit_right_eq, hσ]
  have hx' : ∃ p ∈ r'.toWord, p.1 ≠ Sum.inl t := by
    obtain ⟨p, hp, hpt⟩ := hx
    refine ⟨(Sum.inl p.1, p.2), ?_, fun h => hpt (Sum.inl_injective h)⟩
    rw [hw]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  obtain ⟨W, _, _, rI, A, B, φ, e, hcr, hlen, het, hex, -⟩ :=
    exists_magnus_hnn r' hr' (Sum.inl t) hσ' hx'
  have hlen' : rI.toWord.length = r.toWord.countP (fun p => p.1 ≠ t) := by
    rw [hlen, hw, List.countP_map]
    congr 1
    funext p
    simp
  have hcoh := IH W rI hcr hlen'
  -- the image of the enlarged subgroup in the HNN extension
  let R := (HNNExtension.of : PresentedGroup ({rI} : Set (FreeGroup W)) →*
    HNNExtension (PresentedGroup ({rI} : Set (FreeGroup W))) A B φ).range
  let good : HNNExtension (PresentedGroup ({rI} : Set (FreeGroup W))) A B φ → Prop := fun y =>
    y ∈ R ∨ ∃ h h', y = HNNExtension.of h * HNNExtension.t * HNNExtension.of h'
  have hZs : ∀ a ∈ Subgroup.closure (Set.range fun v : V => (PresentedGroup.of (Sum.inr v) :
      Enl r V)), e a ∈ R := by
    intro a ha
    have hle : Subgroup.closure (Set.range fun v : V => (PresentedGroup.of (Sum.inr v) :
        Enl r V)) ≤ R.comap e.toMonoidHom := by
      rw [Subgroup.closure_le]
      rintro _ ⟨v, rfl⟩
      obtain ⟨h, hh⟩ := hex (Sum.inr v) (by simp)
      exact ⟨h, hh.symm⟩
    exact hle ha
  have hgood : ∀ y ∈ D, good (e y) ∨ good (e y)⁻¹ := by
    intro y hy
    obtain ⟨a, ha, b, hb, hyab⟩ := hDform y hy
    have ha' := hZs a ha
    have hb' := hZs b hb
    rcases hyab with rfl | ⟨x, hyx⟩
    · left; left
      rw [_root_.map_mul]
      exact R.mul_mem ha' hb'
    · by_cases hxt : x = t
      · subst hxt
        obtain ⟨h, hh⟩ := ha'
        obtain ⟨h', hh'⟩ := hb'
        rcases hyx with rfl | rfl
        · left; right
          refine ⟨h, h', ?_⟩
          rw [_root_.map_mul, _root_.map_mul, hh, hh', het]
        · right; right
          refine ⟨h'⁻¹, h⁻¹, ?_⟩
          rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, het, _root_.map_inv, _root_.map_inv,
            hh, hh']
          group
      · obtain ⟨h, hh⟩ := hex (Sum.inl x) (fun h => hxt (Sum.inl_injective h))
        have hxR : e (PresentedGroup.of (Sum.inl x)) ∈ R := ⟨h, hh.symm⟩
        left; left
        rcases hyx with rfl | rfl
        · rw [_root_.map_mul, _root_.map_mul]
          exact R.mul_mem (R.mul_mem ha' hxR) hb'
        · rw [_root_.map_mul, _root_.map_mul, _root_.map_inv]
          exact R.mul_mem (R.mul_mem ha' (R.inv_mem hxR)) hb'
  let M := (Subgroup.closure D).map e.toMonoidHom
  let D₂ : Set (HNNExtension (PresentedGroup ({rI} : Set (FreeGroup W))) A B φ) :=
    {y | (y ∈ e '' D ∨ y⁻¹ ∈ e '' D) ∧ good y}
  have hD₂fin : D₂.Finite := by
    refine ((hDfin.image e).union ((hDfin.image e).image fun y => y⁻¹)).subset ?_
    rintro y ⟨hy | hy, -⟩
    · exact Or.inl hy
    · exact Or.inr ⟨y⁻¹, hy, inv_inv y⟩
  have hM : Subgroup.closure D₂ = M := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro y ⟨⟨d, hd, rfl⟩ | ⟨d, hd, hdy⟩, -⟩
      · exact ⟨d, Subgroup.subset_closure hd, rfl⟩
      · refine ⟨d⁻¹, Subgroup.inv_mem _ (Subgroup.subset_closure hd), ?_⟩
        change e d⁻¹ = y
        rw [_root_.map_inv, hdy, inv_inv]
    · change (Subgroup.closure D).map e.toMonoidHom ≤ _
      rw [MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨d, hd, rfl⟩
      change e d ∈ Subgroup.closure D₂
      rcases hgood d hd with h | h
      · exact Subgroup.subset_closure ⟨Or.inl ⟨d, hd, rfl⟩, h⟩
      · have : (e d)⁻¹ ∈ Subgroup.closure D₂ :=
          Subgroup.subset_closure ⟨Or.inr ⟨d, hd, (inv_inv _).symm⟩, h⟩
        exact (Subgroup.inv_mem_iff _).mp this
  have hMfg : M.FG := (Subgroup.fg_iff _).mpr ⟨D₂, hM, hD₂fin⟩
  have hMfp : Group.IsFinitelyPresented M :=
    isFinitelyPresented_subgroup_hnn K φ M D₂ hD₂fin hM (fun y hy => hy.2) hcoh
      (fp_augIdeal_of_kerFG K e (hK _ r') M hMfg)
  have hDfp : Group.IsFinitelyPresented (Subgroup.closure D) :=
    Group.IsFinitelyPresented.equiv
      ((Subgroup.closure D).equivMapOfInjective e.toMonoidHom e.injective).symm
  exact isFinitelyPresented_of_retract ρ σ hρσ

end Step

end MathlibExt.GroupTheory.OneRelatorCoherence.Internal.GroupCoherence
