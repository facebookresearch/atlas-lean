/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SmallEtaleLocallyConstant
public import MathlibExt.CategoryTheory.Sites.SheafTorsor

/-!
# A Galois covering is an étale torsor

Let `X` be a scheme and `M` a type with a zero and an addition. A Galois covering of `X` with
group `M` (`AlgebraicGeometry.Scheme.Etale.GaloisCovering`) is an étale `X`-scheme `P`, surjective
onto `X`, with a right action of `M` by automorphisms over `X` such that `P × M ⟶ P ×_X P`,
`(p, m) ↦ (p, p · m)`, is an isomorphism. The covering and the action lemmas use only the zero
and the addition of `M`; the usual setting, `M` an abelian group, is the special case needed for
the torsor below.

* `AlgebraicGeometry.Scheme.Etale.GaloisCovering.smul`: a locally constant function `s : U → M`
  acts on a point `p : U ⟶ P` over `X`, by the action of `m` on the clopen piece where `s = m`.
* `AlgebraicGeometry.Scheme.Etale.GaloisCovering.torsor`: for `M` an abelian group and an
  `R`-module, **the sheaf `U ↦ Hom_X(U, P)` on the small étale site is a torsor under the sheaf
  of locally constant `M`-valued functions**. For every point `p` the map `s ↦ p · s` is
  bijective, by the isomorphism `P × M ≅ P ×_X P`, and `P` has points locally, as `U ×_X P ⟶ U`
  is an étale covering with a point of `P`.

By `AlgebraicGeometry.Scheme.Etale.constantSheafIsoLocallyConstantModule`, the sheaf of locally
constant functions is the constant sheaf on `M`.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Etale

variable {X : Scheme.{u}} {N : Type u}

-- Morphisms out of an `X`-scheme agree if they agree on the clopen pieces of a locally constant
-- function.
lemma eq_of_fiber_ι {T : Over X} (t : LocallyConstant T.left N) {Z : Scheme.{u}}
    {a b : T.left ⟶ Z} (h : ∀ n, (Scheme.locallyConstantFiber t n).ι ≫ a =
      (Scheme.locallyConstantFiber t n).ι ≫ b) : a = b := by
  rw [← cancel_epi (Scheme.locallyConstantDecomp t)]
  refine Sigma.hom_ext _ _ fun n ↦ ?_
  simpa [Scheme.locallyConstantDecomp] using h n

-- Morphisms out of `U` agree if they agree on the clopen pieces of a locally constant function.
lemma hom_ext_of_fiber {U V : X.Etale} (t : LocallyConstant U.left N) {a b : U ⟶ V}
    (h : ∀ n, fiberHom U t n ≫ a = fiberHom U t n ≫ b) : a = b :=
  MorphismProperty.Over.Hom.ext
    (eq_of_fiber_ι (T := (Etale.forget X).obj U) t fun n ↦ congr_arg (fun f ↦ f.left) (h n))

section

variable (X) (M : Type u) [Zero M] [Add M]

/-- A **Galois covering** of `X` with group `M`: an étale `X`-scheme `P`, surjective onto `X`,
with a right action `m ↦ act m` of `M` by automorphisms over `X`, such that the morphism
`P × M = ∐_{m ∈ M} P ⟶ P ×_X P` given by `(p, m) ↦ (p, p · m)` is an isomorphism. Only the zero
and the addition of `M` are used; `M` an abelian group is the usual case. -/
structure GaloisCovering where
  /-- The covering space. -/
  P : X.Etale
  /-- The action of `M`. -/
  act : M → (P ⟶ P)
  act_zero : act 0 = 𝟙 P
  act_add : ∀ m m', act (m + m') = act m ≫ act m'
  surjective : Surjective P.hom
  isIso_desc : IsIso (Sigma.desc fun m : M ↦ pullback.lift (𝟙 P.left) (act m).left
    ((Category.id_comp _).trans (MorphismProperty.Over.w (act m)).symm))

variable {X M} (G : GaloisCovering X M)

namespace GaloisCovering

-- The comparison morphism `∐_{m ∈ M} P ⟶ P ×_X P`.
noncomputable def desc : (∐ fun _ : M ↦ G.P.left) ⟶ pullback G.P.hom G.P.hom :=
  Sigma.desc fun m : M ↦ pullback.lift (𝟙 G.P.left) (G.act m).left
    ((Category.id_comp _).trans (MorphismProperty.Over.w (G.act m)).symm)

instance : IsIso G.desc := G.isIso_desc

-- Its first component is the codiagonal.
@[reassoc (attr := simp)]
lemma desc_fst : G.desc ≫ pullback.fst _ _ = Sigma.desc fun _ : M ↦ 𝟙 G.P.left := by
  ext m
  simp [desc]

-- The underlying morphism of the action of a locally constant function: `p` followed by the
-- action of `m` on the piece where the function is `m`.
noncomputable def smulLeft {T : Over X} (p : T.left ⟶ G.P.left) (s : LocallyConstant T.left M) :
    T.left ⟶ G.P.left :=
  inv (Scheme.locallyConstantDecomp s) ≫
    Sigma.desc fun m ↦ (Scheme.locallyConstantFiber s m).ι ≫ p ≫ (G.act m).left

-- `smulLeft` on the piece where the function is `m`.
@[reassoc]
lemma ι_smulLeft {T : Over X} (p : T.left ⟶ G.P.left) (s : LocallyConstant T.left M) (m : M) :
    (Scheme.locallyConstantFiber s m).ι ≫ G.smulLeft p s =
      (Scheme.locallyConstantFiber s m).ι ≫ p ≫ (G.act m).left := by
  have : (Scheme.locallyConstantFiber s m).ι =
      Sigma.ι _ m ≫ Scheme.locallyConstantDecomp s := by
    simp [Scheme.locallyConstantDecomp]
  rw [this, Category.assoc, smulLeft, IsIso.hom_inv_id_assoc, Sigma.ι_comp_desc, ← this]

/-- The action of a locally constant function `s : U → M` on a point `p : U ⟶ P` of a Galois
covering over `X`: on the clopen piece of `U` where `s = m`, it is `p` followed by the action of
`m`. -/
noncomputable def smul {U : X.Etale} (p : U ⟶ G.P) (s : LocallyConstant U.left M) : U ⟶ G.P :=
  MorphismProperty.Over.homMk (G.smulLeft (T := (Etale.forget X).obj U) p.left s)
    (eq_of_fiber_ι (T := (Etale.forget X).obj U) s fun m ↦
      (G.ι_smulLeft_assoc (T := (Etale.forget X).obj U) p.left s m G.P.hom).trans (by simp))

-- On a piece where `s` is `m`, the action of `s` is the action of `m`.
@[reassoc]
lemma comp_smul {U V : X.Etale} (p : U ⟶ G.P) (s : LocallyConstant U.left M) (g : V ⟶ U)
    (m : M) (h : ∀ y, s (g.left y) = m) : g ≫ G.smul p s = g ≫ p ≫ G.act m := by
  refine MorphismProperty.Over.Hom.ext ?_
  have hr : Set.range g.left ⊆
      Set.range (Scheme.locallyConstantFiber (T := U.toComma) s m).ι := by
    rintro _ ⟨y, rfl⟩
    exact (Scheme.Opens.range_ι _).symm.subset
      (show g.left y ∈ (Scheme.locallyConstantFiber (T := U.toComma) s m : Set U.left) from h y)
  have hl := IsOpenImmersion.lift_fac _ _ hr
  change g.left ≫ G.smulLeft (T := U.toComma) p.left s =
    g.left ≫ p.left ≫ (G.act m).left
  calc g.left ≫ G.smulLeft (T := U.toComma) p.left s
      = (IsOpenImmersion.lift _ _ hr ≫
          (Scheme.locallyConstantFiber (T := U.toComma) s m).ι) ≫
          G.smulLeft (T := U.toComma) p.left s := congrArg (· ≫ _) hl.symm
    _ = IsOpenImmersion.lift _ _ hr ≫
          (Scheme.locallyConstantFiber (T := U.toComma) s m).ι ≫ p.left ≫
            (G.act m).left :=
        (Category.assoc _ _ _).trans
          (congrArg _ (G.ι_smulLeft (T := U.toComma) p.left s m))
    _ = g.left ≫ p.left ≫ (G.act m).left :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hl)

-- The zero function acts trivially.
lemma smul_zero {U : X.Etale} (p : U ⟶ G.P) : G.smul p 0 = p :=
  hom_ext_of_fiber (0 : LocallyConstant U.left M) fun _ ↦ by
    rw [G.comp_smul p 0 _ 0 fun _ ↦ rfl, G.act_zero, Category.comp_id]

-- The action is a right action.
lemma smul_add {U : X.Etale} (p : U ⟶ G.P) (s s' : LocallyConstant U.left M) :
    G.smul p (s + s') = G.smul (G.smul p s) s' := by
  let t : LocallyConstant U.left (M × M) :=
    ⟨fun x ↦ (s x, s' x), s.isLocallyConstant.prodMk s'.isLocallyConstant⟩
  refine hom_ext_of_fiber t fun n ↦ ?_
  have h₁ y : s ((fiberHom U t n).left y) = n.1 :=
    congr_arg Prod.fst (LocallyConstant.congr_fun (comap_fiberHom U t n) y)
  have h₂ y : s' ((fiberHom U t n).left y) = n.2 :=
    congr_arg Prod.snd (LocallyConstant.congr_fun (comap_fiberHom U t n) y)
  rw [G.comp_smul p _ _ (n.1 + n.2) fun y ↦ by simp [h₁, h₂], G.comp_smul _ _ _ n.2 h₂,
    G.comp_smul_assoc p s _ n.1 h₁, G.act_add]

-- The action commutes with restriction.
lemma comp_smul_eq {U V : X.Etale} (p : U ⟶ G.P) (s : LocallyConstant U.left M) (f : V ⟶ U) :
    f ≫ G.smul p s = G.smul (f ≫ p) (s.comap ⟨f.left, f.left.continuous⟩) := by
  refine hom_ext_of_fiber (s.comap ⟨f.left, f.left.continuous⟩) fun m ↦ ?_
  have h y : (s.comap ⟨f.left, f.left.continuous⟩)
      ((fiberHom V (s.comap ⟨f.left, f.left.continuous⟩) m).left y) = m :=
    LocallyConstant.congr_fun (comap_fiberHom V _ m) y
  rw [← Category.assoc, G.comp_smul p s _ m h, G.comp_smul _ _ _ m h]
  simp

-- Two elements of `M` acting in the same way on a point over a nonempty scheme are equal.
lemma eq_of_comp_act {V : X.Etale} (q : V ⟶ G.P) (y : V.left) {m m' : M}
    (h : q ≫ G.act m = q ≫ G.act m') : m = m' := by
  have h₁ : q.left ≫ Sigma.ι (fun _ : M ↦ G.P.left) m =
      q.left ≫ Sigma.ι (fun _ : M ↦ G.P.left) m' := by
    rw [← cancel_mono G.desc]
    refine pullback.hom_ext ?_ ?_
    · simp [desc]
    · have h' : q.left ≫ (G.act m).left = q.left ≫ (G.act m').left :=
        congr_arg (fun f ↦ f.left) h
      simpa [desc] using h'
  calc m = Scheme.constantIndex G.P.left M (Sigma.ι (fun _ : M ↦ G.P.left) m (q.left y)) :=
        (Scheme.constantIndex_ι m _).symm
    _ = Scheme.constantIndex G.P.left M (Sigma.ι (fun _ : M ↦ G.P.left) m' (q.left y)) := by
        rw [← Scheme.Hom.comp_apply, h₁, Scheme.Hom.comp_apply]
    _ = m' := Scheme.constantIndex_ι m' _

-- The action on a point is injective.
lemma smul_injective {U : X.Etale} (p : U ⟶ G.P) : Function.Injective (G.smul p) := by
  intro s s' hs
  ext x
  let t : LocallyConstant U.left (M × M) :=
    ⟨fun x ↦ (s x, s' x), s.isLocallyConstant.prodMk s'.isLocallyConstant⟩
  obtain ⟨y, -⟩ := (Scheme.Opens.range_ι
    (Scheme.locallyConstantFiber (T := U.toComma) t (t x))).symm.subset
    (show x ∈ (Scheme.locallyConstantFiber (T := U.toComma) t (t x) : Set U.left) from rfl)
  have h₁ y : s ((fiberHom U t (t x)).left y) = s x :=
    congr_arg Prod.fst (LocallyConstant.congr_fun (comap_fiberHom U t (t x)) y)
  have h₂ y : s' ((fiberHom U t (t x)).left y) = s' x :=
    congr_arg Prod.snd (LocallyConstant.congr_fun (comap_fiberHom U t (t x)) y)
  refine G.eq_of_comp_act (fiberHom U t (t x) ≫ p) y ?_
  rw [Category.assoc, Category.assoc, ← G.comp_smul p s _ _ h₁, ← G.comp_smul p s' _ _ h₂, hs]

-- The action on a point is surjective.
lemma smul_surjective {U : X.Etale} (p : U ⟶ G.P) : Function.Surjective (G.smul p) := by
  intro q
  let g : U.left ⟶ ∐ fun _ : M ↦ G.P.left :=
    pullback.lift p.left q.left
      ((MorphismProperty.Over.w p).trans (MorphismProperty.Over.w q).symm) ≫ inv G.desc
  have hg : g ≫ Sigma.desc (fun _ : M ↦ 𝟙 G.P.left) = (Over.mk p.left).hom := by
    rw [← G.desc_fst]
    simp [g, -desc_fst]
  refine ⟨(Scheme.constantIndex G.P.left M).comap ⟨g, g.continuous⟩, ?_⟩
  refine hom_ext_of_fiber ((Scheme.constantIndex G.P.left M).comap ⟨g, g.continuous⟩)
    fun n ↦ ?_
  rw [G.comp_smul p _ _ n (fun y ↦ LocallyConstant.congr_fun (comap_fiberHom U _ n) y)]
  refine MorphismProperty.Over.Hom.ext ?_
  change (Scheme.locallyConstantFiber (T := U.toComma)
        ((Scheme.constantIndex G.P.left M).comap ⟨g, g.continuous⟩) n).ι ≫
      p.left ≫ (G.act n).left =
    (Scheme.locallyConstantFiber (T := U.toComma)
      ((Scheme.constantIndex G.P.left M).comap ⟨g, g.continuous⟩) n).ι ≫ q.left
  have key := Scheme.ι_eq_of_constantIndex (T := Over.mk p.left) g hg n
    (Scheme.locallyConstantFiber (T := U.toComma)
      ((Scheme.constantIndex G.P.left M).comap ⟨g, g.continuous⟩) n)
    (fun _ hx ↦ hx)
  have := congr_arg (· ≫ G.desc ≫ pullback.snd _ _) key
  simpa [g, desc] using this.symm

-- Every étale `X`-scheme `U` is covered by `U ×_X P`, which maps to `P`.
lemma exists_cover (U : X.Etale) :
    ∃ (W : X.Etale) (f : W ⟶ U), Nonempty (W ⟶ G.P) ∧
      Sieve.ofArrows (fun _ : PUnit.{u + 2} ↦ W) (fun _ ↦ f) ∈ X.smallEtaleTopology U := by
  have := G.surjective
  refine ⟨Etale.mk (pullback.fst U.hom G.P.hom ≫ U.hom),
    MorphismProperty.Over.homMk (pullback.fst U.hom G.P.hom),
    ⟨MorphismProperty.Over.homMk (pullback.snd U.hom G.P.hom) pullback.condition.symm⟩,
    (ofArrows_mem_smallEtaleTopology_iff _).mpr ?_⟩
  rw [Set.iUnion_const]
  exact Set.range_eq_univ.mpr (pullback.fst U.hom G.P.hom).surjective

end GaloisCovering

end

namespace GaloisCovering

variable {M : Type u} [AddCommGroup M] (G : GaloisCovering X M)
variable (R : Type (u + 1)) [Ring R] [Module R M]

/-- **The torsor of a Galois covering.** For a Galois covering `P` of `X` with group `M` and a ring
`R` over which `M` is a module, the `M`-torsor on the small étale site of `X` under the sheaf of
locally constant `M`-valued functions (`locallyConstantModuleSheaf`) whose sheaf of sets is
`U ↦ ULift Hom_X(U, P)` (the Yoneda sheaf of `P`, lifted to universe `u + 1`), on which a locally
constant function `s` acts on a point `p` by `GaloisCovering.smul p s`. -/
noncomputable def torsor : SheafTorsor (locallyConstantModuleSheaf X R M) where
  P := X.smallEtaleTopology.uliftYoneda.{u + 1}.obj G.P
  act _ p s := ULift.up (G.smul p.down s.down)
  act_zero _ p := ULift.ext (G.smul_zero p.down)
  act_add _ p s s' := ULift.ext (G.smul_add p.down s.down s'.down)
  act_map f p s := ULift.ext (G.comp_smul_eq p.down s.down f.unop)
  bijective _ p := Function.Bijective.comp Equiv.ulift.symm.bijective
    (Function.Bijective.comp (show Function.Bijective (G.smul p.down) from
      ⟨G.smul_injective p.down, G.smul_surjective p.down⟩) Equiv.ulift.bijective)
  locallyNonempty U := by
    obtain ⟨W, f, ⟨q⟩, hW⟩ := G.exists_cover U
    refine X.smallEtaleTopology.superset_covering ?_ hW
    rintro V g ⟨W', a, b, ⟨_⟩, rfl⟩
    exact ⟨ULift.up (a ≫ q)⟩

/-- The action of a locally constant function on a section of the torsor of a Galois covering is
`GaloisCovering.smul`. -/
@[simp]
lemma torsor_act (U : X.Etaleᵒᵖ) (p : (G.torsor R).P.obj.obj U)
    (s : (locallyConstantModuleSheaf X R M).obj.obj U) :
    (G.torsor R).act U p s = ULift.up (G.smul p.down s.down) :=
  rfl

end GaloisCovering

end AlgebraicGeometry.Scheme.Etale
