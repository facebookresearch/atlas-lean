/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Homotopy.Lifting
import MathlibExt.AlgebraicTopology.LocalCoefficientSystem
import MathlibExt.Topology.Covering.DeckTransformations

/-!
# Maps of coverings from monodromy on one fibre

Restriction to a fibre identifies maps of covering spaces with maps commuting with monodromy,
including when either total space is disconnected. For a single covering the corresponding
automorphism group is the centralizer of its monodromy permutations.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §1.3,
  “Representing Covering Spaces by Permutations”, pp. 68–70. Page numbers here are those of that
  edition.
* J. P. May, *A Concise Course in Algebraic Topology*, author's revised PDF
  (https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), Chapter 3, §7, the theorem
  on fibre restriction and its automorphism corollary, p. 29.
-/

open Set Function Topology CategoryTheory FundamentalGroup
open scoped Topology

noncomputable section

namespace IsCoveringMap

universe u v

variable {X : Type u} {E D : Type v} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace D]
  {p : E → X} {q : D → X} (hp : IsCoveringMap p) (hq : IsCoveringMap q)

private abbrev TransportMap := hp.monodromyFunctor ⟶ hq.monodromyFunctor

private def toTransportMap (f : C(E, D)) (hf : q ∘ f = p) : TransportMap hp hq where
  app x := ↾fun e ↦ ⟨f e.val, (congrFun hf _).trans e.2⟩
  naturality := by
    intro x y c
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective
      (show Path.Homotopic.Quotient x.as y.as from c)
    change Path.Homotopic.Quotient.mk γ = c at hγ
    subst c
    apply ConcreteCategory.hom_ext
    intro e
    apply Subtype.ext
    let L := hp.liftPath γ.toContinuousMap e.val (γ.source.trans e.2.symm)
    have hl : q ∘ (f.comp L) = γ := by
      change (q ∘ f) ∘ L = _
      rw [hf]
      exact hp.liftPath_lifts ..
    exact (hq.monodromy_eq_apply_one (e := ⟨f e.val, (congrFun hf _).trans e.2⟩) hl
      (congrArg f (hp.liftPath_zero ..))).symm

variable (a : TransportMap hp hq)

private def totalMap (e : E) : D := (a.app ⟨p e⟩ ⟨e, rfl⟩).val

private lemma totalMap_at {x : X} (e : p ⁻¹' {x}) : totalMap hp hq a e.val = (a.app ⟨x⟩ e).val := by
  rcases e with ⟨e, rfl : p e = x⟩
  rfl

-- If the entire path stays in one chart of the cover, its lift uses a single local inverse.
private lemma sheet_end {x y : X} (e : p ⁻¹' {x}) (c : Path x y)
    (hc : ∀ t, c t ∈ (hp.isLocalHomeomorph.localInverseAt e.val).source) :
    (hp.monodromy (.mk c) e).val = hp.isLocalHomeomorph.localInverseAt e.val y := by
  let i := hp.isLocalHomeomorph.localInverseAt e.val
  let l : C(unitInterval, E) := ⟨i ∘ c, i.continuousOn.comp_continuous c.continuous hc⟩
  have h0 : l 0 = e.val := (congrArg i (c.source.trans e.2.symm)).trans
    hp.isLocalHomeomorph.localInverseAt_apply_self
  have ht := hp.monodromy_eq_apply_one (e := e) (Γ := l)
    (funext fun t ↦ hp.isLocalHomeomorph.apply_localInverseAt_of_mem (hc t)) h0
  exact ht.trans (congrArg i c.target)

private lemma continuous_totalMap [LocallyPathConnectedSpace X] :
    Continuous (totalMap hp hq a) := by
  apply continuous_iff_continuousAt.mpr
  intro e
  let z : p ⁻¹' {p e} := ⟨e, rfl⟩
  let z' : q ⁻¹' {p e} := a.app ⟨p e⟩ z
  let i := hp.isLocalHomeomorph.localInverseAt e
  let j := hq.isLocalHomeomorph.localInverseAt z'.val
  have hi : p e ∈ i.source := hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have hj : p e ∈ j.source := z'.2 ▸ hq.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  obtain ⟨U, ⟨hU, heU, conn⟩, hsub⟩ := (isOpen_isPathConnected_basis (p e)).mem_iff.mp
    ((i.open_source.inter j.open_source).mem_nhds ⟨hi, hj⟩)
  apply ((j.continuousAt hj).comp hp.continuous.continuousAt).congr_of_eventuallyEq
  filter_upwards [(hU.preimage hp.continuous).mem_nhds heU,
    i.open_target.mem_nhds hp.isLocalHomeomorph.self_mem_localInverseAt_target] with w hw hwi
  obtain ⟨c, hc⟩ := conn.joinedIn _ heU _ hw
  let d : Path.Homotopic.Quotient (p e) (p w) := .mk c
  have e1 : hp.monodromy d z = ⟨w, rfl⟩ := by
    apply Subtype.ext
    have hiw : i.symm w = p w := congrFun (hp.isLocalHomeomorph.localInverseAt_symm e) w
    exact (sheet_end hp z c fun t ↦ (hsub (hc t)).1).trans
      ((congrArg i hiw.symm).trans (i.right_inv hwi))
  have h := congrArg (fun f : hp.monodromyFunctor.obj ⟨p e⟩ ⟶ hq.monodromyFunctor.obj ⟨p w⟩ ↦ f z)
    (a.naturality (X := ⟨p e⟩) (Y := ⟨p w⟩) d)
  change a.app ⟨p w⟩ (hp.monodromy d z) = hq.monodromy d z' at h
  rw [e1] at h
  exact (congrArg Subtype.val h).trans (sheet_end hq z' c fun t ↦ (hsub (hc t)).2)

variable [PathConnectedSpace X] (x : X)

private abbrev restrictLoops :=
  ((LocalCoefficientSystem.basedLoopsEquivalence x).congrLeft (E := Type v)).inverse

private def extendTransport (f : p ⁻¹' {x} → q ⁻¹' {x})
    (hf : ∀ (g : FundamentalGroup X x) e,
      f (hp.monodromy g.asHom e) = hq.monodromy g.asHom (f e)) :
    TransportMap hp hq :=
  let b : (restrictLoops x).obj hp.monodromyFunctor ⟶ (restrictLoops x).obj hq.monodromyFunctor := {
    app := fun _ ↦ ↾f
    naturality := fun _ _ g ↦ ConcreteCategory.hom_ext _ _ (hf g) }
  (restrictLoops x).preimage b

private lemma extend_app (f : p ⁻¹' {x} → q ⁻¹' {x}) (hf) (e : p ⁻¹' {x}) :
    (extendTransport hp hq x f hf).app ⟨x⟩ e = f e := by
  unfold extendTransport
  exact congrArg (fun k : (restrictLoops x).obj hp.monodromyFunctor ⟶
    (restrictLoops x).obj hq.monodromyFunctor ↦ k.app (SingleObj.star _) e)
    ((restrictLoops x).map_preimage _)

include hp hq in
private lemma agree {f f' : C(E, D)} (hf : q ∘ f = p) (hf' : q ∘ f' = p)
    (he : ∀ e : p ⁻¹' {x}, f e.val = f' e.val) : f = f' := by
  have hn : toTransportMap hp hq f hf = toTransportMap hp hq f' hf' := by
    apply (restrictLoops x).map_injective
    apply NatTrans.ext
    funext t
    apply ConcreteCategory.hom_ext
    exact fun e ↦ Subtype.ext (he e)
  ext e
  exact congrArg (fun a : TransportMap hp hq ↦ (a.app ⟨p e⟩ ⟨e, rfl⟩).val) hn

variable [LocallyPathConnectedSpace X]

private lemma extendMap (f : p ⁻¹' {x} → q ⁻¹' {x})
    (hf : ∀ (g : FundamentalGroup X x) e,
      f (hp.monodromy g.asHom e) = hq.monodromy g.asHom (f e)) :
    ∃ F : C(E, D), q ∘ F = p ∧ ∀ e : p ⁻¹' {x}, F e.val = (f e).val := by
  let a := extendTransport hp hq x f hf
  let F : C(E, D) := ⟨totalMap hp hq a, continuous_totalMap hp hq a⟩
  refine ⟨F, funext fun e ↦ (a.app ⟨p e⟩ ⟨e, rfl⟩).2, fun z ↦ ?_⟩
  exact (totalMap_at hp hq a z).trans (congrArg Subtype.val (extend_app hp hq x f hf z))

/-- **Maps of coverings are determined by equivariant maps on one fibre.** Let $p:E\to X$ and
$q:D\to X$ be coverings of a path-connected, locally path-connected space, and choose $x\in X$.
Restriction to $p^{-1}(x)$ gives a bijection between continuous maps $F:E\to D$ over $X$ and
functions $p^{-1}(x)\to q^{-1}(x)$ commuting with the actions of all based loop classes by
monodromy. The total spaces need not be connected.

Source: J. P. May, *A Concise Course in Algebraic Topology*,
[author's revised PDF](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf#page=37),
Chapter 3, §7, fibre-restriction theorem, p. 29, for connected coverings. Here arbitrary total
spaces are allowed. -/
public theorem exists_fibreRestrictionEquiv :
    ∃ R : {F : C(E, D) // q ∘ F = p} ≃ {f : p ⁻¹' {x} → q ⁻¹' {x} //
      ∀ g : FundamentalGroup X x, ∀ e, f (hp.monodromy g.asHom e) = hq.monodromy g.asHom (f e)},
      ∀ F e, ((R F).val e).val = F.val e.val := by
  let r (F : {F : C(E, D) // q ∘ F = p}) := (toTransportMap hp hq F.val F.2).app ⟨x⟩
  have hr (F) (g : FundamentalGroup X x) (e) :
      r F (hp.monodromy g.asHom e) = hq.monodromy g.asHom (r F e) := by
    let a := toTransportMap hp hq F.val F.2
    exact congrArg (fun k : hp.monodromyFunctor.obj ⟨x⟩ ⟶ hq.monodromyFunctor.obj ⟨x⟩ ↦ k e)
      (a.naturality (X := ⟨x⟩) (Y := ⟨x⟩) g.asHom)
  let R (F : {F : C(E, D) // q ∘ F = p}) : {f : p ⁻¹' {x} → q ⁻¹' {x} //
      ∀ (g : FundamentalGroup X x) e, f (hp.monodromy g.asHom e) = hq.monodromy g.asHom (f e)} :=
    ⟨fun e ↦ r F e, hr F⟩
  refine ⟨Equiv.ofBijective R ⟨?_, ?_⟩, fun _ _ ↦ rfl⟩
  · intro F G h
    exact Subtype.ext (agree hp hq x F.2 G.2 fun e ↦ congrArg (fun f ↦ (f.val e).val) h)
  · intro f
    obtain ⟨F, hF, he⟩ := extendMap hp hq x f.val f.2
    exact ⟨⟨F, hF⟩, Subtype.ext (funext fun e ↦ Subtype.ext (he e))⟩

/-- **Equivariant bijections of fibres extend uniquely to isomorphisms of coverings.**
Let $p:E\to X$ and $q:D\to X$ be coverings of a path-connected, locally path-connected space.
A specified bijection of their fibres over $x$ that intertwines the monodromy of every loop at
$x$ is the restriction of a unique homeomorphism $E\to D$ over $X$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=79),
online edition, §1.3, “Representing Covering Spaces by Permutations”, p. 70, for the extension
of the bijection over a semilocally simply connected base. Semilocal simple connectivity is not
needed here.

Source: J. P. May, *A Concise Course in Algebraic Topology*,
[author's revised PDF](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf#page=37),
Chapter 3, §7, p. 29, for uniqueness by fibre restriction in the case of connected covers.
Here the total spaces need not be connected. -/
public theorem existsUnique_homeomorph_of_monodromy (f : p ⁻¹' {x} ≃ q ⁻¹' {x})
    (hf : ∀ (g : FundamentalGroup X x) e,
      f (hp.monodromy g.asHom e) = hq.monodromy g.asHom (f e)) :
    ∃! F : E ≃ₜ D, q ∘ F = p ∧ ∀ e : p ⁻¹' {x}, F e.val = (f e).val := by
  obtain ⟨F, hF, he⟩ := extendMap hp hq x f hf
  have hh (g : FundamentalGroup X x) (d) :
      f.symm (hq.monodromy g.asHom d) = hp.monodromy g.asHom (f.symm d) := by
    apply f.injective
    rw [f.apply_symm_apply, hf, f.apply_symm_apply]
  obtain ⟨I, hI, hj⟩ := extendMap hq hp x f.symm hh
  have left : I.comp F = ContinuousMap.id E :=
    agree hp hp x (by change (p ∘ I) ∘ F = p; rw [hI, hF]) rfl fun z ↦ by
      change I (F z.val) = z.val
      rw [he, hj, f.symm_apply_apply]
  have right : F.comp I = ContinuousMap.id D :=
    agree hq hq x (by change (q ∘ F) ∘ I = q; rw [hF, hI]) rfl fun z ↦ by
      change F (I z.val) = z.val
      rw [hj, he, f.apply_symm_apply]
  let t : E ≃ₜ D := ⟨⟨F, I, fun e ↦ DFunLike.congr_fun left e, fun d ↦ DFunLike.congr_fun right d⟩,
    F.continuous, I.continuous⟩
  refine ⟨t, ⟨hF, he⟩, fun b ⟨hb, hb'⟩ ↦ Homeomorph.ext fun e ↦ ?_⟩
  exact DFunLike.congr_fun (agree hp hq x (f := b.toContinuousMap) (f' := F) hb hF
    (fun z ↦ (hb' z).trans (he z).symm)) e

private def deckPerm (x : X) : deck p →* Equiv.Perm (p ⁻¹' {x}) where
  toFun g := g.val.toEquiv.subtypeEquiv fun e ↦ by
    change p e = x ↔ p (g • e) = x
    rw [deck.proj_smul g e]
  map_one' := rfl
  map_mul' _ _ := rfl

/-- **The deck group is the centralizer of the monodromy permutations.** For a covering
$p:E\to X$ with path-connected, locally path-connected base, choose $x\in X$. Restricting each
deck transformation to the fibre over $x$ gives a group isomorphism onto the subgroup of all
permutations of that fibre commuting with every monodromy permutation. No transitivity of the
monodromy action is assumed.

Source: J. P. May, *A Concise Course in Algebraic Topology*,
[author's revised PDF](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf#page=37),
Chapter 3, §7, automorphism corollary, p. 29, for connected covers, stated there as the group
of equivariant automorphisms of the fibre. The centralizer formulation here also applies to
disconnected covers. -/
public theorem exists_deckEquivMonodromyCentralizer :
    ∃ F : deck p ≃* Subgroup.centralizer (Set.range (hp.monodromyPerm x)),
      ∀ g : deck p, ∀ e : p ⁻¹' {x}, ((F g).val e).val = g • e.val := by
  let ρ := deckPerm (p := p) x
  have hr (g : deck p) : ρ g ∈ Subgroup.centralizer (Set.range (hp.monodromyPerm x)) := by
    rintro _ ⟨γ, rfl⟩
    apply Equiv.ext
    intro e
    exact Subtype.ext (hp.monodromy_deck_smul g γ.asHom e)
  let T := ρ.codRestrict _ hr
  refine ⟨MulEquiv.ofBijective T ⟨?_, ?_⟩, fun _ _ ↦ rfl⟩
  · intro g h eqn
    have he (e : p ⁻¹' {x}) : (g : E ≃ₜ E) e = (h : E ≃ₜ E) e :=
      congrArg (fun k ↦ ((Subtype.val k : Equiv.Perm (p ⁻¹' {x})) e).val) eqn
    have hh := agree hp hp x (f := g.val.toContinuousMap) (f' := h.val.toContinuousMap)
      g.2 h.2 he
    exact Subtype.ext (Homeomorph.ext (fun z ↦ DFunLike.congr_fun hh z))
  · intro σ
    have hσ (γ : FundamentalGroup X x) (e : p ⁻¹' {x}) :
        σ.val (hp.monodromy γ.asHom e) = hp.monodromy γ.asHom (σ.val e) :=
      congrArg (fun k : Equiv.Perm (p ⁻¹' {x}) ↦ k e) (σ.2 _ ⟨γ, rfl⟩).symm
    obtain ⟨b, ⟨hb, hf⟩, _⟩ := existsUnique_homeomorph_of_monodromy hp hp x σ.val hσ
    exact ⟨⟨b, hb⟩, Subtype.ext (Equiv.ext fun e ↦ Subtype.ext (hf e))⟩

end IsCoveringMap

end
